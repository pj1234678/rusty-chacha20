use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, Read, Write, Error, ErrorKind};
use std::path::{Path, PathBuf};

use argon2::{Argon2, Algorithm, Version, Params};

// ── Constants ─────────────────────────────────────────────────────────────────

const KWK_SALT_SIZE:     usize    = 32;
const SALT_SIZE:         usize    = 32;
const NONCE_SIZE:        usize    = 12;
const ARCHIVE_SIZE_FIELD: usize   = 8;
const VIRTUAL_SIZE_FIELD: usize   = 8;
const PARAMS_FIELD:      usize    = 12; // enc_key m_cost, t_cost, p_cost as u32 LE (inside encrypted payload)
const NAME_SIZE:         usize    = 256; // Original source name, stored padded so the folder name survives decrypt

const HEADER_NONCE_SIZE: usize    = 12;
const HEADER_CLEAR_SIZE: usize    = KWK_SALT_SIZE + HEADER_NONCE_SIZE;
const HEADER_PAYLOAD_SIZE: usize  = SALT_SIZE + NONCE_SIZE + ARCHIVE_SIZE_FIELD + VIRTUAL_SIZE_FIELD + PARAMS_FIELD + NAME_SIZE;
const TAG_SIZE:          usize    = 16;

// Total size: 44 clear + 328 payload + 16 tag = 388 bytes; every byte is uniform random
const HEADER_SIZE:       usize    = HEADER_CLEAR_SIZE + HEADER_PAYLOAD_SIZE + TAG_SIZE;

const CHUNK_MIN:         usize    = 32_768;
const CHUNK_MAX:         usize    = 262_144;

const ARGON2_M_COST:     u32      = 131_072; // KiB (128 MiB)
const ARGON2_T_COST:     u32      = 3;
const ARGON2_P_COST:     u32      = 4;

const MAX_PADDING_BYTES: u64      = 67_108_864; // 64 MiB

const NAME_ALPHABET:     &[u8]    = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
const NAME_MIN_LEN:      usize    = 8;
const NAME_MAX_LEN:      usize    = 32;
const NAME_EXTENSIONS:   &[&str]  = &[".dat", ".bak", ".tmp", ".cache", ".blob", ".part"];

// ── CSPRNG ────────────────────────────────────────────────────────────────────

fn fill_random(buf: &mut [u8]) {
    #[cfg(not(target_os = "windows"))]
    {
        let mut file = File::open("/dev/urandom")
            .expect("CRITICAL: /dev/urandom unavailable.");
        file.read_exact(buf)
            .expect("Failed to read from /dev/urandom.");
    }

    #[cfg(target_os = "windows")]
    {
        #[link(name = "advapi32")]
        unsafe extern "system" {
            #[link_name = "SystemFunction036"]
            safe fn RtlGenRandom(buf: *mut u8, len: u32) -> u8;
        }
        if RtlGenRandom(buf.as_mut_ptr(), buf.len() as u32) == 0 {
            panic!("CRITICAL: Windows RtlGenRandom failed.");
        }
    }
}

fn get_secure_salt()  -> [u8; 32] { let mut s = [0u8; 32]; fill_random(&mut s); s }
fn get_secure_nonce() -> [u8; 12] { let mut n = [0u8; 12]; fill_random(&mut n); n }

fn random_u64_in(max_inclusive: u64) -> u64 {
    let mut b = [0u8; 8];
    fill_random(&mut b);
    u64::from_le_bytes(b) % (max_inclusive + 1)
}

fn random_alphanum_char() -> char {
    loop {
        let mut b = [0u8; 1];
        fill_random(&mut b);
        let v = b[0] as usize;
        if v < 248 {
            return NAME_ALPHABET[v % 62] as char;
        }
    }
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn chunk_size_at(seed: &[u8; 12], idx: u64) -> usize {
    let base = u64::from_le_bytes(seed[0..8].try_into().unwrap());
    let v = splitmix64(base.wrapping_add(idx.wrapping_mul(0x9E37_79B9_7F4A_7C15)));
    CHUNK_MIN + (v as usize % (CHUNK_MAX - CHUNK_MIN + 1))
}

// ── ChaCha20 & Poly1305 (RFC 8439) ────────────────────────────────────────────

pub struct ChaCha20 {
    state:       [u32; 16],
    buffer:      [u8;  64],
    buffer_idx:  usize,
}

impl ChaCha20 {
    pub fn new(key: &[u8; 32], nonce: &[u8; 12], counter: u32) -> Self {
        let mut state = [0u32; 16];
        state[0] = 0x61707865; state[1] = 0x3320646e;
        state[2] = 0x79622d32; state[3] = 0x6b206574;
        for i in 0..8 {
            state[4 + i] = u32::from_le_bytes(key[4*i..4*i+4].try_into().unwrap());
        }
        state[12] = counter;
        for i in 0..3 {
            state[13 + i] = u32::from_le_bytes(nonce[4*i..4*i+4].try_into().unwrap());
        }
        Self { state, buffer: [0; 64], buffer_idx: 64 }
    }

    fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
        s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(16);
        s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(12);
        s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(8);
        s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(7);
    }

    fn block(&self) -> [u8; 64] {
        let mut ws = self.state;
        for _ in 0..10 {
            Self::quarter_round(&mut ws, 0, 4,  8, 12);
            Self::quarter_round(&mut ws, 1, 5,  9, 13);
            Self::quarter_round(&mut ws, 2, 6, 10, 14);
            Self::quarter_round(&mut ws, 3, 7, 11, 15);
            Self::quarter_round(&mut ws, 0, 5, 10, 15);
            Self::quarter_round(&mut ws, 1, 6, 11, 12);
            Self::quarter_round(&mut ws, 2, 7,  8, 13);
            Self::quarter_round(&mut ws, 3, 4,  9, 14);
        }
        let mut out = [0u8; 64];
        for i in 0..16 {
            ws[i] = ws[i].wrapping_add(self.state[i]);
            out[4*i..4*i+4].copy_from_slice(&ws[i].to_le_bytes());
        }
        out
    }

    pub fn process_bytes(&mut self, data: &mut [u8]) {
        for byte in data.iter_mut() {
            if self.buffer_idx == 64 {
                self.buffer     = self.block();
                self.buffer_idx = 0;
                self.state[12] = self.state[12].wrapping_add(1);
            }
            *byte ^= self.buffer[self.buffer_idx];
            self.buffer_idx += 1;
        }
    }

    pub fn poly_key_block(self) -> [u8; 64] {
        self.block()
    }
}

struct Poly1305 {
    r:       [u64; 5],
    h:       [u64; 5],
    s:       [u32; 4],
    buf:     [u8;  16],
    buf_len: usize,
}

impl Poly1305 {
    fn new(key: &[u8; 32]) -> Self {
        let mut rb = [0u8; 16];
        rb.copy_from_slice(&key[..16]);
        rb[3]  &= 0x0f; rb[7]  &= 0x0f; rb[11] &= 0x0f; rb[15] &= 0x0f;
        rb[4]  &= 0xfc; rb[8]  &= 0xfc; rb[12] &= 0xfc;

        let lo = u64::from_le_bytes(rb[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(rb[8..16].try_into().unwrap());
        let r = [
            lo & 0x3ffffff,
            (lo >> 26) & 0x3ffffff,
            ((lo >> 52) | (hi << 12)) & 0x3ffffff,
            (hi >> 14) & 0x3ffffff,
            (hi >> 40) & 0x3ffffff,
        ];
        let mut s = [0u32; 4];
        for i in 0..4 {
            s[i] = u32::from_le_bytes(key[16+4*i..20+4*i].try_into().unwrap());
        }
        Self { r, h: [0u64; 5], s, buf: [0u8; 16], buf_len: 0 }
    }

    fn process_block(&mut self, block: &[u8]) {
        let mut padded = [0u8; 17];
        padded[..block.len()].copy_from_slice(block);
        padded[block.len()] = 0x01;

        let t0 = u64::from_le_bytes(padded[0..8].try_into().unwrap());
        let t1 = u64::from_le_bytes(padded[8..16].try_into().unwrap());
        let t2 = padded[16] as u64;

        self.h[0] += t0 & 0x3ffffff;
        self.h[1] += (t0 >> 26) & 0x3ffffff;
        self.h[2] += ((t0 >> 52) | (t1 << 12)) & 0x3ffffff;
        self.h[3] += (t1 >> 14) & 0x3ffffff;
        self.h[4] += (t1 >> 40) | (t2 << 24);
        self.mul_r();
    }

    fn mul_r(&mut self) {
        let [h0, h1, h2, h3, h4] = self.h;
        let [r0, r1, r2, r3, r4] = self.r.map(|v| v as u128);
        let (r1x5, r2x5, r3x5, r4x5) = (r1*5, r2*5, r3*5, r4*5);

        let d0 = (h0 as u128)*r0 + (h1 as u128)*r4x5 + (h2 as u128)*r3x5 + (h3 as u128)*r2x5 + (h4 as u128)*r1x5;
        let d1 = (h0 as u128)*r1 + (h1 as u128)*r0   + (h2 as u128)*r4x5 + (h3 as u128)*r3x5 + (h4 as u128)*r2x5;
        let d2 = (h0 as u128)*r2 + (h1 as u128)*r1   + (h2 as u128)*r0   + (h3 as u128)*r4x5 + (h4 as u128)*r3x5;
        let d3 = (h0 as u128)*r3 + (h1 as u128)*r2   + (h2 as u128)*r1   + (h3 as u128)*r0   + (h4 as u128)*r4x5;
        let d4 = (h0 as u128)*r4 + (h1 as u128)*r3   + (h2 as u128)*r2   + (h3 as u128)*r1   + (h4 as u128)*r0;

        let c0 = d0 >> 26; self.h[0] = (d0 & 0x3ffffff) as u64;
        let d1 = d1 + c0;
        let c1 = d1 >> 26; self.h[1] = (d1 & 0x3ffffff) as u64;
        let d2 = d2 + c1;
        let c2 = d2 >> 26; self.h[2] = (d2 & 0x3ffffff) as u64;
        let d3 = d3 + c2;
        let c3 = d3 >> 26; self.h[3] = (d3 & 0x3ffffff) as u64;
        let d4 = d4 + c3;
        let c4 = d4 >> 26; self.h[4] = (d4 & 0x3ffffff) as u64;

        self.h[0] += (c4 as u64) * 5;
        self.h[1] += self.h[0] >> 26;
        self.h[0] &= 0x3ffffff;
    }

    fn update(&mut self, data: &[u8]) {
        let mut pos = 0;
        if self.buf_len > 0 && !data.is_empty() {
            let take = std::cmp::min(16 - self.buf_len, data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            pos += take;
            if self.buf_len == 16 {
                let block = self.buf;
                self.process_block(&block);
                self.buf_len = 0;
            }
        }
        while pos + 16 <= data.len() {
            self.process_block(&data[pos..pos + 16]);
            pos += 16;
        }
        if pos < data.len() {
            let rem = data.len() - pos;
            self.buf[..rem].copy_from_slice(&data[pos..]);
            self.buf_len = rem;
        }
    }

    fn finalize(mut self) -> [u8; 16] {
        if self.buf_len > 0 {
            let len = self.buf_len;
            let mut tmp = [0u8; 16];
            tmp[..len].copy_from_slice(&self.buf[..len]);
            self.process_block(&tmp[..len]);
        }

        self.h[1] += self.h[0] >> 26; self.h[0] &= 0x3ffffff;
        self.h[2] += self.h[1] >> 26; self.h[1] &= 0x3ffffff;
        self.h[3] += self.h[2] >> 26; self.h[2] &= 0x3ffffff;
        self.h[4] += self.h[3] >> 26; self.h[3] &= 0x3ffffff;
        let c      = self.h[4] >> 26;  self.h[4] &= 0x3ffffff;
        self.h[0] += c * 5;
        self.h[1] += self.h[0] >> 26;  self.h[0] &= 0x3ffffff;

        let g0 = self.h[0] + 5;
        let g1 = self.h[1] + (g0 >> 26); let g0 = g0 & 0x3ffffff;
        let g2 = self.h[2] + (g1 >> 26); let g1 = g1 & 0x3ffffff;
        let g3 = self.h[3] + (g2 >> 26); let g2 = g2 & 0x3ffffff;
        let g4 = self.h[4] + (g3 >> 26); let g3 = g3 & 0x3ffffff;

        let use_g: u64 = ((g4 >> 26) as i64).wrapping_neg() as u64;
        let use_h: u64 = !use_g;
        let g4 = g4 & 0x3ffffff;

        let h0 = (self.h[0] & use_h) | (g0 & use_g);
        let h1 = (self.h[1] & use_h) | (g1 & use_g);
        let h2 = (self.h[2] & use_h) | (g2 & use_g);
        let h3 = (self.h[3] & use_h) | (g3 & use_g);
        let h4 = (self.h[4] & use_h) | (g4 & use_g);

        let h128: u128 = (h0 as u128) | ((h1 as u128) << 26) | ((h2 as u128) << 52) | ((h3 as u128) << 78) | ((h4 as u128) << 104);
        let s128: u128 = (self.s[0] as u128) | ((self.s[1] as u128) << 32) | ((self.s[2] as u128) << 64) | ((self.s[3] as u128) << 96);

        (h128.wrapping_add(s128) as u128).to_le_bytes()
    }
}

fn poly1305_aead_tag(key: &[u8; 32], aad: &[u8], ciphertext: &[u8]) -> [u8; 16] {
    let mut poly = Poly1305::new(key);
    const ZEROS: [u8; 16] = [0u8; 16];

    poly.update(aad);
    let aad_pad = (16 - (aad.len() % 16)) % 16;
    if aad_pad > 0 { poly.update(&ZEROS[..aad_pad]); }

    poly.update(ciphertext);
    let ct_pad = (16 - (ciphertext.len() % 16)) % 16;
    if ct_pad > 0 { poly.update(&ZEROS[..ct_pad]); }

    poly.update(&(aad.len() as u64).to_le_bytes());
    poly.update(&(ciphertext.len() as u64).to_le_bytes());

    poly.finalize()
}

fn chunk_nonce(base_nonce: &[u8; 12], chunk_idx: u64) -> [u8; 12] {
    let mut nonce = *base_nonce;
    let idx_bytes = chunk_idx.to_le_bytes();
    for (i, b) in idx_bytes.iter().enumerate() { nonce[4 + i] ^= b; }
    nonce
}

fn encrypt_chunk(enc_key: &[u8; 32], base_nonce: &[u8; 12], chunk_idx: u64, plaintext: &[u8]) -> (Vec<u8>, [u8; 16]) {
    let nonce = chunk_nonce(base_nonce, chunk_idx);
    let poly_block = ChaCha20::new(enc_key, &nonce, 0).poly_key_block();
    let mut poly_key = [0u8; 32];
    poly_key.copy_from_slice(&poly_block[..32]);

    let mut ct = plaintext.to_vec();
    ChaCha20::new(enc_key, &nonce, 1).process_bytes(&mut ct);

    let mut aad = Vec::with_capacity(8);
    aad.extend_from_slice(&chunk_idx.to_le_bytes());
    let tag = poly1305_aead_tag(&poly_key, &aad, &ct);

    zero_sensitive(&mut poly_key);
    (ct, tag)
}

fn decrypt_chunk(enc_key: &[u8; 32], base_nonce: &[u8; 12], chunk_idx: u64, ciphertext: &[u8], expected_tag: &[u8; 16]) -> Result<Vec<u8>, ()> {
    let nonce = chunk_nonce(base_nonce, chunk_idx);
    let poly_block = ChaCha20::new(enc_key, &nonce, 0).poly_key_block();
    let mut poly_key = [0u8; 32];
    poly_key.copy_from_slice(&poly_block[..32]);

    let mut aad = Vec::with_capacity(8);
    aad.extend_from_slice(&chunk_idx.to_le_bytes());
    let computed_tag = poly1305_aead_tag(&poly_key, &aad, ciphertext);
    zero_sensitive(&mut poly_key);

    if !constant_time_eq(&computed_tag, expected_tag) { return Err(()); }

    let mut pt = ciphertext.to_vec();
    ChaCha20::new(enc_key, &nonce, 1).process_bytes(&mut pt);
    Ok(pt)
}

fn derive_key(password: &[u8], kdf_salt: &[u8; 32], m_cost: u32, t_cost: u32, p_cost: u32) -> [u8; 32] {
    let params = Params::new(m_cost, t_cost, p_cost, Some(32)).expect("Argon2id: invalid parameters");
    let argon2 = Argon2::new(Algorithm::Argon2id, Version::V0x13, params);
    let mut output_key = [0u8; 32];
    argon2.hash_password_into(password, kdf_salt, &mut output_key).expect("Argon2id hashing failed");
    output_key
}

// ── Utilities ─────────────────────────────────────────────────────────────────

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    let mut diff = 0u8;
    for (x, y) in a.iter().zip(b.iter()) { diff |= x ^ y; }
    diff == 0
}

fn zero_sensitive(data: &mut [u8]) {
    for byte in data.iter_mut() { unsafe { std::ptr::write_volatile(byte as *mut u8, 0); } }
}

fn zero_sensitive_vec(v: &mut Vec<u8>) {
    let cap = v.capacity();
    unsafe {
        let ptr = v.as_mut_ptr();
        for i in 0..cap { std::ptr::write_volatile(ptr.add(i), 0); }
    }
    unsafe { v.set_len(0); }
}

// ── Containerization (Folder Packing) ─────────────────────────────────────────

fn collect_files(dir: &Path, base: &Path, files: &mut Vec<(String, PathBuf)>) -> io::Result<()> {
    if dir.is_dir() {
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                collect_files(&path, base, files)?;
            } else {
                if let Ok(rel_path) = path.strip_prefix(base) {
                    let path_str = rel_path.to_string_lossy().replace("\\", "/");
                    files.push((path_str, path));
                }
            }
        }
    } else {
        let path_str = dir.file_name().unwrap_or_default().to_string_lossy().into_owned();
        files.push((path_str, dir.to_path_buf()));
    }
    Ok(())
}

enum PackState {
    Meta(std::io::Cursor<Vec<u8>>, PathBuf),
    Data(File),
    Eoa(std::io::Cursor<Vec<u8>>),
    Done,
}

struct ArchiveReader {
    files: std::vec::IntoIter<(String, PathBuf)>,
    state: PackState,
}

impl ArchiveReader {
    fn new(files: Vec<(String, PathBuf)>) -> io::Result<Self> {
        let mut reader = Self { files: files.into_iter(), state: PackState::Done };
        reader.advance_file()?;
        Ok(reader)
    }

    fn advance_file(&mut self) -> io::Result<()> {
        if let Some((rel_path, abs_path)) = self.files.next() {
            let path_bytes = rel_path.as_bytes();
            let path_len = path_bytes.len() as u16;
            let file_size = fs::metadata(&abs_path)?.len();
            
            let mut meta = Vec::new();
            meta.extend_from_slice(&path_len.to_le_bytes());
            meta.extend_from_slice(path_bytes);
            meta.extend_from_slice(&file_size.to_le_bytes());
            
            self.state = PackState::Meta(std::io::Cursor::new(meta), abs_path);
        } else {
            self.state = PackState::Eoa(std::io::Cursor::new(vec![0u8, 0u8]));
        }
        Ok(())
    }
}

impl Read for ArchiveReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() { return Ok(0); }
        loop {
            match &mut self.state {
                PackState::Meta(cursor, abs_path) => {
                    let n = cursor.read(buf)?;
                    if n > 0 { return Ok(n); }
                    let file = File::open(abs_path)?;
                    self.state = PackState::Data(file);
                }
                PackState::Data(file) => {
                    let n = file.read(buf)?;
                    if n > 0 { return Ok(n); }
                    self.advance_file()?;
                }
                PackState::Eoa(cursor) => {
                    let n = cursor.read(buf)?;
                    if n > 0 { return Ok(n); }
                    self.state = PackState::Done;
                }
                PackState::Done => {
                    return Ok(0);
                }
            }
        }
    }
}

// ── Encryption Engine ─────────────────────────────────────────────────────────

struct RandomFiller {
    remaining: u64,
}

impl RandomFiller {
    fn new(remaining: u64) -> Self {
        Self { remaining }
    }
}

impl Read for RandomFiller {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.remaining == 0 || buf.is_empty() { return Ok(0); }
        let n = std::cmp::min(buf.len() as u64, self.remaining) as usize;
        fill_random(&mut buf[..n]);
        self.remaining -= n as u64;
        Ok(n)
    }
}

fn compute_archive_size(files: &[(String, PathBuf)]) -> io::Result<u64> {
    let mut archive_size: u64 = 2; // EOA marker
    for (rel_path, abs_path) in files {
        let path_bytes = rel_path.as_bytes();
        if path_bytes.len() > u16::MAX as usize {
            return Err(Error::new(ErrorKind::InvalidData,
                format!("Path too long for container (max 65535 bytes): {}", rel_path)));
        }
        let file_len = fs::metadata(abs_path)?.len();
        archive_size = match archive_size
            .checked_add(2)
            .and_then(|s| s.checked_add(path_bytes.len() as u64))
            .and_then(|s| s.checked_add(8))
            .and_then(|s| s.checked_add(file_len))
        {
            Some(s) => s,
            None => return Err(Error::new(ErrorKind::InvalidData, "Archive size overflow")),
        };
    }
    Ok(archive_size)
}

fn process_encrypt(source_path: &Path, password: &[u8]) -> io::Result<()> {
    let mut files = Vec::new();
    let base_path = if source_path.is_dir() { source_path } else { source_path.parent().unwrap_or(Path::new(".")) };
    collect_files(source_path, base_path, &mut files)?;

    let archive_size = compute_archive_size(&files)?;

    let parent_dir = source_path.parent().unwrap_or_else(|| Path::new("."));
    let name_len = NAME_MIN_LEN + random_u64_in((NAME_MAX_LEN - NAME_MIN_LEN) as u64) as usize;
    let mut rand_name: String = (0..name_len).map(|_| random_alphanum_char()).collect();
    rand_name.push_str(NAME_EXTENSIONS[random_u64_in((NAME_EXTENSIONS.len() - 1) as u64) as usize]);
    let output_path = parent_dir.join(&rand_name);

    let padding_len = random_u64_in(MAX_PADDING_BYTES);
    let virtual_size = archive_size + padding_len;

    let kwk_salt   = get_secure_salt();
    let kdf_salt   = get_secure_salt();
    let base_nonce = get_secure_nonce();

    eprintln!("Deriving Key-Wrapping Key (KWK)...");
    let mut kwk = derive_key(password, &kwk_salt, ARGON2_M_COST, ARGON2_T_COST, ARGON2_P_COST);
    eprintln!("Deriving Main Encryption Key...");
    let mut enc_key = derive_key(password, &kdf_salt, ARGON2_M_COST, ARGON2_T_COST, ARGON2_P_COST);

    let source_name: &OsStr = if source_path.is_dir() {
        source_path.file_name().unwrap_or_default()
    } else {
        source_path.file_stem().unwrap_or_default()
    };
    let mut name_bytes = source_name.as_encoded_bytes().to_vec();
    if name_bytes.len() > NAME_SIZE { name_bytes.truncate(NAME_SIZE); }

    let header_nonce = get_secure_nonce();
    let mut header_payload = Vec::with_capacity(HEADER_PAYLOAD_SIZE);
    header_payload.extend_from_slice(&kdf_salt);
    header_payload.extend_from_slice(&base_nonce);
    header_payload.extend_from_slice(&archive_size.to_le_bytes());
    header_payload.extend_from_slice(&virtual_size.to_le_bytes());
    header_payload.extend_from_slice(&ARGON2_M_COST.to_le_bytes());
    header_payload.extend_from_slice(&ARGON2_T_COST.to_le_bytes());
    header_payload.extend_from_slice(&ARGON2_P_COST.to_le_bytes());
    header_payload.extend_from_slice(&name_bytes);
    header_payload.resize(HEADER_PAYLOAD_SIZE, 0);

    let poly_block = ChaCha20::new(&kwk, &header_nonce, 0).poly_key_block();
    let mut poly_key = [0u8; 32];
    poly_key.copy_from_slice(&poly_block[..32]);

    ChaCha20::new(&kwk, &header_nonce, 1).process_bytes(&mut header_payload);
    let tag = poly1305_aead_tag(&poly_key, &[], &header_payload);
    zero_sensitive(&mut poly_key);
    zero_sensitive(&mut kwk);

    let mut output_file = File::create(&output_path)?;
    output_file.write_all(&kwk_salt)?;
    output_file.write_all(&header_nonce)?;
    output_file.write_all(&header_payload)?;
    output_file.write_all(&tag)?;

    let archive_reader = ArchiveReader::new(files)?;
    let mut full_reader = archive_reader.chain(RandomFiller::new(padding_len));

    let mut buf = vec![0u8; CHUNK_MAX];
    let mut written: u64 = 0;
    let mut chunk_idx: u64 = 0;
    while written < virtual_size {
        let size = chunk_size_at(&base_nonce, chunk_idx);
        let to_read = std::cmp::min(size as u64, virtual_size - written) as usize;

        full_reader.read_exact(&mut buf[..to_read])?;
        let (ct, tag) = encrypt_chunk(&enc_key, &base_nonce, chunk_idx, &buf[..to_read]);
        output_file.write_all(&ct)?;
        output_file.write_all(&tag)?;
        written += to_read as u64;
        chunk_idx += 1;
    }

    output_file.sync_all()?;

    zero_sensitive(&mut enc_key);
    zero_sensitive(&mut buf);

    println!("Encrypted: {} → {} (Archive {} bytes, Container Padded to {} bytes)", source_path.display(), output_path.display(), archive_size, virtual_size);
    Ok(())
}

// ── Decryption Engine ─────────────────────────────────────────────────────────

struct DecryptReader<'a> {
    input_file: File,
    enc_key: &'a [u8; 32],
    base_nonce: &'a [u8; 12],
    virtual_size: u64,
    written: u64,
    chunk_idx: u64,
    buffer: std::io::Cursor<Vec<u8>>,
}

impl<'a> Read for DecryptReader<'a> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        loop {
            let n = self.buffer.read(buf)?;
            if n > 0 { return Ok(n); }
            if self.written >= self.virtual_size { return Ok(0); }

            let size = chunk_size_at(self.base_nonce, self.chunk_idx);
            let ct_len = std::cmp::min(size as u64, self.virtual_size - self.written) as usize;
            let mut chunk_buf = vec![0u8; ct_len + TAG_SIZE];
            self.input_file.read_exact(&mut chunk_buf)?;
            
            let (ct_slice, tag_slice) = chunk_buf.split_at(ct_len);
            let expected_tag: [u8; 16] = tag_slice.try_into().unwrap();

            match decrypt_chunk(self.enc_key, self.base_nonce, self.chunk_idx, ct_slice, &expected_tag) {
                Ok(pt) => {
                    self.buffer = std::io::Cursor::new(pt);
                    self.written += ct_len as u64;
                    self.chunk_idx += 1;
                }
                Err(()) => {
                    return Err(Error::new(ErrorKind::InvalidData, "Authentication FAILED on chunk. Corrupted file."));
                }
            }
        }
    }
}

fn sanitize_component(name: &OsStr) -> String {
    let mut s: String = name.to_string_lossy().into_owned();
    s = s.chars().map(|ch| {
        if ch.is_control() || matches!(ch, '<' | '>' | ':' | '"' | '/' | '\\' | '|' | '?' | '*') {
            '_'
        } else {
            ch
        }
    }).collect();
    while s.ends_with('.') || s.ends_with(' ') { s.pop(); }
    if s.is_empty() { s.push('_'); }
    s
}

fn sanitize_path(path: &str) -> PathBuf {
    let mut clean = PathBuf::new();
    for component in Path::new(path).components() {
        if let std::path::Component::Normal(c) = component { clean.push(sanitize_component(c)); }
    }
    clean
}

fn process_decrypt(filepath: &Path, password: &[u8]) -> io::Result<()> {
    let file_size = fs::metadata(filepath)?.len();
    if file_size < HEADER_SIZE as u64 {
        return Err(Error::new(ErrorKind::InvalidData, "File too small to be a valid encrypted container."));
    }

    let mut input_file = File::open(filepath)?;
    let mut header_buf = [0u8; HEADER_SIZE];
    input_file.read_exact(&mut header_buf)?;

    let kwk_salt: [u8; 32]     = header_buf[0..32].try_into().unwrap();
    let header_nonce: [u8; 12] = header_buf[32..44].try_into().unwrap();
    let mut header_payload: Vec<u8> = header_buf[HEADER_CLEAR_SIZE..HEADER_CLEAR_SIZE + HEADER_PAYLOAD_SIZE].to_vec();
    let expected_tag: [u8; 16] = header_buf[HEADER_CLEAR_SIZE + HEADER_PAYLOAD_SIZE..HEADER_SIZE].try_into().unwrap();

    eprintln!("Attempting to decrypt header with KWK...");
    let mut kwk = derive_key(password, &kwk_salt, ARGON2_M_COST, ARGON2_T_COST, ARGON2_P_COST);

    let poly_block = ChaCha20::new(&kwk, &header_nonce, 0).poly_key_block();
    let mut poly_key = [0u8; 32];
    poly_key.copy_from_slice(&poly_block[..32]);

    let computed_tag = poly1305_aead_tag(&poly_key, &[], &header_payload);
    zero_sensitive(&mut poly_key);

    if !constant_time_eq(&computed_tag, &expected_tag) {
        zero_sensitive(&mut kwk);
        return Err(Error::new(ErrorKind::InvalidData, "Invalid password or completely random file (Header MAC failed)."));
    }

    ChaCha20::new(&kwk, &header_nonce, 1).process_bytes(&mut header_payload);
    zero_sensitive(&mut kwk);

    let kdf_salt: [u8; 32] = header_payload[0..32].try_into().unwrap();
    let base_nonce: [u8; 12] = header_payload[32..44].try_into().unwrap();
    let archive_size = u64::from_le_bytes(header_payload[44..52].try_into().unwrap());
    let virtual_size = u64::from_le_bytes(header_payload[52..60].try_into().unwrap());
    let m_cost = u32::from_le_bytes(header_payload[60..64].try_into().unwrap());
    let t_cost = u32::from_le_bytes(header_payload[64..68].try_into().unwrap());
    let p_cost = u32::from_le_bytes(header_payload[68..72].try_into().unwrap());
    let name_bytes = &header_payload[72..72 + NAME_SIZE];
    let name_end = name_bytes.iter().position(|&b| b == 0).unwrap_or(name_bytes.len());
    let orig_name = unsafe { OsString::from_encoded_bytes_unchecked(name_bytes[..name_end].to_vec()) };

    eprintln!("Header unlocked. Deriving main Encryption Key...");
    let mut enc_key = derive_key(password, &kdf_salt, m_cost, t_cost, p_cost);

    let parent_dir = filepath.parent().unwrap_or_else(|| Path::new("."));
    let base_name = if orig_name.is_empty() {
        filepath.file_stem().unwrap_or_default()
    } else {
        &orig_name
    };
    let out_folder_name = format!("{}_decrypted", sanitize_component(base_name));
    let target_dir = parent_dir.join(out_folder_name);
    fs::create_dir_all(&target_dir)?;

    let decrypt_stream = DecryptReader {
        input_file,
        enc_key: &enc_key,
        base_nonce: &base_nonce,
        virtual_size,
        written: 0,
        chunk_idx: 0,
        buffer: std::io::Cursor::new(Vec::new()),
    };

    let mut reader = decrypt_stream.take(archive_size);

    loop {
        let mut len_buf = [0u8; 2];
        if reader.read_exact(&mut len_buf).is_err() { break; }
        let path_len = u16::from_le_bytes(len_buf);

        if path_len == 0 { break; } // EOA Marker hit.

        let mut path_bytes = vec![0u8; path_len as usize];
        reader.read_exact(&mut path_bytes)?;
        let rel_path_str = String::from_utf8_lossy(&path_bytes);

        let safe_path = sanitize_path(rel_path_str.as_ref());
        let out_path = target_dir.join(safe_path);

        if let Some(parent) = out_path.parent() {
            fs::create_dir_all(parent)?;
        }

        let mut size_buf = [0u8; 8];
        reader.read_exact(&mut size_buf)?;
        let file_size = u64::from_le_bytes(size_buf);

        let mut out_file = File::create(&out_path)?;
        let mut file_reader = reader.by_ref().take(file_size);
        io::copy(&mut file_reader, &mut out_file)?;
    }

    zero_sensitive(&mut enc_key);
    println!("Decrypted Container: {} → {}", filepath.display(), target_dir.display());
    Ok(())
}

// ── Main ──────────────────────────────────────────────────────────────────────

fn read_password() -> io::Result<Vec<u8>> {
    if let Ok(p) = env::var("CHACHA20_PASSWORD") {
        return Ok(p.into_bytes());
    }
    eprintln!("Enter password: ");
    let mut line = String::new();
    io::stdin().read_line(&mut line)?;
    if line.ends_with('\n') { line.pop(); }
    if line.ends_with('\r') { line.pop(); }
    Ok(line.into_bytes())
}

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("Usage: chacha20 [encrypt|decrypt] [path_or_folder]");
        std::process::exit(1);
    }

    let operation = &args[1];
    let path      = PathBuf::from(&args[2]);
    let mut password_bytes = read_password()?;

    let result = match operation.as_str() {
        "encrypt" => process_encrypt(&path, &password_bytes),
        "decrypt" => process_decrypt(&path, &password_bytes),
        op => {
            eprintln!("Unknown operation '{}'.", op);
            std::process::exit(1);
        }
    };

    zero_sensitive_vec(&mut password_bytes);
    result
}
