use std::fs::{self, File};
use std::io::{self, Read, Write, Error, ErrorKind};
use std::path::{Path, PathBuf};
use std::env;

use argon2::{Argon2, Algorithm, Version, Params};

// ── Constants ─────────────────────────────────────────────────────────────────

const KWK_SALT_SIZE:     usize    = 32; // The dynamic salt for the Key-Wrapping Key
const SALT_SIZE:         usize    = 32; // The salt for the main encryption key
const NONCE_SIZE:        usize    = 12;
const NUM_CHUNKS_FIELD:  usize    = 8;

const HEADER_NONCE_SIZE: usize    = 12;
const HEADER_PAYLOAD_SIZE: usize  = SALT_SIZE + NONCE_SIZE + NUM_CHUNKS_FIELD;
const TAG_SIZE:          usize    = 16;

// Total size: 32 + 12 + 52 + 16 = 112 bytes
const HEADER_SIZE:       usize    = KWK_SALT_SIZE + HEADER_NONCE_SIZE + HEADER_PAYLOAD_SIZE + TAG_SIZE;

const CHUNK_SIZE:        usize    = 65_536;
const MB_BOUNDARY:       u64      = 1_048_576; // 1 MB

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

fn derive_key(password: &[u8], kdf_salt: &[u8; 32]) -> [u8; 32] {
    let params = Params::new(1_048_576, 8, 8, Some(32)).expect("Argon2id: invalid parameters");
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

/// Recursively traverses all subfolders and folders down to an infinite depth level, mapping paths relative to `base`.
fn collect_files(dir: &Path, base: &Path, files: &mut Vec<(String, PathBuf)>) -> io::Result<()> {
    if dir.is_dir() {
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                // Infinitely descends to map the subfolder content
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

fn process_encrypt(source_path: &Path, password: &[u8]) -> io::Result<()> {
    let mut files = Vec::new();
    let base_path = if source_path.is_dir() { source_path } else { source_path.parent().unwrap_or(Path::new(".")) };
    collect_files(source_path, base_path, &mut files)?;

    let mut payload_size: u64 = 0;
    for (rel_path, abs_path) in &files {
        let path_len = rel_path.as_bytes().len() as u16;
        let file_size = fs::metadata(abs_path)?.len();
        payload_size += 2 + (path_len as u64) + 8 + file_size;
    }
    payload_size += 2; // EOA marker

    let remainder = payload_size % MB_BOUNDARY;
    let padding_len = if remainder == 0 { 0 } else { MB_BOUNDARY - remainder };
    
    let virtual_size = payload_size + padding_len;
    let num_chunks: u64 = if virtual_size == 0 { 0 } else { (virtual_size + CHUNK_SIZE as u64 - 1) / CHUNK_SIZE as u64 };

    let parent_dir = source_path.parent().unwrap_or_else(|| Path::new("."));
    let mut rand_name_bytes = [0u8; 16];
    fill_random(&mut rand_name_bytes);
    let rand_hex_name: String = rand_name_bytes.iter().map(|b| format!("{:02x}", b)).collect();
    
    let temp_path   = parent_dir.join(format!("tmp_{}.enc", rand_hex_name));
    let output_path = parent_dir.join(format!("{}.chacha20", rand_hex_name));

	let kwk_salt   = get_secure_salt();
    let kdf_salt   = get_secure_salt();
    let base_nonce = get_secure_nonce();

eprintln!("Deriving Key-Wrapping Key (KWK)...");
let mut kwk = derive_key(password, &kwk_salt); // 2. Pass the dynamic salt here
eprintln!("Deriving Main Encryption Key...");
let mut enc_key = derive_key(password, &kdf_salt);

    let header_nonce = get_secure_nonce();
    let mut header_payload = Vec::with_capacity(HEADER_PAYLOAD_SIZE);
    header_payload.extend_from_slice(&kdf_salt);
    header_payload.extend_from_slice(&base_nonce);
    header_payload.extend_from_slice(&num_chunks.to_le_bytes());

    let poly_block = ChaCha20::new(&kwk, &header_nonce, 0).poly_key_block();
    let mut poly_key = [0u8; 32];
    poly_key.copy_from_slice(&poly_block[..32]);

    ChaCha20::new(&kwk, &header_nonce, 1).process_bytes(&mut header_payload);
    let tag = poly1305_aead_tag(&poly_key, &[], &header_payload);
    zero_sensitive(&mut poly_key);
    zero_sensitive(&mut kwk);

let mut output_file = File::create(&temp_path)?;
output_file.write_all(&kwk_salt)?;     // 3. Write the plaintext KWK salt FIRST
output_file.write_all(&header_nonce)?;
output_file.write_all(&header_payload)?;
output_file.write_all(&tag)?;

    let archive_reader = ArchiveReader::new(files)?;
    let mut full_reader = archive_reader.chain(io::repeat(0).take(padding_len));

    let mut buf = vec![0u8; CHUNK_SIZE];
    for chunk_idx in 0..num_chunks {
        let to_read = if chunk_idx == num_chunks - 1 {
            (virtual_size - chunk_idx * CHUNK_SIZE as u64) as usize
        } else {
            CHUNK_SIZE
        };

        full_reader.read_exact(&mut buf[..to_read])?;
        let (ct, tag) = encrypt_chunk(&enc_key, &base_nonce, chunk_idx, &buf[..to_read]);
        output_file.write_all(&ct)?;
        output_file.write_all(&tag)?;
    }

    output_file.sync_all()?;
    fs::rename(&temp_path, &output_path)?;
    zero_sensitive(&mut enc_key);
    zero_sensitive(&mut buf);

    println!("Encrypted: {} → {} (Container Padded to {} bytes)", source_path.display(), output_path.display(), virtual_size);
    Ok(())
}

// ── Decryption Engine ─────────────────────────────────────────────────────────

struct DecryptReader<'a> {
    input_file: File,
    enc_key: &'a [u8; 32],
    base_nonce: &'a [u8; 12],
    num_chunks: u64,
    current_chunk: u64,
    buffer: std::io::Cursor<Vec<u8>>,
    last_chunk_ct_len: usize,
}

impl<'a> Read for DecryptReader<'a> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        loop {
            let n = self.buffer.read(buf)?;
            if n > 0 { return Ok(n); }
            if self.current_chunk >= self.num_chunks { return Ok(0); }

            let ct_len = if self.current_chunk < self.num_chunks - 1 { CHUNK_SIZE } else { self.last_chunk_ct_len };
            let mut chunk_buf = vec![0u8; ct_len + TAG_SIZE];
            self.input_file.read_exact(&mut chunk_buf)?;
            
            let (ct_slice, tag_slice) = chunk_buf.split_at(ct_len);
            let expected_tag: [u8; 16] = tag_slice.try_into().unwrap();

            match decrypt_chunk(self.enc_key, self.base_nonce, self.current_chunk, ct_slice, &expected_tag) {
                Ok(pt) => {
                    self.buffer = std::io::Cursor::new(pt);
                    self.current_chunk += 1;
                }
                Err(()) => {
                    return Err(Error::new(ErrorKind::InvalidData, "Authentication FAILED on chunk. Corrupted file."));
                }
            }
        }
    }
}

fn sanitize_path(path: &str) -> PathBuf {
    let mut clean = PathBuf::new();
    for component in Path::new(path).components() {
        if let std::path::Component::Normal(c) = component { clean.push(c); }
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

// 1. Shift the slice windows to extract the salt and data correctly
let kwk_salt: [u8; 32]     = header_buf[0..32].try_into().unwrap();
let header_nonce: [u8; 12] = header_buf[32..44].try_into().unwrap();
let mut header_payload: Vec<u8> = header_buf[44..96].to_vec();
let expected_tag: [u8; 16] = header_buf[96..112].try_into().unwrap();

    eprintln!("Attempting to decrypt header with KWK...");
let mut kwk = derive_key(password, &kwk_salt); // 2. Use the extracted dynamic salt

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
    let num_chunks = u64::from_le_bytes(header_payload[44..52].try_into().unwrap());

    eprintln!("Header unlocked. Deriving main Encryption Key...");
    let mut enc_key = derive_key(password, &kdf_salt);

    let body_size         = file_size - HEADER_SIZE as u64;
    let full_chunks       = if num_chunks == 0 { 0 } else { num_chunks - 1 };
    let full_chunk_ct     = (CHUNK_SIZE + TAG_SIZE) as u64;
    let last_chunk_ct_len = (body_size - full_chunks * full_chunk_ct - TAG_SIZE as u64) as usize;

    let parent_dir = filepath.parent().unwrap_or_else(|| Path::new("."));
    let out_folder_name = filepath.file_stem().unwrap_or_default().to_string_lossy().into_owned() + "_decrypted";
    let target_dir = parent_dir.join(out_folder_name);
    fs::create_dir_all(&target_dir)?;

    let mut decrypt_stream = DecryptReader {
        input_file,
        enc_key: &enc_key,
        base_nonce: &base_nonce,
        num_chunks,
        current_chunk: 0,
        buffer: std::io::Cursor::new(Vec::new()),
        last_chunk_ct_len,
    };

    loop {
        let mut len_buf = [0u8; 2];
        if decrypt_stream.read_exact(&mut len_buf).is_err() { break; }
        let path_len = u16::from_le_bytes(len_buf);
        
        if path_len == 0 { break; } // EOA Marker hit.

        let mut path_bytes = vec![0u8; path_len as usize];
        decrypt_stream.read_exact(&mut path_bytes)?;
        let rel_path_str = String::from_utf8_lossy(&path_bytes);
        
        let safe_path = sanitize_path(rel_path_str.as_ref());
        let out_path = target_dir.join(safe_path);
        
        if let Some(parent) = out_path.parent() {
            fs::create_dir_all(parent)?;
        }

        let mut size_buf = [0u8; 8];
        decrypt_stream.read_exact(&mut size_buf)?;
        let file_size = u64::from_le_bytes(size_buf);

        let mut out_file = File::create(&out_path)?;
        let mut file_reader = decrypt_stream.by_ref().take(file_size);
        io::copy(&mut file_reader, &mut out_file)?;
    }

    zero_sensitive(&mut enc_key);
    println!("Decrypted Container: {} → {}", filepath.display(), target_dir.display());
    Ok(())
}

// ── Main ──────────────────────────────────────────────────────────────────────

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        eprintln!("Usage: chacha20 [encrypt|decrypt] [path_or_folder] [password]");
        std::process::exit(1);
    }

    let operation = &args[1];
    let path      = PathBuf::from(&args[2]);
    let mut password_bytes = args[3].clone().into_bytes();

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