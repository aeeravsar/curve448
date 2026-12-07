use curve448::ed448::{Signature, SigningKey};
use curve448::{MontgomeryPoint, diffie_hellman, x448_base};
use std::fs;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

const OPENSSL: &str = "openssl";
// RFC 8410 PKCS#8 and SubjectPublicKeyInfo headers, followed by the raw key.
const X448_PRIVATE: &[u8] = b"\x30\x46\x02\x01\x00\x30\x05\x06\x03\x2b\x65\x6f\x04\x3a\x04\x38";
const X448_PUBLIC: &[u8] = b"\x30\x42\x30\x05\x06\x03\x2b\x65\x6f\x03\x39\x00";
const ED448_PRIVATE: &[u8] = b"\x30\x47\x02\x01\x00\x30\x05\x06\x03\x2b\x65\x71\x04\x3b\x04\x39";
const ED448_PUBLIC: &[u8] = b"\x30\x43\x30\x05\x06\x03\x2b\x65\x71\x03\x3a\x00";

struct TestDir(PathBuf);

impl TestDir {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);

        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("curve448-openssl-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create {}: {error}", path.display()),
            }
        }
    }

    fn write(&self, name: &str, bytes: &[u8]) {
        let path = self.0.join(name);
        fs::write(&path, bytes).unwrap_or_else(|error| panic!("write {}: {error}", path.display()));
    }

    fn openssl(&self, args: &[&str]) -> Output {
        Command::new(OPENSSL)
            .args(args)
            .current_dir(&self.0)
            .output()
            .unwrap_or_else(|error| panic!("run {OPENSSL} {args:?}: {error}"))
    }

    fn openssl_ok(&self, args: &[&str]) -> Vec<u8> {
        let output = self.openssl(args);
        assert!(
            output.status.success(),
            "{OPENSSL} {args:?}: {}",
            diagnostic(&output)
        );
        output.stdout
    }

    fn public_key(&self, private_file: &str) -> Vec<u8> {
        self.openssl_ok(&[
            "pkey",
            "-inform",
            "DER",
            "-in",
            private_file,
            "-pubout",
            "-outform",
            "DER",
        ])
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn diagnostic(output: &Output) -> String {
    format!(
        "{}\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn test_bytes(state: &mut u64, bytes: &mut [u8]) {
    // Xorshift64 gives reproducible test vectors from a nonzero seed.
    for chunk in bytes.chunks_mut(8) {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        chunk.copy_from_slice(&state.to_le_bytes()[..chunk.len()]);
    }
}

#[test]
fn x448_matches_openssl() {
    let dir = TestDir::new();
    let mut state = 0x2a87_ba57_87c3_33a1;

    for case in 0..16 {
        let (mut alice, mut bob) = ([0; 56], [0; 56]);
        test_bytes(&mut state, &mut alice);
        test_bytes(&mut state, &mut bob);

        let alice_public = x448_base(&alice);
        let bob_public = x448_base(&bob);
        for (name, private, public) in [
            ("alice.der", &alice, &alice_public),
            ("bob.der", &bob, &bob_public),
        ] {
            dir.write(name, &[X448_PRIVATE, private].concat());
            assert_eq!(
                dir.public_key(name),
                [X448_PUBLIC, public].concat(),
                "X448 case {case}, {name} public key",
            );
        }

        dir.write("bob_pub.der", &[X448_PUBLIC, &bob_public].concat());
        let shared = dir.openssl_ok(&[
            "pkeyutl",
            "-derive",
            "-keyform",
            "DER",
            "-inkey",
            "alice.der",
            "-peerform",
            "DER",
            "-peerkey",
            "bob_pub.der",
        ]);
        assert_eq!(
            shared.as_slice(),
            diffie_hellman(&alice, &MontgomeryPoint(bob_public))
                .unwrap()
                .as_bytes(),
            "X448 case {case}, shared secret",
        );
    }
}

#[test]
fn ed448_short_messages_match_openssl() {
    check_ed448_cases(0x8b44_eafa_c397_e126, [0, 1, 2, 7, 16, 55]);
}

#[test]
fn ed448_long_messages_match_openssl() {
    check_ed448_cases(0x894b_d882_e1c4_9517, [57, 135, 136, 137, 512, 4096]);
}

fn check_ed448_cases(mut state: u64, lengths: [usize; 6]) {
    let dir = TestDir::new();
    let verify = [
        "pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey", "pub.der", "-rawin", "-in",
        "msg.bin", "-sigfile", "sig.bin",
    ];

    for len in lengths {
        let mut seed = [0; 57];
        let mut message = vec![0; len];
        test_bytes(&mut state, &mut seed);
        test_bytes(&mut state, &mut message);

        let signing = SigningKey::from_bytes(&seed);
        let verifying = signing.verifying_key();
        let public_der = [ED448_PUBLIC, &verifying.to_bytes()].concat();
        dir.write("priv.der", &[ED448_PRIVATE, &seed].concat());
        assert_eq!(
            dir.public_key("priv.der"),
            public_der,
            "Ed448 public key for length {len}"
        );

        dir.write("msg.bin", &message);
        // OpenSSL 3.6.5 pkeyutl tries to allocate a zero-byte buffer for
        // empty Ed448 input. The dgst command buffers input differently and
        // uses the same one-shot Ed448 signing and verification APIs.
        let signature = if message.is_empty() {
            dir.openssl_ok(&[
                "dgst", "-sign", "priv.der", "-keyform", "DER", "-binary", "msg.bin",
            ])
        } else {
            dir.openssl_ok(&[
                "pkeyutl", "-sign", "-keyform", "DER", "-inkey", "priv.der", "-rawin", "-in",
                "msg.bin",
            ])
        };
        let signature: [u8; 114] = signature.try_into().unwrap_or_else(|bytes: Vec<u8>| {
            panic!(
                "OpenSSL returned {} signature bytes for length {len}",
                bytes.len()
            )
        });
        let ours = signing.sign(&message).to_bytes();
        assert_eq!(signature, ours, "Ed448 signature for length {len}");
        assert_eq!(
            verifying.verify_strict(&message, &Signature::from_bytes(&signature)),
            Ok(()),
            "strict Rust verification of OpenSSL signature for length {len}",
        );

        dir.write("pub.der", &public_der);
        dir.write("sig.bin", &ours);
        if message.is_empty() {
            dir.openssl_ok(&[
                "dgst",
                "-verify",
                "pub.der",
                "-keyform",
                "DER",
                "-signature",
                "sig.bin",
                "msg.bin",
            ]);
        } else {
            dir.openssl_ok(&verify);
        }

        if let Some(first) = message.first_mut() {
            *first ^= 1;
        } else {
            message.push(1);
        }
        dir.write("msg.bin", &message);
        let rejected = dir.openssl(&verify);
        assert!(
            !rejected.status.success(),
            "expected OpenSSL to reject the mutated Ed448 message for length {len}: {}",
            diagnostic(&rejected),
        );
    }
}
