mod common;

use common::{decode, decode_vec};
use curve448::ed448::{Error, Signature, SigningKey, VerifyingKey};
use curve448::{CompressedEdwardsY, EdwardsPoint};
use zeroize::ZeroizeOnDrop;

const GROUP_ORDER_HEX: &str = "f34458ab92c27823558fc58d72c26c219036d6ae49db4ec4e923ca7c\
    ffffffffffffffffffffffffffffffffffffffffffffffffffffff3f";

fn add_le_56(a: &[u8], b: &[u8; 56]) -> [u8; 56] {
    let mut out = [0; 56];
    let mut carry = 0u16;
    for i in 0..56 {
        let sum = u16::from(a[i]) + u16::from(b[i]) + carry;
        out[i] = sum as u8;
        carry = sum >> 8;
    }
    assert_eq!(carry, 0);
    out
}

const ONE_OCTET_SEED: &str = "c4eab05d357007c632f3dbb48489924d\
    552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e";
const ONE_OCTET_PUBLIC: &str = "43ba28f430cdff456ae531545f7ecd0a\
    c834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480";

#[test]
fn rfc8032_ed448_vectors() {
    // RFC 8032 §7.4, Blank, 1 octet, 1 octet with context, and 11 octets.
    let vectors = [
        (
            "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3\
             528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
            "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778\
             edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
            "",
            "",
            "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f\
             2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a\
             9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4db\
             b61149f05a7363268c71d95808ff2e652600",
        ),
        (
            ONE_OCTET_SEED,
            ONE_OCTET_PUBLIC,
            "03",
            "",
            "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f435\
             2541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cb\
             cee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0f\
             f3348ab21aa4adafd1d234441cf807c03a00",
        ),
        (
            ONE_OCTET_SEED,
            ONE_OCTET_PUBLIC,
            "03",
            "666f6f",
            "d4f8f6131770dd46f40867d6fd5d5055de43541f8c5e35abbcd001b32a89f7d2\
             151f7647f11d8ca2ae279fb842d607217fce6e042f6815ea000c85741de5c8da\
             1144a6a1aba7f96de42505d7a7298524fda538fccbbb754f578c1cad10d54d0d\
             5428407e85dcbc98a49155c13764e66c3c00",
        ),
        (
            "cd23d24f714274e744343237b93290f511f6425f98e64459ff203e8985083ffd\
             f60500553abc0e05cd02184bdb89c4ccd67e187951267eb328",
            "dcea9e78f35a1bf3499a831b10b86c90aac01cd84b67a0109b55a36e9328b1e3\
             65fce161d71ce7131a543ea4cb5f7e9f1d8b00696447001400",
            "0c3e544074ec63b0265e0c",
            "",
            "1f0a8888ce25e8d458a21130879b840a9089d999aaba039eaf3e3afa090a09d3\
             89dba82c4ff2ae8ac5cdfb7c55e94d5d961a29fe0109941e00b8dbdeea6d3b05\
             1068df7254c0cdc129cbe62db2dc957dbb47b51fd3f213fb8698f064774250a5\
             028961c9bf8ffd973fe5d5c206492b140e00",
        ),
    ];

    for (seed, public, message, context, signature) in vectors {
        let signing = SigningKey::from_bytes(&decode(seed));
        let verifying = VerifyingKey::from_bytes(&decode(public)).unwrap();
        let message = decode_vec(message);
        let context = decode_vec(context);
        let expected = Signature::from_bytes(&decode(signature));

        assert_eq!(signing.verifying_key(), verifying);
        assert_eq!(signing.sign_with_context(&message, &context), Ok(expected));
        assert_eq!(
            verifying.verify_with_context(&message, &context, &expected),
            Ok(())
        );
        if context.is_empty() {
            assert_eq!(signing.sign(&message), expected);
            assert_eq!(verifying.verify(&message, &expected), Ok(()));
            assert_eq!(verifying.verify_strict(&message, &expected), Ok(()));
        }
    }
}

#[test]
fn rfc8032_ed448ph_vectors() {
    // RFC 8032 §7.5, TEST abc with empty context and with context "foo".
    let signing = SigningKey::from_bytes(&decode(
        "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42\
         ef7822e0d5104127dc05d6dbefde69e3ab2cec7c867c6e2c49",
    ));
    let verifying = VerifyingKey::from_bytes(&decode(
        "259b71c19f83ef77a7abd26524cbdb3161b590a48f7d17de3ee0ba9c52beb743\
         c09428a131d6b1b57303d90d8132c276d5ed3d5d01c0f53880",
    ))
    .unwrap();
    assert_eq!(signing.verifying_key(), verifying);

    let vectors = [
        (
            &b""[..],
            "822f6901f7480f3d5f562c592994d9693602875614483256505600bbc281ae38\
             1f54d6bce2ea911574932f52a4e6cadd78769375ec3ffd1b801a0d9b3f4030cd\
             433964b6457ea39476511214f97469b57dd32dbc560a9a94d00bff07620464a3\
             ad203df7dc7ce360c3cd3696d9d9fab90f00",
        ),
        (
            &b"foo"[..],
            "c32299d46ec8ff02b54540982814dce9a05812f81962b649d528095916a2aa48\
             1065b1580423ef927ecf0af5888f90da0f6a9a85ad5dc3f280d91224ba9911a3\
             653d00e484e2ce232521481c8658df304bb7745a73514cdb9bf3e15784ab7128\
             4f8d0704a608c54a6b62d97beb511d132100",
        ),
    ];

    for (context, signature) in vectors {
        let expected = Signature::from_bytes(&decode(signature));
        assert_eq!(signing.sign_prehashed(b"abc", context), Ok(expected));
        assert_eq!(
            verifying.verify_prehashed(b"abc", context, &expected),
            Ok(())
        );
        assert_eq!(
            verifying.verify_with_context(b"abc", context, &expected),
            Err(Error::InvalidSignature),
        );
    }
}

#[test]
fn debug_redaction_and_zeroize_on_drop() {
    fn zeroizes_on_drop<T: ZeroizeOnDrop>(_: &T) {}
    let signing = SigningKey::from_bytes(&decode(ONE_OCTET_SEED));
    zeroizes_on_drop(&signing);
    assert_eq!(format!("{signing:?}"), "SigningKey(..)");
    assert_eq!(format!("{:?}", EdwardsPoint::BASEPOINT), "EdwardsPoint(..)");
}

#[test]
fn rejects_noncanonical_points() {
    let mut noncanonical_y = [0xff; 57];
    noncanonical_y[28] = 0xfe; // y = p
    noncanonical_y[56] = 0;
    let mut above_p = noncanonical_y;
    above_p[28] = 0xff;
    let mut unused_bits = EdwardsPoint::BASEPOINT.compress().0;
    unused_bits[56] |= 0x41;
    let mut negative_zero = EdwardsPoint::IDENTITY.compress().0;
    negative_zero[56] = 0x80;
    let mut nonsquare = [0; 57];
    nonsquare[0] = 2;

    let signing = SigningKey::from_bytes(&decode(ONE_OCTET_SEED));
    let verifying = signing.verifying_key();
    let bytes = signing.sign(b"message").to_bytes();
    for invalid in [
        noncanonical_y,
        above_p,
        unused_bits,
        negative_zero,
        nonsquare,
    ] {
        assert!(bool::from(
            CompressedEdwardsY(invalid).decompress().is_none()
        ));
        assert_eq!(
            VerifyingKey::from_bytes(&invalid),
            Err(Error::InvalidPublicKey)
        );

        let mut signature = bytes;
        signature[..57].copy_from_slice(&invalid);
        let signature = Signature::from_bytes(&signature);
        assert_eq!(
            verifying.verify(b"message", &signature),
            Err(Error::InvalidSignature)
        );
        assert_eq!(
            verifying.verify_strict(b"message", &signature),
            Err(Error::InvalidSignature)
        );
    }
}

#[test]
fn rejects_noncanonical_signature_scalars() {
    let signing = SigningKey::from_bytes(&decode(ONE_OCTET_SEED));
    let verifying = signing.verifying_key();
    let bytes = signing.sign(b"message").to_bytes();

    let q = decode::<56>(GROUP_ORDER_HEX);
    let mut plus_order = bytes;
    plus_order[57..113].copy_from_slice(&add_le_56(&bytes[57..113], &q));
    let mut exactly_order = bytes;
    exactly_order[57..113].copy_from_slice(&q);
    let mut extra_byte = bytes;
    extra_byte[113] = 1;
    for invalid in [plus_order, exactly_order, extra_byte] {
        let signature = Signature::from_bytes(&invalid);
        assert_eq!(
            verifying.verify(b"message", &signature),
            Err(Error::InvalidSignature)
        );
        assert_eq!(
            verifying.verify_strict(b"message", &signature),
            Err(Error::InvalidSignature)
        );
    }
}

#[test]
fn rejects_message_signature_and_context_changes() {
    let signing = SigningKey::from_bytes(&decode(ONE_OCTET_SEED));
    let verifying = signing.verifying_key();
    let signature = signing.sign(b"message");
    assert_eq!(
        verifying.verify(b"messages", &signature),
        Err(Error::InvalidSignature)
    );
    let mut bytes = signature.to_bytes();
    bytes[57] ^= 1;
    assert_eq!(
        verifying.verify(b"message", &Signature::from_bytes(&bytes)),
        Err(Error::InvalidSignature),
    );

    let context = [0x42; 255];
    let signature = signing.sign_with_context(b"message", &context).unwrap();
    assert_eq!(
        verifying.verify_with_context(b"message", &context, &signature),
        Ok(())
    );
    assert_eq!(
        verifying.verify_with_context(b"message", &context[..254], &signature),
        Err(Error::InvalidSignature),
    );
    let ph_signature = signing.sign_prehashed(b"message", &context).unwrap();
    assert_eq!(
        verifying.verify_prehashed(b"message", &context, &ph_signature),
        Ok(())
    );
    assert_eq!(
        verifying.verify_prehashed(b"message", &context[..254], &ph_signature),
        Err(Error::InvalidSignature),
    );

    let too_long = [0x42; 256];
    assert_eq!(
        signing.sign_with_context(b"message", &too_long),
        Err(Error::ContextTooLong)
    );
    assert_eq!(
        signing.sign_prehashed(b"message", &too_long),
        Err(Error::ContextTooLong)
    );
    assert_eq!(
        verifying.verify_with_context(b"message", &too_long, &signature),
        Err(Error::ContextTooLong),
    );
    assert_eq!(
        verifying.verify_prehashed(b"message", &too_long, &ph_signature),
        Err(Error::ContextTooLong),
    );
}

#[test]
fn cofactored_verification_and_strict_verification() {
    let base = EdwardsPoint::BASEPOINT;
    let order_four = CompressedEdwardsY([0; 57]).decompress().unwrap();
    let order_two = order_four.double();
    assert_ne!(order_two, EdwardsPoint::IDENTITY);
    assert_eq!(order_two.double(), EdwardsPoint::IDENTITY);

    // A has small order, so R = B and S = 1 satisfy the cofactored equation.
    let mut bytes = [0; 114];
    bytes[..57].copy_from_slice(&base.compress().0);
    bytes[57] = 1;
    let signature = Signature::from_bytes(&bytes);
    for point in [EdwardsPoint::IDENTITY, order_two, order_four, -order_four] {
        let key = VerifyingKey::from_bytes(&point.compress().0).unwrap();
        assert!(!key.is_strict_key());
        assert_eq!(key.verify(b"cofactor", &signature), Ok(()));
        assert_eq!(
            key.verify_strict(b"cofactor", &signature),
            Err(Error::InvalidPublicKey)
        );
    }

    // Here A = B and R = B + T, where T has order two. S is (1 + k) mod q
    // with k computed independently from the RFC 8032 SHAKE256 transcript.
    bytes[..57].copy_from_slice(&(base + order_two).compress().0);
    bytes[57..].copy_from_slice(&decode::<57>(
        "210de25ea43827e8a822ed19fe7455274845453ea4b3db5463b1967cfb6404a3\
         cdacf8051bd95bce437a5e488375c69403d6811d3798e51600",
    ));
    let signature = Signature::from_bytes(&bytes);
    let key = VerifyingKey::from_bytes(&base.compress().0).unwrap();
    assert!(key.is_strict_key());
    assert_eq!(key.verify(b"cofactor", &signature), Ok(()));
    assert_eq!(
        key.verify_strict(b"cofactor", &signature),
        Err(Error::InvalidSignature)
    );

    // Mixed-order public keys (prime-order + nontrivial torsion) must be rejected
    // by verify_strict so the challenge reduction modulo q cannot alter torsion.
    for mixed in [base + order_two, base + order_four, base - order_four] {
        let mixed_key = VerifyingKey::from_bytes(&mixed.compress().0).unwrap();
        assert!(!mixed_key.is_strict_key());
        assert_eq!(
            mixed_key.verify_strict(b"cofactor", &signature),
            Err(Error::InvalidPublicKey)
        );
    }
}
