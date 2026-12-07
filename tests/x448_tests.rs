mod common;

use common::decode;
use curve448::{
    MontgomeryPoint, SharedSecret, X448_BASEPOINT_BYTES, diffie_hellman, x448, x448_base,
};

#[test]
fn rfc7748_single_calls() {
    let vectors = [
        (
            "3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121\
             700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3",
            "06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9\
             814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086",
            "ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239f\
             e14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f",
        ),
        (
            "203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c5\
             38345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f",
            "0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b\
             165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db",
            "884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7\
             ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d",
        ),
    ];
    for (scalar, u, expected) in vectors {
        let (scalar, u, expected) = (decode(scalar), decode(u), decode(expected));
        assert_eq!(x448(&scalar, &u), expected);
        assert_eq!(MontgomeryPoint(u).mul_clamped(&scalar).0, expected);
    }
}

#[test]
fn rfc7748_iterations() {
    let mut k = X448_BASEPOINT_BYTES;
    let mut u = X448_BASEPOINT_BYTES;
    (k, u) = (x448(&k, &u), k);
    assert_eq!(
        k,
        decode(
            "3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a\
             4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113"
        ),
    );

    for _ in 1..1_000 {
        (k, u) = (x448(&k, &u), k);
    }
    assert_eq!(
        k,
        decode(
            "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4\
             af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38"
        ),
    );
}

#[test]
fn rfc7748_diffie_hellman() {
    let alice = decode(
        "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d\
         d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b",
    );
    let bob = decode(
        "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d\
         6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d",
    );
    let alice_public = MontgomeryPoint(decode(
        "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c\
         22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0",
    ));
    let bob_public = MontgomeryPoint(decode(
        "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430\
         27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609",
    ));
    let shared = decode(
        "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b\
         b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d",
    );

    assert_eq!(x448_base(&alice), alice_public.0);
    assert_eq!(x448_base(&bob), bob_public.0);
    assert_eq!(
        Option::<SharedSecret>::from(diffie_hellman(&alice, &bob_public)).map(|s| s.to_bytes()),
        Some(shared),
    );
    assert_eq!(
        Option::<SharedSecret>::from(diffie_hellman(&bob, &alice_public)).map(|s| s.to_bytes()),
        Some(shared),
    );
    assert_eq!(format!("{alice_public:?}"), "MontgomeryPoint(..)");
    assert_eq!(
        format!("{:?}", diffie_hellman(&alice, &bob_public).unwrap()),
        "SharedSecret(..)",
    );
}

#[test]
fn rejects_low_order_inputs() {
    let mut one = [0; 56];
    one[0] = 1;
    let mut p = [0xff; 56];
    p[28] = 0xfe;
    let mut p_minus_one = p;
    p_minus_one[0] = 0xfe;
    let mut p_plus_one = [0; 56];
    p_plus_one[28..].fill(0xff);

    let scalar = [0x42; 56];
    for u in [[0; 56], one, p_minus_one, p, p_plus_one] {
        let point = MontgomeryPoint(u);
        assert_eq!(x448(&scalar, &point.0), [0; 56]);
        assert!(bool::from(diffie_hellman(&scalar, &point).is_none()));
    }
}

#[test]
fn accepts_noncanonical_inputs() {
    let mut p_plus_five = [0; 56];
    p_plus_five[0] = 4;
    p_plus_five[28..].fill(0xff);
    let mut two_224_minus_one = [0; 56];
    two_224_minus_one[..28].fill(0xff);
    let mut p_plus_two_224_minus_one = [0xff; 56];
    p_plus_two_224_minus_one[0] = 0xfe;
    let mut two_224 = [0; 56];
    two_224[28] = 1;

    let scalar = [0x42; 56];
    assert_eq!(
        x448(&scalar, &p_plus_five),
        x448(&scalar, &X448_BASEPOINT_BYTES)
    );
    assert_eq!(
        x448(&scalar, &p_plus_two_224_minus_one),
        x448(&scalar, &two_224_minus_one),
    );

    // 2^448 - 1 reduces to 2^224 mod p and yields a nonzero secret.
    let max = MontgomeryPoint([0xff; 56]);
    let expected = x448(&scalar, &two_224);
    assert_ne!(expected, [0; 56]);
    assert_eq!(x448(&scalar, &max.0), expected);
    assert_eq!(
        Option::<SharedSecret>::from(diffie_hellman(&scalar, &max)).map(|s| s.to_bytes()),
        Some(expected),
    );
}
