//! Precomputed affine multiples of the Edwards448 basepoint.

use super::{AffinePoint, EdwardsPoint, FieldElement};

// Entry [c][m] adds the powers 2^(112*c + 28*k) of the basepoint
// for each set bit k of m. Coordinates are canonical radix-2^56 limbs.
#[rustfmt::skip]
pub(super) static BASEPOINT_COMB: [[AffinePoint; 16]; 4] = [
    [
        AffinePoint::IDENTITY,
        AffinePoint { x: EdwardsPoint::BASEPOINT.x, y: EdwardsPoint::BASEPOINT.y },
        AffinePoint {
            x: FieldElement([
                0xf0_2768_5793_af5f, 0x57_7747_9497_fa4c, 0x74_9403_116e_41fe, 0xf9_be16_4019_2b6a,
                0x7d_ba5f_3537_d7d2, 0x2f_ae33_645b_b288, 0xec_efe8_23c4_8545, 0x0b_45b1_1c94_9098,
            ]),
            y: FieldElement([
                0x2a_baaf_4075_72ea, 0xc9_f96f_d58f_fa06, 0xb2_a81e_da74_6ad2, 0x3a_2973_a59f_2838,
                0x5e_662f_ab89_6752, 0x19_7537_cd00_8031, 0x22_e8e2_4fc9_ffd2, 0x3b_e85b_cb05_5e82,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x95_3d33_684a_6cd2, 0x01_2675_1b59_6d88, 0x28_6e10_ec90_a9c6, 0x55_b16b_0017_c322,
                0x98_34ad_ddec_4259, 0x49_0788_9616_3ca2, 0x6b_8a28_c5be_8a2d, 0x9c_ed8a_f991_7952,
            ]),
            y: FieldElement([
                0x09_1a4d_d408_afeb, 0x5b_1ce7_b0cd_1fd0, 0x52_a2a9_5bb7_4768, 0xdc_d5f1_594c_739e,
                0xdc_ddee_e8a1_cff0, 0xb7_06af_2afa_da58, 0x18_3ca8_b3bd_62cd, 0xf6_25d8_410e_6eea,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x78_c6f1_3528_af6f, 0x00_01fe_294b_74d9, 0xae_7742_501a_ab44, 0x7c_be93_7ef0_039c,
                0xaf_3e4f_00fa_2a67, 0xe2_8175_fda1_378e, 0x72_adee_d8cc_d90e, 0x16_a8ce_100a_f22f,
            ]),
            y: FieldElement([
                0x69_fae1_7cbf_63dd, 0x67_8617_29e3_9e26, 0xe9_2b3d_5f82_7a18, 0x4d_75e4_1840_3682,
                0x01_a4fd_9905_6a79, 0x89_efb2_d200_08f5, 0xa2_f691_8b78_ff15, 0xf4_1c87_0a34_37f5,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xb0_042a_d066_ed8c, 0x26_0541_1866_2529, 0xed_1a41_546d_53fa, 0xf9_dbfe_e7ed_6c6f,
                0x6e_942c_935b_7335, 0x1a_5b3e_568d_4081, 0x6c_3728_62b4_e411, 0x2c_6cf7_9794_0895,
            ]),
            y: FieldElement([
                0x6f_62ee_beb3_177a, 0x00_6b2a_9559_5d48, 0xee_fe74_0ecf_93d7, 0xeb_3e24_1df0_93b9,
                0x5e_00d4_5552_3427, 0x99_731a_c604_122e, 0xcd_2e1d_cb0f_af2e, 0xf7_a117_17cd_5d83,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x5f_5b58_4486_e37c, 0x38_cdd5_d4ec_052e, 0x3f_a0aa_d7a1_de4a, 0x62_fab0_f37a_554e,
                0xfe_e46c_be77_2853, 0x82_082e_fa0d_a96b, 0x92_00fa_6b60_c150, 0x1c_0502_7f95_1345,
            ]),
            y: FieldElement([
                0xff_1ff4_8630_e6a3, 0xb1_77f2_69d1_e9c4, 0x7a_4929_ea37_7adb, 0x42_a7e7_3bb3_5dc4,
                0x6c_d9b1_6495_791d, 0x3b_14e8_9c68_d98c, 0xaa_6153_9bcf_2eed, 0x92_f340_4224_1599,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x32_b915_529b_60ae, 0xeb_5d30_2e4a_d891, 0x97_5f28_d0b6_7b0b, 0xec_a747_3b8c_fa05,
                0x56_9266_23c8_ec86, 0x6b_e267_e93e_20aa, 0x79_d689_52f5_95be, 0x9a_973e_30bc_8cf8,
            ]),
            y: FieldElement([
                0x57_00b9_d3a3_cccb, 0xf7_3beb_28bf_4b46, 0xfe_23b0_0ced_49e0, 0xd5_0f78_94b1_42c5,
                0xeb_29f3_6513_cbdb, 0x36_5809_ee1f_1fb5, 0xa0_d460_0b92_39ab, 0x17_2b63_7df4_8b82,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xc5_c06b_c3a2_f1d9, 0xe8_b4fa_a3e0_6ef2, 0xb3_fa6e_ea01_c05f, 0x56_f01c_531d_b70e,
                0x6a_bdbe_0534_6fdb, 0x48_67c7_aa89_5ca4, 0x10_2c8c_2398_e8b5, 0x8c_4962_d8d7_bdf5,
            ]),
            y: FieldElement([
                0x3e_cf0f_c958_e360, 0x2e_df2e_7878_7a14, 0xd6_ddce_1725_9fe4, 0x91_a3ab_6cdf_b970,
                0xc1_a936_67b6_7ba7, 0xcc_ab1a_c9ad_5704, 0xdf_a846_079e_4d5c, 0xd6_511d_9e20_0197,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x0b_5089_6b8e_da89, 0x26_b25a_fbde_a363, 0x08_cbab_83f7_1e5e, 0x07_b90e_d051_9ff1,
                0x61_562e_893a_0729, 0x72_a783_076f_b659, 0xab_5b11_0236_e7d0, 0x0d_ffc0_c313_3ce0,
            ]),
            y: FieldElement([
                0xb2_dd6d_47ac_06b1, 0x69_cc44_14eb_36cb, 0xe6_3c69_b50d_d07f, 0x58_877d_d4e9_ba89,
                0xb7_8d59_c2ba_82a4, 0x8a_5c24_41a3_71a4, 0x49_f87d_c7d5_8d9b, 0x89_99cc_78d0_16a2,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xe8_15f9_7415_f61e, 0x6b_6d74_3b04_3129, 0x26_2a23_2923_7392, 0xc3_9081_964a_c16d,
                0x92_edfe_68b6_b18c, 0x73_8cc7_4e8e_9071, 0x9f_97b6_ea2f_93e0, 0xea_a96e_2555_9d44,
            ]),
            y: FieldElement([
                0x52_44c8_c4d1_e4dd, 0xf1_bf4b_8458_cbd6, 0x6c_6125_29a5_8221, 0x62_3de0_c0b2_6950,
                0xed_cb03_b5d7_4fc8, 0xd0_bd86_dd16_f724, 0x71_784c_1ce0_8827, 0x5c_680f_2510_7e1c,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xf3_60fc_09f2_84a7, 0x0b_4111_3898_fdab, 0x49_6c02_d281_a274, 0x7b_3da0_67d3_feb4,
                0xfd_2167_d732_5060, 0x46_1fad_1b7e_e8bb, 0x69_e43e_8643_efc1, 0x97_f395_1881_08b0,
            ]),
            y: FieldElement([
                0x98_9a7b_813d_b9ba, 0x0b_a2cd_b3ed_d08f, 0xb7_e948_1973_23a8, 0xf0_e899_3074_124e,
                0xe2_24d6_1581_576e, 0x45_94f8_75d0_047f, 0xd7_5a30_f626_dac8, 0x77_e3b0_89f6_68aa,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x82_585a_51c3_c197, 0x3a_e057_e8a0_c62a, 0xbe_a434_2164_4a5e, 0xe9_3fc8_d89b_ca90,
                0xff_3ed7_f29b_9286, 0x44_41e9_9deb_92fd, 0x36_8b02_c822_3a51, 0xe5_b4df_384c_0778,
            ]),
            y: FieldElement([
                0x12_ca6d_bad7_bc03, 0xff_dc32_8082_9b76, 0x54_bb08_946c_314c, 0x2c_afc6_dda1_f765,
                0x74_495f_27f3_74c9, 0xd4_4212_672e_5744, 0x0d_155b_7bc5_ac65, 0xa6_b854_8cde_6259,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xbd_6191_dfc4_72c2, 0xe3_b47b_6a8f_e80f, 0x00_3c2a_422f_2f3b, 0x51_aac1_a4da_491c,
                0xf7_15c3_300a_416c, 0x7a_3d3a_256c_cf23, 0x89_a43d_ee05_487c, 0xd1_9528_4a70_3ad3,
            ]),
            y: FieldElement([
                0xfb_047c_8e6d_d67c, 0x1d_76db_14e5_d573, 0x94_ae76_2650_fb65, 0xab_933d_12f4_66a8,
                0xf0_31f0_f1a5_4b6d, 0xae_f9bb_8782_7481, 0xf5_4d5c_644c_82e9, 0x4a_1cb3_452d_b946,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xd1_405d_f64e_ec31, 0xfe_97f3_a1f1_54a0, 0xf2_2483_ef87_ab3b, 0x6a_e373_25b3_d911,
                0x1b_4513_ab21_ba5c, 0xd6_3908_5690_2f3f, 0x3f_2952_d55e_7ec7, 0xa3_c836_ff71_0b3c,
            ]),
            y: FieldElement([
                0x0f_6afd_fbfd_806f, 0x36_b701_ba7f_216b, 0x7a_23b0_1092_acef, 0xef_8721_dc8e_bb50,
                0xb9_de08_8f2b_5ef6, 0xe3_e712_9649_68e8, 0x9a_87a5_489a_f480, 0x96_0d20_714c_18c5,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x2f_c6ff_428d_7e93, 0x9a_6133_312e_3010, 0xf3_1173_a7f0_c63d, 0xfb_6eee_f2c2_f0cd,
                0xf0_93dd_5db1_a594, 0xef_6438_4b44_a13a, 0xa3_9394_aa95_b70f, 0x14_4635_f42a_4987,
            ]),
            y: FieldElement([
                0x69_ec0e_d4e7_5338, 0xde_1bc9_99e5_06f0, 0xea_bc4d_4c9e_341d, 0x5a_60e2_742b_1d17,
                0x24_52a1_2434_71a6, 0xeb_7994_6fcf_785b, 0x37_40d9_ec4e_692f, 0xe8_00b4_e7e2_9609,
            ]),
        },
    ],
    [
        AffinePoint::IDENTITY,
        AffinePoint {
            x: FieldElement([
                0x00_7981_7464_238e, 0x21_1030_20d3_81ca, 0x1c_c4c6_ed9f_01b5, 0x5e_35dc_55a1_31b1,
                0xb6_1848_d069_44eb, 0x83_792a_0296_31a3, 0xbe_1017_fafc_a0dd, 0x70_aaa0_1782_fcbb,
            ]),
            y: FieldElement([
                0xc6_3b7a_0999_45e7, 0xe9_164e_cc44_86c1, 0xb1_33e3_5885_f2c1, 0x18_6f0d_3c99_ae02,
                0x2f_ca49_22bf_53e6, 0xf9_22aa_248a_02bc, 0x4f_e649_00dd_3dca, 0xe8_c313_ff6a_8207,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x24_ee23_bcf1_bcec, 0x22_f3b4_6350_2eb3, 0x13_aca3_fa3c_0100, 0xda_9f67_20bd_f1be,
                0x8b_2c7c_975e_386d, 0xaa_b482_1692_0802, 0xc4_2433_0bbd_ac1b, 0x18_8c08_0f92_7a99,
            ]),
            y: FieldElement([
                0x80_c168_2bf7_65cc, 0xe9_1bff_0216_d131, 0x4a_703a_fda0_7e50, 0x08_8d04_066c_e823,
                0xbc_451f_6f94_cdc9, 0x48_92c4_44ec_a9a6, 0x90_5f6a_f406_4523, 0xc9_c0ea_3f1e_ced4,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x14_0fa1_a514_d0b8, 0xbc_ce7a_0dbe_7b20, 0xe4_214f_3a5c_8690, 0xd8_5bab_66e2_4c3f,
                0xeb_4f8c_e78b_bcb2, 0x07_ee67_f85e_17ad, 0x5a_f77f_8cfa_ffd1, 0x8c_8746_2cc6_7f62,
            ]),
            y: FieldElement([
                0xe5_5501_4c49_4bde, 0x7c_2d25_c1c8_0f22, 0x8a_8c99_0fac_d929, 0xef_8b8b_62ff_30c0,
                0xd5_a38f_ed38_e352, 0x37_5f18_361a_9c17, 0x7b_277b_a87b_c6c8, 0x5e_013e_e8fc_ec44,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xf3_1f53_ffa0_459e, 0xf8_742a_1315_cd6b, 0xab_e2f5_0ae6_4e97, 0xbd_7874_19b9_da48,
                0x45_21a3_351e_526e, 0xfa_0593_5e10_ba45, 0x5c_947e_1e8f_903c, 0x0a_a47d_15a7_54ee,
            ]),
            y: FieldElement([
                0xb2_849e_fd81_4825, 0x9c_2a5d_25c9_968d, 0x24_dbb2_604e_634c, 0x33_f3a4_cdb3_8194,
                0xe0_4f60_9c8a_2b6b, 0xca_efd8_eabb_bfdb, 0x68_3119_a404_498b, 0x24_ab7a_98b2_1cbd,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xee_00d7_a0f2_805c, 0xd2_5ac0_ba4c_f530, 0xef_463a_bac3_d62f, 0x04_d8ae_6942_772a,
                0xa8_c8ca_093f_62d7, 0x68_19a5_da8b_d7de, 0x2a_27e4_ffbf_30b3, 0x39_bf60_b874_2a28,
            ]),
            y: FieldElement([
                0x2f_36fd_9a34_ac0b, 0x6c_7d7b_3db0_1118, 0x96_234e_c538_6d76, 0x93_b238_c6e9_c50b,
                0x69_704c_46ea_4f03, 0x3e_8eb9_b399_218d, 0xb1_fa85_ab04_7220, 0xa3_2f3c_646b_3c17,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xf5_5387_cbc5_5467, 0x86_fca2_2d32_7d93, 0x24_9d63_110d_8cac, 0xf3_082f_0a7c_f60f,
                0x98_95f5_c415_f86b, 0x34_9a49_0025_41c6, 0xb8_5bd5_0512_21fa, 0xc2_0ec1_3e55_7983,
            ]),
            y: FieldElement([
                0x80_aba1_9149_9f4f, 0xd1_d4d4_45cd_dfd2, 0xeb_501d_2c2f_81a9, 0x1d_39b1_0abc_91ec,
                0x79_6b9d_090d_d91e, 0x5d_800c_d4c4_6a69, 0xe9_2646_99b4_0bc1, 0x45_ccd9_ba68_9da2,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x2d_525a_ec88_b366, 0xa1_97d3_534b_ec0f, 0x52_d375_db99_4301, 0x80_f461_75b7_66c1,
                0xe2_dff6_65df_1f4b, 0x85_12fc_8821_c908, 0x3b_5963_8bd4_7aba, 0x57_816f_4b1f_b9ea,
            ]),
            y: FieldElement([
                0xbe_8b32_1317_673e, 0x10_0ff6_e986_751c, 0x9b_84b0_f7da_9628, 0xe4_deb5_6888_9914,
                0x82_9d64_fa2e_275b, 0xd1_f3a8_7d2b_6f01, 0xb1_6727_b548_d5ed, 0xac_984b_dff6_583d,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x74_1c75_bcec_9c04, 0x7f_18e8_ea39_98fb, 0x2f_0f89_2574_a4a8, 0x42_6890_0042_cad1,
                0x12_c87e_2213_2c27, 0x73_4676_9afb_0376, 0x0a_16e7_547a_0e84, 0xaa_48f9_95c3_552a,
            ]),
            y: FieldElement([
                0x30_e29c_d521_21aa, 0x00_3629_89d3_253b, 0xc6_d854_41be_1482, 0xc4_d27e_3390_7def,
                0x68_ebdd_ea71_c5a3, 0xbd_8a36_a584_409e, 0x60_9f27_bee5_c598, 0x34_1f52_4a53_84fc,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xb8_068f_d811_0e7c, 0x03_180a_90f6_8607, 0x25_0700_617e_52bf, 0xf1_5e67_bd6b_3ec3,
                0x50_aae2_2aad_06b7, 0xd5_39f2_4c8a_9b3d, 0x30_ac42_f3cf_7b12, 0x88_b4a7_ae03_6fa4,
            ]),
            y: FieldElement([
                0x08_4fb4_582b_869c, 0x71_58c9_0044_133e, 0xaf_10d6_c70b_1a36, 0x37_9b90_a5ef_3b3b,
                0x45_7875_d373_e3b0, 0x03_1eb2_8ff9_9c77, 0x13_f7f6_170b_2f27, 0xa8_319a_6729_abd8,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xff_f780_7c61_dbfc, 0x0f_4353_9b92_76d5, 0x5a_7c6d_3742_28fe, 0x0a_f1c3_df78_c408,
                0xd4_cfd3_92ed_0d56, 0x89_efe7_0e65_b29d, 0xed_e07e_c100_3164, 0x4a_0b0c_4fe9_bded,
            ]),
            y: FieldElement([
                0xb5_987f_be62_3ba4, 0x87_282f_0e8b_f78b, 0xa7_32c7_e16c_6f98, 0x15_c110_29f6_6e02,
                0x1d_2672_695d_163e, 0x95_f432_42c3_42e8, 0x09_fcde_035b_fb7c, 0x76_d150_5e18_9ad2,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xf7_6939_7b84_0fcb, 0x8f_1ca5_9dce_710a, 0x03_b356_7b12_1916, 0x79_29b0_ea61_7a66,
                0x83_ff2e_b677_1681, 0x21_2d33_9d2a_489d, 0xac_2eae_4d72_773a, 0xae_e89f_e1bc_11ac,
            ]),
            y: FieldElement([
                0x81_ae6f_e51a_025f, 0x90_227f_153f_caf0, 0x6f_4330_8126_fd4e, 0x40_3344_4d38_43ad,
                0x4d_ee48_a7b5_74dc, 0xd0_e778_dd89_ad43, 0x4b_5641_47a5_a6cb, 0x18_fd2a_041d_0cf0,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x6e_91d4_bd8a_9a8d, 0xab_790a_f700_98dd, 0xca_4883_2876_d9d8, 0x38_be89_fcdc_bc8a,
                0x69_57c2_b18d_8f86, 0x81_8132_4717_b526, 0xbd_1f6e_ae60_0116, 0xf9_9c68_7e77_7dd0,
            ]),
            y: FieldElement([
                0xd2_1259_5d67_ff9d, 0xbd_64df_0bd3_9a20, 0xaf_e034_94de_6ffb, 0x0c_0b40_0dd3_9d5b,
                0x4f_6a06_3036_a70a, 0x91_5d0a_1061_2199, 0x26_2526_e45a_c833, 0x70_492e_bb46_c24f,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x7c_0855_e83a_7a90, 0x06_bff0_a1f8_69cd, 0x3e_4dd9_322a_b65d, 0xcd_c112_45c9_afc7,
                0x39_b851_002e_ae46, 0x61_28b0_e953_c567, 0x46_ab83_8321_eb58, 0x8e_e532_f579_4ed9,
            ]),
            y: FieldElement([
                0x05_bac3_8289_319f, 0x20_57e2_7575_dedb, 0x79_d1ee_d393_95e8, 0x9e_8c89_eb51_43a1,
                0x1c_5cfe_7984_90b4, 0x8e_1f0b_e0a0_2881, 0xac_64e1_49e4_6402, 0x95_9dbd_b59e_cdf3,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x6e_7986_f790_362a, 0x34_785a_86c5_bc51, 0x4e_f960_fecc_a817, 0xfe_bdc8_6e21_fc6a,
                0xf0_5490_954d_18ab, 0xcd_33cf_03ff_73d4, 0x6a_e9c8_e6b3_011d, 0xc4_38df_c29e_6545,
            ]),
            y: FieldElement([
                0x64_45a3_25e6_38f1, 0xcd_afad_26f9_adf2, 0xba_1222_68a8_7d5d, 0x6f_0648_a823_1dbc,
                0xd9_fc55_36e0_985f, 0x44_5a5c_cb4e_0cf6, 0x64_cdd4_195d_ae2a, 0x4e_f710_cd66_0d91,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x6c_6509_aa88_c59c, 0xc4_6fcf_1d30_16b5, 0x66_d7e4_b698_bd8a, 0x7d_efcb_e4b8_aee8,
                0xf6_0d42_7d1a_bc8c, 0x27_3d2d_b35c_c2e7, 0x56_a007_2eeb_6799, 0x2a_b06c_aa23_cdb8,
            ]),
            y: FieldElement([
                0x62_95d9_33b7_7490, 0x0a_8d5c_9fbc_e1d9, 0xe9_87dd_da01_48fb, 0x93_4c1c_c1e4_da78,
                0x74_e0df_d941_7516, 0x98_b729_dc54_1578, 0x09_6a01_aa0d_0da8, 0x43_95d5_cc66_ae44,
            ]),
        },
    ],
    [
        AffinePoint::IDENTITY,
        AffinePoint {
            x: FieldElement([
                0xa7_ea98_9917_80c7, 0x04_e4ec_cd24_76b6, 0x0a_f9f5_8c49_4b68, 0xe0_f269_fdee_64fd,
                0x85_a61f_6021_bd26, 0xc2_65c3_5b5d_284b, 0x58_755e_a377_5afd, 0x61_7f17_42ec_f2c6,
            ]),
            y: FieldElement([
                0x50_109e_25ec_556a, 0x23_5366_bfd5_7e39, 0x7b_3c97_644b_6b2e, 0xf7_f9e8_2b2b_7b9c,
                0xb6_196a_b0ec_6409, 0x88_f1d1_60a2_0d9e, 0xe3_be3b_4586_f761, 0x99_83c2_6e26_395d,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x46_9fa9_7e9c_ee33, 0xd0_d886_6826_5f92, 0xfc_4032_77d2_81c0, 0xfc_7259_94cb_16ae,
                0x8d_35d5_b263_9872, 0x7b_16d7_173e_ccd2, 0x17_4a8c_554c_f94a, 0x03_7e94_f88d_30a6,
            ]),
            y: FieldElement([
                0x18_063d_2e40_3563, 0xd5_bdf5_09aa_c41a, 0x4b_5d26_dd21_3e30, 0xb8_2431_7340_318e,
                0x2f_3cb6_1c03_f0a7, 0x9f_6d5f_e5d5_e96e, 0x74_1756_8f79_0d81, 0xea_82b4_c67e_c3f4,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x64_86e0_161c_8682, 0x3c_d670_fb5c_32bc, 0x58_5ade_403f_c495, 0xeb_a372_923c_c4d8,
                0xcd_2d93_600d_bbe9, 0x79_b27a_dd54_b868, 0x87_2042_e7f2_528c, 0xa6_ba45_c491_2d28,
            ]),
            y: FieldElement([
                0xa3_b643_b281_678a, 0xfb_6016_0cd4_1d0c, 0xb4_7a67_171d_2efc, 0xcc_f71b_6513_b93a,
                0x6b_3f13_15fa_b7b6, 0xed_e27f_21a1_b014, 0x2a_677f_ebef_4aaa, 0x3a_c7ab_eb6b_223f,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x2f_e182_d4dd_c8a8, 0x88_d6e7_9ac0_56bf, 0xc3_ff2d_10e4_1e4e, 0x32_ec7f_92c3_679f,
                0x35_61f0_94e6_1051, 0x45_53f5_a6c6_250a, 0x2b_765e_fdd2_5c5b, 0xe3_a40a_26a1_cd7f,
            ]),
            y: FieldElement([
                0xb2_7309_b5d8_21dd, 0x95_0fb8_dc2c_17ca, 0xfe_ed01_58fb_0d4c, 0x76_2c47_9f55_0179,
                0x30_6cf4_4e09_5840, 0x84_b413_ad37_9e66, 0xd6_e5d5_abb2_e4f1, 0x8b_c12b_794b_085d,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x3d_3e6f_07f1_4853, 0x1f_935b_173b_394d, 0xca_1dec_28b2_ba4b, 0xe2_7078_d5c6_7a74,
                0x74_5bf9_14d6_e26a, 0x9b_3d72_8793_5df9, 0x6b_cd0c_e7f9_b7c2, 0x6d_17dc_582d_c34a,
            ]),
            y: FieldElement([
                0x95_6f7c_ccdf_6e93, 0x57_777a_7348_dcf2, 0x7d_393e_76ef_4495, 0x02_a43c_2299_0d65,
                0x39_1fa9_2f46_4398, 0xa6_7c01_99d8_76e6, 0x71_1b7b_43ea_d436, 0x7d_077a_f942_dfb1,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x8d_f642_ecae_0c2b, 0x79_1e7a_356b_4aeb, 0xb8_3bc5_969f_b13d, 0x06_6574_b4f0_613e,
                0x08_db18_e48c_6cce, 0xb7_1198_1abe_ff6a, 0x89_9cb9_fd5f_8c5a, 0x03_16e9_4a5e_002c,
            ]),
            y: FieldElement([
                0xc1_c19e_d08a_98c3, 0x01_9bd9_e77e_c41b, 0xf8_58c5_4f84_b91f, 0xd3_f201_9832_251e,
                0xea_1ffb_5d1d_5860, 0x7e_e140_f212_7584, 0x68_d584_5cfc_301e, 0xe0_a834_2d3d_2b17,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x99_8e6a_ab10_d2e5, 0x90_219f_b5b9_3623, 0x5e_f8f7_62fb_3491, 0xb3_5049_0b84_0e1d,
                0x96_08c4_1e63_0b22, 0xc7_8632_4073_cd26, 0x30_93ac_1adc_3130, 0x09_454d_3145_9fe8,
            ]),
            y: FieldElement([
                0xf9_ac02_3595_4c67, 0xeb_8b2f_0029_263f, 0xb5_d4cf_75b9_8024, 0x78_2496_5be2_c99b,
                0xa0_8e0b_2769_18ad, 0x8c_4f38_dd39_9227, 0x18_ff93_bb1a_8228, 0x5c_1371_26c1_ab00,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xe6_7f0b_5d5e_3205, 0xda_82e3_4a88_53fe, 0x55_de0a_d15c_d0d5, 0x82_3754_6a17_f782,
                0xb5_f878_0da8_9428, 0x21_2d65_ae85_3e76, 0x7a_0d1b_fbb5_13fb, 0xa9_dbca_2786_131d,
            ]),
            y: FieldElement([
                0xba_5629_1665_b744, 0x60_d432_bc6a_2b42, 0x8e_426f_9113_c427, 0x35_ce59_fe57_d5f6,
                0x90_38e4_1851_d4db, 0xd4_2ea3_1d6b_399e, 0xce_ffcb_8356_3aae, 0xa7_2026_829d_065f,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x0d_7ade_20ea_7ef0, 0x50_6f4b_aeef_c5b4, 0x73_cbcb_e56a_f77f, 0x7f_d21b_aada_2fec,
                0x47_0238_d910_0fb5, 0x4f_cb77_2dae_d563, 0xbe_0dae_70f2_33d1, 0x57_80a1_cae1_4bb5,
            ]),
            y: FieldElement([
                0xcd_e060_2fc6_cad7, 0x83_364f_878f_7f39, 0x0a_b559_62e6_f539, 0xc5_e912_c5af_19ca,
                0xe6_5603_4b1c_d4d9, 0xd6_6ff6_fd0a_1f7f, 0x6f_b0bd_3858_899d, 0xff_8cd3_9427_f97f,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xd4_87c9_06bb_1a8d, 0xca_f4db_0743_79f7, 0x68_b3f9_a7a9_f751, 0xa4_552a_e96f_6877,
                0xd1_94dd_62d6_2fb7, 0x7f_2b0d_d2d6_5caa, 0x2c_4ed2_c134_85d7, 0xa6_a4e3_f37f_384a,
            ]),
            y: FieldElement([
                0xcf_8bc4_92f6_3ec6, 0x92_9fb1_bc18_6db6, 0xf8_a877_4d20_10d2, 0x02_c743_a7d2_29f5,
                0x8d_2b0a_65cb_38ac, 0x83_acf4_940c_15b0, 0xce_2179_4112_13a9, 0xde_bf92_a6c7_9ed1,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x0f_140f_ef8b_9b7f, 0x9c_f4fb_34c9_7558, 0x0f_139f_357f_f60e, 0x4c_d182_825b_7fd5,
                0xb1_5af2_dde8_ab14, 0x0a_7028_d871_9382, 0x6e_4198_4ddb_bf6f, 0x66_bf37_3b99_2725,
            ]),
            y: FieldElement([
                0x24_f67b_eada_c5e3, 0x10_a7e8_8433_f405, 0xb7_3612_6bbc_fe6d, 0x88_0d41_439d_2337,
                0x45_1a77_5407_46ae, 0x51_1d9d_ff6a_3064, 0x94_8cf7_938d_3c84, 0x85_0eb7_11e4_d53e,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xc6_289f_5969_1450, 0xa5_b10f_d6a3_644c, 0x3c_744f_2fac_ca11, 0x20_b364_50b0_c3ce,
                0x5e_a44e_1dc0_2bf5, 0x94_385f_30df_ebd0, 0x85_cffb_6f1a_0cfe, 0xba_f491_2a99_2f7f,
            ]),
            y: FieldElement([
                0xba_aa24_6fa5_18e4, 0x66_cedc_fc02_3739, 0x75_92cc_4e53_d021, 0x51_6e33_94de_194d,
                0xe4_5d91_2ba4_26ba, 0xb3_00e7_7e28_0e07, 0x67_bae4_5884_3b3e, 0x72_e04a_b73e_036b,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x3a_9259_c26b_8939, 0x2b_0cf9_1d25_4566, 0x0c_d6f8_7017_41f6, 0xf9_059a_3f62_086c,
                0xa5_edf8_3c83_6be4, 0xd6_50dd_ee73_421c, 0x38_cd4b_7e8c_d4df, 0x8a_471e_f69f_9f4a,
            ]),
            y: FieldElement([
                0x9f_a79e_fffa_84b7, 0x39_c04a_60e0_b00f, 0x5c_0756_5ca5_d757, 0x19_7aa6_66c1_ed38,
                0x7f_6797_3406_d244, 0x0b_0a05_3dcc_9352, 0x6a_19e4_47ff_a457, 0x68_c414_278c_6ae7,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x7a_d81d_8565_c4ef, 0x57_9479_66ac_c5e4, 0x11_ce85_80e5_0673, 0x98_09cd_4f1f_3a70,
                0x77_df58_4887_7c9f, 0xba_064e_cc49_10f3, 0x32_d1a4_1fe2_9425, 0xbf_9218_8762_8662,
            ]),
            y: FieldElement([
                0xc3_1146_7383_a2c3, 0xea_413f_ba53_e406, 0x09_56b2_ef43_f9ea, 0xc9_c7b9_c281_722b,
                0x67_da0f_80d9_914c, 0x9c_bc94_f1be_2e93, 0xe8_6cb0_9e95_60d1, 0x66_4e09_48d8_5348,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x60_04c3_868f_ebec, 0x12_77d1_7ff6_eec9, 0x26_a7ae_4966_238f, 0xc3_e8d3_fd34_1ab1,
                0x54_1507_a3c3_6dfe, 0x71_625e_3f4c_143a, 0xe8_57fb_822d_7bc9, 0x10_6082_0a10_3308,
            ]),
            y: FieldElement([
                0x35_6bf8_4190_ea61, 0x14_16e5_603f_799e, 0xcf_4162_bff5_46be, 0xcf_fad5_dbbf_35b0,
                0x27_323c_df89_0903, 0x2b_2f8e_0459_6b9a, 0x64_cb26_983f_acbb, 0x59_1e90_215d_02d0,
            ]),
        },
    ],
    [
        AffinePoint::IDENTITY,
        AffinePoint {
            x: FieldElement([
                0x6f_2410_04ac_ea57, 0xda_ce1c_6da6_8597, 0xea_7dd4_150c_e77f, 0x1a_ecb8_4158_5884,
                0x92_ff20_8ea4_a85c, 0xde_9433_c88e_ebd2, 0x53_cd31_83f4_d289, 0x39_7085_8265_39af,
            ]),
            y: FieldElement([
                0x4b_5759_9b82_7d87, 0xdc_82ac_03d7_7638, 0x69_4336_652f_6e61, 0xb8_fc4b_0ad5_e8a6,
                0x1b_6f7d_cf38_8642, 0x6f_2453_3a74_dd57, 0xc6_6937_8417_50cf, 0x06_757e_b28a_37af,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xf1_c7b3_336f_9064, 0x6c_4e62_50bc_549f, 0x00_fb9a_48dd_ba4c, 0xa3_4333_cd3b_8c6b,
                0xe7_4be3_e47a_25ba, 0x13_c89f_f772_ebf4, 0x94_0b77_b3d3_5aeb, 0xb3_3577_e633_83ed,
            ]),
            y: FieldElement([
                0xb9_bd21_80b8_d62a, 0xc9_4109_b7c8_e36a, 0x17_e261_e9ba_f51e, 0x22_526a_e629_f727,
                0xcf_9dbd_6691_92de, 0xef_a90f_9f05_8362, 0xc4_56cb_e26c_2e83, 0xae_cb4b_c4cc_2301,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x0d_4ca6_ca9a_f2a5, 0x5a_3511_4336_d1cd, 0xe5_fd9a_6e91_5e6e, 0x26_3fd8_2d98_c087,
                0x2e_aa59_bcb0_1b1b, 0xe6_6fde_1212_f68f, 0x31_3b26_5675_93f1, 0x30_49c1_5cfd_2a7d,
            ]),
            y: FieldElement([
                0xa3_5472_c492_3d8d, 0xd8_70c3_3072_4af6, 0x07_8531_a3d0_6325, 0xa4_e7f5_44d5_2490,
                0x57_f7ae_c382_0c25, 0x16_9e55_406a_57a9, 0x3b_3321_fc08_6922, 0x82_980d_4a9b_493a,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x91_a588_41a8_2a12, 0xa7_5417_580f_3a62, 0x39_9009_ff73_417a, 0x2d_b1fb_90a8_c5cd,
                0x82_c891_2c04_6d51, 0x0a_3f57_78f1_8274, 0x2a_d0ed_e26c_cae2, 0x7d_6bd8_b8a4_e9c2,
            ]),
            y: FieldElement([
                0xaa_0d79_74b3_de44, 0xf8_658b_996a_c9bb, 0x31_e7be_25f6_c334, 0x23_836c_e4df_12c9,
                0x02_9027_b59e_b5c9, 0x2f_2253_15b8_649d, 0xa0_fdf0_3d90_7162, 0x10_1d9d_f9e8_0226,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x23_b68f_a6cb_7537, 0x52_0612_54e3_2a21, 0x70_dbc5_3ec3_e7d9, 0x6e_b422_3279_8862,
                0xe1_a019_8ab4_ea84, 0x38_39c2_24b1_7c29, 0x43_417f_c2a7_a19c, 0x2e_ff78_f62e_8a1e,
            ]),
            y: FieldElement([
                0x4d_2cbd_2ad1_78e7, 0xfe_f34f_5bc3_3668, 0xea_cf3f_b135_08a5, 0x0e_5f7b_df62_e1d7,
                0x49_62ca_edaf_97b9, 0xb6_cd47_11fa_9faf, 0xb1_2c63_087e_6039, 0x29_bb84_6738_ab2a,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xa2_8d35_ad87_7f17, 0x92_bcdc_a562_2784, 0xf5_303c_b89f_d06f, 0xdb_dbd9_bb0b_f931,
                0xe1_c319_c57d_6874, 0x95_9263_ae96_2eae, 0xa7_dfff_62f6_9bdc, 0xf6_3729_ca6c_74c7,
            ]),
            y: FieldElement([
                0x7c_ebf0_f4c2_b7ad, 0xca_2985_7153_607e, 0xb0_a688_58cb_b198, 0x59_5b9e_eef5_69b6,
                0xb3_005f_a4ff_c853, 0x63_ca98_1fed_506b, 0x44_6047_37c2_b2a8, 0x11_5d77_9f0c_0382,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x51_9f5e_0498_70e4, 0xab_925a_65e6_9672, 0xbf_0029_4a41_70ce, 0x1d_88b1_b9ee_0cc6,
                0xcb_9ad0_15c1_a508, 0x7c_7625_f77f_6453, 0x61_4db7_9265_89ff, 0x13_3c0d_67a6_e841,
            ]),
            y: FieldElement([
                0xa8_5371_b6de_7372, 0x8f_e79e_c0a3_f0b1, 0x51_884d_efab_7922, 0xff_a416_7de8_239e,
                0xe6_bd7a_3052_04b4, 0x34_a9a0_d8d8_4d9d, 0x99_868a_3f04_6f96, 0x25_fa9f_5914_e488,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x40_58cd_4568_1292, 0xf7_9d4b_4743_532a, 0xd8_4e70_0add_9315, 0x4c_e41e_53d2_583b,
                0x8b_39fe_2d51_eb77, 0x47_5137_9800_dfe2, 0x07_f2c9_db48_fae0, 0xe4_46f2_8d2f_11f3,
            ]),
            y: FieldElement([
                0x2b_7383_084d_4766, 0x6f_0395_ed6a_c14b, 0x75_7403_61bb_48c1, 0x36_8566_2a6c_6843,
                0x75_472a_a34b_104a, 0x3e_6692_5009_1c7f, 0x4e_9089_407d_75f2, 0xf1_1ea2_1218_2baf,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xf5_4902_359e_8a87, 0x37_f2b1_10d7_76be, 0xbc_8bbd_dc46_1150, 0x58_7e4e_1ad5_2a6b,
                0x8b_d3b5_f41e_8b18, 0x0b_32d1_fb0f_827f, 0x05_c670_b743_1532, 0x80_0829_b57a_a55c,
            ]),
            y: FieldElement([
                0x70_df20_3400_e5b6, 0xe6_814c_d913_0017, 0x19_fff8_cce6_dc0f, 0xf1_f952_a915_277e,
                0x0d_7582_e998_426f, 0xd6_68ca_d6ec_e680, 0x9d_7836_5bae_09bd, 0xf7_2225_2715_3bb0,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x41_afbc_988d_7be4, 0x8a_b623_abe1_b45a, 0xbe_da4b_2c0f_5310, 0xde_05cc_b17a_beb4,
                0x23_738a_739f_91ef, 0x6a_5478_8184_3134, 0x87_d3f0_186f_ff5e, 0x3d_a98d_8dd5_5ff1,
            ]),
            y: FieldElement([
                0xf5_d16c_2724_21ae, 0xa1_ca01_d5e2_ef9c, 0x4e_3e7e_3e02_8fce, 0xa7_a14a_35e5_a64b,
                0xcf_31ea_4d58_93d9, 0xf2_ac72_5bcb_de13, 0x60_e3d9_b012_155b, 0x13_b7b8_ead9_c146,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x2c_8f25_54c1_d55f, 0x89_9b91_8b9f_464a, 0xc4_1ad2_147c_5433, 0x3b_08d5_9130_1802,
                0xe3_6b34_d432_7f8d, 0x1f_075c_b55b_d208, 0x2a_0512_99a3_d539, 0xee_2f71_3ed9_3f76,
            ]),
            y: FieldElement([
                0x5e_d95c_7cbd_a25f, 0x5a_f7c8_9856_309e, 0xd8_0707_7522_6535, 0xa0_ce3b_0ad0_9dbe,
                0x9c_3142_095a_4f36, 0x45_ff3c_4e54_0615, 0xe2_9c1d_c113_52fd, 0xfc_24ce_8003_1674,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x42_6a48_edf2_c08f, 0x14_753a_8536_3550, 0x9f_b9e1_352d_bfb8, 0xad_17b9_1ae1_71a6,
                0x52_a6fc_26bf_e4bb, 0xd0_f17c_39c3_4f75, 0xa8_86aa_990e_154d, 0x04_8049_a3a9_199f,
            ]),
            y: FieldElement([
                0x2c_6d94_1343_6324, 0xc4_d238_fbcd_a2bc, 0xd1_1f61_0047_da79, 0xbe_2894_9348_5d1f,
                0x8f_c605_2282_3243, 0xce_4056_18f5_8fef, 0x53_f00a_7985_c9bb, 0xb2_0f10_fd8d_dd10,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xeb_45e0_f46c_47b4, 0x3e_209c_ce51_b4e0, 0x64_b884_1544_cf42, 0xc2_3cf4_aec4_0779,
                0xd2_b1bb_8318_707d, 0xbf_0fcc_82aa_ff83, 0x4d_dd0c_839f_59fb, 0x41_2d60_206e_1d24,
            ]),
            y: FieldElement([
                0x07_bc28_dbad_fed9, 0x14_c132_929c_75d4, 0x6c_7bb7_dd2e_ae50, 0x3a_552b_81a8_702b,
                0xd4_3e14_1166_1b45, 0x9c_a87a_90da_4541, 0xeb_4fa1_e0cb_1c04, 0x1c_27f7_85ce_b133,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0xaf_afa7_d9c5_dcd5, 0xb5_1067_de46_40fc, 0x0d_cee1_cec6_0a98, 0xcf_4da0_c4ed_1c74,
                0x9c_9bb5_9705_427e, 0x76_8506_354e_c94e, 0xc7_b987_0c60_86f0, 0xde_191d_d99a_1cd6,
            ]),
            y: FieldElement([
                0x4c_8946_8d04_6e6f, 0xdb_d695_dd28_e94b, 0x9c_bd20_176e_5e5b, 0x0a_5b0d_a225_381e,
                0x90_0169_3a65_ebc7, 0xff_a679_3bcf_62c3, 0x73_dbef_9c62_16f5, 0x61_ff49_8c77_aa65,
            ]),
        },
        AffinePoint {
            x: FieldElement([
                0x24_f0cf_3fcb_1777, 0xd9_6eca_d1f4_7c8f, 0xfe_67e8_1d2d_2dd3, 0x51_d875_3237_fc8e,
                0xf6_6908_5b01_3228, 0x7e_21ab_4dad_ea47, 0x91_3cd0_a7c2_8539, 0x85_16de_6ef8_16ef,
            ]),
            y: FieldElement([
                0x21_0066_e87b_6041, 0x42_25e8_bcb2_5da0, 0x0b_5733_dbd9_04ca, 0xd8_729d_e7bd_a3cc,
                0x1a_cb4b_c1f9_29f6, 0x1b_0f2d_c765_d41d, 0xb8_e899_a820_104e, 0x4b_a8ab_457d_8a9e,
            ]),
        },
    ],
];

// Entry i is [2*i + 1]BASEPOINT for width-6 wNAF.
#[rustfmt::skip]
pub(super) static BASEPOINT_ODD: [AffinePoint; 16] = [
    AffinePoint { x: EdwardsPoint::BASEPOINT.x, y: EdwardsPoint::BASEPOINT.y },
    AffinePoint {
        x: FieldElement([
            0x28_1732_86ff_2f8f, 0xb7_6946_5da8_5757, 0xf7_f627_1fd6_e862, 0x4a_3fcf_e8da_a9cb,
            0xda_82c7_e2ba_077a, 0x94_3332_241b_8b8c, 0x64_55bd_6431_6cb6, 0x08_6588_6b91_08af,
        ]),
        y: FieldElement([
            0x22_ac13_588e_d6fc, 0x9a_68fe_d02d_afb8, 0x1b_db67_67f0_bffa, 0xec_4e1d_58bb_3a33,
            0x56_c3b9_fce4_3c82, 0xa6_449a_4a8d_9523, 0xf7_06cb_da7a_d43a, 0xe0_05a8_dbd5_125c,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0xa9_9d10_9203_0034, 0x2d_8cef_c6f9_50d0, 0x7a_920c_3c96_f07b, 0x95_8812_808b_c0d5,
            0x62_ada7_56d7_61e8, 0x0d_ef80_cbcf_7285, 0x0e_2ba7_601e_edb5, 0x7a_9f93_35a4_8dcb,
        ]),
        y: FieldElement([
            0xb4_7314_72f4_35eb, 0x55_1288_1f22_5443, 0xee_59d2_b33c_5840, 0xb6_9801_7127_d7a4,
            0xb1_8fce_d865_51f7, 0x0a_de26_0ca1_823a, 0xd3_b910_9ce4_fd58, 0xad_fd75_1a25_17ed,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0xdf_9567_ceb5_eaf7, 0x11_0a6b_478a_c7d7, 0x2d_3350_1470_6e0b, 0x0d_f9c7_b0b5_a209,
            0xba_4223_d568_e684, 0xd7_8af2_d8c3_719b, 0x77_467b_9a52_91b6, 0x07_9748_e5c8_9bef,
        ]),
        y: FieldElement([
            0xe2_0d3f_adac_377f, 0x34_e866_972b_5c09, 0xd8_687a_3c40_bbb7, 0x7b_3946_fd2f_84c9,
            0xd0_0e40_ca78_f50e, 0xb8_7594_417e_7179, 0x9c_7373_bcb2_3583, 0x7d_deda_3c90_fd69,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x3d_0def_76ab_686b, 0x1a_467e_c49f_7c79, 0x3e_53f4_fc89_89ed, 0x10_1e34_4430_a0d9,
            0xa3_ae73_18ad_44ee, 0xae_fa6c_dae1_d134, 0xaa_8cd7_d824_ad4d, 0xef_1650_ced5_84fc,
        ]),
        y: FieldElement([
            0xa7_4df6_74f4_754f, 0xf5_2cea_8ef3_fb8b, 0x47_c32d_4297_1140, 0x39_1c15_da25_6fbb,
            0xc1_65fa_ba60_5671, 0xf2_518c_6879_93b9, 0x2d_af7a_cbd5_a84d, 0x15_60b6_298f_12ae,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0xef_4da0_254d_c10a, 0x63_1186_5594_0db8, 0xe2_0b14_982f_2948, 0x67_b937_7558_1dba,
            0x42_2ee7_104f_5029, 0x5d_440d_b512_2d34, 0xb1_e56d_71a4_c640, 0xbf_12ab_bc24_08ee,
        ]),
        y: FieldElement([
            0x0c_c9f8_6016_af01, 0x88_366a_bf3d_8cab, 0x85_dda1_3a2e_fe12, 0x39_0df6_05d0_0674,
            0xf1_8f58_06d1_87f7, 0x28_c900_ff0c_5d20, 0xad_3081_23e0_1733, 0x42_d35b_554b_f2fd,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x00_9135_f2ff_b1f1, 0x09_9fc7_e8f9_c605, 0xcc_67da_626b_fa5a, 0xc1_86d1_2344_552b,
            0xb5_2325_01b3_39e1, 0x70_a544_fc97_08c5, 0x06_baae_c1e9_28e7, 0x0b_aedd_2ef0_f50f,
        ]),
        y: FieldElement([
            0x53_5d6d_8bf4_79e5, 0x15_6e53_6e4e_c3e9, 0x31_6574_1ddb_9be2, 0x98_8af7_159f_d736,
            0x13_d8a7_82e3_3ddd, 0x54_6042_14e6_9002, 0x34_d56e_0804_a268, 0xc5_9b84_f0e5_2a4c,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x52_5d45_f247_29d9, 0x57_68ab_a871_2327, 0xa2_5e43_b430_35db, 0x15_a1ee_8927_ef21,
            0xa7_85d2_1605_6112, 0x45_e2fb_fd50_8af9, 0xb6_f721_a37b_a969, 0x30_d6d8_c216_d8d3,
        ]),
        y: FieldElement([
            0x30_65e0_8520_74c3, 0xfa_40b4_a2a0_684e, 0x85_1325_a763_f955, 0xd4_ef19_c9f2_5900,
            0x79_9c86_9f66_5756, 0x7b_0522_2331_2990, 0xc9_86c2_b28d_b802, 0xf4_8fb8_f28a_de0a,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x1e_4617_3164_9b68, 0xa9_6e5d_65be_b9dc, 0x76_5ddf_f481_935d, 0x6c_f132_c9f3_bf2a,
            0x9f_6c5c_97c3_5658, 0x99_cd13_9469_6e60, 0x99_fa92_49c0_d5e4, 0x1a_cd06_3884_5a95,
        ]),
        y: FieldElement([
            0x0b_0654_1363_6087, 0xea_20e7_8ea1_7b7f, 0x20_afc5_f616_1967, 0xfd_6c8a_2dc8_1028,
            0x4e_f135_7e32_c8fd, 0x8a_a400_400e_4a88, 0xd6_fcae_f48c_b82f, 0x7b_a7c6_db3c_d4fa,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0xf8_4347_3d19_c7ab, 0x96_8e76_dc65_5c4d, 0x52_c87d_9c4b_9c2f, 0x65_f641_ae4a_a082,
            0x49_1a39_733c_3603, 0xa6_06ff_e581_0098, 0x09_920e_68bf_8ad4, 0x69_1a0c_86db_7882,
        ]),
        y: FieldElement([
            0x52_0588_3a4d_3ef5, 0xee_839b_7acf_2efe, 0x4b_78e2_ac00_ca66, 0xbe_3f07_1f9f_cb91,
            0x61_e66c_9bf6_943a, 0xe9_b4e5_7061_b79d, 0x8d_1b01_b56c_06bd, 0x0d_fa31_5df7_6ae5,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x80_3df6_5f1f_d093, 0x1c_d652_3489_b77e, 0x2c_d2e1_5c20_e295, 0xcd_490b_e9b9_12d1,
            0xdd_9a2f_f2e8_86d2, 0xa3_c836_dfe9_d72a, 0xfc_ad5f_2298_e0c1, 0xed_126e_24bc_f067,
        ]),
        y: FieldElement([
            0x1e_3395_33dc_81bc, 0xbe_a4d7_6ece_6a08, 0x1d_15de_3991_b252, 0x74_cc5c_fe6d_af97,
            0x5a_d343_f082_6493, 0x2d_38a4_7106_4049, 0xf7_f47b_9ffc_fa4d, 0xef_1449_0418_066c,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x4e_7f86_b9bb_55ab, 0x31_0d78_53f4_96a3, 0xbd_682f_c0de_c42c, 0xbd_e047_a411_d32a,
            0xea_639b_4c5a_5ea2, 0x50_5207_8ba0_8fa1, 0xc9_68b2_3077_29f2, 0x56_7b5a_623d_3e28,
        ]),
        y: FieldElement([
            0x17_1e82_5977_fbf7, 0x03_19c7_0be9_90aa, 0x8f_6502_3e12_cd69, 0x1f_b9b1_9f50_15e6,
            0x00_83f6_0356_8a7c, 0xba_3d30_b1f3_c5ac, 0xe7_b509_d3d7_a988, 0x23_18b9_9cd0_f6b6,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x54_d3b8_793a_b2cf, 0x36_6abe_ad2d_8306, 0x66_e8eb_6d7a_4977, 0xa6_1888_cae0_072e,
            0x9e_eeef_5dbc_3315, 0x93_f09d_b163_e7f5, 0xee_9095_959a_de9a, 0xaf_7f57_8ce5_9be0,
        ]),
        y: FieldElement([
            0x24_bfd8_d5ec_e59e, 0x8a_a698_b368_9523, 0xa9_a65d_e2de_92cf, 0xec_11db_ca6a_d300,
            0x21_7f3f_a09f_88ca, 0xf6_c33e_3b4d_6af7, 0xcd_3bfa_21d8_6d2d, 0x14_97f8_35f1_3f25,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0xa5_7956_8cd0_3d1d, 0xd7_17cd_ae15_8af6, 0x59_eda9_7389_a19f, 0xb3_2c37_0099_e99c,
            0xa2_dba9_1dab_b591, 0x6d_697d_577c_2c97, 0x54_23fc_2d43_fa6d, 0x56_ea8a_50b3_82bf,
        ]),
        y: FieldElement([
            0x4a_987b_ad80_c11a, 0xe4_cde2_17d5_90a5, 0x3d_d886_0f97_e559, 0xff_45e2_543b_593c,
            0x00_eb45_3534_3cb5, 0x06_b9b9_97bb_fbdd, 0x4d_a36b_716a_ea24, 0x24_7651_757a_624e,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x32_207d_0347_4e0d, 0x3f_fbf0_4b41_cc73, 0x5c_4dc4_5319_eb39, 0xfe_e29b_e758_b463,
            0xcc_8a38_1c30_c7a7, 0x14_7f4e_49fe_0e53, 0x05_b2e2_6e35_a2de, 0x43_62f0_292f_3666,
        ]),
        y: FieldElement([
            0x04_76d0_c847_4b85, 0x9d_8c65_fcca_f108, 0xf5_8d40_41d5_4b6a, 0x3e_e686_2f38_e4b0,
            0x7c_7c9d_53b4_4f54, 0x36_a3fd_80fb_0db5, 0xfc_d94b_a18a_8ac8, 0xc1_b1d5_68f3_5c05,
        ]),
    },
    AffinePoint {
        x: FieldElement([
            0x16_539f_c1bd_d30d, 0x13_56e5_38df_4afb, 0xc0_545d_85a1_aedb, 0xeb_2037_a489_396b,
            0x89_7fcb_d566_0894, 0x02_a58a_9b7d_104a, 0x57_fa24_cc96_b980, 0xf6_448e_35bd_8946,
        ]),
        y: FieldElement([
            0xee_7274_1880_5c83, 0x10_fa27_4992_cfc6, 0x95_1419_39e6_6b21, 0xe0_ffa4_4bd0_8009,
            0x17_4332_220d_a22b, 0x48_91ff_359e_6831, 0x40_7ed7_3a7d_687b, 0x2f_b4e0_751d_99cf,
        ]),
    },
];
