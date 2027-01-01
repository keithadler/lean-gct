module
public import LeanGCT.Widths.Rules0
public import LeanGCT.Widths.Rules1
public import LeanGCT.Widths.Rules2
public import LeanGCT.Widths.Rules3
public import LeanGCT.Widths.Rules4
public import LeanGCT.Widths.Rules5
public import LeanGCT.Widths.Rules6
public import LeanGCT.Widths.Rules7
public import LeanGCT.Widths.Rules8
public import LeanGCT.Widths.Rules9
public import LeanGCT.Widths.Rules10
public import LeanGCT.Widths.Rules11
public import LeanGCT.Widths.Rules12
public import LeanGCT.Widths.Rules13
public import LeanGCT.Widths.Rules14
public import LeanGCT.Widths.Rules15
public import LeanGCT.Widths.Own0
public import LeanGCT.Widths.Own1
public import LeanGCT.Widths.Own2
public import LeanGCT.Widths.Own3
public import LeanGCT.Widths.Own4
public import LeanGCT.Widths.Own5
public import LeanGCT.Widths.Own6
public import LeanGCT.Widths.Own7
public import LeanGCT.Widths.Own8
public import LeanGCT.Widths.Own9
public import LeanGCT.Widths.Own10
public import LeanGCT.Widths.Own11
public import LeanGCT.Widths.Own12
public import LeanGCT.Widths.Own13
public import LeanGCT.Widths.Own14
public import LeanGCT.Widths.Own15
public import LeanGCT.Widths.Gaps0
public import LeanGCT.Widths.Gaps1
public import LeanGCT.Widths.Gaps2
public import LeanGCT.Widths.Gaps3
public import LeanGCT.Five

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

def entries : List Entry := [rule0, rule1, rule2, rule3, rule4, rule5, rule6, rule7, rule8, rule9,
    rule10, rule11, rule12, rule13, rule14, rule15, rule18, rule19, rule22, rule23, rule24,
    rule25, rule26, rule27, rule28, rule29, rule30, rule32, rule33, rule34, rule35, rule36,
    rule37, rule38, rule40, rule41, rule42, rule43, rule44, rule45, rule46, rule50, rule51,
    rule54, rule56, rule57, rule58, rule60, rule62, rule72, rule73, rule74, rule76, rule77,
    rule78, rule90, rule94, rule104, rule105, rule106, rule108, rule110, rule122, rule126,
    rule128, rule130, rule132, rule134, rule136, rule138, rule140, rule142, rule146, rule150,
    rule152, rule154, rule156, rule160, rule162, rule164, rule168, rule170, rule172, rule178,
    rule184, rule200, rule204, rule232]

theorem entries_good : ∀ a ∈ entries, a.Good 24 12 := by
  intro a ha
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Entry.good rule0_ok
  · exact Entry.good rule1_ok
  · exact Entry.good rule2_ok
  · exact Entry.good rule3_ok
  · exact Entry.good rule4_ok
  · exact Entry.good rule5_ok
  · exact Entry.good rule6_ok
  · exact Entry.good rule7_ok
  · exact Entry.good rule8_ok
  · exact Entry.good rule9_ok
  · exact Entry.good rule10_ok
  · exact Entry.good rule11_ok
  · exact Entry.good rule12_ok
  · exact Entry.good rule13_ok
  · exact Entry.good rule14_ok
  · exact Entry.good rule15_ok
  · exact Entry.good rule18_ok
  · exact Entry.good rule19_ok
  · exact Entry.good rule22_ok
  · exact Entry.good rule23_ok
  · exact Entry.good rule24_ok
  · exact Entry.good rule25_ok
  · exact Entry.good rule26_ok
  · exact Entry.good rule27_ok
  · exact Entry.good rule28_ok
  · exact Entry.good rule29_ok
  · exact Entry.good rule30_ok
  · exact Entry.good rule32_ok
  · exact Entry.good rule33_ok
  · exact Entry.good rule34_ok
  · exact Entry.good rule35_ok
  · exact Entry.good rule36_ok
  · exact Entry.good rule37_ok
  · exact Entry.good rule38_ok
  · exact Entry.good rule40_ok
  · exact Entry.good rule41_ok
  · exact Entry.good rule42_ok
  · exact Entry.good rule43_ok
  · exact Entry.good rule44_ok
  · exact Entry.good rule45_ok
  · exact Entry.good rule46_ok
  · exact Entry.good rule50_ok
  · exact Entry.good rule51_ok
  · exact Entry.good rule54_ok
  · exact Entry.good rule56_ok
  · exact Entry.good rule57_ok
  · exact Entry.good rule58_ok
  · exact Entry.good rule60_ok
  · exact Entry.good rule62_ok
  · exact Entry.good rule72_ok
  · exact Entry.good rule73_ok
  · exact Entry.good rule74_ok
  · exact Entry.good rule76_ok
  · exact Entry.good rule77_ok
  · exact Entry.good rule78_ok
  · exact Entry.good rule90_ok
  · exact Entry.good rule94_ok
  · exact Entry.good rule104_ok
  · exact Entry.good rule105_ok
  · exact Entry.good rule106_ok
  · exact Entry.good rule108_ok
  · exact Entry.good rule110_ok
  · exact Entry.good rule122_ok
  · exact Entry.good rule126_ok
  · exact Entry.good rule128_ok
  · exact Entry.good rule130_ok
  · exact Entry.good rule132_ok
  · exact Entry.good rule134_ok
  · exact Entry.good rule136_ok
  · exact Entry.good rule138_ok
  · exact Entry.good rule140_ok
  · exact Entry.good rule142_ok
  · exact Entry.good rule146_ok
  · exact Entry.good rule150_ok
  · exact Entry.good rule152_ok
  · exact Entry.good rule154_ok
  · exact Entry.good rule156_ok
  · exact Entry.good rule160_ok
  · exact Entry.good rule162_ok
  · exact Entry.good rule164_ok
  · exact Entry.good rule168_ok
  · exact Entry.good rule170_ok
  · exact Entry.good rule172_ok
  · exact Entry.good rule178_ok
  · exact Entry.good rule184_ok
  · exact Entry.good rule200_ok
  · exact Entry.good rule204_ok
  · exact Entry.good rule232_ok

theorem entries_names : entries.map Entry.r = species := by decide +kernel

def extra : Extra 24 where
  far := [(2,8,0), (2,8,1), (3,9,0), (3,9,1), (6,22,0), (6,22,1), (8,18,1), (10,24,0), (10,24,1),
    (10,26,0), (10,26,1), (10,74,0), (10,74,1), (11,25,0), (11,25,1), (11,27,0), (11,27,1), (11,
    41,0), (13,78,1), (13,94,1), (13,104,1), (14,74,0), (18,32,0), (18,40,0), (23,29,1), (24,26,
    0), (24,26,1), (24,74,0), (24,74,1), (25,27,0), (25,27,1), (25,41,0), (25,45,0), (25,45,1),
    (26,74,0), (26,74,1), (26,90,0), (26,90,1), (27,41,0), (27,45,0), (27,45,1), (33,37,0), (34,
    42,0), (34,56,1), (34,58,1), (35,41,0), (35,41,1), (35,43,0), (35,43,1), (35,57,1), (35,105,
    0), (35,105,1), (36,44,0), (36,44,1), (36,72,0), (36,104,0), (36,164,1), (38,46,0), (38,46,1),
    (38,60,0), (38,60,1), (38,74,0), (41,43,0), (41,43,1), (41,45,0), (41,57,0), (41,57,1), (41,
    105,0), (41,105,1), (42,58,1), (42,106,0), (42,106,1), (43,57,1), (43,105,0), (43,105,1), (44,
    104,0), (44,164,1), (44,172,1), (46,74,0), (54,110,0), (54,110,1), (56,58,0), (56,58,1), (57,
    105,1), (58,106,1), (60,74,0), (72,104,0), (74,90,0), (74,90,1), (77,200,1), (77,232,1), (78,
    94,0), (78,94,1), (78,104,0), (94,104,0), (104,164,1), (104,172,1), (132,140,0), (132,140,1),
    (134,142,0), (134,142,1), (134,150,0), (134,150,1), (138,152,0), (138,152,1), (138,154,0),
    (138,154,1), (142,150,0), (142,150,1), (146,168,0), (152,154,0), (152,154,1), (160,168,0),
    (160,168,1), (162,170,1), (162,184,0), (162,184,1), (164,172,0), (164,172,1), (170,184,1),
    (200,232,0)]
  one := [(10,24,5), (10,24,6), (10,24,7), (10,24,9), (10,24,11), (10,24,13), (10,24,14), (10,24,
    15), (10,24,17), (10,24,19), (10,24,21), (10,24,23), (25,27,7), (26,74,5), (26,74,7), (26,74,
    8), (26,74,10), (26,74,11), (26,74,13), (26,74,14), (26,74,16), (26,74,17), (26,74,19), (26,
    74,20), (26,74,22), (26,74,23), (35,41,5), (35,43,5), (35,43,7), (35,43,10), (35,57,5), (38,
    60,5), (41,43,5), (41,57,5), (42,56,5), (42,58,5), (43,57,5), (50,122,5), (54,110,5), (54,110,
    7), (56,58,5), (56,58,7), (134,142,5)]
  hfar := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact far2_8_0
    · exact far2_8_1
    · exact far3_9_0
    · exact far3_9_1
    · exact far6_22_0
    · exact far6_22_1
    · exact far8_18_1
    · exact far10_24_0
    · exact far10_24_1
    · exact far10_26_0
    · exact far10_26_1
    · exact far10_74_0
    · exact far10_74_1
    · exact far11_25_0
    · exact far11_25_1
    · exact far11_27_0
    · exact far11_27_1
    · exact far11_41_0
    · exact far13_78_1
    · exact far13_94_1
    · exact far13_104_1
    · exact far14_74_0
    · exact far18_32_0
    · exact far18_40_0
    · exact far23_29_1
    · exact far24_26_0
    · exact far24_26_1
    · exact far24_74_0
    · exact far24_74_1
    · exact far25_27_0
    · exact far25_27_1
    · exact far25_41_0
    · exact far25_45_0
    · exact far25_45_1
    · exact far26_74_0
    · exact far26_74_1
    · exact far26_90_0
    · exact far26_90_1
    · exact far27_41_0
    · exact far27_45_0
    · exact far27_45_1
    · exact far33_37_0
    · exact far34_42_0
    · exact far34_56_1
    · exact far34_58_1
    · exact far35_41_0
    · exact far35_41_1
    · exact far35_43_0
    · exact far35_43_1
    · exact far35_57_1
    · exact far35_105_0
    · exact far35_105_1
    · exact far36_44_0
    · exact far36_44_1
    · exact far36_72_0
    · exact far36_104_0
    · exact far36_164_1
    · exact far38_46_0
    · exact far38_46_1
    · exact far38_60_0
    · exact far38_60_1
    · exact far38_74_0
    · exact far41_43_0
    · exact far41_43_1
    · exact far41_45_0
    · exact far41_57_0
    · exact far41_57_1
    · exact far41_105_0
    · exact far41_105_1
    · exact far42_58_1
    · exact far42_106_0
    · exact far42_106_1
    · exact far43_57_1
    · exact far43_105_0
    · exact far43_105_1
    · exact far44_104_0
    · exact far44_164_1
    · exact far44_172_1
    · exact far46_74_0
    · exact far54_110_0
    · exact far54_110_1
    · exact far56_58_0
    · exact far56_58_1
    · exact far57_105_1
    · exact far58_106_1
    · exact far60_74_0
    · exact far72_104_0
    · exact far74_90_0
    · exact far74_90_1
    · exact far77_200_1
    · exact far77_232_1
    · exact far78_94_0
    · exact far78_94_1
    · exact far78_104_0
    · exact far94_104_0
    · exact far104_164_1
    · exact far104_172_1
    · exact far132_140_0
    · exact far132_140_1
    · exact far134_142_0
    · exact far134_142_1
    · exact far134_150_0
    · exact far134_150_1
    · exact far138_152_0
    · exact far138_152_1
    · exact far138_154_0
    · exact far138_154_1
    · exact far142_150_0
    · exact far142_150_1
    · exact far146_168_0
    · exact far152_154_0
    · exact far152_154_1
    · exact far160_168_0
    · exact far160_168_1
    · exact far162_170_1
    · exact far162_184_0
    · exact far162_184_1
    · exact far164_172_0
    · exact far164_172_1
    · exact far170_184_1
    · exact far200_232_0
  hone := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one10_24_5
    · exact one10_24_6
    · exact one10_24_7
    · exact one10_24_9
    · exact one10_24_11
    · exact one10_24_13
    · exact one10_24_14
    · exact one10_24_15
    · exact one10_24_17
    · exact one10_24_19
    · exact one10_24_21
    · exact one10_24_23
    · exact one25_27_7
    · exact one26_74_5
    · exact one26_74_7
    · exact one26_74_8
    · exact one26_74_10
    · exact one26_74_11
    · exact one26_74_13
    · exact one26_74_14
    · exact one26_74_16
    · exact one26_74_17
    · exact one26_74_19
    · exact one26_74_20
    · exact one26_74_22
    · exact one26_74_23
    · exact one35_41_5
    · exact one35_43_5
    · exact one35_43_7
    · exact one35_43_10
    · exact one35_57_5
    · exact one38_60_5
    · exact one41_43_5
    · exact one41_57_5
    · exact one42_56_5
    · exact one42_58_5
    · exact one43_57_5
    · exact one50_122_5
    · exact one54_110_5
    · exact one54_110_7
    · exact one56_58_5
    · exact one56_58_7
    · exact one134_142_5

end LeanGCT.Classification.Widths
