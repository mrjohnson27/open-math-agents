import OMAReductions.R_oeis_a237615_c2_R2
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Bitwise

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A237615 and https://arxiv.org/abs/1402.6641
-- The k ≥ 2 formulation follows @svengeboers and @thatoneguy006.
-- Verify all 1018 indices using witnesses k ≤ 115, ordered by product.

-- Use one gcd per integer above the cutoff. The square of the next
-- possible least prime factor exceeds every product in the certificate.
-- See also the factorial check in A232465, PR #401642.
private def smallPrime (n : ℕ) : Bool :=
  if n ≤ 336 then decide n.Prime else decide (n.Coprime (Nat.factorial 336))

private lemma smallPrime_iff (n : ℕ) (bound : n ≤ 113275) :
    smallPrime n = true ↔ n.Prime := by
  unfold smallPrime
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq]
    constructor
    · intro cop
      by_contra bad
      have small := Nat.minFac_sq_le_self (by omega : 0 < n) bad
      have gt := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp cop
      have big := Nat.mul_self_le_mul_self (show 337 ≤ n.minFac by omega)
      rw [sq] at small
      omega
    · intro prime
      exact prime.coprime_factorial_of_lt (by omega)

-- Intervals are half-open. Adjacent rows can have equal products.
private def increment (lo hi : ℕ) : ℕ :=
  Nat.count (fun i => smallPrime (lo+i) = true) (hi-lo)

private lemma nextCount (lo hi c t : ℕ) (base : Nat.count Nat.Prime lo = c)
    (step : lo ≤ hi) (bound : hi ≤ 113276) (h : c + increment lo hi = t) :
    Nat.count Nat.Prime hi = t := by
  have inc : Nat.count (fun i => (lo+i).Prime) (hi-lo) = increment lo hi := by
    unfold increment
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi'
    rw [Finset.mem_range] at hi'
    exact (smallPrime_iff _ (by omega)).symm
  calc
    _ = Nat.count Nat.Prime (lo + (hi-lo)) := by rw [Nat.add_sub_of_le step]
    _ = t := by rw [Nat.count_add, base, inc, h]

-- Triples (n,k,π(kn)), ordered by kn. Each block also certifies its
-- final count so that the next block can continue from this endpoint.
private def verifyBlock (finish total : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | lo, c, [] =>
    decide (lo ≤ finish ∧ finish ≤ 113276 ∧ c + increment lo finish = total)
  | lo, c, (n,k,t) :: rest =>
    let hi := k*n+1
    (decide (2 ≤ k ∧ k ≤ 115 ∧ k < n ∧ k^2+k-1 ≤ 113275 ∧ t ≤ 113275 ∧
        lo ≤ hi ∧ hi ≤ 113276 ∧ c + increment lo hi = t) &&
      (smallPrime (k^2+k-1) && smallPrime t)) &&
      verifyBlock finish total hi t rest

private def mask : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (n,_,_) :: rest => (2^n) ||| mask rest

private def hasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 115 ∧ k < n ∧ (k^2 + k - 1).Prime ∧
    (Nat.primeCounting (k*n)).Prime

private lemma verifyBlock_sound (finish total lo c : ℕ) (xs : List (ℕ × ℕ × ℕ))
    (base : Nat.count Nat.Prime lo = c) (ok : verifyBlock finish total lo c xs = true) :
    Nat.count Nat.Prime finish = total ∧
    ∀ n : ℕ, (mask xs).testBit n = true → hasWitness n := by
  induction xs generalizing lo c with
  | nil =>
    simp only [verifyBlock, decide_eq_true_eq] at ok
    exact ⟨nextCount lo finish c total base ok.1 ok.2.1 ok.2.2, by simp [mask]⟩
  | cons x xs ih =>
    rcases x with ⟨n,k,t⟩
    simp only [verifyBlock, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨low,up,lt,lim,cap,step,top,diff⟩,pk,pt⟩,rest⟩ := ok
    have pi := nextCount lo (k*n+1) c t base step top diff
    obtain ⟨endCount,tail⟩ := ih _ _ pi rest
    refine ⟨endCount,?_⟩
    intro i bit
    by_cases h : n = i
    · subst i
      refine ⟨k,low,up,lt,(smallPrime_iff _ lim).mp pk,?_⟩
      change (Nat.count Nat.Prime (k*n+1)).Prime
      rw [pi]
      exact (smallPrime_iff _ cap).mp pt
    · rw [mask, Nat.testBit_lor, Nat.testBit_two_pow_of_ne h] at bit
      exact tail i (by simpa using bit)

private def through (hi c bits : ℕ) : Prop :=
  Nat.count Nat.Prime hi = c ∧ ∀ n : ℕ, bits.testBit n = true → hasWitness n

private lemma link {lo c bits : ℕ} (prev : through lo c bits)
    (hi total out : ℕ) (xs : List (ℕ × ℕ × ℕ))
    (ok : verifyBlock hi total lo c xs = true)
    (join : (bits ||| mask xs) = out) : through hi total out := by
  obtain ⟨count,localHits⟩ := verifyBlock_sound hi total lo c xs prev.1 ok
  refine ⟨count,?_⟩
  intro n bit
  rw [← join, Nat.testBit_lor, Bool.or_eq_true] at bit
  exact bit.elim (prev.2 n) (localHits n)

private lemma startSweep : through 0 0 0 := by
  exact ⟨Nat.count_zero _, by simp⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep1 : through 463 89
    0x8001001e00070e01c00407d9c03ec1fc63b61fa7db7fef7f3dffffffc0 := by
  refine link startSweep 463 89 _
    [
      (6,2,5), (9,2,7), (8,4,11), (16,2,11), (11,3,11), (17,2,11),
      (7,5,11), (12,3,11), (18,2,11), (14,3,13), (21,2,13), (10,6,17),
      (15,4,17), (20,3,17), (30,2,17), (34,2,19), (23,3,19), (35,2,19),
      (28,3,23), (42,2,23), (43,2,23), (29,3,23), (22,4,23), (44,2,23),
      (55,2,29), (37,3,29), (56,2,29), (32,4,31), (64,2,31), (13,10,31),
      (26,5,31), (65,2,31), (79,2,37), (53,3,37), (40,4,37), (80,2,37),
      (27,6,37), (54,3,37), (81,2,37), (36,5,41), (45,4,41), (60,3,41),
      (90,2,41), (24,8,43), (48,4,43), (96,2,43), (106,2,47), (71,3,47),
      (107,2,47), (72,3,47), (108,2,47), (109,2,47), (73,3,47), (110,2,47),
      (74,3,47), (111,2,47), (121,2,53), (61,4,53), (122,2,53), (49,5,53),
      (41,6,53), (82,3,53), (123,2,53), (19,13,53), (31,8,53), (62,4,53),
      (124,2,53), (83,3,53), (25,10,53), (50,5,53), (125,2,53), (139,2,59),
      (93,3,59), (70,4,59), (140,2,59), (142,2,61), (57,5,61), (95,3,61),
      (143,2,61), (144,2,61), (58,5,61), (145,2,61), (97,3,61), (146,2,61),
      (166,2,67), (167,2,67), (67,5,67), (84,4,67), (112,3,67), (168,2,67),
      (59,6,71), (118,3,71), (177,2,71), (89,4,71), (178,2,71), (119,3,71),
      (179,2,71), (46,8,73), (92,4,73), (184,2,73), (185,2,73), (186,2,73),
      (134,3,79), (201,2,79), (101,4,79), (202,2,79), (135,3,79), (203,2,79),
      (51,8,79), (68,6,79), (102,4,79), (136,3,79), (204,2,79), (216,2,83),
      (77,6,89), (154,3,89), (231,2,89)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep2 : through 927 157
    0xf0000180c000001f83f8000c00f800000000003811e09c7c3c7f8080e0c011805f3c378f3dc33c5fffef3fcbfdf7f7ffeffbffffffffffffffc0 := by
  refine link sweep1 927 157 _
    [
      (85,6,97), (170,3,97), (255,2,97), (128,4,97), (256,2,97), (171,3,97),
      (257,2,97), (103,5,97), (86,6,97), (129,4,97), (172,3,97), (258,2,97),
      (47,11,97), (259,2,97), (173,3,97), (52,10,97), (104,5,97), (130,4,97),
      (260,2,97), (137,4,101), (274,2,101), (183,3,101), (275,2,101), (69,8,101),
      (138,4,101), (276,2,101), (277,2,101), (278,2,101), (94,6,103), (141,4,103),
      (188,3,103), (282,2,103), (113,5,103), (283,2,103), (63,9,103), (189,3,103),
      (284,2,103), (98,6,107), (147,4,107), (196,3,107), (294,2,107), (295,2,107),
      (197,3,107), (148,4,107), (296,2,107), (75,8,109), (100,6,109), (120,5,109),
      (150,4,109), (200,3,109), (300,2,109), (206,3,113), (309,2,113), (355,2,127),
      (237,3,127), (356,2,127), (238,3,127), (357,2,127), (358,2,127), (239,3,127),
      (359,2,127), (370,2,131), (39,19,131), (247,3,131), (371,2,131), (387,2,137),
      (155,5,137), (194,4,137), (388,2,137), (389,2,137), (78,10,137), (156,5,137),
      (195,4,137), (390,2,137), (391,2,137), (87,9,137), (261,3,137), (392,2,137),
      (157,5,137), (131,6,137), (262,3,137), (393,2,137), (38,21,139), (133,6,139),
      (266,3,139), (399,2,139), (160,5,139), (400,2,139), (267,3,139), (401,2,139),
      (268,3,139), (402,2,139), (161,5,139), (403,2,139), (269,3,139), (404,2,139),
      (215,4,149), (430,2,149), (287,3,149), (431,2,149), (439,2,151), (293,3,151),
      (88,10,151), (176,5,151), (220,4,151), (440,2,151), (115,8,157), (230,4,157),
      (460,2,157), (307,3,157), (461,2,157), (33,28,157), (308,3,157), (462,2,157),
      (463,2,157)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep3 : through 1507 239
    0x3c01f0030e0fe00000000000006000000000e7e007c3e000000030070001000773838c7c1f0000182c00000df83fe018f0cfe01001828003af1e69c7d3c7f8fd6f9c015a05fbe37af3dd37cdfffef3fdbfffff7ffeffbffffffffffffffc0 := by
  refine link sweep2 1507 239 _
    [
      (116,8,157), (232,4,157), (464,2,157), (242,4,163), (484,2,163), (323,3,163),
      (485,2,163), (248,4,167), (496,2,167), (331,3,167), (497,2,167), (199,5,167),
      (249,4,167), (332,3,167), (498,2,167), (344,3,173), (516,2,173), (532,2,179),
      (213,5,179), (533,2,179), (534,2,179), (272,4,181), (544,2,181), (99,11,181),
      (363,3,181), (218,5,181), (545,2,181), (577,2,191), (105,11,191), (385,3,191),
      (289,4,191), (578,2,191), (193,6,191), (386,3,191), (579,2,191), (290,4,191),
      (580,2,191), (581,2,191), (586,2,193), (587,2,193), (235,5,193), (588,2,193),
      (589,2,193), (236,5,193), (590,2,193), (601,2,197), (301,4,197), (602,2,197),
      (241,5,197), (603,2,197), (151,8,197), (302,4,197), (604,2,197), (605,2,197),
      (303,4,197), (606,2,197), (406,3,199), (609,2,199), (244,5,199), (305,4,199),
      (610,2,199), (407,3,199), (611,2,199), (649,2,211), (433,3,211), (325,4,211),
      (650,2,211), (470,3,223), (705,2,223), (353,4,223), (706,2,223), (471,3,223),
      (707,2,223), (354,4,223), (472,3,223), (708,2,223), (709,2,223), (473,3,223),
      (710,2,223), (158,9,223), (474,3,223), (711,2,223), (478,3,227), (717,2,227),
      (718,2,227), (479,3,227), (719,2,227), (181,8,229), (362,4,229), (724,2,229),
      (483,3,229), (725,2,229), (368,4,233), (736,2,233), (491,3,233), (737,2,233),
      (164,9,233), (246,6,233), (369,4,233), (492,3,233), (738,2,233), (739,2,233),
      (493,3,233), (740,2,233), (250,6,239), (375,4,239), (500,3,239), (750,2,239),
      (751,2,239), (501,3,239), (376,4,239), (752,2,239), (251,6,239), (502,3,239),
      (753,2,239)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep4 : through 1861 283
    0x7f00f000040000387c0007ff800003801800000003c0fc01f0030e0fe000000000000060000001f0f7e107c7f801fe0036070001070f73838c7c3f3008193c0fc00df83fe639f6cfe2707d829007ff5ef9ffdbc7fcfd6f9d015ae5fbfbfaf3fd37fdfffef3fdfffffffffffffffffffffffffffc0 := by
  refine link sweep3 1861 283 _
    [
      (377,4,239), (754,2,239), (503,3,239), (755,2,239), (254,6,241), (381,4,241),
      (508,3,241), (762,2,241), (763,2,241), (509,3,241), (191,8,241), (382,4,241),
      (764,2,241), (153,10,241), (306,5,241), (510,3,241), (765,2,241), (799,2,251),
      (320,5,251), (800,2,251), (811,2,257), (541,3,257), (812,2,257), (271,6,257),
      (542,3,257), (813,2,257), (334,5,263), (835,2,263), (557,3,263), (152,11,263),
      (209,8,263), (418,4,263), (836,2,263), (279,6,263), (558,3,263), (837,2,263),
      (335,5,263), (419,4,263), (838,2,263), (559,3,263), (839,2,263), (210,8,263),
      (280,6,263), (336,5,263), (420,4,263), (560,3,263), (840,2,263), (841,2,263),
      (187,9,263), (561,3,263), (421,4,263), (842,2,263), (337,5,263), (281,6,263),
      (562,3,263), (843,2,263), (211,8,263), (422,4,263), (844,2,263), (563,3,263),
      (169,10,263), (338,5,263), (845,2,263), (423,4,263), (564,3,263), (846,2,263),
      (862,2,269), (345,5,269), (575,3,269), (863,2,269), (192,9,269), (288,6,269),
      (432,4,269), (576,3,269), (864,2,269), (91,19,269), (346,5,269), (865,2,269),
      (866,2,269), (871,2,271), (436,4,271), (872,2,271), (349,5,271), (291,6,271),
      (582,3,271), (873,2,271), (298,6,277), (447,4,277), (596,3,277), (894,2,277),
      (76,24,281), (114,16,281), (228,8,281), (304,6,281), (456,4,281), (608,3,281),
      (912,2,281), (365,5,281), (913,2,281), (457,4,281), (914,2,281), (366,5,281),
      (915,2,281), (66,28,283), (616,3,283), (924,2,283), (925,2,283), (617,3,283),
      (926,2,283), (618,3,283), (927,2,283), (928,2,283), (619,3,283), (929,2,283),
      (310,6,283), (372,5,283), (465,4,283), (620,3,283), (930,2,283)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep5 : through 2048 309
    0x4000000000003fe0000007f00f000040000387c0007ff800003801800000003c0fc01f0030e0fe000000100000060fc0001f0f7e107c7f801fe0036070001078f7383fc7c3f3008193c0fc00df83ffe39f6cfe2707d82b807ff5ef9ffdbc7fcfd7f9d015ee5fbfbfafffd37fdfffef3fdfffffffffffffffffffffffffffc0 := by
  refine link sweep4 2048 309 _
    [
      (174,11,293), (319,6,293), (638,3,293), (957,2,293), (383,5,293), (958,2,293),
      (639,3,293), (959,2,293), (240,8,293), (384,5,293), (480,4,293), (640,3,293),
      (960,2,293), (961,2,293), (641,3,293), (481,4,293), (962,2,293), (175,11,293),
      (214,9,293), (321,6,293), (642,3,293), (963,2,293), (482,4,293), (964,2,293),
      (643,3,293), (965,2,293), (507,4,307), (676,3,307), (1014,2,307)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep6 : through 2914 421
    0x40000000000cffe0000f87f02f3800c03803c7c0047ffffc0038c1840360003c2fc3ff0130e0fff043071081c0660fc003ff0f7e107c7f811ff043627cec3078ff383fc7f3f340e59bc2ffe0dfa3ffe39f7cffef37d8af83fff5ef9ffdbeffcfd7fddd95ee5fbfbfefffd7ffffffef3fffffffffffffffffffffffffffffc0 := by
  refine link sweep5 2914 421 _
    [
      (688,3,311), (413,5,311), (159,13,311), (689,3,311), (517,4,311), (347,6,313),
      (694,3,313), (350,6,317), (525,4,317), (700,3,317), (701,3,317), (263,8,317),
      (526,4,317), (162,13,317), (234,9,317), (351,6,317), (702,3,317), (527,4,317),
      (703,3,317), (117,19,331), (741,3,331), (556,4,331), (445,5,331), (742,3,331),
      (743,3,331), (223,10,331), (446,5,331), (744,3,331), (149,15,331), (745,3,331),
      (227,10,337), (454,5,337), (757,3,337), (568,4,337), (781,3,347), (469,5,347),
      (782,3,347), (784,3,349), (785,3,349), (397,6,353), (794,3,353), (806,3,359),
      (807,3,359), (826,3,367), (827,3,367), (414,6,367), (621,4,367), (828,3,367),
      (226,11,367), (829,3,367), (311,8,367), (622,4,367), (415,6,367), (830,3,367),
      (623,4,367), (831,3,367), (499,5,367), (312,8,367), (416,6,367), (624,4,367),
      (832,3,367), (833,3,367), (625,4,367), (417,6,367), (834,3,367), (425,6,373),
      (850,3,373), (435,6,379), (522,5,379), (870,3,379), (653,4,379), (523,5,379),
      (327,8,379), (654,4,379), (662,4,383), (883,3,383), (265,10,383), (530,5,383),
      (442,6,383), (663,4,383), (884,3,383), (531,5,383), (885,3,383), (664,4,383),
      (671,4,389), (537,5,389), (895,3,389), (340,8,397), (680,4,397), (907,3,397),
      (681,4,397), (908,3,397), (909,3,397), (341,8,397), (682,4,397), (550,5,401),
      (917,3,401), (935,3,409), (468,6,409), (936,3,409), (937,3,409), (938,3,409),
      (352,8,409), (704,4,409), (313,9,409), (939,3,409), (322,9,419), (966,3,419),
      (967,3,419), (970,3,421), (182,16,421), (224,13,421), (364,8,421), (728,4,421),
      (971,3,421)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep7 : through 4041 557
    0x80478e00040c1cffe0002fc7f02f7838dc3b03f7c0347ffffe03bfc18e23ec03bc2fcbff0333e7fff7c3071381d077cfdc0bffcfff9c7cff811ff0437a7eecb37bff3a7fc7fbf3c5e59fc6ffe1ffb3ffeb9fffffff77dcfff3fff7ef9fffbeffdfd7fddf97fe7fffbfffffffffffffef3fffffffffffffffffffffffffffffc0 := by
  refine link sweep6 4041 557 _
    [
      (583,5,421), (324,9,421), (486,6,421), (729,4,421), (972,3,421), (273,11,431),
      (1001,3,431), (1002,3,431), (1003,3,431), (1007,3,433), (767,4,439), (1023,3,439),
      (614,5,439), (512,6,439), (768,4,439), (205,15,439), (615,5,439), (769,4,439),
      (342,9,439), (513,6,439), (778,4,443), (519,6,443), (779,4,443), (317,10,449),
      (634,5,449), (793,4,449), (529,6,449), (635,5,449), (212,15,449), (318,10,449),
      (636,5,449), (795,4,449), (646,5,457), (808,4,457), (539,6,457), (647,5,457),
      (809,4,457), (360,9,457), (405,8,457), (540,6,457), (648,5,457), (810,4,457),
      (361,9,457), (163,20,461), (326,10,461), (652,5,461), (815,4,461), (408,8,461),
      (816,4,461), (297,11,461), (817,4,461), (165,20,463), (330,10,463), (660,5,463),
      (825,4,463), (426,8,479), (852,4,479), (379,9,479), (853,4,479), (217,16,487),
      (434,8,487), (868,4,487), (695,5,487), (316,11,487), (869,4,487), (348,10,487),
      (696,5,487), (697,5,487), (698,5,487), (880,4,491), (881,4,491), (712,5,499),
      (890,4,499), (396,9,499), (594,6,499), (891,4,499), (713,5,499), (892,4,499),
      (595,6,499), (714,5,499), (599,6,503), (899,4,503), (180,20,503), (225,16,503),
      (450,8,503), (600,6,503), (720,5,503), (900,4,503), (901,4,503), (721,5,503),
      (455,8,509), (910,4,509), (607,6,509), (747,5,521), (467,8,521), (934,4,521),
      (198,19,523), (627,6,523), (941,4,523), (489,8,541), (978,4,541), (783,5,541),
      (979,4,541), (986,4,547), (789,5,547), (252,16,557), (448,9,557), (504,8,557),
      (672,6,557), (1008,4,557), (1009,4,557), (367,11,557), (673,6,557), (505,8,557),
      (1010,4,557)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep8 : through 4096 564
    0x805f8e00040c1cffe0002fc7f02f7838dc3b03f7c0347ffffe03bfc18e23ec03bc2fcbff0333e7fff7c3071781d077cfdc0bffcfff9c7cff811ff0437a7eecb37fff3a7fc7fbf3c7e59fc6ffe1ffb3ffeb9fffffff77dcfff3fff7ef9fffbeffffd7fddf97fe7fffbfffffffffffffff3fffffffffffffffffffffffffffffc0 := by
  refine link sweep7 4096 564 _
    [
      (449,9,557), (674,6,557), (1011,4,557), (253,16,557), (506,8,557), (1012,4,557),
      (132,31,563)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep9 : through 6144 801
    0xd8ff8e006c0f1cffff806fe7f03ff83bfc3f03f7c1b47fffff03ffc7fe23ec03bdafcfff7337e7fff7c3071781f077efde1fffdffffc7dff9f1ff0e3fafefcb3ffffbb7ffffbf7d7fdbfd7ffe1ffbbffeb9fffffff7fdefff3fff7ffffffbeffffd7fdffd7feffffffffffffffffffff7fffffffffffffffffffffffffffffc0 := by
  refine link sweep8 6144 801 _
    [
      (222,19,577), (285,15,587), (475,9,587), (855,5,587), (329,13,587), (428,10,587),
      (535,8,587), (856,5,587), (543,8,593), (395,11,593), (207,21,593), (733,6,599),
      (734,6,599), (339,13,599), (551,8,599), (893,5,607), (746,6,607), (896,5,607),
      (569,8,617), (759,6,617), (911,5,617), (190,24,617), (570,8,617), (760,6,617),
      (571,8,619), (286,16,619), (572,8,619), (229,20,619), (458,10,619), (916,5,619),
      (424,11,631), (933,5,631), (292,16,631), (584,8,631), (476,10,641), (952,5,641),
      (953,5,641), (477,10,641), (954,5,641), (955,5,641), (597,8,641), (796,6,641),
      (956,5,641), (797,6,641), (126,38,643), (798,6,643), (801,6,647), (437,11,647),
      (802,6,647), (488,10,653), (976,5,653), (444,11,653), (814,6,653), (977,5,653),
      (987,5,659), (824,6,661), (989,5,661), (495,10,661), (990,5,661), (633,8,677),
      (1013,5,677), (1015,5,677), (511,10,683), (1022,5,683), (661,8,701), (882,6,701),
      (598,9,709), (897,6,709), (626,9,739), (628,9,743), (942,6,743), (951,6,751),
      (443,13,757), (524,11,757), (722,8,757), (645,9,761), (732,8,769), (452,13,773),
      (549,11,787), (1019,6,797), (612,10,797), (1020,6,797)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep10 : through 8192 1028
    0xd8ff8e006c2f1cffff806fe7f3bff87bfe3f33f7c7bc7fffff07ffc7fee3fc07ffafcfff7337e7fff7ff371fe9f0f7efde1fffdffffc7dffdfdff4ebfafffcbbffffbb7ffffbf7d7fdbff7ffe1ffbfffeb9ffffffffffffff3fff7ffffffbfffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep9 8192 1028 _
    [
      (691,9,809), (328,19,811), (567,11,811), (693,9,811), (208,30,811), (780,8,811),
      (574,11,821), (333,19,823), (791,8,823), (667,10,859), (515,13,863), (670,10,863),
      (761,9,881), (685,10,881), (221,31,881), (857,8,881), (264,26,883), (429,16,883),
      (528,13,883), (858,8,883), (690,10,887), (790,9,911), (547,13,911), (127,56,911),
      (889,8,911), (554,13,919), (343,21,919), (655,11,919), (243,30,929), (919,8,937),
      (566,13,937), (669,11,937), (920,8,937), (818,9,937), (921,8,937), (675,11,941),
      (394,19,947), (684,11,953), (692,11,967), (851,9,971), (766,10,971), (219,35,971),
      (770,10,977), (981,8,991), (876,9,997), (877,9,997), (902,9,1021)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep11 : through 10240 1254
    0xdaff8fc16d2fdeffff946ffff3bff87bfe7fbbf7cfbc7fffffc7ffe7fee3fd5fffafdfff7337fffff7ff375ffff5f7efde5fffdffffc7fffffdff4fbfafffcffffffbfffffffffd7ffbff7ffebffbfffeb9ffffffffffffff3fff7ffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep10 10240 1254 _
    [
      (514,16,1031), (748,11,1031), (823,10,1031), (518,16,1039), (441,19,1049), (931,9,1049),
      (774,11,1061), (946,9,1061), (656,13,1063), (948,9,1063), (776,11,1063), (409,21,1069),
      (859,10,1069), (573,15,1069), (459,19,1087), (969,9,1087), (875,10,1091), (974,9,1093),
      (548,16,1093), (585,15,1093), (975,9,1093), (678,13,1097), (233,38,1103), (466,19,1103),
      (805,11,1103), (984,9,1103), (886,10,1103), (992,9,1109), (1000,9,1117), (822,11,1123),
      (715,13,1151), (716,13,1151), (245,38,1151), (490,19,1151), (932,10,1153), (879,11,1193),
      (487,20,1201), (411,24,1217), (658,15,1217), (665,15,1229), (998,10,1229), (666,15,1229),
      (999,10,1229), (668,15,1231), (771,13,1231), (772,13,1231), (630,16,1237), (1017,10,1249)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep12 : through 12288 1469
    0xdaff8fc76d2fdefffff46ffff3bffb7bfe7fbbf7cfbc7fffffc7ffffffe3ff5fffefdffff337fffff7ff3fdffff5f7efdf5ffffffffc7fffffdffdfffafffdffffffbfffffffffd7ffbfffffebffbfffebbffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep11 12288 1469 _
    [
      (803,13,1277), (949,11,1277), (373,28,1277), (950,11,1277), (804,13,1277), (552,19,1283),
      (679,16,1321), (520,21,1327), (546,20,1327), (993,11,1327), (683,16,1327), (994,11,1327),
      (758,15,1373), (613,19,1399), (555,21,1399), (777,15,1399), (904,13,1409), (735,16,1409),
      (905,13,1409), (270,44,1423), (792,15,1423), (314,38,1429), (427,28,1433), (632,19,1439)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep13 : through 14336 1681
    0xdaff8fe77deffefffffd6ffff3bffb7ffeffbbffcffc7fffffefffffffe3ff5fffefdffff737fffff7ff3fdffff7f7efdf5ffffffffdffffffdffdfffaffffffffffffffffffffd7ffbffffffbffbffffbbffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep12 14336 1681 _
    [
      (947,13,1471), (821,15,1471), (591,21,1481), (592,21,1483), (657,19,1489), (521,24,1493),
      (973,13,1511), (982,13,1523), (412,31,1523), (983,13,1523), (494,26,1531), (988,13,1531),
      (997,13,1543), (867,15,1549), (819,16,1559), (380,35,1579), (887,15,1579), (898,15,1597),
      (854,16,1613), (315,44,1637), (730,19,1637), (944,15,1667)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep14 : through 16384 1900
    0xfbffefeffdeffefffffd6ffff3bffb7ffeffbbffcffeffffffeffffffff7ffdfffeffffff737fffff7ff3fdffff7f7efdf5fffffffffffffffdffdfffffffffffffffffffffffff7ffbffffffffffffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep13 16384 1900 _
    [
      (775,19,1723), (995,15,1747), (788,19,1753), (749,20,1753), (538,28,1759), (1021,15,1789),
      (593,26,1801), (398,39,1811), (786,20,1831), (299,53,1847), (453,35,1847), (991,16,1847),
      (410,39,1861), (536,30,1871), (1005,16,1871), (847,19,1873), (1006,16,1873), (849,19,1877),
      (1016,16,1889)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep15 : through 18432 2110
    0xfbffefeffdeffefffffdeffff3bffb7ffeffbbffcffeffffffefffffffffffdfffefffffff37fffff7ff3fdffff7ffefdfdfffffffffffffffdffdfffffffffffffffffffffffff7ffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep14 18432 2110 _
    [
      (787,21,1913), (651,26,1951), (378,46,1999), (731,24,2017), (631,28,2029), (943,19,2053)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep16 : through 20480 2312
    0xfbffefeffdfffefffffdeffff3bfff7ffefffbffcffeffffffefffffffffffdfffefffffff37fffff7ff3ffffff7ffefdfdfffffffffffffffdffdfffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep15 20480 2312 _
    [
      (878,21,2111), (980,19,2129), (906,21,2161), (374,53,2243), (677,30,2293)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep17 : through 22528 2517
    0xfbffefeffdfffefffffdeffff3bfff7ffefffbffcffeffffffefffffffffffdfffefffffff37fffff7ff3ffffff7ffefdfdfffffffffffffffdffdfffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep16 22528 2517 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep18 : through 24576 2725
    0xfbffeffffdfffefffffdfffff3bfff7fffffffffeffeffffffefffffffffffdfffffffffff37fffff7ff3ffffff7ffefdfffffffffffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep17 24576 2725 _
    [
      (451,50,2521), (940,24,2521), (874,26,2539), (888,26,2579), (438,53,2591), (756,31,2609),
      (629,38,2659), (996,24,2659), (861,28,2683)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep19 : through 26624 2918
    0xfbffeffffdfffffffffdfffffbbfff7fffffffffeffeffffffefffffffffffdfffffffffff77fffff7ff3ffffff7ffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep18 26624 2918 _
    [
      (565,44,2749), (968,26,2777), (726,35,2801), (553,46,2803), (923,28,2843)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep20 : through 28672 3124
    0xfbffeffffdfffffffffdfffffbbfff7fffffffffeffeffffffefffffffffffdfffffffffff7fffffffffbfffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep19 28672 3124 _
    [
      (687,39,2939), (659,41,2963), (723,38,3001), (699,41,3121)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep21 : through 30720 3314
    0xfbffeffffdfffffffffdfffffbbfff7fffffffffeffeffffffefffffffffffdfffffffffffffffffffffbfffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep20 30720 3314 _
    [
      (727,41,3229)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep22 : through 32768 3512
    0xfbffeffffdfffffffffdffffffbfff7fffffffffeffeffffffefffffffffffdfffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep21 32768 3512 _
    [
      (686,45,3329), (922,35,3461)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep23 : through 34816 3716
    0xfbffeffffdfffffffffdffffffbfff7fffffffffeffeffffffefffffffffffdfffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep22 34816 3716 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep24 : through 36864 3908
    0xffffeffffdffffffffffffffffffff7fffffffffeffeffffffefffffffffffdfffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep23 36864 3908 _
    [
      (1018,35,3793), (918,39,3803), (945,39,3907)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep25 : through 38912 4098
    0xffffeffffdffffffffffffffffffff7fffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep24 38912 4098 _
    [
      (860,44,4001), (848,45,4027)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep26 : through 40960 4288
    0xffffeffffdffffffffffffffffffff7fffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep25 40960 4288 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep27 : through 43008 4495
    0xffffeffffdffffffffffffffffffff7fffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep26 43008 4495 _
    [
      (773,53,4289), (644,66,4447)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep28 : through 45056 4678
    0xfffffffffdffffffffffffffffffff7fffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep27 45056 4678 _
    [
      (637,68,4519), (1004,44,4597)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep29 : through 47104 4858
    0xfffffffffdffffffffffffffffffff7fffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep28 47104 4858 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep30 : through 49152 5051
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep29 49152 5051 _
    [
      (903,53,4933)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep31 : through 51200 5239
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep30 51200 5239 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep32 : through 53248 5432
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep31 53248 5432 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep33 : through 55296 5616
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep32 55296 5616 _
    [
      (820,65,5437)
    ] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep34 : through 57344 5814
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep33 57344 5814 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep35 : through 59392 6003
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep34 59392 6003 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep36 : through 61440 6179
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep35 61440 6179 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep37 : through 63488 6363
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep36 63488 6363 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep38 : through 65536 6542
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep37 65536 6542 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep39 : through 67584 6734
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep38 67584 6734 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep40 : through 69632 6906
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep39 69632 6906 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep41 : through 71680 7095
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep40 71680 7095 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep42 : through 73728 7281
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep41 73728 7281 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep43 : through 75776 7465
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep42 75776 7465 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep44 : through 77824 7649
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep43 77824 7649 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep45 : through 79872 7824
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep44 79872 7824 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep46 : through 81920 8009
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep45 81920 8009 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep47 : through 83968 8187
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep46 83968 8187 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep48 : through 86016 8363
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep47 86016 8363 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep49 : through 88064 8548
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep48 88064 8548 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep50 : through 90112 8727
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep49 90112 8727 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep51 : through 92160 8899
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep50 92160 8899 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep52 : through 94208 9087
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep51 94208 9087 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep53 : through 96256 9271
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep52 96256 9271 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep54 : through 98304 9439
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep53 98304 9439 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep55 : through 100352 9618
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep54 100352 9618 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep56 : through 102400 9805
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep55 102400 9805 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep57 : through 104448 9971
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep56 104448 9971 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep58 : through 106496 10151
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep57 106496 10151 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep59 : through 108544 10324
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep58 108544 10324 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep60 : through 110592 10499
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep59 110592 10499 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep61 : through 112640 10674
    0xfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep60 112640 10674 _
    [] ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma sweep62 : through 113276 10733
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 := by
  refine link sweep61 113276 10733 _
    [
      (985,115,10733)
    ] ?_ ?_ <;> decide +kernel

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a237615_c2_R2.H3 := by
  intro n hn
  have full : Nat.testBit (2^1024 - (63+1)) n.val = true := by
    rw [Nat.testBit_two_pow_sub_succ (by decide +kernel : 63 < 2^1024),
      Nat.testBit_lt_two_pow (show 63 < 2^n.val from
        lt_of_lt_of_le (by decide : 63 < 2^6)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hn))]
    simp [n.isLt]
  rw [show (2:ℕ)^1024 - (63+1) = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 by decide +kernel] at full
  obtain ⟨k,lo,hi,lt,p,q⟩ := sweep62.2 n.val full
  exact ⟨⟨k, by omega⟩,lo,lt,p,q⟩
