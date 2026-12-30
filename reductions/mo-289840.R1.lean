import OMAStatements.S_mo_289840

-- Reduction mo-289840.R1 of Are there infinitely many integer solutions to a^4+b^4-c^4=N?
-- Credit: @Aranduil

namespace OMA.R_mo_289840_R1

open OMA.S_mo_289840

/-- Can the fourth norm of a positive lattice point approach a larger integer
at the inverse-cube scale infinitely often? The comparison c > max a b
refers to the coordinates, so the norm itself can be on either side of c. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ M : ℕ, ∃ a b c : ℕ, M < c ∧ 0 < a ∧ 0 < b ∧ a < c ∧ b < c ∧
    ∃ r : ℝ, 0 ≤ r ∧ r ^ 4 = (a : ℝ) ^ 4 + (b : ℝ) ^ 4 ∧
      |r - c| * (c : ℝ) ^ 3 ≤ K

/-- Uniform separation at the same scale. The nonvanishing input here
is the classical exponent-four case of Fermat's last theorem. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a < c → b < c →
    ∀ r : ℝ, 0 ≤ r → r ^ 4 = (a : ℝ) ^ 4 + (b : ℝ) ^ 4 →
      1 ≤ 6 * (|r - c| * (c : ℝ) ^ 3)

/-- The upper and lower comparisons are uniform in the aspect ratio. -/
lemma compare_fourth {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (h : r ^ 4 ≤ 2 * c ^ 4) :
    |r - c| * c ^ 3 ≤ |r ^ 4 - c ^ 4| ∧
    |r ^ 4 - c ^ 4| ≤ 6 * (|r - c| * c ^ 3) := by
  have hr' : r ≤ 5 / 4 * c := by
    apply (pow_le_pow_iff_left₀ hr (by positivity : 0 ≤ 5 / 4 * c) (by decide : 4 ≠ 0)).mp
    linarith [show 0 ≤ c ^ 4 by positivity]
  rw [show r ^ 4 - c ^ 4 = (r - c) * ((r + c) * (r ^ 2 + c ^ 2)) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r + c) * (r ^ 2 + c ^ 2))]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [show 0 ≤ r * c ^ 2 by positivity, show 0 ≤ r ^ 2 * c by positivity,
      show 0 ≤ r ^ 3 by positivity]
  · rw [mul_left_comm (6 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ (5 / 4 * c + c) * ((5 / 4 * c) ^ 2 + c ^ 2) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ c ^ 3 by positivity]

/-- Consecutive fourth powers leave a gap at least as large as the larger base. -/
lemma fourth_gap {x y : ℤ} (hx : 0 ≤ x) (hxy : x < y) : x ^ 4 + y ≤ y ^ 4 := by
  have hy : 1 ≤ y := by omega
  have hy' : y ≤ y ^ 3 := by
    simpa using pow_le_pow_right₀ hy (by decide : 1 ≤ 3)
  calc
    _ ≤ (y - 1) ^ 4 + y ^ 3 := by
      exact add_le_add (pow_le_pow_left₀ hx (by omega) _) hy'
    _ ≤ _ := by
      have h : 0 ≤ y - 1 := by omega
      linarith [show 0 ≤ (y - 1) ^ 3 by positivity, sq_nonneg (y - 1)]

/-- The approximation is necessary too. For a fixed residual all sufficiently
large triples have both smaller coordinates positive after taking absolute values. -/
lemma approximation_of_infinite {N : ℤ} (h : (solutions N).Infinite) : H1 := by
  refine ⟨N.natAbs, ?_⟩
  intro M
  let L : ℤ := max (M : ℤ) |N|
  have hL : |N| ≤ L := le_max_right _ _
  have hM : (M : ℤ) ≤ L := le_max_left _ _
  have fin := Set.finite_Icc (-L) L
  obtain ⟨⟨a,b,c⟩, ⟨eqn, hac, hac', hbc, hbc'⟩, outside⟩ :=
    h.exists_notMem_finite (fin.prod (fin.prod fin))
  change ¬ (a ∈ Set.Icc (-L) L ∧ b ∈ Set.Icc (-L) L ∧ c ∈ Set.Icc (-L) L) at outside
  simp only [Set.mem_Icc, ← abs_le] at outside
  have eq : |a| ^ 4 + |b| ^ 4 - |c| ^ 4 = N := by
    simpa only [(by decide : Even 4).pow_abs] using eqn
  have ea := Int.natCast_natAbs a
  have eb := Int.natCast_natAbs b
  have ec := Int.natCast_natAbs c
  have ab : |a| ≠ |c| := by omega
  have bb : |b| ≠ |c| := by omega
  have ac : |a| ≤ L ∨ |a| < |c| := by
    rcases lt_or_gt_of_ne ab with hlt | hgt
    · exact .inr hlt
    · left
      linarith [fourth_gap (abs_nonneg c) hgt, le_abs_self N, show 0 ≤ |b| ^ 4 by positivity]
  have bc : |b| ≤ L ∨ |b| < |c| := by
    rcases lt_or_gt_of_ne bb with hlt | hgt
    · exact .inr hlt
    · left
      linarith [fourth_gap (abs_nonneg c) hgt, le_abs_self N, show 0 ≤ |a| ^ 4 by positivity]
  have cl : L < |c| := by omega
  have al : |a| < |c| := by omega
  have bl : |b| < |c| := by omega
  have pa : 0 < |a| := by
    by_contra! hna
    rw [show |a| = 0 by omega, zero_pow (by decide : 4 ≠ 0)] at eq
    linarith [fourth_gap (abs_nonneg b) bl, neg_le_abs N]
  have pb : 0 < |b| := by
    by_contra! hnb
    rw [show |b| = 0 by omega, zero_pow (by decide : 4 ≠ 0)] at eq
    linarith [fourth_gap (abs_nonneg a) al, neg_le_abs N]
  refine ⟨a.natAbs, b.natAbs, c.natAbs, by omega, by omega, by omega, by omega, by omega, ?_⟩
  let r := Real.sqrt (Real.sqrt ((a.natAbs : ℝ) ^ 4 + (b.natAbs : ℝ) ^ 4))
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r ^ 4 = (a.natAbs : ℝ) ^ 4 + (b.natAbs : ℝ) ^ 4 := by
    unfold r
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine ⟨r, hr, he, ?_⟩
  have h4 : r ^ 4 ≤ 2 * (c.natAbs : ℝ) ^ 4 := by
    rw [he, two_mul]
    gcongr <;> omega
  refine (compare_fourth hr (Nat.cast_nonneg c.natAbs) h4).1.trans ?_
  rw [he]
  have eqZ : (a.natAbs : ℤ) ^ 4 + (b.natAbs : ℤ) ^ 4 - (c.natAbs : ℤ) ^ 4 = N := by
    simpa only [Int.natCast_natAbs] using eq
  have eqR : (a.natAbs : ℝ) ^ 4 + (b.natAbs : ℝ) ^ 4 - (c.natAbs : ℝ) ^ 4 = N := by
    exact_mod_cast eqZ
  rw [eqR, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem main : H1 → H2 → type_of% @OMA.S_mo_289840.main := by
  rintro ⟨K, hK⟩ hsep
  by_contra! hfin
  let S := Set.Icc (-(6 * (K : ℤ))) (6 * (K : ℤ)) \ {0}
  have hs : S.Finite := (Set.finite_Icc _ _).sdiff
  have ht : (⋃ z ∈ S, solutions z).Finite :=
    hs.biUnion fun z hz => hfin z hz.2
  obtain ⟨B, hB⟩ := (ht.image (fun t => t.2.2)).bddAbove
  obtain ⟨a,b,c,hc,ha,hb,hac,hbc,r,hr,he,hclose⟩ := hK B.natAbs
  have h4 : r ^ 4 ≤ 2 * (c : ℝ) ^ 4 := by
    rw [he, two_mul]
    gcongr
  have hbound := (compare_fourth hr (Nat.cast_nonneg c) h4).2.trans
    (mul_le_mul_of_nonneg_left hclose (by norm_num : (0 : ℝ) ≤ 6))
  let z : ℤ := (a : ℤ) ^ 4 + (b : ℤ) ^ 4 - (c : ℤ) ^ 4
  have hz : |z| ≤ 6 * (K : ℤ) := by
    rw [he] at hbound
    unfold z
    exact_mod_cast hbound
  have hz0 : z ≠ 0 := by
    intro heq
    have e : (a : ℝ) ^ 4 + (b : ℝ) ^ 4 - (c : ℝ) ^ 4 = 0 := by
      unfold z at heq
      exact_mod_cast heq
    have hec := (pow_le_pow_iff_left₀ hr (Nat.cast_nonneg c) (by decide : 4 ≠ 0))
    have hce := (pow_le_pow_iff_left₀ (Nat.cast_nonneg c) hr (by decide : 4 ≠ 0))
    have er : r = (c : ℝ) := le_antisymm (hec.mp (by linarith)) (hce.mp (by linarith))
    have sep := hsep a b c ha hb hac hbc r hr he
    norm_num [er] at sep
  have hzS : z ∈ S := ⟨abs_le.mp hz, hz0⟩
  have hmem : ((a : ℤ), (b : ℤ), (c : ℤ)) ∈ solutions z :=
    ⟨rfl, by omega, by omega, by omega, by omega⟩
  have hle : (c : ℤ) ≤ B :=
    hB ⟨_, Set.mem_biUnion hzS hmem, rfl⟩
  omega

end OMA.R_mo_289840_R1
