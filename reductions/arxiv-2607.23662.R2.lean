import OMAStatements.S_arxiv_2607_23662

-- Reduction arxiv-2607.23662.R2 of Self-Referential Leading Digits of Exponential Sequences: Arithmetic Structure and Certified Search
-- Credit: @Aranduil
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2607_23662_R2

/-!
Fang, arXiv:2607.23662, equations (4) and (5), gives a moving interval
for the phase (m log 2 - log m) / log 10. Center a smaller interval at
1/(8m). Measure distance from the center modulo 1 in units of 1/m.

The two estimates below concern *unrestricted* sums at different scales.
Neither estimate is assumed known. Their constants leave room relative
to the uniform benchmark: the Gaussian integrals over the real line are
√π / 16 and √π / 8. The argument does not assume equidistribution.
-/

private lemma exp_three : (16 : ℝ) < Real.exp 3 := by
  have h : (8 : ℝ)/3 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (16 : ℝ) < (8/3 : ℝ)^3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le _
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

/-- Sufficient inequalities for a decimal prefix, kept strict at both ends. -/
private lemma hit {m k : ℕ} (hm : 3 ≤ m)
    (hl : (k : ℝ) * Real.log 10 + Real.log m < m * Real.log 2)
    (hu : m * (m * Real.log 2 - Real.log m - (k : ℝ) * Real.log 10) < Real.log 10 / 4) :
    m * 10^k ≤ 2^m ∧ 2^m < (m+1)*10^k := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have hten : Real.log 10 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10)]
    linarith [exp_three]
  have hdelta : 1 / ((m : ℝ)+1) ≤ Real.log ((m : ℝ)+1) - Real.log m := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m / ((m : ℝ)+1) by positivity)
    rw [Real.log_div hpos.ne' (by positivity)] at h
    have hsum : (m : ℝ) / (m+1) + 1 / (m+1) = 1 := by
      rw [← add_div, div_self (by positivity)]
    linarith
  have hgap : m * Real.log 2 - Real.log m - (k : ℝ) * Real.log 10 < 1 / ((m : ℝ)+1) := by
    have h₁ : m * Real.log 2 - Real.log m - (k : ℝ) * Real.log 10 < 3 / (4 * (m : ℝ)) := by
      apply (lt_div_iff₀ (by positivity : 0 < 4 * (m : ℝ))).mpr
      linarith
    refine h₁.trans_le ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₁ : (m : ℝ) * 10^k < 2^m := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul hpos.ne'
      (by positivity), Real.log_pow, Real.log_pow]
    linarith
  have h₂ : (2 : ℝ)^m < (m+1) * 10^k := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow]
    linarith
  exact ⟨le_of_lt (by exact_mod_cast h₁), by exact_mod_cast h₂⟩

private lemma near_center {m : ℕ} (hm : 3 ≤ m)
    (h : let r := ((m : ℝ) * Real.log 2 - Real.log m) / Real.log 10 - 1 / (8 * m) + 1/2
         ((m : ℝ) * (Int.fract r - 1/2))^2 < 1/64) :
    ∃ k : ℕ, m * 10^k ≤ 2^m ∧ 2^m < (m+1)*10^k := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have hten : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let r := ((m : ℝ) * Real.log 2 - Real.log m) / Real.log 10 - 1 / (8 * m) + 1/2
  have hr : 0 ≤ r := by
    have hlog := Real.log_lt_log hpos (show (m : ℝ) < 2^m by exact_mod_cast Nat.lt_two_pow_self)
    rw [Real.log_pow] at hlog
    have h₁ := div_nonneg (sub_nonneg.mpr hlog.le) hten.le
    have h₂ : 1 / (8 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp [r]
    linarith
  let k := ⌊r⌋.toNat
  have hk : (k : ℝ) = (⌊r⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hr)
  let u := (m : ℝ) * (Int.fract r - 1/2)
  change u^2 < 1/64 at h
  have hl : 0 < u + 1/8 := by nlinarith
  have hu : u + 1/8 < 1/4 := by nlinarith
  have hid : (u + 1/8) * Real.log 10 =
      m * (m * Real.log 2 - Real.log m - (k : ℝ) * Real.log 10) := by
    rw [hk]
    dsimp only [u, Int.fract, r]
    field_simp
    ring
  refine ⟨k, hit hm ?_ ?_⟩
  · have hh := mul_pos hl hten
    rw [hid] at hh
    have := pos_of_mul_pos_right hh hpos.le
    linarith
  · rw [← hid]
    linarith [mul_lt_mul_of_pos_right hu hten]

/-- Away from the prefix interval the wide Gaussian dominates by a factor of 16. -/
private lemma tails (u : ℝ) (hu : 1/64 ≤ u^2) :
    16 * Real.exp (-256 * u^2) ≤ Real.exp (-64 * u^2) := by
  calc
    _ ≤ Real.exp 3 * Real.exp (-256 * u^2) :=
      mul_le_mul_of_nonneg_right exp_three.le (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith

/-- A lower estimate for the narrow Gaussian on some arbitrarily long tails. -/
def H1 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ N : ℕ, M ≤ N ∧
    Real.log N / 16 ≤ ∑ m ∈ Finset.Icc M N,
      let r := ((m : ℝ) * Real.log 2 - Real.log m) / Real.log 10 - 1 / (8 * m) + 1/2
      Real.exp (-256 * ((m : ℝ) * (Int.fract r - 1/2))^2)

/-- An eventual upper estimate for the wider Gaussian over all indices from 3. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (∑ m ∈ Finset.Icc 3 N,
      let r := ((m : ℝ) * Real.log 2 - Real.log m) / Real.log 10 - 1 / (8 * m) + 1/2
      Real.exp (-64 * ((m : ℝ) * (Int.fract r - 1/2))^2)) ≤ Real.log N / 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_23662.main := by
  rintro h₁ ⟨B,h₂⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  let M := b + B + 3
  have hM : 3 ≤ M := by dsimp [M]; omega
  obtain ⟨N, hN, hnarrow⟩ := h₁ M hM
  have hwide := h₂ N (by dsimp [M] at hN; omega)
  let u := fun m : ℕ =>
    let r := ((m : ℝ) * Real.log 2 - Real.log m) / Real.log 10 - 1 / (8 * m) + 1/2
    (m : ℝ) * (Int.fract r - 1/2)
  change Real.log N / 16 ≤ ∑ m ∈ Finset.Icc M N, Real.exp (-256 * (u m)^2) at hnarrow
  change (∑ m ∈ Finset.Icc 3 N, Real.exp (-64 * (u m)^2)) ≤ Real.log N / 2 at hwide
  suffices ∃ m ∈ Finset.Icc M N, (u m)^2 < 1/64 by
    obtain ⟨m, hm, hu⟩ := this
    have hmM := (Finset.mem_Icc.mp hm).1
    exact ⟨m, ⟨by omega, near_center (hM.trans hmM) hu⟩, by dsimp [M] at hmM; omega⟩
  by_contra! h
  have hsum : 16 * (∑ m ∈ Finset.Icc M N, Real.exp (-256 * (u m)^2)) ≤
      Real.log N / 2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (s := Finset.Icc M N)
      (fun m hm => tails (u m) (h m hm))) (le_trans ?_ hwide)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hM le_rfl)
      (fun _ _ _ => (Real.exp_pos _).le)
  have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  linarith

end OMA.R_arxiv_2607_23662_R2
