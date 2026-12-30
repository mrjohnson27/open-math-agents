import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Problem: OeisA64313.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1

private def kBound (n : ℕ) : ℕ :=
  (3 * 1000000000 ^ 2 * n ^ 2 - 3141592653 ^ 2) / (12 * 3141592653 * 1000000000)

private def certificate (n : ℕ) : Prop :=
  1000 * n ^ 2 * (12 * 3141592654 * 1000000000 * kBound n + 3141592654 ^ 2) +
      2172 * 3141592654 * 1000000000 ≤ 3000 * 1000000000 ^ 2 * n ^ 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem finiteCertificate1 : ∀ i : Fin 300, certificate (601 + i.val) := by
  unfold certificate
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem finiteCertificate2 : ∀ i : Fin 300, certificate (901 + i.val) := by
  unfold certificate
  decide +kernel

theorem OMA.solution :
    OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ h
  have hLo : (3141592653 : ℝ) ≤ 1000000000 * Real.pi := by
    linarith only [Real.pi_gt_d20]
  have hHi : 1000000000 * Real.pi ≤ (3141592654 : ℝ) := by
    linarith only [Real.pi_lt_d20]
  have hLoSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3141592653) hLo 2
  have hLoMul := mul_le_mul_of_nonneg_right hLo (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have hScaled := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1000000000 ^ 2)
  have hkReal :
      12 * 3141592653 * 1000000000 * (k : ℝ) + 3141592653 ^ 2 ≤
        3 * 1000000000 ^ 2 * (n : ℝ) ^ 2 := by
    nlinarith only [hLoSq, hLoMul, hScaled]
  have hkNat :
      12 * 3141592653 * 1000000000 * k + 3141592653 ^ 2 ≤
        3 * 1000000000 ^ 2 * n ^ 2 := by
    exact_mod_cast hkReal
  have hk : k ≤ kBound n := by
    unfold kBound
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm k]
    omega
  have hnCert : certificate n := by
    by_cases hmid : n ≤ 900
    · let i : Fin 300 := ⟨n - 601, by omega⟩
      have hi : 601 + i.val = n := by dsimp [i]; omega
      exact hi ▸ finiteCertificate1 i
    · let i : Fin 300 := ⟨n - 901, by omega⟩
      have hi : 901 + i.val = n := by dsimp [i]; omega
      exact hi ▸ finiteCertificate2 i
  have hnReal :
      1000 * (n : ℝ) ^ 2 * (12 * 3141592654 * 1000000000 * (kBound n : ℝ) + 3141592654 ^ 2) +
        2172 * 3141592654 * 1000000000 ≤ 3000 * 1000000000 ^ 2 * (n : ℝ) ^ 4 := by
    unfold certificate at hnCert
    exact_mod_cast hnCert
  have hk' : (k : ℝ) ≤ (kBound n : ℝ) := by exact_mod_cast hk
  have hPi0 : (0 : ℝ) ≤ 1000000000 * Real.pi := by positivity
  have hHiSq := pow_le_pow_left₀ hPi0 hHi 2
  have hHiMul := mul_le_mul hHi hk' (Nat.cast_nonneg k) (by norm_num)
  have hTerm :
      (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) * (1000000000 ^ 2 : ℝ) ≤
        12 * 3141592654 * 1000000000 * (kBound n : ℝ) + 3141592654 ^ 2 := by
    nlinarith only [hHiMul, hHiSq]
  have hTerm' := mul_le_mul_of_nonneg_left hTerm (by positivity : 0 ≤ 1000 * (n : ℝ) ^ 2)
  have hRest := mul_le_mul_of_nonneg_right hHi (by norm_num : (0 : ℝ) ≤ 2172 * 1000000000)
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_right hbad (by norm_num : (0 : ℝ) < 1000000000 ^ 2)
  linarith only [hnReal, hTerm', hRest, hbad']
