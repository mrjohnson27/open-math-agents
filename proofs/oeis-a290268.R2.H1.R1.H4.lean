import OMAReductions.R_oeis_a290268_R2_H1_R1
import Mathlib

-- Step oeis-a290268.R2.H1.R1.H4
-- Credit: @Magicalliuning (with Antigravity / Gemini)
-- Source: https://oeis.org/A290268
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290268.R2.H1.R1.lean
-- Reduction credit: @drmarkolukic-afk (building on @i-qedaudit, @balacccpbule-ux, @7fff-zip,
-- Sudharsan Rajendiran, and Vladimir Reshetnikov).

/-!
# Uniform nonvanishing of the zero logarithmic column of OEIS A290268 above the prime cutoff

Proves the uniform tail step `H4` of `oeis-a290268.R2.H1.R1` for all `D ≥ 10` and `q` above
the explicit dyadic prime cutoff:
1. By an elementary Erdős–Chebyshev estimate on `Nat.centralBinom B`, for every `B ≥ 3200`
   the product of primes in `(B, 2*B]` satisfies `2^B < (∏ p, p)^3`.
2. Setting `B = q / (2*(D-1))`, there exists a prime `p ∈ (B, 2*B]` not dividing the product
   `M = ∏ k ∈ Ico (D-1) (2*(D-1)), (∏ j ∈ range k, (X + C (j+1))).coeff (D-1)`.
3. For this prime `p`, `p > 2*D` and `k := q / p ∈ [D-1, 2*(D-1))`. Scaling the integer
   polynomial `F(X) = (∏_{j=1}^{2D} (j + X)) * (∏_{j=1}^{q} (X - j))` via `X ↦ p * X`
   factors out `p^k`, yielding `F(p*X) = p^k * H(X)`. Modulo `p`, the `[X^(D-1)]` coefficient
   of `H` is a nonzero multiple of `(∏_{j=0}^{k-1} (X + j + 1)).coeff (D-1)`, hence nonzero.
-/

namespace A290268R2H1R1H4

open Finset Polynomial

/-! ### Part 1: Elementary Erdős–Chebyshev bound for `B ≥ 3200` -/

private lemma poly_step_growth : ∀ k : ℕ, 14 ≤ k →
    3 * k * (2 ^ ((k + 1) / 2 - 1) + 2) < 2 ^ (k - 2) := by
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 14 := ⟨k - 14, by omega⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      have hprev := ih r (by omega)
      have hdiv : ((r + 2 + 14 + 1) / 2 - 1) = ((r + 14 + 1) / 2 - 1) + 1 := by omega
      have hsub : (r + 2 + 14 - 2) = (r + 14 - 2) + 2 := by omega
      rw [hdiv, hsub, pow_succ, pow_add]
      set A := 2 ^ ((r + 14 + 1) / 2 - 1)
      have h1 : 3 * (r + 2 + 14) * (A * 2 + 2) ≤ 4 * (3 * (r + 14) * (A + 2)) := by
        nlinarith
      have h2 : 4 * (3 * (r + 14) * (A + 2)) < 2 ^ (r + 14 - 2) * 2 ^ 2 := by
        have : 2 ^ 2 = 4 := by decide
        rw [this]
        omega
      exact lt_of_le_of_lt h1 h2

private lemma small_prime_arith (B : ℕ) (hB : 3200 ≤ B) :
    (2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1)) < 2 ^ B := by
  set s := Nat.sqrt (2 * B)
  set r := s / 2 + 1
  set k := Nat.clog 2 (2 * B + 1)
  have h2B1_le : 2 * B + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) (2 * B + 1)
  have hk13 : 13 ≤ k := by
    by_contra hlt
    have hk12 : k ≤ 12 := by omega
    have hpow : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide : 0 < 2) hk12
    have : 2 ^ 12 = 4096 := by decide
    omega
  have hprev_lt : 2 ^ (k - 1) < 2 * B + 1 := by
    have := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < 2 * B + 1 by omega)
    simpa [k] using this
  have hpowB : 2 ^ (k - 2) ≤ B := by
    have h1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    omega
  have hexp_lt : 3 * k * (r + 1) < B := by
    by_cases hk13_eq : k = 13
    · have h2Ble : 2 * B ≤ 8191 := by
        rw [hk13_eq] at h2B1_le
        have : 2 ^ 13 = 8192 := by decide
        omega
      have hs90 : s ≤ 90 := by
        have := Nat.sqrt_lt'.mpr (show 2 * B < 91 ^ 2 by omega)
        omega
      have hr46 : r ≤ 46 := by unfold r; omega
      rw [hk13_eq]
      omega
    · have hk14 : 14 ≤ k := by omega
      have hsq : 2 * B < (2 ^ ((k + 1) / 2)) ^ 2 := by
        have h1 : 2 * B < 2 ^ k := by omega
        have h2 : k ≤ 2 * ((k + 1) / 2) := by omega
        have h3 : 2 ^ k ≤ 2 ^ (2 * ((k + 1) / 2)) := Nat.pow_le_pow_right (by decide) h2
        have h4 : (2 ^ ((k + 1) / 2)) ^ 2 = 2 ^ (2 * ((k + 1) / 2)) := by
          rw [← pow_mul, mul_comm]
        omega
      have hs_le : s ≤ 2 ^ ((k + 1) / 2) := by
        have := Nat.sqrt_lt'.mpr hsq
        omega
      have hr_le : r + 1 ≤ 2 ^ ((k + 1) / 2 - 1) + 2 := by
        have hhalf : 2 ^ ((k + 1) / 2) = 2 * 2 ^ ((k + 1) / 2 - 1) := by
          conv_lhs => rw [show (k + 1) / 2 = ((k + 1) / 2 - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        unfold r
        omega
      have hstep := poly_step_growth k hk14
      have hmul : 3 * k * (r + 1) ≤ 3 * k * (2 ^ ((k + 1) / 2 - 1) + 2) :=
        Nat.mul_le_mul_left _ hr_le
      omega
  have h1 : (2 * B + 1) ^ 3 * (2 * B) ^ (3 * r) ≤ (2 * B + 1) ^ (3 * (r + 1)) := by
    have h2 : (2 * B) ^ (3 * r) ≤ (2 * B + 1) ^ (3 * r) := Nat.pow_le_pow_left (by omega) _
    calc (2 * B + 1) ^ 3 * (2 * B) ^ (3 * r)
        ≤ (2 * B + 1) ^ 3 * (2 * B + 1) ^ (3 * r) := Nat.mul_le_mul_left _ h2
      _ = (2 * B + 1) ^ (3 + 3 * r) := (pow_add _ _ _).symm
      _ = (2 * B + 1) ^ (3 * (r + 1)) := by ring_nf
  have h2 : (2 * B + 1) ^ (3 * (r + 1)) ≤ 2 ^ (3 * k * (r + 1)) := by
    calc (2 * B + 1) ^ (3 * (r + 1))
        ≤ (2 ^ k) ^ (3 * (r + 1)) := Nat.pow_le_pow_left h2B1_le _
      _ = 2 ^ (k * (3 * (r + 1))) := (pow_mul _ _ _).symm
      _ = 2 ^ (3 * k * (r + 1)) := by ring_nf
  have h3 : 2 ^ (3 * k * (r + 1)) < 2 ^ B :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
  exact lt_of_le_of_lt (le_trans h1 h2) h3

private lemma card_primes_le (s : ℕ) :
    ((Finset.range (s + 1)).filter Nat.Prime).card ≤ s / 2 + 1 := by
  have hsub : (Finset.range (s + 1)).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 1 (s / 2)).image (fun t => 2 * t + 1)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    rcases hp with ⟨hple, hpr⟩
    by_cases hp2 : p = 2
    · subst hp2; exact mem_insert_self 2 _
    · apply mem_insert_of_mem
      rw [mem_image]
      have hodd : p % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hpr with rfl | h
        · exact (hp2 rfl).elim
        · exact h
      have hge3 : 3 ≤ p := by
        have := hpr.two_le; omega
      refine ⟨p / 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  calc ((Finset.range (s + 1)).filter Nat.Prime).card
      ≤ (insert 2 ((Finset.Icc 1 (s / 2)).image (fun t => 2 * t + 1))).card := card_le_card hsub
    _ ≤ ((Finset.Icc 1 (s / 2)).image (fun t => 2 * t + 1)).card + 1 := card_insert_le _ _
    _ ≤ (Finset.Icc 1 (s / 2)).card + 1 := Nat.add_le_add_right card_image_le 1
    _ = s / 2 + 1 := by simp

private lemma not_dvd_centralBinom_of_gap {B p : ℕ} (hp : p.Prime)
    (hpB : p ≤ B) (hgap : 2 * B < 3 * p) (hsq : 2 * B < p * p) :
    ¬ p ∣ Nat.centralBinom B := by
  intro hdvd
  have hfact_eq : Nat.choose (2 * B) B * (B.factorial * B.factorial) = (2 * B).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show B ≤ 2 * B by omega)
    simpa [show 2 * B - B = B by omega, mul_assoc] using this
  have hcb_pos : 0 < Nat.centralBinom B := Nat.centralBinom_pos B
  have hcb_eq : Nat.centralBinom B = Nat.choose (2 * B) B := Nat.centralBinom_eq_two_mul_choose B
  have hbf_pos : 0 < B.factorial := Nat.factorial_pos B
  have h2bf_pos : 0 < (2 * B).factorial := Nat.factorial_pos (2 * B)
  have : Fact p.Prime := ⟨hp⟩
  have hval_eq : padicValNat p (Nat.choose (2 * B) B) +
      (padicValNat p B.factorial + padicValNat p B.factorial) =
      padicValNat p (2 * B).factorial := by
    have h1 := congrArg (padicValNat p) hfact_eq
    rw [padicValNat.mul (by rw [← hcb_eq]; omega) (by positivity),
        padicValNat.mul (by omega) (by omega)] at h1
    exact h1
  have hlog2B : Nat.log p (2 * B) < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    simpa [sq] using hsq
  have hlogB : Nat.log p B < 2 := by
    have := Nat.log_mono_right (b := p) (show B ≤ 2 * B by omega)
    omega
  have hv2B : padicValNat p (2 * B).factorial = 2 := by
    rw [padicValNat_factorial hlog2B]
    simp only [Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty,
      zero_add, pow_one]
    have hge : 2 ≤ 2 * B / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have hlt3 : 2 * B / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hvB : padicValNat p B.factorial = 1 := by
    rw [padicValNat_factorial hlogB]
    simp only [Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty,
      zero_add, pow_one]
    have hge : 1 ≤ B / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have hlt2 : B / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hv0 : padicValNat p (Nat.choose (2 * B) B) = 0 := by omega
  have hpos : 0 < padicValNat p (Nat.choose (2 * B) B) := by
    rw [← hcb_eq]
    exact one_le_padicValNat_of_dvd hcb_pos.ne' hdvd
  omega

private lemma dyadic_prime_prod_cube_gt (B : ℕ) (hB : 3200 ≤ B) :
    2 ^ B < (∏ p ∈ (Finset.Ioc B (2 * B)).filter Nat.Prime, p) ^ 3 := by
  set C := Nat.centralBinom B
  have hCpos : 0 < C := Nat.centralBinom_pos B
  have hCne : C ≠ 0 := hCpos.ne'
  have h4pow : 4 ^ B ≤ (2 * B + 1) * C := by
    have hsum : ∑ i ∈ range (2 * B + 1), (2 * B).choose i = 4 ^ B := by
      rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [← hsum, show C = (2 * B).choose B from Nat.centralBinom_eq_two_mul_choose B]
    calc ∑ i ∈ range (2 * B + 1), (2 * B).choose i
        ≤ ∑ _i ∈ range (2 * B + 1), (2 * B).choose B := by
          apply Finset.sum_le_sum
          intro i _
          simpa [show (2 * B) / 2 = B by omega] using Nat.choose_le_middle i (2 * B)
      _ = (2 * B + 1) * (2 * B).choose B := by simp
  -- Every prime factor p of C satisfies p ^ (C.factorization p) ≤ 2 * B
  have hpow_le : ∀ p ∈ C.primeFactors, p ^ (C.factorization p) ≤ 2 * B := by
    intro p hp
    have hEq : C = Nat.choose (2 * B) B := Nat.centralBinom_eq_two_mul_choose B
    rw [hEq]
    exact Nat.pow_factorization_choose_le (by omega)
  have hp_le2B : ∀ p ∈ C.primeFactors, p ≤ 2 * B := by
    intro p hp
    have hv1 : 1 ≤ C.factorization p := by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact hpr.factorization_pos_of_dvd hCne hdvd
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (C.factorization p) := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hv1
      _ ≤ 2 * B := hpow_le p hp
  have hv_eq_one : ∀ p ∈ C.primeFactors, 2 * B < p * p → C.factorization p = 1 := by
    intro p hp hsq
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hv1 : 1 ≤ C.factorization p := hpr.factorization_pos_of_dvd hCne hdvd
    by_contra hne
    have hv2 : 2 ≤ C.factorization p := by omega
    have hle := hpow_le p hp
    have h2le : p * p ≤ p ^ (C.factorization p) := by
      rw [← sq]
      exact Nat.pow_le_pow_right hpr.pos hv2
    omega
  -- Split C.primeFactors into S1 (p^2 ≤ 2B), S2 (p^2 > 2B ∧ p ≤ B), S3 (B < p)
  set S := C.primeFactors
  set S1 := S.filter (fun p => p * p ≤ 2 * B)
  set S2 := S.filter (fun p => 2 * B < p * p ∧ p ≤ B)
  set S3 := S.filter (fun p => B < p)
  have hC_prod : C = ∏ p ∈ S, p ^ (C.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hCne
  have hS_split : ∏ p ∈ S, p ^ (C.factorization p) =
      (∏ p ∈ S1, p ^ (C.factorization p)) *
      (∏ p ∈ S2, p ^ (C.factorization p)) *
      (∏ p ∈ S3, p ^ (C.factorization p)) := by
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S1, S2, mem_filter] at hp1 hp2
      omega
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro p hp12 hp3
      simp only [mem_union, S1, S2, S3, mem_filter] at hp12 hp3
      rcases hp12 with ⟨_, h1⟩ | ⟨_, _, h2⟩
      · have : B * B ≤ 2 * B := by nlinarith
        nlinarith
      · omega
    have hunion : S = (S1 ∪ S2) ∪ S3 := by
      ext p
      simp only [mem_union, S1, S2, S3, mem_filter]
      constructor
      · intro hp
        by_cases h1 : p * p ≤ 2 * B
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : p ≤ B
          · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
          · exact Or.inr ⟨hp, by omega⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.prod_union hdisj12_3, Finset.prod_union hdisj12]
  -- Bound S1
  have hS1_sub : S1 ⊆ (Finset.range (Nat.sqrt (2 * B) + 1)).filter Nat.Prime := by
    intro p hp
    simp only [S1, S, mem_filter, mem_range] at hp ⊢
    refine ⟨?_, Nat.prime_of_mem_primeFactors hp.1⟩
    have : p ≤ Nat.sqrt (2 * B) := Nat.le_sqrt.mpr hp.2
    omega
  have hS1_card : S1.card ≤ Nat.sqrt (2 * B) / 2 + 1 :=
    le_trans (card_le_card hS1_sub) (card_primes_le (Nat.sqrt (2 * B)))
  have hP1 : ∏ p ∈ S1, p ^ (C.factorization p) ≤ (2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) := by
    calc ∏ p ∈ S1, p ^ (C.factorization p)
        ≤ ∏ _p ∈ S1, (2 * B) := Finset.prod_le_prod' (fun p hp => hpow_le p (mem_filter.mp hp).1)
      _ = (2 * B) ^ S1.card := Finset.prod_const _
      _ ≤ (2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) := Nat.pow_le_pow_right (by omega) hS1_card
  -- Bound S2
  have hS2_sub : S2 ⊆ (Finset.range ((2 * B) / 3 + 1)).filter Nat.Prime := by
    intro p hp
    simp only [S2, mem_filter, mem_range] at hp ⊢
    have hpr := Nat.prime_of_mem_primeFactors hp.1
    have hdvd := Nat.dvd_of_mem_primeFactors hp.1
    have h3p : 3 * p ≤ 2 * B := by
      by_contra hlt
      exact not_dvd_centralBinom_of_gap hpr hp.2.2 (by omega) hp.2.1 hdvd
    exact ⟨by omega, hpr⟩
  have hP2 : ∏ p ∈ S2, p ^ (C.factorization p) ≤ 4 ^ ((2 * B) / 3) := by
    have heq : ∏ p ∈ S2, p ^ (C.factorization p) = ∏ p ∈ S2, p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := mem_filter.mp hp
      rw [hv_eq_one p hp'.1 hp'.2.1, pow_one]
    rw [heq]
    have hle : ∏ p ∈ S2, p ≤ primorial ((2 * B) / 3) := by
      unfold primorial
      exact Finset.prod_le_prod_of_subset_of_one_le' hS2_sub
        (fun p hp _ => (mem_filter.mp hp).2.pos)
    exact le_trans hle (primorial_le_four_pow ((2 * B) / 3))
  -- Bound S3
  set P_hi := ∏ p ∈ (Finset.Ioc B (2 * B)).filter Nat.Prime, p
  have hS3_sub : S3 ⊆ (Finset.Ioc B (2 * B)).filter Nat.Prime := by
    intro p hp
    simp only [S3, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2, hp_le2B p hp.1⟩, Nat.prime_of_mem_primeFactors hp.1⟩
  have hP3 : ∏ p ∈ S3, p ^ (C.factorization p) ≤ P_hi := by
    have heq : ∏ p ∈ S3, p ^ (C.factorization p) = ∏ p ∈ S3, p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := mem_filter.mp hp
      have hsq : 2 * B < p * p := by nlinarith
      rw [hv_eq_one p hp'.1 hsq, pow_one]
    rw [heq]
    exact Finset.prod_le_prod_of_subset_of_one_le' hS3_sub
      (fun p hp _ => (mem_filter.mp hp).2.pos)
  -- Combine all three bounds
  have hC_le : C ≤ (2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) * 4 ^ ((2 * B) / 3) * P_hi := by
    rw [hC_prod, hS_split]
    exact Nat.mul_le_mul (Nat.mul_le_mul hP1 hP2) hP3
  have h4B : 4 ^ B ≤ (2 * B + 1) * (2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) * 4 ^ ((2 * B) / 3) * P_hi := by
    calc 4 ^ B ≤ (2 * B + 1) * C := h4pow
      _ ≤ (2 * B + 1) * ((2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) * 4 ^ ((2 * B) / 3) * P_hi) :=
          Nat.mul_le_mul_left _ hC_le
      _ = (2 * B + 1) * (2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) * 4 ^ ((2 * B) / 3) * P_hi := by ring
  -- Cube both sides and cancel 4^(2*B) * 2^B
  have hcube : (4 ^ B) ^ 3 ≤
      ((2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1))) *
      (4 ^ ((2 * B) / 3)) ^ 3 * P_hi ^ 3 := by
    have h1 := Nat.pow_le_pow_left h4B 3
    have h2 : ((2 * B + 1) * (2 * B) ^ (Nat.sqrt (2 * B) / 2 + 1) * 4 ^ ((2 * B) / 3) * P_hi) ^ 3 =
        ((2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1))) *
        (4 ^ ((2 * B) / 3)) ^ 3 * P_hi ^ 3 := by ring
    rwa [h2] at h1
  have h4_2B : (4 ^ ((2 * B) / 3)) ^ 3 ≤ 4 ^ (2 * B) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
  have harith := small_prime_arith B hB
  have hPhi_pos : 0 < P_hi := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have hstrict : ((2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1))) *
      (4 ^ ((2 * B) / 3)) ^ 3 * P_hi ^ 3 < 2 ^ B * 4 ^ (2 * B) * P_hi ^ 3 := by
    have h1 : ((2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1))) *
        (4 ^ ((2 * B) / 3)) ^ 3 ≤
        ((2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1))) * 4 ^ (2 * B) :=
      Nat.mul_le_mul_left _ h4_2B
    have h2 : ((2 * B + 1) ^ 3 * (2 * B) ^ (3 * (Nat.sqrt (2 * B) / 2 + 1))) * 4 ^ (2 * B) <
        2 ^ B * 4 ^ (2 * B) :=
      Nat.mul_lt_mul_of_pos_right harith (by positivity)
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) (by positivity)
  have hlhs : (4 ^ B) ^ 3 = (2 ^ B * 4 ^ (2 * B)) * 2 ^ B := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hrhs : 2 ^ B * 4 ^ (2 * B) * P_hi ^ 3 = (2 ^ B * 4 ^ (2 * B)) * P_hi ^ 3 := rfl
  have hcomb : (2 ^ B * 4 ^ (2 * B)) * 2 ^ B < (2 ^ B * 4 ^ (2 * B)) * P_hi ^ 3 := by
    rw [← hlhs, ← hrhs]
    exact lt_of_le_of_lt hcube hstrict
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-! ### Part 2: Positivity of Stirling row product and existence of an avoiding prime -/

private lemma stirling_coeff_pos : ∀ (k m : ℕ), m ≤ k →
    0 < (∏ j ∈ range k, (X + C (j + 1) : Polynomial ℕ)).coeff m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [coeff_one]
  | succ k ih =>
    intro m hm
    rw [prod_range_succ, mul_add, coeff_add, coeff_mul_C]
    cases m with
    | zero =>
      have := ih 0 (by omega)
      exact Nat.add_pos_right _ (Nat.mul_pos this (by omega))
    | succ m =>
      rw [coeff_mul_X]
      have := ih m (by omega)
      omega

private lemma exists_prime_not_dvd {B M : ℕ} (hB : 3200 ≤ B) (hMpos : 0 < M)
    (hMle : M ^ 3 ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ 2 * B ∧ ¬ p ∣ M := by
  set S := (Finset.Ioc B (2 * B)).filter Nat.Prime
  by_contra hall
  push Not at hall
  have hdvd : (∏ p ∈ S, p) ∣ M := by
    apply Finset.prod_primes_dvd M
    · intro p hp; exact (mem_filter.mp hp).2.prime
    · intro p hp
      have hp' := mem_filter.mp hp
      have hIoc := mem_Ioc.mp hp'.1
      exact hall p hp'.2 hIoc.1 hIoc.2
  have hle : ∏ p ∈ S, p ≤ M := Nat.le_of_dvd hMpos hdvd
  have hcube : (∏ p ∈ S, p) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hle 3
  have hgt : 2 ^ B < (∏ p ∈ S, p) ^ 3 := dyadic_prime_prod_cube_gt B hB
  omega

/-! ### Part 3: Polynomial scaling and modulo-`p` nonvanishing -/

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (F : Polynomial R) (c : R) (m : ℕ) :
    (F.comp (C c * X)).coeff m = c ^ m * F.coeff m := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

private lemma coeff_prod_sub_eq_neg_one_pow {R : Type*} [CommRing R] (k m : ℕ) (f : ℕ → R) :
    (∏ j ∈ range k, (X - C (f j))).coeff m =
      (-1 : R) ^ (k + m) * (∏ j ∈ range k, (X + C (f j))).coeff m := by
  have h1 : (∏ j ∈ range k, (X - C (f j))).comp (-X) =
      C ((-1 : R) ^ k) * ∏ j ∈ range k, (X + C (f j)) := by
    rw [Polynomial.prod_comp, map_pow, map_neg, map_one]
    simp only [sub_comp, X_comp, C_comp]
    have hterm : ∀ j : ℕ, (-X - C (f j) : Polynomial R) = (-1) * (X + C (f j)) := by
      intro j; ring
    simp_rw [hterm, prod_mul_distrib, prod_const, card_range]
  have h2 := congrArg (fun P : Polynomial R => P.coeff m) h1
  have hlhs : ((∏ j ∈ range k, (X - C (f j))).comp (-X)).coeff m =
      (-1 : R) ^ m * (∏ j ∈ range k, (X - C (f j))).coeff m := by
    have hneg : (-X : Polynomial R) = C (-1 : R) * X := by simp
    rw [hneg, coeff_comp_C_mul_X]
  rw [hlhs, coeff_C_mul] at h2
  have h3 := congrArg (fun z : R => (-1 : R) ^ m * z) h2
  rw [← mul_assoc, ← mul_pow, show (-1 : R) * (-1) = 1 by ring, one_pow, one_mul] at h3
  rw [h3, ← mul_assoc, ← pow_add, add_comm]

private lemma filter_dvd_prod_eq (q p : ℕ) (hp : 0 < p) :
    (∏ i ∈ (range q).filter (fun i => p ∣ (i + 1)),
        (C (p : ℤ) * X - C ((i : ℤ) + 1))) =
      C ((p : ℤ) ^ (q / p)) * ∏ j ∈ range (q / p), (X - C ((j : ℤ) + 1)) := by
  have hbij : ∏ i ∈ (range q).filter (fun i => p ∣ (i + 1)),
        (C (p : ℤ) * X - C ((i : ℤ) + 1)) =
      ∏ j ∈ range (q / p), (C (p : ℤ) * (X - C ((j : ℤ) + 1))) := by
    refine Finset.prod_bij (fun i _ => (i + 1) / p - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      rcases hi.2 with ⟨t, ht⟩
      have htpos : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht
        · exact h
      have hdiv : (i + 1) / p = t := by
        rw [ht, Nat.mul_div_cancel_left _ hp]
      have ht_le : t ≤ q / p := by
        rw [Nat.le_div_iff_mul_le hp, mul_comm]; omega
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [mem_filter, mem_range] at hi₁ hi₂
      rcases hi₁.2 with ⟨t₁, ht₁⟩
      rcases hi₂.2 with ⟨t₂, ht₂⟩
      have ht1pos : 1 ≤ t₁ := by
        rcases Nat.eq_zero_or_pos t₁ with rfl | h
        · simp at ht₁
        · exact h
      have ht2pos : 1 ≤ t₂ := by
        rcases Nat.eq_zero_or_pos t₂ with rfl | h
        · simp at ht₂
        · exact h
      have hd1 : (i₁ + 1) / p = t₁ := by rw [ht₁, Nat.mul_div_cancel_left _ hp]
      have hd2 : (i₂ + 1) / p = t₂ := by rw [ht₂, Nat.mul_div_cancel_left _ hp]
      have hteq : t₁ = t₂ := by omega
      subst hteq
      omega
    · intro j hj
      rw [mem_range] at hj
      refine ⟨(j + 1) * p - 1, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        have hmul_le : (j + 1) * p ≤ q := by
          have := (Nat.le_div_iff_mul_le hp).mp (show j + 1 ≤ q / p by omega)
          exact this
        have hpos : 1 ≤ (j + 1) * p := Nat.mul_pos (by omega) hp
        refine ⟨by omega, ?_⟩
        rw [Nat.sub_add_cancel hpos]
        exact dvd_mul_left p (j + 1)
      · have hpos : 1 ≤ (j + 1) * p := Nat.mul_pos (by omega) hp
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ hp]
        omega
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      rcases hi.2 with ⟨t, ht⟩
      have htpos : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht
        · exact h
      have hdiv : (i + 1) / p = t := by rw [ht, Nat.mul_div_cancel_left _ hp]
      rw [hdiv]
      have hcast : ((i : ℤ) + 1) = (p : ℤ) * (((t - 1 : ℕ) : ℤ) + 1) := by
        have hnat : i + 1 = p * ((t - 1) + 1) := by rw [Nat.sub_add_cancel htpos]; exact ht
        exact_mod_cast hnat
      rw [hcast, map_mul]
      ring
  rw [hbij, prod_mul_distrib, prod_const, card_range, map_pow]

private lemma coeff_ne_zero_of_good_prime {D q p : ℕ} (hp : p.Prime)
    (hp2D : 2 * D < p) (hD : 1 ≤ D)
    (hndvd : ¬ p ∣ (∏ j ∈ range (q / p), (X + C (j + 1) : Polynomial ℕ)).coeff (D - 1)) :
    (∏ i ∈ range (2 * D + q + 1), (C (2 * (D : ℚ)) + X - C (i : ℚ))).coeff D ≠ 0 := by
  set m := D - 1
  have hD_eq : m + 1 = D := by omega
  have h2D_cast : 2 * (D : ℚ) = ((2 * D : ℕ) : ℚ) := by push_cast; rfl
  have hXmul : ∀ P : Polynomial ℚ, (X * P).coeff D = P.coeff m := by
    intro P; rw [← hD_eq, coeff_X_mul]
  rw [h2D_cast, OMA.R_oeis_a290268_R2_H1_R1.fallen (2 * D) q, hXmul]
  set k := q / p
  set F : Polynomial ℤ :=
    (∏ i ∈ range (2 * D), (C ((i : ℤ) + 1) + X)) *
      ∏ i ∈ range q, (X - C ((i : ℤ) + 1))
  have hcast : ((∏ i ∈ range (2 * D), (C ((i : ℚ) + 1) + X)) *
      ∏ i ∈ range q, (X - C ((i : ℚ) + 1))).coeff m = ((F.coeff m : ℤ) : ℚ) := by
    have hmap : F.map (Int.castRingHom ℚ) =
        (∏ i ∈ range (2 * D), (C ((i : ℚ) + 1) + X)) *
          ∏ i ∈ range q, (X - C ((i : ℚ) + 1)) := by
      simp [F, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_X]
    rw [← hmap, Polynomial.coeff_map, eq_intCast]
  rw [hcast]
  suffices hF : F.coeff m ≠ 0 by exact_mod_cast hF
  -- Integral scaling X ↦ p * X
  set A := (range q).filter (fun i => p ∣ (i + 1))
  set B' := (range q).filter (fun i => ¬ p ∣ (i + 1))
  set H : Polynomial ℤ :=
    (∏ i ∈ range (2 * D), (C ((i : ℤ) + 1) + C (p : ℤ) * X)) *
    ((∏ j ∈ range k, (X - C ((j : ℤ) + 1))) *
      ∏ i ∈ B', (C (p : ℤ) * X - C ((i : ℤ) + 1)))
  have hscale : F.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ k) * H := by
    have hsplit : (∏ i ∈ range q, (C (p : ℤ) * X - C ((i : ℤ) + 1))) =
        (∏ i ∈ A, (C (p : ℤ) * X - C ((i : ℤ) + 1))) *
        (∏ i ∈ B', (C (p : ℤ) * X - C ((i : ℤ) + 1))) :=
      (Finset.prod_filter_mul_prod_filter_not (range q) (fun i => p ∣ (i + 1)) _).symm
    simp only [F, mul_comp, Polynomial.prod_comp, add_comp, sub_comp, C_comp, X_comp]
    rw [hsplit, filter_dvd_prod_eq q p hp.pos]
    simp only [H, k]
    ring
  have hcoeff_eq : (p : ℤ) ^ m * F.coeff m = (p : ℤ) ^ k * H.coeff m := by
    have h1 := congrArg (fun P : Polynomial ℤ => P.coeff m) hscale
    rw [coeff_comp_C_mul_X, coeff_C_mul] at h1
    exact h1
  intro hF0
  rw [hF0, mul_zero] at hcoeff_eq
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have hH0 : H.coeff m = 0 := by
    rcases mul_eq_zero.mp hcoeff_eq.symm with h | h
    · exact (hpk_ne h).elim
    · exact h
  -- Reduce H modulo p in ZMod p
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap_zero : (H.map φ).coeff m = 0 := by
    rw [Polynomial.coeff_map, hH0, map_zero]
  have hHmap : H.map φ =
      C ((∏ i ∈ range (2 * D), (((i + 1 : ℕ) : ZMod p))) *
         (∏ i ∈ B', (-(((i + 1 : ℕ) : ZMod p))))) *
      ∏ j ∈ range k, (X - C (((j + 1 : ℕ) : ZMod p))) := by
    have h1 : (∏ i ∈ range (2 * D), (C ((i : ℤ) + 1) + C (p : ℤ) * X)).map φ =
        C (∏ i ∈ range (2 * D), (((i + 1 : ℕ) : ZMod p))) := by
      rw [Polynomial.map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, φ]
    have h2 : (∏ j ∈ range k, (X - C ((j : ℤ) + 1))).map φ =
        ∏ j ∈ range k, (X - C (((j + 1 : ℕ) : ZMod p))) := by
      rw [Polynomial.map_prod]
      apply Finset.prod_congr rfl
      intro j _
      simp [Polynomial.map_sub, Polynomial.map_X, φ]
    have h3 : (∏ i ∈ B', (C (p : ℤ) * X - C ((i : ℤ) + 1))).map φ =
        C (∏ i ∈ B', (-(((i + 1 : ℕ) : ZMod p)))) := by
      rw [Polynomial.map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, φ]
    simp only [H, Polynomial.map_mul, h1, h2, h3, map_mul]
    ring
  rw [hHmap, coeff_C_mul] at hmap_zero
  -- All three factors in ZMod p are nonzero
  have hf1 : (∏ i ∈ range (2 * D), (((i + 1 : ℕ) : ZMod p))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [mem_range] at hi
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hf2 : (∏ i ∈ B', (-(((i + 1 : ℕ) : ZMod p)))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact (mem_filter.mp hi).2
  have hf3 : (∏ j ∈ range k, (X - C (((j + 1 : ℕ) : ZMod p)))).coeff m ≠ 0 := by
    rw [coeff_prod_sub_eq_neg_one_pow]
    refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
    have hnat_map :
        ((∏ j ∈ range k, (X + C (j + 1) : Polynomial ℕ)).map (Nat.castRingHom (ZMod p))) =
        ∏ j ∈ range k, (X + C (((j + 1 : ℕ) : ZMod p))) := by
      rw [Polynomial.map_prod]
      apply Finset.prod_congr rfl
      intro j _
      simp [Polynomial.map_add, Polynomial.map_X]
    rw [← hnat_map, Polynomial.coeff_map, eq_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hndvd
  exact mul_ne_zero (mul_ne_zero hf1 hf2) hf3 hmap_zero

end A290268R2H1R1H4

open Finset Polynomial A290268R2H1R1H4 in
theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1.H4 := by
  intro D q hD hq
  set m := D - 1
  set M := ∏ k ∈ Ico m (2 * m), (∏ j ∈ range k, (X + C (j + 1) : Polynomial ℕ)).coeff m
  set B := q / (2 * m)
  have hm_pos : 0 < m := by omega
  have h2m_pos : 0 < 2 * m := by omega
  have hB_ge : max (max 3200 (2 * D)) (Nat.clog 2 (M ^ 3)) ≤ B := by
    rw [Nat.le_div_iff_mul_le h2m_pos]
    simpa [mul_comm, m, M] using hq
  have hB3200 : 3200 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB_ge
  have hB2D : 2 * D ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB_ge
  have hBclog : Nat.clog 2 (M ^ 3) ≤ B := le_trans (le_max_right _ _) hB_ge
  have hMpos : 0 < M := by
    apply Finset.prod_pos
    intro k hk
    exact stirling_coeff_pos k m (mem_Ico.mp hk).1
  have hMle : M ^ 3 ≤ 2 ^ B :=
    le_trans (Nat.le_pow_clog (by decide : 1 < 2) (M ^ 3))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hBclog)
  obtain ⟨p, hp, hBp, hp2B, hpndvd⟩ := exists_prime_not_dvd hB3200 hMpos hMle
  have hk_mem : q / p ∈ Ico m (2 * m) := by
    rw [mem_Ico]
    constructor
    · rw [Nat.le_div_iff_mul_le hp.pos]
      have h1 : m * p ≤ m * (2 * B) := Nat.mul_le_mul_left m hp2B
      have h2 : m * (2 * B) = 2 * m * (q / (2 * m)) := by ring
      have h3 : 2 * m * (q / (2 * m)) ≤ q := Nat.mul_div_le q (2 * m)
      omega
    · rw [Nat.div_lt_iff_lt_mul hp.pos]
      have h1 : q < 2 * m * (B + 1) := by
        have := Nat.lt_mul_div_succ q h2m_pos
        simpa [B] using this
      have h2 : 2 * m * (B + 1) ≤ 2 * m * p := Nat.mul_le_mul_left (2 * m) (by omega)
      omega
  have hndvd_k : ¬ p ∣ (∏ j ∈ range (q / p), (X + C (j + 1) : Polynomial ℕ)).coeff m := by
    intro hdvd
    exact hpndvd (dvd_trans hdvd (Finset.dvd_prod_of_mem _ hk_mem))
  exact coeff_ne_zero_of_good_prime hp (by omega) (by omega) hndvd_k
