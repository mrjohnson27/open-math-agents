import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R2_H2_R1

-- Step arxiv-2603.17434.R1.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction arxiv-2603.17434.R1.H2.R1.H2.R2.H2.R1
-- Credit: @Aranduil
-- H2 := ∀ a k : ℕ, 3 ≤ a → 1 ≤ k → ∀ b : ℤ,   (S ℤ ((2 * (2 * k + 1) : ℕ) : ℤ)).eval (a : ℤ) ≠ b ^ 2 - 1

/-! If S_{4k+2}(x)+1 is square, normalization at the odd half-index
gives two squares. For odd x the companion factor is impossible by
quadratic reciprocity. For even x, S_{2k+1}(x)/x = S_k(x²-2) is excluded
by the Lucas norm argument, which only requires k ≥ 1. -/

namespace OddHalf
open Polynomial.Chebyshev

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a34df97583fa7e826679eb59586d1d94e2107535/reductions/arxiv-2603.17434.R1.H2.R2.lean (via LTS Wiki)
-- Credit: @bigdegenenergy

private theorem f_zero (k : ℤ) : ((S ℤ ((0 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 1 := by simp
private theorem f_one (k : ℤ) : ((S ℤ ((1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k := by simp
private theorem f_two (k : ℤ) : ((S ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k ^ 2 - 1 := by simp [S_two]

private theorem f_rec (j : ℕ) (k : ℤ) : ((S ℤ ((j + 2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (S_add_two ℤ (j : ℤ))

theorem c_rec (j : ℕ) (k : ℤ) : ((C ℤ ((j + 2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((C ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (C_add_two ℤ (j : ℤ))

private theorem f_step {k : ℤ} (hk : 2 ≤ k) (j : ℕ) :
    0 < ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∧ ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) < ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  induction j with
  | zero => simp [f_zero, f_one]; omega
  | succ j ih =>
    obtain ⟨hp, hlt⟩ := ih
    rw [show j.succ + 1 = j + 2 by omega, f_rec]
    have hm := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) by omega)
    exact ⟨by omega, by linarith⟩

private theorem square_of_coprime_factors {a b r : ℤ} (hb : 0 ≤ b)
    (hcop : IsCoprime a b) (he : a * b = r ^ 2) : IsSquare b := by
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hn
  have hcopN := (Int.isCoprime_iff_nat_coprime.mp hcop).symm
  have hunit : IsUnit (gcd b.natAbs a.natAbs) := by
    rw [gcd_eq_nat_gcd, hcopN.gcd_eq_one]
    exact isUnit_one
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow hunit
    (by simpa only [mul_comm] using hn : b.natAbs * a.natAbs = r.natAbs ^ 2)
  refine ⟨(t : ℤ), ?_⟩
  rw [← pow_two, ← Int.natAbs_of_nonneg hb, ht, Nat.cast_pow]

private theorem f_add (k : ℤ) (m : ℕ) :
    ∀ i : ℕ, ((S ℤ ((m + i + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((S ℤ ((m + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) -
      ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * (S ℤ ((i : ℤ) - 1)).eval k := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp [f_zero, S_neg_one]
  | one =>
    rw [show m + 1 + 1 = m + 2 by omega, f_rec, f_one]
    simp
    ring
  | more i hi hj =>
    have hS (j : ℤ) : (S ℤ (j + 1)).eval k = k * (S ℤ j).eval k - (S ℤ (j - 1)).eval k := by
      simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (S_add_one ℤ j)
    have hh := hS (i : ℤ)
    change (S ℤ ((i : ℤ) + 1)).eval k = k * ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - _ at hh
    rw [show m + (i + 2) + 1 = (m + i + 1) + 2 by omega, f_rec]
    rw [show m + i + 1 + 1 = m + (i + 1) + 1 by omega, hj, hi, f_rec]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_sub_cancel_right]
    rw [show (i : ℤ) + 2 - 1 = (i : ℤ) + 1 by ring, hh]
    ring

private theorem f_invariant (k : ℤ) (m : ℕ) :
    ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2 + ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2 - k * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 1 := by
  simpa using
    congrArg (fun p : Polynomial ℤ => p.eval k) (S_sq_add_S_sq ℤ (m : ℤ))

private theorem c_s_formula (k : ℤ) (m : ℕ) :
    ((C ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 2 * ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - k * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  simpa using
    congrArg (fun p : Polynomial ℤ => p.eval k) (C_eq_S_sub_X_mul_S ℤ ((m : ℤ) + 1))

private theorem f_even_add_one (k : ℤ) (m : ℕ) :
    ((S ℤ ((2 * (m+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1 = ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((C ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have hf := f_add k m (m+1)
  rw [show m + (m+1) + 1 = 2 * (m+1) by omega] at hf
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hf
  change ((S ℤ ((2 * (m+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) at hf
  rw [hf, c_s_formula]
  linear_combination -(f_invariant k m)

theorem c_pos {k : ℤ} (hk : 2 ≤ k) (j : ℕ) : 2 ≤ ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have step (i : ℕ) : 2 ≤ ((C ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∧ ((C ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ≤ ((C ℤ ((i+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
    induction i with
    | zero =>
      constructor
      · simp
      · simpa
    | succ i ih =>
      rw [show i.succ + 1 = i + 2 by omega, c_rec]
      have hm := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ ((C ℤ ((i+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) by omega)
      exact ⟨by omega, by linarith⟩
  exact (step j).1

theorem c_double (k : ℤ) (j : ℕ) : ((C ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2 - 2 := by
  have h := congrArg (fun p : Polynomial ℤ => p.eval k) (C_mul_C ℤ (j : ℤ) (j : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero,
    Polynomial.eval_ofNat] at h
  rw [show (j : ℤ) + j = ((2*j : ℕ) : ℤ) by push_cast; ring] at h
  change ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 2 at h
  linarith only [h]

private theorem f_odd_dvd (k : ℤ) (j : ℕ) : k ∣ ((S ℤ ((2*j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  induction j with
  | zero => simpa [f_one]
  | succ j ih =>
    rw [show 2 * j.succ + 1 = (2*j + 1) + 2 by omega, f_rec]
    exact dvd_sub (dvd_mul_right _ _) ih

theorem odd_half_square {k : ℤ} (hk : 3 ≤ k) (d : ℕ)
    (hs : IsSquare (((S ℤ ((2*(2*d+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1)) :
    ∃ a b : ℤ, ((S ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * a ^ 2 ∧ ((C ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * b ^ 2 := by
  obtain ⟨u, hu⟩ := f_odd_dvd k d
  let v := 2*u - ((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)
  have hv : ((C ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * v := by
    rw [c_s_formula, hu]
    dsimp [v]
    ring
  have hInv := f_invariant k (2*d)
  rw [hu] at hInv
  have hcop : IsCoprime u v := by
    refine ⟨k^2*u - k^2*((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 2*((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ), -((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ), ?_⟩
    dsimp [v]
    push_cast at hInv ⊢
    linear_combination hInv
  obtain ⟨r, hr⟩ := hs
  rw [f_even_add_one, hu, hv, ← pow_two] at hr
  have hr' : k^2 * (u*v) = r^2 := by linear_combination hr
  obtain ⟨z, hz⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (show k^2 ∣ r^2 from ⟨u*v, hr'.symm⟩)
  have huv : u*v = z^2 := by
    rw [hz, mul_pow] at hr'
    exact mul_left_cancel₀ (pow_ne_zero _ (by omega : k ≠ 0)) hr'
  have hupos := (f_step (k := k) (by omega) (2*d+1)).1
  rw [hu] at hupos
  have hvpos := c_pos (k := k) (by omega) (2*d+1)
  rw [hv] at hvpos
  have hn (x : ℤ) (hh : 0 < k*x) : 0 ≤ x := by
    exact (pos_of_mul_pos_right hh (by omega)).le
  obtain ⟨a, ha⟩ := square_of_coprime_factors (hn u hupos) hcop.symm
    (by simpa only [mul_comm] using huv : v*u = z^2)
  obtain ⟨b, hb⟩ := square_of_coprime_factors (hn v (by omega)) hcop huv
  exact ⟨a, b, by rw [hu, ha, pow_two], by rw [hv, hb, pow_two]⟩

private theorem f_rec_stride_two (k : ℤ) (n : ℕ) :
    ((S ℤ ((n+4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = (k^2-2) * ((S ℤ ((n+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((n : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have h0 := f_rec n k
  have h1 := f_rec (n+1) k
  have h2 := f_rec (n+2) k
  change ((S ℤ ((n+3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((n+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((n+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) at h1
  change ((S ℤ ((n+4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((n+3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((n+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) at h2
  linear_combination h2 + k*h1 + h0

private theorem f_at_odd (k : ℤ) (d : ℕ) :
    ((S ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((d : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [f_one, f_zero]
  | one =>
    change ((S ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((1 : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ)
    rw [f_rec 1, f_two, f_one, f_one]
    ring
  | more d h0 h1 =>
    have he := f_rec_stride_two k (2*d+1)
    rw [show 2*d+1+4 = 2*(d+2)+1 by omega,
      show 2*d+1+2 = 2*(d+1)+1 by omega, h0, h1] at he
    rw [he, f_rec]
    ring

theorem c_odd_dvd (x : ℤ) (j : ℕ) : x ∣ ((C ℤ ((2*j+1 : ℕ) : ℤ)).eval (x : ℤ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * j.succ + 1 = (2*j+1)+2 by omega, c_rec]
    exact dvd_sub (dvd_mul_right _ _) ih

theorem c_at_mul (k : ℤ) (i j : ℕ) : ((C ℤ ((i*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) : ℤ) : ℤ) := by
  simpa [Polynomial.eval_comp] using
    congrArg (fun p : Polynomial ℤ => p.eval k) (C_mul ℤ (i : ℤ) (j : ℤ))

theorem odd_part (n : ℕ) (hn : 0 < n) :
    ∃ e t : ℕ, n = 2^e * (2*t+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp h
      obtain ⟨e, t, h⟩ := ih u (by omega) (by omega)
      exact ⟨e+1, t, by rw [hu, h, pow_succ]; ring⟩
    · obtain ⟨t, ht⟩ := h
      exact ⟨0, t, by simpa [two_mul] using ht⟩

theorem odd_c_pow_two {k : ℤ} (hk : Odd k) (j : ℕ) : Odd (((C ℤ ((2^j : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) := by
  induction j with
  | zero => simpa using hk
  | succ j ih =>
    rw [pow_succ', c_double]
    obtain ⟨u, hu⟩ := ih
    refine ⟨2*u*(u+1)-1, ?_⟩
    rw [hu]
    ring


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a34df97583fa7e826679eb59586d1d94e2107535/proofs/arxiv-2603.17434.R1.H2.R2.H3.lean (via LTS Wiki)
-- Credit: @bigdegenenergy

-- A companion value at a power of two gives the modulus for the square obstruction.

private theorem c_even_coprime {k : ℤ} (hk : Odd k) (j : ℕ) :
    IsCoprime (((C ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) k := by
  induction j with
  | zero => simpa using Int.isCoprime_two_left.mpr hk
  | succ j ih =>
    rw [show 2 * j.succ = 2*j + 2 by omega, c_rec]
    rw [sub_eq_neg_add]
    exact ih.neg_left.add_mul_left_left (((C ℤ ((2*j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ))

private theorem no_square_for_odd_modulus {N : ℕ} (hN : N % 4 = 3) (r : ℤ) :
    ¬ ((N : ℤ) ∣ r^2 + 1) := by
  intro hd
  have hJ : jacobiSym (-1) N = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hN)),
      ZMod.χ₄_nat_three_mod_four hN]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨(r : ZMod N), ?_⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at hz ⊢
  linear_combination -hz

private theorem no_normalized_square_odd_base {k : ℤ} (hk : 3 ≤ k) (hodd : Odd k)
    {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) {r : ℤ} (hr : ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k*r^2) : False := by
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 0 < n ∧ (m = 4*n+1 ∨ m+1 = 4*n) := by
    have h := Nat.odd_iff.mp hmo
    rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h1 | h3
    · exact ⟨m/4, by omega, Or.inl (by omega)⟩
    · exact ⟨(m+1)/4, by omega, Or.inr (by omega)⟩
  obtain ⟨e, t, hnt⟩ := odd_part n hn
  let d : ℕ := 2^(e+1)
  let L : ℕ := 2*n
  have hdt : L = (2*t+1)*d := by
    dsimp [L, d]
    rw [hnt, pow_succ]
    ring
  have hdL : ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∣ ((C ℤ ((L : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
    rw [hdt, c_at_mul]
    exact c_odd_dvd _ t
  have hL : m = 2*L+1 ∨ m+1 = 2*L := by
    simpa [L, show 2*(2*n)=4*n by omega] using hn'
  have hprod (a b : ℤ) :
      (C ℤ a).eval k * (C ℤ b).eval k =
      (C ℤ (a+b)).eval k + (C ℤ (a-b)).eval k := by
    simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (C_mul_C ℤ a b)
  have hd : ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∣ ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + k := by
    rcases hL with h | h
    · have hp := hprod ((L : ℤ)+1) L
      rw [show (L : ℤ)+1+L = (m : ℤ) by exact_mod_cast (by omega : L+1+L=m),
        show (L : ℤ)+1-L = 1 by ring, C_one, Polynomial.eval_X] at hp
      change (C ℤ ((L : ℤ)+1)).eval k * ((C ℤ ((L : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + k at hp
      rw [← hp]
      exact dvd_mul_of_dvd_right hdL _
    · have hp := hprod L ((L : ℤ)-1)
      rw [show (L : ℤ)+(L-1) = (m : ℤ) by
          have hc : (m : ℤ)+1=2*L := by exact_mod_cast h
          linarith,
        show (L : ℤ)-(L-1) = 1 by ring, C_one, Polynomial.eval_X] at hp
      change ((C ℤ ((L : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * (C ℤ ((L : ℤ)-1)).eval k = ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+k at hp
      rw [← hp]
      exact dvd_mul_of_dvd_left hdL _
  rw [hr, ← mul_add_one] at hd
  have hde : d = 2 * (2^e) := by simp [d, pow_succ']
  have hcop : IsCoprime (((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) k := by
    rw [hde]
    exact c_even_coprime hodd _
  have hd' := hcop.dvd_of_dvd_mul_left hd
  have hcLarge := c_pos (k := k) (by omega) d
  have hcpos : 0 ≤ ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by omega
  have hcmod : ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) % 4 = 3 := by
    rw [hde, c_double, Int.sub_emod, Int.sq_mod_four_eq_one_of_odd (odd_c_pow_two hodd e)]
    decide
  let N := (((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)).natAbs
  have hN : (N : ℤ) = ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := Int.natAbs_of_nonneg hcpos
  have hNmod : N % 4 = 3 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, hN]
    exact hcmod
  exact no_square_for_odd_modulus hNmod r (by rwa [hN])

end OddHalf

-- In finish the index bound is used only for 1 < d + 1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a34df97583fa7e826679eb59586d1d94e2107535/proofs/arxiv-2603.17434.R1.H2.R2.H4.lean (via LTS Wiki)
-- Credit: @Qwert-ly

namespace LucasExclusion

/- Let u + v = x, uv = 1, a = u², b = v². If S_d(a+b) = z², then
   X = a^(d+1), Y = u^d z solve X² - (a²-1)Y² = 1 in ℤ[u].
   Reducing simultaneously at u and v identifies X with the first
   coefficient of a Pell power. Its norm is 1. The recurrences below
   show that only powers 0 and 1 can have this norm. -/

-- The Pell powers of a + √(a² - 1), recorded as two coefficients.
private def p (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 => (a * (p a n).1 + (a^2-1) * (p a n).2, (p a n).1 + a * (p a n).2)

private theorem pell (a : ℝ) (n : ℕ) :
    (p a n).1 ^ 2 - (a^2-1) * (p a n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    simp only [p]
    linear_combination ih

private theorem padd (a : ℝ) (m n : ℕ) :
    p a (m+n) = ((p a m).1 * (p a n).1 + (a^2-1) * (p a m).2 * (p a n).2,
      (p a m).1 * (p a n).2 + (p a m).2 * (p a n).1) := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    change p a ((m+n)+1) = _
    rw [p, ih]
    simp only [p]
    apply Prod.ext <;> dsimp <;> ring

private theorem psub (a : ℝ) {m n d : ℕ} (h : m = d+n) :
    p a d = ((p a m).1 * (p a n).1 - (a^2-1) * (p a m).2 * (p a n).2,
      (p a m).2 * (p a n).1 - (p a m).1 * (p a n).2) := by
  rw [h, padd]
  apply Prod.ext <;> dsimp
  · linear_combination -(p a d).1 * pell a n
  · linear_combination -(p a d).2 * pell a n

-- Products across the two real embeddings. The cross term has coefficient -D.
private def q (D : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | n+2 => (2 * (q D (n+1)).1 - 2*D * (q D (n+1)).2 - (q D n).1,
      2 * (q D (n+1)).2 + 2 * (q D (n+1)).1 - (q D n).2)

private def A (D : ℤ) (n : ℕ) := (q D n).1
private def B (D : ℤ) (n : ℕ) := (q D n).2

private theorem prod_formula {a b : ℝ} {D : ℤ}
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) {m n d : ℕ} (h : m = d+n) :
    (p a (m+n)).1 * (p b (m+n)).1 + (p a d).1 * (p b d).1 =
      2*((p a m).1 * (p b m).1)*((p a n).1 * (p b n).1) -
      2*D*((p a m).2 * (p b m).2)*((p a n).2 * (p b n).2) ∧
    (p a (m+n)).2 * (p b (m+n)).2 + (p a d).2 * (p b d).2 =
      2*((p a m).2 * (p b m).2)*((p a n).1 * (p b n).1) +
      2*((p a m).1 * (p b m).1)*((p a n).2 * (p b n).2) := by
  rw [padd, padd b, psub a h, psub b h, hD]
  constructor <;> dsimp <;> ring

private theorem q_eval {a b : ℝ} {D : ℤ} (hab : a*b = 1)
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) (n : ℕ) :
    (A D n : ℝ) = (p a n).1 * (p b n).1 ∧
    (B D n : ℝ) = (p a n).2 * (p b n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, B, q, p]
  | one => simp [A, B, q, p, hab]
  | more n h k =>
    have hh := prod_formula hD (show n+1 = n+1 by rfl)
    have h1 (c : ℝ) : p c 1 = (c,1) := by simp [p]
    rw [h1 a, h1 b] at hh
    simp only [hab, mul_one] at hh
    unfold A B at h k ⊢
    simp only [q]
    push_cast
    rw [h.1, h.2, k.1, k.2]
    constructor <;> linarith only [hh.1, hh.2]

private structure Laws (D : ℤ) : Prop where
  dbl : ∀ n, A D (2*n) = 2*(A D n)^2 - 2*D*(B D n)^2 - 1
  snd : ∀ n, B D (2*n) = 4 * A D n * B D n
  adj : ∀ m n, (m = n+1 ∨ n = m+1) →
    A D (m+n) = 2*A D m*A D n - 2*D*B D m*B D n - 1

private theorem laws {a b : ℝ} {D : ℤ} (hab : a*b = 1)
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) : Laws D := by
  have aux (m n d : ℕ) (h : m = d+n) :
      A D (m+n) + A D d = 2*A D m*A D n - 2*D*B D m*B D n ∧
      B D (m+n) + B D d = 2*B D m*A D n + 2*A D m*B D n := by
    have hh := prod_formula hD h
    simp only [fun i => (q_eval hab hD i).1.symm, fun i => (q_eval hab hD i).2.symm] at hh
    exact_mod_cast hh
  have a0 : A D 0 = 1 := rfl
  have a1 : A D 1 = 1 := rfl
  have b0 : B D 0 = 0 := rfl
  constructor
  · intro n
    have hh := (aux n n 0 (by omega)).1
    rw [a0] at hh
    rw [two_mul]
    linarith
  · intro n
    have hh := (aux n n 0 (by omega)).2
    rw [b0] at hh
    rw [two_mul]
    linarith
  · intro m n h
    rcases h with h | h
    · have hh := (aux m n 1 (by omega)).1
      rw [a1] at hh
      linarith
    · have hh := (aux n m 1 (by omega)).1
      rw [a1, add_comm n m] at hh
      linarith

-- Basic congruences from the linear recurrence.
private theorem basic (D : ℤ) (n : ℕ) :
    2*D ∣ A D n - 1 ∧ B D n % 2 = (n : ℤ) % 2 ∧
    (n % 2 = 1 → 4*D ∣ A D n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, B, q]
  | one => simp [A, B, q]
  | more n h k =>
    have hA : A D (n+2) = 2*A D (n+1) - 2*D*B D (n+1) - A D n := by
      simp only [A, B, q]
    have hB : B D (n+2) = 2*B D (n+1) + 2*A D (n+1) - B D n := by
      simp only [A, B, q]
    obtain ⟨u, hu⟩ := h.1
    obtain ⟨v, hv⟩ := k.1
    rw [hA, hB]
    refine ⟨⟨2*v - B D (n+1) - u, ?_⟩, by have := h.2.1; omega, ?_⟩
    · linear_combination 2*hv - hu
    · intro hn
      obtain ⟨w, hw⟩ := h.2.2 (by omega)
      obtain ⟨z, hz⟩ : (2 : ℤ) ∣ B D (n+1) := by have := k.2.1; omega
      refine ⟨v - z - w, ?_⟩
      rw [hz]
      linear_combination 2*hv - hw

-- For n = 2*r*m with m odd and r a power of two, keep the exact
-- power of two in A(n)-1 and in A(2n±1)-1 after removing D.
-- The neighboring odd indices are needed for the next doubling.
private def Sharp (D : ℤ) (n : ℕ) (r : ℤ) : Prop :=
  (∃ k : ℤ, Odd k ∧ A D n = 1 + 2*D*r^2*k) ∧
  (∃ l : ℤ, B D n = 4*r^2*l) ∧
  ∀ j : ℕ, (j = 2*n+1 ∨ 2*n = j+1) →
    ∃ k : ℤ, Odd k ∧ A D j = 1 + 4*D*r*k

private theorem sharp_start {D : ℤ} (L : Laws D) (m : ℕ) (hm : m%2 = 1) :
    Sharp D (2*m) 1 := by
  obtain ⟨u, hu⟩ := (basic D m).2.2 hm
  have hb := (basic D m).2.1
  have ho : Odd (B D m) := Int.odd_iff.mpr (by omega)
  have ha : A D m = 1 + 4*D*u := by omega
  let k := 8*u + 16*D*u^2 - (B D m)^2
  have hk : Odd k := by
    have := Int.odd_iff.mp (ho.pow (n := 2))
    apply Int.odd_iff.mpr
    dsimp [k]
    rw [mul_assoc (16 : ℤ)]
    omega
  have he : A D (2*m) = 1 + 2*D*1^2*k := by
    rw [L.dbl, ha]
    dsimp [k]
    ring
  refine ⟨⟨k, hk, he⟩, ⟨A D m * B D m, by rw [L.snd]; ring⟩, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ : ∃ i : ℕ, (2*m = i+1 ∨ i = 2*m+1) ∧ j = 2*m+i :=
    ⟨j-2*m, by omega, by omega⟩
  obtain ⟨v, hv⟩ := (basic D i).2.2 (by omega)
  have hav : A D i = 1 + 4*D*v := by omega
  refine ⟨k + 2*(v + 2*D*k*v - A D m * B D m * B D i), ?_, ?_⟩
  · have := Int.odd_iff.mp hk
    apply Int.odd_iff.mpr
    omega
  · rw [hji, L.adj _ _ hi, he, hav, L.snd]
    ring

private theorem sharp_step {D r : ℤ} (L : Laws D) (hD : Even D)
    {n : ℕ} (h : Sharp D n r) : Sharp D (2*n) (2*r) := by
  obtain ⟨⟨k, hk, ha⟩, ⟨l, hb⟩, hn⟩ := h
  let t := k + D*r^2*k^2 - 4*r^2*l^2
  have ht : Odd t := by
    obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp hD
    have := Int.odd_iff.mp hk
    apply Int.odd_iff.mpr
    dsimp [t]
    rw [hu, mul_assoc (2 : ℤ), mul_assoc (2 : ℤ), mul_assoc (4 : ℤ)]
    omega
  have he : A D (2*n) = 1 + 2*D*(2*r)^2*t := by
    rw [L.dbl, ha, hb]
    dsimp [t]
    ring
  have hf : B D (2*n) = 4*(2*r)^2*(A D n*l) := by
    rw [L.snd, hb]
    ring
  refine ⟨⟨t, ht, he⟩, ⟨_, hf⟩, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ : ∃ i : ℕ, (2*n = i+1 ∨ i = 2*n+1) ∧ j = 2*n+i :=
    ⟨j-2*n, by omega, by omega⟩
  obtain ⟨v, hv, hav⟩ := hn i (by omega)
  refine ⟨v + 2*(r*t + 4*D*r^2*t*v - 2*r*A D n*l*B D i), ?_, ?_⟩
  · have := Int.odd_iff.mp hv
    apply Int.odd_iff.mpr
    omega
  · rw [hji, L.adj _ _ hi, he, hav, hf]
    ring

private theorem sharp_even {D : ℤ} (L : Laws D) (hD : Even D)
    (m : ℕ) (hm : 0 < m) : ∃ r : ℤ, 0 < r ∧ Sharp D (2*m) r := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp he
      obtain ⟨r, hr, hs⟩ := ih u (by omega) (by omega)
      rw [hu]
      exact ⟨2*r, by omega, sharp_step L hD hs⟩
    · exact ⟨1, by decide, sharp_start L m (Nat.odd_iff.mp ho)⟩

private theorem norm_ne {D : ℤ} (L : Laws D) (hD : Even D) (hd : 0 < D)
    (n : ℕ) (hn : 2 ≤ n) : A D n ≠ 1 := by
  intro h
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
    obtain ⟨r, hr, ⟨k, hk, ha⟩, _⟩ := sharp_even L hD m (by omega)
    have hz : 2*D*r^2*k = 0 := by omega
    have h0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have := Int.odd_iff.mp hk
    omega
  · have := Nat.odd_iff.mp ho
    obtain ⟨m, hm, hj⟩ : ∃ m : ℕ, 0 < m ∧ (n = 2*(2*m)+1 ∨ 2*(2*m) = n+1) :=
      ⟨(n+1)/4, by omega, by omega⟩
    obtain ⟨r, hr, _, _, hs⟩ := sharp_even L hD m hm
    obtain ⟨k, hk, ha⟩ := hs n hj
    have hz : 4*D*r*k = 0 := by omega
    have h0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have := Int.odd_iff.mp hk
    omega

-- Elements of the quadratic order, with both embeddings kept together.
private def Rep (u v X X' : ℝ) : Prop :=
  ∃ m n : ℤ, X = m + n*u ∧ X' = m + n*v

private theorem constRep (u v : ℝ) (m : ℤ) : Rep u v m m :=
  ⟨m, 0, by simp, by simp⟩

private theorem subRep {u v X X' Y Y' : ℝ} (h : Rep u v X X') (k : Rep u v Y Y') :
    Rep u v (X-Y) (X'-Y') := by
  obtain ⟨m, n, rfl, rfl⟩ := h
  obtain ⟨i, j, rfl, rfl⟩ := k
  exact ⟨m-i, n-j, by push_cast; ring, by push_cast; ring⟩

private theorem mulRep {u v X X' Y Y' : ℝ} {x : ℤ} (hs : u+v = x) (hp : u*v = 1)
    (h : Rep u v X X') (k : Rep u v Y Y') : Rep u v (X*Y) (X'*Y') := by
  obtain ⟨m, n, rfl, rfl⟩ := h
  obtain ⟨i, j, rfl, rfl⟩ := k
  refine ⟨m*i - n*j, m*j+n*i+n*j*x, ?_, ?_⟩ <;> push_cast <;> rw [← hs] <;>
    linear_combination -(n : ℝ)*j*hp

private theorem powRep {u v X X' : ℝ} {x : ℤ} (hs : u+v = x) (hp : u*v = 1)
    (h : Rep u v X X') (n : ℕ) : Rep u v (X^n) (X'^n) := by
  induction n with
  | zero => simpa using constRep u v 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mulRep hs hp ih h

private theorem smallRep {u v X X' : ℝ} (hg : 3 ≤ u-v)
    (h : Rep u v X X') (hl : -3 < X-X') (hr : X-X' < 3) :
    ∃ m : ℤ, X = m ∧ X' = m := by
  obtain ⟨m, n, hm, hn⟩ := h
  have hz : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have h1 : (1 : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -n)
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ u-v)]
    · exact h
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ u-v)]
  exact ⟨m, by simpa [hz] using hm, by simpa [hz] using hn⟩

private theorem reduce_step {a X Y : ℝ} (ha : 2 ≤ a) (hx : 0 < X)
    (hy : 1 ≤ Y) (he : X^2 - (a^2-1)*Y^2 = 1) :
    0 < a*X - (a^2-1)*Y ∧ 0 ≤ a*Y-X ∧ a*X - (a^2-1)*Y ≤ X-1 := by
  have hd : 0 < a^2-1 := by nlinarith
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < Y := by linarith
  have h1 : X ≤ a*Y := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [show 1 ≤ Y^2 by nlinarith]
  have h2 : 0 < a*X - (a^2-1)*Y := by
    have hh : (a*X - (a^2-1)*Y)*(a*X + (a^2-1)*Y) = X^2 + (a^2-1) := by
      linear_combination (a^2-1)*he
    exact pos_of_mul_pos_left (by rw [hh]; positivity : 0 < (a*X - (a^2-1)*Y)*(a*X + (a^2-1)*Y))
      (by positivity : 0 ≤ a*X + (a^2-1)*Y)
  refine ⟨h2, sub_nonneg.mpr h1, ?_⟩
  have h3 : 1 ≤ (a+1)*Y-X := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ a-1)]

private theorem reduced_zero {u v a b X X' Y Y' : ℝ} (hg : 3 ≤ u-v) (hb : b^2 ≤ 1/2)
    (rx : Rep u v X X') (ry : Rep u v Y Y') (hx : 0 < X) (hy : 0 ≤ Y)
    (hy1 : Y < 1) (he : X^2 - (a^2-1)*Y^2 = 1)
    (he' : X'^2 - (b^2-1)*Y'^2 = 1) :
    X = 1 ∧ Y = 0 ∧ X' = 1 ∧ Y' = 0 := by
  have hy' : Y'^2 ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg Y'), sq_nonneg X']
  have hy2 : -2 < Y' ∧ Y' < 2 := by constructor <;> nlinarith
  obtain ⟨i, hi, hi'⟩ := smallRep hg ry (by linarith) (by linarith)
  have hi0 : 0 ≤ i := by exact_mod_cast (by linarith : 0 ≤ (i : ℝ))
  have hi1 : i < 1 := by exact_mod_cast (by linarith : (i : ℝ) < 1)
  have yz : Y = 0 := by simpa [show i = 0 by omega] using hi
  have yz' : Y' = 0 := by simpa [show i = 0 by omega] using hi'
  rw [yz] at he
  rw [yz'] at he'
  have xx : X = 1 := by nlinarith
  obtain ⟨j, hj, hj'⟩ := smallRep hg rx (by nlinarith) (by nlinarith)
  exact ⟨xx, yz, by linarith, yz'⟩

private theorem backward {a X Y : ℝ} (h : X^2 - (a^2-1)*Y^2 = 1) :
    (a*X - (a^2-1)*Y)^2 - (a^2-1)*(a*Y-X)^2 = 1 := by
  linear_combination h

private theorem recover {a X Y : ℝ} {n : ℕ}
    (h : p a n = (a*X - (a^2-1)*Y, a*Y-X)) : p a (n+1) = (X,Y) := by
  rw [p, h]
  apply Prod.ext <;> dsimp <;> ring

private theorem descent {u v a b : ℝ} {x : ℤ} (hs : u+v = x) (hp : u*v = 1)
    (hg : 3 ≤ u-v) (ha : 2 ≤ a) (hb : b^2 ≤ 1/2) (ra : Rep u v a b)
    (N : ℕ) {X X' Y Y' : ℝ}
    (rx : Rep u v X X') (ry : Rep u v Y Y') (hx : 0 < X) (hy : 0 ≤ Y)
    (he : X^2 - (a^2-1)*Y^2 = 1) (he' : X'^2 - (b^2-1)*Y'^2 = 1)
    (hN : X < N) : ∃ n, p a n = (X,Y) ∧ p b n = (X',Y') := by
  induction N generalizing X X' Y Y' with
  | zero => simp at hN; linarith
  | succ N ih =>
    rcases lt_or_ge Y 1 with h | h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := reduced_zero hg hb rx ry hx hy h he he'
      exact ⟨0, rfl, rfl⟩
    · obtain ⟨hx1, hy1, hlt⟩ := reduce_step ha hx h he
      have rd : Rep u v (a^2-1) (b^2-1) :=
        subRep (powRep hs hp ra 2) (by simpa using constRep u v 1)
      have rx1 := subRep (mulRep hs hp ra rx) (mulRep hs hp rd ry)
      have ry1 := subRep (mulRep hs hp ra ry) rx
      obtain ⟨n, hn, hn'⟩ := ih rx1 ry1 hx1 hy1 (backward he) (backward he')
        (by push_cast at hN; linarith)
      exact ⟨n+1, recover hn, recover hn'⟩

open Polynomial.Chebyshev

-- Multiplying the Chebyshev recurrence by the appropriate power removes
-- the inverse root from its coefficient.
private theorem lucas {a t : ℝ} (ht : t*a = a^2+1) (d : ℕ) :
    (a^2-1) * a^d * (S ℝ (d : ℤ)).eval t = (a^(d+1))^2 - 1 := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, S_one, Polynomial.eval_X, pow_one]
    linear_combination (a^2-1)*ht
  | more d h k =>
    have hr : (S ℝ ((d+2 : ℕ) : ℤ)).eval t =
        t * (S ℝ ((d+1 : ℕ) : ℤ)).eval t - (S ℝ (d : ℤ)).eval t := by
      push_cast
      rw [S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hr]
    simp only [pow_succ] at h k ⊢
    linear_combination (a^2+1)*k - a^2*h +
      (a^2-1)*a^d*a*(S ℝ ((d+1 : ℕ) : ℤ)).eval t * ht

private theorem square_pell {u t z : ℝ} (ht : t*u^2 = (u^2)^2+1) (d : ℕ)
    (hz : (S ℝ (d : ℤ)).eval t = z^2) :
    ((u^2)^(d+1))^2 - ((u^2)^2-1)*(u^d*z)^2 = 1 := by
  have h := lucas ht d
  rw [hz, pow_right_comm u 2 d] at h
  linear_combination -h

private theorem roots {x : ℤ} (hx : 4 ≤ x) :
    ∃ u v : ℝ, u+v = x ∧ u*v = 1 ∧ 3 ≤ u-v ∧ 2 ≤ u ∧ 0 < v ∧ v ≤ 1/2 := by
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  let w := Real.sqrt ((x : ℝ)^2-4)
  have hw : w^2 = (x : ℝ)^2-4 := Real.sq_sqrt (by nlinarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw3 : 3 ≤ w := by nlinarith
  have hwx : w < x := by nlinarith
  have hw1 : (x : ℝ) - 1 ≤ w := by nlinarith
  exact ⟨(x+w)/2, (x-w)/2, by ring, by nlinarith, by linarith, by linarith,
    by linarith, by linarith⟩

private theorem finish {x : ℤ} (hx : 4 ≤ x) (he : Even x) (d : ℕ) (hd : 1 ≤ d)
    (z : ℤ) (hz : (S ℤ (d : ℤ)).eval (x^2-2) = z*z) : False := by
  obtain ⟨u, v, hs, hp, hg, hu, hv, hv'⟩ := roots hx
  let a := u^2
  let b := v^2
  let t := x^2-2
  let D := t^2-4
  have hab : a*b = 1 := by dsimp [a,b]; rw [← mul_pow, hp, one_pow]
  have ht : (t : ℝ) = a+b := by
    dsimp [t, a, b]
    push_cast
    rw [← hs]
    linear_combination 2*hp
  have hD : (D : ℝ) = -(a^2-1)*(b^2-1) := by
    dsimp [D]
    push_cast
    rw [ht]
    linear_combination (a*b+3)*hab
  have heD : Even D := by
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    dsimp [D, t]
    rw [hk]
    exact ⟨8*k^4 - 8*k^2, by ring⟩
  have hdD : 0 < D := by
    have ht' : 14 ≤ t := by dsimp [t]; nlinarith
    dsimp [D]
    nlinarith
  have hzR : (S ℝ (d : ℤ)).eval (t : ℝ) = ((|z| : ℤ) : ℝ)^2 := by
    have hm := Polynomial.eval_map_apply (f := Int.castRingHom ℝ)
      (p := S ℤ (d : ℤ)) t
    rw [map_S] at hm
    change (S ℝ (d : ℤ)).eval (t : ℝ) = (((S ℤ (d : ℤ)).eval t : ℤ) : ℝ) at hm
    rw [hm, show (S ℤ (d : ℤ)).eval t = z*z from hz]
    push_cast
    rw [sq_abs, sq]
  have ha : 2 ≤ a := by dsimp [a]; nlinarith
  have hb : b^2 ≤ 1/2 := by
    have h : b ≤ 1/4 := by dsimp [b]; nlinarith
    have : 0 ≤ b := sq_nonneg _
    nlinarith
  have ru : Rep u v u v := ⟨0, 1, by simp, by simp⟩
  have ra : Rep u v a b := powRep hs hp ru 2
  have rx := powRep hs hp ra (d+1)
  have ry := mulRep hs hp (powRep hs hp ru d) (constRep u v |z|)
  have h1 := square_pell (u := u) (t := (t : ℝ)) (by
    change (t : ℝ)*a = a^2+1
    rw [ht]
    linarith) d hzR
  have h2 := square_pell (u := v) (t := (t : ℝ)) (by
    change (t : ℝ)*b = b^2+1
    rw [ht]
    linarith) d hzR
  obtain ⟨N, hN⟩ := exists_nat_gt (a^(d+1))
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨n, hn, hn'⟩ := descent hs hp hg ha hb ra N rx ry (by positivity)
    (by positivity) h1 h2 hN
  have hnorm : A D n = 1 := by
    have hh := (q_eval hab hD n).1
    rw [hn, hn'] at hh
    change (A D n : ℝ) = a^(d+1)*b^(d+1) at hh
    rw [← mul_pow, hab, one_pow] at hh
    exact_mod_cast hh
  have hbig : a < a^(d+1) := by
    simpa using (pow_lt_pow_right₀ (by linarith : 1 < a) (by omega : 1 < d+1))
  refine norm_ne (laws hab hD) heD hdD n ?_ hnorm
  by_contra! h
  have hh := congrArg Prod.fst hn
  interval_cases n <;> simp [p] at hh <;> linarith

end LucasExclusion

open OddHalf

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro x k hx hk b he
  have hxZ : (3 : ℤ) ≤ x := by exact_mod_cast hx
  obtain ⟨u, v, hu, hv⟩ := odd_half_square hxZ k ⟨b, by rw [he, sub_add_cancel, pow_two]⟩
  rcases Int.even_or_odd (x : ℤ) with heven | hodd
  · rw [f_at_odd] at hu
    have hu' := mul_left_cancel₀ (by omega : (x : ℤ) ≠ 0) hu
    have := Int.even_iff.mp heven
    exact LucasExclusion.finish (by omega : (4 : ℤ) ≤ x) heven k hk u
      (by rw [hu', pow_two])
  · exact no_normalized_square_odd_base hxZ hodd
      (by omega : 3 ≤ 2*k+1) ⟨k, by omega⟩ hv
