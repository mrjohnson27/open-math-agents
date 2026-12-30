import OMAStatements.S_mo_437059

namespace OMA.Mo437059Proof

open scoped BigOperators
open OMA.S_mo_437059

private noncomputable def fourthSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 4

private lemma sum_separable {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

-- The odd cross terms cancel because type A weights have coordinate sum zero.
private lemma quarticA_expand {n : ℕ} (x : Fin n → ℝ) (h : (∑ i, x i) = 0) :
    quarticA x = 2 * n * fourthSum x + 6 * squaredNorm x ^ 2 := by
  have expand (i j : Fin n) :
      (x i - x j) ^ 4 =
        x i ^ 4 * 1 + 1 * x j ^ 4 - 4 * (x i ^ 3 * x j) -
          4 * (x i * x j ^ 3) + 6 * (x i ^ 2 * x j ^ 2) := by ring1
  simp only [quarticA, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (4 : ℝ), ← Finset.mul_sum _ _ (6 : ℝ),
    sum_separable, h, mul_zero, zero_mul, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, fourthSum, squaredNorm]
  rw [← Finset.mul_sum]
  simp only [one_mul]
  ring1

-- Subtract the diagonal of the full ordered-pair sum.
private lemma quarticD_expand {n : ℕ} (x : Fin n → ℝ) :
    quarticD x = (4 * n - 16) * fourthSum x + 12 * squaredNorm x ^ 2 := by
  have expand (i j : Fin n) :
      (if i = j then 0 else (x i + x j) ^ 4 + (x i - x j) ^ 4) =
        2 * (x i ^ 4 * 1) + 2 * (1 * x j ^ 4) + 12 * (x i ^ 2 * x j ^ 2) -
          (if i = j then 16 * x i ^ 4 else 0) := by
    split_ifs with hij
    · subst j
      ring1
    · ring1
  simp only [quarticD, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (2 : ℝ), ← Finset.mul_sum _ _ (12 : ℝ),
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sum_separable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum _ _ (16 : ℝ), fourthSum, squaredNorm]
  rw [← Finset.mul_sum]
  simp only [one_mul]
  ring1

private lemma quarticB_expand {n : ℕ} (x : Fin n → ℝ) :
    quarticB x = (4 * n - 14) * fourthSum x + 12 * squaredNorm x ^ 2 := by
  rw [quarticB, quarticD_expand, ← Finset.mul_sum]
  unfold fourthSum
  ring1

private lemma quarticC_expand {n : ℕ} (x : Fin n → ℝ) :
    quarticC x = ((4 * n + 16) * fourthSum x + 12 * squaredNorm x ^ 2) / 16 := by
  have expand (i : Fin n) : 2 * (2 * x i) ^ 4 = 32 * x i ^ 4 := by ring1
  simp only [quarticC, quarticD_expand, expand, ← Finset.mul_sum, fourthSum]
  ring1

private lemma integral_add {a b : ℝ} (ha : Integral a) (hb : Integral b) :
    Integral (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, Int.cast_add u v⟩

private lemma integral_sub {a b : ℝ} (ha : Integral a) (hb : Integral b) :
    Integral (a - b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u - v, Int.cast_sub u v⟩

private lemma weightD_of_weightC {n : ℕ} {x : Fin n → ℝ} (hx : weightC x) :
    weightD x := fun i j _ => ⟨integral_add (hx i) (hx j), integral_sub (hx i) (hx j)⟩

private lemma weightB_of_weightC {n : ℕ} {x : Fin n → ℝ} (hx : weightC x) :
    weightB x :=
  ⟨weightD_of_weightC hx, fun i => by simpa only [two_mul] using integral_add (hx i) (hx i)⟩

private noncomputable def pad {k m : ℕ} (v : Fin k → ℤ) : Fin (k + m) → ℝ :=
  Fin.addCases (fun i => (v i : ℝ)) (fun _ => 0)

private lemma pad_integral {k m : ℕ} (v : Fin k → ℤ) : weightC (pad (m := m) v) := by
  intro i
  refine Fin.addCases (m := k) (n := m) ?_ ?_ i
  · intro j
    exact ⟨v j, by simp [pad]⟩
  · intro j
    exact ⟨0, by simp [pad]⟩

private lemma signed_coefficients {n : ℕ} (hn : 2 ≤ n) {a b c : ℝ}
    (h : ∀ x : Fin n → ℝ, weightC x →
      a * fourthSum x + b * squaredNorm x ^ 2 = c * squaredNorm x ^ 2) :
    a = 0 ∧ b = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let u : Fin 2 → ℤ := ![1, 0]
  let v : Fin 2 → ℤ := ![1, 1]
  have hu := h (pad u) (pad_integral u)
  have hv := h (pad v) (pad_integral v)
  norm_num [fourthSum, squaredNorm, pad, u, v, Fin.sum_univ_add, Fin.sum_univ_two] at hu hv
  constructor <;> linarith

end OMA.Mo437059Proof

open OMA.Mo437059Proof OMA.S_mo_437059 in
set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_mo_437059.main := by
  constructor
  · intro n hn N
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro h
      have test {k : ℕ} (hk : k ≤ n) (v : Fin k → ℤ) (hv : ∑ i, (v i : ℝ) = 0) :
          2*n*(∑ i, (v i : ℝ)^4) + 6*(∑ i, (v i : ℝ)^2)^2 =
            N*(∑ i, (v i : ℝ)^2)^2 := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
        have hx : weightA (pad (m := m) v) := by
          exact ⟨by simpa [pad, Fin.sum_univ_add] using hv,
            fun i j => integral_sub (pad_integral v i) (pad_integral v j)⟩
        have H := h _ hx
        rw [quarticA_expand _ hx.1] at H
        simpa [fourthSum,squaredNorm,pad,Fin.sum_univ_add] using H
      have H := test hn ![1,-1] (by norm_num [Fin.sum_univ_two])
      norm_num [Fin.sum_univ_two] at H
      have low : n < 4 := by
        by_contra! h4
        have H' := test h4 ![1,-1,1,-1] (by norm_num [Fin.sum_univ_succ])
        norm_num [Fin.sum_univ_succ] at H'
        have : (4:ℝ) ≤ n := by exact_mod_cast h4
        linarith
      rcases show n = 2 ∨ n = 3 by omega with rfl|rfl
      · left; norm_num at H ⊢; linarith
      · right; norm_num at H ⊢; linarith
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) x hx <;> rw [quarticA_expand x hx.1] <;>
        have hz := hx.1 <;> norm_num [Fin.sum_univ_succ, fourthSum, squaredNorm] at hz ⊢
      · rw [show x 1 = -x 0 by linarith]; ring
      · rw [show x 2 = -(x 0 + x 1) by linarith]; ring
    · intro h
      have hz := signed_coefficients hn (a := 4 * n - 14) (b := 12) (c := N)
        (fun x hx => quarticB_expand x ▸ h x (weightB_of_weightC hx))
      have h4 : 4*n = 14 := by exact_mod_cast (show 4*(n:ℝ)=14 by linarith [hz.1])
      omega
    · intro h
      have hz := signed_coefficients hn (a := 4 * n + 16) (b := 12) (c := 4 * N)
        (fun x hx => by
          have he := h x hx
          rw [quarticC_expand] at he
          linear_combination 16 * he)
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [hz.1]
  · intro n hn N
    constructor
    · intro h
      have hz := signed_coefficients (by omega : 2 ≤ n) (a := 4 * n - 16)
        (b := 12) (c := N) (fun x hx => quarticD_expand x ▸ h x (weightD_of_weightC hx))
      have hnR : (n : ℝ) = 4 := by linarith [hz.1]
      exact ⟨by exact_mod_cast hnR, hz.2.symm⟩
    · rintro ⟨rfl, rfl⟩ x _
      rw [quarticD_expand]
      ring1
