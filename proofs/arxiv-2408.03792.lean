import OMAStatements.S_arxiv_2408_03792

-- Lemma 5.2 and Theorem 5.3 (3) of arXiv:2408.03792. The coefficient of x1^k x2^l in
-- (x2+1)^m1 (x1+x2+1)^m2 is C(m2,k) C(m1+m2-k,l); log-concavity in x2 is log-concavity of a row
-- of Pascal's triangle, and in x1 it is that combined with Lemma 5.2.

open MvPolynomial

private lemma ratio {a b c i j k l : ℕ}
    (h : a*i=b*j) (g : c*k=b*l) (pos : 0 < i*k) (le : j*l ≤ i*k) :
    a*c ≤ b^2 := by
  refine Nat.le_of_mul_le_mul_right ?_ pos
  rw [mul_mul_mul_comm,h,g,mul_mul_mul_comm,sq]
  exact Nat.mul_le_mul_left _ le

theorem OMA.aux52 (p l : ℕ) : p.choose l * (p + 2).choose l ≤ (p + 1).choose l ^ 2 := by
  rcases Nat.lt_or_ge p l with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  apply ratio (Nat.choose_mul_succ_eq p l) (Nat.choose_mul_succ_eq (p+1) l).symm
  · exact Nat.mul_pos (by omega) (by omega)
  · rw [show p+1+1-l = (p+1-l)+1 by omega]
    nlinarith [Nat.sub_le (p+1) l]

theorem OMA.auxRow (n l : ℕ) : n.choose l * n.choose (l + 2) ≤ n.choose (l + 1) ^ 2 := by
  rcases Nat.lt_or_ge n (l + 2) with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  apply ratio (Nat.choose_succ_right_eq n l).symm (Nat.choose_succ_right_eq n (l+1))
  · exact Nat.mul_pos (by omega) (by omega)
  · rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.auxExpand (m₁ m₂ : ℕ) :
    ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ) =
      ∑ i ∈ Finset.range (m₂ + 1), ∑ j ∈ Finset.range (m₁ + m₂ - i + 1),
        monomial (Finsupp.single 0 i + Finsupp.single 1 j)
          ((m₂.choose i : ℝ) * ((m₁ + m₂ - i).choose j : ℝ)) := by
  rw [add_assoc, add_pow (X 0) (X 1 + 1) m₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (X 1 + 1 : MvPolynomial (Fin 2) ℝ) ^ m₁ * (X 0 ^ i * (X 1 + 1) ^ (m₂ - i) * (m₂.choose i : MvPolynomial (Fin 2) ℝ))
      = X 0 ^ i * (m₂.choose i : MvPolynomial (Fin 2) ℝ) * (X 1 + 1) ^ (m₁ + m₂ - i) := by
    have : m₁ + m₂ - i = m₁ + (m₂ - i) := by omega
    rw [this, pow_add]
    ring
  rw [e, add_pow (X 1) 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, X_pow_eq_monomial, X_pow_eq_monomial, ← C_eq_coe_nat, ← C_eq_coe_nat,
    C_apply, C_apply, monomial_mul, monomial_mul, monomial_mul]
  simp

theorem OMA.auxCoeff (m₁ m₂ : ℕ) (d : Fin 2 →₀ ℕ) :
    ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ).coeff d =
      (m₂.choose (d 0) : ℝ) * ((m₁ + m₂ - d 0).choose (d 1) : ℝ) := by
  have key : ∀ i j : ℕ, (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j = d) ↔
      (i = d 0 ∧ j = d 1) := by
    intro i j
    constructor
    · intro h
      rw [← h]
      simp
    · rintro ⟨rfl, rfl⟩
      ext a
      fin_cases a <;> simp
  rw [OMA.auxExpand, coeff_sum]
  simp_rw [coeff_sum, coeff_monomial, key, ite_and]
  rw [Finset.sum_eq_single (d 0)]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (d 1)]
    · simp only [↓reduceIte]
    · intro b _ hb
      rw [if_neg hb]
    · intro h
      simp only [↓reduceIte]
      have : m₁ + m₂ - d 0 < d 1 := by
        by_contra hc
        exact h (Finset.mem_range.mpr (by omega))
      simp [Nat.choose_eq_zero_of_lt this]
  · intro b _ hb
    simp [hb]
  · intro h
    have : m₂ < d 0 := by
      by_contra hc
      exact h (Finset.mem_range.mpr (by omega))
    simp [Nat.choose_eq_zero_of_lt this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_03792.main := by
  refine ⟨?_, ?_⟩
  · intro n k hk
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    exact OMA.aux52 p k
  intro m₁ m₂
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := OMA.auxCoeff m₁ m₂ 0
    rw [h] at h0
    simp at h0
  · intro d
    rw [OMA.auxCoeff]
    positivity
  · intro j d
    rw [OMA.auxCoeff, OMA.auxCoeff, OMA.auxCoeff]
    fin_cases j <;> simp [Finsupp.single_apply] <;> norm_cast
    · rcases Nat.lt_or_ge m₂ (d 0+2) with h|h
      · simp [Nat.choose_eq_zero_of_lt h]
      set p := m₁+m₂-(d 0+2)
      rw [show m₁+m₂-(d 0+1)=p+1 by omega,show m₁+m₂-d 0=p+2 by omega,
        mul_mul_mul_comm,mul_pow]
      exact Nat.mul_le_mul (OMA.auxRow _ _) (by rw [mul_comm]; exact OMA.aux52 _ _)
    · rw [mul_mul_mul_comm,mul_pow,← sq]
      exact Nat.mul_le_mul_left _ (OMA.auxRow _ _)
