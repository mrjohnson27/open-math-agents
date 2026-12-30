import OMAStatements.S_oeis_a359494_c2

-- Credit: @Aranduil
-- Prime support split adapted from @MMexicann on the original variant.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a359494.R1.H1.R1.lean
-- Keep the full support constraints, with only eight possible tests for the exponent of 6.

namespace OMA.R_oeis_a359494_c2_R1

open OMA.S_oeis_a359494_c2

/-- The odd products ending in five. The only possible bases supplying threes are 3 and 9. -/
def H1 : Prop :=
  {k : ℕ | let D := Nat.digits 10 k
           0 ∉ D ∧ ∃ x b c : ℕ, k = 5^x * 3^b * 7^c ∧ 0 < x ∧ 5 ∈ D ∧
             (b = 0 ∨ 3 ∈ D ∨ (9 ∈ D ∧ 2 ∣ b)) ∧ (c = 0 ∨ 7 ∈ D)}.Finite

/-- The products prime to five. When 6 occurs it suffices to check exponents within
seven of the largest possible one. In the last alternative every integer except 1
is a nonnegative linear combination of 2 and 3, corresponding to bases 4 and 8. -/
def H2 : Prop :=
  {k : ℕ | let D := Nat.digits 10 k
           0 ∉ D ∧ ∃ a b c : ℕ, k = 2^a * 3^b * 7^c ∧ (c = 0 ∨ 7 ∈ D) ∧
             ∃ j : Fin 8, let t := if 6 ∈ D then min a b - j.val else 0
                          (b = t ∨ 3 ∈ D ∨ (9 ∈ D ∧ 2 ∣ b-t)) ∧
                          (a = t ∨ 2 ∈ D ∨ (4 ∈ D ∧ 2 ∣ a-t) ∨ (8 ∈ D ∧ 3 ∣ a-t) ∨
                            (4 ∈ D ∧ 8 ∈ D ∧ a-t ≠ 1))}.Finite

lemma no_ten (k : ℕ) (h : IsTerm k) : ¬ 10 ∣ k := by
  intro hd
  apply h.2.1
  rw [Nat.digits_of_two_le_of_pos (by decide) h.1, Nat.mod_eq_zero_of_dvd hd]
  exact List.mem_cons_self

/-- Round up the mixed exponent by blocks of six, preserving residues mod two and
three. If this leaves one two, back off by one block to avoid the gap at 1. -/
lemma compress (a b t : ℕ) (ht : t ≤ min a b) :
    ∃ q : ℕ, t+6*q ≤ min a b ∧ min a b - (t+6*q) < 8 ∧
      (a-t ≠ 1 → a-(t+6*q) ≠ 1) := by
  let q := (min a b - t) / 6
  by_cases h : a - (t + 6*q) = 1
  · exact ⟨q - 1, by omega⟩
  · exact ⟨q, by omega⟩

lemma normalize (k : ℕ) (h : IsTerm k) :
    ∃ f : ℕ → ℕ, (∀ d, d ∉ Nat.digits 10 k → f d = 0) ∧
      k = 2^(f 2 + 2*f 4 + f 6 + 3*f 8) * 3^(f 3 + f 6 + 2*f 9) * 5^(f 5) * 7^(f 7) := by
  obtain ⟨_, hz, e, he⟩ := h
  let s := (Nat.digits 10 k).toFinset
  let f := fun d => if d ∈ s then e d else 0
  refine ⟨f, fun d hd => by simp [f, s, hd], ?_⟩
  have hs : s ⊆ ({1,2,3,4,5,6,7,8,9} : Finset ℕ) := by
    intro d hd
    have hm := List.mem_toFinset.mp hd
    have hl := Nat.digits_lt_base (by decide) hm
    have hp : d ≠ 0 := by rintro rfl; exact hz hm
    simp
    omega
  calc
    k = ∏ d ∈ s, d ^ f d := by
      exact he.trans (Finset.prod_congr rfl fun d hd => by simp [f, hd])
    _ = ∏ d ∈ ({1,2,3,4,5,6,7,8,9} : Finset ℕ), d ^ f d :=
      Finset.prod_subset hs fun d _ hd => by simp [f, hd]
    _ = _ := by
      simp [Finset.prod_insert]
      simp only [pow_add, pow_mul]
      rw [show (6:ℕ)^(f 6) = 2^(f 6) * 3^(f 6) from mul_pow 2 3 (f 6)]
      ring

lemma choose_six (a b : ℕ) (D : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ d, d ∉ D → f d = 0)
    (ha : a = f 2 + 2*f 4 + f 6 + 3*f 8)
    (hb : b = f 3 + f 6 + 2*f 9) :
    ∃ j : Fin 8, let t := if 6 ∈ D then min a b - j.val else 0
                 (b = t ∨ 3 ∈ D ∨ (9 ∈ D ∧ 2 ∣ b-t)) ∧
                 (a = t ∨ 2 ∈ D ∨ (4 ∈ D ∧ 2 ∣ a-t) ∨ (8 ∈ D ∧ 3 ∣ a-t) ∨
                   (4 ∈ D ∧ 8 ∈ D ∧ a-t ≠ 1)) := by
  have hex : ∃ (j : Fin 8) (q : ℕ),
      (if 6 ∈ D then min a b - j.val else 0) = f 6 + 6*q ∧
      f 6 + 6*q ≤ min a b ∧ (a-f 6 ≠ 1 → a-(f 6 + 6*q) ≠ 1) := by
    by_cases h : 6 ∈ D
    · obtain ⟨q, hq, hr, hp⟩ := compress a b (f 6) (by omega)
      exact ⟨⟨_, hr⟩, q, by rw [if_pos h]; simp only; omega, hq, hp⟩
    · exact ⟨0, 0, by simp [h, hf 6 h]⟩
  obtain ⟨j, q, eq, hq, hp⟩ := hex
  refine ⟨j, ?_⟩
  dsimp only
  rw [eq]
  constructor
  · by_cases h : 3 ∈ D
    · exact .inr (.inl h)
    have h3 := hf 3 h
    by_cases h9 : 9 ∈ D
    · exact .inr (.inr ⟨h9, by omega⟩)
    have := hf 9 h9
    exact .inl (by omega)
  · by_cases h : 2 ∈ D
    · exact .inr (.inl h)
    have h2 := hf 2 h
    by_cases h4 : 4 ∈ D
    · by_cases h8 : 8 ∈ D
      · exact .inr (.inr (.inr (.inr ⟨h4, h8, hp (by omega)⟩)))
      have := hf 8 h8
      exact .inr (.inr (.inl ⟨h4, by omega⟩))
    have := hf 4 h4
    by_cases h8 : 8 ∈ D
    · exact .inr (.inr (.inr (.inl ⟨h8, by omega⟩)))
    have := hf 8 h8
    exact .inl (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359494_c2.main := by
  intro h1 h2
  apply (Set.Finite.union h1 h2).subset
  intro k hk
  obtain ⟨f, hf, he⟩ := normalize k hk
  let a := f 2 + 2*f 4 + f 6 + 3*f 8
  let b := f 3 + f 6 + 2*f 9
  change k = 2^a * 3^b * 5^(f 5) * 7^(f 7) at he
  have h7 : f 7 = 0 ∨ 7 ∈ Nat.digits 10 k := or_iff_not_imp_right.mpr (hf 7)
  have hz : 0 ∉ Nat.digits 10 k := hk.2.1
  by_cases hc : f 5 = 0
  · rw [hc, pow_zero, mul_one] at he
    exact Or.inr ⟨hz, a, b, f 7, he, h7, choose_six a b _ f hf rfl rfl⟩
  have ha : a = 0 := by
    by_contra hn
    apply no_ten k hk
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hc
    exact ⟨2^i * 3^b * 5^j * 7^(f 7), by rw [he, hi, hj, pow_succ, pow_succ]; ring⟩
  rw [ha, pow_zero, one_mul, mul_comm (3^b)] at he
  refine Or.inl ⟨hz, f 5, b, f 7, he, by omega, by by_contra h; exact hc (hf 5 h), ?_, h7⟩
  by_cases h : 3 ∈ Nat.digits 10 k
  · exact .inr (.inl h)
  have := hf 3 h
  by_cases h9 : 9 ∈ Nat.digits 10 k
  · exact .inr (.inr ⟨h9, by omega⟩)
  have := hf 9 h9
  exact .inl (by omega)

end OMA.R_oeis_a359494_c2_R1
