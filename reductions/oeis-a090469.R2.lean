import OMAStatements.S_oeis_a090469

-- Reduction oeis-a090469.R2
-- Credit: @Aranduil
-- Wasserman's second conjecture on OEIS A090469.
-- The AP approach in note 2262627 and PR 246945 considers both k < p
-- and p < k < 2p. The first interval is unnecessary: every composite
-- has already appeared by its own index. Strong induction on p also
-- removes twice-prime candidates from the second interval.

namespace OMA.R_oeis_a090469_R2

open OMA.S_oeis_a090469

/-- Only odd composite candidates strictly above p. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 < p → p < k → k < 2 * p → Odd k → ¬ k.Prime →
    ∃ j ∈ Finset.Icc 1 p, (k + j * p).Prime

/-- For even candidates in that interval only composite halves are needed. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → 5 < p → p < 2 * q → q < p → ¬ q.Prime →
    ∃ j ∈ Finset.Icc 1 p, (2 * q + j * p).Prime

lemma composite_product {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : IsComposite (x * y) := by
  refine ⟨by nlinarith, fun h => ?_⟩
  rcases Nat.prime_mul_iff.mp h with h | h <;> omega

/-- Multiples of n at least twice n automatically pass the progression test. -/
lemma multiple {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) : Good n (k * n) := by
  refine ⟨composite_product hk hn, fun j _ => ?_⟩
  rw [← Nat.add_mul]
  exact composite_product (by omega) hn

lemma self_good {n : ℕ} (hn : IsComposite n) : Good n n := by
  refine ⟨hn, fun j hj => ?_⟩
  have hj' := (Finset.mem_Icc.mp hj).1
  rw [Nat.add_comm, ← Nat.succ_mul]
  exact composite_product (by omega) hn.1

lemma chosen {n k : ℕ} {l : List ℕ} (hg : Good n k) (hm : k ∉ l) :
    Good n (nextTerm n l) ∧ nextTerm n l ∉ l ∧ nextTerm n l ≤ k := by
  have e := Nat.sInf_mem (s := {t | Good n t ∧ t ∉ l}) ⟨k, hg, hm⟩
  exact ⟨e.1, e.2, Nat.sInf_le ⟨hg, hm⟩⟩

/-- Every composite has been picked by its own index, without assuming
either conjecture on the sequence or any existence theorem on primes. -/
lemma coverage (n : ℕ) : ∀ k ≤ n, IsComposite k → k ∈ history n := by
  induction n with
  | zero =>
    intro k hk hc
    have := hc.1
    omega
  | succ n ih =>
    intro k hk hc
    rw [history, List.mem_cons]
    by_cases h : k ∈ history n
    · exact Or.inr h
    have e : k = n + 1 := by
      by_contra v
      exact h (ih k (by omega) hc)
    subst k
    obtain ⟨⟨hc', _⟩, hm, hu⟩ := chosen (self_good hc) h
    left
    by_contra ne
    exact hm (ih _ (by omega) hc')

lemma extend {n k : ℕ} {l : List ℕ} (h : history n = l)
    (test : Good (n + 1) k ∧ k ∉ l ∧ ∀ x ∈ Finset.range k, Good (n + 1) x → x ∈ l) :
    history (n + 1) = k :: l := by
  rw [history, h]
  obtain ⟨hg, hm, hu⟩ := chosen test.1 test.2.1
  have e : nextTerm (n + 1) l = k := by
    by_contra he
    exact hm (test.2.2 _ (Finset.mem_range.mpr (by omega)) hg)
  rw [e]

lemma first_five : history 5 = [15, 10, 6, 4, 8] := by
  have h₀ : history 0 = [] := rfl
  have h₁ := extend (k := 8) h₀ (by decide)
  have h₂ := extend (k := 4) h₁ (by decide)
  have h₃ := extend (k := 6) h₂ (by decide)
  have h₄ := extend (k := 10) h₃ (by decide)
  exact extend (k := 15) h₄ (by decide)

lemma unused {n : ℕ} (hn : 5 ≤ n) : ∀ t > n, 2 * t ∉ history n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [first_five]
    intro t ht
    simp
    omega
  | succ n hn ih =>
    have ub := (chosen (multiple (n := n + 1) (by omega) le_rfl) (ih (n + 1) (by omega))).2.2
    intro t ht
    rw [history, List.mem_cons]
    exact fun h => h.elim (fun e => by omega) (ih t (by omega))

lemma persists {k n m : ℕ} (h : k ∈ history n) (hnm : n ≤ m) : k ∈ history m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    rw [history, List.mem_cons]
    exact Or.inr ih

lemma head_mem {q : ℕ} (hq : 0 < q) : a q ∈ history q := by
  cases q with
  | zero => omega
  | succ n =>
    rw [history]
    exact List.mem_cons_self

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090469.main := by
  intro oddAP evenAP p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp h5
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    let k := a (n + 1)
    have facts : Good (n + 1) k ∧ k ∉ history n ∧ k ≤ 2 * (n + 1) :=
      chosen (multiple (by omega) le_rfl) (unused (by omega) _ (by omega))
    obtain ⟨⟨hc, progression⟩, fresh, ub⟩ := facts
    have lo : n + 1 < k := by
      have ne : k ≠ n + 1 := fun e => hc.2 (e.symm ▸ hp)
      by_contra bad
      exact fresh (coverage n k (by omega) hc)
    change k = 2 * (n + 1)
    by_contra ne
    have hi : k < 2 * (n + 1) := by omega
    have witness : ∃ j ∈ Finset.Icc 1 (n + 1), (k + j * (n + 1)).Prime := by
      rcases Nat.even_or_odd k with he | ho
      · obtain ⟨q, hq⟩ := he
        have eq : k = 2 * q := by omega
        rw [eq]
        apply evenAP (n + 1) q hp h5 (by omega) (by omega)
        intro prime
        apply fresh
        rw [eq]
        by_cases small : q ≤ 5
        · apply persists (n := 5) _ (by omega)
          rw [first_five]
          have : q = 4 ∨ q = 5 := by omega
          rcases this with e | e <;> rw [e] <;> decide
        · rw [← ih q (by omega) prime (by omega)]
          exact persists (head_mem prime.pos) (by omega)
      · exact oddAP (n + 1) k hp h5 lo hi ho hc.2
    obtain ⟨j, hj, prime⟩ := witness
    exact (progression j hj).2 prime

end OMA.R_oeis_a090469_R2
