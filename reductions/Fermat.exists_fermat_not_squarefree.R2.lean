import FormalConjectures.Wikipedia.Fermat

/-!
# Reduction for Existence of a Non-Squarefree Fermat Number

We unconditionally prove that `¬ Squarefree n.fermatNumber` follows from finding a prime `p`
whose square divides `n.fermatNumber`, and decompose the search into two stages:
* `H1`: existence of an odd prime `p` and `n ≥ 5` with `p ∣ n.fermatNumber` and `p ^ 2 ≤ n.fermatNumber`,
* `H2`: upgrading `H1` to a prime `p` with `p ^ 2 ∣ n.fermatNumber`.
-/

namespace OMA.R_Fermat_exists_fermat_not_squarefree_R2

private lemma not_squarefree_of_prime_sq_dvd {m p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ m) :
    ¬ Squarefree m := by
  intro hsq
  have hdvd' : p * p ∣ m := by simpa [sq] using hdvd
  have hunit := hsq p hdvd'
  have : p = 1 := Nat.isUnit_iff.mp hunit
  exact hp.ne_one this

def H1 : Prop :=
  ∃ n p : ℕ, 5 ≤ n ∧ p.Prime ∧ p ∣ n.fermatNumber ∧ p ^ 2 ≤ n.fermatNumber

def H2 : Prop :=
  (∃ n p : ℕ, 5 ≤ n ∧ p.Prime ∧ p ∣ n.fermatNumber ∧ p ^ 2 ≤ n.fermatNumber) →
  ∃ n p : ℕ, p.Prime ∧ p ^ 2 ∣ n.fermatNumber

theorem main : H1 → H2 → type_of% @Fermat.exists_fermat_not_squarefree := by
  intro h1 h2
  obtain ⟨n, p, hp, hdvd⟩ := h2 h1
  exact ⟨n, not_squarefree_of_prime_sq_dvd hp hdvd⟩

end OMA.R_Fermat_exists_fermat_not_squarefree_R2
