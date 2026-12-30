import OMAStatements.S_oeis_a005319_c2

/-!
Proof for oeis-a005319-c2.

Idea: every sequence in the identity satisfies the order-3 recurrence u(n+3) = 5u(n+2) + 5u(n+1) - u(n),
whose characteristic polynomial is (x + 1)(x^2 - 6x + 1). So does (-1)^(n+1). The two sides agree at
n = 0, 1, 2, hence everywhere.

Earlier proofs by the same argument: @hristovassilev (Lean, issue #121200), @letsgo999 (written, issue #141238) and
@pankajarm (Lean, pull request #401182, closed).
-/

open OMA.S_oeis_a005319_c2

namespace OMA.P_oeis_a005319_c2

/-- The right-hand side minus the left-hand side. -/
def d (n : ℕ) : ℤ :=
  a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) - (-1) ^ (n + 1)

lemma d_rec (n : ℕ) : d (n + 3) = 5 * d (n + 2) + 5 * d (n + 1) - d n := by
  have h1 : a090390 (n + 4) = 5 * a090390 (n + 3) + 5 * a090390 (n + 2) - a090390 (n + 1) := rfl
  have h2 : a046729 (n + 3) = 5 * a046729 (n + 2) + 5 * a046729 (n + 1) - a046729 n := rfl
  have h3 : a001542 (n + 4) = 6 * a001542 (n + 3) - a001542 (n + 2) := rfl
  have h4 : a001542 (n + 3) = 6 * a001542 (n + 2) - a001542 (n + 1) := rfl
  have h5 : a (n + 4) = 6 * a (n + 3) - a (n + 2) := rfl
  have h6 : a (n + 3) = 6 * a (n + 2) - a (n + 1) := rfl
  have e1 : (-1 : ℤ) ^ (n + 4) = -(-1) ^ (n + 1) := by ring
  have e2 : (-1 : ℤ) ^ (n + 3) = (-1) ^ (n + 1) := by ring
  have e3 : (-1 : ℤ) ^ (n + 2) = -(-1) ^ (n + 1) := by ring
  show a090390 (n + 4) + a001542 (n + 4) + a046729 (n + 3) - a (n + 4) - (-1) ^ (n + 4) =
    5 * (a090390 (n + 3) + a001542 (n + 3) + a046729 (n + 2) - a (n + 3) - (-1) ^ (n + 3)) +
    5 * (a090390 (n + 2) + a001542 (n + 2) + a046729 (n + 1) - a (n + 2) - (-1) ^ (n + 2)) -
    (a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) - (-1) ^ (n + 1))
  rw [e1, e2, e3]
  linarith

lemma d_zero (n : ℕ) : d n = 0 ∧ d (n + 1) = 0 ∧ d (n + 2) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    exact ⟨h1, h2, by rw [d_rec, h0, h1, h2]; norm_num⟩

theorem result (n : ℕ) :
    (-1 : ℤ) ^ (n + 1) = a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) := by
  have h : a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) - (-1) ^ (n + 1) = 0 :=
    (d_zero n).1
  linarith

end OMA.P_oeis_a005319_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005319_c2.main :=
  OMA.P_oeis_a005319_c2.result
