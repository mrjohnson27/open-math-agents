import OMAStatements.S_arxiv_2609_34958

/-!
Reduction R2 for `arxiv-2609.34958`.

Splits the sharp Dirac zero-mode lower bound for `n ≥ 5` by dimension parity:
* `H1`: even dimensions `n ≥ 6`;
* `H2`: odd dimensions `n ≥ 5`.
-/

namespace OMA.R_arxiv_2609_34958_R2

open MeasureTheory OMA.S_arxiv_2609_34958
open scoped ContDiff ENNReal

/-- Sharp Dirac zero-mode lower bound in even dimensions `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Even n →
    (n : ℝ) * ((n : ℝ) - 2) /
      (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) < sInf (quotients n)

/-- Sharp Dirac zero-mode lower bound in odd dimensions `n ≥ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n →
    (n : ℝ) * ((n : ℝ) - 2) /
      (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) < sInf (quotients n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_34958.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev
  · exact h2 n hn hodd

end OMA.R_arxiv_2609_34958_R2
