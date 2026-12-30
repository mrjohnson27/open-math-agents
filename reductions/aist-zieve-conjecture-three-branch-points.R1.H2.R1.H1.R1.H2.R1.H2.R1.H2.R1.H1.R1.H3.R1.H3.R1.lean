/-
  Lossless 3-way reduction of H1.R1.H3.R1.H3 (bounded-3 residual: b <= 3, c <= 3,
  a.count 1 < min(b.count 3, c.count 3), b.count 2 <= 1) for genus-0 r(a) = 3
  one-sided-leaf Zieve covers with a.count 2 <= 1.

  Splits cleanly by proof engine to keep each child well below the 16 GiB CI RAM cap:
  - H1: b.count 1 <= 1 or c.count 2 <= 1 (boundary opA / 2-cycle subdivision / 3-1 & 3-3 splits).
  - H2: 2 <= b.count 1, 2 <= c.count 2, and a.count 1 <= 3 (small-s finite + 3A/3B/3C engines).
  - H3: 2 <= b.count 1, 2 <= c.count 2, and 4 <= a.count 1 (4A finite + Mode 1 parity IVT / strips).
-/

import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Data.Multiset.Count

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Boundary subcase: b.count 1 <= 1 or c.count 2 <= 1. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∉ c →
    (∀ x ∈ b, x ≤ 3) →
    (∀ y ∈ c, y ≤ 3) →
    a.count 1 < b.count 3 ∧ a.count 1 < c.count 3 →
    b.count 2 ≤ 1 →
    (b.count 1 ≤ 1 ∨ c.count 2 ≤ 1) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Interior small-leaf subcase: 2 <= b.count 1, 2 <= c.count 2, and a.count 1 <= 3. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∉ c →
    (∀ x ∈ b, x ≤ 3) →
    (∀ y ∈ c, y ≤ 3) →
    a.count 1 < b.count 3 ∧ a.count 1 < c.count 3 →
    b.count 2 ≤ 1 →
    2 ≤ b.count 1 ∧ 2 ≤ c.count 2 ∧ a.count 1 ≤ 3 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Interior large-leaf subcase: 2 <= b.count 1, 2 <= c.count 2, and 4 <= a.count 1. -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∉ c →
    (∀ x ∈ b, x ≤ 3) →
    (∀ y ∈ c, y ≤ 3) →
    a.count 1 < b.count 3 ∧ a.count 1 < c.count 3 →
    b.count 2 ≤ 1 →
    2 ≤ b.count 1 ∧ 2 ≤ c.count 2 ∧ 4 ≤ a.count 1 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 →
      OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hlt hb2 hal hbl hcl hlcm
  by_cases hbdry : b.count 1 ≤ 1 ∨ c.count 2 ≤ 1
  · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hlt hb2 hbdry hal hbl hcl hlcm
  · by_cases hs3 : a.count 1 ≤ 3
    · exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hlt hb2 ⟨by omega, by omega, hs3⟩ hal hbl hcl hlcm
    · exact h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hlt hb2 ⟨by omega, by omega, by omega⟩ hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
