import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Erdős Problem 78 (`li_strongly_explicit...R1.H1.R1.H2`): 2-way Split of 2-Sided Strong CGL CB

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2`
(`cglCB`) into:

- `H1`: Polynomial-time closure toolkit (`CohenPT` combinators, bounded iteration, `ℕ` arithmetic).
- `H2`: Given `H1`, explicit polynomial-time 2-sided strong `t`-correlation breaker with `a`-bit advice.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Finset ComplexityTheory BitstringEncoding

/-- Polynomial-time closure toolkit: combinators, bounded iteration, and arithmetic on `ℕ`. -/
def H1 : Prop :=
  (∀ {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C],
    IsPolyTime (id : A → A) ∧ (∀ c : B, IsPolyTime fun _ : A => c) ∧
    IsPolyTime (@Prod.fst A B) ∧ IsPolyTime (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, IsPolyTime g → IsPolyTime f → IsPolyTime (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, IsPolyTime f → IsPolyTime g → IsPolyTime fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, IsPolyTime b → IsPolyTime f → IsPolyTime g → IsPolyTime fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : A × ℕ × ℕ → ℕ), IsPolyTime l → IsPolyTime p →
      IsPolyTime fun s : A × ℕ × ℕ =>
        (fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, p t % 2 ^ (((bitEncode t.1).length + 1) ^ 2 + 2)))^[min (l s.1) (bitEncode s.1).length - s.2.1] s)) ∧
  IsPolyTime fun p : ℕ × ℕ =>
    (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)

/-- Explicit polynomial-time 2-sided strong `t`-correlation breaker with `a`-bit advice, given the toolkit. -/
def H2 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) := IsPolyTime f
  let L {X} [BitstringEncoding X] (x : X) := (bitEncode x).length
  let R := range; let N4 := ℕ × ℕ × ℕ × ℕ; let N2 := ℕ × ℕ
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K := A × N2
    P (id : A → A) ∧ (∀ c : B, P fun _ : A => c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, P g → P f → P (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, P f → P g → P fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, P b → P f → P g → P fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : K → ℕ), P l → P p → P fun s : K => (fun t : K => (t.1, t.2.1 + 1, p t % 2 ^ ((L t.1 + 1) ^ 2 + 2)))^[min (l s.1) (L s.1) - s.2.1] s)) ∧
  P fun p : N2 => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) →
  ∀ t a cy, 1 ≤ a → 1 ≤ cy →
    ∃ co ce, 1 ≤ co ∧ 1 ≤ ce ∧
      ∃ cb : N4 → ℕ, P cb ∧
        ∀ᶠ d in atTop,
          let m := d / co; let my := d / cy
          (∀ x < 2 ^ d, ∀ y < 2 ^ my, ∀ v < 2 ^ a, cb (2 ^ d, x, y, v) < 2 ^ m) ∧
          ∀ μ : ℕ → ℝ, (∀ x < 2 ^ d, 0 ≤ μ x ∧ (2 : ℝ) ^ (82 * d / 100) * μ x ≤ 1) →
            ∑ x ∈ R (2 ^ d), μ x = 1 →
            ∀ v0 (v : Fin t → ℕ), v0 < 2 ^ a → (∀ j, v j < 2 ^ a ∧ v j ≠ v0) →
              ∀ g f : Fin t → ℕ → ℕ,
                (∀ j x, x < 2 ^ d → g j x < 2 ^ d) →
                (∀ j y, y < 2 ^ my → f j y < 2 ^ my) →
                ∑ y ∈ R (2 ^ my), ∑ zT : Fin t → Fin (2 ^ m), ∑ z ∈ R (2 ^ m),
                  |(∑ x ∈ (R (2 ^ d)).filter fun x => cb (2 ^ d, x, y, v0) = z ∧ ∀ j, cb (2 ^ d, g j x, f j y, v j) = (zT j).val, μ x) -
                   (∑ x ∈ (R (2 ^ d)).filter fun x => ∀ j, cb (2 ^ d, g j x, f j y, v j) = (zT j).val, μ x) / (2 : ℝ) ^ m|
                ≤ 2 * (2 : ℝ) ^ my / (2 : ℝ) ^ (d / ce)

theorem main :
    H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
