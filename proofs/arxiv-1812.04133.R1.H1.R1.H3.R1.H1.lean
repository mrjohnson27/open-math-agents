import OMAReductions.R_arxiv_1812_04133_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# Compatible torsion coordinates and a determinant generator

The construction of the Tate module and its Frobenius action is adapted
from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451 by
the authors of that project, distributed under Apache License 2.0.
The source links below identify the original files. Mathlib backports
retain their own notices. See LICENSE in the repository.

This version selects the lemmas needed here, adapts the proofs to
Mathlib 4.33.1, constructs a degree-one place directly over the rational
base and descends a single integral frame to the two required finite
charts. A Frobenius at a prime congruent to 1 + p modulo p² supplies
the determinant.
-/

namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {W' : Affine R}
variable {F : Type*} [Field F] {W : Affine F}
section
variable [DecidableEq F]
/-
Copyright (c) 2025 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Formula.lean
/-- The explicit formula for the `x`-coordinate of `P + Q` when `P ≠ ±Q`. -/
lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

/-!
### Some statements about the numerator and denominator of the x-coordinate of 2*P

We add the explicit formula for the duplication map on the `x`-coordinate here
(see `WeierstrassCurve.Affine.addX_self_of_Y_ne` below)
even though this duplicates a small part of the theory of division polynomials.
In this way, we avoid importing all the division polynomial machinery.
We keep the associated API light-weight.
-/

/-- The polynomial on the left is the denominator of the rational expression for the `x`-coordinate
of twice the point `(x, y)`. This is the same as `W'.Ψ₂Sq` evaluated at `x`.
The statement corresponds to `W'.C_Ψ₂Sq` after evaluation (but note that `C_Ψ₂Sq`
is not available in this file). -/
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

/-- The denominator in the rational expression for the `x`-coordinate of twice the point `(x, y)`
vanishes if and only if the point is equal to its negative. -/
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

omit [DecidableEq F] in
/-- If `(x, y)` is a nonsingular point on `W` in affine coordinates, then the `x`-coordinate
of its double is well-defined as a point on the projective line: in the corresponding rational
expression, at least one of the numerator and denominator does not vanish. -/
lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose! h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose! H
    rw [b₂, b₄, b₆] at H
    grobner

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h



namespace Point
/-
Copyright (c) 2025 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean
/-- We give an explicit expression for `xRep` of `P + P` when `2*P ≠ 0`. -/
lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

/-- We give an explicit expression for `xRep` of `P + P` when `P ≠ 0` and `2*P = 0`. -/
lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

/-- We give an explicit expression for `xRep` of `P + Q` when `P ≠ ±Q`. -/
lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

/-- We give an explicit expression for `xRep` of `P - Q` when `P ≠ ±Q`. -/
lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end Point
end
namespace Point
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean
lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

/- The explicit evaluation of `addSubMap` on `sym2x` of two nonzero points. -/
lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

/- The explicit evaluation of `addSubMap` on `sym2x` of two equal nonzero points.
The result involves the numerator and denominator of the duplication map on `x`-coordinates. -/
lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

/- This lemma can be deduced easily from the more general result that follows (it is used in its
proof for the special case `P = Q`), so can be private. -/
private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

/-- `sym2x (P + Q) (P - Q)` is equal, up to scaling by a nonzero constant, to `addSubMap W`
applied to `sym2x P Q`. -/
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm,sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm,sym2x_neg_right] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    -- The following relations are needed for the `grobner` calls below.
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end Point
end WeierstrassCurve.Affine

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/GaloisSystems.lean
noncomputable section
namespace GaussianFoundations.Motives
open NumberField Polynomial Filter Asymptotics

abbrev Qbar := AlgebraicClosure ℚ

abbrev GalQ := Qbar ≃ₐ[ℚ] Qbar

def IsFrobenius (p : ℕ) (σ : GalQ) : Prop := ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ^ p ∈ 𝔭

def InInertia (p : ℕ) (σ : GalQ) : Prop := ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ∈ 𝔭

def inertia (p : ℕ) : Subgroup GalQ := (Subgroup.closure {σ | InInertia p σ}).topologicalClosure

variable {ℓ r : ℕ} [Fact ℓ.Prime]

structure IsPureAt (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (β : ℝ) (p : ℕ) (χ : ℤ[X]) : Prop where
  prime : p.Prime
  unramified {σ} : InInertia p σ → ρ σ = 1
  charpoly {σ} : IsFrobenius p σ → (ρ σ).charpoly = χ.map (Int.castRingHom _)
  norm_root : ∀ z ∈ χ.aroots ℂ, ‖z‖ = (p : ℝ) ^ β

variable (ℓ r) in
structure System where
  ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]
  β : ℝ
  χ : ℕ → ℤ[X]
  pure : ∀ᶠ p in atTop, p.Prime → IsPureAt ρ β p (χ p)

def Sparse (s : Set ℕ) : Prop := ∀ ε > (0 : ℝ), (fun x : ℕ => ((s ∩ Set.Iic x).ncard : ℝ)) =O[atTop] fun x => (x : ℝ) ^ ε

def IsRationalCharacter {G : Type*} [Group G] [TopologicalSpace G] (φ : G → ℂ) : Prop :=
  φ ∈ Submodule.span ℚ {χ : G → ℂ | ∃ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), χ = fun g => (π g).trace}

namespace System
variable (S : System ℓ r)

abbrev Good (p : ℕ) : Prop := IsPureAt S.ρ S.β p (S.χ p)

def angles (p : ℕ) : Multiset ℂ := ((S.χ p).aroots ℂ).map (· / (((p : ℝ) ^ S.β : ℝ) : ℂ))

def trace (p k : ℕ) : ℂ := ((S.angles p).map (· ^ k)).sum

def HasSplitPrimesWithAnglesNearOne : Prop := ∀ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E → ∀ ε > 0, ∀ ι > 0, ∃ c > 0, ∀ᶠ ξ in atTop,
  c ≤ ∑ᶠ p ∈ {p : ℕ | S.Good p ∧ Real.log p ∈ Set.Ioo ξ (ξ + ι) ∧ (∀ σ, IsFrobenius p σ → σ ∈ E.fixingSubgroup) ∧
    ∀ z ∈ S.angles p, dist z 1 < ε}, Real.log p / p

def ObeysRiemann : Prop := ∃ m > 0, ∃ f : ℂ → ℂ, MeromorphicOn f {s | 0 < s.re} ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun p : {p // S.Good p} => ((S.angles p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod⁻¹ ^ (m : ℕ)) (f s)) ∧
  ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s ≠ 1 → AnalyticAt ℂ f s ∧ f s ≠ 0

end System
end GaussianFoundations.Motives
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/Representations.lean
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
export Motives (Qbar GalQ)

section
variable {G K : Type*} [Field K] {n : ℕ} (ρ : G → Matrix (Fin n) (Fin n) K)

def IsStable (V : Submodule K (Fin n → K)) : Prop := ∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V

def IsSemisimple : Prop := ∀ V, IsStable ρ V → ∃ V', IsStable ρ V' ∧ IsCompl V V'

def IsIrreducible : Prop := 0 < n ∧ ∀ V, IsStable ρ V → V = ⊥ ∨ V = ⊤

end

section
variable {k : Type*} [Field k] [NumberField k]

def normOf (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := 𝔭.asIdeal.absNorm

def DensityOne (s : Set (HeightOneSpectrum (𝓞 k))) : Prop :=
  Tendsto (fun x : ℕ => ({𝔭 ∈ s | normOf 𝔭 ≤ x}.ncard / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard : ℝ)) atTop (𝓝 1)

end

instance : NumberField (⊥ : IntermediateField ℚ Qbar) := .of_ringEquiv ℚ _ (IntermediateField.botEquiv ℚ Qbar).symm.toRingEquiv

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def IsFrobAt (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓

def InInertiaAt (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x, σ.1 • x - x ∈ 𝔓

def SmallTraces {r : ℕ} (ρ : k.fixingSubgroup → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (β : ℝ) : Prop :=
  ∃ C : ℝ, DensityOne {𝔭 | ∀ σ, IsFrobAt 𝔭 σ → ∃ a : ℤ, (ρ σ).trace = a ∧ |(a : ℝ)| ≤ C * (normOf 𝔭 : ℝ) ^ β}

variable (k ℓ) in
structure System where
  r : ℕ
  ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]
  semisimple : IsSemisimple ρ
  unramified : ∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1
  small : ∃ β, SmallTraces ρ β

structure System.Good (S : System k ℓ) (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  unramified {σ} : Motives.InInertia p σ → ∃ h : σ ∈ k.fixingSubgroup, S.ρ ⟨σ, h⟩ = 1

def System.GoodAt (S : System k ℓ) (𝔭 : HeightOneSpectrum (𝓞 k)) : Prop := ∃ p, S.Good p ∧ (p : 𝓞 k) ∈ 𝔭.asIdeal

open Classical in
def System.f (S : System k ℓ) (σ : GalQ) : ℚ_[ℓ] := if h : σ ∈ k.fixingSubgroup then (S.ρ ⟨σ, h⟩).trace else 0

def System.module (S : System k ℓ) : Submodule ℤ_[ℓ] (GalQ → ℚ_[ℓ]) := .span _ (Set.range fun g σ => S.f (σ * g))

structure Motive (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) where
  d : ℕ
  ρ : k.fixingSubgroup →* Matrix (Fin d) (Fin d) ℂ
  irreducible : IsIrreducible ρ
  piece : ∃ A : Matrix (Fin S.r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, (S.ρ σ).map ι * A = A * ρ σ

def cyclo (ι : ℚ_[ℓ] →+* ℂ) (σ : GalQ) : ℂ := ι (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1

namespace Motive
variable {S S' : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} (U : Motive S ι)

def HasWeight (w : ℤ) : Prop :=
  ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)

def IsPower : Prop := ∃ j : ℤ, ∀ σ, U.ρ σ = cyclo ι σ ^ j • 1

def IsTwist (U' : Motive S' ι) : Prop :=
  ∃ (j : ℤ) (A : Matrix (Fin U'.d) (Fin U.d) ℂ), A ≠ 0 ∧ ∀ σ, U'.ρ σ * A = cyclo ι σ ^ j • (A * U.ρ σ)

end Motive

structure Basics : Prop where
  embedding (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ)
  semisimplify (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) → (∃ β, SmallTraces ρ β) →
      ∃ S : System k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1)
  good (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) :
    (∀ᶠ p : ℕ in atTop, p.Prime → S.Good p) ∧ (∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭) ∧ ∀ 𝔭, ∃ σ : k.fixingSubgroup, IsFrobAt 𝔭 σ
  motives (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ s : Multiset (Motive S ι), ∀ σ, ι (S.ρ σ).trace = (s.map fun U => (U.ρ σ).trace).sum

def IntegerTraces : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (𝔭), S.GoodAt 𝔭 →
  ∃ Q : ℤ[X], (∀ σ, IsFrobAt 𝔭 σ → (S.ρ σ).charpoly = Q.map (Int.castRingHom _)) ∧
    ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (normOf 𝔭 : ℝ) ^ β

def TraceFields : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι) (U : Motive S ι),
  ∃ E : Subfield ℂ, NumberField E ∧ (∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → (U.ρ σ).trace ∈ E) ∧
    ∀ τ : E →+* ℂ, ∃ U' : Motive S ι, ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ t : E, t = (U.ρ σ).trace → τ t = (U'.ρ σ).trace

def Purity : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι) (U : Motive S ι),
  ∃ w, U.HasWeight w ∧ ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ z ∈ (U.ρ σ).charpoly.roots,
    IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = ‖z‖

end GaussianFoundations.SlidingFunctions
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/EllipticCurves.lean
noncomputable section
namespace GaussianFoundations.EllipticCurves
open NumberField IsDedekindDomain WeierstrassCurve Polynomial Filter Topology Real MeasureTheory ComplexConjugate
open Complex (I)

section
variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) (𝔭 : HeightOneSpectrum (𝓞 K))

abbrev minimalAt := (E⁄(𝔭.adicCompletion K)).minimal (𝔭.adicCompletionIntegers K)

def IsGood : Prop := (minimalAt E 𝔭).HasGoodReduction (𝔭.adicCompletionIntegers K)

def trace : ℤ := 𝔭.asIdeal.absNorm + 1 - Nat.card ((minimalAt E 𝔭).reduction (𝔭.adicCompletionIntegers K)).toAffine.Point

def angle : ℝ := arccos (trace E 𝔭 / (2 * √𝔭.asIdeal.absNorm))

def IsModel (W : WeierstrassCurve (𝓞 K)) : Prop := W.Δ ∉ 𝔭.asIdeal ∧ ∃ c : VariableChange K, W⁄K = c • E

def factorAtInfinity (a : ℝ → ℂ) (s : ℂ) : ℂ :=
  .exp (∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * Complex.exp (-ξ) + (Complex.exp (-s * ξ) - Complex.exp (-ξ)) / ξ) / (1 - Complex.exp (-2 * ξ)))

def factorAt (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : ℂ := .exp (∑' j : ℕ+, a ((j : ℕ) * Real.log p) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))

def factorsOver (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (p : ℕ) (s : ℂ) : ℂ := ∏ᶠ (𝔭 : HeightOneSpectrum (𝓞 K)) (_ : (p : 𝓞 K) ∈ 𝔭.asIdeal), f 𝔭 s

structure IsLFunction (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (d r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (f · s) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  count : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (analyticOrderNatAt F (1 / 2 + γ * I) : ℝ) ≤ C * log (2 + |t|)
  completed : ∃ (a : ℝ → ℂ) (N : ℕ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ Module.finrank ℚ K * d) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → (∀ p ≥ N, p.Prime → factorAt a p s = factorsOver f p s) ∧
      Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s / factorsOver f p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * exp (‖s‖ ^ (1 + δ))) ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s))

abbrev factor : ℤ[X] := (E⁄(𝔭.adicCompletion K)).localPolynomial (𝔭.adicCompletionIntegers K)

open Classical in
def symmetricFactor (n : ℕ) (s : ℂ) : ℂ :=
  if IsGood E 𝔭 then (∏ j ∈ .range (n + 1), (1 - Complex.exp ((n - 2 * j) * angle E 𝔭 * I) * (𝔭.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹ else 1

structure HasLaw (μ : Measure ℝ) : Prop where
  functions (f : ℝ → ℝ) : Continuous f → Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}, f (angle E 𝔭)) /
    {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}.ncard) atTop (𝓝 (∫ θ, f θ ∂μ))
  sets (s : Set ℝ) : μ (frontier s) = 0 → Tendsto (fun x : ℕ => ({𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭 ∧ angle E 𝔭 ∈ s}.ncard /
    {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}.ncard : ℝ)) atTop (𝓝 (μ.real s))

end

def uniform : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (.Icc 0 π)

def semicircle : Measure ℝ := uniform.withDensity fun θ => .ofReal (2 * sin θ ^ 2)

def mixed : Measure ℝ := (2⁻¹ : ENNReal) • (uniform + .dirac (π / 2))

variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)

structure HasType (μ : Measure ℝ) (d : ℕ) : Prop where
  law : HasLaw E μ
  powers (n : ℕ) : ∃ F, IsLFunction (symmetricFactor E · n) (n + 1) (if d ∣ n then 1 else 0) F

def HasTwoFields : Prop := ∃ 𝔭 𝔮, IsGood E 𝔭 ∧ IsGood E 𝔮 ∧ trace E 𝔭 ≠ 0 ∧ trace E 𝔮 ≠ 0 ∧
  ¬IsSquare ((trace E 𝔭 ^ 2 - 4 * 𝔭.asIdeal.absNorm) * (trace E 𝔮 ^ 2 - 4 * 𝔮.asIdeal.absNorm))

structure Holds : Prop where
  good : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭
  good_iff {𝔭} : IsGood E 𝔭 ↔ ∃ W, IsModel E 𝔭 W
  solutions {𝔭 W} : IsModel E 𝔭 W →
    Nat.card {P : _ × _ // (W⁄(𝓞 K ⧸ 𝔭.asIdeal)).toAffine.Equation P.1 P.2} = 𝔭.asIdeal.absNorm - trace E 𝔭
  factor_eq {𝔭} : IsGood E 𝔭 → factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2
  hasse {𝔭} : IsGood E 𝔭 → trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm ∧ trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * cos (angle E 𝔭)
  riemann : ∃ L : ℂ → ℂ, (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧
    DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧ (∀ s : ℂ, 1 / 2 < s.re → L s = 0 → s.re = 1) ∧
    IsLFunction (fun 𝔭 s => (aeval ((𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2))) (factor E 𝔭))⁻¹) 2 0 fun s => L (s + 1 / 2)
  satoTate : HasType E semicircle 0 ∨ HasType E uniform 2 ∨ HasType E mixed 4
  generic : HasTwoFields E → HasType E semicircle 0

def Theorems.{u} : Prop := ∀ (K : Type u) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Holds E

structure FirstExample : Prop where
  curve : let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 1⟩; E.IsElliptic ∧ HasTwoFields E
  angles : ∃ α : ℕ → ℝ, (∀ p : ℕ, p.Prime → α p ∈ Set.Icc 0 π ∧
      Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1} = p - 2 * √p * cos (α p)) ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ π → Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ α p ∈ Set.Icc a b}.ncard / {p | p ≤ x ∧ p.Prime}.ncard : ℝ))
      atTop (𝓝 (2 / π * ∫ θ in a..b, sin θ ^ 2))
  haar [MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] :
    ∃ ν : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ), ν.IsHaarMeasure ∧ ν.map (fun g => arccos (g.1.trace.re / 2)) = semicircle

end GaussianFoundations.EllipticCurves
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/LocalFactors.lean
noncomputable section
namespace GaussianFoundations.Motives.Series
open WeierstrassCurve Polynomial IsLocalRing

def count {k : Type*} [CommRing k] (W : WeierstrassCurve k) : ℕ := Nat.card {q : k × k // W.toAffine.Equation q.1 q.2}

section
variable {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k)

theorem card_point [Finite k] (h : W.Δ ≠ 0) : Nat.card W.toAffine.Point = count W + 1 := by
  have : W.IsElliptic := ⟨h.isUnit⟩
  rw [Nat.card_congr W.toAffine.pointEquiv]; exact Finite.card_option

theorem count_map (e : k ≃+* k') : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

theorem count_smul (c : VariableChange k) : count (c • W) = count W := by
  have u := c.u.ne_zero
  let e : k × k ≃ k × k := ⟨fun q => (c.u ^ 2 * q.1 + c.r, c.u ^ 3 * q.2 + c.s * c.u ^ 2 * q.1 + c.t),
    fun q => ((q.1 - c.r) / c.u ^ 2, (q.2 - c.s * (q.1 - c.r) - c.t) / c.u ^ 3),
    fun q => by ext <;> dsimp only <;> field_simp <;> ring, fun q => by ext <;> dsimp only <;> field_simp <;> ring⟩
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  rw [Affine.equation_iff', Affine.equation_iff', ← mul_eq_zero_iff_left (pow_ne_zero 6 u)]
  refine Eq.congr_left ?_
  simp only [e, Equiv.coe_fn_mk, toAffine, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp; ring
end

end GaussianFoundations.Motives.Series
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Degree.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k]

theorem degree_add_lt' {a b : k[X]} {d} (ha : a.degree < d) (hb : b.degree < d) : (a + b).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt ha hb)

theorem degree_mul_lt {a b c d : k[X]} (h : a.degree ≤ c.degree) (h' : b.degree < d.degree) (hc : c ≠ 0) :
    (a * b).degree < (c * d).degree := by
  rw [degree_mul, degree_mul]
  exact (add_le_add h le_rfl).trans_lt (WithBot.add_lt_add_left (by simpa) h')

theorem degree_C_mul_le' (c : k) (a : k[X]) : (C c * a).degree ≤ a.degree := by
  rw [C_mul']; exact degree_smul_le _ _

theorem exists_factor {a b c u v : k[X]} (hu : u ≠ 0) (h : IsCoprime u v) (e : a * v ^ 2 - b * u * v + c * u ^ 2 = 0) :
    ∃ r s, a = u * r ∧ b = u * s + v * r ∧ c = v * s := by
  obtain ⟨r, rfl⟩ : u ∣ a := (h.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨b * v - c * u, by linear_combination e⟩
  have e' : (b - v * r) * v = u * c := mul_left_cancel₀ hu (by linear_combination -e)
  obtain ⟨s, hs⟩ := h.dvd_of_dvd_mul_right ⟨c, e'⟩
  exact ⟨r, s, rfl, by linear_combination hs, mul_left_cancel₀ hu (by linear_combination v * hs - e')⟩

variable {W : Affine k}

variable (W) in
theorem exists_point [IsAlgClosed k] [W.IsElliptic] (x : k) : ∃ y, W.Nonsingular x y := by
  have : (X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree = 2 := by
    generalize W.a₁ * x + W.a₃ = a, x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = b
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (this.trans_ne (by decide))
  refine ⟨y, equation_iff_nonsingular.1 ((equation_iff ..).2 ?_)⟩
  simp at hy
  linear_combination hy

variable [DecidableEq k] {φ ψ : Module.End ℤ W.Point} {u v : k[X]} {a b c : ℤ}

structure IsRep (φ : Module.End ℤ W.Point) (u v : k[X]) : Prop where
  lt : v.degree < u.degree
  eval {x y} (h : W.Nonsingular x y) : ∃ t ≠ 0, u.eval x = t * (φ (.some x y h)).xRep 0 ∧ v.eval x = t * (φ (.some x y h)).xRep 1

def HasDeg (φ : Module.End ℤ W.Point) (d : ℤ) : Prop := ∃ u v, IsRep φ u v ∧ u.natDegree = d

theorem IsRep.ne_zero (h : IsRep φ u v) : u ≠ 0 := ne_zero_of_degree_gt h.lt

theorem HasDeg.nonneg (h : HasDeg φ a) : 0 ≤ a := by
  obtain ⟨u, v, -, rfl⟩ := h; positivity

theorem HasDeg.congr (h : HasDeg φ a) (e : φ = ψ) (e' : a = b) : HasDeg ψ b := e ▸ e' ▸ h

theorem hasDeg_zero : HasDeg (0 : Module.End ℤ W.Point) 0 := ⟨1, 0, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem hasDeg_one : HasDeg (1 : Module.End ℤ W.Point) 1 := ⟨X, 1, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem HasDeg.eq_zero (h : HasDeg φ 0) : φ = 0 := by
  obtain ⟨u, v, h, hu⟩ := h
  obtain rfl : v = 0 := by
    by_contra hv
    have := natDegree_lt_natDegree hv h.lt
    omega
  ext (_ | ⟨x, y, hx⟩)
  · exact map_zero φ
  obtain ⟨t, ht, -, e⟩ := h.eval hx
  rcases hP : φ (.some x y hx) with _ | _
  · rfl
  · simp [hP, ht.symm] at e

theorem HasDeg.mul (hφ : HasDeg φ a) (hψ : HasDeg ψ b) : HasDeg (φ * ψ) (a * b) := by
  obtain ⟨u, v, hφ, rfl⟩ := hφ
  obtain ⟨r, s, hψ, rfl⟩ := hψ
  set d := u.natDegree
  have hr := hψ.ne_zero
  have hu : u.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hφ.ne_zero
  have hv : v.coeff d = 0 := coeff_natDegree_eq_zero_of_degree_lt hφ.lt
  let low (w : k[X]) := ∑ i ∈ .range d, C (w.coeff i) * (r ^ i * s ^ (d - i))
  have hlow (w) : (low w).degree < (r ^ d).degree := by
    refine Finset.sum_induction _ (degree · < _) (fun _ _ => degree_add_lt') (degree_zero.trans_lt
      (Ne.bot_lt (degree_ne_bot.2 (pow_ne_zero _ hr)))) fun i hi => (degree_C_mul_le' _ _).trans_lt ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show d - i = j + 1 by omega, hj, pow_succ, pow_succ, ← mul_assoc]
    refine degree_mul_lt ?_ hψ.lt (pow_ne_zero _ hr)
    simp only [pow_add, degree_mul, degree_pow]
    exact add_le_add le_rfl (nsmul_le_nsmul_right hψ.lt.le _)
  let H (w : k[X]) := low w + C (w.coeff d) * r ^ d
  have hH : (H u).degree = (r ^ d).degree := by
    rw [degree_add_eq_right_of_degree_lt] <;> rw [degree_C_mul hu]
    exact hlow u
  refine ⟨H u, H v, ⟨?_, fun {x y} h => ?_⟩, by simp [natDegree_eq_of_degree_eq hH]⟩
  · rw [hH]; simpa only [H, hv, C_0, zero_mul, add_zero] using hlow v
  obtain ⟨t, ht, e₁, e₂⟩ := hψ.eval h
  rw [show (φ * ψ) (.some x y h) = φ (ψ (.some x y h)) from rfl]
  generalize ψ (.some x y h) = Q at e₁ e₂
  rcases Q with _ | ⟨x', y', h'⟩ <;> simp [← Point.zero_def] at e₁ e₂
  · have (w : k[X]) : (low w).eval x = 0 := by
      rw [eval_finsetSum]
      exact Finset.sum_eq_zero fun i hi => by simp [e₂, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]
    exact ⟨u.coeff d * t ^ d, by simp [H, this, hu, hv, ht, e₁, ← Point.zero_def]⟩
  have (w : k[X]) (hw : w.natDegree ≤ d) : (H w).eval x = t ^ d * w.eval x' := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.sum_range_succ, mul_add, Finset.mul_sum, eval_add, eval_finsetSum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp [e₁]; ring)
    rw [← pow_mul_pow_sub t (Finset.mem_range.1 hi).le]
    simp [e₁, e₂]; ring
  obtain ⟨t', ht', f₁, f₂⟩ := hφ.eval h'
  exact ⟨t ^ d * t', by simp [ht, ht'], by rw [this u le_rfl, f₁, mul_assoc],
    by rw [this v (natDegree_le_natDegree hφ.lt.le), f₂, mul_assoc]⟩

theorem sum_and_difference (P Q : W.Point) {t t' s m w : k} (ht : t ≠ 0) (ht' : t' ≠ 0) (hs : s = t * P.xRep 0 * (t' * Q.xRep 0))
    (hm : m = t * P.xRep 0 * (t' * Q.xRep 1) + t' * Q.xRep 0 * (t * P.xRep 1)) (hw : w = t * P.xRep 1 * (t' * Q.xRep 1)) :
    ∃ c ≠ 0, s * s - (W.b₄ * (s * w) + W.b₆ * (m * w) + W.b₈ * (w * w)) = c * ((P + Q).xRep 0 * (P - Q).xRep 0) ∧
      2 * (s * m) + W.b₂ * (s * w) + W.b₄ * (m * w) + W.b₆ * (w * w) =
        c * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) ∧
      m * m - 4 * (s * w) = c * ((P + Q).xRep 1 * (P - Q).xRep 1) := by
  obtain ⟨c, hc, e⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  have e₂ := congrFun e 2
  simp [addSubMap, Point.sym2x_eq] at e₀ e₁ e₂
  subst hs hm hw
  exact ⟨(t * t') ^ 2 * c, by simp [ht, ht', hc], by linear_combination -(t * t') ^ 2 * e₀,
    by linear_combination -(t * t') ^ 2 * e₁, by linear_combination -(t * t') ^ 2 * e₂⟩

omit [DecidableEq k] in
theorem xRep_ne (P : W.Point) : P.xRep 0 ≠ 0 ∨ P.xRep 1 ≠ 0 := by cases P <;> simp [← Point.zero_def]

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.eval_ne (h : IsRep φ u v) (x : k) : u.eval x ≠ 0 ∨ v.eval x ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_point W x
  obtain ⟨t, ht, e₁, e₂⟩ := h.eval hy
  simpa [e₁, e₂, ht] using xRep_ne _

theorem IsRep.isCoprime (h : IsRep φ u v) : IsCoprime u v :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k u v).2 h.eval_ne

theorem HasDeg.add (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ - ψ) c) : HasDeg (φ + ψ) (2 * a + 2 * b - c) := by
  obtain ⟨u₁, v₁, h₁, rfl⟩ := hφ
  obtain ⟨u₂, v₂, h₂, rfl⟩ := hψ
  obtain ⟨u, v, h, rfl⟩ := h
  let s := u₁ * u₂
  let m := u₁ * v₂ + u₂ * v₁
  let w := v₁ * v₂
  let A := s * s - (C W.b₄ * (s * w) + C W.b₆ * (m * w) + C W.b₈ * (w * w))
  let B := C 2 * (s * m) + C W.b₂ * (s * w) + C W.b₄ * (m * w) + C W.b₆ * (w * w)
  let D := m * m - C 4 * (s * w)
  have key {x y} (hx : W.Nonsingular x y) : let R := ((φ + ψ) (.some x y hx)).xRep
      ∃ c ≠ 0, A.eval x = c * (R 0 * u.eval x) ∧ B.eval x = c * (R 0 * v.eval x + R 1 * u.eval x) ∧ D.eval x = c * (R 1 * v.eval x) := by
    obtain ⟨t₁, ht₁, e₁, f₁⟩ := h₁.eval hx
    obtain ⟨t₂, ht₂, e₂, f₂⟩ := h₂.eval hx
    obtain ⟨t, ht, e, f⟩ := h.eval hx
    obtain ⟨c, hc, hA, hB, hD⟩ := sum_and_difference (φ (.some x y hx)) (ψ (.some x y hx)) (s := s.eval x) (m := m.eval x)
      (w := w.eval x) ht₁ ht₂ (by simp [s, e₁, e₂]) (by simp [m, e₁, e₂, f₁, f₂]) (by simp [w, f₁, f₂])
    refine ⟨c / t, div_ne_zero hc ht, ?_⟩
    simp only [A, B, D, eval_add, eval_sub, eval_mul, eval_C, hA, hB, hD, e, f,
      show ∀ P, (φ - ψ) P = φ P - ψ P from fun _ => rfl, show ∀ P, (φ + ψ) P = φ P + ψ P from fun _ => rfl]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨u', v', hA, hB, hD⟩ := exists_factor (a := A) (b := B) (c := D) h.ne_zero h.isCoprime <| Polynomial.funext fun x => by
    obtain ⟨y, hx⟩ := exists_point W x
    obtain ⟨c, -, hA, hB, hD⟩ := key hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_zero, hA, hB, hD]
    ring
  have hs : s ≠ 0 := mul_ne_zero h₁.ne_zero h₂.ne_zero
  have hm : m.degree < s.degree := degree_add_lt' (degree_mul_lt le_rfl h₂.lt h₁.ne_zero)
    (by simpa only [mul_comm u₂ u₁] using degree_mul_lt le_rfl h₁.lt h₂.ne_zero)
  have hw : w.degree < s.degree := degree_mul_lt h₁.lt.le h₂.lt h₁.ne_zero
  have l {c} {a b : k[X]} (ha : a.degree ≤ s.degree) (hb : b.degree < s.degree) : (C c * (a * b)).degree < (s * s).degree :=
    (degree_C_mul_le' _ _).trans_lt (degree_mul_lt ha hb hs)
  have dA : (u * u').degree = (s * s).degree :=
    hA ▸ degree_sub_eq_left_of_degree_lt (degree_add_lt' (degree_add_lt' (l le_rfl hw) (l hm.le hw)) (l hw.le hw))
  have dB : B.degree < (s * s).degree :=
    degree_add_lt' (degree_add_lt' (degree_add_lt' (l le_rfl hm) (l le_rfl hw)) (l hm.le hw)) (l hw.le hw)
  have hu' : u' ≠ 0 := fun e => mul_ne_zero hs hs (degree_eq_bot.1 (by rw [← dA, e, mul_zero, degree_zero]))
  refine ⟨u', v', ⟨?_, fun {x y} hx => ?_⟩, ?_⟩
  · have : (u * v').degree < (u * u').degree := by
      rw [show u * v' = B + u' * -v by linear_combination -hB]
      exact degree_add_lt' (dA ▸ dB) (mul_comm u' u ▸ degree_mul_lt le_rfl (by simpa using h.lt) hu')
    rw [degree_mul, degree_mul] at this
    exact lt_of_add_lt_add_left this
  · obtain ⟨c, hc, eA, eB, eD⟩ := key hx
    rw [hA] at eA
    rw [hB] at eB
    rw [hD] at eD
    simp only [eval_add, eval_mul] at eA eB eD
    have := h.eval_ne x
    clear * - hc eA eB eD this
    exact ⟨c, hc, by grind, by grind⟩
  · have := natDegree_eq_of_degree_eq dA
    rw [natDegree_mul h.ne_zero hu', natDegree_mul hs hs, natDegree_mul h₁.ne_zero h₂.ne_zero] at this
    omega

theorem HasDeg.line (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (n : ℤ) :
    HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) := by
  suffices HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) ∧ HasDeg (φ + (n + 1) • ψ) (a + (n + 1) * c + (n + 1) ^ 2 * b) from this.1
  induction n with
  | zero => simpa using ⟨hφ, h⟩
  | succ n ih => exact ⟨ih.2, (ih.2.add hψ (ih.1.congr (by module) rfl)).congr (by module) (by ring)⟩
  | pred n ih =>
    have : HasDeg (-ψ) b := by
      obtain ⟨u, v, h, e⟩ := hψ
      exact ⟨u, v, ⟨h.lt, fun hx => by simpa only [show ∀ P, (-ψ) P = -ψ P from fun _ => rfl, Point.xRep_neg] using h.eval hx⟩, e⟩
    exact ⟨(ih.1.add this (ih.2.congr (by module) rfl)).congr (by module) (by ring), ih.1.congr (by module) (by ring)⟩

theorem HasDeg.plane (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (m n : ℤ) :
    HasDeg (m • φ + n • ψ) (m ^ 2 * a + m * n * c + n ^ 2 * b) := by
  have h₁ : HasDeg (m • φ) (m ^ 2 * a) := (hasDeg_zero.line (c := 0) hφ (by simpa) m).congr (zero_add _) (by ring)
  have h₂ := hψ.line (c := c) hφ (h.congr (add_comm _ _) (by ring)) m
  exact (h₁.line (c := m * c) hψ (h₂.congr (add_comm _ _) (by ring)) n).congr rfl (by ring)

theorem hasDeg_int (n : ℤ) : HasDeg (n : Module.End ℤ W.Point) (n ^ 2) := by
  simpa using hasDeg_zero.line (c := 0) (hasDeg_one (W := W)) (by simpa using hasDeg_one) n

theorem HasDeg.affine (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (m n : ℤ) :
    HasDeg (m • φ - n • 1) (m ^ 2 * b - m * n * a + n ^ 2) :=
  (hφ.plane (c := -a) (hasDeg_int (-1)) (h.congr (by simp [sub_eq_add_neg]) (by ring)) m n).congr (by simp [sub_eq_add_neg]) (by ring)

theorem HasDeg.sq_le (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : a ^ 2 ≤ 4 * b := by
  linarith [(hφ.affine h 2 a).nonneg]

theorem HasDeg.quadratic (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : ∃ j ≠ (0 : ℤ), j • (φ * φ - a • φ + b • 1) = 0 := by
  have H (m : ℤ) : HasDeg (φ * φ - a • φ + (m * (a - m)) • 1) ((b - m * (a - m)) ^ 2) := by
    refine ((hφ.affine h 1 m).mul (hφ.affine h 1 (a - m))).congr ?_ (by ring)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  obtain ⟨m, hm⟩ : ∃ m, m * (a - m) ≠ 0 := ⟨|a| + 1, mul_ne_zero (by positivity) (by grind)⟩
  have h₀ := H 0
  have h₁ := H m
  generalize m * (a - m) = j at hm h₁
  rw [zero_mul, zero_smul, add_zero] at h₀
  exact ⟨j, hm, ((h₀.plane (c := -2 * b * j) ((hasDeg_int j).congr (zsmul_one j).symm rfl) (h₁.congr rfl (by ring)) j b).congr
    (by module) (by ring)).eq_zero⟩

end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/KernelSize.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Filter

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k} {φ : Module.End ℤ W.Point} {u v : k[X]} {x y c z : k}

theorem IsRep.root_iff (h : IsRep φ u v) (hx : W.Nonsingular x y) (hc : W.Nonsingular c z) :
    (u - C c * v).IsRoot x ↔ φ (.some x y hx) = .some c z hc ∨ φ (.some x y hx) = -.some c z hc := by
  obtain ⟨t, ht, e, f⟩ := h.eval hx
  rw [← Point.xRep_eq_xRep_iff, IsRoot, eval_sub, eval_C_mul, e, f]
  cases φ (.some x y hx) <;> simp [← Point.zero_def, ht, sub_eq_zero, mul_comm c]

theorem IsRep.degree_sub (h : IsRep φ u v) (c : k) : (u - C c * v).degree = u.degree :=
  degree_sub_eq_left_of_degree_lt ((degree_C_mul_le' _ _).trans_lt h.lt)

theorem IsRep.sub_ne_zero (h : IsRep φ u v) (c : k) : u - C c * v ≠ 0 := ne_zero_of_degree_gt (h.degree_sub c ▸ h.lt)

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.exists_preimage (h : IsRep φ u v) (hc : W.Nonsingular c z) (hx : (u - C c * v).IsRoot x) :
    ∃ P, φ P = .some c z hc ∧ P.xRep 0 = x := by
  obtain ⟨y, hy⟩ := exists_point W x
  rcases (h.root_iff hy hc).1 hx with e | e
  · exact ⟨_, e, by simp⟩
  · exact ⟨-.some x y hy, by rw [map_neg, e, neg_neg], by simp⟩

theorem IsRep.surjective (h : IsRep φ u v) (hu : 0 < u.natDegree) : Function.Surjective φ := by
  rintro (_ | ⟨c, z, hc⟩)
  · exact ⟨0, map_zero φ⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ ((h.degree_sub c).trans_ne (natDegree_pos_iff_degree_pos.1 hu).ne')
  exact (h.exists_preimage hc hx).imp fun _ => And.left

theorem IsRep.encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := W.Ψ₂Sq_ne_zero fun e => mul_ne_zero h2 h2 (by linear_combination e)
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])

theorem HasDeg.encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) (h2 : (2 : k) ≠ 0) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (h.encard_ker hd h2).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem IsRep.card_ker (h : IsRep φ u v) (h2 : (2 : k) ≠ 0) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((h.encard_ker hu h2).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable (W) in
theorem torsion [CharZero k] {n : ℕ} (hn : 0 < n) :
    (∀ P : W.Point, ∃ Q, n • Q = P) ∧ Nat.card {P : W.Point | n • P = 0} = n ^ 2 := by
  obtain ⟨u, v, h, e⟩ := hasDeg_int (W := W) n
  rw [Int.cast_natCast] at h
  have e : u.natDegree = n ^ 2 := mod_cast e
  have hu : 0 < u.natDegree := by rw [e]; positivity
  refine ⟨h.surjective hu, (h.card_ker two_ne_zero (Nat.cast_injective.ne (ne_of_gt ?_))).trans e⟩
  obtain rfl | hv := eq_or_ne v 0
  exacts [hu, natDegree_lt_natDegree hv h.lt]

end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Defs.lean
noncomputable section
namespace GaussianFoundations.Motives
open Polynomial WeierstrassCurve Affine Matrix

def tateModule (ℓ : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {P | P 0 = 0 ∧ ∀ n, ℓ • P (n + 1) = P n}
  zero_mem' := by simp
  add_mem' h h' := by simp [h.1, h.2, h'.1, h'.2]
  neg_mem' h := by simp [h.1, h.2]

def frobeniusTrace (W : Affine ℤ) (p : ℕ) : ℤ := p + 1 - Nat.card (W⁄(ZMod p)).Point

open Classical in
structure System.IsTate {ℓ : ℕ} [Fact ℓ.Prime] (S : System ℓ 2) (W : Affine ℤ) : Prop where
  β : S.β = 1 / 2
  χ (p : ℕ) : S.χ p = X ^ 2 - C (frobeniusTrace W p) * X + C (p : ℤ)
  ρ : ∃ e : (Fin 2 → ℤ_[ℓ]) ≃+ tateModule ℓ (W⁄Qbar).Point, ∀ σ : GalQ, ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], S.ρ σ = M.map (↑) ∧
    ∀ v n, Point.map (W' := W) σ.toAlgHom ((e v).1 n) = (e (M *ᵥ v)).1 n

end GaussianFoundations.Motives
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/TateModule.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open PadicInt Matrix Filter Topology

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {A : Type*} [AddCommGroup A]

theorem pow_dvd_iff {x : ℤ_[ℓ]} {n : ℕ} : (ℓ : ℤ_[ℓ]) ^ n ∣ x ↔ toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

theorem pow_dvd_iff_norm {x : ℤ_[ℓ]} {n : ℕ} : (ℓ : ℤ_[ℓ]) ^ n ∣ x ↔ ‖x‖ ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

def Embeds (q : ℕ → (Fin r → ℤ_[ℓ]) →+ A) : Prop := ∀ n v, q n v = 0 ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ v i

variable {q : ℕ → (Fin r → ℤ_[ℓ]) →+ A} {v w : Fin r → ℤ_[ℓ]} {n : ℕ}

theorem Embeds.eq_iff (h : Embeds q) : q n v = q n w ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ v i - w i := by
  rw [← sub_eq_zero, ← map_sub, h]; rfl

theorem Embeds.dist_le (h : Embeds q) : q n v = q n w ↔ dist v w ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [h.eq_iff, dist_pi_le_iff (by positivity)]
  simp only [pow_dvd_iff_norm, dist_eq_norm]

theorem Embeds.ext (h : Embeds q) (e : ∀ n, q n v = q n w) : v = w :=
  funext fun i => ext_of_toZModPow.1 fun n => by simpa [pow_dvd_iff, sub_eq_zero] using h.eq_iff.1 (e n) i

theorem Embeds.of_one (zero : ∀ v, q 0 v = 0) (succ : ∀ n v, ℓ • q (n + 1) v = q n v)
    (one : ∀ v, q 1 v = 0 → ∀ i, (ℓ : ℤ_[ℓ]) ∣ v i) : Embeds q := by
  have add (m n v) : ℓ ^ n • q (m + n) v = q m v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ← add_assoc, succ, ih]
  intro n
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    intro v
    suffices (∀ i, (ℓ : ℤ_[ℓ]) ∣ v i) → (q (n + 1) v = 0 ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ v i) from
      ⟨fun e => (this (one v (by rw [← add 1 n, add_comm, e, smul_zero]))).1 e,
        fun e => (this fun i => (dvd_pow_self _ n.succ_ne_zero).trans (e i)).2 e⟩
    intro h
    choose w hw using h
    obtain rfl : v = ℓ • w := by ext1 i; simp [hw]
    rw [map_nsmul, succ, ih]
    exact forall_congr' fun i => by rw [hw, pow_succ', mul_dvd_mul_iff_left (mod_cast hℓ.out.ne_zero)]

variable (ℓ r A) in
structure Frame where
  pt : ℕ → (Fin r → ℤ_[ℓ]) →+ A
  succ : ∀ n v, ℓ • pt (n + 1) v = pt n v
  embeds : Embeds pt
  one (P) : ℓ • P = 0 → ∃ v, pt 1 v = P

theorem exists_basis [Module (ZMod ℓ) A] (card : Nat.card A = ℓ ^ r) : Nonempty ((Fin r → ZMod ℓ) ≃+ A) := by
  have : Finite A := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hℓ.out.ne_zero)
  rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod] at card
  exact ⟨(Module.finBasisOfFinrankEq (ZMod ℓ) A (Nat.pow_right_injective hℓ.out.two_le card)).equivFun.symm.toAddEquiv⟩

theorem exists_frame (div : ∀ P : A, ∃ Q, ℓ • Q = P) (card : Nat.card {P : A | ℓ • P = 0} = ℓ ^ r) : Nonempty (Frame ℓ r A) := by
  let T := (nsmulAddMonoidHom ℓ : A →+ A).ker
  obtain ⟨e⟩ := @exists_basis ℓ r _ T _ (AddCommGroup.zmodModule fun x => Subtype.ext x.2) card
  choose d hd using div
  let t (n : ℕ) (i : Fin r) : A := ℓ • d^[n] (e (Pi.single i 1))
  have ts (n i) : ℓ • t (n + 1) i = t n i := by simp only [t, Function.iterate_succ_apply', hd]
  have t0 (n i) : ℓ ^ n • t n i = 0 := by
    induction n with
    | zero => rw [pow_zero, one_smul]; exact (e _).2
    | succ n ih => rw [pow_succ, mul_smul, ts, ih]
  have cong {n i} {a b : ℕ} (h : (a : ZMod (ℓ ^ n)) = b) : a • t n i = b • t n i := by
    rw [nsmul_eq_mod_nsmul a (t0 n i), nsmul_eq_mod_nsmul b (t0 n i), (ZMod.natCast_eq_natCast_iff' ..).1 h]
  let q (n : ℕ) : (Fin r → ℤ_[ℓ]) →+ A := .mk' (fun v => ∑ i, (toZModPow n (v i)).val • t n i) fun v w => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (cong (by simp)).trans (add_smul ..)
  have succ (n v) : ℓ • q (n + 1) v = q n v := by
    simp only [q, AddMonoidHom.mk'_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ts]
    exact cong (by rw [ZMod.natCast_zmod_val, ZMod.natCast_val, cast_toZModPow _ _ n.le_succ])
  have sum (z : Fin r → ℕ) : ∑ i, z i • t 1 i = e fun i => z i := by
    rw [show (fun i => (z i : ZMod ℓ)) = ∑ i, z i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    simp only [t, Function.iterate_one, hd, map_sum, map_nsmul, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_nsmul]
  refine ⟨q, succ, .of_one (fun v => ?_) succ fun v h i => ?_, fun P hP => ?_⟩
  · simp only [q, AddMonoidHom.mk'_apply, show ∀ i, t 0 i = 0 from fun i => (e _).2, smul_zero, Finset.sum_const_zero]
  · have := congrFun (e.map_eq_zero_iff.1 (Subtype.ext ((sum _).symm.trans h))) i
    rw [← pow_one (ℓ : ℤ_[ℓ]), pow_dvd_iff, ← ZMod.natCast_zmod_val (toZModPow 1 (v i)), ZMod.natCast_eq_zero_iff]
    exact (pow_one ℓ).dvd.trans ((ZMod.natCast_eq_zero_iff ..).1 this)
  · refine ⟨fun i => ((e.symm ⟨P, hP⟩ i).val : ℕ), Eq.trans ?_ ((sum fun i => (e.symm ⟨P, hP⟩ i).val).trans (by simp))⟩
    simp only [q, AddMonoidHom.mk'_apply]
    exact Finset.sum_congr rfl fun i _ => cong (by simp only [ZMod.natCast_zmod_val, map_natCast])

namespace Frame
variable (F : Frame ℓ r A)

theorem zero (v) : F.pt 0 v = 0 := (F.embeds 0 v).2 (by simp)

theorem exists_eq {P} (h : P ∈ tateModule ℓ A) : ∃ v, ∀ n, F.pt n v = P n := by
  have one (n v) : F.pt (n + 1) (ℓ ^ n • v) = F.pt 1 v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, map_nsmul, F.succ, ih]
  have ex (n) : ∃ v, F.pt n v = P n := by
    induction n with
    | zero => exact ⟨0, by simp [h.1]⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := F.one (P (n + 1) - F.pt (n + 1) v) (by rw [smul_sub, h.2, F.succ, hv, sub_self])
      exact ⟨v + ℓ ^ n • w, by rw [map_add, one, hw, add_sub_cancel]⟩
  have closed (n) : IsClosed {v | F.pt n v = P n} := by
    obtain ⟨w, hw⟩ := ex n
    simp only [← hw, F.embeds.dist_le]
    exact Metric.isClosed_closedBall
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {v | F.pt n v = P n})
    (fun n v (e : _ = _) => show _ = _ by rw [← F.succ, e, h.2]) ex (closed 0).isCompact closed
  exact ⟨v, Set.mem_iInter.1 hv⟩

def equiv : (Fin r → ℤ_[ℓ]) ≃+ tateModule ℓ A :=
  .ofBijective ((AddMonoidHom.pi F.pt).codRestrict (tateModule ℓ A) fun v => ⟨F.zero v, (F.succ · v)⟩)
    ⟨fun _ _ e => F.embeds.ext (congrFun (congrArg Subtype.val e)), fun P => (F.exists_eq P.2).imp fun _ e => Subtype.ext (funext e)⟩

theorem pt_smul (c : ℤ_[ℓ]) : F.pt n (c • v) = c.appr n • F.pt n v := by
  rw [← map_nsmul, F.embeds.eq_iff]
  exact fun i => by simpa [sub_mul] using (Ideal.mem_span_singleton.1 (appr_spec n c)).mul_right (v i)

theorem exists_matrix (φ : A →+ A) : ∃ M : Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ n v, φ (F.pt n v) = F.pt n (M *ᵥ v) := by
  choose M hM using fun i => F.exists_eq (P := fun n => φ (F.pt n (Pi.single i 1)))
    ⟨by simp [F.zero], fun n => by rw [← map_nsmul, F.succ]⟩
  refine ⟨(Matrix.of M)ᵀ, fun n v => ?_⟩
  rw [mulVec_transpose, vecMul_eq_sum]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, F.pt_smul, map_nsmul, ← hM]
  rfl

theorem exists_rep {G : Type*} [Monoid G] [TopologicalSpace G] (act : G → A →+ A) (one : ∀ P, act 1 P = P)
    (mul : ∀ g h P, act (g * h) P = act g (act h P)) (cont : ∀ P g, ∀ᶠ h in 𝓝 g, act h P = act g P) :
    ∃ ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ g n v, act g (F.pt n v) = F.pt n (ρ g *ᵥ v) := by
  choose ρ h using fun g => F.exists_matrix (act g)
  refine ⟨⟨⟨⟨ρ, ?_⟩, fun a b => ?_⟩, continuous_matrix fun i j => ?_⟩, h⟩
  · exact mulVec_injective (funext fun v => F.embeds.ext fun n => by rw [← h, one, one_mulVec])
  · exact mulVec_injective (funext fun v => F.embeds.ext fun n => by simp only [← mulVec_mulVec, ← h, mul])
  have : Continuous fun g => ρ g *ᵥ Pi.single j 1 := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_neg_lt ℓ hε
    filter_upwards [cont (F.pt n (Pi.single j 1)) g] with a e
    rw [h, h, F.embeds.dist_le] at e
    exact e.trans_lt hn
  exact ((continuous_apply i).comp this).congr (by simp)

end Frame
end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Charpoly.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Matrix PadicInt

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {a b : ℤ}
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.Point}

theorem HasDeg.le_of_kills (h : HasDeg φ b) (hb : 0 < b) (h2 : (2 : k) ≠ 0) (hq : Embeds q) {n} (e : ∀ v, φ (q n v) = 0) :
    ((ℓ : ℤ) ^ n) ^ 2 ≤ b := by
  lift b to ℕ using hb.le
  let f (z : Fin 2 → ZMod (ℓ ^ n)) := q n fun i => ((z i).val : ℕ)
  have : f.Injective := fun z w e => funext fun i => by
    simpa only [pow_dvd_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hq.eq_iff.1 e i
  have := (Set.encard_le_encard_of_injOn (s := .univ) (f := f) (t := {P | φ P = 0}) (fun z _ => e _) this.injOn).trans (h.encard_le (mod_cast hb) h2)
  simp at this
  exact_mod_cast this

theorem HasDeg.charpoly (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (ne : a ^ 2 ≠ 4 * b) (h2 : (2 : k) ≠ 0) (hq : Embeds q)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : ∀ n v, φ (q n v) = q n (M *ᵥ v)) : M.trace = a ∧ M.det = b := by
  obtain ⟨j, j0, hj⟩ := hφ.quadratic h
  have e : j • (M * M - a • M + b • 1) = 0 := mulVec_injective <| funext fun v => hq.ext fun n => by
    simpa only [smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, map_add, map_sub, map_zero, ← hM,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun hj (q n v)
  replace e (i j) := congrFun₂ ((smul_eq_zero_iff_right j0).1 e) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at e
  simp [Matrix.mul_apply] at e
  rw [trace_fin_two, det_fin_two]
  by_contra H
  obtain ⟨e₁, e₂, e₃⟩ : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
    have : M 0 0 + M 1 1 - a ≠ 0 := by clear * - e H; grind
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ this <;> clear * - e <;> grind
  have lt := (hφ.sq_le h).lt_of_ne ne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * b) (mod_cast hℓ.out.one_lt : (1 : ℤ) < ℓ)
  have big (m : ℤ) (hm : (ℓ : ℤ_[ℓ]) ^ n ∣ M 0 0 - m) := (hφ.affine h 1 m).le_of_kills (n := n) (by nlinarith [sq_nonneg (2 * m - a)]) h2 hq
    fun v => by
      change (1 : ℤ) • φ (q n v) - m • q n v = 0
      rw [one_smul, hM, ← map_zsmul, sub_eq_zero, hq.eq_iff]
      refine fun i => (hm.mul_right (v i)).trans (dvd_of_eq ?_)
      fin_cases i <;> simp [e₁, e₂, e₃, sub_mul]
  have hm := Ideal.mem_span_singleton.1 (appr_spec n (M 0 0))
  have l : ((M 0 0).appr n : ℤ) < ℓ ^ n := mod_cast appr_lt _ n
  generalize (M 0 0).appr n = m at hm l
  have b₁ := big m (by simpa)
  have b₂ := big (m - ℓ ^ n) (by simpa [← sub_add] using hm)
  generalize (ℓ : ℤ) ^ n = N at b₁ b₂ l hn
  have : N ^ 2 ≤ m * (N - m) + b := le_of_mul_le_mul_left (a := N)
    (by linarith [mul_le_mul_of_nonneg_left b₁ (sub_pos.2 l).le, mul_le_mul_of_nonneg_left b₂ m.cast_nonneg]) (by omega)
  linarith [sq_nonneg (2 * m - N), Int.le_self_sq N, sq_nonneg a]

end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/Kernel.lean
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Filter Matrix PadicInt Motives.Example

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {u v : k[X]}

theorem encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := fun e => W.isUnit_Δ.ne_zero <| by
    have h₀ : W.b₆ = 0 := by simpa [Ψ₂Sq] using congrArg (coeff · 0) e
    have h₂ : W.b₂ = 0 := by simpa [Ψ₂Sq, -map_mul] using congrArg (coeff · 2) e
    have h₃ : (4 : k) = 0 := by simpa using congrArg (coeff · 3) e
    rw [Δ, h₀, h₂]
    linear_combination -2 * W.b₄ ^ 3 * h₃
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])

theorem encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (encard_ker h hd).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem card_ker (h : IsRep φ u v) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((encard_ker h hu).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable {a b : ℤ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.Point}

theorem le_of_kills (h : HasDeg φ b) (hb : 0 < b) (hq : Embeds q) {n} (e : ∀ v, φ (q n v) = 0) :
    ((ℓ : ℤ) ^ n) ^ 2 ≤ b := by
  lift b to ℕ using hb.le
  let f (z : Fin 2 → ZMod (ℓ ^ n)) := q n fun i => ((z i).val : ℕ)
  have : f.Injective := fun z w e => funext fun i => by
    simpa only [pow_dvd_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hq.eq_iff.1 e i
  have := (Set.encard_le_encard_of_injOn (s := .univ) (f := f) (t := {P | φ P = 0}) (fun z _ => e _) this.injOn).trans (encard_le h (mod_cast hb))
  simp at this
  exact_mod_cast this

theorem trace_det (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (hq : Embeds q)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : ∀ n v, φ (q n v) = q n (M *ᵥ v)) : M.trace = a ∧ M.det = b := by
  obtain ⟨j, j0, hj⟩ := hφ.quadratic h
  have e : j • (M * M - a • M + b • 1) = 0 := mulVec_injective <| funext fun v => hq.ext fun n => by
    simpa only [smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, map_add, map_sub, map_zero, ← hM,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun hj (q n v)
  replace e (i j) := congrFun₂ ((smul_eq_zero_iff_right j0).1 e) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at e
  simp [Matrix.mul_apply] at e
  rw [trace_fin_two, det_fin_two]
  by_contra H
  obtain ⟨e₁, e₂, e₃⟩ : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
    have : M 0 0 + M 1 1 - a ≠ 0 := by clear * - e H; grind
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ this <;> clear * - e <;> grind
  have lt := (hφ.sq_le h).lt_of_ne fun d => H <| by
    replace d : (a : ℤ_[ℓ]) ^ 2 = 4 * b := mod_cast d
    have : 2 * M 0 0 - a = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination 4 * e.1.1 + d - 4 * M 1 0 * e₁)
    clear * - this e e₁ e₃
    grind
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * b) (mod_cast hℓ.out.one_lt : (1 : ℤ) < ℓ)
  have big (m : ℤ) (hm : (ℓ : ℤ_[ℓ]) ^ n ∣ M 0 0 - m) := le_of_kills (hφ.affine h 1 m) (n := n) (by nlinarith [sq_nonneg (2 * m - a)]) hq
    fun v => by
      change (1 : ℤ) • φ (q n v) - m • q n v = 0
      rw [one_smul, hM, ← map_zsmul, sub_eq_zero, hq.eq_iff]
      refine fun i => (hm.mul_right (v i)).trans (dvd_of_eq ?_)
      fin_cases i <;> simp [e₁, e₂, e₃, sub_mul]
  have hm := Ideal.mem_span_singleton.1 (appr_spec n (M 0 0))
  have l : ((M 0 0).appr n : ℤ) < ℓ ^ n := mod_cast appr_lt _ n
  generalize (M 0 0).appr n = m at hm l
  have b₁ := big m (by simpa)
  have b₂ := big (m - ℓ ^ n) (by simpa [← sub_add] using hm)
  generalize (ℓ : ℤ) ^ n = N at b₁ b₂ l hn
  have : N ^ 2 ≤ m * (N - m) + b := le_of_mul_le_mul_left (a := N)
    (by linarith [mul_le_mul_of_nonneg_left b₁ (sub_pos.2 l).le, mul_le_mul_of_nonneg_left b₂ m.cast_nonneg]) (by omega)
  linarith [sq_nonneg (2 * m - N), Int.le_self_sq N, sq_nonneg a]

end GaussianFoundations.SlidingFunctions.Elliptic
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Hasse.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k] [DecidableEq k]

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B e u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (he : e = (2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃))
include h₁ h₂ hA hB he

omit [DecidableEq k] in
theorem difference_det : (B + e) * (B - e) = 2 * A * (2 * (x₁ - x₂) ^ 2) := by
  rw [← sq_sub_sq, he, mul_pow, ← den_duplication_eq h₁.1, ← den_duplication_eq h₂.1, hA, hB]
  linear_combination (x₁ - x₂) ^ 2 * W.b_relation

theorem difference_law (h2 : (2 : k) ≠ 0) (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (2 * (x₁ - x₂) ^ 2) = v * (B + e)) (e₂ : u * (B - e) = v * (2 * A)) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := den_duplication_eq h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      subst hA hB he
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ (mul_ne_zero h2 g)
      · linear_combination v * g₁ - e₁
      · linear_combination u * g₁ - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    rw [hA, hB, he, negY] at e₂
    exact mul_left_cancel₀ h2 (by linear_combination e₂ + u * g₁)
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  rw [hB, he, b₂, b₄, b₆] at e₁
  exact mul_left_cancel₀ h2 (by linear_combination e₁ - 2 * v * (equation_iff ..).1 h₁.1 - 2 * v * (equation_iff ..).1 h₂.1)

end Law

variable {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F] [Algebra R k] [Algebra F k]
  [IsScalarTower R F k]

variable (k) in
def frob : Module.End ℤ (W⁄k).Point := (Point.map (W' := W) (FiniteField.frobeniusAlgHom F k)).toIntLinearMap

theorem frob_some {x y : k} (h) : ∃ h', frob k W F (.some x y h) = .some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := ⟨_, rfl⟩

theorem hasDeg_frob : HasDeg (frob k W F) (Fintype.card F) := by
  refine ⟨X ^ Fintype.card F, 1, ⟨by simp [Fintype.card_pos], fun h => ⟨1, ?_⟩⟩, by simp⟩
  obtain ⟨h', e⟩ := frob_some W F h
  simp [e]

omit [DecidableEq k] in
theorem mem_range_of_pow_card {x : k} (h : x ^ Fintype.card F = x) : x ∈ Set.range (algebraMap F k) := by
  have : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
    rfl
  exact this.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card) (by simp [h])

theorem card_fixed : Nat.card {P | (frob k W F - 1) P = 0} = Nat.card (W⁄F).Point := by
  classical
  rw [← Nat.card_range_of_injective (Point.map_injective (W' := W) (Algebra.ofId F k))]
  congr 2
  ext P
  refine sub_eq_zero.trans ⟨fun e => ?_, fun ⟨Q, e⟩ => e ▸ Point.map_baseChange _ Q⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  obtain ⟨x, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).1
  obtain ⟨y, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).2
  exact ⟨.some x y ((W.baseChange_nonsingular (Algebra.ofId F k).injective x y).1 h), rfl⟩

theorem hasDeg_frob_sub [IsAlgClosed k] [(W⁄k).IsElliptic] (hq : Odd (Fintype.card F)) :
    HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  obtain ⟨m, hm⟩ := hq
  have hm0 : 0 < m := by have := Fintype.one_lt_card (α := F); omega
  have h2 : (2 : k) ≠ 0 := fun e => by
    have := congrArg (algebraMap F k) (FiniteField.cast_card_eq_zero F)
    rw [map_natCast, hm] at this
    simp [e] at this
  let E := W⁄k
  let Q : k[X] := X ^ (2 * m + 1)
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let e := E.Ψ₂Sq ^ (m + 1)
  have he {x y} (h : E.Nonsingular x y) :
      e.eval x = (2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃) * (2 * y + E.a₁ * x + E.a₃) := by
    have h₁ : E.Ψ₂Sq.eval x = (2 * y + E.a₁ * x + E.a₃) ^ 2 := by simpa [Ψ₂Sq] using den_duplication_eq h.1
    let f := (FiniteField.frobeniusAlgHom F k).restrictScalars R
    have h₂ : f (2 * y + algebraMap R k W.a₁ * x + algebraMap R k W.a₃) = 2 * f y + algebraMap R k W.a₁ * f x + algebraMap R k W.a₃ := by
      simp only [map_add, map_mul, map_ofNat, f.commutes]
    change (2 * y + E.a₁ * x + E.a₃) ^ Fintype.card F = 2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃ at h₂
    rw [← h₂, eval_pow, h₁, hm, ← pow_mul, ← pow_succ]
    rfl
  have dN : (B + e).natDegree = 4 * m + 3 := by
    have de : e.natDegree ≤ (m + 1) * 3 := natDegree_pow_le_of_le _ E.natDegree_Ψ₂Sq_le
    have dB : (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆).natDegree ≤ 4 * m + 2 := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_C_mul_X_pow (4 * m + 3) _ h2
    rw [show B + e = C 2 * X ^ (4 * m + 3) + (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆ + e) by
      unfold B Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : (C 2 * (Q - X) ^ 2).natDegree = 4 * m + 2 := by
    rw [natDegree_C_mul h2, natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)]; ring
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd (B + e) (C 2 * (Q - X) ^ 2)
  generalize gcd (B + e) (C 2 * (Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - e) = v * (2 * A) := by
    suffices (B + e) * (B - e) = 2 * A * (C 2 * (Q - X) ^ 2) from mul_left_cancel₀ w0 (by rw [hu, hv] at this; linear_combination this)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q, hm] using difference_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (C 2 * (Q - X) ^ 2) = v * (B + e) := by rw [hu, hv]; ring
    exact difference_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h) h2
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q, hm] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← H.card_ker h2 (by simp [hd]), card_fixed]⟩

end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/Hasse.lean
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Motives.Example

variable {k : Type*} [Field k]

theorem exists_powerSum (W : Affine k) (n : ℕ) :
    ∃ s : k[X], 2 * s.natDegree ≤ 3 * n ∧ ∀ {x y}, W.Equation x y → s.eval x = y ^ n + W.negY x y ^ n := by
  obtain ⟨h, dh, eh⟩ : ∃ h : k[X], h.natDegree ≤ 1 ∧ ∀ x, h.eval x = -W.a₁ * x - W.a₃ := ⟨C (-W.a₁) * X - C W.a₃, by compute_degree, by simp⟩
  obtain ⟨g, dg, eg⟩ : ∃ g : k[X], g.natDegree ≤ 3 ∧ ∀ x, g.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    ⟨X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆, by compute_degree, by simp⟩
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, fun _ => by norm_num⟩
  | one => exact ⟨h, by omega, fun _ => by rw [eh, negY]; ring⟩
  | more n hs ht =>
    obtain ⟨s, ds, es⟩ := hs
    obtain ⟨t, dt, et⟩ := ht
    refine ⟨h * t + g * s, ?_, fun {x y} e => ?_⟩
    · have := natDegree_add_le_of_le (natDegree_mul_le (p := h) (q := t)) (natDegree_mul_le (p := g) (q := s))
      omega
    have : -W.a₁ * x - W.a₃ = y + W.negY x y := by rw [negY]; ring
    rw [eval_add, eval_mul, eval_mul, es e, et e, eh, eg, this, ← (equation_iff ..).1 e,
      show y ^ 2 + W.a₁ * x * y + W.a₃ * y = -(y * W.negY x y) by rw [negY]; ring]
    ring

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B G u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (hG : G = (x₁ + x₂ + 2 * W.a₂) * (x₁ * x₂) + W.a₄ * (x₁ + x₂) + 2 * W.a₆ + (y₁ * y₂ + W.negY x₁ y₁ * W.negY x₂ y₂))
include h₁ h₂ hA hB hG

theorem sub_det : G * (B - G) = A * (x₁ - x₂) ^ 2 := by
  have e₁ := (equation_iff ..).1 h₁.1
  have e₂ := (equation_iff ..).1 h₂.1
  subst hA hB hG
  simp only [negY, b₂, b₄, b₆, b₈]
  linear_combination -(2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 * e₁ -
    ((W.a₁ * x₁ + W.a₃) ^ 2 + 4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) * e₂

theorem sub_law [DecidableEq k] (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (x₁ - x₂) ^ 2 = v * G) (e₂ : u * (B - G) = v * A) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := (equation_iff ..).1 h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      obtain rfl : G = B := by rw [hG, hB, negY, b₂, b₄, b₆]; linear_combination 2 * g₁
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ g
      · linear_combination -v * hB - e₁
      · linear_combination -v * hA - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    obtain rfl : G = 0 := by simp only [hG, negY]; linear_combination -2 * g₁
    linear_combination e₂ - u * hB + v * hA
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  simp only [hG, negY] at e₁
  linear_combination e₁ - v * g₁ - v * (equation_iff ..).1 h₂.1

end Law

theorem degree_frob_sub [DecidableEq k] [IsAlgClosed k] {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F]
    [Algebra R k] [Algebra F k] [IsScalarTower R F k] [(W⁄k).IsElliptic] : HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let E := W⁄k
  obtain ⟨s, ds, es⟩ := exists_powerSum E (q + 1)
  let Q : k[X] := X ^ q
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let G := (Q + X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s
  have hG {x y} (h : E.Nonsingular x y) : G.eval x =
      (x ^ q + x + 2 * E.a₂) * (x ^ q * x) + E.a₄ * (x ^ q + x) + 2 * E.a₆ + (y ^ q * y + E.negY (x ^ q) (y ^ q) * E.negY x y) := by
    have : E.negY (x ^ q) (y ^ q) = E.negY x y ^ q := W.baseChange_negY (FiniteField.frobeniusAlgHom F k) x y
    simp only [G, Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, es h.1, this, pow_succ]
  have dN : G.natDegree = 2 * q + 1 := by
    have dB : ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆)).natDegree ≤ 2 * q := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_X_pow (R := k) (2 * q + 1)
    rw [show G = X ^ (2 * q + 1) + ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s) by
      unfold G Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : ((Q - X) ^ 2).natDegree = 2 * q := by rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq]
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd G ((Q - X) ^ 2)
  generalize gcd G ((Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - G) = v * A := by
    suffices G * (B - G) = A * (Q - X) ^ 2 from mul_left_cancel₀ w0 (by linear_combination this + A * hv - (B - G) * hu)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q] using sub_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (Q - X) ^ 2 = v * G := by rw [hu, hv]; ring
    exact sub_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← card_ker H (by simp [hd]), card_fixed]⟩

theorem hasse {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  let k := AlgebraicClosure F
  have : (W.toAffine⁄k).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  refine ((hasDeg_frob (k := k) W.toAffine F).congr rfl (by simp)).sq_le ((degree_frob_sub W.toAffine F).congr rfl ?_)
  change (Nat.card W.toAffine.Point : ℤ) = _
  ring

end GaussianFoundations.SlidingFunctions.Elliptic
end

-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean
/-
Copyright (c) 2025 Bryan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Wang
-/
namespace WeierstrassCurve
section UIntegral

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] {W W' : WeierstrassCurve K} [IsIntegral R W] [IsIntegral R W']
  {CK : VariableChange K} (hCK : CK • W = W') {u : Rˣ} (hu : algebraMap R K u = CK.u)

include hCK hu

lemma r_integral_of_u_integral : ∃ r : R, algebraMap R K r = CK.r := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - C (integralModel R W).b₄ * X ^ 2 -
    C (u ^ 6 * (integralModel R W').b₆ + 2 * (integralModel R W).b₆) * X -
    C ((integralModel R W).b₈ - u ^ 8 * (integralModel R W').b₈), by monicity!, ?_⟩
  simp [map_ofNat, hu, ← hCK, integralModel_b₄_eq, integralModel_b₆_eq,
    integralModel_b₈_eq, variableChange_b₆, variableChange_b₈]
  ring1

lemma s_integral_of_u_integral : ∃ s : R, algebraMap R K s = CK.s := by
  rcases r_integral_of_u_integral hCK hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 + C (integralModel R W).a₁ * X +
    C (u ^ 2 * (integralModel R W').a₂ - (integralModel R W).a₂ - 3 * r), by monicity!, ?_⟩
  simp [map_ofNat, hu, hr, ← hCK, integralModel_a₁_eq, integralModel_a₂_eq,
    variableChange_a₂]
  ring1

lemma t_integral_of_u_integral : ∃ t : R, algebraMap R K t = CK.t := by
  rcases r_integral_of_u_integral hCK hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 +
    C ((integralModel R W).a₃ + r * (integralModel R W).a₁) * X +
    C (u ^ 6 * (integralModel R W').a₆ - (integralModel R W).a₆ - r * (integralModel R W).a₄
      - r ^ 2 * (integralModel R W).a₂ - r ^ 3), by monicity!, ?_⟩
  simp [hu, hr, ← hCK, integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₃_eq,
    integralModel_a₄_eq, integralModel_a₆_eq, variableChange_a₆]
  ring1

/-- A variable change over the fraction field between integral Weierstrass equations descends to the
base ring if its `u` coefficient descends to a unit of the base ring. -/
theorem variableChange_integral_of_u_integral : ∃ CR : VariableChange R, CR.baseChange K = CK := by
  rcases r_integral_of_u_integral hCK hu, s_integral_of_u_integral hCK hu,
    t_integral_of_u_integral hCK hu with ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
  exact ⟨⟨u, r, s, t⟩, by ext <;> simpa⟩

end UIntegral
end WeierstrassCurve

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/GoodReduction.lean
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain HeightOneSpectrum WeierstrassCurve Polynomial IsLocalRing Filter EllipticCurves
open Motives.Series (count card_point count_map count_smul)

theorem local_model {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {E : WeierstrassCurve K} {V : WeierstrassCurve R} {c : VariableChange K} (v : V.map (algebraMap R K) = c • E) (unit : IsUnit V.Δ) :
    (E.minimal R).HasGoodReduction R ∧ count ((E.minimal R).reduction R) = count (V.map (residue R)) := by
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  exact ⟨⟨one'⟩, by rw [reduction, model, ← map_variableChange, count_smul]⟩

theorem count_equiv {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve A) (e : A ≃+* B) : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)} {W : WeierstrassCurve (𝓞 K)}

theorem isUnit_iff {x : 𝓞 K} : IsUnit (algebraMap _ (𝔭.adicCompletionIntegers K) x) ↔ x ∉ 𝔭.asIdeal := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem]

theorem isOpen_units : IsOpen {x : 𝔭.adicCompletion K | Valued.v x = 1} :=
  isOpen_iff_mem_nhds.2 fun x (h : _ = _) => by simpa only [h] using Valued.locally_const (x := x) (by simp [h])

variable (𝔭) in
theorem exists_residue : ∃ e : 𝓞 K ⧸ 𝔭.asIdeal ≃+* ResidueField (𝔭.adicCompletionIntegers K),
    e.toRingHom.comp (Ideal.Quotient.mk _) = (residue _).comp (algebraMap _ _) := by
  let f := (residue (𝔭.adicCompletionIntegers K)).comp (algebraMap (𝓞 K) _)
  have ker (x) : f x = 0 ↔ x ∈ 𝔭.asIdeal := not_iff_not.1 ((residue_ne_zero_iff_isUnit _).trans isUnit_iff)
  refine ⟨.ofBijective (Ideal.Quotient.lift _ f fun x => (ker x).2) ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun x => (ker x).1, fun y => ?_⟩, rfl⟩
  obtain ⟨y, rfl⟩ := residue_surjective y
  have o : IsOpen {x : 𝔭.adicCompletion K | Valued.v x < 1} := by simpa using Valued.isOpen_ball (𝔭.adicCompletion K) 1
  obtain ⟨x, hx : Valued.v ((x : 𝔭.adicCompletion K) - y) < 1⟩ := (𝔭.denseRange_algebraMap K).exists_mem_open
    (o.preimage (continuous_sub_right y.1)) ⟨y, by simp⟩
  obtain ⟨a, ha⟩ := 𝔭.exists_valuation_sub_lt_of_integer (x := x) (by simpa using Valued.v.map_add_le hx.le y.2) 1
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 fun u => (adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u).not_lt ?_⟩
  rw [← valuedAdicCompletion_eq_valuation'] at ha
  refine lt_of_eq_of_lt (congrArg _ ?_) (Valued.v.map_add_lt ha hx)
  change algebraMap K (𝔭.adicCompletion K) a - y = algebraMap K _ (a - x) + (algebraMap K _ x - y)
  rw [map_sub, sub_add_sub_cancel]

variable (𝔭) in
theorem card_residue : Nat.card (ResidueField (𝔭.adicCompletionIntegers K)) = 𝔭.asIdeal.absNorm :=
  (Nat.card_congr (exists_residue 𝔭).choose.toEquiv).symm

variable (𝔭) in
theorem one_lt_norm : 1 < 𝔭.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem finite_norm_le (x : ℕ) : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.absNorm ≤ x}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le x).preimage (f := asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext

local instance instFiniteResidueFieldSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : Finite (ResidueField (𝔭.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (card_residue 𝔭 ▸ (one_lt_norm 𝔭).ne_bot)

theorem of_model (h : IsModel E 𝔭 W) : IsGood E 𝔭 ∧ trace E 𝔭 = 𝔭.asIdeal.absNorm - count (W.map (Ideal.Quotient.mk 𝔭.asIdeal)) := by
  obtain ⟨d, c, h⟩ := h
  obtain ⟨g, n⟩ := local_model (V := W.map (algebraMap _ (𝔭.adicCompletionIntegers K))) (E := E⁄(𝔭.adicCompletion K)) (c := c.map (algebraMap _ _))
    (by rw [WeierstrassCurve.baseChange, map_variableChange, ← h]; rfl) (by rwa [map_Δ, isUnit_iff])
  obtain ⟨e, he⟩ := exists_residue 𝔭
  refine ⟨g, ?_⟩
  rw [trace, card_point _ ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero, n, ← count_equiv _ e, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map, he]
  simp

theorem exists_scale (d : 𝓞 K) (d0 : d ≠ 0) (h : ∀ i, ∃ n : 𝓞 K, ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆] i * d = n) :
    ∃ W : WeierstrassCurve (𝓞 K), (W.Δ : K) = d ^ 12 * E.Δ ∧ ∃ c : VariableChange K, W⁄K = c • E := by
  choose a ha using h
  let W : WeierstrassCurve (𝓞 K) := ⟨a 0, d * a 1, d ^ 2 * a 2, d ^ 3 * a 3, d ^ 5 * a 4⟩
  let c : VariableChange K := ⟨(Units.mk0 (d : K) (by simpa))⁻¹, 0, 0, 0⟩
  have e : W⁄K = c • E := by ext <;> simp [W, c, WeierstrassCurve.baseChange, variableChange_def, ← ha] <;> ring
  exact ⟨W, by simpa [WeierstrassCurve.baseChange, c, variableChange_Δ] using congrArg Δ e, c, e⟩

theorem exists_near {K L : Type*} [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L] {j : K →+* L} (dense : DenseRange j) {O U : Set L}
    (o : IsOpen O) (u : IsOpen U) (u0 : 0 ∉ U) {E : WeierstrassCurve K} {V} {c : VariableChange L} (e : c • E.map j = V)
    (hO : ∀ i, ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] i ∈ O) (hU : V.Δ ∈ U) :
    ∃ c : VariableChange K, (∀ i, j (![(c • E).a₁, (c • E).a₂, (c • E).a₃, (c • E).a₄, (c • E).a₆] i) ∈ O) ∧ j (c • E).Δ ∈ U := by
  let F (p : Fin 4 → L) := let V := VariableChange.mk 1 (p 1) (p 2) (p 3) • E.map j
    ![p 0 * V.a₁, p 0 ^ 2 * V.a₂, p 0 ^ 3 * V.a₃, p 0 ^ 4 * V.a₄, p 0 ^ 6 * V.a₆]
  have hF (c : VariableChange L) {V} (e : c • E.map j = V) : F ![c.u⁻¹, c.r, c.s, c.t] = ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] := by
    simp [F, ← e, variableChange_def]
  have cF : Continuous F := by simp only [F, variableChange_def]; fun_prop
  obtain ⟨p, hi, hd : j (p 0) ^ 12 * j E.Δ ∈ U⟩ := (DenseRange.piMap fun _ : Fin 4 => dense).exists_mem_open
    (((isOpen_set_pi Set.finite_univ fun _ _ => o).preimage cF).inter (u.preimage (f := fun p => p 0 ^ 12 * j E.Δ) (by fun_prop)))
    ⟨![c.u⁻¹, c.r, c.s, c.t], fun i _ => hF c e ▸ hO i, by simpa [← e, variableChange_Δ] using hU⟩
  let c : VariableChange K := ⟨(Units.mk0 (p 0) fun e => by simp [e, u0] at hd)⁻¹, p 1, p 2, p 3⟩
  refine ⟨c, fun i => ?_, by simpa [c, variableChange_Δ] using hd⟩
  have e := hF (c.map j) (map_variableChange ..)
  rw [show ![_, _, _, _] = Pi.map (fun _ => j) p by ext1 i; fin_cases i <;> simp [c]] at e
  have := hi i trivial
  rw [e] at this
  fin_cases i <;> exact this

theorem exists_model (g : IsGood E 𝔭) : ∃ W, IsModel E 𝔭 W := by
  have u := ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero
  rw [reduction, map_Δ, residue_ne_zero_iff_isUnit, adicCompletionIntegers.isUnit_iff_valued_eq_one] at u
  obtain ⟨c, hi, hd⟩ := exists_near (𝔭.denseRange_algebraMap K) (Valued.isOpen_valuationSubring _) isOpen_units (by simp) (E := E)
    (baseChange_integralModel_eq (𝔭.adicCompletionIntegers K) (minimalAt E 𝔭)).symm (fun i => by fin_cases i <;> exact Subtype.prop _)
    (by rw [WeierstrassCurve.baseChange, map_Δ]; exact u)
  have val (x : K) : Valued.v (algebraMap K (𝔭.adicCompletion K) x) = 𝔭.valuation K x := valuedAdicCompletion_eq_valuation' ..
  have int (i) := (val _).ge.trans (hi i)
  replace hd := (val _).symm.trans hd
  choose n d h using fun i => 𝔭.exists_primeCompl_mul_eq_of_integer _ (int i)
  obtain ⟨W, Δ, c', e⟩ := exists_scale (E := c • E) (∏ i, d i).1 (fun e => (∏ i, d i).2 (e ▸ zero_mem _)) fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨n i * m, by rw [hm]; push_cast; rw [← mul_assoc, h]⟩
  refine ⟨W, (𝔭.valuation_eq_one_iff_notMem (K := K)).1 ?_, c' * c, by rw [e, mul_smul]⟩
  rw [show algebraMap _ K W.Δ = _ from Δ, map_mul, map_pow, 𝔭.valuation_eq_one_iff_notMem.2 (∏ i, d i).2, hd]
  simp

variable (E) in
theorem eventually_good [E.IsElliptic] : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭 := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  obtain ⟨W, Δ, h⟩ := exists_scale (E := E) d (by simp) fun i => (hd i).imp fun n e => by rw [mul_comm]; exact e.symm
  have : W.Δ ≠ 0 := fun e => by simp [e, E.isUnit_Δ.ne_zero] at Δ
  filter_upwards [(Ideal.finite_factors (I := .span {W.Δ}) (by simpa)).eventually_cofinite_notMem] with 𝔭 n
  exact (of_model ⟨fun m => n (Ideal.dvd_span_singleton.2 m), h⟩).1

theorem trace_sq_le (g : IsGood E 𝔭) : trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm := by
  have := (hasGoodReduction_iff_isElliptic_reduction _).1 g
  rw [trace, ← card_residue]
  exact hasse _

end GaussianFoundations.SlidingFunctions.Elliptic
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/GoodReduction.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open WeierstrassCurve Affine

variable {R K k : Type*} [CommRing R] [Field K] [Field k]

def IsSlope (W : Affine R) (x₁ y₁ x₂ y₂ L : R) : Prop := L * (x₁ - x₂) = y₁ - y₂ ∧
  L * (y₁ - W.negY x₂ y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁

theorem isSlope_iff [DecidableEq K] {W : Affine K} {x₁ y₁ x₂ y₂ L : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) :
    IsSlope W x₁ y₁ x₂ y₂ L ↔ ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) ∧ W.slope x₁ x₂ y₁ y₂ = L := by
  obtain rfl | hx := eq_or_ne x₁ x₂
  · by_cases hy : y₁ = W.negY x₁ y₂
    · have := ((nonsingular_iff ..).1 h₁).2
      unfold IsSlope negY at *
      grind
    obtain rfl := Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.2 hy), IsSlope]
    grind
  rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx)]
  refine ⟨fun h => ⟨by tauto, h.1.symm⟩, fun h => ⟨h.2.symm, mul_left_cancel₀ (sub_ne_zero.2 hx) ?_⟩⟩
  rw [negY]
  linear_combination (equation_iff ..).1 h₁.1 - (equation_iff ..).1 h₂.1 - (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * h.2

structure IsPlace (i : R →+* K) (f : R →+* k) : Prop where
  injective : Function.Injective i
  total (x) : x ∉ Set.range i → ∃ a, x * i a = 1 ∧ f a = 0

variable {i : R →+* K} {f : R →+* k} {W : Affine R}

variable (i f) in
inductive Reduces {E : Affine K} {E' : Affine k} : E.Point → E'.Point → Prop
  | zero : Reduces 0 0
  | far {x y} (h) : x ∉ Set.range i → Reduces (.some x y h) 0
  | near (x y h h') : Reduces (.some (i x) (i y) h) (.some (f x) (f y) h')

namespace IsPlace
variable (H : IsPlace i f)
include H

theorem of_linear {x : K} {a b : R} (h : x * i a = i b) (ha : f a ≠ 0) : x ∈ Set.range i := by
  by_contra hx
  obtain ⟨c, hc, hf⟩ := H.total x hx
  have : a = b * c := H.injective (by rw [map_mul]; grind)
  simp [this, hf] at ha

theorem of_quadratic {x : K} (a b : R) (h : x ^ 2 + i a * x = i b) : x ∈ Set.range i := by
  by_contra hx
  obtain ⟨c, hc, hf⟩ := H.total x hx
  exact hx (H.of_linear (a := 1) (b := b * c - a) (by simp; grind) (by simp))

theorem unique {E : Affine K} {E' : Affine k} {P Q : E.Point} {A B : E'.Point} (h : Reduces i f P A) (h' : Reduces i f Q B) (e : P = Q) :
    A = B := by
  cases h <;> cases h' <;> simp_all [Point.zero_def, H.injective.eq_iff]

variable [(W.map f).IsElliptic]

omit H in
theorem _root_.GaussianFoundations.Motives.Example.Reduces.of_eq {E : Affine K} {E' : Affine k} {X Y X' Y' h h'} (x y : R) (e₁ : X = i x) (e₂ : Y = i y)
    (e₃ : X' = f x) (e₄ : Y' = f y) : Reduces i f (.some X Y h : E.Point) (.some X' Y' h' : E'.Point) := by
  subst e₁ e₂ e₃ e₄; exact .near ..

theorem exists_reduces (P : (W.map i).Point) : ∃ A : (W.map f).Point, Reduces i f P A := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, .zero⟩
  by_cases hx : x ∈ Set.range i
  swap; exact ⟨0, .far h hx⟩
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := H.of_quadratic (x := y) (W.a₁ * x + W.a₃) (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (by
    have := (equation_iff ..).1 h.1
    simp at this ⊢
    linear_combination this)
  exact ⟨_, .near x y h (equation_iff_nonsingular.1 (((W.map_equation H.injective x y).1 h.1).map f))⟩

variable [DecidableEq K] [DecidableEq k]
omit [(W.map f).IsElliptic]

theorem add_near {P Q : (W.map i).Point} {A B : (W.map f).Point} (hP : Reduces i f P A) (hQ : Reduces i f Q B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Reduces i f (P + Q) (A + B) := by
  rcases hP with _ | _ | ⟨x₁, y₁, h₁, g₁⟩ <;> try exact (hA rfl).elim
  rcases hQ with _ | _ | ⟨x₂, y₂, h₂, g₂⟩ <;> try exact (hB rfl).elim
  by_cases hxy : i x₁ = i x₂ ∧ i y₁ = (W.map i).negY (i x₂) (i y₂)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    simp only [map_negY, H.injective.eq_iff] at hxy
    rw [Point.add_of_Y_eq (congrArg f hxy.1) (by rw [map_negY, hxy.2])]
    exact .zero
  have hs := (isSlope_iff h₁ h₂).2 ⟨hxy, rfl⟩
  rw [Point.add_some hxy]
  by_cases hL : (W.map i).slope (i x₁) (i x₂) (i y₁) (i y₂) ∈ Set.range i
  · obtain ⟨L, hL⟩ := hL
    rw [← hL] at hs
    have : IsSlope W x₁ y₁ x₂ y₂ L := ⟨H.injective (by simpa using hs.1), H.injective (by simpa using hs.2)⟩
    obtain ⟨gxy, gL⟩ := (isSlope_iff (L := f L) g₁ g₂).1 ⟨by simpa using congrArg f this.1, by simpa using congrArg f this.2⟩
    rw [Point.add_some gxy]
    exact .of_eq (W.addX x₁ x₂ L) (W.addY x₁ x₂ y₁ L) (by rw [← hL, map_addX]) (by rw [← hL, map_addY]) (by rw [gL, map_addX])
      (by rw [gL, map_addY])
  rw [Point.add_of_Y_eq (h₁ := g₁)]
  · exact .far _ fun ⟨x, hx⟩ => hL (H.of_quadratic W.a₁ (x + W.a₂ + x₁ + x₂) (by simp [hx]; ring))
  · by_contra h
    exact hL (H.of_linear (a := x₁ - x₂) (b := y₁ - y₂) (by simpa using hs.1) (by simpa [sub_eq_zero]))
  · by_contra h
    exact hL (H.of_linear (a := y₁ - W.negY x₂ y₂) (b := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁)
      (by simpa using hs.2) (by rwa [map_sub, ← map_negY, sub_ne_zero]))

omit [DecidableEq k] in
theorem add_far {x₁ y₁ x₂ y₂ y : K} {x : R} (h₁ h₂ h) (e : (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.map i).Point) = .some (i x) y h)
    (n₁ : x₁ ∉ Set.range i) (n₂ : x₂ ∉ Set.range i) : False := by
  obtain ⟨t, -, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (.some x₁ y₁ h₁) (.some x₂ y₂ h₂)
  rw [Point.addSubMap_sym2x_some_some, e, Point.sym2x_eq] at ht
  generalize (Point.some x₁ y₁ h₁ - .some x₂ y₂ h₂).xRep = r at ht
  simp at ht
  obtain ⟨a, ha, fa⟩ := H.total _ n₁
  obtain ⟨b, hb, fb⟩ := H.total _ n₂
  have e : (x₁ * x₂) ^ 2 - i W.b₄ * (x₁ * x₂) - i W.b₆ * (x₁ + x₂) - i W.b₈ + (x₁ - x₂) ^ 2 * i x ^ 2 =
      (2 * (x₁ + x₂) * (x₁ * x₂) + i W.b₂ * (x₁ * x₂) + i W.b₄ * (x₁ + x₂) + i W.b₆) * i x := by
    linear_combination i x * ht.2.1 - ht.1 - i x ^ 2 * ht.2.2
  have : 1 - (W.b₄ + W.b₆ * (a + b) + W.b₈ * (a * b)) * (a * b) + (a - b) ^ 2 * x ^ 2 =
      (2 * (a + b) + (W.b₂ + W.b₄ * (a + b) + W.b₆ * (a * b)) * (a * b)) * x := H.injective <| by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    have := right_ne_zero_of_mul_eq_one ha
    have := right_ne_zero_of_mul_eq_one hb
    rw [eq_inv_of_mul_eq_one_left ha, eq_inv_of_mul_eq_one_left hb] at e
    linear_combination (norm := (field_simp; ring)) (i a * i b) ^ 2 * e
  simpa [fa, fb] using congrArg f this

theorem exists_hom (W : Affine R) {E : Affine K} {E' : Affine k} [E'.IsElliptic] (e : W.map i = E) (e' : W.map f = E') :
    ∃ r : E.Point →+ E'.Point, ∀ P, Reduces i f P (r P) := by
  subst e e'
  choose r hr using H.exists_reduces (W := W)
  have eq {P A} (h : Reduces i f P A) : r P = A := H.unique (hr P) h rfl
  have neg (P) : r (-P) = -r P := eq <| by
    have := hr P
    generalize r P = A at this
    cases this with
    | zero => exact .zero
    | far h n => exact .far _ n
    | near x y => exact .of_eq x (W.negY x y) rfl (map_negY ..) rfl (map_negY ..)
  have near {P Q} (hP : r P ≠ 0) (hQ : r Q ≠ 0) : r (P + Q) = r P + r Q := eq (H.add_near (hr P) (hr Q) hP hQ)
  have zero {x y h} : r (.some x y h) = 0 ↔ x ∉ Set.range i := by
    refine ⟨fun e => ?_, fun n => eq (.far h n)⟩
    have := hr (.some x y h)
    rw [e] at this
    cases this
    assumption
  have far {P Q} (hP : r P = 0) (hQ : r Q = 0) : r (P + Q) = 0 := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rwa [← Point.zero_def, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · exact hP
    generalize e : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = S
    rcases S with _ | ⟨x, y, h⟩
    · exact eq .zero
    exact zero.2 (by rintro ⟨x, rfl⟩; exact H.add_far _ _ _ e (zero.1 hP) (zero.1 hQ))
  have mixed {P Q} (hP : r P = 0) (hQ : r Q ≠ 0) : r (P + Q) = r Q := by
    have h : r (P + Q) ≠ 0 := fun e => hQ (by simpa using far (P := -P) (by simp [neg, hP]) e)
    have := near (Q := -Q) h (by simpa [neg])
    rwa [add_neg_cancel_right, hP, neg, eq_comm, add_neg_eq_zero] at this
  refine ⟨.mk' r fun P Q => ?_, hr⟩
  by_cases hP : r P = 0 <;> by_cases hQ : r Q = 0
  · rw [far hP hQ, hP, hQ, add_zero]
  · rw [mixed hP hQ, hP, zero_add]
  · rw [add_comm P, mixed hQ hP, hQ, add_zero]
  · exact near hP hQ

end IsPlace
end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Arithmetic/GaloisFrobenius.lean
noncomputable section
namespace GaussianFoundations.Motives
open NumberField Filter Function Topology
open scoped Pointwise
variable {p : ℕ} {σ τ : GalQ}

instance qbar_alg : Algebra.IsAlgebraic ℚ Qbar := by
  convert AlgebraicClosure.isAlgebraic ℚ using 1
  · rfl
  exact Subsingleton.elim _ _
instance qbar_int : Algebra.IsIntegral ℚ Qbar := Algebra.IsAlgebraic.isIntegral
instance qbar_closed : IsAlgClosure ℚ Qbar := ⟨AlgebraicClosure.isAlgClosed ℚ,qbar_alg⟩
instance qbar_galois : IsGalois ℚ Qbar := IsAlgClosure.isGalois ℚ Qbar

instance Qbar.countable : Countable Qbar :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)

theorem GalQ.isOpen_apply (x y : Qbar) : IsOpen {σ : GalQ | σ x = y} := isOpen_iff_mem_nhds.2 fun σ h =>
  mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage (continuous_const_mul σ⁻¹)).mem_nhds (by simp))
    fun τ k => by simpa [AlgEquiv.symm_apply_eq, show σ x = y from h] using k

instance GalQ.secondCountable : SecondCountableTopology GalQ := by
  let _ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have c : Continuous fun σ : GalQ => ⇑σ := continuous_pi fun x => continuous_discrete_rng.2 (GalQ.isOpen_apply x)
  exact (c.isClosedEmbedding DFunLike.coe_injective).isEmbedding.secondCountableTopology

instance GalQ.metrizable : TopologicalSpace.MetrizableSpace GalQ := inferInstance

namespace Arithmetic

theorem exists_int_of_fixed {x : Qbar} (i : IsIntegral ℤ x) (h : ∀ g : GalQ, g x = x) : ∃ n : ℤ, n = x := by
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (algebraMap ℚ Qbar).injective).1 i)
  exact ⟨n, by simp⟩

theorem exists_comp_eq {k : Type} [CommRing k] [IsDomain k] {H : Subgroup GalQ} (c : IsClosed (H : Set GalQ)) {φ ψ : 𝓞 Qbar →+* k}
    (hφ : Surjective φ) (hψ : Surjective ψ) (h : ∀ x, (∀ g ∈ H, g • x = x) → φ x = ψ x) : ∃ g ∈ H, ∀ x, φ (g • x) = ψ x := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : ContinuousSMul GalQ (𝓞 Qbar) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert GalQ.isOpen_apply x x; exact Set.ext fun _ => RingOfIntegers.ext_iff
  let A := FixedPoints.subring (𝓞 Qbar) H
  have : SMulCommClass H A (𝓞 Qbar) := ⟨fun g a x => (smul_mul' g a.1 x).trans (congrArg (· * _) (a.2 g))⟩
  have : Algebra.IsInvariant A (𝓞 Qbar) H := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have e (a : A) : φ a = ψ a := h _ fun g m => a.2 ⟨g, m⟩
  have := RingHom.ker_isPrime φ
  have := RingHom.ker_isPrime ψ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) (RingHom.ker φ) (RingHom.ker ψ)
    (Ideal.ext fun a => iff_of_eq (congrArg (· = 0) (e a)))
  let χ := ψ.comp (MulSemiringAction.toRingHom H _ g)
  have K : RingHom.ker φ = RingHom.ker χ := Ideal.ext fun x => by
    change _ ↔ g • x ∈ RingHom.ker ψ
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  let l := ((Ideal.quotEquivOfEq K).trans (χ.quotientKerEquivOfSurjective (hψ.comp (MulAction.surjective g)))).trans
    (φ.quotientKerEquivOfSurjective hφ).symm
  have hl (x y) : l (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y ↔ ψ (g • x) = φ y := (φ.quotientKerEquivOfSurjective hφ).symm_apply_eq
  obtain ⟨s, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) ((RingHom.ker φ).under A) (RingHom.ker φ)
    { l with commutes' := Quotient.ind fun a => (hl a a).2 (by rw [a.2 g, e]) }
  refine ⟨_, (s.1 * g⁻¹).2, fun x => ?_⟩
  have := (hl (g⁻¹ • x) (s.1 • g⁻¹ • x)).1 (DFunLike.congr_fun hs (Ideal.Quotient.mk _ (g⁻¹ • x))).symm
  rw [smul_inv_smul, ← mul_smul] at this
  exact this.symm

theorem exists_above (hp : p.Prime) : ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 := by
  have := Fact.mk hp
  obtain ⟨𝔭, h, k⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) (Ideal.span {(p : ℤ)})
  exact ⟨𝔭, h, by simpa using k.over.le (Ideal.mem_span_singleton_self _)⟩

theorem liesOver {R : Type*} [CommRing R] (hp : p.Prime) {𝔭 : Ideal R} [h : 𝔭.IsPrime] (m : (p : R) ∈ 𝔭) : 𝔭.LiesOver (.span {(p : ℤ)}) :=
  (Ideal.liesOver_span_iff h.ne_top (Nat.prime_iff_prime_int.1 hp)).2 (by simpa)

theorem exists_pow_hom (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (k : ℕ) :
    ∃ ψ : 𝓞 Qbar →+* 𝓞 Qbar ⧸ 𝔭, Surjective ψ ∧ ∀ x, ψ x = Ideal.Quotient.mk 𝔭 (x ^ p ^ k) := by
  have := Fact.mk hp
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  refine ⟨(iterateFrobenius _ p k).comp (Ideal.Quotient.mk 𝔭), Ideal.Quotient.mk_surjective.forall.2 fun x => ?_, fun _ => rfl⟩
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (x : Qbar) (pow_pos hp.pos k)
  let z : 𝓞 Qbar := ⟨y, .of_pow (pow_pos hp.pos k) (e ▸ x.2)⟩
  exact ⟨z, congrArg (Ideal.Quotient.mk 𝔭) (RingOfIntegers.ext e : z ^ p ^ k = x)⟩

theorem exists_smul_eq {k : Type} [CommRing k] [IsDomain k] {φ ψ : 𝓞 Qbar →+* k} (hφ : Surjective φ) (hψ : Surjective ψ) :
    ∃ g : GalQ, ∀ x, φ (g • x) = ψ x := by
  refine (exists_comp_eq (H := ⊤) isClosed_univ hφ hψ fun x h => ?_).imp fun _ => And.right
  obtain ⟨n, e⟩ := exists_int_of_fixed x.2 fun g => congrArg Subtype.val (h g trivial)
  simp [← show (n : 𝓞 Qbar) = x from RingOfIntegers.ext e]

theorem exists_frobenius_at (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) : ∃ σ : GalQ, ∀ x, σ • x - x ^ p ∈ 𝔭 := by
  obtain ⟨ψ, s, e⟩ := exists_pow_hom hp m 1
  simpa only [e, pow_one, Ideal.Quotient.eq] using exists_smul_eq Ideal.Quotient.mk_surjective s

theorem exists_smul_prime (hp : p.Prime) {𝔭 𝔮 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] [𝔮.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (n : (p : 𝓞 Qbar) ∈ 𝔮) :
    ∃ g : GalQ, 𝔮 = g • 𝔭 := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have : ContinuousSMul GalQ (𝓞 Qbar) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert GalQ.isOpen_apply x x; exact Set.ext fun _ => RingOfIntegers.ext_iff
  have : Algebra.IsInvariant ℤ (𝓞 Qbar) GalQ :=
    ⟨fun x h => (exists_int_of_fixed x.2 fun g => congrArg Subtype.val (h g)).imp fun _ e => RingOfIntegers.ext e⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) _ _ ((liesOver hp m).over.symm.trans (liesOver hp n).over)

end Arithmetic
end GaussianFoundations.Motives
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Primes.lean
noncomputable section
namespace GaussianFoundations.Motives.Example
open NumberField WeierstrassCurve Affine Filter Topology

variable {p : ℕ} (𝔭 : Ideal (𝓞 Qbar)) [h𝔭 : 𝔭.IsPrime]

theorem exists_fraction (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) (x : Qbar) : ∃ n d : 𝓞 Qbar, d ∉ 𝔭 ∧ (x * d = n ∨ x * n = d) := by
  let E := IntermediateField.adjoin ℚ {x}
  have : NumberField E := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x) }
  let j := algebraMap (𝓞 E) (𝓞 Qbar)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
    ⟨𝔭.comap j, inferInstance, (Submodule.ne_bot_iff _).2 ⟨p, by simpa, mod_cast hp.ne_zero⟩⟩
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (IntermediateField.AdjoinSimple.gen ℚ x)
  exact ⟨j n, j d, d.2, h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

theorem exists_place (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) : ∃ (R k : Type) (_ : CommRing R) (_ : Field k) (_ : IsAlgClosed k)
    (_ : CharP k p) (i : R →+* Qbar) (f : R →+* k), IsPlace i f ∧ (∀ x, _root_.IsIntegral ℤ x → x ∈ Set.range i) ∧
    ∀ (σ : GalQ) (n : ℕ), (∀ x, σ • x - x ^ n ∈ 𝔭) → ∀ a, ∃ b, σ (i a) = i b ∧ f a ^ n = f b := by
  let R := Localization.AtPrime 𝔭
  let j := algebraMap (𝓞 Qbar) R
  have ne (d : 𝔭.primeCompl) : (d.1 : Qbar) ≠ 0 := fun e => d.2 (by simp_all)
  obtain ⟨i, hi⟩ : ∃ i : R →+* Qbar, ∀ x, i (j x) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap _ Qbar) fun d => (ne d).isUnit, IsLocalization.lift_eq _⟩
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : R →+* k), ∀ x, f (j x) = 0 ↔ x ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (IsLocalRing.residue R),
      fun x => (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have frac {x : Qbar} {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) (e : x * d = n) : ∃ a, i a = x ∧ a * j d = j n := by
    have := IsLocalization.mk'_spec R n (⟨d, hd⟩ : 𝔭.primeCompl)
    exact ⟨_, mul_right_cancel₀ (ne ⟨d, hd⟩) (by rw [e, ← hi, ← hi, ← map_mul]; exact congrArg i this), this⟩
  have H : IsPlace i f := by
    refine ⟨(injective_iff_map_eq_zero i).2 fun a e => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
      obtain rfl : n = 0 := by simpa [hi, e] using (congrArg i h).symm
      exact (IsLocalization.map_units R d).mul_left_eq_zero.1 (h.trans (map_zero j))
    have no {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) : x * d ≠ n := fun e => hx ((frac hd e).imp fun _ => And.left)
    obtain ⟨n, d, hd, h⟩ := exists_fraction 𝔭 hp m x
    replace h := h.resolve_left (no hd)
    have x0 : x ≠ 0 := left_ne_zero_of_mul (h ▸ ne ⟨d, hd⟩)
    obtain ⟨a, ha, e⟩ := frac (x := x⁻¹) (n := n) hd (by rw [← h, inv_mul_cancel_left₀ x0])
    refine ⟨a, by rw [ha, mul_inv_cancel₀ x0], ?_⟩
    have := (hf n).2 (by_contra (no · h))
    rwa [← e, map_mul, mul_eq_zero_iff_right ((hf d).not.2 hd)] at this
  refine ⟨R, k, _, _, ‹_›, (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (hf _).2 m), i, f, H,
    fun x hx => ⟨_, hi ⟨x, hx⟩⟩, fun σ e hσ a => ?_⟩
  have fσ (x : 𝓞 Qbar) : f (j (σ • x)) = f (j x) ^ e := by simpa only [map_sub, map_pow, sub_eq_zero] using (hf _).2 (hσ x)
  obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
  have hd : f (j (σ • d.1)) ≠ 0 := fσ _ ▸ pow_ne_zero _ ((hf _).not.2 d.2)
  obtain ⟨b, hb, h'⟩ := frac (x := σ (i a)) (n := σ • n) ((hf _).not.1 hd) (by
    change σ (i a) * σ d.1 = σ n
    rw [← hi, ← hi, ← h, map_mul, map_mul])
  exact ⟨b, hb.symm, mul_right_cancel₀ hd (by rw [← map_mul f b, h', fσ, fσ, ← h, map_mul, mul_pow])⟩

end GaussianFoundations.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/Points.lean
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField WeierstrassCurve Affine Motives Motives.Example

variable {R K k : Type*} [CommRing R] [Field K] [Field k] [DecidableEq K]

theorem exists_change {W W' : Affine K} [W.IsElliptic] (c : VariableChange K) (e : W' = c • W) : ∃ φ : W'.Point →+ W.Point,
    ∀ x y h, ∃ h', φ (.some x y h) = .some (c.u ^ 2 * x + c.r) (c.u ^ 3 * y + c.s * c.u ^ 2 * x + c.t) h' := by
  obtain ⟨u, r, s, t⟩ := c
  have a₁ : W.a₁ = u * W'.a₁ - 2 * s := by simp [e, variableChange_def]
  have a₂ : W.a₂ = u ^ 2 * W'.a₂ + s * W.a₁ - 3 * r + s ^ 2 := by simp [e, variableChange_def]; ring
  have a₃ : W.a₃ = u ^ 3 * W'.a₃ - r * W.a₁ - 2 * t := by simp [e, variableChange_def]; ring
  have a₄ : W.a₄ = u ^ 4 * W'.a₄ + s * W.a₃ - 2 * r * W.a₂ + (t + r * s) * W.a₁ - 3 * r ^ 2 + 2 * s * t := by simp [e, variableChange_def]; ring
  have a₆ : W.a₆ = u ^ 6 * W'.a₆ - r * W.a₄ - r ^ 2 * W.a₂ - r ^ 3 + t * W.a₃ + t ^ 2 + r * t * W.a₁ := by simp [e, variableChange_def]; ring
  clear e
  dsimp only
  generalize (u : K) = u at *
  have on {x y} (h : W'.Nonsingular x y) : W.Nonsingular (u ^ 2 * x + r) (u ^ 3 * y + s * u ^ 2 * x + t) := by
    rw [← equation_iff_nonsingular, equation_iff, a₆, a₄, a₃, a₂, a₁]
    linear_combination u ^ 6 * (equation_iff ..).1 h.1
  let φ : W'.Point → W.Point := fun | .zero => 0 | .some _ _ h => .some _ _ (on h)
  refine ⟨.mk' φ ?_, fun _ _ h => ⟨on h, rfl⟩⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) <;> try rfl
  change _ = Point.some _ _ (on h₁) + .some _ _ (on h₂)
  by_cases h : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
  · rw [Point.add_of_Y_eq h.1 h.2, Point.add_of_Y_eq (by rw [h.1]) (by rw [h.1, h.2, negY, negY, a₃, a₁]; ring)]
  have hs := (isSlope_iff h₁ h₂).2 ⟨h, rfl⟩
  obtain ⟨g, gL⟩ := (isSlope_iff (L := u * W'.slope x₁ x₂ y₁ y₂ + s) (on h₁) (on h₂)).1 ⟨by linear_combination u ^ 3 * hs.1, by
    have := hs.2
    rw [negY] at this
    rw [negY, a₄, a₃, a₂, a₁]
    linear_combination u ^ 4 * this + u ^ 3 * s * hs.1⟩
  rw [Point.add_some h, Point.add_some g]
  simp only [φ, Point.some.injEq, gL, addY, negAddY, addX, negY, a₃, a₂, a₁]
  constructor <;> ring

theorem torsion_integral {i : R →+* K} {f : R →+* k} (H : IsPlace i f) (W : Affine R) {E : Affine K} (e : W.map i = E) {x y h} {n : ℕ}
    (hn : (n : k) ≠ 0) (z : n • (.some x y h : E.Point) = 0) : x ∈ Set.range i := by
  subst e
  by_contra hx
  obtain ⟨t, ht, ft⟩ := H.total x hx
  have t0 := right_ne_zero_of_mul_eq_one ht
  have one : (Point.some x y h).xRep 1 = i t * (Point.some x y h).xRep 0 := by simp [← ht, mul_comm]
  generalize Point.some x y h = P at z one
  have (n : ℕ) : ∃ c, f c = n ^ 2 ∧ (n • P).xRep 1 = i t * i c * (n • P).xRep 0 := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simpa using one⟩
    | more n hb hc =>
      obtain ⟨b, fb, hb⟩ := hb
      obtain ⟨c, fc, hc⟩ := hc
      have ne {Q : (W.map i).Point} {a} (h : Q.xRep 1 = a * Q.xRep 0) : Q.xRep 0 ≠ 0 := by have := xRep_ne Q; grind
      have n₁ := ne hc
      have n₂ := ne one
      obtain ⟨g, g0, hA, hB, -⟩ := sum_and_difference ((n + 1) • P) P (s := 1) (m := i t + i t * i c) (w := i t * i t * i c)
        (inv_ne_zero n₁) (inv_ne_zero n₂) (by field_simp) (by rw [one, hc]; field_simp) (by rw [one, hc]; field_simp)
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by module] at hA hB
      let A := 1 - t * (t * c * (W.b₄ + W.b₆ * (t + t * c) + W.b₈ * (t * t * c)))
      let B := 2 * (1 + c) + t * (c * (W.b₂ + W.b₄ * (t + t * c) + W.b₆ * (t * t * c)))
      have fA : f A = 1 := by simp [A, ft]
      have A0 : i A ≠ 0 := fun e => by simp [(map_eq_zero_iff i H.injective).1 e] at fA
      replace hA : i A = _ := .trans (by simp [A]; ring) hA
      replace hB : i t * i B = _ := .trans (by simp [B, map_ofNat]; ring) hB
      obtain ⟨d, hd⟩ := H.of_linear (div_mul_cancel₀ (i B) A0) (by simp [fA])
      rw [eq_div_iff A0] at hd
      have fd : f d = 2 * (1 + f c) := by simpa [fA, B, ft, map_ofNat] using congrArg f (H.injective ((map_mul ..).trans hd))
      refine ⟨d - b, by rw [map_sub, fd, fc, fb]; push_cast; ring, mul_left_cancel₀ (mul_ne_zero g0 (ne hb)) ?_⟩
      rw [← hd, hA, hb] at hB
      rw [map_sub]
      linear_combination -hB
  obtain ⟨c, fc, hc⟩ := this n
  obtain rfl : c = 0 := by simpa [z, t0, map_eq_zero_iff i H.injective] using hc
  exact pow_ne_zero 2 hn (by rw [← fc, map_zero])

theorem exists_place {p : ℕ} (𝔭 : Ideal (𝓞 Qbar)) [𝔭.IsPrime] (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) :
    ∃ (R k : Type) (_ : CommRing R) (_ : Field k) (_ : IsAlgClosed k) (i : R →+* Qbar) (f : R →+* k) (j : 𝓞 Qbar →+* R),
    IsPlace i f ∧ (∀ x, i (j x) = x) ∧ (∀ x, f (j x) = 0 ↔ x ∈ 𝔭) ∧
    ∀ (σ : GalQ) (n : ℕ), (∀ x, σ • x - x ^ n ∈ 𝔭) → ∀ a, ∃ b, σ (i a) = i b ∧ f a ^ n = f b := by
  let R := Localization.AtPrime 𝔭
  let j := algebraMap (𝓞 Qbar) R
  have ne (d : 𝔭.primeCompl) : (d.1 : Qbar) ≠ 0 := fun e => d.2 (by simp_all)
  obtain ⟨i, hi⟩ : ∃ i : R →+* Qbar, ∀ x, i (j x) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap _ Qbar) fun d => (ne d).isUnit, IsLocalization.lift_eq _⟩
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : R →+* k), ∀ x, f (j x) = 0 ↔ x ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (IsLocalRing.residue R),
      fun x => (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have frac {x : Qbar} {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) (e : x * d = n) : ∃ a, i a = x ∧ a * j d = j n := by
    have := IsLocalization.mk'_spec R n (⟨d, hd⟩ : 𝔭.primeCompl)
    exact ⟨_, mul_right_cancel₀ (ne ⟨d, hd⟩) (by rw [e, ← hi, ← hi, ← map_mul]; exact congrArg i this), this⟩
  have H : IsPlace i f := by
    refine ⟨(injective_iff_map_eq_zero i).2 fun a e => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
      obtain rfl : n = 0 := by simpa [hi, e] using (congrArg i h).symm
      exact (IsLocalization.map_units R d).mul_left_eq_zero.1 (h.trans (map_zero j))
    have no {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) : x * d ≠ n := fun e => hx ((frac hd e).imp fun _ => And.left)
    obtain ⟨n, d, hd, h⟩ := exists_fraction 𝔭 hp m x
    replace h := h.resolve_left (no hd)
    have x0 : x ≠ 0 := left_ne_zero_of_mul (h ▸ ne ⟨d, hd⟩)
    obtain ⟨a, ha, e⟩ := frac (x := x⁻¹) (n := n) hd (by rw [← h, inv_mul_cancel_left₀ x0])
    refine ⟨a, by rw [ha, mul_inv_cancel₀ x0], ?_⟩
    have := (hf n).2 (by_contra (no · h))
    rwa [← e, map_mul, mul_eq_zero_iff_right ((hf d).not.2 hd)] at this
  refine ⟨R, k, _, _, ‹_›, i, f, j, H, hi, hf, fun σ e hσ a => ?_⟩
  have fσ (x : 𝓞 Qbar) : f (j (σ • x)) = f (j x) ^ e := by simpa only [map_sub, map_pow, sub_eq_zero] using (hf _).2 (hσ x)
  obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
  have hd : f (j (σ • d.1)) ≠ 0 := fσ _ ▸ pow_ne_zero _ ((hf _).not.2 d.2)
  obtain ⟨b, hb, h'⟩ := frac (x := σ (i a)) (n := σ • n) ((hf _).not.1 hd) (by
    change σ (i a) * σ d.1 = σ n
    rw [← hi, ← hi, ← h, map_mul, map_mul])
  exact ⟨b, hb.symm, mul_right_cancel₀ hd (by rw [← map_mul f b, h', fσ, fσ, ← h, map_mul, mul_pow])⟩

end GaussianFoundations.SlidingFunctions.Elliptic
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/TateModule.lean
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain WeierstrassCurve Affine Polynomial Filter Matrix EllipticCurves Motives.Example
open Motives.Series (count card_point)

theorem exists_frob {F κ : Type} [Field F] [Finite F] [Field κ] [DecidableEq κ] [IsAlgClosed κ] (g : F →+* κ) (V : WeierstrassCurve F) [V.IsElliptic]
    {W : Affine κ} (e : V.map g = W) : ∃ π : Module.End ℤ W.Point, HasDeg π (Nat.card F) ∧ HasDeg (π - 1) (count V + 1) ∧
    ∀ x y h, ∃ h', π (.some x y h) = .some (x ^ Nat.card F) (y ^ Nat.card F) h' := by
  let _ := g.toAlgebra
  have := Fintype.ofFinite F
  obtain rfl : V.toAffine⁄κ = W := e
  have : (V.toAffine⁄κ).IsElliptic := inferInstanceAs (V.map _).IsElliptic
  rw [Nat.card_eq_fintype_card]
  exact ⟨frob κ V.toAffine F, hasDeg_frob _ F, (degree_frob_sub _ F).congr rfl (congrArg Nat.cast (card_point V V.isUnit_Δ.ne_zero)),
    fun _ _ => frob_some _ F⟩

theorem exists_prime_mem {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ 𝔭.asIdeal :=
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Nat.finite_of_card_ne_zero (one_lt_norm 𝔭).ne_bot
  ⟨ringChar (𝓞 K ⧸ 𝔭.asIdeal), CharP.prime_ringChar _, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩

variable {k : IntermediateField ℚ Qbar} [NumberField k] (E : WeierstrassCurve k) {𝔭 : HeightOneSpectrum (𝓞 k)} {ℓ : ℕ}

section
variable [DecidableEq Qbar]

def act (σ : k.fixingSubgroup) : (E.toAffine⁄Qbar).Point →+ (E.toAffine⁄Qbar).Point := Point.map (k.fixingSubgroupEquiv σ).toAlgHom

theorem exists_reduction (g : IsGood E 𝔭) (hℓ : (ℓ : 𝓞 k) ∉ 𝔭.asIdeal) (𝔓 : Ideal (𝓞 Qbar)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭.asIdeal] :
    ∃ (κ : Type) (_ : Field κ) (_ : DecidableEq κ) (_ : IsAlgClosed κ) (V : Affine κ) (_ : V.IsElliptic) (π : Module.End ℤ V.Point)
    (r : (E.toAffine⁄Qbar).Point →+ V.Point), HasDeg π (normOf 𝔭) ∧ HasDeg (π - 1) (normOf 𝔭 - trace E 𝔭 + 1) ∧
    (∀ P, ℓ • P = 0 → r P = 0 → P = 0) ∧ ∀ σ P, (r P = 0 → P = 0) →
      ((∀ x, σ.1 • x - x ∈ 𝔓) → r (act E σ P) = r P) ∧ ((∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓) → r (act E σ P) = π (r P)) := by
  obtain ⟨W, m⟩ := exists_model g
  have tr := (of_model m).2
  obtain ⟨d, c, hc⟩ := m
  obtain ⟨p, hp, mp⟩ := exists_prime_mem 𝔭
  have lies := 𝔓.mem_of_liesOver 𝔭.asIdeal
  obtain ⟨R, κ, _, _, _, i, f, j, H, hi, hf, equi⟩ := exists_place 𝔓 hp (by simpa using (lies _).1 mp)
  let _ := Classical.decEq κ
  let J := j.comp (algebraMap (𝓞 k) _)
  have ker (x) : f (J x) = 0 ↔ x ∈ 𝔭.asIdeal := (hf _).trans (lies x).symm
  let V : Affine κ := (W.map J).map f
  let W' : Affine Qbar := (W.map J).map i
  have : V.IsElliptic := ⟨by simpa [V, ker] using d⟩
  have : W'.IsElliptic := ⟨Ne.isUnit fun e => d ((ker _).1 (by
    rw [map_Δ, map_Δ, map_eq_zero_iff i H.injective] at e; rw [e, map_zero]))⟩
  obtain ⟨π, d₁, d₂, hπ⟩ := by
    let _ := Ideal.Quotient.field 𝔭.asIdeal
    have : Finite (𝓞 k ⧸ 𝔭.asIdeal) := Nat.finite_of_card_ne_zero (one_lt_norm 𝔭).ne_bot
    have : (W.map (Ideal.Quotient.mk 𝔭.asIdeal)).IsElliptic := ⟨Ne.isUnit (by rwa [map_Δ, Ne, Ideal.Quotient.eq_zero_iff_mem])⟩
    exact exists_frob (Ideal.Quotient.lift 𝔭.asIdeal (f.comp J) fun x => (ker x).2) (W.map (Ideal.Quotient.mk _)) (W := V) rfl
  obtain ⟨r, hr⟩ := H.exists_hom (W.map J) (E := W') (E' := V) rfl rfl
  obtain ⟨φ, hφ⟩ := exists_change (W := W') (W' := E.toAffine⁄Qbar) (c⁻¹.map (algebraMap k _)) <| by
    rw [show W' = (c • E).map (algebraMap k _) by rw [← hc]; ext <;> exact hi _, map_variableChange, inv_smul_smul]; rfl
  generalize c⁻¹ = c at hφ
  refine ⟨κ, _, _, ‹_›, V, ‹_›, π, r.comp φ, d₁, d₂.congr rfl (by rw [tr, normOf]; ring), ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) t (e : r _ = 0)
    · rfl
    obtain ⟨x', y', h', e'⟩ : ∃ x' y' h', φ (.some x y h) = .some x' y' h' := ⟨_, _, hφ x y h⟩
    have int := torsion_integral H (W.map J) (E := W') rfl (h := h') (n := ℓ) (by simpa using (ker ℓ).not.2 hℓ) (by rw [← e', ← map_nsmul, t, map_zero])
    have := hr (φ (.some x y h))
    rw [e, e'] at this
    cases this
    contradiction
  rintro σ (_ | ⟨x, y, h⟩) e
  · simp [← Point.zero_def]
  suffices ∀ (n : ℕ) (τ : Module.End ℤ V.Point), (∀ x y h, ∃ h', τ (.some x y h) = .some (x ^ n) (y ^ n) h') → (∀ x, σ.1 • x - x ^ n ∈ 𝔓) →
      r (φ (act E σ (.some x y h))) = τ (r (φ (.some x y h))) from ⟨fun h => this 1 1 (fun x y h => by simpa) (by simpa), this _ π hπ⟩
  intro n τ hτ hσ
  obtain ⟨x', y', h₁, h₂, e₁, e₂⟩ : ∃ x' y' h₁ h₂, φ (.some x y h) = .some x' y' h₁ ∧ φ (act E σ (.some x y h)) = .some (σ.1 x') (σ.1 y') h₂ := by
    obtain ⟨h', e⟩ : ∃ h', act E σ (.some x y h) = .some (σ.1 x) (σ.1 y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := hφ _ _ h
    have fix (a : k) : σ.1 a = a := σ.2 a
    refine ⟨_, _, h₁, ?_⟩
    simpa [e, e₁, fix] using hφ _ _ h'
  have red := hr (.some x' y' h₁)
  rw [AddMonoidHom.comp_apply, e₁] at e
  rw [e₁, e₂]
  generalize r (.some x' y' h₁) = A at red e
  rcases red with _ | _ | ⟨x, y, h, h'⟩
  · cases e rfl
  obtain ⟨a, ia, fa⟩ := equi σ n hσ x
  obtain ⟨b, ib, fb⟩ := equi σ n hσ y
  obtain ⟨_, e⟩ := hτ _ _ h'
  rw [e]
  exact H.unique (hr _) (.of_eq a b ia ib fa fb) rfl

variable [E.IsElliptic] (ℓ) [hℓ : Fact ℓ.Prime]

theorem exists_tate : ∃ (e : (Fin 2 → ℤ_[ℓ]) ≃+ Motives.tateModule ℓ (E.toAffine⁄Qbar).Point)
    (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]), (∀ σ v n, act E σ ((e v).1 n) = (e (ρ σ *ᵥ v)).1 n) ∧
    ∀ 𝔭 σ, IsGood E 𝔭 → (ℓ : 𝓞 k) ∉ 𝔭.asIdeal →
      (InInertiaAt 𝔭 σ → ρ σ = 1) ∧ (IsFrobAt 𝔭 σ → (ρ σ).trace = trace E 𝔭 ∧ (ρ σ).det = (normOf 𝔭 : ℤ)) := by
  have : (E.toAffine⁄Qbar).IsElliptic := inferInstanceAs (E.map _).IsElliptic
  obtain ⟨div, card⟩ := torsion (E.toAffine⁄Qbar) hℓ.out.pos
  obtain ⟨F⟩ := exists_frame div card
  obtain ⟨ρ, hρ⟩ := F.exists_rep (act E) (by rintro (_ | _) <;> rfl) (by rintro _ _ (_ | _) <;> rfl) <| by
    rintro (_ | ⟨x, y, h⟩) σ
    · exact .of_forall fun _ => rfl
    have o (x) := ((Motives.GalQ.isOpen_apply x (σ.1 x)).preimage continuous_subtype_val).mem_nhds (x := σ) rfl
    filter_upwards [o x, o y] with τ hx hy
    exact (Point.some.injEq ..).mpr ⟨hx, hy⟩
  refine ⟨F.equiv, ρ, fun σ v n => hρ σ n v, fun 𝔭 σ g m => ?_⟩
  suffices ∀ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime → 𝔓.LiesOver 𝔭.asIdeal → ((∀ x, σ.1 • x - x ∈ 𝔓) → ρ σ = 1) ∧
      ((∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓) → (ρ σ).trace = trace E 𝔭 ∧ (ρ σ).det = (normOf 𝔭 : ℤ)) from
    ⟨fun ⟨𝔓, a, b, c⟩ => (this 𝔓 a b).1 c, fun ⟨𝔓, a, b, c⟩ => (this 𝔓 a b).2 c⟩
  intro 𝔓 _ _
  obtain ⟨κ, _, _, _, V, _, π, r, d₁, d₂, inj, equi⟩ := exists_reduction E g m 𝔓
  let q (n : ℕ) := r.comp (F.pt n)
  have hq : Embeds q := .of_one (by simp [q, F.zero]) (fun n v => (map_nsmul r ..).symm.trans (congrArg r (F.succ n v))) fun v e => by
    simpa only [pow_one] using (F.embeds 1 v).1 (inj _ ((F.succ 0 v).trans (F.zero v)) e)
  replace equi (n v) := equi σ (F.pt n v) fun e => (F.embeds n v).2 ((hq n v).1 e)
  simp only [hρ] at equi
  exact ⟨fun h => mulVec_injective (funext fun v => hq.ext fun n => by rw [one_mulVec]; exact (equi n v).1 h),
    fun h => trace_det d₁ d₂ hq fun n v => ((equi n v).2 h).symm⟩

end
end GaussianFoundations.SlidingFunctions.Elliptic
end

noncomputable section
namespace CongruenceLift
def Tor (A : Type) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero _ 
  add_mem' := by
    intro x y hx hy
    change _ • x = 0 at hx
    change _ • y = 0 at hy
    change _ • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change _ • x = 0 at hx
    change _ • (-x) = 0
    rw [smul_neg, hx, neg_zero]

end CongruenceLift

namespace CongruenceLift
open OMA.S_arxiv_1812_04133 WeierstrassCurve
open scoped Classical
abbrev Gal := Closure ≃ₐ[ℚ] Closure

variable (E : RationalCurve)

def act (σ : Gal) : GeometricPoint E →+ GeometricPoint E :=
  Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom

end CongruenceLift
end

noncomputable section
namespace FirstLayer
open Matrix
open scoped Classical MatrixGroups
variable {p : ℕ} [Fact p.Prime]

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def residue (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

omit [Fact p.Prime] in
lemma p2 : (p : ZMod (p^2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]

lemma scalar_ker {x : ZMod (p^2)} (h : residue p x = 0) :
    ∃ y : ZMod (p^2), x = (p : ZMod (p^2)) * y := by
  have h' : p ∣ x.val := by
    apply (ZMod.natCast_eq_zero_iff x.val p).mp
    rw [← map_natCast (residue p), ZMod.natCast_zmod_val, h]
  obtain ⟨y,hy⟩ := h'
  exact ⟨y,by rw [← Nat.cast_mul,← hy,ZMod.natCast_zmod_val]⟩

end FirstLayer
end

/-!
# Recovering the two finite charts from the same integral Tate action

Only additive bijectivity of the Tate coordinates is required. Vanishing
at index n is equivalent to divisibility of the whole tower by p^n.
-/
noncomputable section
namespace CongruenceLift
open GaussianFoundations.Motives GaussianFoundations.Motives.Example
open FirstLayer
open scoped Classical MatrixGroups

variable {A : Type} [AddCommGroup A] {p m : ℕ}

lemma tower_iter (t : tateModule p A) (n r : ℕ) :
    p^r • t.val (n+r) = t.val n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,mul_smul,← Nat.add_assoc,t.property.2 (n+r),ih]

lemma tower_kernel (t : tateModule p A) (n : ℕ) :
    t.val n = 0 ↔ ∃ u : tateModule p A, p^n • u = t := by
  constructor
  · intro h
    let u : tateModule p A :=
      ⟨fun j => t.val (n+j), h, fun j => t.property.2 (n+j)⟩
    refine ⟨u,Subtype.ext (funext fun j => ?_)⟩
    change p^n • t.val (n+j) = t.val j
    rw [Nat.add_comm,tower_iter]
  · rintro ⟨u,rfl⟩
    change p^n • u.val n = 0
    simpa only [zero_add,u.property.1] using tower_iter u 0 n

variable [Fact p.Prime]

lemma coordinate_ker (e : (Fin 2 → ℤ_[p]) ≃+ tateModule p A)
    (n : ℕ) (v : Fin 2 → ℤ_[p]) :
    (e v).val n = 0 ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ v i := by
  rw [tower_kernel]
  constructor
  · rintro ⟨t,ht⟩ i
    obtain ⟨w,rfl⟩ := e.surjective t
    rw [← map_nsmul] at ht
    rw [← e.injective ht]
    exact ⟨w i,by simp [nsmul_eq_mul]⟩
  · intro h
    choose w hw using h
    refine ⟨e w,?_⟩
    rw [← map_nsmul]
    exact congrArg e (funext fun i => by simp [nsmul_eq_mul,hw i])

lemma ring_surj [NeZero m] (f : ℤ_[p] →+* ZMod m) :
    Function.Surjective (fun v : Fin 2 → ℤ_[p] => f ∘ v) := by
  intro u
  refine ⟨fun i => ((u i).val : ℤ_[p]),?_⟩
  funext i
  simp

theorem chart [NeZero m] (e : (Fin 2 → ℤ_[p]) ≃+ tateModule p A)
    (n : ℕ) (eq : p^n = m) (f : ℤ_[p] →+* ZMod m)
    (ker : ∀ x, f x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x)
    (card : Nat.card (Tor A m) = m^2) :
    ∃ b : (Fin 2 → ZMod m) ≃+ Tor A m, ∀ v, (b (f ∘ v)).val = (e v).val n := by
  let π : (Fin 2 → ℤ_[p]) →+ (Fin 2 → ZMod m) :=
    { toFun v := f ∘ v
      map_zero' := funext fun _ => map_zero _
      map_add' v w := funext fun _ => map_add _ _ _ }
  let g : (Fin 2 → ℤ_[p]) →+ Tor A m :=
    { toFun := fun v => ⟨(e v).val n,by
        change m • (e v).val n = 0
        simpa only [← eq, zero_add, (e v).property.1] using tower_iter (e v) 0 n⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro v w; apply Subtype.ext; simp }
  have hk (v) : π v = 0 ↔ g v = 0 := by
    change f ∘ v = 0 ↔ _ = _
    rw [funext_iff,Subtype.ext_iff]
    change (∀ i, f (v i) = 0) ↔ (e v).val n = 0
    simp only [coordinate_ker,ker]
  have onto : Function.Surjective π := ring_surj f
  have inc : π.ker ≤ g.ker := fun v h => (hk v).mp h
  let b := π.liftOfSurjective onto ⟨g,inc⟩
  have hb (v) : b (π v) = g v :=
    AddMonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv onto) ⟨g,inc⟩ v
  have inj : Function.Injective b := by
    intro x y h
    obtain ⟨v,hv⟩ := onto (x-y)
    rw [← sub_eq_zero,← hv,hk,← hb,hv,map_sub,h,sub_self]
  have finite : Finite (Tor A m) := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 2 (NeZero.ne m)))
  have bij : Function.Bijective b := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨inj,by simp [card,Nat.card_eq_fintype_card,ZMod.card]⟩
  exact ⟨AddEquiv.ofBijective b bij, fun v => congrArg Subtype.val (hb v)⟩

def modOne (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ZMod p :=
  (residue p).comp (PadicInt.toZModPow 2)

theorem modOne_kernel (x : ℤ_[p]) : modOne p x = 0 ↔ (p : ℤ_[p]) ^ 1 ∣ x := by
  rw [pow_one]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := scalar_ker (p := p) (x := PadicInt.toZModPow 2 x) h
    have dvd : (p : ℤ_[p]) ^ 2 ∣ x - p * (y.val : ℤ_[p]) := by
      rw [pow_dvd_iff,map_sub,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val,hy,sub_self]
    exact (dvd_sub_left (dvd_mul_right (p : ℤ_[p]) (y.val : ℤ_[p]))).mp
      (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd)
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

end CongruenceLift
end

noncomputable section
namespace TraceOne
open WeierstrassCurve Affine GaussianFoundations.Motives
open scoped Classical
def transport {V U : Affine Qbar} (h : V = U) : V.Point ≃+ U.Point :=
  by subst U; exact AddEquiv.refl _

lemma transport_some {V U : Affine Qbar} (h : V = U) {x y : Qbar} (e : V.Nonsingular x y) :
    ∃ h', transport h (.some x y e) = .some x y h' := by
  subst U
  exact ⟨e, rfl⟩

end TraceOne
end

/-!
# A determinant generator at level p²

Take a single good prime q = 1 + p (mod p²). The unramified
characteristic polynomial at q gives a Galois element of determinant
1 + p at level p². This avoids a separate Weil pairing comparison.
-/
noncomputable section
namespace CongruenceLift
open OMA.S_arxiv_1812_04133 WeierstrassCurve Affine Matrix
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open NumberField IsDedekindDomain Filter FirstLayer
open scoped Classical MatrixGroups

abbrev base : IntermediateField ℚ Qbar := ⊥
local instance : NumberField base := ⟨⟩

def intoBase : Gal →* base.fixingSubgroup where
  toFun σ := ⟨σ,by rw [show base = ⊥ from rfl,IntermediateField.fixingSubgroup_bot]; trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {p : ℕ} [Fact p.Prime]

-- Over the bottom field, choose the prime and then lift arithmetic Frobenius.
-- The norm argument is adapted from GLN, Results/Clauses/AutomorphicForms/
-- Newforms/DeligneSerreComparison.lean, span_prime.
theorem prime_place {q : ℕ} (hq : q.Prime) :
    ∃ (v : HeightOneSpectrum (𝓞 base)) (σ : Gal), normOf v = q ∧ IsFrobAt v (intoBase σ) := by
  let φ : 𝓞 base ≃+* ℤ :=
    (RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ Qbar).toRingEquiv).trans
      Rat.ringOfIntegersEquiv
  have pr : Prime (q : 𝓞 base) := by
    rw [← MulEquiv.prime_iff φ, map_natCast]
    exact Nat.prime_iff_prime_int.1 hq
  have ne : Ideal.span {(q : 𝓞 base)} ≠ ⊥ := by simpa using pr.ne_zero
  let v : HeightOneSpectrum (𝓞 base) := ⟨_, (Ideal.span_singleton_prime pr.ne_zero).2 pr, ne⟩
  have e : normOf v = q := by
    have hr : Module.finrank ℤ (𝓞 base) = 1 :=
      φ.toAddEquiv.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)
    change (Ideal.span {(q : 𝓞 base)}).absNorm = q
    rw [Ideal.absNorm_span_singleton, show (q : 𝓞 base) = algebraMap ℤ _ (q : ℤ) by simp,
      Algebra.norm_algebraMap, hr]
    simp
  let : v.asIdeal.IsMaximal := ((Ideal.span_singleton_prime pr.ne_zero).2 pr).isMaximal ne
  obtain ⟨P,hP,hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Qbar) v.asIdeal
  let : P.IsPrime := hP.isPrime
  have hqv : (q : 𝓞 base) ∈ v.asIdeal := Ideal.subset_span (Set.mem_singleton _)
  have mem : (q : 𝓞 Qbar) ∈ P := by
    simpa using (P.mem_of_liesOver v.asIdeal _).1 hqv
  obtain ⟨σ,hσ⟩ := Arithmetic.exists_frobenius_at hq mem
  exact ⟨v,σ,e,P,hP.isPrime,hPv,by rw [e];exact hσ⟩

theorem generator (W : WeierstrassCurve base) [W.IsElliptic] :
    ∃ (v : HeightOneSpectrum (𝓞 base)) (σ : Gal),
      EllipticCurves.IsGood W v ∧ (p : 𝓞 base) ∉ v.asIdeal ∧ IsFrobAt v (intoBase σ) ∧
      (normOf v : ZMod (p^2)) = 1 + (p : ZMod (p^2)) := by
  have nz : (p : 𝓞 base) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have bad : {v : HeightOneSpectrum (𝓞 base) | ¬ (EllipticCurves.IsGood W v ∧
      (p : 𝓞 base) ∉ v.asIdeal)}.Finite := by
    change ∀ᶠ v in cofinite, EllipticCurves.IsGood W v ∧ (p : 𝓞 base) ∉ v.asIdeal
    filter_upwards [Elliptic.eventually_good W,
      (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 base)}) (by simpa using nz)).eventually_cofinite_notMem]
      with v good avoid
    exact ⟨good,fun mem => avoid (Ideal.dvd_span_singleton.mpr mem)⟩
  obtain ⟨N,hN⟩ := (bad.image normOf).bddAbove
  have unit : IsUnit (1 + (p : ZMod (p^2))) := by
    refine ⟨⟨_, 1 - (p : ZMod (p^2)), ?_, ?_⟩, rfl⟩ <;>
    linear_combination -(p2 (p := p))
  obtain ⟨q,lt,hq,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit N
  obtain ⟨v,σ,ev,hv⟩ := prime_place hq
  have a : EllipticCurves.IsGood W v ∧ (p : 𝓞 base) ∉ v.asIdeal := by
    by_contra h
    exact lt.not_ge (hN (Set.mem_image_of_mem normOf h) |>.trans' (le_of_eq ev.symm))
  exact ⟨v,σ,a.1,a.2,hv,by rw [ev,eq]⟩

def rationalModel (E : RationalCurve) : WeierstrassCurve base :=
  E.val.map (algebraMap ℚ base)

lemma rational_model_eq (E : RationalCurve) :
    (rationalModel E).toAffine⁄Qbar = E.val.toAffine⁄Qbar := by
  change (E.val.map (algebraMap ℚ base)).map (algebraMap base Qbar) = E.val.map (algebraMap ℚ Qbar)
  rw [WeierstrassCurve.map_map,← IsScalarTower.algebraMap_eq]

def back (E : RationalCurve) :
    ((rationalModel E).toAffine⁄Qbar).Point ≃+ GeometricPoint E :=
  TraceOne.transport (rational_model_eq E)

lemma back_action (E : RationalCurve) (σ : Gal) (x) :
    act E σ (back E x) = back E (Elliptic.act (rationalModel E) (intoBase σ) x) := by
  unfold back
  cases x with
  | zero =>
    change act E σ (TraceOne.transport _ 0) = TraceOne.transport _ (Elliptic.act _ _ 0)
    rw [map_zero,map_zero,map_zero,map_zero]
  | some a b h =>
    obtain ⟨h',e⟩ := TraceOne.transport_some (rational_model_eq E) h
    rw [e]
    unfold act Elliptic.act
    rw [Point.map_some,Point.map_some]
    exact (TraceOne.transport_some (rational_model_eq E) _).choose_spec.symm

end CongruenceLift
end

/-!
# The first lift for every rational elliptic curve

We use the same integral Tate action at both levels. The frobenius
determinant at a single good prime in the class 1+p supplies the
only extra hypothesis of the matrix lifting argument.
-/
noncomputable section
namespace CongruenceLift
open OMA.S_arxiv_1812_04133 WeierstrassCurve Affine Matrix
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Example
open GaussianFoundations.SlidingFunctions NumberField IsDedekindDomain FirstLayer
open scoped Classical MatrixGroups

local instance : NumberField base := ⟨⟩
variable {p m : ℕ} [Fact p.Prime] (E : RationalCurve)

abbrev Pts := ((rationalModel E).toAffine⁄Qbar).Point

lemma finite_level [NeZero m] (n : ℕ) (eq : p^n = m)
    (f : ℤ_[p] →+* ZMod m) (ker : ∀ x, f x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x)
    (e : (Fin 2 → ℤ_[p]) ≃+ tateModule p (Pts E))
    (ρ : Gal →* Mat ℤ_[p])
    (action : ∀ (σ : Gal) v, Elliptic.act (rationalModel E) (intoBase σ) ((e v).val n) =
      (e (ρ σ *ᵥ v)).val n) :
    ∃ b : (Fin 2 → ZMod m) →+ GeometricPoint E,
      (Function.Injective b ∧ ∀ x, m • x = 0 → x ∈ b.range) ∧
      ∀ σ v, act E σ (b v) = b (f.mapMatrix (ρ σ) *ᵥ v) := by
  have inst := E.property
  have hi : (rationalModel E).IsElliptic := by unfold rationalModel; infer_instance
  have hi' : ((rationalModel E).toAffine⁄Qbar).IsElliptic :=
    inferInstanceAs ((rationalModel E).map _).IsElliptic
  have card : Nat.card (Tor (Pts E) m) = m^2 :=
    (torsion ((rationalModel E).toAffine⁄Qbar) (NeZero.pos m)).2
  obtain ⟨u,hu⟩ := chart e n eq f ker card
  let b := (back E).toAddMonoidHom.comp ((Tor (Pts E) m).subtype.comp u.toAddMonoidHom)
  refine ⟨b,⟨(back E).injective.comp (Subtype.val_injective.comp u.injective),?_⟩,?_⟩
  · intro x hx
    have t : m • (back E).symm x = 0 := by rw [← map_nsmul,hx,map_zero]
    obtain ⟨v,hv⟩ := u.surjective ⟨(back E).symm x,t⟩
    exact ⟨v,by change back E (u v).val = x; rw [hv]; exact (back E).apply_symm_apply x⟩
  · intro σ v
    obtain ⟨w,rfl⟩ := ring_surj f v
    change act E σ (back E (u (f ∘ w)).val) = back E (u (f.mapMatrix (ρ σ) *ᵥ (f ∘ w))).val
    have eqv : f.mapMatrix (ρ σ) *ᵥ (f ∘ w) = f ∘ (ρ σ *ᵥ w) :=
      funext fun i => (f.map_mulVec (ρ σ) w i).symm
    rw [eqv,hu,hu,back_action,action]

open OMA.R_arxiv_1812_04133_R1_H1_R1_H3_R1

theorem integral : H1 := by
  intro E p hp
  have : Fact p.Prime := ⟨hp⟩
  have inst := E.property
  have hi : (rationalModel E).IsElliptic := by unfold rationalModel; infer_instance
  obtain ⟨e,r,hr,hf⟩ := Elliptic.exists_tate (rationalModel E) p
  let t := r.toMonoidHom.comp intoBase
  let f := PadicInt.toZModPow (p := p) 2
  let ρ := (f.mapMatrix.toMonoidHom.comp t).toHomUnits
  refine ⟨ρ,?_,?_,?_⟩
  · obtain ⟨v,σ,good,away,frob,d⟩ := generator (p := p) (rationalModel E)
    have eσ := ((hf v (intoBase σ) good away).2 frob).2
    refine ⟨σ,?_⟩
    change (f.mapMatrix (r (intoBase σ))).det = _
    rw [← RingHom.map_det, eσ,map_intCast]
    exact_mod_cast d
  · exact finite_level E 1 (pow_one p) (modOne p) modOne_kernel e t
      (fun σ v => hr (intoBase σ) v 1)
  · exact finite_level E 2 rfl f (fun _ => pow_dvd_iff.symm) e t
      (fun σ v => hr (intoBase σ) v 2)

end CongruenceLift
end

theorem OMA.solution : OMA.R_arxiv_1812_04133_R1_H1_R1_H3_R1.H1 := CongruenceLift.integral
