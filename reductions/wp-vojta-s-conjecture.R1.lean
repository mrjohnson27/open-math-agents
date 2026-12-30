import OMAStatements.S_wp_vojta_s_conjecture

/-!
# Dimension Split (`d ≤ 1` Curves vs. `2 ≤ d` Higher-Dimensional Varieties) for `wp-vojta-s-conjecture`

Splits Vojta's main conjecture cleanly by the relative dimension `d` of `X → Spec K`:
- `H1`: dimension `d ≤ 1` (points and smooth projective curves, encompassing Roth/Faltings/ABC);
- `H2`: higher-dimensional smooth projective varieties (`2 ≤ d`, surfaces and above).
-/

namespace OMA.R_wp_vojta_s_conjecture_R1

open AlgebraicGeometry CategoryTheory Topology OMA.S_wp_vojta_s_conjecture

/-- Vojta's conjecture in relative dimension `d ≤ 1` (points and curves). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (d : ℕ) [SmoothOfRelativeDimension d π], d ≤ 1 →
    ∀ (D : X → ℤ) (_ : IsNormalCrossings D) (pD : BPFPresentation X D)
      (Kc : X → ℤ) (_ : IsCanonicalDivisor π d Kc) (pK : BPFPresentation X Kc)
      (mH : ℕ) (H : X → ℤ) (a : Fin mH → X.functionField) (_ : IsAmpleBPF π H a)
      (T : Finset ↥(Height.AdmissibleAbsValues.nonarchAbsVal (K := K)))
      (ε : ℝ), 0 < ε →
      ∃ (Z : Set X), IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
        ∀ P : Spec (CommRingCat.of K) ⟶ X, P ≫ π = 𝟙 _ →
          (∀ p, P.base p ∉ Z ∪ support pD.D₁ ∪ support pD.D₂ ∪ support pK.D₁ ∪ support pK.D₂
            ∪ support H) →
          ∀ (uD : Fin pD.m₁ → K) (wD : Fin pD.m₂ → K) (uK : Fin pK.m₁ → K)
            (wK : Fin pK.m₂ → K) (uH : Fin mH → K),
            (∀ i, IsValueAt P (pD.f i) (uD i)) → (∀ j, IsValueAt P (pD.g j) (wD j)) →
            (∀ i, IsValueAt P (pK.f i) (uK i)) → (∀ j, IsValueAt P (pK.g j) (wK j)) →
            (∀ i, IsValueAt P (a i) (uH i)) →
            (Height.AdmissibleAbsValues.archAbsVal.map (fun v => localOf v uD wD)).sum
              + ∑ v ∈ T, localOf v.val uD wD + heightOf uK wK
              ≤ ε * Height.logHeight uH + C

/-- Vojta's conjecture in relative dimension `2 ≤ d` (surfaces and higher-dimensional varieties). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (d : ℕ) [SmoothOfRelativeDimension d π], 2 ≤ d →
    ∀ (D : X → ℤ) (_ : IsNormalCrossings D) (pD : BPFPresentation X D)
      (Kc : X → ℤ) (_ : IsCanonicalDivisor π d Kc) (pK : BPFPresentation X Kc)
      (mH : ℕ) (H : X → ℤ) (a : Fin mH → X.functionField) (_ : IsAmpleBPF π H a)
      (T : Finset ↥(Height.AdmissibleAbsValues.nonarchAbsVal (K := K)))
      (ε : ℝ), 0 < ε →
      ∃ (Z : Set X), IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
        ∀ P : Spec (CommRingCat.of K) ⟶ X, P ≫ π = 𝟙 _ →
          (∀ p, P.base p ∉ Z ∪ support pD.D₁ ∪ support pD.D₂ ∪ support pK.D₁ ∪ support pK.D₂
            ∪ support H) →
          ∀ (uD : Fin pD.m₁ → K) (wD : Fin pD.m₂ → K) (uK : Fin pK.m₁ → K)
            (wK : Fin pK.m₂ → K) (uH : Fin mH → K),
            (∀ i, IsValueAt P (pD.f i) (uD i)) → (∀ j, IsValueAt P (pD.g j) (wD j)) →
            (∀ i, IsValueAt P (pK.f i) (uK i)) → (∀ j, IsValueAt P (pK.g j) (wK j)) →
            (∀ i, IsValueAt P (a i) (uH i)) →
            (Height.AdmissibleAbsValues.archAbsVal.map (fun v => localOf v uD wD)).sum
              + ∑ v ∈ T, localOf v.val uD wD + heightOf uK wK
              ≤ ε * Height.logHeight uH + C

theorem main : H1 → H2 → type_of% @OMA.S_wp_vojta_s_conjecture.main := by
  intro hcurve hhigh K _ _ X π _ _ _ _ _ d _
  by_cases hd : d ≤ 1
  · exact hcurve K X π d hd
  · exact hhigh K X π d (by omega)

end OMA.R_wp_vojta_s_conjecture_R1
