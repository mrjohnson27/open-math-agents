import OMAStatements.S_wp_brumer_stark_conjecture

/-!
# Stickelberger Base Case (`[k : ℚ] = 1`) vs. Higher-Degree Base Fields (`2 ≤ [k : ℚ]`) Split for `wp-brumer-stark-conjecture`

Splits the Brumer–Stark conjecture cleanly by the degree `Module.finrank ℚ k` of the base number
field `k`:
- `H1`: rational base field `Module.finrank ℚ k = 1` (the classical Stickelberger case over `ℚ`);
- `H2`: higher-degree number-field bases `2 ≤ Module.finrank ℚ k`.
-/

namespace OMA.R_wp_brumer_stark_conjecture_R2

open NumberField IsDedekindDomain OMA.S_wp_brumer_stark_conjecture
open scoped nonZeroDivisors Classical

/-- Classical Stickelberger base case (`Module.finrank ℚ k = 1`). -/
def H1 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], Module.finrank ℚ k = 1 → (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
  ∀ S : Finset (Ideal (𝓞 k)),
    (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
    (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
    2 ≤ Fintype.card (InfinitePlace k) + S.card →
  ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
  ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
  ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 →
    ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
          ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
            (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
      AbelianRootExtension k K ε (Units.torsionOrder K)

/-- Higher-degree number-field bases (`2 ≤ Module.finrank ℚ k`). -/
def H2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], 2 ≤ Module.finrank ℚ k → (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
  ∀ S : Finset (Ideal (𝓞 k)),
    (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
    (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
    2 ≤ Fintype.card (InfinitePlace k) + S.card →
  ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
  ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
  ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 →
    ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
          ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
            (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
      AbelianRootExtension k K ε (Units.torsionOrder K)

theorem main : H1 → H2 → type_of% @OMA.S_wp_brumer_stark_conjecture.main := by
  intro hrat hhigh k K _ _ _ _ _ _ hab S hSp hSram hScard Z hZ n hn I hI
  have hpos : 0 < Module.finrank ℚ k := Module.finrank_pos
  by_cases h1 : Module.finrank ℚ k = 1
  · exact hrat k K h1 hab S hSp hSram hScard Z hZ n hn I hI
  · exact hhigh k K (by omega) hab S hSp hSram hScard Z hZ n hn I hI

end OMA.R_wp_brumer_stark_conjecture_R2
