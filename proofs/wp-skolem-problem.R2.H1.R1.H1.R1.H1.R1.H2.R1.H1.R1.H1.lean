import OMAReductions.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
基于 Luke Sernau 整理的 abc-lean，按 Mathlib 4.33.1 调整。
https://github.com/lsernau/abc-lean/tree/main/src
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.
-/
noncomputable section

section
theorem finsum_le_finsum {ι : Type*} {f g : ι → ℝ}
    (a : Function.HasFiniteSupport f) (b : Function.HasFiniteSupport g) (le : ∀ i, f i ≤ g i) :
    ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  classical
  let s := (Set.Finite.union a b).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by simp [s]),
    finsum_eq_sum_of_support_subset _ (s := s) (by simp [s])]
  exact Finset.sum_le_sum fun i _ => le i
/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Johan Commelin, Patrick Massot, Filippo A. E. Nuccio
-/
namespace Valuation
variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
theorem exists_map_eq_of_map_sum_eq_zero {ι : Type*} {s : Finset ι} {f : ι → R}
    {k : ι} (hk : k ∈ s) (hs : v (f k) ≠ 0) (h : v (∑ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) ≠ 0 ∧ v (f j) ≠ 0 ∧ v (f i) = v (f j) := by
  classical
  by_contra! hne
  obtain ⟨c, hck, hc⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨k, hk⟩
  have hvc : 0 < v (f c) := (zero_lt_iff.2 hs).trans_le (hc k hk)
  apply hvc.ne
  rw [← h]
  refine map_sum_eq_of_lt v hck fun i hi => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  by_cases hfi : v (f i) = 0
  · rwa [hfi]
  · exact lt_of_le_of_ne (hc i hi.1) (hne i hi.1 c hck hi.2 hfi hvc.ne')

end Valuation
/-
Copyright (c) 2026 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
namespace Valuation

variable {K A Γ : Type*} [Field K] [Ring A] [Algebra K A]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)

/-- If `x` is algebraic over `K`, then `v x` is an `n`-th root of some `v (algebraMap K A r)`. -/
theorem exists_map_pow_eq_map_algebraMap_of_isAlgebraic {x : A} (hx : IsAlgebraic K x) :
    ∃ (n : ℕ) (r : K), 0 < n ∧ n ≤ (minpoly K x).natDegree ∧ v x ^ n = v (algebraMap K A r) := by
  have : Nontrivial A := ⟨0, 1, ne_of_apply_ne v (by simp)⟩
  obtain hx0 | hx0 := eq_or_ne (v x) 0
  · exact ⟨1, 0, one_pos, Nat.one_le_of_lt (minpoly.natDegree_pos hx.isIntegral), by simp [hx0]⟩
  have hne := minpoly.aeval K x
  rw [Polynomial.aeval_eq_sum_range] at hne
  obtain ⟨i, hid, j, hjd, hij, hi0, hj0, hv⟩ :=
    exists_map_eq_of_map_sum_eq_zero v (Finset.self_mem_range_succ (minpoly K x).natDegree)
      (by simp [minpoly.monic hx.isIntegral, hx0]) ((congrArg v hne).trans (map_zero v))
  simp only [Algebra.smul_def, map_mul, map_pow] at hv
  rw [Finset.mem_range, Nat.lt_add_one_iff] at hid hjd
  wlog hji : j < i generalizing i j with ih
  · exact ih j hjd i hid hij.symm hj0 hi0 hv.symm (by order)
  refine ⟨i - j, (minpoly K x).coeff j / (minpoly K x).coeff i,
    Nat.sub_pos_of_lt hji, (Nat.sub_le _ _).trans hid, ?_⟩
  rw [pow_sub_of_lt (v x) hji, ← comap_apply, map_div₀, comap_apply, comap_apply, ← div_eq_mul_inv]
  refine (div_eq_div_iff ?_ ?_).2 ((mul_comm _ _).trans hv)
  · simp [hx0]
  · rw [Algebra.smul_def, map_mul, map_pow, mul_ne_zero_iff] at hi0
    exact hi0.left

end Valuation

section
open Module Real
open scoped BigOperators
namespace NumberField
variable {F : Type*} [Field F] [NumberField F]
noncomputable def normalizedLogAbsNorm (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F
theorem normalizedLogAbsNorm_nonneg (a : 𝓞 F) : 0 ≤ normalizedLogAbsNorm (a : F) := by
  rw [normalizedLogAbsNorm, ← Algebra.coe_norm_int, Rat.cast_intCast, log_abs]
  positivity [log_intCast_nonneg (Algebra.norm ℤ a)]
@[simp]
theorem normalizedLogAbsNorm_natCast (n : ℕ) : normalizedLogAbsNorm (n : F) = log n := by
  simp [normalizedLogAbsNorm, Algebra.norm_natCast, finrank_pos.ne']
@[simp]
theorem normalizedLogAbsNorm_one : normalizedLogAbsNorm (1 : F) = 0 := by
  simp [normalizedLogAbsNorm]
theorem normalizedLogAbsNorm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbsNorm (x * y) = normalizedLogAbsNorm x + normalizedLogAbsNorm y := by
  simp [normalizedLogAbsNorm, log_mul, hx, hy, add_div]
theorem abs_norm_eq_prod_embeddings (x : F) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ σ : F →+* ℂ, ‖σ x‖ := by
  rw [← Complex.norm_ratCast, ← norm_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact congrArg _ (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm
theorem exists_dvd_natCast_le_pow {z : 𝓞 F} (ne : z ≠ 0) {R : ℝ} (le : house (z : F) ≤ R) :
    ∃ N : ℕ, 0 < N ∧ z ∣ N ∧ N ≤ R ^ finrank ℚ F := by
  refine ⟨(Ideal.span {z}).absNorm, by simpa [pos_iff_ne_zero],
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), ?_⟩
  calc _ = |(Algebra.norm ℚ (z : F) : ℝ)| := by simp [← Algebra.coe_norm_int]
    _ ≤ _ := by
      grw [abs_norm_eq_prod_embeddings, norm_embedding_le_house, Finset.prod_const,
        Finset.card_univ, Embeddings.card, le]
      exact house_nonneg _
theorem sum_log_norm_embedding (x : F) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log (Algebra.norm ℚ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← log_prod (by simp [hx]), ← abs_norm_eq_prod_embeddings, log_abs]
theorem normalizedLogAbsNorm_eq_expect (x : F) :
    normalizedLogAbsNorm x = 𝔼 σ : F →+* ℂ, log ‖σ x‖ := by
  rw [normalizedLogAbsNorm, log_abs, ← sum_log_norm_embedding, Fintype.expect_eq_sum_div_card,
    Embeddings.card]
theorem log_le_normalizedLogAbsNorm {x : F} {q : ℝ} (hq : 0 < q) (h : ∀ σ : F →+* ℂ, q ≤ ‖σ x‖) :
    log q ≤ normalizedLogAbsNorm x := by
  rw [normalizedLogAbsNorm_eq_expect]
  exact Finset.le_expect Finset.univ_nonempty fun σ _ => log_le_log hq (h σ)
theorem normalizedLogAbsNorm_le_log_of_house_le {x : F} {q : ℝ} (hq : 1 ≤ q) (h : house x ≤ q) :
    normalizedLogAbsNorm x ≤ log q := by
  rw [normalizedLogAbsNorm_eq_expect]
  refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simpa using log_nonneg hq
  · exact log_le_log (by simpa) ((norm_embedding_le_house x σ).trans h)
end NumberField
end

section
open Module Real NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)
namespace NumberField
noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K
end NumberField
end

section
open Set
theorem Algebra.mem_span_prod_pow {R A N : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] [Fintype N] {x : N → A} {d : ℕ}
    (degree : ∀ c, (minpoly R (x c)).natDegree ≤ d) {a : A} (ha : a ∈ adjoin R (range x)) :
    a ∈ Submodule.span R (range fun ν : N → Fin d ↦ ∏ c, x c ^ (ν c : ℕ)) := by
  classical
  have lower (c) (n : ℕ) : ∃ z : Fin d → R, ∑ i, z i • x c ^ (i : ℕ) = x c ^ n :=
    (Submodule.mem_span_range_iff_exists_fun R).1 <| Submodule.span_mono
      (range_comp_subset_range (Fin.castLE (degree c)) _)
      ((IsIntegral.isIntegral _).mem_span_pow ⟨.X ^ n, by simp⟩)
  choose z power_eq using lower
  refine Submodule.span_le.2 (fun _ monomial ↦ ?_) ((adjoin_eq_span R _).le ha)
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 monomial
  simp only [← power_eq _ (n _), Fintype.prod_sum, Finset.prod_smul]
  exact sum_mem fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)
section EssFiniteType
variable {R A K L : Type*} [CommRing R] [CommRing A] [CommRing K] [CommRing L] [Algebra R A]
  [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
end EssFiniteType
namespace Valuation
variable {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ}
theorem lt_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y < γ) : v x < γ := by
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  refine v.map_sum_lt hγ fun i _ ↦ ?_
  grw [Algebra.smul_def, v.map_mul, scalars, one_mul]
  exact generators _ (y i).2
theorem le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y ≤ γ) : v x ≤ γ :=
  le_of_forall_gt fun _ lt ↦
    v.lt_of_mem_span hx lt.ne_zero scalars fun y hy ↦ (generators y hy).trans_lt lt
theorem exists_forall_le_of_fg {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Algebra R K]
    [Nonempty ι] {M : Submodule R K} (fg : M.FG) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1)
    {a : ι → K} (mem : ∀ i, a i ∈ M) : ∃ i, ∀ j, v (a j) ≤ v (a i) := by
  obtain ⟨s, subset, spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range a)).1
    (fg.of_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
  choose g eq using fun x : s ↦ subset x.2
  obtain ⟨i, largest⟩ : ∃ i, ∀ x, v (a (g x)) ≤ v (a i) :=
    (Std.Total.directed fun i ↦ v (a i)).finite_le g
  refine ⟨i, fun j ↦ ?_⟩
  have combination : a j ∈ Submodule.span R s := spans.le (Submodule.subset_span ⟨j, rfl⟩)
  exact v.le_of_mem_span combination scalars fun y hy ↦ by simpa [eq] using largest ⟨y, hy⟩
end Valuation
end

section
section Size
variable {F K Γ ι : Type*} [Field K] [GroupWithZero Γ] [LinearOrder Γ] [FunLike F K Γ]
  [MonoidWithZeroHomClass F K Γ] [NonnegHomClass F K Γ] (v : F)
end Size
namespace Valuation
section Elements
variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}
theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top
end Elements
end Valuation
end

section
open WithZero
namespace Valuation
variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}
def ord (x : K) : ℤ := -log (v x)
@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]
@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]
@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := by simp [ord]
@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := by simp [ord]
@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]
@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]
theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]
theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]
theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]
theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]
variable {v} {π ϖ : K}
theorem exists_ord_eq (onto : Function.Surjective v) (n : ℤ) : ∃ x ≠ 0, v.ord x = n := by
  obtain ⟨x, hx⟩ := onto (exp (-n))
  exact ⟨x, v.ne_zero_iff.1 (by simp [hx]), by simp [ord, hx]⟩
namespace IsEquiv
variable {w : Valuation K ℤᵐ⁰} (equiv : v.IsEquiv w) (hπ : v.ord π = 1)
include equiv hπ
end IsEquiv
end Valuation
end

section
open Module Function nonZeroDivisors
namespace IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)
noncomputable abbrev ord (x : K) : ℤ := (v.valuation K).ord x
theorem valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx
theorem le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx
theorem ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _
theorem ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)
theorem le_ord_iff_mem_pow {a : R} (ha : a ≠ 0) {e : ℕ} :
    e ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ e := by
  rw [v.le_ord_iff (by simpa), valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
variable (K) in
theorem exists_ord_eq (n : ℤ) : ∃ x : K, x ≠ 0 ∧ v.ord x = n :=
  Valuation.exists_ord_eq (v.valuation_surjective K) n
theorem ord_eq_count (x : K) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]
open FractionalIdeal in
theorem _root_.FractionalIdeal.le_iff_forall_count_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : I ≤ J ↔ ∀ v : HeightOneSpectrum R, count K v J ≤ count K v I := by
  refine ⟨fun le v ↦ count_mono K v hI le, fun le ↦ (div_le_one₀ hJ.bot_lt).1 ?_⟩
  have nonneg (v) : 0 ≤ count K v (I / J) := by simp [div_eq_mul_inv, count_mul, count_inv, *]
  rw [← finprod_heightOneSpectrum_factorization' K (div_ne_zero hI hJ)]
  refine finprod_induction (· ≤ 1) le_rfl (fun _ _ ↦ mul_le_one') fun v ↦ ?_
  exact zpow_le_one₀ (coeIdeal_ne_zero.2 v.ne_bot).bot_lt coeIdeal_le_one (nonneg v)
theorem count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count]
  exact FractionalIdeal.count_mono K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (I.spanSingleton_le_iff_mem.mpr hxI)
theorem _root_.FractionalIdeal.mem_iff_forall_valuation_le {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {x : K} : x ∈ I ↔ ∀ v : HeightOneSpectrum R, v.valuation K x ≤ .exp (-I.count K v) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [I.zero_mem]
  rw [← I.spanSingleton_le_iff_mem, FractionalIdeal.le_iff_forall_count_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) hI]
  simp only [← ord_eq_count, le_ord_iff _ hx]
variable (K) in
theorem _root_.FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩
open FractionalIdeal in
theorem exists_mem_ord_eq_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ v.ord x = FractionalIdeal.count K v I := by
  classical
  by_contra! larger
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have le : I ≤ v.asIdeal * I := fun x mem ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · exact FractionalIdeal.zero_mem _
    refine (mem_iff_forall_valuation_le (mul_ne_zero hv hI)).2 fun w ↦ (w.le_ord_iff hx).1 ?_
    rw [count_mul K w hv hI, count_maximal]
    grind [w.count_le_ord mem hx]
  simpa [count_mul K v hv hI, count_self] using count_mono K v hI le
variable (K) in
theorem exists_ord_eq_and_forall_le_ord {n : HeightOneSpectrum R → ℤ} (hn : HasFiniteSupport n) :
    ∃ x : K, x ≠ 0 ∧ v.ord x = n v ∧ ∀ w, n w ≤ w.ord x := by
  obtain ⟨I, hI, count_eq⟩ := FractionalIdeal.exists_count_eq K hn
  obtain ⟨x, mem, hx, ord_eq⟩ := v.exists_mem_ord_eq_count hI
  exact ⟨x, hx, ord_eq.trans (count_eq v), fun w ↦
    (count_eq w).ge.trans (w.count_le_ord mem hx)⟩
theorem hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  simp only [ord_eq_count]
  exact FractionalIdeal.finite_factors _
theorem eventually_notMem {a : R} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum R in .cofinite, a ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := .span {a}) (by simpa)
theorem exists_forall_sub_mem_pow {e : HeightOneSpectrum R → ℕ} (he : e.HasFiniteSupport)
    (a : HeightOneSpectrum R → R) :
    ∃ y, ∀ v : HeightOneSpectrum R, y - a v ∈ v.asIdeal ^ e v := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ v ∈ he.toFinset, y - a v ∈ v.asIdeal ^ e v :=
    exists_forall_sub_mem_ideal _ _ (prime := fun v _ ↦ v.prime)
      (coprime := fun _ _ _ _ ↦ mt HeightOneSpectrum.ext) fun v ↦ a v
  refine ⟨y, fun v ↦ ?_⟩
  by_cases zero : e v = 0
  · simp [zero]
  · exact hy v (he.mem_toFinset.2 zero)
theorem exists_valuation_sub_le {n : HeightOneSpectrum R → ℤ} (hn : n.HasFiniteSupport)
    {a : HeightOneSpectrum R → K} (integral : ∀ᶠ v in .cofinite, valuation K v (a v) ≤ 1) :
    ∃ y : K, ∀ v : HeightOneSpectrum R, v.valuation K (y - a v) ≤ .exp (n v) := by
  obtain ⟨S, small⟩ : ∃ S : Finset _, ∀ v ∉ S, valuation K v (a v) ≤ .exp (n v) :=
    ⟨(Set.Finite.union integral hn).toFinset, by simp +contextual⟩
  obtain ⟨⟨d, hd⟩, multiples⟩ := IsLocalization.exist_integer_multiples R⁰ S a
  have ne : algebraMap R K d ≠ 0 := by simpa using hd
  choose! b eq using multiples
  obtain ⟨c, congruent⟩ := exists_forall_sub_mem_pow
    (e := fun v ↦ (v.ord (algebraMap R K d) - n v).toNat) (.comp ((hasFiniteSupport_ord _).fun_sub hn) Int.toNat_zero)
    (Set.indicator S b)
  have near (v) : valuation K v (algebraMap R K (c - Set.indicator S b v) / algebraMap R K d) ≤
      .exp (n v) := by
    grw [map_div₀, div_eq_mul_inv, valuation_of_algebraMap,
      (v.intValuation_le_pow_iff_mem ..).2 (congruent v), v.valuation_eq_exp_neg_ord ne,
      ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  refine ⟨algebraMap R K c / algebraMap R K d, fun v ↦ ?_⟩
  by_cases mem : v ∈ S
  ·
    simpa [mem, eq, sub_div, Algebra.smul_def, ne] using near v
  ·
    simpa [mem] using (v.valuation K).map_sub_le (near v) (small v mem)
end IsDedekindDomain.HeightOneSpectrum
end

section
open Module Function Real
namespace Function.HasFiniteSupport
variable {α : Type*}
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)
end Function.HasFiniteSupport
open NumberField IsDedekindDomain
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IsDedekindDomain.HeightOneSpectrum
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)
noncomputable abbrev valuationRing : ValuationSubring K := (v.valuation K).valuationSubring
theorem eventually_mem_valuationRing (a : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a ∈ v.valuationRing :=
  (Support.finite (𝓞 K) a).subset fun v (pole : ¬v.valuation K a ≤ 1) ↦ not_le.1 pole
theorem logNorm_pos : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)
instance fact_prime_p : Fact v.p.Prime :=
  ⟨v.prime_p⟩
omit [NumberField K] in
theorem natCast_mem_iff {n : ℕ} : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p ∣ n := by
  rw [p, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
theorem p_eq_iff {p : ℕ} (hp : p.Prime) : v.p = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [natCast_mem_iff, Nat.prime_dvd_prime_iff_eq v.prime_p hp]
variable (K) in
theorem _root_.NumberField.exists_prime_above (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.p = p := by
  obtain ⟨P, prime, above⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have mem : (p : 𝓞 K) ∈ P := by simpa using above.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, prime, fun bot ↦ NeZero.ne p (by simpa [bot] using mem)⟩,
    (p_eq_iff _ Fact.out).2 mem⟩
instance liesOver_span_p : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
  rw [p, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal
theorem logNorm_eq_inertiaDeg_mul : v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.p := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]
theorem pow_absNorm_pow_sub_mem (a : 𝓞 K) (k : ℕ) :
    a ^ Ideal.absNorm v.asIdeal ^ k - a ∈ v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card,
    FiniteField.pow_card_pow]
instance liesOver_under : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
theorem ord_algebraMap (x : K) :
    w.ord (algebraMap K L x) = w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord x := by
  simp [ord, Valuation.ord, ← valuation_liesOver L (w.under (𝓞 K)) w]
  exact .inl (Ideal.ramificationIdx'_eq_ramificationIdx _ w.asIdeal (w.under (𝓞 K)).ne_bot)
omit [NumberField K] [NumberField L] in
variable (L) in
theorem bijOn_asIdeal_primesOver :
    Set.BijOn asIdeal {w | w.under (𝓞 K) = v} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨?maps, asIdeal_injective.injOn, fun P ⟨prime, above⟩ ↦ ?onto⟩
  case maps =>
    rintro w rfl
    exact ⟨w.isPrime, inferInstance⟩
  case onto =>
    exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
      HeightOneSpectrum.ext above.over.symm, rfl⟩
variable (L) in
theorem finite_setOf_under_eq : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite :=
  (v.bijOn_asIdeal_primesOver L).finite_iff_finite.2 (Algebra.QuasiFinite.finite_primesOver _)
variable (L) in
theorem sum_ramificationIdx_mul_inertiaDeg : ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have := (v.finite_setOf_under_eq L).fintype
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L),
    ← (v.bijOn_asIdeal_primesOver L).equiv.sum_comp]
  exact Finset.sum_subtype _ (by simp) _
variable (L) in
theorem _root_.NumberField.sum_ramificationIdx_mul_logNorm :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal, mul_assoc]
variable (L) in
theorem _root_.NumberField.finite_preimage_under {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) ∈ S}.Finite :=
  hS.preimage' fun v _ ↦ v.finite_setOf_under_eq L
omit [NumberField K] [NumberField L] in
variable (L) in
theorem _root_.NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨_, above⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ((v.bijOn_asIdeal_primesOver L).surjOn above).imp fun _ ↦ And.left
instance _root_.NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))
omit [NumberField K] [NumberField L] in
@[simp] theorem p_under : (w.under (𝓞 K)).p = w.p := by
  simp [p, Ideal.ringChar_quot]
end IsDedekindDomain.HeightOneSpectrum
namespace NumberField
noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K
section PrimeAverage
variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}
@[simp] theorem primeAverage_zero : primeAverage (fun _ : HeightOneSpectrum (𝓞 K) ↦ 0) = 0 := by
  simp [primeAverage]
@[simp] theorem primeAverage_neg : primeAverage (fun v ↦ -a v) = -primeAverage a := by
  simp only [primeAverage, neg_mul, finsum_neg_distrib, neg_div]
@[simp] theorem primeAverage_const_mul (c : ℝ) :
    primeAverage (fun v ↦ c * a v) = c * primeAverage a := by
  simp only [primeAverage, mul_assoc, ← mul_finsum, mul_div_assoc]
theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun v ↦
    mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le
theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]
theorem finsum_count_mul_logNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), I.count K v * v.logNorm = log (FractionalIdeal.absNorm I) := by
  obtain rfl | hI := eq_or_ne I 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ I.count K v ≠ 0 :=
    Set.Finite.exists_finset I.finite_factors
  have factors : ∏ v ∈ S, (v.asIdeal : FractionalIdeal _ K) ^ I.count K v = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, I.finprod_heightOneSpectrum_factorization' K hI]
    exact mulSupport_subset_iff'.2 (by simp +contextual [hS])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (support_subset_iff'.2 (by simp +contextual [hS]))]
  have pn (v : HeightOneSpectrum (𝓞 K)) : (v.asIdeal.absNorm : ℝ) ≠ 0 :=
    by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_zero
  simpa [log_prod, FractionalIdeal.coeIdeal_absNorm, zpow_ne_zero, pn, HeightOneSpectrum.logNorm]
    using! congr(log (FractionalIdeal.absNorm $factors))
theorem primeAverage_count (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  rw [primeAverage, finsum_count_mul_logNorm]
theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = normalizedLogAbsNorm x := by
  simp only [HeightOneSpectrum.ord_eq_count]
  rw [primeAverage_count, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs,
    normalizedLogAbsNorm]
variable (L) in
theorem primeAverage_under (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K))) = primeAverage b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ b v ≠ 0 := Set.Finite.exists_finset hb
  let above (v : HeightOneSpectrum (𝓞 K)) := (v.finite_setOf_under_eq L).toFinset
  have fibre (v) : ∑ w ∈ above v, w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K)) * w.logNorm =
      finrank K L * (b v * v.logNorm) := by
    rw [mul_left_comm, ← sum_ramificationIdx_mul_logNorm L, Finset.mul_sum]
    exact Finset.sum_congr rfl (by simp +contextual [mul_assoc, mul_left_comm])
  have degree_pos : 0 < finrank K L := finrank_pos
  calc _ = (∑ v ∈ S, finrank K L * (b v * v.logNorm)) / finrank ℚ L := by
        rw [primeAverage_eq_sum (S := S.biUnion above) (by simp +contextual [hS, above]),
          Finset.sum_biUnion fun _ _ _ _ ↦ by simp +contextual [above, Finset.disjoint_left]]
        simp only [fibre]
    _ = primeAverage b := by
        rw [primeAverage_eq_sum (S := S) (by simp [hS]), ← Finset.mul_sum,
          ← finrank_mul_finrank ℚ K L]
        simp [field]
end PrimeAverage
section TruncatedCount
variable {S T : Set (HeightOneSpectrum (𝓞 K))}
theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]
theorem truncatedCount_coe (S : Finset (HeightOneSpectrum (𝓞 K))) :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) = (∑ v ∈ S, v.logNorm) / finrank ℚ K := by
  rw [truncatedCount, finsum_mem_coe_finset]
@[simp] theorem truncatedCount_empty : truncatedCount (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 := by
  simp [truncatedCount]
theorem truncatedCount_nonneg : 0 ≤ truncatedCount S :=
  div_nonneg (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ v.logNorm_pos.le) (Nat.cast_nonneg _)
end TruncatedCount
end NumberField
end

section
open Module Real IsDedekindDomain Chebyshev
theorem Chebyshev.sq_div_ten_le_theta {y : ℝ} (hy : 100 ≤ y) : y ^ 2 / 10 ≤ θ (y ^ 2) := by
  have log_le : log y ≤ y / 7 := (log_le_iff_le_exp (by positivity)).2 <| by
    nlinarith [quadratic_le_exp_of_nonneg (x := y / 7) (by positivity)]
  have cube : y ^ 2 + 2 ≤ y ^ 3 := by nlinarith
  calc y ^ 2 / 10 ≤ (y ^ 2 - 1) * log 2 - 3 * log y - 2 * y * (2 * log y) := by
        nlinarith [log_two_gt_d9, log_two_lt_d9]
    _ ≤ θ (y ^ 2) := by
        grw [← theta_ge' (by nlinarith), cube, sqrt_sq (by linarith)]
        simp
theorem Nat.exists_coprime_mem_Ioc {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : 100 ≤ x)
    (small : Real.log N ≤ x) : ∃ n : ℕ, n.Coprime N ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  by_contra! none
  have dvd : primorial ⌊x ^ 2⌋₊ ∣ N * primorial ⌊x⌋₊ := by
    refine Finset.prod_primes_dvd _ (fun q hq ↦ (prime_of_mem_primesLE hq).prime) fun q hq ↦ ?_
    obtain ⟨le, prime⟩ := mem_primesLE.1 hq
    rw [prime.dvd_mul, prime.dvd_primorial_iff, le_floor_iff (by linarith), or_iff_not_imp_left]
    exact fun not_dvd ↦ le_of_not_gt fun lt ↦
      none q (prime.coprime_iff_not_dvd.2 not_dvd) ⟨lt, (le_floor_iff (sq_nonneg x)).1 le⟩
  have le_mul := calc x ^ 2 / 10
    _ ≤ θ (x ^ 2) := sq_div_ten_le_theta hx
    _ ≤ Real.log N + θ x := by
        grw [theta_eq_log_primorial, theta_eq_log_primorial, le_of_dvd ?_ dvd, cast_mul,
          log_mul] <;> simp [hN, pos_iff_ne_zero, primorial_ne_zero]
    _ ≤ x + (4 - 1) * x := by
        grw [small, theta_le_log4_mul_x (by linarith), log_le_sub_one_of_pos four_pos]
  nlinarith
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem exists_isCoprime_mem_Ioc {M : 𝓞 K} (hM : M ≠ 0) {q x : ℝ} (le : house (M : K) ≤ q)
    (hx : 100 ≤ x) (small : finrank ℚ K * log q ≤ x) :
    ∃ n : ℕ, IsCoprime (n : 𝓞 K) M ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  obtain ⟨N, pos, dvd, N_le⟩ : ∃ N : ℕ, 0 < N ∧ M ∣ N ∧ N ≤ q ^ finrank ℚ K :=
    exists_dvd_natCast_le_pow hM le
  have log_le : log N ≤ x := by grw [N_le, log_pow, small]
  obtain ⟨n, coprime, mem⟩ := Nat.exists_coprime_mem_Ioc pos.ne' hx log_le
  exact ⟨n, coprime.cast.of_isCoprime_of_dvd_right dvd, mem⟩
end NumberField
end

section
namespace AbsoluteValue
variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
section Triangle
variable (w : AbsoluteValue K ℝ)
open Classical in
noncomputable def arch : ℕ := if IsNonarchimedean w then 0 else 1
variable {w} in
theorem arch_eq_one (two : w 2 = 2) : w.arch = 1 :=
  if_neg fun le ↦ by simpa [one_add_one_eq_two, two] using le 1 1
theorem add_le_add_pow_mul {x y : K} {a b B : ℝ} (hx : w x ≤ a ^ w.arch * B)
    (hy : w y ≤ b ^ w.arch * B) : w (x + y) ≤ (a + b) ^ w.arch * B := by
  unfold arch at *
  split_ifs at * with nonarchimedean
  · exact (nonarchimedean x y).trans (max_le hx hy)
  · linarith [w.add_le x y]
theorem sum_le_card_pow_arch_mul {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ s, w (x i) ≤ B) : w (∑ i ∈ s, x i) ≤ s.card ^ w.arch * B := by
  induction s using Finset.cons_induction with
  | empty => simpa using mul_nonneg (pow_nonneg le_rfl _) hB
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hx
    simpa [add_comm] using w.add_le_add_pow_mul (a := 1) (by simpa using hx.1) (ih hx.2)
theorem natCast_le_pow_arch (n : ℕ) : w n ≤ n ^ w.arch := by
  simpa using w.sum_le_card_pow_arch_mul (s := .range n) (x := 1) zero_le_one
theorem intCast_le_pow_arch (n : ℤ) : w n ≤ |(n : ℝ)| ^ w.arch := by
  grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch, Nat.cast_natAbs, Int.cast_abs]
end Triangle
def _root_.Valuation.toAbsoluteValue (V : Valuation K NNReal) : AbsoluteValue K ℝ where
  toFun a := V a
  map_mul' a b := by simp
  nonneg' a := (V a).coe_nonneg
  eq_zero' a := by simp
  add_le' a b := IsNonarchimedean.add_le (fun a ↦ (V a).coe_nonneg) V.map_add
theorem _root_.Valuation.exists_isEquiv_real {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] (V : Valuation K Γ) : ∃ W : Valuation K NNReal, W.IsEquiv V := by
  let := ValuativeRel.ofValuation V
  have := Valuation.Compatible.ofValuation V
  obtain ⟨⟨f, mono⟩⟩ := ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean V
  exact ⟨(ValuativeRel.valuation K).map f mono.monotone,
    (Valuation.isEquiv_map_self_of_strictMono f mono).trans (ValuativeRel.isEquiv _ V)⟩
noncomputable def _root_.Valuation.rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    Valuation K NNReal :=
  V.map { NNReal.rpowMonoidHom c with
    map_zero' := NNReal.zero_rpow hc.ne'
    } (NNReal.monotone_rpow_of_nonneg hc.le)
theorem _root_.Valuation.isEquiv_rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    V.IsEquiv (V.rpow hc) :=
  fun _ _ ↦ (NNReal.rpow_le_rpow_iff hc).symm
theorem _root_.Valuation.IsEquiv.exists_rpow_eq {V W : Valuation K NNReal} (equiv : W.IsEquiv V) :
    ∃ (c : ℝ) (hc : 0 < c), W.rpow hc = V := by
  have equiv' : W.toAbsoluteValue.IsEquiv V.toAbsoluteValue := equiv
  obtain ⟨c, hc, power⟩ := isEquiv_iff_exists_rpow_eq.1 equiv'
  exact ⟨c, hc, Valuation.ext fun a ↦ NNReal.eq (congrFun power a)⟩
variable {v hv}
theorem _root_.IsNonarchimedean.abs_add_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a + b) ≤ B :=
  (hv a b).trans (max_le ha hb)
theorem _root_.IsNonarchimedean.abs_sum_le_of_forall_le (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun _ _ ↦ hv.abs_add_le) (by simpa) hf
end AbsoluteValue
end

section
namespace Matrix
variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
section AbsoluteValue
variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ} {A : Matrix κ κ K} {a c : κ → ℝ}
variable (w) in
theorem _root_.AbsoluteValue.apply_det_le (le : ∀ i j, w (A i j) ≤ a i * c j) :
    w A.det ≤ (Fintype.card κ).factorial ^ w.arch * ((∏ i, a i) * ∏ j, c j) := by
  have term_le (σ : Equiv.Perm κ) : w (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
    calc w (σ.sign • ∏ j, A (σ j) j) = ∏ j, w (A (σ j) j) := by
          rw [w.map_units_int_smul, w.map_prod]
      _ ≤ ∏ j, a (σ j) * c j := by
          gcongr with j
          exact le _ j
      _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  rw [det_apply, ← Fintype.card_perm]
  exact w.sum_le_card_pow_arch_mul ((w.nonneg _).trans (term_le 1)) fun σ _ ↦ term_le σ
end AbsoluteValue
section Subring
variable {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
  (hY : ∀ i j, Y i j ∈ s)
include hY
end Subring
theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i
end Matrix
end

section
variable {ι : Type*}
theorem Matrix.BlockTriangular.det_congr {R α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) : A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  simp only [hA.det, hB.det, blocks]
theorem Matrix.det_eq_prod_diag_of_triangular {R α : Type*} [CommRing R] [PartialOrder α]
    [Fintype ι] [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) : t.det = ∏ i, t i i := by
  rw [← det_diagonal]
  refine (blockTriangular_diagonal (b := OrderDual.toDual ∘ toLinearExtension ∘ level) _).det_congr
    fun i j le => ?_
  have : ¬ level j < level i := fun lt =>
    (toLinearExtension.monotone.strictMono_of_injective Function.injective_id lt).not_ge le
  grind [diagonal_apply]
end

section
open Module Function
namespace Module.Basis
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis ι K V) {s t : Set V}
include e
theorem exists_subset_range_subset (hs : LinearIndepOn K id s) (subset : s ⊆ t)
    (spans : ⊤ ≤ Submodule.span K t) : ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t := by
  let b := extendLe hs subset spans
  use b.reindex (b.indexEquiv e)
  rw [range_reindex]
  exact ⟨subset_extendLe .., extendLe_subset ..⟩
theorem exists_forall_mem_of_span_eq_top (spans : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  simpa [Set.range_subset_iff] using
    e.exists_subset_range_subset (linearIndepOn_empty ..) s.empty_subset spans.ge
end Module.Basis
def Submodule.IsSpannedBy {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : Submodule K V)
    (p : V → Prop) : Prop :=
  M ≤ span K {x ∈ M | p x}
namespace Submodule.IsSpannedBy
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {M : Submodule K V} {p p' : V → Prop}
end Submodule.IsSpannedBy
theorem MultilinearMap.map_mem_of_mem_span {R κ M N : Type*} [CommRing R] [Fintype κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : MultilinearMap R (fun _ : κ => M) N) {G : κ → Set M} {W : Submodule R N}
    (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W) {y : κ → M}
    (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W := by
  classical
  choose n c g eq using fun k ↦ Submodule.mem_span_set'.1 (hy k)
  rw [← funext eq, f.map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [f.map_smul_univ]
  exact W.smul_mem _ (hG _ fun k ↦ (g k (r k)).2)
namespace Submodule
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end Submodule
namespace Matrix
section ColumnSpace
variable {R m r : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype m] [Fintype r]
theorem exists_range_mulVecLin_eq_of_finrank_le {L : Submodule R (m → R)}
    (le : Module.finrank R L ≤ Fintype.card r) : ∃ C : Matrix m r R, C.mulVecLin.range = L := by
  classical
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le le
  let e : (r → R) ≃ₗ[R] L × (Fin k → R) := .ofFinrankEq _ _ (by simp [eq])
  refine ⟨(L.subtype ∘ₗ .fst R L _ ∘ₗ e.toLinearMap).toMatrix', ?_⟩
  simp [← toLin'_apply', LinearMap.range_comp, Submodule.map_top]
end ColumnSpace
section Complement
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {G : Matrix ι ι R}
  {U : Submodule R (ι → R)} {a : ι → R}
variable (G U) in
def perp : Submodule R (ι → R) := G.toBilin'.orthogonal U
theorem mem_perp_span {S : Set (ι → R)} : a ∈ G.perp (.span R S) ↔ ∀ x ∈ S, x ⬝ᵥ G *ᵥ a = 0 :=
  by
    simp only [perp, LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply']
    constructor
    · exact fun h x hx => h x (Submodule.subset_span hx)
    · intro h x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => simp
      | add y z _ _ h1 h2 => simp [add_dotProduct,h1,h2]
      | smul r y _ h => simp [smul_dotProduct,h]
end Complement
variable {α ι K : Type*} [Fintype ι] [Field K]
section Maximal
variable [DecidableEq ι]
theorem _root_.LinearIndependent.det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {v : ι → ι → R}
    (hv : LinearIndependent R v) : (of v).det ≠ 0 :=
  nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row hv)
theorem exists_det_ne_zero_of_span_eq_top {g : α → ι → K}
    (span_eq : Submodule.span K (Set.range g) = ⊤) : ∃ p : ι → α, (of fun i ↦ g (p i)).det ≠ 0 := by
  obtain ⟨e, mem⟩ := (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top span_eq
  choose p eq using mem
  use p
  simpa only [eq] using! e.linearIndependent.det_ne_zero
theorem exists_forall_mem_det_ne_zero_of_mem_span {R : Type*} [CommRing R] {A : Matrix α ι R}
    {S : ι → Set α} {M : Matrix ι ι R} (ne : M.det ≠ 0)
    (mem : ∀ i, M i ∈ Submodule.span R (A '' S i)) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  contrapose! ne
  refine detRowAlternating.toMultilinearMap.map_mem_of_mem_span (W := ⊥) (fun C hC ↦ ?_) mem
  choose p hp eq using hC
  exact funext eq ▸ ne p hp
variable {R C : Type*} [CommRing R] [Preorder C] {A : Matrix α ι R} {cost : α → C} {r : ι → α}
  (best : MinimalFor (fun r ↦ (A.submatrix r id).det ≠ 0) (cost ∘ ·) r)
include best
theorem det_eq_of_sub_mem_span_cheaper {B : Matrix ι ι R}
    (hB : ∀ i, B i - A (r i) ∈ Submodule.span R (A '' {a | cost a < cost (r i)})) :
    B.det = (A.submatrix r id).det := by
  let M (i) := A (r i)
  let E (i) := B i - M i
  have expand : B.det = ∑ t : Finset ι, det (t.piecewise E M) := by
    rw [← sub_add_cancel B M]
    exact detRowAlternating.toMultilinearMap.map_add_univ E M
  have mixed (t : Finset ι) (ht : t ≠ ∅) : det (t.piecewise E M) = 0 := by
    by_contra ne
    let S (i) := {a | cost a ≤ cost (r i) ∧ (i ∈ t → cost a < cost (r i))}
    have mem (i) : t.piecewise E M i ∈ Submodule.span R (A '' S i) := by
      by_cases hi : i ∈ t
      · simpa [S, hi, and_iff_right_of_imp le_of_lt] using hB i
      · exact Submodule.subset_span ⟨r i, by simp [S, hi, M]⟩
    obtain ⟨p, hp, minor_ne⟩ := exists_forall_mem_det_ne_zero_of_mem_span ne mem
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 ht
    have cheaper : cost ∘ p < cost ∘ r := Pi.lt_def.2 ⟨fun i ↦ (hp i).1, j, (hp j).2 hj⟩
    exact best.not_prop_of_lt cheaper minor_ne
  rw [expand, Fintype.sum_eq_single ∅ mixed, Finset.piecewise_empty]
  rfl
theorem smul_notMem_span_cheaper [IsDomain R] {c : R} (hc : c ≠ 0) (j : ι) :
    c • A (r j) ∉ Submodule.span R (A '' {a | cost a < cost (r j)}) := fun mem ↦ by
  let M := A.submatrix r id
  have row (i) : M i = A (r i) := rfl
  have same : (M.updateRow j ((c + 1) • M j)).det = M.det :=
    det_eq_of_sub_mem_span_cheaper best fun i ↦ by
      by_cases i = j <;> simp [*, add_smul]
  simp [det_updateRow_smul, add_mul, hc, M, best.prop] at same
end Maximal
end Matrix
end

section
namespace Matrix
variable {l m n : Type} [Fintype m]
variable [Fintype l]
end Matrix
theorem Int.exists_dotProduct_eq_zero_norm_le {μ : Type} [Fintype μ] [Nonempty μ] {d : ℕ}
    {M : Fin d → μ → ℤ} (half : 2 * d ≤ Fintype.card μ) {U : ℝ} (hU : 1 ≤ U)
    (hM : ∀ j, ‖M j‖ ≤ U) :
    ∃ c ≠ 0, (∀ j, M j ⬝ᵥ c = 0) ∧ ‖c‖ ≤ Fintype.card μ * U := by
  set n := Fintype.card μ
  have hn : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos
  obtain rfl | pos := d.eq_zero_or_pos
  · exact ⟨1, one_ne_zero, by simp, by simpa using by bound⟩
  obtain ⟨c, ne, zero, le⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (.of M) (by simpa using by omega) (by simpa)
  have d_le : (d : ℝ) ≤ n - d := le_sub_iff_add_le.2 (mod_cast by omega)
  refine ⟨c, ne, congrFun zero, ?_⟩
  calc ‖c‖ ≤ (n * max 1 ‖M‖) ^ (d / (n - d) : ℝ) := by simpa using! le
    _ ≤ n * max 1 ‖M‖ := Real.rpow_le_self_of_one_le (by bound)
        (div_le_one_of_le₀ d_le (d.cast_nonneg.trans d_le))
    _ ≤ n * U := by grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 hM, max_eq_right hU]
end

section
open Set
section Grid
open MvPolynomial
variable {R ι κ : Type*} [CommRing R] [IsDomain R] {N : ℕ}
theorem MvPolynomial.exists_eval_add_natCast_ne_zero [Finite κ] {P : MvPolynomial κ R} (ne : P ≠ 0)
    (deg : P.totalDegree ≤ N) (inj : InjOn (Nat.cast : ℕ → R) (Iic N)) (x : κ → R) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ N) ∧ eval (fun j ↦ x j + n j) P ≠ 0 := by
  classical
  contrapose! ne with vanish
  refine eq_zero_of_eval_zero_at_prod_finset P (fun j ↦ (Finset.Iic N).image fun n : ℕ ↦ x j + n)
    (fun j ↦ ?_) fun y hy ↦ ?_
  · rw [Finset.card_image_of_injOn (by simpa [InjOn] using inj), Nat.card_Iic]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P j).trans deg)
  · choose n n_le eq using fun j ↦ Finset.mem_image.1 (hy j)
    exact _root_.funext eq ▸ vanish n fun j ↦ Finset.mem_Iic.1 (n_le j)
end Grid
section Infinite
variable {R M N : Type*} [Field R] [Infinite R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]
end Infinite
end

section
theorem Module.Basis.sum_apply_mul_apply_traceDual {L Ω ι : Type*} [Field L] [NumberField L]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [DecidableEq (L →+* Ω)] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (σ τ : L →+* Ω) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  let A : Matrix ι (L →ₐ[ℚ] Ω) Ω := .of fun i τ ↦ τ (b.traceDual i)
  let B : Matrix (L →ₐ[ℚ] Ω) ι Ω := .of fun σ i ↦ σ (b i)
  have traces : A * B = 1 := Matrix.ext fun i j ↦ by
    simp [A, B, Matrix.mul_apply, ← map_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul,
      Matrix.one_apply, eq_comm]
  have square : Fintype.card ι = Fintype.card (L →ₐ[ℚ] Ω) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  have inverse : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ square).1 traces
  simpa [A, B, Matrix.mul_apply, Matrix.one_apply, DFunLike.ext_iff] using
    congr($inverse σ.toRatAlgHom τ.toRatAlgHom)
end

section
open Cardinal Set
variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance
namespace AlgebraicIndependent
variable [IsDomain A] {x : ι → A}
end AlgebraicIndependent
section AlgebraicClosure
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
end AlgebraicClosure
section Selection
variable {k : Type*} [Field k] [IsDomain A] [Algebra k A] {x : ι → A}
end Selection
variable {k W L : Type*} [Field k] [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra W L]
  [IsScalarTower k W L]
end

section
def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A
namespace IsUnitIn
variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}
theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1
theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1
theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2
theorem mono {S' : Type*} [SetLike S' F] {B : S'} (hx : IsUnitIn A x) (hAB : (A : Set F) ⊆ B) :
    IsUnitIn B x :=
  ⟨hx.ne_zero, hAB hx.mem, hAB hx.inv_mem⟩
variable [SubmonoidClass S F]
end IsUnitIn
variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}
theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a := by
  simp [IsUnitIn, Submonoid.isUnit_iff_and]
theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := isUnitIn_iff_isUnit.2 ha
theorem ValuationSubring.valuation_eq_one_iff_isUnitIn (U : ValuationSubring F) {x : F} :
    U.valuation x = 1 ↔ IsUnitIn U x :=
  ⟨fun one ↦ ((U.valuation_eq_one_iff ⟨x, U.mem_of_valuation_le_one x one.le⟩).2 one).isUnitIn,
    fun unit ↦ (U.valuation_eq_one_iff ⟨x, unit.mem⟩).1 (isUnitIn_iff_isUnit.1 unit)⟩
omit [SubmonoidClass S F] in
theorem IsUnitIn.valuation_eq_one {x : F} (hx : IsUnitIn A x) {U : ValuationSubring F}
    (hU : (A : Set F) ⊆ U) : U.valuation x = 1 :=
  U.valuation_eq_one_iff_isUnitIn.2 (hx.mono hU)
end

section
abbrev ValuationSubring.IsOver {K : Type*} [Field K] (O : ValuationSubring K) (k : Type*)
    [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O
namespace FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}
end FunctionField
end

section
open Polynomial
namespace Valuation
variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)
variable [CommRing R] [Algebra R A]
theorem map_aeval_le_mul_pow {P : MvPolynomial σ R} {M γ : Γ} {d : ℕ} {x : σ → A}
    (bound : ∀ ν, v (algebraMap R A (P.coeff ν)) ≤ M) (one_le : 1 ≤ γ) (hx : ∀ i, v (x i) ≤ γ)
    (degree_le : P.totalDegree ≤ d) : v (MvPolynomial.aeval x P) ≤ M * γ ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun ν hν ↦ ?_
  simp only [map_mul, map_prod, map_pow]
  grw [bound, hx, Finset.prod_pow_eq_pow_sum, ← degree_le, ← MvPolynomial.le_totalDegree hν]
  exacts [le_rfl, fun _ _ ↦ zero_le]
theorem map_aeval_le {P : MvPolynomial σ R} {M : Γ}
    (bound : ∀ d, v (algebraMap R A (P.coeff d)) ≤ M) {x : σ → A} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.aeval x P) ≤ M := by
  simpa using v.map_aeval_le_mul_pow bound le_rfl hx le_rfl
end Valuation
namespace ValuationSubring
variable {K : Type*} [Field K]
end ValuationSubring
end

section
namespace ValuationSubring
variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}
def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }
theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le
end ValuationSubring
namespace FunctionField
open MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
section Dual
variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ] [DecidableEq σ]
  {D : σ → Derivation R A A} {u : σ → A} (dual : ∀ i j, D i (u j) = if i = j then 1 else 0)
include dual
end Dual
noncomputable def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K)
    (O : ValuationSubring K) : Subalgebra R K :=
  (A.saturation (A.toSubmonoid ⊓ MonoidHom.mker O.valuation) inf_le_left).copy
    {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
    (Set.ext (by simp [Subalgebra.mem_saturation_iff, and_assoc]))
structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  subset : (R : Set K) ⊆ O
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R
end FunctionField
end

section
open Filter Topology
namespace ValuationSubring
variable {K ι : Type*} [Field K] {O : ValuationSubring K}
theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]
end ValuationSubring
end

section
open IsLocalRing Polynomial
theorem Ideal.exists_valuationSubring_lt_one_iff {A K : Type*} [CommRing A] [Field K]
    (p : Ideal A) [p.IsPrime] (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩
theorem Valuation.residue_eq_zero_iff_lt_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : v.valuationSubring) :
    residue v.valuationSubring x = 0 ↔ v x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff]
namespace Valuation.IsEquiv
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {O : ValuationSubring K}
  {v : Valuation K Γ} (equiv : O.valuation.IsEquiv v)
end Valuation.IsEquiv
namespace ValuationSubring
variable {K L : Type*} [Field K] [Field L] (O : ValuationSubring K)
theorem isEquiv_valuation_comap (f : L →+* K) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.mpr (by simp [valuation_le_one_iff])
theorem valuation_comap_lt_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 :=
  (O.isEquiv_valuation_comap f).lt_one_iff_lt_one
abbrev LiesOver [Algebra K L] (U : ValuationSubring L) (O : ValuationSubring K) : Prop :=
  U.comap (algebraMap K L) = O
variable {O} in
theorem liesOver_of_valuation_lt_one [Algebra K L] {U : ValuationSubring L} (subset : U.IsOver O)
    (lt_one : ∀ a ∈ maximalIdeal O, U.valuation (algebraMap O L a) < 1) : U.LiesOver O := by
  refine le_antisymm (nonunits_le_nonunits.1 fun a ha ↦ ?_) fun a ha ↦ subset ⟨a, ha⟩
  obtain ⟨mem, small⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.1 ha
  exact (U.valuation_comap_lt_one_iff _).2 (lt_one ⟨a, mem⟩ small)
variable [IsAlgClosed K] (W : ValuationSubring K)
end ValuationSubring
end

section
open IntermediateField Module
namespace Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩
end Curve
end

section
namespace Valuation
variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
theorem exists_comap_eq_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (u : Valuation R Γ) (hu : u.supp = ⊥) :
    ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩
section MonoidAlgebra
open AddMonoidAlgebra Finset
variable {M : Type*} [AddCommMonoid M] (u : Valuation R Γ) (χ : AddChar M Γ)
noncomputable def supTerms (P : R[M]) : Γ := P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d
theorem supTerms_le_iff {P : R[M]} {γ : Γ} :
    u.supTerms χ P ≤ γ ↔ ∀ d, u (P.coeff d) * χ d ≤ γ :=
  Finset.sup_le_iff.trans <| forall_congr' fun d ↦ by by_cases P.coeff d = 0 <;> simp [*]
theorem le_supTerms (P : R[M]) (d : M) : u (P.coeff d) * χ d ≤ u.supTerms χ P :=
  (u.supTerms_le_iff χ).1 le_rfl d
theorem supTerms_single (d : M) (a : R) : u.supTerms χ (single d a) = u a * χ d := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [supTerms, bot_eq_zero, *]
theorem supTerms_add_le (P Q : R[M]) :
    u.supTerms χ (P + Q) ≤ max (u.supTerms χ P) (u.supTerms χ Q) :=
  Finset.sup_le fun d _ ↦ by
    grw [coeff_add, Finsupp.add_apply, u.map_add, ← max_mul_mul_right, le_supTerms, le_supTerms]
theorem supTerms_mul_le (P Q : R[M]) : u.supTerms χ (P * Q) ≤ u.supTerms χ P * u.supTerms χ Q := by
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, ← sum_product']
  refine sum_induction _ (u.supTerms χ · ≤ _)
    (fun F G hF hG ↦ (u.supTerms_add_le χ F G).trans (max_le hF hG)) bot_le fun (a, b) _ ↦ ?_
  grw [supTerms_single, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, le_supTerms, le_supTerms]
theorem exists_supTerms_lt_and_forall_eq {P : R[M]} (ne : u.supTerms χ P ≠ 0) :
    ∃ P', u.supTerms χ P' < u.supTerms χ P ∧ (P + P').coeff.support.Nonempty ∧
      ∀ d ∈ (P + P').coeff.support, u ((P + P').coeff d) * χ d = u.supTerms χ P := by
  classical
  have pos : ⊥ < u.supTerms χ P := bot_eq_zero.trans_lt (zero_lt_iff.2 ne)
  obtain ⟨d, mem, largest⟩ := (Finset.le_sup_iff pos).1 le_rfl
  let P' : R[M] := .ofCoeff (-P.coeff.filter fun d ↦ u (P.coeff d) * χ d < u.supTerms χ P)
  refine ⟨P', (Finset.sup_lt_iff pos).2 (by simp +contextual [P']),
    ⟨d, by simpa [P', largest.not_gt] using mem⟩, fun e ↦ ?_⟩
  obtain large | small := (u.le_supTerms χ P e).eq_or_lt
  · simp [P', large]
  · simp [P', small]
variable [UniqueSums M]
theorem supTerms_mul (P Q : R[M]) : u.supTerms χ (P * Q) = u.supTerms χ P * u.supTerms χ Q := by
  set N := u.supTerms χ
  refine (u.supTerms_mul_le χ P Q).eq_of_not_lt fun lt : N (P * Q) < N P * N Q ↦ ?_
  obtain ⟨P', P_lt : N P' < N P, P_ne, P_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (left_ne_zero_of_mul lt.ne_zero)
  obtain ⟨Q', Q_lt : N Q' < N Q, Q_ne, Q_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (right_ne_zero_of_mul lt.ne_zero)
  have small := calc N ((P + P') * (Q + Q'))
    _ ≤ max (max (N (P * Q)) (N P * N Q')) (max (N P' * N Q) (N P' * N Q')) := by
      grw [add_mul, mul_add, mul_add, ← supTerms_mul_le, ← supTerms_mul_le, ← supTerms_mul_le,
        ← supTerms_add_le, ← supTerms_add_le, ← supTerms_add_le]
    _ < N P * N Q := by simp [lt, P_lt, Q_lt, P_lt.pos, Q_lt.pos, mul_lt_mul'']
  obtain ⟨a, ha, b, hb, unique⟩ := UniqueSums.uniqueAdd_of_nonempty P_ne Q_ne
  refine small.not_ge (le_of_eq_of_le ?_ (u.le_supTerms χ _ (a + b)))
  rw [coeff_mul_add_of_uniqueAdd unique, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, P_eq a ha,
    Q_eq b hb]
noncomputable def monoidGauss : Valuation R[M] Γ where
  toFun := u.supTerms χ
  map_zero' := bot_eq_zero
  map_one' := by simp [one_def, supTerms_single]
  map_mul' := u.supTerms_mul χ
  map_add_le_max' := u.supTerms_add_le χ
end MonoidAlgebra
end Valuation
open MvPolynomial in
theorem ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero {K : Type*} [Field K]
    (O : ValuationSubring K) {τ : Type*} (P : MvPolynomial τ K) :
    ∃ (c : K) (Q : MvPolynomial τ O), Q.map (IsLocalRing.residue O) ≠ 0 ∧
      P = .C c * Q.map (algebraMap O K) := by
  obtain rfl | hP := eq_or_ne P 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm, largest⟩ :=
    P.support.exists_max_image (O.valuation <| P.coeff ·) (support_nonempty.2 hP)
  have ne : P.coeff m ≠ 0 := mem_support_iff.1 hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ Set.range (MvPolynomial.map (algebraMap O K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc ↦ ?_
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, O.div_mem_of_valuation_le (largest d (support_smul hd))⟩, div_eq_inv_mul ..⟩
  have one : Q.coeff m = 1 := Subtype.ext (by simpa [coeff_map, ne] using congr(($hQ).coeff m))
  exact ⟨P.coeff m, Q, fun zero ↦ by simpa [coeff_map, one] using congr(($zero).coeff m),
    by rw [hQ, ← smul_eq_C_mul, smul_inv_smul₀ ne]⟩
section Integral
open Polynomial
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}
end Integral
end

section
theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)
namespace FunctionField
open ValuationSubring (ne_zero_of_valuation_eq_one)
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}
section Fractions
variable {N : Submonoid K} (eq : R = A.saturation (A.toSubmonoid ⊓ N) inf_le_left) (ne : 0 ∉ N)
include eq ne
theorem isLocalization_of_eq_saturation (le : A ≤ R) :
    letI := (Subalgebra.inclusion le).toAlgebra
    IsLocalization (N.comap A.val) R := by
  let := (Subalgebra.inclusion le).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨s, hs⟩ ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have s_ne : (s : K) ≠ 0 := ne_of_mem_of_not_mem hs ne
    have inv_mem : (s : K)⁻¹ ∈ R := eq.ge ⟨s, ⟨s.2, hs⟩, by simp [s_ne]⟩
    exact isUnitIn_iff_isUnit.mp ⟨s_ne, le s.2, inv_mem⟩
  · obtain ⟨s, ⟨hsA, hs⟩, hsx⟩ := eq.le x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective le hab]⟩
end Fractions
theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl
theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩
theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)
theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩
theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun _ _ unit ↦ (O.valuation_eq_one_iff_isUnitIn.1 unit).inv_mem
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem
noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra
variable (A O) in
noncomputable abbrev valueOneSubmonoid : Submonoid A := (MonoidHom.mker O.valuation).comap A.val
instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization (valueOneSubmonoid A O) (localAt A O) :=
  isLocalization_of_eq_saturation (Subalgebra.copy_eq ..) (by simp) _
def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)
instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _
theorem mem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∈ centre A O hA ↔ O.valuation (a : K) < 1 :=
  O.valuation_lt_one_iff ⟨a, hA a.2⟩
theorem notMem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∉ centre A O hA ↔ O.valuation (a : K) = 1 := by
  rw [mem_centre, not_lt, ((O.valuation_le_one_iff a).mpr (hA a.2)).ge_iff_eq]
instance (hA : (A : Set K) ⊆ O) : IsLocalization.AtPrime (localAt A O) (centre A O hA) := by
  convert isLocalization_localAt_valuation_eq_one A O
  exact Submonoid.ext fun _ ↦ notMem_centre hA
theorem exists_eq_centre (p : Ideal A) [p.IsPrime] :
    ∃ (O : ValuationSubring K) (hA : (A : Set K) ⊆ O), p = centre A O hA := by
  obtain ⟨O, chevalley : ∀ a : A, a.1 ∈ O ∧ (O.valuation a < 1 ↔ a ∈ p)⟩ :=
    p.exists_valuationSubring_lt_one_iff A.val.toRingHom
      fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
  exact ⟨O, fun a ha ↦ (chevalley ⟨a, ha⟩).1,
    Ideal.ext fun a ↦ ((mem_centre _).trans (chevalley a).2).symm⟩
section Curve
variable {F : Type*} [Field F] [Algebra F K] {B : Subalgebra F K} [IsIntegrallyClosedIn B K]
end Curve
end FunctionField
end

section
open MvPolynomial IsLocalRing IntermediateField
namespace Valuation
variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}
variable (K) in
structure IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)
namespace IsGaussFamily
variable (h : v.IsGaussFamily K T)
include h
theorem of_isEquiv {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] {v' : Valuation L Γ'}
    (equiv : v.IsEquiv v') : v'.IsGaussFamily K T where
  le_one i := equiv.le_one_iff_le_one.1 (h.le_one i)
  coeff_le P d := (equiv _ _).1 (h.coeff_le P d)
end IsGaussFamily
theorem isGaussFamily_iff_primitive {O : ValuationSubring K}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) :
    v.IsGaussFamily K T ↔ ∀ Q : MvPolynomial ι O, Q.map (residue O) ≠ 0 → v (aeval T Q) = 1 := by
  refine ⟨fun h Q primitive ↦ ?_, fun unit ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  ·
    subst hO
    obtain ⟨d, unit⟩ := MvPolynomial.ne_zero_iff.1 primitive
    rw [coeff_map, Ne, residue_eq_zero_iff_lt_one, not_lt] at unit
    refine le_antisymm (v.map_aeval_le (Q.coeff · |>.2) h.le_one) (unit.trans ?_)
    simpa [coeff_map, aeval_map_algebraMap] using h.coeff_le (Q.map (algebraMap _ K)) d
  · simpa using (unit (X i) (by simp)).le
  ·
    obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
    have integral : v (algebraMap K L (Q.coeff d).1) ≤ 1 := hO.ge (Q.coeff d).2
    simpa [coeff_map, aeval_map_algebraMap, unit Q primitive] using
      mul_le_mul_right integral (v (algebraMap K L c))
namespace IsGaussFamily
variable (h : v.IsGaussFamily K T)
include h
omit h in
theorem _root_.ValuationSubring.exists_eq_mul_aeval_div_aeval (O : ValuationSubring K) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : ∃ (c : K) (P Q : MvPolynomial ι O), P.map (residue O) ≠ 0 ∧
      Q.map (residue O) ≠ 0 ∧ x = algebraMap K L c * (aeval T P / aeval T Q) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  obtain ⟨a, P, hP, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain ⟨b, Q, hQ, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero Q
  exact ⟨a / b, P, Q, hP, hQ, by simp [aeval_map_algebraMap, mul_div_mul_comm]⟩
section LocalRing
variable {B : Subring L} (mem : ∀ i, T i ∈ B)
  (constants : ∀ c, v (algebraMap K L c) ≤ 1 → algebraMap K L c ∈ B)
  (inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B) {x : L} (hx : x ∈ adjoin K (Set.range T))
include mem constants inverses hx
theorem exists_eq_mul_unit : ∃ c, ∃ u ∈ B, v u = 1 ∧ x = algebraMap K L c * u := by
  let O := (v.comap (algebraMap K L)).valuationSubring
  have polynomial (P : MvPolynomial ι O) : aeval T P ∈ B :=
    P.eval₂_mem (fun d _ ↦ constants _ (P.coeff d).2) mem
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive rfl).1 h
  exact ⟨c, _, mul_mem (polynomial P) (inverses _ (polynomial Q) (unit Q hQ)),
    by simp [unit P hP, unit Q hQ], by rw [div_eq_mul_inv]⟩
end LocalRing
variable {x : L}
theorem exists_valuation_eq_valuation_algebraMap (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨c, u, -, unit, rfl⟩ := h.exists_eq_mul_unit (B := ⊤) (by simp) (by simp) (by simp) hx
  exact ⟨c, by simp [unit]⟩
end IsGaussFamily
theorem _root_.ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.LiesOver O ∧ U.valuation.IsGaussFamily K T := by
  have independent : AlgebraicIndependent O T := hT.restrictScalars O.subtype_injective
  obtain ⟨U, centre⟩ : ∃ U : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      aeval T Q ∈ U ∧ (U.valuation (aeval T Q) < 1 ↔ Q.map (residue O) = 0) :=
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := ι) (residue O))
    (RingHom.ker (MvPolynomial.map (residue O))).exists_valuationSubring_lt_one_iff
      (aeval T).toRingHom fun Q root ↦ by simp [independent.eq_zero_of_aeval_eq_zero Q root]
  have constants : U.IsOver O := fun c ↦ by simpa using (centre (C c)).1
  have above : U.LiesOver O := ValuationSubring.liesOver_of_valuation_lt_one constants fun c hc ↦ by
    simpa using (centre (C c)).2.mpr (by simpa)
  have ring : (U.valuation.comap (algebraMap K L)).valuationSubring = O :=
    SetLike.ext (by simp [← above])
  refine ⟨U, above, (isGaussFamily_iff_primitive ring).2 fun Q primitive ↦ ?_⟩
  exact (U.valuation_le_one ⟨_, (centre Q).1⟩).eq_of_not_lt (mt (centre Q).2.mp primitive)
variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}
end Valuation
end

section
open FunctionField IsLocalRing Module Polynomial
noncomputable section
namespace ValuationSubring
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {O : ValuationSubring F}
  {U : ValuationSubring L} {x y : L}
theorem LiesOver.isEquiv (hU : U.LiesOver O) :
    O.valuation.IsEquiv (U.valuation.comap (algebraMap F L)) :=
  hU ▸ U.isEquiv_valuation_comap _
section Valuation
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {a : F}
  (hU : U.LiesOver v.valuationSubring)
include hU
theorem LiesOver.comap_isEquiv : (U.valuation.comap (algebraMap F L)).IsEquiv v :=
  (v.isEquiv_valuation_valuationSubring.trans hU.isEquiv).symm
end Valuation
section IntegralClosure
variable (hU : U.LiesOver O)
include hU
variable [Algebra.IsAlgebraic F L]
end IntegralClosure
end ValuationSubring
end
end

section
open Module Function Real IsDedekindDomain
namespace NumberField
noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + log (rootDiscr K)
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable (K)
theorem log_rootDiscr : log (rootDiscr K) = log |(discr K : ℝ)| / finrank ℚ K := by
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero K), Int.cast_abs, inv_mul_eq_div]
theorem log_abs_discr_nonneg : 0 ≤ log |(discr K : ℝ)| := by
  simpa using log_intCast_nonneg (discr K)
theorem log_rootDiscr_nonneg : 0 ≤ log (rootDiscr K) := by
  rw [log_rootDiscr]
  exact div_nonneg (log_abs_discr_nonneg K) (Nat.cast_nonneg _)
theorem log_rootDiscr_le_log_abs_discr : log (rootDiscr K) ≤ log |(discr K : ℝ)| := by
  rw [log_rootDiscr]
  exact div_le_self (log_abs_discr_nonneg K) (Nat.one_le_cast.mpr finrank_pos)
@[simp] theorem log_rootDiscr_rat : log (rootDiscr ℚ) = 0 := by
  rw [rootDiscr_rat, log_one]
theorem one_le_logDegreeRootDiscr : 1 ≤ logDegreeRootDiscr K := by
  rw [logDegreeRootDiscr]
  linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
theorem hundred_mul_finrank_le_exp : 100 * finrank ℚ K ≤ exp (logDegreeRootDiscr K) := by
  have le : (8 : ℕ) + log (finrank ℚ K) ≤ logDegreeRootDiscr K := by
    rw [logDegreeRootDiscr, Nat.cast_ofNat]
    linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
  grw [← le, exp_add, exp_log (mod_cast finrank_pos), ← exp_one_pow, ← exp_one_gt_two]
  gcongr
  norm_num
theorem log_rootDiscr_le_logDegreeRootDiscr : log (rootDiscr K) ≤ logDegreeRootDiscr K :=
  le_add_of_nonneg_left (by positivity)
theorem one_le_one_add_log_finrank : 1 ≤ 1 + log (finrank ℚ K) :=
  le_add_of_nonneg_right (log_natCast_nonneg _)
theorem one_add_log_finrank_le : 1 + log (finrank ℚ K) ≤ finrank ℚ K := by
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.2 (finrank_pos (R := ℚ) (M := K)))]
noncomputable def degreeDiscrError (B : ℕ) : ℝ := (1 + log (finrank ℚ K)) ^ B + log (rootDiscr K)
section
variable {K} {A A' B B' : ℕ}
end
theorem logDegreeRootDiscr_le_mul_degreeDiscrError {B : ℕ} (hB : 0 < B) :
    logDegreeRootDiscr K ≤ 8 * degreeDiscrError K B := by
  grw [logDegreeRootDiscr, degreeDiscrError, ← le_self_pow₀ (one_le_one_add_log_finrank K) hB.ne']
  linarith [log_rootDiscr_nonneg K]
theorem degreeDiscrError_le (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B + log (rootDiscr K) := by
  grw [degreeDiscrError, one_add_log_finrank_le]
theorem degreeDiscrError_le_finrank_pow_mul (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * (1 + log |(discr K : ℝ)|) := by
  grw [degreeDiscrError_le, log_rootDiscr_le_log_abs_discr, mul_one_add,
    ← le_mul_of_one_le_left (log_abs_discr_nonneg K) (one_le_pow₀ (mod_cast finrank_pos))]
theorem logDegreeRootDiscr_le_mul :
    logDegreeRootDiscr K ≤ 8 * (finrank ℚ K * (1 + log |(discr K : ℝ)|)) := by
  grw [logDegreeRootDiscr_le_mul_degreeDiscrError K one_pos, degreeDiscrError_le_finrank_pow_mul,
    pow_one]
end NumberField
end

section
open scoped NNReal
namespace FunctionField
universe u
variable {L K : Type*} [Field L] [Field K] [Algebra L K]
theorem exists_valuation_comap_eq_and_valuationSubring_eq (u : Valuation L ℝ≥0)
    (O : ValuationSubring K)
    (powers : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ c : L, O.valuation x ^ n = O.valuation (algebraMap L K c))
    (above : O.LiesOver u.valuationSubring) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.valuationSubring = O := by
  have below := above.comap_isEquiv
  have : MulArchimedean O.ValueGroup := by
    refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
    obtain ⟨m, hm, c, hc⟩ := powers x
    obtain ⟨n, hn, d, hd⟩ := powers y
    have one_lt : 1 < u d := below.one_lt_iff_one_lt.1 ((one_lt_pow₀ large hn.ne').trans_eq hd)
    obtain ⟨e, le : u c ≤ u d ^ e⟩ := MulArchimedean.arch _ one_lt
    refine ⟨n * e, le_of_pow_le_pow_left₀ hm.ne' zero_le ?_⟩
    calc O.valuation x ^ m ≤ O.valuation (algebraMap L K (d ^ e)) :=
          hc.trans_le ((below ..).2 (by simpa))
      _ = O.valuation y ^ (n * e) := by simp [pow_mul, hd]
      _ ≤ _ := le_self_pow (one_le_pow₀ large.le) hm.ne'
  obtain ⟨w, hw : w.IsEquiv O.valuation⟩ := O.valuation.exists_isEquiv_real
  obtain ⟨c, hc, power : (w.rpow hc).comap (algebraMap L K) = u⟩ :=
    ((hw.comap _).trans below).exists_rpow_eq
  have equiv : (w.rpow hc).IsEquiv O.valuation := (w.isEquiv_rpow hc).symm.trans hw
  exact ⟨w.rpow hc, power, by simpa using (Valuation.isEquiv_iff_valuationSubring ..).1 equiv⟩
section Values
variable {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {T : ι → K}
  (h : v.IsGaussFamily L T) (basis : IsTranscendenceBasis L T) (z : K)
include h basis
theorem _root_.Valuation.IsGaussFamily.exists_pow_eq :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, v z ^ n = v (algebraMap L K c) := by
  obtain ⟨n, a, pos, -, ha⟩ :=
    v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (basis.isAlgebraic_field.isAlgebraic z)
  obtain ⟨c, hc⟩ := h.exists_valuation_eq_valuation_algebraMap a.2
  exact ⟨n, pos, c, ha.trans hc⟩
end Values
theorem _root_.IsTranscendenceBasis.exists_isGaussFamily {ι : Type*} {T : ι → K}
    (hT : IsTranscendenceBasis L T) (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.IsGaussFamily L T := by
  obtain ⟨O, above, gauss⟩ := u.valuationSubring.exists_isGaussFamily hT.1
  obtain ⟨v, extension, rfl⟩ :=
    exists_valuation_comap_eq_and_valuationSubring_eq u O (gauss.exists_pow_eq hT) above
  exact ⟨v, extension, gauss.of_isEquiv v.isEquiv_valuation_valuationSubring.symm⟩
variable (K) in
theorem exists_valuation_comap_eq (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u :=
  let ⟨_, basis⟩ := exists_isTranscendenceBasis L K
  (basis.exists_isGaussFamily u).imp fun _ ↦ And.left
end FunctionField
end

section
open IsDedekindDomain
namespace NumberField
inductive Place (K : Type*) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))
namespace Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
noncomputable def under : Place L → Place K
  | infinite v => infinite (v.comap (algebraMap K L))
  | finite v => finite (v.under (𝓞 K))
end Place
end NumberField
end

section
open Module Function Real IsDedekindDomain
theorem AbsoluteValue.det_le_exp {K ι : Type*} [Field K] (w : AbsoluteValue K ℝ) [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {a b : ι → ℝ} (hA : ∀ i j, w (A i j) ≤ exp (a i + b j)) :
    w A.det ≤ exp (∑ i, a i + ∑ j, b j + w.arch * log (Fintype.card ι).factorial) := by
  grw [w.apply_det_le (by simpa only [exp_add] using hA), ← exp_sum, ← exp_sum, ← exp_add,
    exp_add _ (_ * _), exp_nat_mul, ← le_exp_log, mul_comm]
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace Place
noncomputable def localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg ℤ
noncomputable def valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.p / v.asIdeal.ramificationIdx (𝓞 ℚ)
theorem valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.prime_p.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos _)
theorem valueGroupStep_nonneg : ∀ w : Place K, 0 ≤ w.valueGroupStep
  | infinite _ => le_rfl
  | finite v => (valueGroupStep_finite_pos v).le
protected noncomputable def abs : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))
noncomputable abbrev arch (w : Place K) : ℕ := w.abs.arch
@[simp] theorem arch_infinite (v : InfinitePlace K) : (infinite v).arch = 1 :=
  AbsoluteValue.arch_eq_one (v.map_natCast 2)
@[simp] theorem arch_finite (v : HeightOneSpectrum (𝓞 K)) : (finite v).arch = 0 :=
  if_pos (v.isNonarchimedean_adicAbv _)
@[simp] theorem abs_infinite (v : InfinitePlace K) (x : K) : (infinite v).abs x = v x := rfl
@[simp] theorem under_finite (v : HeightOneSpectrum (𝓞 L)) :
    (finite v).under K = finite (v.under (𝓞 K)) := rfl
theorem localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos _) (v.asIdeal.inertiaDeg_pos ℤ)
theorem valueGroupStep_under (w : HeightOneSpectrum (𝓞 L)) :
    ((finite w).under K).valueGroupStep = w.asIdeal.ramificationIdx (𝓞 K) *
    (finite w).valueGroupStep := by
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) := w.asIdeal.ramificationIdx_pos (𝓞 K)
  simp only [under_finite, valueGroupStep, w.p_under,
    (w.under (𝓞 K)).asIdeal.ramificationIdx_tower (R := 𝓞 ℚ) w.asIdeal, Nat.cast_mul]
  field_simp
theorem valueGroupStep_under_rat (v : HeightOneSpectrum (𝓞 K)) :
    ((finite v).under ℚ).valueGroupStep = log v.p := by
  rw [valueGroupStep_under]
  exact mul_div_cancel₀ _ (mod_cast (v.asIdeal.ramificationIdx_pos _).ne')
theorem localDegree_mul_valueGroupStep (v : HeightOneSpectrum (𝓞 K)) :
    (finite v).localDegree * (finite v).valueGroupStep = v.logNorm := by
  rw [localDegree, Nat.cast_mul, mul_right_comm, ← valueGroupStep_under, valueGroupStep_under_rat,
    v.logNorm_eq_inertiaDeg_mul, mul_comm]
section Finite
variable (v : HeightOneSpectrum (𝓞 K))
theorem isNonarchimedean_abs_finite : IsNonarchimedean (finite v).abs :=
  v.isNonarchimedean_adicAbv _
theorem _root_.IsDedekindDomain.HeightOneSpectrum.adicAbv_eq_exp {b : NNReal} (hb : 1 < b) {x : K}
    (hx : x ≠ 0) : v.adicAbv hb x = exp (-(v.ord x * log b)) :=
  calc v.adicAbv hb x = b ^ WithZero.log (v.valuation K x) :=
        by
          have hh := WithZeroMulInt.toNNReal_neg_apply hb.ne_bot ((v.valuation K).ne_zero_iff.mpr hx)
          simpa only [NNReal.coe_zpow, WithZero.toAdd_unzero_eq_log] using! congrArg NNReal.toReal hh
    _ = _ := by
        rw [← rpow_intCast, rpow_def_of_pos (mod_cast hb.pos)]
        simp [HeightOneSpectrum.ord, Valuation.ord, mul_comm]
theorem abs_finite_eq_exp {x : K} (hx : x ≠ 0) :
    (finite v).abs x = exp (-(v.ord x * (finite v).valueGroupStep)) :=
  (v.adicAbv_eq_exp _ hx).trans congr(exp (-(_ * $(log_exp _))))
theorem log_abs_finite (x : K) :
    log ((finite v).abs x) = -(v.ord x * (finite v).valueGroupStep) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_finite_eq_exp v hx, log_exp]
theorem abs_finite_le_iff {x y : K} :
    (finite v).abs x ≤ (finite v).abs y ↔ v.valuation K x ≤ v.valuation K y :=
  (WithZeroMulInt.toNNReal_strictMono (one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))).le_iff_le
theorem abs_finite_le_one_iff {x : K} : (finite v).abs x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using abs_finite_le_iff v (x := x) (y := 1)
theorem abs_finite_le_exp_mul_valueGroupStep_iff {x : K} {n : ℤ} :
    (finite v).abs x ≤ exp (n * (finite v).valueGroupStep) ↔ v.valuation K x ≤ WithZero.exp n := by
  obtain ⟨y, ne, ord_eq⟩ := v.exists_ord_eq K (-n)
  simpa [abs_finite_eq_exp v ne, v.valuation_eq_exp_neg_ord ne, ord_eq] using
    abs_finite_le_iff v (y := y)
theorem abs_finite_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : (finite v).abs x ≤ 1 :=
  (abs_finite_le_one_iff v).mpr (v.valuation_le_one (⟨x, hx⟩ : 𝓞 K))
noncomputable def valueGroup : Place K → AddSubgroup ℝ
  | infinite _ => ⊤
  | finite v => .zmultiples (finite v).valueGroupStep
variable (w : Place K) {a b : ℝ}
@[simp] theorem log_abs_mem (x : K) : log (w.abs x) ∈ w.valueGroup := by
  cases w <;> simp [valueGroup, log_abs_finite]
@[simp] theorem log_iSup_abs_mem {ι : Type*} [Finite ι] (x : ι → K) :
    log (⨆ i, w.abs (x i)) ∈ w.valueGroup := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨i, attained⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simp [← attained]
theorem abs_finite_pow_localDegree (x : K) :
    (finite v).abs x ^ (finite v).localDegree = FinitePlace.mk v x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [(localDegree_pos _).ne']
  calc (finite v).abs x ^ (finite v).localDegree = exp (-(v.ord x * v.logNorm)) := by
        rw [abs_finite_eq_exp v hx, ← exp_nat_mul, ← localDegree_mul_valueGroupStep]
        ring_nf
    _ = FinitePlace.mk v x := ((FinitePlace.norm_embedding v x).trans (v.adicAbv_eq_exp _ hx)).symm
end Finite
theorem isIntegral_iff_abs_finite_le_one {x : K} :
    IsIntegral ℤ x ↔ ∀ v, (finite v).abs x ≤ 1 := by
  refine ⟨fun hx v ↦ abs_finite_le_one_of_isIntegral v hx, fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun v ↦ (abs_finite_le_one_iff v).mp (hx v)
  exact a.isIntegral_coe
@[simp] theorem abs_algebraMap (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.under K).abs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  cases w with
  | infinite w => rfl
  | finite w =>
    rw [abs_finite_eq_exp w (by simpa), w.ord_algebraMap, under_finite, abs_finite_eq_exp _ hx,
      ← under_finite, valueGroupStep_under]
    push_cast
    ring_nf
end Place
end NumberField
end

section
open Module Function Real IsDedekindDomain
open scoped BigOperators
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace Place
theorem finsum_eq {M : Type*} [AddCommMonoid M] {f : Place K → M} (hf : HasFiniteSupport f) :
    ∑ᶠ w, f w = ∑ v, f (infinite v) + ∑ᶠ v, f (finite v) := by
  have compl : (Set.range infinite)ᶜ = Set.range (finite (K := K)) := by ext (v | v) <;> simp
  rw [← finsum_mem_univ, ← Set.union_compl_self (Set.range infinite),
    finsum_mem_union' disjoint_compl_right (hf.inter_of_right _) (hf.inter_of_right _), compl,
    finsum_mem_range fun _ _ ↦ infinite.inj, finsum_mem_range fun _ _ ↦ finite.inj,
    finsum_eq_sum_of_fintype]
theorem hasFiniteSupport_iff_comp_finite {M : Type*} [Zero M] {f : Place K → M} :
    HasFiniteSupport f ↔ HasFiniteSupport fun v ↦ f (finite v) := by
  refine ⟨fun hf ↦ Set.Finite.preimage (fun _ _ _ _ ↦ finite.inj) hf, fun hf ↦ ?_⟩
  refine ((Set.finite_range infinite).union (hf.image finite)).subset ?_
  rintro (v | v) <;> simp
theorem hasFiniteSupport_log_abs (x : K) :
    HasFiniteSupport fun w : Place K ↦ log (w.abs x) := by
  simp only [hasFiniteSupport_iff_comp_finite, log_abs_finite]
  have u : HasFiniteSupport fun v : HeightOneSpectrum (𝓞 K) => (v.ord x : ℝ) :=
    (HeightOneSpectrum.hasFiniteSupport_ord _).intCast
  exact (u.fun_mul_left _).fun_neg
theorem _root_.Function.HasFiniteSupport.posLog {α : Type*} {f : α → ℝ}
    (hf : HasFiniteSupport fun w ↦ log (f w)) : HasFiniteSupport fun w ↦ log⁺ (f w) := by
  simp only [posLog_apply]
  fun_prop
theorem _root_.NumberField.hasFiniteSupport_log_abs_apply {ι : Type*} [Finite ι] (x : ι → K)
    (c : Place K → ι) : HasFiniteSupport fun w : Place K ↦ log (w.abs (x (c w))) :=
  (Set.finite_iUnion fun i ↦ hasFiniteSupport_log_abs (x i)).subset fun w hw ↦
    Set.mem_iUnion.2 ⟨c w, hw⟩
theorem hasFiniteSupport_log_iSup_abs {ι : Type*} [Finite ι] (x : ι → K) :
    HasFiniteSupport fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp [HasFiniteSupport]
  choose c attained using fun w : Place K ↦ exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simpa only [attained] using hasFiniteSupport_log_abs_apply x c
theorem hasFiniteSupport_arch : HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) :=
  hasFiniteSupport_iff_comp_finite.2 (by simp [HasFiniteSupport])
variable (L) in
theorem hasFiniteSupport_comp_under {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) :
    HasFiniteSupport fun w : Place L ↦ f (w.under K) :=
  hasFiniteSupport_iff_comp_finite.2
    (finite_preimage_under L (hasFiniteSupport_iff_comp_finite.1 hf))
end Place
noncomputable def placeAverage (f : Place K → ℝ) : ℝ :=
  (∑ᶠ w, w.localDegree * f w) / finrank ℚ K
variable {f g : Place K → ℝ}
@[simp] theorem placeAverage_zero : placeAverage (fun _ : Place K ↦ 0) = 0 := by
  simp [placeAverage]
theorem placeAverage_add (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w + g w) = placeAverage f + placeAverage g := by
  simp only [placeAverage, mul_add]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]
@[simp] theorem placeAverage_neg : placeAverage (fun w ↦ -f w) = -placeAverage f := by
  simp only [placeAverage, mul_neg, finsum_neg_distrib, neg_div]
theorem placeAverage_sub (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w - g w) = placeAverage f - placeAverage g := by
  simpa [sub_eq_add_neg] using placeAverage_add hf hg.fun_neg
@[simp] theorem placeAverage_const_mul (c : ℝ) :
    placeAverage (fun w ↦ c * f w) = c * placeAverage f := by
  simp only [placeAverage, ← mul_div_assoc, mul_finsum, mul_left_comm]
theorem placeAverage_sum {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i ∈ s, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, placeAverage (f i) := by
  simp only [placeAverage, Finset.mul_sum]
  rw [finsum_sum_comm s _ fun i hi ↦ (hf i hi).fun_mul_right _, Finset.sum_div]
theorem placeAverage_mono (hfg : ∀ w, f w ≤ g w) (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) : placeAverage f ≤ placeAverage g := by
  unfold placeAverage
  gcongr
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun w ↦ by grw [hfg]
theorem placeAverage_nonneg (hf : ∀ w, 0 ≤ f w) : 0 ≤ placeAverage f :=
  div_nonneg (finsum_nonneg fun w ↦ by positivity [hf w]) (by positivity)
theorem placeAverage_eq_sum {T : Finset (Place K)} (hT : ∀ w ∉ T, f w = 0) :
    placeAverage f = (∑ w ∈ T, w.localDegree * f w) / finrank ℚ K := by
  rw [placeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.mpr fun w hw ↦ by simp [hT w hw]
section Divisor
variable {b : HeightOneSpectrum (𝓞 K) → ℝ}
variable (b) in
noncomputable def Place.divisorSize : Place K → ℝ
  | infinite _ => 0
  | finite v => b v * (finite v).valueGroupStep
theorem Place.divisorSize_nonneg (hb : ∀ v, 0 ≤ b v) : ∀ w, 0 ≤ divisorSize b w
  | infinite _ => le_rfl
  | finite v => mul_nonneg (hb v) (valueGroupStep_nonneg _)
@[simp] theorem Place.divisorSize_mem (n : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∀ w, divisorSize (n ·) w ∈ w.valueGroup
  | infinite _ => trivial
  | finite _ => ⟨_, zsmul_eq_mul ..⟩
theorem Place.hasFiniteSupport_divisorSize (hb : HasFiniteSupport b) :
    HasFiniteSupport (divisorSize b) :=
  hasFiniteSupport_iff_comp_finite.2 (hb.mul_left _)
@[simp] theorem placeAverage_divisorSize : placeAverage (Place.divisorSize b) = primeAverage b := by
  refine congrArg (· / _) ?_
  calc _ = ∑ᶠ w ∈ Set.range Place.finite, w.localDegree * w.divisorSize b :=
        finsum_congr fun w ↦ by cases w <;> simp [Place.divisorSize]
    _ = ∑ᶠ v, b v * v.logNorm := by
        rw [finsum_mem_range fun _ _ ↦ Place.finite.inj]
        simp only [Place.divisorSize, mul_left_comm _ (b _), Place.localDegree_mul_valueGroupStep]
end Divisor
theorem InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]
theorem placeAverage_eq_embeddings_add_primeAverage {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb : ∀ v, f (.finite v) = b v * (Place.finite v).valueGroupStep)
    (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage f =
      (∑ σ : K →+* ℂ, f (.infinite (InfinitePlace.mk σ))) / finrank ℚ K + primeAverage b := by
  have infinite : ∑ v, (Place.infinite v).localDegree * f (.infinite v) =
      ∑ σ : K →+* ℂ, f (.infinite (.mk σ)) :=
    (InfinitePlace.sum_comp_mk_eq_sum_mult_mul fun v ↦ f (.infinite v)).symm
  have finite (v) : (Place.finite v).localDegree * f (.finite v) = b v * v.logNorm := by
    rw [hb, mul_left_comm, Place.localDegree_mul_valueGroupStep]
  rw [placeAverage, Place.finsum_eq (by fun_prop), infinite, finsum_congr finite, add_div,
    primeAverage]
@[simp] theorem placeAverage_arch : placeAverage (fun w : Place K ↦ (w.arch : ℝ)) = 1 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun _ ↦ 0) (by simp) (Place.hasFiniteSupport_iff_comp_finite.mpr (by simp [Function.HasFiniteSupport]))]
  simp [Embeddings.card, finrank_pos.ne']
@[simp] theorem placeAverage_arch_mul (c : ℝ) :
    placeAverage (fun w : Place K ↦ w.arch * c) = c := by
  simp [mul_comm _ c, placeAverage_const_mul]
@[simp] theorem placeAverage_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ log (w.abs x)) = 0 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun v ↦ -v.ord x)
    (fun v ↦ by rw [Place.log_abs_finite, neg_mul]) (Place.hasFiniteSupport_log_abs _)]
  simp [sum_log_norm_embedding, primeAverage_ord, normalizedLogAbsNorm]
variable (L) in
theorem sum_embeddings_comp_div_finrank (F : (K →+* ℂ) → ℝ) :
    (∑ φ : L →+* ℂ, F (φ.comp (algebraMap K L))) / finrank ℚ L = (∑ ψ, F ψ) / finrank ℚ K := by
  classical
  have card (ψ : K →+* ℂ) :
      Fintype.card {φ : L →+* ℂ // φ.comp (algebraMap K L) = ψ} = finrank K L := by
    let := ψ.toAlgebra
    rw [← AlgHom.card K L ℂ]
    exact Fintype.card_congr
      { toFun φ := ⟨φ.1, RingHom.congr_fun φ.2⟩
        invFun φ := ⟨φ, φ.comp_algebraMap⟩ }
  rw [← Fintype.sum_fiberwise' (RingHom.comp · (algebraMap K L)), ← finrank_mul_finrank ℚ K L]
  simp [card, ← Finset.mul_sum, mul_comm (finrank ℚ K : ℝ), mul_div_mul_left, finrank_pos.ne']
variable (L) in
theorem placeAverage_under (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage (fun w : Place L ↦ f (w.under K)) = placeAverage f := by
  let b (v : HeightOneSpectrum (𝓞 K)) := f (.finite v) / (Place.finite v).valueGroupStep
  have hb (v) : f (.finite v) = b v * (Place.finite v).valueGroupStep :=
    (div_mul_cancel₀ _ (Place.valueGroupStep_finite_pos v).ne').symm
  have finite : HasFiniteSupport b := (Place.hasFiniteSupport_iff_comp_finite.1 hf).fun_mul_left _
  rw [placeAverage_eq_embeddings_add_primeAverage hb,
    ← sum_embeddings_comp_div_finrank L, ← primeAverage_under L finite]
  refine placeAverage_eq_embeddings_add_primeAverage (fun w ↦ ?_)
    (Place.hasFiniteSupport_comp_under L hf)
  rw [Place.under_finite, hb, ← Place.under_finite, Place.valueGroupStep_under]
  ring
theorem placeAverage_indicator_valueGroupStep (S : Set (Place K)) :
    placeAverage (S.indicator Place.valueGroupStep) = truncatedCount {v | .finite v ∈ S} := by
  rw [truncatedCount_eq_primeAverage, ← placeAverage_divisorSize]
  congr with (_ | _) <;> simp [Set.indicator, Place.divisorSize, Place.valueGroupStep]
namespace FinitePlace
variable (v : FinitePlace K)
theorem apply_eq_abs_pow (x : K) :
    v x = (Place.finite v.maximalIdeal).abs x ^ (Place.finite v.maximalIdeal).localDegree := by
  rw [Place.abs_finite_pow_localDegree, mk_maximalIdeal]
theorem finrank_mul_placeAverage (hf : HasFiniteSupport f := by fun_prop) :
    finrank ℚ K * placeAverage f = ∑ v : InfinitePlace K, v.mult * f (.infinite v) +
      ∑ᶠ v : FinitePlace K,
        (Place.finite v.maximalIdeal).localDegree * f (.finite v.maximalIdeal) := by
  rw [placeAverage, mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), Place.finsum_eq (by fun_prop),
    ← finsum_comp_equiv equivHeightOneSpectrum]
  rfl
end FinitePlace
end NumberField
end

section
open Module Function Real IsDedekindDomain NumberField
variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]
variable (K L) in
noncomputable abbrev NumberField.inverseDifferent : Submodule (𝓞 L) L :=
  Submodule.traceDual (𝓞 K) K 1
namespace IsDedekindDomain.HeightOneSpectrum
variable (K) in
noncomputable def differentExponent (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L))
variable (K L) in
theorem hasFiniteSupport_differentExponent :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦ (w.differentExponent K : ℝ) :=
  (Ideal.finite_factors differentIdeal_ne_bot).subset fun _ ne ↦
    dvd_of_multiplicity_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ne))
variable (w : HeightOneSpectrum (𝓞 L))
theorem count_differentIdeal :
    FractionalIdeal.count L w (differentIdeal (𝓞 K) (𝓞 L)) = w.differentExponent K := by
  rw [FractionalIdeal.count_coe L w differentIdeal_ne_bot,
    Ideal.count_associates_factors_eq differentIdeal_ne_bot w.isPrime w.ne_bot,
    w.count_normalizedFactors_eq_multiplicity differentIdeal_ne_bot, differentExponent]
theorem _root_.NumberField.mem_inverseDifferent_iff_valuation_le {x : L} :
    x ∈ inverseDifferent K L ↔
      ∀ v : HeightOneSpectrum (𝓞 L), v.valuation L x ≤ .exp (v.differentExponent K : ℤ) := by
  let 𝔇 : FractionalIdeal (nonZeroDivisors (𝓞 L)) L := differentIdeal (𝓞 K) (𝓞 L)
  calc _ ↔ x ∈ 𝔇⁻¹ := by
        rw [show 𝔇 = _ from coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv,
          ← FractionalIdeal.mem_coe, FractionalIdeal.coe_dual_one]
    _ ↔ _ := by
        rw [𝔇⁻¹.mem_iff_forall_valuation_le (by simp [𝔇, differentIdeal_ne_bot])]
        simp [FractionalIdeal.count_inv, 𝔇, count_differentIdeal]
end IsDedekindDomain.HeightOneSpectrum
namespace NumberField
variable (K L) in
theorem log_rootDiscr_eq_add_primeAverage : log (rootDiscr L) = log (rootDiscr K) +
    primeAverage fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K := by
  have discr_eq : |(discr L : ℝ)| =
      Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) * |(discr K : ℝ)| ^ finrank K L := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ)
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L))
  have degree_eq : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K) =
      log (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))) / finrank ℚ L := by
    simpa [HeightOneSpectrum.count_differentIdeal, FractionalIdeal.coeIdeal_absNorm] using
      primeAverage_count (K := L) (differentIdeal (𝓞 K) (𝓞 L))
  have : 0 < finrank K L := finrank_pos
  rw [log_rootDiscr, log_rootDiscr, degree_eq, discr_eq,
    log_mul (by simp [Ideal.absNorm_eq_zero_iff, differentIdeal_ne_bot]) (by simp [discr_ne_zero]),
    log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field
variable (K) in
theorem log_rootDiscr_eq_primeAverage :
    log (rootDiscr K) = primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ v.differentExponent ℚ := by
  rw [log_rootDiscr_eq_add_primeAverage ℚ K, log_rootDiscr_rat, zero_add]
noncomputable abbrev Place.differentSize : Place K → ℝ := divisorSize (·.differentExponent ℚ)
theorem placeAverage_differentSize :
    placeAverage (Place.differentSize (K := K)) = log (rootDiscr K) := by
  simp [log_rootDiscr_eq_primeAverage]
theorem mem_inverseDifferent {z : F} :
    z ∈ inverseDifferent ℚ F ↔ ∀ x : 𝓞 F, ∃ c : ℤ, Algebra.trace ℚ F (z * x) = c := by
  simp [Submodule.mem_traceDual, Submodule.mem_one, eq_comm,
    Rat.ringOfIntegersEquiv.symm.surjective.exists]
variable (F) in
theorem exists_mem_inverseDifferent_sum_mul_eq_ite (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [DecidableEq (F →+* Ω)] :
    ∃ β : Free.ChooseBasisIndex ℤ (𝓞 F) → F, (∀ i, β i ∈ inverseDifferent ℚ F) ∧
      ∀ σ τ : F →+* Ω, ∑ i, σ (RingOfIntegers.basis F i) * τ (β i) = if σ = τ then 1 else 0 := by
  classical
  refine ⟨(integralBasis F).traceDual, fun i ↦ mem_inverseDifferent.2 fun x ↦ ?_, fun σ τ ↦ ?_⟩
  · exact ⟨(RingOfIntegers.basis F).repr x i, by
      simpa [mul_comm] using ((integralBasis F).traceDual.traceDual_repr_apply x i).symm⟩
  · simpa using (integralBasis F).sum_apply_mul_apply_traceDual σ τ
end NumberField
end
end

section
section
section Family
open SetLike
variable {K A B M : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [AddCommMonoid M]
  {𝒜 : M → Submodule K A}
instance SetLike.GradedMonoid.map [CommSemiring B] [Algebra K B] [GradedMonoid 𝒜]
    (f : A →ₐ[K] B) : GradedMonoid fun c ↦ (𝒜 c).map f.toLinearMap where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one f⟩
  mul_mem := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_graded ha hb, map_mul f a b⟩
variable (𝒜) [GradedMonoid 𝒜]
theorem Submodule.graded_pow_le (c : M) (m : ℕ) : 𝒜 c ^ m ≤ 𝒜 (m • c) := by
  induction m with
  | zero => simpa using one_mem_graded 𝒜
  | succ m ih =>
    rw [succ_nsmul]
    exact mul_le.mpr fun _ hx _ hy => mul_mem_graded (ih hx) hy
noncomputable def SetLike.reesRing : Subalgebra K (AddMonoidAlgebra A M) where
  carrier := {f | ∀ c, f.coeff c ∈ 𝒜 c}
  add_mem' hf hg c := add_mem (hf c) (hg c)
  mul_mem' hf hg c := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem fun a _ => sum_mem fun b _ => ite_mem.mpr ⟨?_, fun _ => zero_mem _⟩
    rintro rfl
    exact mul_mem_graded (hf a) (hg b)
  algebraMap_mem' a := (Finsupp.comap_lsingle_submodule 𝒜 0).ge (algebraMap_mem_graded 𝒜 a)
theorem SetLike.single_mem_reesRing {c : M} {a : A} : .single c a ∈ reesRing 𝒜 ↔ a ∈ 𝒜 c :=
  SetLike.ext_iff.1 (Finsupp.comap_lsingle_submodule 𝒜 c) a
end Family
namespace MvPolynomial
variable {σ M R : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {c c' : M}
  {f g : MvPolynomial σ R}
section Filtration
variable (R) [PartialOrder M]
noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}
noncomputable def weightGE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | c ≤ Finsupp.weight w a}
variable {R}
theorem mem_weightLE : f ∈ weightLE R w c ↔ ∀ a ∈ f.support, Finsupp.weight w a ≤ c :=
  mem_restrictSupport_iff R
theorem mem_weightGE : f ∈ weightGE R w c ↔ ∀ a ∈ f.support, c ≤ Finsupp.weight w a :=
  mem_restrictSupport_iff R
theorem mem_weightLE_one_iff_totalDegree_le {d : ℕ} :
    f ∈ weightLE R (1 : σ → ℕ) d ↔ f.totalDegree ≤ d := by
  simp [mem_weightLE, totalDegree, Finsupp.weight_apply]
theorem monomial_mem_weightLE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightLE R w (Finsupp.weight w a) := by
  simp [weightLE]
theorem monomial_mem_weightGE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightGE R w (Finsupp.weight w a) :=
  monomial_mem_weightLE (M := Mᵒᵈ) a r
theorem X_mem_weightLE (v : σ) : X v ∈ weightLE R w (w v) := by
  simp [X, weightLE, Finsupp.weight_single]
theorem X_mem_weightGE (v : σ) : X v ∈ weightGE R w (w v) :=
  X_mem_weightLE (M := Mᵒᵈ) v
theorem weightLE_mono : Monotone (weightLE R w) :=
  fun _ _ h => restrictSupport_mono R fun _ ha => ha.trans h
theorem exists_mem_weightLE [IsDirectedOrder M] (w : σ → M) (f : MvPolynomial σ R) :
    ∃ c, f ∈ weightLE R w c :=
  (f.support.finite_toSet.image (Finsupp.weight w)).bddAbove.imp fun _ hc ↦
    mem_weightLE.2 fun a ha ↦ hc ⟨a, ha, rfl⟩
variable [IsOrderedAddMonoid M]
theorem weightLE_le_weightLE_nsmul {w' : σ → ℕ} {d : ℕ} (hc : 0 ≤ c) (le : ∀ v, w v ≤ w' v • c) :
    weightLE R w' d ≤ weightLE R w (d • c) :=
  restrictSupport_mono R fun a ha ↦ calc
    a.weight w ≤ a.weight w' • c := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
      grw [le]
    _ ≤ d • c := nsmul_le_nsmul_left hc ha
instance gradedMonoid_weightLE (w : σ → M) : SetLike.GradedMonoid (weightLE R w) where
  one_mem := monomial_mem_weightLE 0 1
  mul_mem _ _ f g hf hg := by
    classical
    refine mem_weightLE.mpr fun a ha => ?_
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul f g ha)
    rw [map_add]
    exact add_le_add (mem_weightLE.mp hf x hx) (mem_weightLE.mp hg y hy)

instance gradedMonoid_weightGE (w : σ → M) : SetLike.GradedMonoid (weightGE R w) :=
  gradedMonoid_weightLE (M := Mᵒᵈ) w
end Filtration
section Substitution
variable {A τ : Type*} [CommSemiring A] [SetLike τ A] [AddSubmonoidClass τ A] (𝒜 : M → τ)
  [SetLike.GradedMonoid 𝒜] {φ : R →+* A} {x : σ → A}
theorem IsWeightedHomogeneous.eval₂_mem (hf : f.IsWeightedHomogeneous w c) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) : eval₂ φ x f ∈ 𝒜 c := by
  rw [eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hf (mem_support_iff.mp ha), ← zero_add (Finsupp.weight w a), Finsupp.weight_apply]
  exact SetLike.mul_mem_graded (hφ _) (SetLike.prod_pow_mem_graded 𝒜 w x a fun v _ => hx v)
theorem eval₂_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone fun c ↦ (𝒜 c : Set A))
    (hφ : ∀ r, φ r ∈ 𝒜 0) (hx : ∀ v, x v ∈ 𝒜 (w v)) (hf : f ∈ weightLE R w c) :
    eval₂ φ x f ∈ 𝒜 c := by
  rw [f.as_sum, eval₂_sum]
  exact sum_mem fun a ha => mono (mem_weightLE.mp hf a ha)
    ((isWeightedHomogeneous_monomial w a _ rfl).eval₂_mem 𝒜 hφ hx)
variable [Algebra R A] (ℬ : M → Submodule R A) [SetLike.GradedMonoid ℬ]
theorem IsWeightedHomogeneous.aeval_mem (hf : f.IsWeightedHomogeneous w c)
    (hx : ∀ v, x v ∈ ℬ (w v)) : aeval x f ∈ ℬ c :=
  hf.eval₂_mem ℬ (SetLike.algebraMap_mem_graded ℬ) hx
theorem aeval_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone ℬ) (hx : ∀ v, x v ∈ ℬ (w v))
    (hf : f ∈ weightLE R w c) : aeval x f ∈ ℬ c :=
  eval₂_mem_of_mem_weightLE ℬ mono (SetLike.algebraMap_mem_graded ℬ) hx hf
end Substitution
theorem exists_ne_zero_forall_eq_zero_of_card_lt {σ K C : Type*} [Field K] {S : Set (σ →₀ ℕ)}
    (f : C → Module.Dual K (MvPolynomial σ K)) (fewer : ENat.card C < S.encard) :
    ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ ∀ c, f c P = 0 := by
  have : Finite C := ENat.card_lt_top.1 fewer.lt_top
  let Φ := LinearMap.pi f ∘ₗ (restrictSupport K S).subtype
  obtain ⟨P, solves, ne_zero⟩ := Φ.ker.ne_bot_iff.1 fun injective ↦ fewer.not_ge <| by
    have independent := (basisRestrictSupport K S).linearIndependent.map' Φ injective
    simpa [rank_pi, ENat.card] using! Cardinal.toENat.monotone' independent.cardinal_lift_le_rank
  exact ⟨P, P.2, by simpa, congrFun solves⟩
end MvPolynomial
end

section
namespace MvPolynomial
section Semiring
variable {R σ τ : Type*} [CommSemiring R]
theorem totalDegree_map_le {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)
end Semiring
variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ℕ}
end MvPolynomial
end

section
theorem Real.exp_le_two_pow {x : ℝ} {n : ℕ} (le : 2 * x ≤ n) : exp x ≤ 2 ^ n :=
  have half_le : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc exp x ≤ exp (n * (1 / 2)) := exp_le_exp.2 (by linarith)
    _ ≤ exp (n * log 2) := by grw [half_le]
    _ = 2 ^ n := by rw [exp_nat_mul, exp_log two_pos]
theorem Real.pow_le_exp_mul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : c ^ m ≤ exp (m * c) :=
  (pow_le_pow_left₀ hc (by linarith [add_one_le_exp c]) m).trans_eq (exp_nat_mul ..).symm
theorem Real.log_natCast_le_log_natCast {a b : ℕ} (le : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using log_natCast_nonneg b
  · gcongr
theorem Real.mul_log_le_div_add {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 < a) :
    c * log x ≤ x / a + a * c ^ 2 :=
  calc c * log x = 2 * c * log √x := by linear_combination -2 * c * log_sqrt hx
    _ ≤ 2 * c * √x := by grw [log_le_self (sqrt_nonneg x)]
    _ ≤ a * c ^ 2 + a⁻¹ * √x ^ 2 := two_mul_le_add_mul_sq ha
    _ = x / a + a * c ^ 2 := by rw [sq_sqrt hx, inv_mul_eq_div, add_comm]
end

section
section WeightedSMul
variable {σ M : Type*} [CommMonoid M] {w : σ → ℕ} {x : σ → M}
def weightedSMul (w : σ → ℕ) (t : M) (x : σ → M) (i : σ) : M := t ^ w i * x i
@[simp] theorem weightedSMul_weight_one (t : M) : weightedSMul 1 t x = t • x :=
  funext fun _ ↦ by simp [weightedSMul]
end WeightedSMul
namespace MvPolynomial
variable {σ τ ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}
theorem IsWeightedHomogeneous.aeval_weightedSMul (hP : P.IsWeightedHomogeneous w d) (t : A)
    (y : σ → A) : aeval (weightedSMul w t y) P = t ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_pow,
    weightedSMul, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring
theorem IsHomogeneous.aeval_smul_eq_pow_mul (hP : P.IsHomogeneous d) (t : A) (x : σ → A) :
    MvPolynomial.aeval (t • x) P = t ^ d * MvPolynomial.aeval x P := by
  simpa using IsWeightedHomogeneous.aeval_weightedSMul hP t x
section Domain
variable {K : Type*} [CommRing K] [IsDomain K] [Infinite K] [Algebra R K] {x : σ → K}
end Domain
section Determinant
variable {S : Type*} [CommRing S] [DecidableEq ι] {m : ι → ℕ} {N : Matrix ι ι (MvPolynomial σ S)}
end Determinant
end MvPolynomial
end

section
namespace MvPolynomial
theorem IsWeightedHomogeneous.rename {σ τ R : Type*} [CommSemiring R] {w : τ → ℕ}
    {e : σ → τ} {P : MvPolynomial σ R} {d} (hP : P.IsWeightedHomogeneous (w ∘ e) d) :
    (rename e P).IsWeightedHomogeneous w d := fun m ne ↦ by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ ne
  exact (Finsupp.linearCombination_mapDomain ..).trans (hP hu)
theorem IsWeightedHomogeneous.smul_const {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → ℕ} {e} {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w e)
    (a : M) : f.IsWeightedHomogeneous (w · • a) (e • a) :=
  fun _ ne ↦ by simp [← hf ne, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]
variable {R A ι τ : Type*} [CommRing R] [CommRing A]
noncomputable def homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    MvPolynomial ι R :=
  ∑ i ∈ Finset.range (e + 1), X b ^ (e - i) * rename T (homogeneousComponent i f)
theorem isHomogeneous_homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    (homogenize b T e f).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] using
    (isHomogeneous_X_pow b (e - i)).mul
      ((homogeneousComponent_isHomogeneous i f).rename_isHomogeneous (f := T))
section Value
variable {b : ι} {T : τ → ι} {e : ℕ} {f : MvPolynomial τ R} {y : ι → A} {x : τ → A}
theorem aeval_homogenize [Algebra R A] (degree_le : f.totalDegree ≤ e)
    (hy : ∀ l, y (T l) = x l * y b) : aeval y (homogenize b T e f) = y b ^ e * aeval x f := by
  have scaled : y ∘ T = y b • x := by simp [_root_.funext_iff, hy, mul_comm]
  have components : ∑ i ∈ Finset.range (e + 1), homogeneousComponent i f = f := by
    rw [Finset.eventually_constant_sum (fun i ↦ homogeneousComponent_eq_zero i f)
      (Nat.succ_le_succ degree_le), sum_homogeneousComponent]
  calc aeval y (homogenize b T e f)
      = ∑ i ∈ Finset.range (e + 1), y b ^ e * aeval x (homogeneousComponent i f) := by
        rw [homogenize, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [aeval_rename, scaled, (homogeneousComponent_isHomogeneous i f).aeval_smul_eq_pow_mul,
          ← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hi)]
    _ = y b ^ e * aeval x f := by rw [← Finset.mul_sum, ← map_sum, components]
theorem eval₂_homogenize (degree_le : f.totalDegree ≤ e) (φ : R →+* A)
    (hy : ∀ l, y (T l) = x l * y b) : eval₂ φ y (homogenize b T e f) = y b ^ e * eval₂ φ x f :=
  let := φ.toAlgebra
  aeval_homogenize degree_le hy
variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L]
end Value
variable {H : MvPolynomial (Option τ) R} {d : ℕ}
end MvPolynomial
end

section
open Set
namespace MvPolynomial
variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]
noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X
@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _
theorem coeff_zero_onLine (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff 0 = aeval y P := by
  induction P using induction_on <;> simp [*]
theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  have linear (i) : (.C (y i) + v i • .X : Polynomial A).natDegree ≤ 1 := by compute_degree
  rw [onLine, ← aeval_map_algebraMap A, ← mul_one P.totalDegree]
  exact aeval_natDegree_le _ (totalDegree_map_le _ P) _ linear
theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at hH
  induction hH using Submodule.span_induction with
  | mem H product =>
    obtain ⟨f, isVariable, rfl⟩ := mem_pow_iff_prod.1 product
    choose i hi using isVariable
    simpa [← hi, Algebra.algebraMap_eq_smul_one] using Polynomial.coeff_prod_of_natDegree_le .univ
      (fun k ↦ .C (y (i k)) + v (i k) • .X) 1 fun k _ ↦ by compute_degree
  | _ => simp [*, Algebra.smul_def]
end MvPolynomial
end

section
open Module
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}
theorem house_le_iff_forall_embedding {x : K} : house x ≤ B ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B :=
  canonicalEmbedding.norm_le_iff x B
theorem house_le_iff_forall_infinitePlace {x : K} :
    house x ≤ B ↔ ∀ w : InfinitePlace K, w x ≤ B := by
  rw [house_le_iff_forall_embedding, InfinitePlace.le_iff_le]
theorem house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [house, map_sub] using norm_sub_le _ _
namespace House
noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)
scoped instance : NormOneClass (𝓞 K) := ⟨by change ‖canonicalEmbedding K ((1 : 𝓞 K) : K)‖ = 1; simp⟩
end House
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm
theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]
end NumberField
end

section
namespace Polynomial
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
theorem exists_mul_add_mul_eq_C_of_isCoprime {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {a b : R[X]}
    (coprime : IsCoprime (a.map (algebraMap R K)) (b.map (algebraMap R K))) :
    ∃ r ≠ 0, ∃ u v : R[X], u * a + v * b = C r := by
  let := algebra R K
  have := isLocalization (nonZeroDivisors R) K
  have one : algebraMap R[X] K[X] 1 ∈ (Ideal.span {a, b}).map (algebraMap R[X] K[X]) := by
    simpa [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] using! coprime
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors R).map C)] at one
  simpa [Ideal.mem_span_pair] using one
theorem _root_.Irreducible.exists_mul_add_mul_eq_C [UniqueFactorizationMonoid R] {p q : R[X]}
    (hp : Irreducible p) (pos : 0 < p.natDegree) (not_dvd : ¬p ∣ q) :
    ∃ r ≠ 0, ∃ u v : R[X], u * p + v * q = C r := by
  have primitive : p.IsPrimitive := hp.isPrimitive pos.ne'
  have irreducible : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 hp
  exact exists_mul_add_mul_eq_C_of_isCoprime
    (irreducible.coprime_iff_not_dvd.2 (mt primitive.dvd_of_fraction_map_dvd_fraction_map not_dvd))
theorem _root_.Irreducible.eval₂_eq_zero_iff_dvd [UniqueFactorizationMonoid R] {φ : R →+* S}
    {p : R[X]} {y : S} (hp : Irreducible p) (injective : Function.Injective φ)
    (root : p.eval₂ φ y = 0) (q : R[X]) : q.eval₂ φ y = 0 ↔ p ∣ q := by
  refine ⟨fun hq ↦ by_contra fun not_dvd ↦ ?_,
    fun dvd ↦ eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ y dvd root⟩
  rw [injective_iff_map_eq_zero] at injective
  obtain ⟨r, ne, u, v, bezout⟩ :=
    hp.exists_mul_add_mul_eq_C (natDegree_pos_of_eval₂_root hp.ne_zero φ root injective) not_dvd
  exact ne (injective r (by simpa [root, hq] using congr(eval₂ φ y $bezout).symm))
theorem exists_isPrimitive_eq_C_mul {P : ℚ[X]} (ne : P ≠ 0) : ∃ f : ℤ[X], f.IsPrimitive ∧
    f.natDegree = P.natDegree ∧ ∃ c ≠ 0, P = C c * f.map (algebraMap ℤ ℚ) := by
  obtain ⟨b, hb, clear⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have eq : P = C (Q.content / b : ℚ) * Q.primPart.map (algebraMap ℤ ℚ) := by
    ext i
    rw [Q.eq_C_content_mul_primPart] at clear
    simpa [field, mul_comm, nonZeroDivisors.ne_zero hb] using congr(($clear).coeff i).symm
  have c_ne := C_ne_zero.1 (left_ne_zero_of_mul (eq.symm.trans_ne ne))
  refine ⟨_, Q.isPrimitive_primPart, ?_, _, c_ne, eq⟩
  rw [eq, natDegree_C_mul c_ne, natDegree_map_eq_of_injective (RingHom.injective_int _)]
end Polynomial
end

section
open Module Function Real Matrix IsDedekindDomain
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem isIntegral_and_house_le_iff {x : K} {t : ℝ} :
    IsIntegral ℤ x ∧ house x ≤ exp t ↔ ∀ w : Place K, w.abs x ≤ exp (w.arch * t) := by
  rw [Place.isIntegral_iff_abs_finite_le_one, house_le_iff_forall_infinitePlace]
  constructor
  · rintro ⟨finite_le, infinite_le⟩ (v | v) <;> simp [finite_le, infinite_le]
  · exact fun le ↦ ⟨fun v ↦ by simpa using le (.finite v), fun v ↦ by simpa using le (.infinite v)⟩
end NumberField
end

section
namespace Matrix
variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}
variable [Fintype ι] [Fintype κ]
theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le (E := ℝ) Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)
theorem dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) : v ⬝ᵥ v ≤ Fintype.card ι * ‖v‖ ^ 2 :=
  sq ‖v‖ ▸ le_of_abs_le (abs_dotProduct_le_card_mul (norm_le_pi_norm v) (norm_le_pi_norm v))
end Matrix
end

section
open Finset
theorem Finset.add_le_sum_add_card_mul {ι : Type*} {s : Finset ι} {t : ι → ℝ} {h : ℝ}
    (lower : ∀ b ∈ s, -h ≤ t b) {a : ι} (mem : a ∈ s) :
    t a + h ≤ ∑ b ∈ s, t b + #s * h := by
  simpa [sum_add_distrib] using
    single_le_sum (fun b hb ↦ neg_le_iff_add_nonneg.1 (lower b hb)) mem
namespace Real
theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith
end Real
end

section
open Module Real Function Filter IsDedekindDomain
namespace NumberField
variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
section Radii
variable {r : Place K → ℝ}
theorem placeAverage_nonneg_of_abs_le {c : K} (hc : c ≠ 0) (le : ∀ w, w.abs c ≤ exp (r w))
    (hr : r.HasFiniteSupport := by fun_prop) : 0 ≤ placeAverage r :=
  (placeAverage_log_abs c).ge.trans <|
    placeAverage_mono (fun w ↦ (log_le_iff_le_exp (w.abs.pos hc)).2 (le w)) (Place.hasFiniteSupport_log_abs _) hr
theorem exists_forall_eq_mul_valueGroupStep (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) :
    ∃ n : HeightOneSpectrum (𝓞 K) → ℤ, n.HasFiniteSupport ∧
      ∀ v, r (.finite v) = n v * (Place.finite v).valueGroupStep := by
  choose n hn using fun v ↦ AddSubgroup.mem_zmultiples_iff.1 (mem (.finite v))
  refine ⟨n, (Place.hasFiniteSupport_iff_comp_finite.1 hr).subset fun v ↦ ?_, by simp [← hn]⟩
  simp [← hn, (Place.valueGroupStep_finite_pos v).ne']
end Radii
variable (K V ι) in
structure AdelicNorm where
  forms : Place K → V →ₗ[K] ι → K
  side : Place K → ι → ℝ
  injective : ∀ w, Injective (forms w)
  finite_range : (Set.range forms).Finite
  hasFiniteSupport_side : HasFiniteSupport side
  side_mem : ∀ w i, side w i ∈ w.valueGroup
namespace AdelicNorm
variable [Finite ι] (N : AdelicNorm K V ι)
noncomputable def localNorm (w : Place K) : AddGroupNorm V where
  toFun x := ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i)
  map_zero' := by simp
  neg' := by simp
  add_le' x y := by
    cases isEmpty_or_nonempty ι
    · simp
    refine ciSup_le fun i ↦ ?_
    grw [← Finite.le_ciSup _ i, ← Finite.le_ciSup _ i, map_add, Pi.add_apply, w.abs.add_le, mul_add]
  eq_zero_of_map_eq_zero' x zero := N.injective w <| funext fun i ↦ by
    simpa using nonpos_of_mul_nonpos_right ((Finite.le_ciSup _ i).trans zero.le) (exp_pos _)
noncomputable instance : CoeFun (AdelicNorm K V ι) fun _ ↦ Place K → AddGroupNorm V := ⟨localNorm⟩
theorem apply_eq (w : Place K) (x : V) : N w x = ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i) :=
  rfl
theorem smul_eq (w : Place K) (c : K) (x : V) : N w (c • x) = w.abs c * N w x := by
  simp [apply_eq, mul_iSup_of_nonneg (w.abs.nonneg c), mul_left_comm]
def comap (f : W →ₗ[K] V) (hf : Injective f) : AdelicNorm K W ι :=
  { N with
    forms w := N.forms w ∘ₗ f
    injective w := (N.injective w).comp hf
    finite_range := by simpa only [← Set.range_comp'] using N.finite_range.image (· ∘ₗ f) }
abbrev restrict (U : Submodule K V) : AdelicNorm K U ι := N.comap U.subtype U.injective_subtype
def IsShort (t : ℝ) (x : V) : Prop := ∀ w, N w x ≤ exp (w.arch * t)
def IsFormOfHeightLE (U : Submodule K V) (s : ℝ) (φ : Dual K V) : Prop :=
  ∃ β, HasFiniteSupport β ∧ placeAverage β ≤ s ∧ ∀ w, ∀ x ∈ U, w.abs (φ x) ≤ exp (β w) * N w x
def MeanLogDistLE (U : Submodule K V) (t : ℝ) (x : V) : Prop :=
  ∃ μ, HasFiniteSupport μ ∧ placeAverage μ ≤ t ∧ ∀ w, ∃ z ∈ U, N w (x + z) ≤ exp (μ w)
section
variable {N} {U U' : Submodule K V} {s t : ℝ} {x : V} {β : Place K → ℝ}
  {κ : Type*} [Finite κ] {N' : AdelicNorm K W κ}
theorem meanLogDistLE_of_mem (hx : x ∈ U) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), by have := Place.hasFiniteSupport_arch (K := K); fun_prop, by simp, fun _ ↦ ⟨_, neg_mem hx, by simp [exp_nonneg]⟩⟩
namespace MeanLogDistLE
variable (h : N.MeanLogDistLE U s x)
include h
end MeanLogDistLE
theorem IsFormOfHeightLE.add_nonneg {φ : Dual K V} (short : N.IsFormOfHeightLE U s φ)
    (near : N.MeanLogDistLE (U ⊓ φ.ker) t x) (hx : x ∈ U) (ne : φ x ≠ 0) : 0 ≤ s + t := by
  obtain ⟨β, _, β_le, bounded⟩ := short
  obtain ⟨μ, _, μ_le, near⟩ := near
  have value_le (w : Place K) : w.abs (φ x) ≤ exp (β w + μ w) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    calc w.abs (φ x) = w.abs (φ (x + z)) := by simp [φ.mem_ker.1 hz.2]
      _ ≤ exp (β w + μ w) := by grw [bounded w _ (add_mem hx hz.1), norm_le, exp_add]
  grw [placeAverage_nonneg_of_abs_le ne value_le, placeAverage_add, β_le, μ_le]
end
variable {w : Place K} {x : V} {r t : ℝ}
theorem le_iff (hr : 0 ≤ r := by positivity) :
    N w x ≤ r ↔ ∀ i, w.abs (N.forms w x i) ≤ exp (N.side w i) * r := by
  simp only [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  exact ⟨fun le i ↦ (Finite.le_ciSup _ i).trans le, (Real.iSup_le · hr)⟩
theorem abs_forms_le (i : ι) : w.abs (N.forms w x i) ≤ exp (N.side w i) * N w x :=
  N.le_iff.1 le_rfl i
theorem isShort_iff : N.IsShort t x ↔ ∀ w i, w.abs (N.forms w x i) ≤
    exp (N.side w i + w.arch * t) := by
  simp only [IsShort, N.le_iff (exp_nonneg _), exp_add]
theorem exists_forms_eq (pos : 0 < N w x) :
    ∃ i, N.forms w x i ≠ 0 ∧ exp (-N.side w i) * w.abs (N.forms w x i) = N w x := by
  cases isEmpty_or_nonempty ι
  · simp [apply_eq] at pos
  obtain ⟨i, eq : _ = N w x⟩ :=
    exists_eq_ciSup_of_finite (f := fun i ↦ exp (-N.side w i) * w.abs (N.forms w x i))
  exact ⟨i, fun zero ↦ by simp [← eq, zero] at pos, eq⟩
variable (w) in
theorem log_mem_valueGroup (hx : x ≠ 0) : log (N w x) ∈ w.valueGroup := by
  obtain ⟨i, ne, eq⟩ := N.exists_forms_eq (map_pos_of_ne_zero (N w) hx)
  simp [← eq, ne, log_mul, add_mem, N.side_mem]
theorem hasFiniteSupport_log (x : V) : HasFiniteSupport fun w ↦ log (N w x) := by
  have sides : ∀ᶠ w in cofinite, N.side w = 0 := N.hasFiniteSupport_side
  have values : ∀ᶠ w : Place K in cofinite, ∀ φ ∈ Set.range N.forms, log (⨆ i, w.abs (φ x i)) = 0 :=
    N.finite_range.eventually_all.2 fun φ _ ↦ Place.hasFiniteSupport_log_iSup_abs (φ x)
  show ∀ᶠ w in cofinite, log (N w x) = 0
  filter_upwards [sides, values] with w side_eq value_eq
  simpa [apply_eq, side_eq] using value_eq _ ⟨w, rfl⟩
theorem meanLogDistLE_log {U : Submodule K V} :
    N.MeanLogDistLE U (placeAverage fun w ↦ log (N w x)) x :=
  ⟨_, N.hasFiniteSupport_log x, le_rfl, fun w ↦ ⟨0, zero_mem _, by grw [add_zero, ← le_exp_log]⟩⟩
end AdelicNorm
end NumberField
end
end

section
section
open Finset Module
theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] {a : ι → ℤ} (ne : a ≠ 0) :
    ∃ d ≠ (0 : ℤ), ∃ m u : ι → ℤ, a = d • m ∧ m ⬝ᵥ u = 1 := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, by simpa [Finset.gcd_eq_zero_iff, funext_iff] using ne, m, u, funext (eq · (by simp)),
    hu.symm.trans one⟩
open Matrix MeasureTheory Submodule in
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  let b := Pi.basisFun ℝ ι
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (A.toLin' ⁻¹' Metric.ball 0 R) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simpa), ZSpan.fundamentalDomain_pi_basisFun,
      Real.volume_pi_Ico, Real.volume_pi_ball _ hR, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
    simpa [mul_pow, lt_inv_mul_iff₀, ne, mul_comm (2 ^ _ : ℝ)] using lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp [mulVec_neg])
    ((convex_ball 0 R).linear_preimage _) volume_lt
  choose x hx using (b.mem_span_iff_repr_mem ℤ y).1 mem
  obtain rfl : (↑) ∘ x = y := funext hx
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩
namespace Matrix
open Submodule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}
open Topology in
open scoped MatrixOrder in
theorem PosSemidef.one_le_pow_mul_det [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    1 ≤ (c * Fintype.card ι) ^ Fintype.card ι * A.det := by
  by_contra! lt
  let R := (c * Fintype.card ι)⁻¹
  have hR : 0 < R := by positivity
  rw [← lt_inv_mul_iff₀ (by positivity), mul_one, ← inv_pow] at lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  refine (long x ne).not_gt ((lt_div_iff₀' hc).1 ?_)
  calc _ ≤ (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.posSemidef.dotProduct_mulVec_nonneg ((↑) ∘ x)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ Fintype.card ι * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_norm_sq y
    _ < Fintype.card ι * √R ^ 2 := by gcongr
    _ = _ := by simp [R, hc.le, field]
omit [DecidableEq ι] in
theorem PosSemidef.exists_dotProduct_eq_one_le (hA : A.PosSemidef) {y : ι → ℤ} (ne : y ≠ 0) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ (↑) ∘ y ⬝ᵥ A *ᵥ (↑) ∘ y := by
  obtain ⟨d, d_ne, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one ne
  have one_le : (1 : ℝ) ≤ d * d := mod_cast Int.add_one_le_of_lt (mul_self_pos.2 d_ne)
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (hA.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le
theorem PosSemidef.posDef_of_one_le_mul [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) : A.PosDef :=
  hA.posDef_iff_det_ne_zero.2 <|
    right_ne_zero_of_mul (one_pos.trans_le (hA.one_le_pow_mul_det hc long)).ne'
theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hc : 0 < c) {c' : ℝ}
    (hc' : 0 < c') (lt : c * Fintype.card ι * (c' * Fintype.card ι) < 1)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ c' * ((↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x) < 1 := by
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ : ∃ y : ι → ℤ, y ≠ 0 ∧ c' * ((↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y) < 1 := by
    by_contra! inverse_long
    refine (pow_lt_one₀ (by positivity) lt (Fintype.card_ne_zero (α := ι))).not_ge ?_
    set n := Fintype.card ι
    calc 1 ≤ (c * n) ^ n * A.det * ((c' * n) ^ n * A⁻¹.det) :=
          one_le_mul_of_one_le_of_one_le (hA.posSemidef.one_le_pow_mul_det hc long)
            (inverse.one_le_pow_mul_det hc' inverse_long)
      _ = (c * n * (c' * n)) ^ n := by simp [mul_mul_mul_comm _ A.det, ← mul_pow, hA.det_pos.ne']
  obtain ⟨x, u, one, le⟩ := inverse.exists_dotProduct_eq_one_le ne
  exact ⟨x, u, one, by grw [le, short]⟩
end Matrix
end

section
theorem AddSubgroup.mem_of_isPreconnected {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    {N : AddSubgroup G} {S : Set X} {r : ℝ} {g : G} (p : G → X) (hS : IsPreconnected S)
    (dense : ∀ x ∈ S, ∃ a, dist x (p a) < r) (near : ∀ a b, dist (p a) (p b) < 2 * r → -a + b ∈ N)
    (zero_mem : p 0 ∈ S) (mem : p g ∈ S) : g ∈ N := by
  by_contra notMem
  let U (A : Set G) := Metric.thickening r (p '' A)
  have cover : S ⊆ U N ∪ U Nᶜ := by grind [Metric.mem_thickening_iff]
  have pos : 0 < r := (dense _ mem).elim fun _ ↦ dist_nonneg.trans_lt
  obtain ⟨x, -, near_in, near_out⟩ : (S ∩ (U N ∩ U Nᶜ)).Nonempty :=
    hS _ _ Metric.isOpen_thickening Metric.isOpen_thickening cover
      ⟨_, zero_mem, Metric.self_subset_thickening pos _ ⟨0, N.zero_mem, rfl⟩⟩
      ⟨_, mem, Metric.self_subset_thickening pos _ ⟨g, notMem, rfl⟩⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, near_a⟩ := Metric.mem_thickening_iff.1 near_in
  obtain ⟨_, ⟨b, hb, rfl⟩, near_b⟩ := Metric.mem_thickening_iff.1 near_out
  exact hb ((N.add_mem_cancel_left (neg_mem ha)).1
    (near a b (by linarith [dist_triangle_left (p a) (p b) x])))

end

section
open Finset Module Submodule Matrix
open scoped RealInnerProductSpace
universe u
theorem Real.inv_two_notMem_zmultiples_one : 2⁻¹ ∉ (AddSubgroup.zmultiples (1 : ℝ)) := fun ⟨k, eq⟩ ↦ by
  have double : 2 * k = 1 := Int.cast_injective (α := ℝ) (by simp_all)
  omega
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : AddSubgroup E)
variable [FiniteDimensional ℝ E] {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (hm : finrank ℝ E = m)
include hρ hm
theorem AddSubgroup.exists_inner_eq_one_mul_norm_le_one [NeZero m] [Nontrivial L]
    (long : ∀ z ∈ L, z ≠ 0 → 2 * m * ρ ≤ ‖z‖) :
    ∃ a, ∃ v ∈ L, ⟪a, v⟫ = 1 ∧ ρ * ‖a‖ ≤ 1 ∧ ∀ z ∈ L, ⟪a, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have : DiscreteTopology L.toIntSubmodule :=
    .of_forall_le_norm (by positivity) fun z ne ↦ long z z.2 (Subtype.coe_ne_coe.2 ne)
  let b : Basis _ ℤ L := finBasis ℤ L.toIntSubmodule
  have := b.index_nonempty
  let e := b.equivFun.symm
  let f := Fintype.linearCombination ℝ fun i ↦ (b i : E)
  let G := gram ℝ fun i ↦ (b i : E)
  have inner_eq (x y) : x ⬝ᵥ G *ᵥ y = ⟪f x, f y⟫ := star_dotProduct_gram_mulVec _ x y
  have f_eq (x) : f ((↑) ∘ x) = e x := by
    simp [e, f, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  have large (x : _ → ℤ) (ne : x ≠ 0) : 1 ≤ (2 * m * ρ)⁻¹ ^ 2 * ((↑) ∘ x ⬝ᵥ G *ᵥ (↑) ∘ x) := by
    have le := long _ (e x).2 (by simpa)
    grw [inner_eq, real_inner_self_eq_norm_sq, f_eq, ← le]
    simp [field]
  have posDef : G.PosDef := (posSemidef_gram ℝ _).posDef_of_one_le_mul (by positivity) large
  have rank_le := (linearIndependent_of_posDef_gram posDef).fintype_card_le_finrank.trans_eq hm
  obtain ⟨x, u, one, short : ρ ^ 2 * ((↑) ∘ x ⬝ᵥ G⁻¹ *ᵥ (↑) ∘ x) < 1⟩ :=
    posDef.exists_dotProduct_eq_one_inv_lt (c' := ρ ^ 2) (by positivity) (by positivity)
      (by grw [rank_le, rank_le]; simp [field]) large
  let a := f (G⁻¹ *ᵥ (↑) ∘ x)
  have product (y) : ⟪a, f y⟫ = (↑) ∘ x ⬝ᵥ y := by
    rw [real_inner_comm, ← inner_eq]
    simp [posDef.det_pos.ne', dotProduct_comm]
  have integer (y) : ⟪a, e y⟫ = (x ⬝ᵥ y : ℤ) := by simp [← f_eq, product, dotProduct]
  refine ⟨a, e u, (e u).2, by simp [integer, one], ?_, fun z hz ↦ ?_⟩
  · grw [← sq_le_one_iff₀ (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, product, short]
  · exact ⟨x ⬝ᵥ e.symm ⟨z, hz⟩, by simp [← integer]⟩
theorem AddSubgroup.exists_norm_sub_le {y : E}
    (hy : ∀ c, ρ * ‖c‖ ≤ m → (∀ z ∈ L, ⟪c, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ z ∈ L, ‖y - z‖ ≤ m ^ 2 * ρ := by
  induction m generalizing E with
  | zero => exact ⟨0, L.zero_mem, by simp [finrank_zero_iff_forall_zero.1 hm y]⟩
  | succ m ih =>
  have : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  rw [Nat.cast_succ] at hy ⊢
  obtain rfl | _ := L.bot_or_nontrivial
  ·
    suffices ‖y‖ ≤ ρ from ⟨0, zero_mem _, by grw [sub_zero, this, ← m.cast_nonneg]; simp⟩
    refine le_of_not_gt fun long ↦ Real.inv_two_notMem_zmultiples_one ?_
    have pos : 0 < ‖y‖ := hρ.trans long
    have half : ⟪(2 * ‖y‖ ^ 2)⁻¹ • y, y⟫ = 2⁻¹ := by simp [inner_smul_left, field]
    refine half ▸ hy _ ?_ (by simp)
    grw [long, ← m.cast_nonneg]
    simp [norm_smul, field]
  have project {a v} (one : ⟪a, v⟫ = 1)
      (dual : ∀ c, ⟪c, a⟫ = 0 → ρ * ‖c‖ ≤ m →
        (∀ z ∈ L, ⟪c - ⟪c, v⟫ • a, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c - ⟪c, v⟫ • a, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
      ∃ z ∈ L, ‖y - z - ⟪a, y - z⟫ • v‖ ≤ m ^ 2 * ρ := by
    let p : E →ₗ[ℝ] (ℝ ∙ a)ᗮ := (LinearMap.id - (innerₗ E a).smulRight v).codRestrict _ fun x ↦
      mem_orthogonal_singleton_iff_inner_right.2 (by simp [inner_sub_right, inner_smul_right, one])
    have adjoint (c : (ℝ ∙ a)ᗮ) (x) : ⟪c.1, p x⟫ = ⟪c - ⟪c.1, v⟫ • a, x⟫ := by
      simp [p, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mul_comm]
    obtain ⟨_, ⟨z, hz, rfl⟩, near⟩ := ih (L.map p.toAddMonoidHom)
      (finrank_orthogonal_span_singleton fun zero ↦ by simp [zero] at one) (y := p y) fun c le ↦ by
        simpa [adjoint] using dual c (mem_orthogonal_singleton_iff_inner_left.1 c.2) le
    exact ⟨z, hz, (congrArg norm (map_sub p y z)).trans_le near⟩
  by_cases! short : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < 2 * (m + 1) * ρ
  ·
    obtain ⟨v, hv, ne, short⟩ := short
    let a := (‖v‖ ^ 2)⁻¹ • v
    obtain ⟨z, hz, near⟩ := project (show ⟪a, v⟫ = 1 by simp [a, inner_smul_left, ne])
      fun c zero le ↦ by
        have orthogonal : ⟪c, v⟫ = 0 := by simpa [a, inner_smul_right, ne] using zero
        simpa [orthogonal] using hy c (le.trans (by simp))
    set t := ⟪a, y - z⟫
    refine ⟨z + round t • v, add_mem hz (zsmul_mem hv _), ?_⟩
    calc _ = ‖y - z - t • v + (t - round t) • v‖ := congrArg norm (by module)
      _ ≤ m ^ 2 * ρ + 1 / 2 * (2 * (m + 1) * ρ) := by
          grw [norm_add_le, near, norm_smul, Real.norm_eq_abs, abs_sub_round, short]
      _ ≤ _ := by linarith [show 0 ≤ m * ρ by positivity]
  obtain ⟨a, v, hv, one, a_le, integer⟩ :=
    L.exists_inner_eq_one_mul_norm_le_one hρ hm (mod_cast short)
  have at_y : ⟪a, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := hy a (a_le.trans (by simp)) integer
  obtain ⟨z, hz, near⟩ := project one fun c _ le hc ↦ by
    set t := ⟪c, v⟫
    have short : ρ * ‖c - (t - round t) • a‖ ≤ m + 1 := by
      grw [norm_sub_le, norm_smul, Real.norm_eq_abs, abs_sub_round]
      linarith
    have shift {x} (hx : ⟪a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c - (t - round t) • a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) ↔ ⟪c - t • a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
      rw [sub_smul, ← sub_add, inner_add_left, Int.cast_smul_eq_zsmul, inner_smul_left_eq_smul]
      exact AddSubgroup.add_mem_cancel_right _ (zsmul_mem hx _)
    rw [← shift at_y]
    exact hy _ short fun z hz ↦ (shift (integer z hz)).2 (hc z hz)
  obtain ⟨k, hk⟩ := sub_mem at_y (integer z hz)
  refine ⟨z + k • v, add_mem hz (zsmul_mem hv k), ?_⟩
  calc _ = ‖y - z - ⟪a, y - z⟫ • v‖ := by
        simp [inner_sub_right, ← hk, sub_sub, Int.cast_smul_eq_zsmul]
    _ ≤ m ^ 2 * ρ := near
    _ ≤ _ := by gcongr; simp
omit hρ hm in
theorem AddMonoidHom.mem_closure_of_dual {G : Type*} [AddCommGroup G] (f : G →+ E) {D R : ℝ}
    (hD : finrank ℝ E ≤ D) (D_pos : 0 < D) (hR : 0 < R) {g : G}
    (dual : ∀ c, ‖c‖ ≤ R → (∀ h, ⟪c, f h⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c, f g⟫ = 0) :
    g ∈ AddSubgroup.closure {h | ‖f h‖ ≤ 3 * (D ^ 3 / R)} := by
  have dense (t : ℝ) : ∃ h, dist (t • f g) (f h) < 3 / 2 * (D ^ 3 / R) := by
    obtain ⟨_, ⟨h, rfl⟩, near⟩ := f.range.exists_norm_sub_le (ρ := D / R) (by positivity) rfl
      (y := t • f g) fun c short integer ↦ by
        have le : ‖c‖ ≤ R := by simpa [field] using short.trans hD
        simp [inner_smul_right, dual c le fun h ↦ integer _ ⟨h, rfl⟩]
    refine ⟨h, ?_⟩
    grw [dist_eq_norm, near, hD]
    exact (lt_mul_left (by positivity) (by norm_num)).trans_eq' (by ring)
  refine AddSubgroup.mem_of_isPreconnected f
    (isPreconnected_range (f := fun t : ℝ ↦ t • f g) (by fun_prop)) (Set.forall_mem_range.2 dense)
    (fun a b lt ↦ AddSubgroup.subset_closure ?_) ⟨0, by simp⟩ ⟨1, by simp⟩
  show ‖f (-a + b)‖ ≤ _
  rw [map_add, map_neg, ← dist_eq_norm_neg_add]
  linarith
end
section
variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → ℝ)}
variable (H) in
theorem AddSubgroup.exists_pi_norm_sub_le {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ c : ι → ℝ, (∀ i, |c i| ≤ R) → (∀ x ∈ H, c ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → c ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, H.zero_mem, by simp [Subsingleton.elim y 0]⟩
  let L := H.comap (WithLp.addEquiv 2 _).toAddMonoidHom
  have dual (c) (short : ‖c‖ ≤ R) (integer : ∀ z ∈ L, ⟪c, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c, .toLp 2 y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
    have value (z) : ⟪c, z⟫ = c ⬝ᵥ z := by simp [PiLp.inner_apply, dotProduct, mul_comm]
    have entry_le (i) : |c i| ≤ ‖c‖ := PiLp.norm_apply_le c i
    simp only [value] at integer ⊢
    exact hy c (fun i ↦ (entry_le i).trans short) fun x ↦ integer (.toLp 2 x)
  obtain ⟨x, hx, near⟩ := L.exists_norm_sub_le (ρ := Fintype.card ι / R) (by positivity)
    finrank_euclideanSpace fun c short ↦ dual c (by simpa [field] using short)
  exact ⟨_, hx, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (PiLp.norm_apply_le _ i).trans (near.trans_eq (by ring))⟩
variable (lattice : ∀ a : ι → ℤ, (↑) ∘ a ∈ H)
include lattice
theorem AddSubgroup.exists_norm_sub_le_of_intCast_mem {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ i, |(l i : ℝ)| ≤ R) → (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → (↑) ∘ l ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  classical
  refine H.exists_pi_norm_sub_le hR fun c short integer ↦ ?_
  choose l hl using fun i ↦ integer _ (lattice (Pi.single i 1))
  obtain rfl : (↑) ∘ l = c := funext fun i ↦ by simpa [dotProduct, Pi.single_apply] using hl i
  exact hy l short integer
end
open Fintype (card)
variable {X J : Type} [Fintype X] [Fintype J] {R : J → X → ℤ} {S : X → ℤ} {q : ℕ}
  (hq : 0 < q) (h : ∀ y : X → ℤ, (∀ x, |y x| ≤ q) → (∀ j, y ⬝ᵥ R j = 0) → y ⬝ᵥ S = 0)
include hq h
theorem exists_abs_sub_le_of_orthogonal : ∃ (k : J → ℤ) (Z : X → ℤ),
    ∀ x, |S x - (∑ j, k j * R j x + Z x * q)| ≤ card X ^ 3 + ∑ j, |R j x| := by
  classical
  let φ := Fintype.linearCombination ℝ fun j ↦ ((↑) ∘ R j : X → ℝ)
  let H := (φ.toAddMonoidHom.coprod ((Int.castAddHom ℝ).compLeft X)).range
  let s : X → ℝ := (q : ℝ)⁻¹ • (↑) ∘ S
  have value (y u : X → ℤ) : (↑) ∘ y ⬝ᵥ (↑) ∘ u = ((y ⬝ᵥ u : ℤ) : ℝ) := by simp [dotProduct]
  have relations (y : X → ℤ) (short : ∀ x, |(y x : ℝ)| ≤ q)
      (integer : ∀ x ∈ H, (↑) ∘ y ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) : y ⬝ᵥ S = 0 := by
    refine h y (mod_cast short ·) fun j ↦ ?_
    have multiple (c : ℝ) : c * (y ⬝ᵥ R j : ℤ) ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
      simpa [φ, value] using integer _ ⟨(Pi.single j c, 0), rfl⟩
    by_contra ne
    exact Real.inv_two_notMem_zmultiples_one (by simpa [ne] using multiple (2⁻¹ / (y ⬝ᵥ R j : ℤ)))
  have lattice (Z : X → ℤ) : (↑) ∘ Z ∈ H := ⟨(0, Z), by simp [funext_iff]⟩
  obtain ⟨_, ⟨⟨g, Z⟩, rfl⟩, near⟩ : ∃ x ∈ H, ‖s - x‖ ≤ card X ^ 3 / q :=
    H.exists_norm_sub_le_of_intCast_mem lattice (by positivity) fun y short integer ↦ by
      have orthogonal : (↑) ∘ y ⬝ᵥ s = 0 := by simp [s, value, relations y short integer]
      exact orthogonal ▸ zero_mem _
  refine ⟨fun j ↦ round (q * g j), Z, fun x ↦ ?_⟩
  have le : |s x - (φ g x + Z x)| ≤ card X ^ 3 / q := (norm_le_pi_norm _ x).trans near
  rify
  calc _ = |q * (s x - (φ g x + Z x)) + ∑ j, (q * g j - round (q * g j)) * R j x| := by
        congr 1
        simp [s, φ, Fintype.linearCombination_apply, sub_mul, mul_assoc, ← mul_sum, field]
        ring
    _ ≤ q * |s x - (φ g x + Z x)| + ∑ j, |q * g j - round (q * g j)| * |(R j x : ℝ)| := by
      grw [abs_add_le, abs_sum_le_sum_abs]
      simp
    _ ≤ card X ^ 3 + ∑ j, |(R j x : ℝ)| := by
      grw [le, abs_sub_round, one_half_lt_one]
      simp [field]
end

section
open Module Real Function Submodule Finset IsDedekindDomain Fintype NumberField.ComplexEmbedding
open scoped ComplexConjugate RealInnerProductSpace
namespace NumberField
variable {K V κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
theorem sum_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ) * σ (b i) = x σ := by
  classical
  simp_rw [sum_mul, ← mul_rotate (σ _)]
  simp [sum_comm (γ := ι), ← sum_mul, b.sum_apply_mul_apply_traceDual]
theorem sum_re_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ).re * σ (b i) = (x σ + conj (x (conjugate σ))) / 2 := by
  rw [← sum_mul_embedding_eq b x σ, ← sum_mul_embedding_eq b x (conjugate σ)]
  simp [Complex.re_eq_add_conj, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib,
    -Complex.re_sum]
namespace AdelicNorm
variable [Finite κ] (N : AdelicNorm K V κ) {x : V} {s t : ℝ}
def lattice : AddSubgroup V where
  carrier := {y | ∀ v, N (.finite v) y ≤ 1}
  add_mem' ha hb v := by
    simp only [Set.mem_ofPred, N.le_iff zero_le_one, map_add] at ha hb ⊢
    exact fun i ↦ (Place.isNonarchimedean_abs_finite v).abs_add_le (ha v i) (hb v i)
  zero_mem' := by simp
  neg_mem' := by simp
theorem smul_mem_lattice (hx : x ∈ N.lattice) {a : K} (ha : IsIntegral ℤ a) :
    a • x ∈ N.lattice := fun v ↦ by
  grw [N.smul_eq, hx v, mul_one, Place.abs_finite_le_one_of_isIntegral v ha]
theorem exists_smul_mem_lattice (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a ≠ (0 : K), a • x ∈ N.lattice ∧ N (.finite v) (a • x) = 1 := by
  obtain ⟨n, finite, log_eq⟩ :=
    exists_forall_eq_mul_valueGroupStep (N.hasFiniteSupport_log x) (N.log_mem_valueGroup · hx)
  obtain ⟨a, ne, ord_eq, le_ord⟩ := v.exists_ord_eq_and_forall_le_ord K finite
  have norm_eq (u) :
      N (.finite u) (a • x) = exp ((n u - u.ord a) * (Place.finite u).valueGroupStep) := by
    rw [N.smul_eq, ← exp_log (map_pos_of_ne_zero (N _) hx), log_eq, Place.abs_finite_eq_exp u ne,
      ← exp_add, sub_mul, neg_add_eq_sub]
  refine ⟨a, ne, fun u ↦ ?_, by simp [norm_eq, ord_eq]⟩
  grw [norm_eq, ← le_ord, sub_self, zero_mul, exp_zero]
  exact Place.valueGroupStep_nonneg _
theorem exists_zsmul_mem_lattice (x : V) : ∃ m ≠ (0 : ℤ), m • x ∈ N.lattice := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, by simp⟩
  obtain ⟨a, ne, mem, -⟩ := N.exists_smul_mem_lattice hx (Classical.arbitrary _)
  obtain ⟨m, hm, integral⟩ : ∃ m ≠ (0 : ℤ), IsIntegral ℤ (m • a⁻¹) := by
    simpa using exists_integral_multiples ℤ ℚ {a⁻¹}
  exact ⟨m, hm, by
    simpa [ne, smul_smul, Int.cast_smul_eq_zsmul] using N.smul_mem_lattice mem integral⟩
theorem abs_le_of_trace_eq_intCast {φ : Dual K V}
    (integer : ∀ x : N.lattice, ∃ k : ℤ, k = Algebra.trace ℚ K (φ x)) (v x) :
    (Place.finite v).abs (φ x) ≤ exp (Place.finite v).differentSize * N (.finite v) x := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, mem, norm_eq⟩ := N.exists_smul_mem_lattice ne v
  have dual : a * φ x ∈ inverseDifferent ℚ K := mem_inverseDifferent.2 fun b ↦ by
    simpa [mul_comm, eq_comm] using integer ⟨_, N.smul_mem_lattice mem b.isIntegral_coe⟩
  have value_le : v.valuation K (a * φ x) ≤ .exp (v.differentExponent ℚ : ℤ) :=
    mem_inverseDifferent_iff_valuation_le.1 dual v
  refine le_of_mul_le_mul_left ?_ ((Place.finite v).abs.pos ha)
  rw [← map_mul, mul_left_comm, ← N.smul_eq, norm_eq, mul_one]
  exact (Place.abs_finite_le_exp_mul_valueGroupStep_iff v).2 value_le
noncomputable def conjugates : V →+ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) :=
  .mk' (fun x ↦ .toLp 2 fun (σ, i) ↦
      exp (-N.side (.infinite (.mk σ)) i) * σ (N.forms (.infinite (.mk σ)) x i))
    (by simp [PiLp.ext_iff, mul_add])
theorem le_iff_norm_conjugates_le {σ : K →+* ℂ} {r : ℝ} (hr : 0 ≤ r := by positivity) :
    N (.infinite (.mk σ)) x ≤ r ↔ ∀ i, ‖N.conjugates x (σ, i)‖ ≤ r := by
  simp [conjugates, N.le_iff hr, Complex.norm_exp, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
variable [Fintype κ]
theorem isShort_of_norm_conjugates_le (hx : x ∈ N.lattice) (le : ‖N.conjugates x‖ ≤ exp t) :
    N.IsShort t x
  | .infinite w => by
    simpa using N.le_iff_norm_conjugates_le.2 fun i ↦
      (PiLp.norm_apply_le _ (w.embedding, i)).trans le
  | .finite v => by simpa using hx v
theorem exists_trace_eq_inner {c : (EuclideanSpace ℂ ((K →+* ℂ) × κ))} (rational : ∀ x, ∃ q : ℚ, q = ⟪c, N.conjugates x⟫) :
    ∃ φ : Dual K V, (∀ x, Algebra.trace ℚ K (φ x) = ⟪c, N.conjugates x⟫) ∧
      ∀ (w : InfinitePlace K) x, w (φ x) ≤ card κ * ‖c‖ * N (.infinite w) x := by
  let γ (x σ) := ∑ i, inner ℂ (c (σ, i)) (N.conjugates x (σ, i))
  have inner_eq (x) : ⟪c, N.conjugates x⟫ = (∑ σ, γ x σ).re := by
    simp [γ, PiLp.inner_apply, sum_prod_type]
  have smul (z : K) (x σ) : γ (z • x) σ = σ z * γ x σ := by
    simp [γ, conjugates, mul_sum, mul_left_comm, mul_assoc]
  have γ_le (x σ) : ‖γ x σ‖ ≤ card κ * ‖c‖ * N (.infinite (.mk σ)) x := by
    grw [norm_sum_le, norm_inner_le_norm, PiLp.norm_apply_le c,
      N.le_iff_norm_conjugates_le.1 le_rfl]
    simp [mul_assoc]
  choose q hq using rational
  let b := finBasis ℚ K
  let φ (x : V) := ∑ i, q (b.traceDual i • x) * b i
  have apply (σ x) : σ (φ x) = (γ x σ + conj (γ x (conjugate σ))) / 2 :=
    calc σ (φ x) = ∑ i, (∑ τ, τ (b.traceDual i) * γ x τ).re * σ (b i) := by
          simp [φ, ← smul, ← inner_eq, ← hq, -Complex.re_sum]
      _ = _ := sum_re_mul_embedding_eq ..
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let linear : Dual K V :=
    { toFun := φ
      map_add' x y := σ.injective <| by
        simp [apply, γ, add_mul, sum_add_distrib]
        ring
      map_smul' z x := σ.injective (by simp [apply, smul, ← mul_add, mul_div_assoc]) }
  refine ⟨linear, fun x ↦ Complex.ofReal_injective ?_, fun w x ↦ ?_⟩
  ·
    have swap : ∑ σ, conj (γ x (conjugate σ)) = ∑ σ, conj (γ x σ) :=
      (involutive_conjugate K).bijective.sum_comp fun σ ↦ conj (γ x σ)
    simp [linear, inner_eq, ratCast_trace_eq_sum, apply, Complex.re_eq_add_conj, ← sum_div,
      sum_add_distrib, swap]
  · change w (φ x) ≤ _
    grw [← w.norm_embedding_eq, apply, norm_div, norm_add_le, Complex.norm_conj, γ_le, γ_le]
    simp [InfinitePlace.mk_conjugate_eq]
theorem exists_isFormOfHeightLE_trace_eq_inner {c : (EuclideanSpace ℂ ((K →+* ℂ) × κ))}
    (integer : ∀ z : N.lattice, ⟪c, N.conjugates z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)))
    (small : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K))) :
    ∃ φ, N.IsFormOfHeightLE ⊤ s φ ∧ ∀ x, Algebra.trace ℚ K (φ x) = ⟪c, N.conjugates x⟫ := by
  have rational (x) : ∃ q : ℚ, q = ⟪c, N.conjugates x⟫ := by
    obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
    obtain ⟨k, hk⟩ := integer ⟨_, mem⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ m, inner_smul_right] at hk
    exact ⟨k / m, by simpa [div_eq_iff, ne, mul_comm] using hk⟩
  obtain ⟨φ, trace_eq, bounded⟩ := N.exists_trace_eq_inner rational
  have af := Place.hasFiniteSupport_arch (K := K)
  have sf : Function.HasFiniteSupport (Place.differentSize (K := K)) :=
    Place.hasFiniteSupport_divisorSize (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ K)
  let β (w : Place K) := w.differentSize + w.arch * (s - log (rootDiscr K))
  have average : placeAverage β = s := by
    rw [placeAverage_add, placeAverage_differentSize, placeAverage_arch_mul]
    ring
  have traces : ∀ z : N.lattice, ∃ k : ℤ, k = Algebra.trace ℚ K (φ z) := by
    simpa [AddSubgroup.mem_zmultiples_iff, ← trace_eq, ← Rat.cast_inj (α := ℝ)] using integer
  have le : ∀ (w : Place K) x, w.abs (φ x) ≤ exp (β w) * N w x
    | .finite v, x => by simpa [β] using N.abs_le_of_trace_eq_intCast traces v x
    | .infinite w, x => by
      grw [Place.abs_infinite, bounded, small]
      simp [β, Place.differentSize, Place.divisorSize]
  exact ⟨φ, ⟨β, by fun_prop, average.le, fun w x _ ↦ le w x⟩, trace_eq⟩
theorem mem_span_isShort_of_le (F : Type*) [Field F] [CharZero F] [Module F V]
    (killed : ∀ φ, N.IsFormOfHeightLE ⊤ s φ → φ x = 0)
    (ht : log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + card κ) ≤ s + t) :
    x ∈ span F {u | N.IsShort t u} := by
  obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
  let g : N.lattice := ⟨m • x, mem⟩
  let D := exp (log (finrank ℚ K) + card κ)
  have rank : finrank ℝ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) = finrank ℚ K * (2 * card κ) := by
    simpa [Embeddings.card, mul_left_comm] using (finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ((K →+* ℂ) × κ))).symm
  have rank_le : finrank ℝ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) ≤ D := by
    grw [rank, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, two_mul_le_exp, le_exp_log (finrank ℚ K),
      ← exp_add]
  have card_le : card κ ≤ D :=
    rank_le.trans' (mod_cast by nlinarith [finrank_pos (R := ℚ) (M := K)])
  let f := N.conjugates.comp N.lattice.subtype
  let R := exp (s - log (rootDiscr K)) / D
  have dual (c) (small : ‖c‖ ≤ R) (integer : ∀ u, ⟪c, f u⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c, f g⟫ = 0 := by
    have norm_le : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K)) := by
      grw [card_le, small, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨φ, short, trace_eq⟩ := N.exists_isFormOfHeightLE_trace_eq_inner integer norm_le
    calc ⟪c, f g⟫ = Algebra.trace ℚ K (φ (m • x)) := (trace_eq _).symm
      _ = 0 := by simp [killed φ short]
  have sum : g ∈ AddSubgroup.closure {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} :=
    f.mem_closure_of_dual rank_le (by positivity) (by positivity) dual
  have loss_le : 3 * (D ^ 3 / R) ≤ exp t := calc
    _ = (2 + 1) * exp (log (rootDiscr K) - s) * D ^ 4 := by
      rw [← neg_sub, exp_neg]
      simp [R, D, field]
      ring
    _ ≤ exp t := by
      grw [add_one_le_exp, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_ofNat]
      linarith
  let S := (span F {u | N.IsShort t u}).toAddSubgroup.comap N.lattice.subtype
  have short : {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} ⊆ S := fun u le ↦
    subset_span (N.isShort_of_norm_conjugates_le u.2 (le.trans loss_le))
  have multiple : m • x ∈ span F {u | N.IsShort t u} := S.closure_le.2 short sum
  rwa [← Int.cast_smul_eq_zsmul F, smul_mem_iff _ (mod_cast ne)] at multiple
theorem mem_span_isShort {W : Type*} [AddCommGroup W] [Module K W] (p : W →ₗ[K] V)
    {T : Submodule K W} {y : W} (hy : y ∈ T)
    (killed : ∀ φ, N.IsFormOfHeightLE (T.map p) s φ → φ (p y) = 0)
    (ht : (card κ + 1) * logDegreeRootDiscr K ≤ s + t) :
    y ∈ span K {u ∈ T | N.IsShort t (p u)} := by
  let q := p.submoduleMap T
  have image : q ⟨y, hy⟩ ∈ span K {u | (N.restrict (T.map p)).IsShort t u} := by
    refine mem_span_isShort_of_le _ K (s := s) (fun φ short ↦ ?_) ?_
    · obtain ⟨φ, rfl⟩ := φ.exists_extend
      apply killed φ
      obtain ⟨β,hf,hb,h⟩ := short
      exact ⟨β,hf,hb,fun w x hx => h w ⟨x,hx⟩ (Submodule.mem_top)⟩
    · grw [← ht, logDegreeRootDiscr]
      nlinarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K,
        (card κ).cast_nonneg (α := ℝ)]
  rw [← mem_comap, ← span_preimage_eq ⟨0, by simp [IsShort, exp_nonneg]⟩
    fun u _ ↦ p.submoduleMap_surjective T u] at image
  refine span_mono ?_ (apply_mem_span_image_of_mem_span T.subtype image)
  exact Set.image_subset_iff.2 fun u short ↦ ⟨u.2, short⟩
end AdelicNorm
end NumberField
end

section
open Module Function Real IsDedekindDomain Submodule Finset
open scoped ComplexConjugate
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}
theorem exists_basis_abs_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K - log (finrank ℚ K) ≤ placeAverage r) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i w, w.abs (b i) ≤ exp (r w) := by
  let N : AdelicNorm K K Unit :=
    { forms _ := .pi fun _ ↦ .id
      side w _ := r w
      injective _ _ _ eq := congrFun eq ()
      finite_range := Set.finite_range_const
      hasFiniteSupport_side := hr.subset fun w ↦ by simp [funext_iff]
      side_mem w _ := mem w }
  let C := log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + 1)
  have C_lt : C < placeAverage r := by
    linarith [logDegreeRootDiscr.eq_def K, log_natCast_nonneg (finrank ℚ K)]
  have near (U) : N.MeanLogDistLE U (-placeAverage r) 1 := by
    simpa [N, AdelicNorm.apply_eq] using N.meanLogDistLE_log (x := 1)
  have long (φ) (short : N.IsFormOfHeightLE ⊤ C φ) : φ = 0 := LinearMap.ext_ring <|
    by_contra fun ne ↦ C_lt.not_ge (by simpa using short.add_nonneg (near _) mem_top ne)
  have spans (z) : z ∈ span ℚ {z | N.IsShort 0 z} :=
    N.mem_span_isShort_of_le ℚ (s := C) (fun φ short ↦ by simp [long φ short]) (by simp [C])
  obtain ⟨b, short⟩ := (finBasis ℚ K).exists_forall_mem_of_span_eq_top (eq_top_iff'.2 spans)
  exact ⟨b, fun i w ↦ by simpa using! N.isShort_iff.1 (short i) w ()⟩
section Interval
variable (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
  (volume : logDegreeRootDiscr K ≤ placeAverage r)
include hr mem volume
theorem exists_ne_zero_abs_le_exp : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (r w) :=
  have ⟨b, hb⟩ :=
    exists_basis_abs_le_exp hr mem ((sub_le_self _ (log_natCast_nonneg _)).trans volume)
  ⟨b ⟨0, finrank_pos⟩, b.ne_zero _, hb _⟩
omit hr mem volume in
@[simp] theorem Place.arch_mul_mem (w : Place K) (t : ℝ) : w.arch * t ∈ w.valueGroup := by
  cases w <;> simp [Place.valueGroup]
theorem exists_abs_le_and_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ z : K, (∀ v, (Place.finite v).abs z ≤ exp (r (.finite v))) ∧
      ∀ σ : K →+* ℂ, ‖x σ - σ z‖ ≤ exp (r (.infinite (.mk σ))) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  set d := finrank ℚ K
  have pos : (0 : ℝ) < d := mod_cast finrank_pos
  have large : logDegreeRootDiscr K - log d ≤ placeAverage fun w ↦ r w - w.arch * log d := by
    grw [placeAverage_sub, placeAverage_arch_mul, volume]
  obtain ⟨e, he⟩ := exists_basis_abs_le_exp (by fun_prop) (by simp [sub_mem, mem]) large
  let c (i) := (∑ τ, τ (e.traceDual i) * x τ).re
  have hc (σ) : x σ = ∑ i, c i * σ (e i) := by
    simp [c, sum_re_mul_embedding_eq, hx, -Complex.re_sum]
  refine ⟨∑ i, ⌊c i⌋ * e i, fun v ↦ ?_, fun σ ↦ ?_⟩
  · refine (Place.isNonarchimedean_abs_finite v).abs_sum_le_of_forall_le (exp_nonneg _) fun i _ ↦ ?_
    grw [map_mul, AbsoluteValue.intCast_le_pow_arch, he]
    simp
  have e_le (i) : ‖σ (e i)‖ ≤ exp (r (.infinite (.mk σ))) / d := by
    simpa [exp_sub, exp_log, pos] using he i (.infinite (.mk σ))
  calc _ = ‖∑ i, Int.fract (c i) • σ (e i)‖ := by
        simp [hc, Int.fract, sub_mul, -Int.self_sub_floor]
    _ ≤ ∑ _ : Fin d, 1 * (exp (r (.infinite (.mk σ))) / d) := by
        grw [norm_sum_le, norm_smul_le, e_le,
          (norm_of_nonneg (Int.fract_nonneg _)).le, Int.fract_lt_one]
    _ = _ := by simp [field]
end Interval
variable (K) in
theorem exists_basis_house_le : ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ exp (logDegreeRootDiscr K) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  obtain ⟨b, hb⟩ :=
    exists_basis_abs_le_exp (r := fun w : Place K ↦ w.arch * logDegreeRootDiscr K)
      (by fun_prop) (by simp) (by simp [log_natCast_nonneg])
  exact ⟨b, fun i ↦ isIntegral_and_house_le_iff.2 (hb i)⟩
theorem exists_integer_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ u : 𝓞 K, ∀ σ : K →+* ℂ, ‖x σ - σ u‖ ≤ exp (logDegreeRootDiscr K) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  obtain ⟨u, integral, near⟩ :=
    exists_abs_le_and_norm_sub_le (r := (·.arch * logDegreeRootDiscr K)) (by fun_prop) (by simp)
      (by simp) hx
  exact ⟨⟨u, Place.isIntegral_iff_abs_finite_le_one.2 (by simpa using integral)⟩,
    by simpa using! near⟩
end NumberField
end
end

section
section
open Set
namespace Submodule
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
theorem map_homogeneousSubmodule_aeval {ι : Type*} (x : ι → A) (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap =
      span R (range x) ^ n := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
  simp [Function.comp_def]
theorem mem_span_range_pow_iff {ι : Type*} {x : ι → A} {n : ℕ} {y : A} :
    y ∈ span R (range x) ^ n ↔
      ∃ F : MvPolynomial ι R, F.IsHomogeneous n ∧ MvPolynomial.aeval x F = y := by
  simp [← map_homogeneousSubmodule_aeval]
end Submodule
end

section
open MvPolynomial
namespace MvPolynomial
variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
theorem aeval_optionElim (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o ↦ o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP]
theorem eval₂_optionEquivLeft_rename {ι : Type*} (e : Option σ ≃ ι) (P : MvPolynomial ι R)
    (x : ι → S) : (optionEquivLeft R σ (rename e.symm P)).eval₂ (aeval (x ∘ e ∘ some)).toRingHom
      (x (e none)) = aeval x P := by
  have x_eq : (·.elim (x (e none)) (x ∘ e ∘ some)) ∘ e.symm = x :=
    (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
  rw [← Polynomial.eval_map, ← aeval_optionElim, aeval_rename, x_eq]
end MvPolynomial
namespace MvPolynomial
open Set
variable {K A ι τ : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A] {y : τ → A} {d : ℕ}
end MvPolynomial
namespace AlgebraicIndependent
variable {R A ι τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing A]
  [IsDomain A] [Algebra R A]
omit [IsDomain A] in
theorem aeval_eq_zero_iff_dvd {x : ι → A} {e : Option τ ≃ ι}
    (hx : AlgebraicIndependent R (x ∘ e ∘ some))
    {Q : MvPolynomial ι R} (hQ : Irreducible Q) (root : aeval x Q = 0) (P : MvPolynomial ι R) :
    aeval x P = 0 ↔ Q ∣ P := by
  let φ := (renameEquiv R e.symm).trans (optionEquivLeft R τ)
  have value (P) : (φ P).eval₂ (aeval (x ∘ e ∘ some)).toRingHom (x (e none)) = aeval x P :=
    eval₂_optionEquivLeft_rename e P x
  rw [← value, (hQ.map φ).eval₂_eq_zero_iff_dvd hx ((value Q).trans root), map_dvd_iff]
theorem exists_prime_forall_aeval_eq_zero_iff_dvd {x : ι → A}
    (dependent : ¬ AlgebraicIndependent R x) (e : Option τ ≃ ι)
    (hx : AlgebraicIndependent R (x ∘ e ∘ some)) :
    ∃ Q : MvPolynomial ι R, Prime Q ∧ ∀ P, aeval x P = 0 ↔ Q ∣ P := by
  obtain ⟨Q, root, prime⟩ := (RingHom.ker_isPrime (aeval (R := R) x)).exists_mem_prime_of_ne_bot
    (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨Q, prime, hx.aeval_eq_zero_iff_dvd prime.irreducible root⟩
end AlgebraicIndependent
end

section
open Finset NNReal
namespace MvPolynomial
variable (R : Type*) {ι : Type*} [SeminormedCommRing R] (r : ι → ℝ≥0)
noncomputable def majorant : RingSeminorm (MvPolynomial ι R) :=
  let N (P : MvPolynomial ι R) : MvPolynomial ι ℝ := .ofCoeff ((AddMonoidAlgebra.coeff P).mapRange norm norm_zero)
  have mono {F G : MvPolynomial ι ℝ} (le : ∀ e, F.coeff e ≤ G.coeff e) :
      eval (fun i ↦ (r i : ℝ)) F ≤ eval (fun i ↦ (r i : ℝ)) G := by
    rw [← sub_nonneg, ← map_sub, eval_eq]
    exact sum_nonneg fun e _ ↦ mul_nonneg (by simpa using le e) (by positivity)
  { toFun P := eval (fun i ↦ (r i : ℝ)) (N P)
    map_zero' := by simp [N]
    neg' P := congrArg _ (by ext e; change ‖(-P).coeff e‖ = ‖P.coeff e‖; simp)
    add_le' P Q := by
      rw [← map_add]
      exact mono fun e ↦ norm_add_le (P.coeff e) (Q.coeff e)
    mul_le' P Q := by
      classical
      rw [← map_mul]
      refine mono fun e ↦ ?_
      rw [coeff_mul]
      change ‖(P * Q).coeff e‖ ≤ ∑ x ∈ antidiagonal e, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖
      grw [coeff_mul, norm_sum_le, norm_mul_le] }
theorem majorant_apply (P : MvPolynomial ι R) :
    majorant R r P = ∑ e ∈ P.support, ‖P.coeff e‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k :=
  (AddMonoidAlgebra.coeff P).sum_mapRange_index (hf := norm_zero) (h := fun e t ↦ t * e.prod _) fun _ ↦ zero_mul _
theorem majorant_monomial (e : ι →₀ ℕ) (a : R) :
    majorant R r (monomial e a) = ‖a‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k := by
  classical
  by_cases zero : a = 0 <;> simp [majorant_apply, support_monomial, zero]
variable (ι) in
noncomputable abbrev length : RingSeminorm (MvPolynomial ι ℤ) := majorant ℤ 1
theorem length_monomial (e : ι →₀ ℕ) (c : ℤ) : length ι (monomial e c) = |(c : ℝ)| := by
  simp [majorant_monomial, Int.norm_eq_abs]
theorem length_C (c : ℤ) : length ι (C c) = |(c : ℝ)| := length_monomial 0 c
theorem abs_coeff_mul_le {R : MvPolynomial ι ℤ} {N : ℝ} (le : ∀ e, |((R.coeff e : ℤ) : ℝ)| ≤ N) (Q e) :
    |(((R * Q).coeff e : ℤ) : ℝ)| ≤ N * length ι Q := by
  classical
  have term (m) (c : ℤ) : |(((R * monomial m c :).coeff e : ℤ) : ℝ)| ≤ N * |(c : ℝ)| := by
    rw [coeff_mul_monomial']
    split_ifs
    · grw [Int.cast_mul, abs_mul, le]
    · simpa using mul_nonneg ((abs_nonneg _).trans (le 0)) (abs_nonneg _)
  conv_lhs => rw [Q.as_sum, mul_sum, coeff_sum, Int.cast_sum]
  grw [abs_sum_le_sum_abs, term, ← mul_sum]
  simp [majorant_apply, Int.norm_eq_abs]
theorem abs_coeff_le_length (P : MvPolynomial ι ℤ) (e) : |((P.coeff e : ℤ) : ℝ)| ≤ length ι P := by
  classical
  simpa using abs_coeff_mul_le (R := 1) (N := 1)
    (by simp [coeff_one, apply_ite abs, ite_le_one]) P e
end MvPolynomial
end

section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {S : Set R} {a b : R}
inductive IsSignedMonomialSum (S : Set R) : ℕ → ℕ → R → Prop
  | intCast {N d} (n : ℤ) : n.natAbs ≤ N → IsSignedMonomialSum S N d n
  | add {N N' d a b} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N' d b →
    IsSignedMonomialSum S (N + N') d (a + b)
  | mul_left {N d x a} : x ∈ S → IsSignedMonomialSum S N d a →
    IsSignedMonomialSum S N (d + 1) (x * a)
namespace IsSignedMonomialSum
variable {N N' d d' : ℕ}
theorem zero : IsSignedMonomialSum S N d 0 := by simpa using intCast 0 N.zero_le
theorem one : IsSignedMonomialSum S 1 d 1 := by simpa using intCast 1 le_rfl
theorem of_mem (ha : a ∈ S) : IsSignedMonomialSum S 1 1 a := by simpa using mul_left ha one
theorem mul (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d' b) :
    IsSignedMonomialSum S (N * N') (d + d') (a * b) := by
  induction ha with
  | intCast n hn =>
    induction hb with
    | intCast m hm => simpa using intCast (S := S) (n * m) (by grw [Int.natAbs_mul, hn, hm])
    | add _ _ ih ih' => simpa [mul_add] using ih.add ih'
    | mul_left hx _ ih => simpa [mul_left_comm, add_assoc] using mul_left hx ih
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx _ ih => simpa [mul_assoc, add_right_comm] using mul_left hx ih
theorem mono (ha : IsSignedMonomialSum S N d a) (hN : N ≤ N') (hd : d ≤ d') :
    IsSignedMonomialSum S N' d' a := by
  obtain ⟨k, rfl⟩ := exists_add_of_le hN
  obtain ⟨e, rfl⟩ := exists_add_of_le hd
  simpa using (ha.mul one).add zero
theorem neg (ha : IsSignedMonomialSum S N d a) : IsSignedMonomialSum S N d (-a) := by
  simpa using ha.mul (intCast (d := 0) (-1) le_rfl)
theorem sum {I : Finset ι} {n : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) d (u i)) :
    IsSignedMonomialSum S (∑ i ∈ I, n i) d (∑ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons] using hu.1.add (ih hu.2)
theorem prod {I : Finset ι} {n e : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) (e i) (u i)) :
    IsSignedMonomialSum S (∏ i ∈ I, n i) (∑ i ∈ I, e i) (∏ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa using hu.1.mul (ih hu.2)
theorem pow (ha : IsSignedMonomialSum S N d a) (n : ℕ) :
    IsSignedMonomialSum S (N ^ n) (n * d) (a ^ n) := by
  simpa using prod (I := .range n) fun _ _ ↦ ha
theorem pow_of_mem (ha : a ∈ S) (n : ℕ) : IsSignedMonomialSum S 1 n (a ^ n) := by
  simpa using (of_mem ha).pow n
theorem pow_mul_map (ha : IsSignedMonomialSum S N d a) {F : Type*} [FunLike F R R']
    [RingHomClass F R R'] (φ : F) {S' : Set R'} {q : R'} (hq : IsSignedMonomialSum S' N' d' q)
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' N' d' (q * φ x)) :
    IsSignedMonomialSum S' (N * N' ^ d) (d * d') (q ^ d * φ a) := by
  induction ha with
  | intCast n hn => simpa [mul_comm] using (hq.pow _).mul (intCast (d := 0) n hn)
  | add _ _ ih ih' => simpa [add_mul, mul_add] using ih.add ih'
  | mul_left hx _ ih =>
    rw [map_mul]
    convert (hS _ hx).mul ih using 1 <;> ring
theorem map_of_degree_one {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F) {S' : Set R'}
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' 1 1 (φ x)) (ha : IsSignedMonomialSum S N d a) :
    IsSignedMonomialSum S' N d (φ a) := by
  simpa using ha.pow_mul_map φ (one (d := 1)) (by simpa)
theorem mono_left {S' : Set R} (ha : IsSignedMonomialSum S N d a) (le : S ⊆ S') :
    IsSignedMonomialSum S' N d a :=
  ha.map_of_degree_one (RingHom.id R) fun _ hx ↦ of_mem (le hx)
theorem image_iff (φ : R →+* R') {a' : R'} : IsSignedMonomialSum (φ '' S) N d a' ↔
    ∃ a, IsSignedMonomialSum S N d a ∧ φ a = a' := by
  refine ⟨fun ha ↦ ?_, fun ⟨_, ha, eq⟩ ↦
    eq ▸ ha.map_of_degree_one φ fun _ hx ↦ of_mem (mem_image_of_mem φ hx)⟩
  induction ha with
  | intCast n hn => exact ⟨n, intCast n hn, map_intCast φ n⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩ := And.intro ih ih'
    exact ⟨a + b, ha.add hb, map_add φ a b⟩
  | mul_left hx _ ih =>
    obtain ⟨⟨x, mem, rfl⟩, a, ha, rfl⟩ := And.intro hx ih
    exact ⟨x * a, mul_left mem ha, map_mul φ x a⟩
theorem mem_of_subset {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (ha : IsSignedMonomialSum S N d a) (h : S ⊆ B) : a ∈ B := by
  induction ha with
  | intCast n => exact intCast_mem B n
  | add _ _ ih ih' => exact add_mem ih ih'
  | mul_left hx _ ih => exact mul_mem (h hx) ih
theorem totalDegree_le {P : MvPolynomial τ R}
    (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P) : P.totalDegree ≤ d := by
  induction hP with
  | intCast n => exact (totalDegree_C (n : R)).trans_le (Nat.zero_le _)
  | add _ _ ih ih' => exact (totalDegree_add _ _).trans (max_le ih ih')
  | mul_left hx _ ih =>
    obtain ⟨c, -, rfl⟩ | ⟨i, rfl⟩ := hx
    · grw [totalDegree_mul, totalDegree_C, zero_add, ih, ← le_self_add]
    · grw [totalDegree_mul, (isHomogeneous_X R i).totalDegree_le, ih, add_comm]
theorem map_of_monomial {P : MvPolynomial τ R} (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P)
    (f : MvPolynomial τ R →+ R') {S' : Set R'} (hf : ∀ m {c n k}, IsSignedMonomialSum S n k c →
      k + m.degree ≤ d → IsSignedMonomialSum S' n d' (f (monomial m c))) :
    IsSignedMonomialSum S' N d' (f P) := by
  induction hP generalizing f with
  | intCast n hn => exact hf 0 (intCast n hn) le_rfl
  | add _ _ ih ih' => simpa using (ih f hf).add (ih' f hf)
  | @mul_left _ _ x _ hx _ ih =>
    refine ih (f.comp (.mulLeft x)) fun m c n k hc le ↦ ?_
    show IsSignedMonomialSum S' n d' (f (x * monomial m c))
    obtain ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ := hx
    · simpa [C_mul_monomial] using hf m (mul_left ha hc) (by omega)
    · simpa [X, monomial_mul, add_comm] using
        hf (m + .single i 1) hc (by simpa [← add_assoc])
theorem monomial {c : R} (hc : IsSignedMonomialSum S N d c) (m : τ →₀ ℕ) :
    IsSignedMonomialSum (C '' S ∪ range X) N (d + m.degree) (monomial m c) := by
  rw [monomial_eq, ← mul_one N]
  refine mul (hc.map_of_degree_one C fun x hx ↦ of_mem (.inl ⟨x, hx, rfl⟩)) ?_
  simpa using! prod (I := m.support) fun i _ ↦
    pow_of_mem (mem_union_right _ (mem_range_self i)) (m i)
theorem seminorm_le_mul_pow {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] (ν : F)
    (one : ν 1 ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ c ∈ S, ν c ≤ M) (ha : IsSignedMonomialSum S N d a) : ν a ≤ N * M ^ d := by
  induction ha with
  | intCast n hn =>
    let _ := AddGroupSeminormClass.toSeminormedAddCommGroup ν
    have le : ν n ≤ n.natAbs * ν 1 := by
      simpa [Int.norm_eq_abs] using! norm_zsmul_le n (1 : R)
    grw [le, hn, one, ← one_le_pow₀ hM]
  | add _ _ ih ih' => grw [map_add_le_add, ih, ih', Nat.cast_add, add_mul]
  | mul_left hx _ ih => grw [map_mul_le_mul, hS _ hx, ih, pow_succ', mul_left_comm]
end IsSignedMonomialSum
end Size
end

section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R']
def smallPolyValues (g : ℕ) (S : Set R) : Set R :=
  {a | IsSignedMonomialSum S (2 ^ g) g a}
noncomputable def smallPolysOver (g : ℕ) (S : Set R) (τ : Type*) : Set (MvPolynomial τ R) :=
  smallPolyValues g (C '' S ∪ range X)
noncomputable abbrev smallUnivariatePolys (g : ℕ) (S : Set R) : Set (Polynomial R) :=
  smallPolyValues g (insert .X (.C '' S))
variable {σ : GrowthScale} {s t g g' : ℕ} {S T : Set R} {a b : R}
theorem map_mem_smallPolyValues {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F)
    {S' : Set R'}
    (hS : MapsTo φ S S') (ha : a ∈ smallPolyValues g S) : φ a ∈ smallPolyValues g S' :=
  ha.map_of_degree_one φ fun _ hx => .of_mem (hS hx)
theorem smallPolyValues_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolyValues g S ⊆ smallPolyValues g' T := fun _ ha =>
  (ha.mono_left hS).mono (by gcongr; norm_num) hg
theorem image_smallPolyValues (φ : R →+* R') :
    φ '' smallPolyValues g S = smallPolyValues g (φ '' S) :=
  Set.ext fun _ => (IsSignedMonomialSum.image_iff φ).symm
theorem mem_smallPolyValues_iff_exists_aeval {k A τ : Type*} [CommRing k] {S : Set k} [CommRing A]
    [Algebra k A] {t : τ → A} {a : A} : a ∈ smallPolyValues g (algebraMap k A '' S ∪ range t) ↔
      ∃ P ∈ smallPolysOver g S τ, aeval t P = a := by
  have image : algebraMap k A '' S ∪ range t = (aeval t).toRingHom '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  rw [image, ← image_smallPolyValues]
  rfl
theorem smallPolyValues_subset_subring {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (h : S ⊆ B) : smallPolyValues g S ⊆ B := fun _ ha => ha.mem_of_subset h
theorem mem_smallPolyValues_self (hg : 1 ≤ g) (ha : a ∈ S) : a ∈ smallPolyValues g S :=
  (IsSignedMonomialSum.of_mem ha).mono Nat.one_le_two_pow hg
theorem intCast_mem_smallPolyValues {n : ℤ} (hn : n.natAbs ≤ 2 ^ g) :
    (n : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.intCast n hn
theorem zero_mem_smallPolyValues : (0 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.zero
theorem one_mem_smallPolyValues : (1 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.one.mono Nat.one_le_two_pow le_rfl
theorem neg_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) : -a ∈ smallPolyValues g S :=
  ha.neg
theorem add_mem_smallPolyValues_of_lt {k : ℕ} (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) (lt : max g g' < k) : a + b ∈ smallPolyValues k S :=
  have sum : a + b ∈ smallPolyValues (max g g' + 1) S :=
    ((smallPolyValues_mono le_sup_left .rfl ha).add
      (smallPolyValues_mono le_sup_right .rfl hb)).mono (by omega) (Nat.le_succ _)
  smallPolyValues_mono lt .rfl sum
theorem sub_mem_smallPolyValues_of_lt {k : ℕ} (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) (lt : max g g' < k) : a - b ∈ smallPolyValues k S :=
  sub_eq_add_neg a b ▸ add_mem_smallPolyValues_of_lt ha (neg_mem_smallPolyValues hb) lt
theorem mul_mem_smallPolyValues_add (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) : a * b ∈ smallPolyValues (g + g') S :=
  (ha.mul hb).mono (pow_add 2 g g').ge le_rfl
theorem sum_mem_smallPolyValues_add {I : Finset ι} {u : ι → R} (hI : I.card ≤ 2 ^ g')
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) : ∑ i ∈ I, u i ∈ smallPolyValues (g' + g) S :=
  (IsSignedMonomialSum.sum hu).mono (by simpa [pow_add] using hI) le_add_self
theorem prod_mem_smallPolyValues_mul {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∏ i ∈ I, u i ∈ smallPolyValues (I.card * g) S :=
  (IsSignedMonomialSum.prod hu).mono (by simp [pow_mul']) (by simp)
theorem pow_mem_smallPolyValues_mul (ha : a ∈ smallPolyValues g S) (n : ℕ) :
    a ^ n ∈ smallPolyValues (n * g) S :=
  (ha.pow n).mono (pow_mul' 2 n g).ge le_rfl
theorem pow_mul_mem_smallPolyValues {δ : R} (ha : a ∈ smallPolyValues g T)
    (hδ : δ ∈ smallPolyValues g' S) (hT : ∀ u ∈ T, δ * u ∈ smallPolyValues g' S) :
    δ ^ g * a ∈ smallPolyValues (g * (g' + 1)) S :=
  (ha.pow_mul_map (RingHom.id R) hδ hT).mono
    (le_of_eq (by ring)) (Nat.mul_le_mul_left g g'.le_succ)
theorem smallPolyValues_smallPolyValues_subset :
    smallPolyValues g (smallPolyValues g' S) ⊆ smallPolyValues (g * (g' + 1)) S := fun _ ha => by
  simpa using pow_mul_mem_smallPolyValues ha one_mem_smallPolyValues (by simp)
theorem det_mem_smallPolyValues_of_le [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S)
    (le : Fintype.card ι * (g + Fintype.card ι) ≤ g' := by simp) :
    M.det ∈ smallPolyValues g' S := by
  refine smallPolyValues_mono le subset_rfl ?_
  rw [Matrix.det_apply', mul_add, add_comm]
  refine sum_mem_smallPolyValues_add ?_ fun π _ => ?_
  · grw [Finset.card_univ, Fintype.card_perm, Nat.factorial_le_pow, pow_mul, ← Nat.lt_two_pow_self]
  ·
    simpa using mul_mem_smallPolyValues_add (intCast_mem_smallPolyValues (g := 0) (by simp))
      (prod_mem_smallPolyValues_mul (I := .univ) fun i _ => hM (π i) i)
theorem sum_mem_smallPolyValues_add_card {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∑ i ∈ I, u i ∈ smallPolyValues (g + I.card) S :=
  add_comm g _ ▸ sum_mem_smallPolyValues_add Nat.lt_two_pow_self.le hu
theorem mul_apply_mem_smallPolyValues_add [Fintype ι] {κ : Type*} {M : Matrix κ ι R}
    {N : Matrix ι τ R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) (hN : ∀ i j, N i j ∈ smallPolyValues g' S) (i : κ)
    (j : τ) : (M * N) i j ∈ smallPolyValues (g + g' + Fintype.card ι) S :=
  sum_mem_smallPolyValues_add_card fun k _ => mul_mem_smallPolyValues_add (hM i k) (hN k j)
end Size
end

section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}
theorem totalDegree_le_of_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) :
    P.totalDegree ≤ g :=
  hP.totalDegree_le
theorem smallPolysOver_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolysOver g S τ ⊆ smallPolysOver g' T τ :=
  smallPolyValues_mono hg (by gcongr)
theorem X_mem_smallPolysOver (i : τ) : X i ∈ smallPolysOver 1 S τ :=
  mem_smallPolyValues_self le_rfl (.inr (mem_range_self i))
theorem X_pow_mem_smallPolysOver (i : τ) (m : ℕ) : X i ^ m ∈ smallPolysOver m S τ := by
  simpa using! pow_mem_smallPolyValues_mul (X_mem_smallPolysOver i) m
theorem C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    (C a : MvPolynomial τ R) ∈ smallPolyValues g (C '' S ∪ range X) :=
  map_mem_smallPolyValues C (fun _ hx => Or.inl (mem_image_of_mem _ hx)) ha
theorem weightedHomogeneousComponent_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (w : τ → ℕ)
    (e : ℕ) : weightedHomogeneousComponent w e P ∈ smallPolysOver g S τ :=
  hP.map_of_monomial (weightedHomogeneousComponent w e).toAddMonoidHom fun m c N k hc le ↦ by
    rw [LinearMap.toAddMonoidHom_coe,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w m c rfl)]
    split_ifs
    · exact (hc.monomial m).mono le_rfl le
    · exact .zero
theorem eval_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (x : τ → R) :
    eval x P ∈ smallPolyValues g (S ∪ range x) := by
  simpa using (mem_smallPolyValues_iff_exists_aeval (t := x)).2 ⟨P, hP, rfl⟩
theorem bind₁_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (hg' : 0 < g')
    {u : τ → MvPolynomial ι R}
    (hu : ∀ l, u l ∈ smallPolysOver g' S ι) : bind₁ u P ∈ smallPolysOver (g * (g' + 1)) S ι :=
  have generators : C '' S ∪ range u ⊆ smallPolysOver g' S ι :=
    union_subset (fun _ hc ↦ mem_smallPolyValues_self hg' (.inl hc)) (range_subset_iff.2 hu)
  smallPolyValues_smallPolyValues_subset <| smallPolyValues_mono le_rfl generators <|
    mem_smallPolyValues_iff_exists_aeval.2 ⟨P, hP, rfl⟩
theorem rename_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (f : τ → ι) :
    rename f P ∈ smallPolysOver g S ι :=
  map_mem_smallPolyValues (rename f) (by rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) <;> simp [*]) hP
theorem homogenize_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (b : ι) (ν : τ → ι) :
    homogenize b ν g P ∈ smallPolysOver (2 * g) S ι := by
  have component (i) : homogeneousComponent i P ∈ smallPolysOver g S τ :=
    weightedHomogeneousComponent_mem_smallPolysOver hP 1 i
  have term (i) (_ : i ∈ Finset.range (g + 1)) : IsSignedMonomialSum (C '' S ∪ range X)
      (1 * 2 ^ g) (2 * g) (X b ^ (g - i) * rename ν (homogeneousComponent i P)) :=
    ((IsSignedMonomialSum.pow_of_mem (mem_union_right _ (mem_range_self b)) _).mul
      (rename_mem_smallPolysOver (component i) ν)).mono le_rfl (by omega)
  exact (IsSignedMonomialSum.sum term).mono
    (by simpa [two_mul, pow_add] using Nat.lt_two_pow_self) le_rfl
theorem polynomial_C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    Polynomial.C a ∈ smallUnivariatePolys g S :=
  map_mem_smallPolyValues Polynomial.C (fun _ hx => Or.inr (mem_image_of_mem _ hx)) ha
theorem polynomial_mem_smallPolyValues_of_coeff {P : Polynomial R} {n : ℕ} (deg : P.natDegree ≤ n)
    (hP : ∀ i, P.coeff i ∈ smallPolyValues g S) : P ∈ smallUnivariatePolys (g + 2 * n) S := by
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg), show g + 2 * n = n + (g + n) by ring]
  refine sum_mem_smallPolyValues_add (by simpa using n.lt_two_pow_self) fun i hi ↦
    mul_mem_smallPolyValues_add (polynomial_C_mem_smallPolyValues (hP i)) ?_
  exact (IsSignedMonomialSum.pow_of_mem (mem_insert ..) i).mono Nat.one_le_two_pow
    (Finset.mem_range_succ_iff.1 hi)
end Size
end

section
open NumberField Module
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace Subring
variable (Λ : Subring (𝓞 F))
def logHouseBall (z : ℝ) : Set (𝓞 F) := {x ∈ Λ | house (x : F) ≤ Real.exp z}
theorem mul_mem_logHouseBall {x y : 𝓞 F} {w z : ℝ} (hx : x ∈ Λ.logHouseBall w)
    (hy : y ∈ Λ.logHouseBall z) :
    x * y ∈ Λ.logHouseBall (w + z) :=
  ⟨mul_mem hx.1 hy.1, (house_mul_le (x : F) y).trans <|
    (mul_le_mul hx.2 hy.2 (house_nonneg _) (Real.exp_nonneg w)).trans_eq (Real.exp_add w z).symm⟩
theorem zero_mem_logHouseBall {z : ℝ} : 0 ∈ Λ.logHouseBall z :=
  ⟨zero_mem _, by simp [house, Real.exp_nonneg]⟩
theorem one_mem_logHouseBall {z : ℝ} (hz : 0 ≤ z) : 1 ∈ Λ.logHouseBall z :=
  ⟨one_mem _, by simpa [house]⟩
theorem logHouseBall_mono {w z : ℝ} (hwz : w ≤ z) : Λ.logHouseBall w ⊆ Λ.logHouseBall z :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (Real.exp_le_exp.2 hwz)⟩
variable {Λ} {a b : 𝓞 F} {y z : ℝ}
theorem add_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) (hb : b ∈ Λ.logHouseBall z) :
    a + b ∈ Λ.logHouseBall (z + 1) := by
  refine ⟨add_mem ha.1 hb.1, (house_add_le (a : F) b).trans ?_⟩
  grw [ha.2, hb.2, ← mul_two, Real.exp_one_gt_two, Real.exp_add]
theorem neg_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) : -a ∈ Λ.logHouseBall z :=
  ⟨neg_mem ha.1, by simpa [house] using ha.2⟩
theorem intCast_mem_logHouseBall_of_le_exp {c : ℤ} (le : |(c : ℝ)| ≤ Real.exp z) :
    ↑c ∈ Λ.logHouseBall z :=
  ⟨intCast_mem _ c, by simpa⟩
theorem natCast_mem_logHouseBall {k : ℕ} (le : k ≤ Real.exp z) : ↑k ∈ Λ.logHouseBall z :=
  mod_cast intCast_mem_logHouseBall_of_le_exp (c := k) (by simpa)
theorem choose_mem_logHouseBall (m k : ℕ) : ↑(m.choose k) ∈ Λ.logHouseBall m := by
  refine natCast_mem_logHouseBall ?_
  grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
  exact mod_cast m.choose_le_two_pow k
theorem sum_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F}
    (mem : ∀ x, f x ∈ Λ.logHouseBall z) (le : Fintype.card σ ≤ Real.exp y) :
    ∑ x, f x ∈ Λ.logHouseBall (z + y) := by
  refine ⟨sum_mem fun x _ => (mem x).1, ?_⟩
  push_cast
  grw [house_sum_le_sum_house, (mem _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le,
    Real.exp_add, mul_comm]
theorem prod_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F} {z : σ → ℝ}
    (mem : ∀ x, f x ∈ Λ.logHouseBall (z x)) : ∏ x, f x ∈ Λ.logHouseBall (∑ x, z x) := by
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact Λ.one_mem_logHouseBall le_rfl
  | cons x I _ ih => simpa using Λ.mul_mem_logHouseBall (mem x) ih
theorem pow_mem_logHouseBall (ha : a ∈ Λ.logHouseBall y) (j : ℕ) :
    a ^ j ∈ Λ.logHouseBall (j * y) := by
  simpa using prod_mem_logHouseBall fun _ : Fin j ↦ ha
theorem exists_intCast_eq (ha : a ∈ logHouseBall ⊥ z) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Real.exp z ∧ k = a := by
  obtain ⟨⟨k, rfl⟩, le⟩ := ha
  exact ⟨k, by simpa using le, rfl⟩
end Subring
end
end

section
open MvPolynomial NumberField Real Size IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : ℝ}
namespace Subring
variable {R : Subring (𝓞 F)}
open scoped NumberField.House in
theorem eval_mem_logHouseBall {σ : Type*} {Λ : ℝ} {P : MvPolynomial σ (𝓞 F)} {z : σ → 𝓞 F}
    (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (hB : 0 ≤ B) (hΛ : Λ ≤ B)
    (hz : ∀ i, z i ∈ R.logHouseBall B) : eval z P ∈ R.logHouseBall (g * (B + 1)) := by
  have mem : eval z P ∈ smallPolyValues g (R.logHouseBall B) := smallPolyValues_mono le_rfl
    (Set.union_subset (R.logHouseBall_mono hΛ) (Set.range_subset_iff.2 hz))
    (eval_mem_smallPolyValues hP z)
  refine ⟨smallPolyValues_subset_subring (Set.sep_subset _ _) mem, ?_⟩
  calc ‖eval z P‖ ≤ (2 ^ g : ℕ) * exp B ^ g :=
        mem.seminorm_le_mul_pow (normRingSeminorm (𝓞 F)) (norm_one (α := 𝓞 F)).le
          (one_le_exp hB) fun _ ↦ And.right
    _ = (exp B * 2) ^ g := by simp [mul_pow, mul_comm]
    _ ≤ exp (g * (B + 1)) := by grw [exp_nat_mul, exp_add, exp_one_gt_two]
end Subring
namespace Size
variable {σ α : Type*} {Λ : ℝ}
theorem abs_le_of_mem_logHouseBall {R : Subring (𝓞 F)} {y : 𝓞 F} (hy : y ∈ R.logHouseBall Λ)
    (w : Place F) : w.abs (y : F) ≤ exp (w.arch * Λ) :=
  isIntegral_and_house_le_iff.1 ⟨y.isIntegral_coe, hy.2⟩ w
end Size
end
end

section
section
open Filter IntermediateField
theorem OnePoint.eventually_map_pow_factorial_eq_self {p : ℕ} [Fact p.Prime] (s : OnePoint (AlgebraicClosure (ZMod p))) :
    ∀ᶠ n : ℕ in atTop, s.map (· ^ p ^ n.factorial) = s := by
  obtain _ | s := s
  · exact .of_forall fun _ => rfl
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) s)
  have : Finite (ZMod p)⟮s⟯ := Module.finite_of_finite (ZMod p)
  obtain ⟨f, pos, periodic⟩ :=
    (frobenius (ZMod p)⟮s⟯ p).injective.mem_periodicPts (AdjoinSimple.gen (ZMod p) s)
  filter_upwards [eventually_ge_atTop f] with n le
  have fixed := (periodic.trans_dvd (Nat.dvd_factorial pos le)).eq
  rw [iterate_frobenius] at fixed
  exact congr(OnePoint.some $(fixed).1)
end

section
open Finset Matrix
theorem IsPrecomplete.exists_limit_of_succ_sub_mem_pow {A : Type*} [CommRing A] {I : Ideal A}
    [IsPrecomplete I A] {z : ℕ → A} (hz : ∀ n : ℕ, z (n + 1) - z n ∈ I ^ (n + 1)) :
    ∃ l, ∀ n : ℕ, l - z n ∈ I ^ (n + 1) := by
  have smodEq_iff {x y : A} {n : ℕ} : x ≡ y [SMOD I ^ n • (⊤ : Ideal A)] ↔ y - x ∈ I ^ n := by
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨l, limit⟩ := IsPrecomplete.prec' z <| (AdicCompletion.isAdicCauchy_iff I A z).2
    fun n ↦ smodEq_iff.2 (Ideal.pow_le_pow_right n.le_succ (hz n))
  simp only [smodEq_iff] at limit
  exact ⟨l, fun n ↦ by simpa using add_mem (limit (n + 1)) (hz n)⟩
theorem IsAdicComplete.exists_isFixedPt_ideal {R ι : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] {T : (ι → I) → ι → I}
    (contracts : ∀ x x' (m : ℕ), (∀ i, (x' i - x i).1 ∈ I ^ m) →
      ∀ i, (T x' i - T x i).1 ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  let x (m : ℕ) : ι → I := m.rec 0 fun _ ↦ T
  have cauchy (m : ℕ) : ∀ i, (x (m + 1) i - x m i).1 ∈ I ^ (m + 1) :=
    m.rec (by simp [x]) fun _ ↦ contracts _ _ _
  choose l limit using fun i ↦
    IsPrecomplete.exists_limit_of_succ_sub_mem_pow (z := fun m : ℕ ↦ (x m i).1) (cauchy · i)
  lift l to ι → I using fun i ↦ by simpa [x] using limit i 0
  have close (m : ℕ) (i) : (T l i - l i).1 ∈ I ^ (m + 2) := by
    simpa [x] using sub_mem (contracts (x m) l _ (limit · m) i) (limit i (m + 1))
  exact ⟨l, Subtype.val_injective.comp_left <| IsHausdorff.StrictMono.funext' I
    (strictMono_id.add_const 2) fun m i ↦ Ideal.Quotient.eq.2 (close m i)⟩
theorem IsAdicComplete.exists_isFixedPt {R ι : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] {T : (ι → R) → ι → R} (contracts : ∀ x x' (m : ℕ),
      (∀ i, x' i - x i ∈ I ^ m) → ∀ i, T x' i - T x i ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  let S (x : ι → I) (i) : I :=
    ⟨T (T 0 + (↑) ∘ x) i - T 0 i, by simpa using contracts _ _ 0 (by simp) i⟩
  obtain ⟨x, fixed⟩ : ∃ x, S x = x := exists_isFixedPt_ideal fun _ _ m near i ↦ by
    simpa [S] using contracts _ _ m (by simpa using near) i
  exact ⟨T 0 + (↑) ∘ x, funext fun i ↦ eq_add_of_sub_eq' congr(($fixed i).1)⟩
variable {R S : Type} [CommRing R] [CommRing S] {I : Ideal R} {n : ℕ}
  {M N : Matrix (Fin n) (Fin n) R}
namespace Matrix
end Matrix
end

section
namespace Polynomial
variable {A k : Type*} [CommRing A] [Field k] {f : A[X]}
theorem exists_isRoot_add (I : Ideal A) [IsAdicComplete I A] {a c d : A} (small : c ∈ I)
    (dvd : f.derivative.eval a ∣ d) (value : f.eval a = d ^ 2 * c) : ∃ ε ∈ I, f.IsRoot (a + ε) := by
  set b := f.derivative.eval a
  obtain ⟨e, rfl⟩ := dvd
  obtain ⟨h, taylor⟩ : ∃ h : A[X], ∀ s,
      f.eval (a + b * c * s) = b ^ 2 * c * (e ^ 2 + s + c * h.eval s) := by
    obtain ⟨z, taylor⟩ := (f.map C).binomExpansion (C a) (C (b * c) * X)
    refine ⟨z * X ^ 2, fun s ↦ ?_⟩
    let y := b * c * s
    calc f.eval (a + y) = f.eval a + b * y + z.eval s * y ^ 2 := by
          simpa [eval_map, ← comp.eq_1] using congr(eval s $taylor)
      _ = _ := by simp [value, y]; ring
  let T (s : Unit → A) (i : Unit) := -e ^ 2 - c * h.eval (s i)
  have contracts (s s') (m : ℕ) (close : ∀ i, s' i - s i ∈ I ^ m) (i) :
      T s' i - T s i ∈ I ^ (m + 1) := by
    simpa [T, mul_sub, pow_succ'] using neg_mem <|
      Ideal.mul_mem_mul small (Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ h) (close i))
  obtain ⟨s, fixed⟩ := IsAdicComplete.exists_isFixedPt I contracts
  exact ⟨_, I.mul_mem_right _ (I.mul_mem_left b small),
    (taylor (s ())).trans (by linear_combination -b ^ 2 * c * congr($fixed ()))⟩
theorem exists_isRoot_lift {π : A →+* k} [IsAdicComplete (RingHom.ker π) A]
    (surjective : Function.Surjective π) {b : k} (root : (f.map π).IsRoot b)
    (simple : (f.map π).derivative.eval b ≠ 0) : ∃ α, f.IsRoot α ∧ π α = b := by
  have : IsLocalHom π := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y, rfl⟩ := surjective y
    rw [← map_one π, ← sub_eq_zero, ← map_mul, ← map_sub, ← RingHom.mem_ker] at hy
    exact isUnit_of_mul_isUnit_left <| Ideal.isUnit_of_sub_one_mem_jacobson_bot _ <|
      IsAdicComplete.le_jacobson_bot (RingHom.ker π) hy
  obtain ⟨a, rfl⟩ := surjective b
  obtain ⟨ε, small, zero⟩ := f.exists_isRoot_add (RingHom.ker π) (a := a) (d := 1)
    (by simpa using root) (IsUnit.of_map π _ (by simpa using simple)).dvd (by simp)
  exact ⟨_, zero, by simpa using small⟩
theorem exists_padic_root {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {r : ℤ} (dvd : ↑p ∣ f.eval r)
    (simple : ¬ ↑p ∣ f.derivative.eval r) : ∃ z : ℚ_[p], aeval z f = 0 := by
  have lt_iff (g : ℤ[X]) : ‖aeval (r : ℤ_[p]) g‖ < 1 ↔ ↑p ∣ g.eval r := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← eval_map_algebraMap, eval_intCast_map, eq_intCast,
      Int.cast_id]
  obtain ⟨z, root, -⟩ := hensels_lemma (F := f) (a := (r : ℤ_[p])) <| by
    rwa [(PadicInt.norm_le_one _).eq_of_not_lt ((lt_iff _).not.2 simple), one_pow, lt_iff]
  exact ⟨algebraMap ℤ_[p] _ z, by rw [aeval_algebraMap_apply, root, map_zero]⟩
end Polynomial
end

section
open Real
open scoped NNReal
namespace Valuation
variable (K : Type*) {S : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0)
  [v.IsTrivialOn K]
noncomputable def ball (c : ℝ) : Submodule K S where
  __ := v.leAddSubgroup ⟨exp c, exp_nonneg c⟩
  smul_mem' a y hy := by
    change v (a • y) ≤ exp c
    rw [Algebra.smul_def, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (v y).2 (IsTrivialOn.valuation_algebraMap_le_one v a)).trans hy
variable {K v} {c c' : ℝ} {a y : S}
theorem mem_ball : y ∈ v.ball K c ↔ v y ≤ exp c := Iff.rfl
theorem ball_mono : Monotone (v.ball K) := fun _ _ le _ hy ↦ hy.trans (exp_le_exp.2 le)
instance : SetLike.GradedMonoid (v.ball K) where
  one_mem := by simp [mem_ball]
  mul_mem c c' x y hx hy := by
    rw [mem_ball, map_mul, NNReal.coe_mul, exp_add]
    exact mul_le_mul hx hy (v y).2 (exp_nonneg c)
theorem mul_mem_ball (ha : a ∈ v.ball K c) (hy : y ∈ v.ball K c') : a * y ∈ v.ball K (c + c') :=
  SetLike.mul_mem_graded ha hy
theorem pow_mem_ball (hy : y ∈ v.ball K c) (m : ℕ) : y ^ m ∈ v.ball K (m * c) :=
  nsmul_eq_mul m c ▸ SetLike.pow_mem_graded m hy
theorem mem_ball_log (y : S) : y ∈ v.ball K (log (v y)) := le_exp_log _
theorem log_le_of_mem_ball (ha : v a ≠ 0) (mem : a ∈ v.ball K c) : log (v a) ≤ c :=
  (log_le_iff_le_exp (by positivity)).2 mem
theorem mul_mem_ball_iff : a * y ∈ v.ball K c ↔ (v a ≠ 0 → y ∈ v.ball K (c - log (v a))) := by
  obtain zero | ne := eq_or_ne (v a) 0
  · simp [mem_ball, zero, exp_nonneg]
  · rw [imp_iff_right ne, mem_ball, mem_ball, exp_sub, exp_log (by positivity),
      le_div_iff₀' (by positivity), ← NNReal.coe_mul, ← map_mul]
theorem pow_mem_ball_iff {m : ℕ} (hm : m ≠ 0) : y ^ m ∈ v.ball K (m * c) ↔ y ∈ v.ball K c := by
  rw [mem_ball, mem_ball, map_pow, NNReal.coe_pow, exp_nat_mul,
    pow_le_pow_iff_left₀ (NNReal.coe_nonneg _) (exp_nonneg c) hm]
theorem nonneg_of_mem_ball (ha : 1 ≤ v a) (mem : a ∈ v.ball K c) : 0 ≤ c :=
  one_le_exp_iff.1 (le_trans (mod_cast ha) mem)
theorem mem_ball_div_of_pow_mul_mem {m : ℕ} (hm : m ≠ 0) (ha : 1 ≤ v a)
    (mem : y ^ m * a ∈ v.ball K c) : y ∈ v.ball K (c / m) := by
  have le : v (y ^ m) ≤ v (y ^ m * a) := by simpa using le_mul_of_one_le_right' ha
  refine (pow_mem_ball_iff hm).1 ?_
  rw [mul_div_cancel₀ _ (mod_cast hm)]
  exact le_trans (mod_cast le) mem
theorem sum_pow_mul_mem_ball {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → S} {m : ℕ}
    (mem : ∀ i, a i ^ m * y ∈ v.ball K c) : (∑ i, a i) ^ m * y ∈ v.ball K c := by
  obtain ⟨i, largest⟩ := Finite.exists_max (v <| a ·)
  simp only [mem_ball, map_mul, map_pow] at mem ⊢
  grw [v.map_sum_le fun j _ ↦ largest j, mem]
open MvPolynomial in
theorem le_one_of_aeval_mem_ball {K : Type*} [Field K] [Algebra K S] [v.IsTrivialOn K]
    {σ : Type*} [Unique σ] {h : MvPolynomial σ K} (ne_zero : h ≠ 0) {u : S} (hu : u ∈ v.ball K c)
    (small : aeval (fun _ ↦ u) h ∈ v.ball K (-c)) : v u ≤ 1 := by
  by_contra! pole
  let P := uniqueAlgEquiv K σ h
  have value : v (P.aeval u) = v u ^ P.natDegree :=
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X u pole
      (EmbeddingLike.map_ne_zero_iff.2 ne_zero)
  rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← aeval_def] at value
  have product : aeval (fun _ ↦ u) h * u ∈ v.ball K (-c + c) := mul_mem_ball small hu
  rw [mem_ball, map_mul, value, ← pow_succ, neg_add_cancel, exp_zero] at product
  exact (one_lt_pow₀ pole P.natDegree.succ_ne_zero).not_ge product
end Valuation
end

section
open Finset MvPolynomial
noncomputable section
abbrev WittJet.valueAt {ι : Type*} {p : ℕ} [Fact p.Prime] {K S : Type*} [CommRing K] [CommRing S]
    [Algebra K S] (z : ι → WittVector p S) : MvPolynomial ι (WittVector p K) → WittVector p S :=
  eval₂ (WittVector.map (algebraMap K S)) z
namespace WittVector
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
variable (p) in
def coeffSubring (n : ℕ) (R : Subring A) : Subring (WittVector p A) :=
  ((truncate n).comp (map R.subtype)).range.comap (truncate n)
theorem mem_coeffSubring {n : ℕ} {R : Subring A} {x : WittVector p A} :
    x ∈ coeffSubring p n R ↔ ∀ j < n, x.coeff j ∈ R := by
  suffices (∃ y : WittVector p R, ∀ j < n, y.coeff j = x.coeff j) ↔ ∀ j < n, x.coeff j ∈ R by
    simpa [coeffSubring, TruncatedWittVector.ext_iff, Fin.forall_iff]
  refine ⟨fun ⟨y, hy⟩ j hj => hy j hj ▸ (y.coeff j).2, fun h => ?_⟩
  exact ⟨mk p fun j => if hj : j < n then ⟨_, h j hj⟩ else 0, fun j hj => by simp [hj]⟩
theorem coeff_teichmuller_mul (s : A) (x : WittVector p A) (j : ℕ) :
    (teichmuller p s * x).coeff j = s ^ p ^ j * x.coeff j := by
  have first : IsPoly p fun _ _ a ↦ teichmuller p (a.coeff 0) :=
    ⟨fun (i : ℕ) ↦ if i = 0 then X 0 else 0, fun _ _ a ↦ funext fun (i : ℕ) ↦ by
      cases i <;> simp [teichmuller_coeff_pos]⟩
  have left : IsPoly₂ p fun _ _ a x ↦ teichmuller p (a.coeff 0) * x := mulIsPoly₂.comp
  have right : IsPoly₂ p fun _ _ a x ↦ mk p fun (i : ℕ) ↦ a.coeff 0 ^ p ^ i * x.coeff i :=
    ⟨fun (i : ℕ) ↦ X (0, 0) ^ p ^ i * X (1, i), by simp [peval]⟩
  suffices teichmuller p s * x = mk p fun (i : ℕ) ↦ s ^ p ^ i * x.coeff i from congr(coeff $this j)
  refine left.ext right (fun R _ a x n ↦ ?_) A (teichmuller p s) x
  rw [map_mul, ghostComponent_teichmuller]
  simp only [ghostComponent_apply, aeval_wittPolynomial, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [coeff_mk, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)]
  ring
variable [CharP A p]
theorem ker_constantCoeff_pow_le (n : ℕ) :
    RingHom.ker constantCoeff ^ n ≤ RingHom.ker (truncate (p := p) (R := A) n) := by
  induction n with
  | zero => exact fun _ _ ↦ (mem_ker_truncate ..).2 (by simp)
  | succ n ih =>
    refine Ideal.mul_le.2 fun x hx y hy ↦ (mem_ker_truncate ..).2 fun _ ↦ ?_
    have x_zero : ∀ i < n, x.coeff i = 0 := (mem_ker_truncate ..).1 (ih hx)
    have y_zero : ∀ i < 1, y.coeff i = 0 := by simpa using hy
    rw [eq_iterate_verschiebung x_zero, eq_iterate_verschiebung y_zero, iterate_verschiebung_mul]
    exact iterate_verschiebung_coeff_eq_zero _
theorem ghostComponent_eq_pow (m : ℕ) (x : WittVector p A) :
    ghostComponent m x = x.coeff 0 ^ p ^ m := by
  simp [ghostComponent_apply, aeval_wittPolynomial, sum_range_succ']
theorem natCast_dvd_iff_coeff_zero_eq_zero [PerfectRing A p] {x : WittVector p A} :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
theorem natCast_dvd_sub_iff [PerfectRing A p] {x y : WittVector p A} :
    (p : WittVector p A) ∣ x - y ↔ x.coeff 0 = y.coeff 0 := by
  rw [natCast_dvd_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, sub_eq_zero]
  rfl
instance [PerfectRing A p] :
    IsAdicComplete (RingHom.ker (constantCoeff (p := p) (R := A))) (WittVector p A) := by
  rw [ker_constantCoeff]
  infer_instance
variable (p A) in
def ofPadicInt : ℤ_[p] →+* WittVector p A :=
  (map (ZMod.castHom dvd_rfl A)).comp (equiv p).symm.toRingHom
end WittVector
end
end

section
open MvPolynomial
namespace WittVector
variable {p : ℕ} [Fact p.Prime] {K A M : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommMonoid M]
def IsIsobaricBelow (𝒜 : M → Submodule K A) (n : ℕ) (c : M) (x : WittVector p A) : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • c)
variable {n : ℕ} {𝒜 : M → Submodule K A} {c c' : M} {x y : WittVector p A}
theorem IsIsobaricBelow.zero : IsIsobaricBelow 𝒜 n c (0 : WittVector p A) := fun j _ => by simp
theorem IsIsobaricBelow.of_truncate_eq (hx : IsIsobaricBelow 𝒜 n c x)
    (eq : truncate n y = truncate n x) : IsIsobaricBelow 𝒜 n c y := fun j hj ↦ by
  simpa only [← coeff_truncate _ ⟨j, hj⟩, eq] using hx j hj
theorem IsIsobaricBelow.teichmuller {a : A} (ha : a ∈ 𝒜 c) :
    IsIsobaricBelow 𝒜 n c (teichmuller p a) := by
  rintro (_ | j) _
  · simpa using ha
  · simp [teichmuller_coeff_pos]
omit [Fact p.Prime] in
theorem IsIsobaricBelow.coeff_zero_mem (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x) :
    x.coeff 0 ∈ 𝒜 c := by
  simpa using hx 0 hn
omit [Fact p.Prime] in
theorem IsIsobaricBelow.mono [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜)
    (hx : IsIsobaricBelow 𝒜 n c x) (hc : c ≤ c') : IsIsobaricBelow 𝒜 n c' x :=
  fun j hj => mono (nsmul_le_nsmul_right hc _) (hx j hj)
variable [SetLike.GradedMonoid 𝒜]
theorem isIsobaricBelow_iff_mem_reesRing :
    IsIsobaricBelow 𝒜 n c x ↔
      teichmuller p (.single c 1) * map AddMonoidAlgebra.singleZeroRingHom x ∈
        coeffSubring p n (SetLike.reesRing 𝒜).toSubring := by
  simp [IsIsobaricBelow, mem_coeffSubring, coeff_teichmuller_mul, SetLike.single_mem_reesRing]
theorem IsIsobaricBelow.ghostComponent_mem [CharP A p] (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x)
    (m : ℕ) : ghostComponent m x ∈ 𝒜 (p ^ m • c) :=
  ghostComponent_eq_pow m x ▸ SetLike.pow_mem_graded (p ^ m) (hx.coeff_zero_mem hn)
variable (p n 𝒜) in
noncomputable def isobaricBelow (c : M) : AddSubgroup (WittVector p A) :=
  .ofSub {x | IsIsobaricBelow 𝒜 n c x} ⟨0, .zero⟩ fun x hx y hy => by
    rw [Set.mem_ofPred_eq, isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
    simpa only [← sub_eq_add_neg, map_sub, mul_sub] using sub_mem hx hy
namespace IsIsobaricBelow
theorem add (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x + y) :=
  (isobaricBelow p n 𝒜 c).add_mem hx hy
theorem sub (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x - y) :=
  (isobaricBelow p n 𝒜 c).sub_mem hx hy
theorem sum {α : Type*} {s : Finset α} {f : α → WittVector p A}
    (hf : ∀ a ∈ s, IsIsobaricBelow 𝒜 n c (f a)) : IsIsobaricBelow 𝒜 n c (∑ a ∈ s, f a) :=
  (isobaricBelow p n 𝒜 c).sum_mem hf
theorem const (a : WittVector p K) : IsIsobaricBelow 𝒜 n 0 (map (algebraMap K A) a) :=
  fun j _ => by simpa using SetLike.algebraMap_mem_graded 𝒜 (a.coeff j)
theorem one : IsIsobaricBelow 𝒜 n 0 (1 : WittVector p A) := by
  simpa using const (𝒜 := 𝒜) (1 : WittVector p K)
theorem mul (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c' y) :
    IsIsobaricBelow 𝒜 n (c + c') (x * y) := by
  rw [isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
  rw [← mul_one (1 : A), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
instance _root_.WittVector.gradedMonoid_isobaricBelow :
    SetLike.GradedMonoid (isobaricBelow p n 𝒜) where
  one_mem := one
  mul_mem _ _ _ _ := mul
theorem pow (hx : IsIsobaricBelow 𝒜 n c x) (e : ℕ) : IsIsobaricBelow 𝒜 n (e • c) (x ^ e) :=
  SetLike.pow_mem_graded (A := isobaricBelow p n 𝒜) e hx
theorem teichmuller_pow_mul [CharP A p] {m e : ℕ} {u : WittVector p A} (hn : n ≤ m + 1)
    (hu : IsIsobaricBelow 𝒜 n c u) (hx : IsIsobaricBelow 𝒜 n c' (u ^ e * x)) :
    IsIsobaricBelow 𝒜 n (m • c + c') (WittVector.teichmuller p (u.coeff 0 ^ (e + m)) * x) := by
  let y := WittVector.teichmuller p (u.coeff 0) - u
  have hy : IsIsobaricBelow 𝒜 n c y :=
    .sub (fun j hj ↦ teichmuller (hu.coeff_zero_mem hj.pos) j hj) hu
  have term {i k} (sum_eq : i + k = e + m) :
      IsIsobaricBelow 𝒜 n (m • c + c') (y ^ i * (u ^ k * x)) := by
    obtain lt | ⟨l, rfl⟩ := (lt_or_ge m i).imp_right exists_add_of_le
    ·
      have y_mem : y ∈ RingHom.ker constantCoeff := (RingHom.sub_mem_ker_iff _).2 rfl
      have power_eq : truncate n y ^ n = 0 := by
        simpa using ker_constantCoeff_pow_le n (Ideal.pow_mem_pow y_mem n)
      exact zero.of_truncate_eq (by simp [pow_eq_zero_of_le (hn.trans lt) power_eq])
    ·
      obtain rfl : k = l + e := by omega
      simpa only [pow_add, add_nsmul, mul_assoc] using ((hy.pow i).mul (hu.pow l)).mul hx
  rw [map_pow, ← sub_add_cancel (WittVector.teichmuller p _) u, (Commute.all y u).add_pow',
    Finset.sum_mul]
  refine sum fun ⟨i, k⟩ mem ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  exact (isobaricBelow p n 𝒜 _).nsmul_mem (term (by simpa using mem)) _
end IsIsobaricBelow
theorem _root_.WittJet.isIsobaricBelow_eval₂ [PartialOrder M] [IsOrderedAddMonoid M]
    (mono : Monotone 𝒜) {ι : Type*} {ω : ι → M} {z : ι → WittVector p A}
    (hz : ∀ i, IsIsobaricBelow 𝒜 n (ω i) (z i)) {f} (hf : f ∈ weightLE (WittVector p K) ω c) :
    IsIsobaricBelow 𝒜 n c (WittJet.valueAt z f) :=
  eval₂_mem_of_mem_weightLE (isobaricBelow p n 𝒜)
    (fun _ _ le _ => (IsIsobaricBelow.mono mono · le)) IsIsobaricBelow.const hz hf
end WittVector
end

section
open MvPolynomial WittVector
noncomputable section
namespace WittJet
variable {ι κ : Type*}
abbrev WittIndex (ι : Type*) (n : ℕ) : Type _ := Σ _ : ι, Fin n
abbrev JetRing (K : Type*) [CommSemiring K] (ι : Type*) (n : ℕ) : Type _ :=
  MvPolynomial (WittIndex ι n) K
def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (n : ℕ) (ω : ι → M) :
    WittIndex ι n → M :=
  fun v => p ^ (v.2 : ℕ) • ω v.1
abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (n : ℕ) (d : ℕ) :
    Submodule K (JetRing K ι n) :=
  weightLE K (coordWeight p n (1 : ι → ℕ)) d
section Weight
variable {p : ℕ} {n : ℕ} {K M M' : Type*} [CommSemiring K] [AddCommMonoid M]
  [AddCommMonoid M'] {P : JetRing K ι n}
theorem weight_coordWeight_map (φ : M →+ M') (ω : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => φ (ω i)) α =
      φ (Finsupp.weight (coordWeight p n ω) α) := by
  simp only [Finsupp.weight_apply, map_finsuppSum, coordWeight, map_nsmul]
theorem coordWeight_prod (ω : ι → M) (ω' : ι → M') (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => (ω i, ω' i)) α =
      (Finsupp.weight (coordWeight p n ω) α, Finsupp.weight (coordWeight p n ω') α) :=
  Prod.ext (weight_coordWeight_map (.fst M M') _ α).symm
    (weight_coordWeight_map (.snd M M') _ α).symm
theorem weight_coordWeight_add (ω ω' : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => ω i + ω' i) α =
      Finsupp.weight (coordWeight p n ω) α + Finsupp.weight (coordWeight p n ω') α := by
  simp [Finsupp.weight_apply, coordWeight]
variable (p) in
abbrev monomialWeight : (WittIndex ι n →₀ ℕ) →+ ℕ := Finsupp.weight (coordWeight p n (1 : ι → ℕ))
theorem weight_coordWeight_const (c : M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun _ => c) α = monomialWeight p α • c := by
  simpa using weight_coordWeight_map (p := p) (multiplesHom M c) 1 α
theorem mem_weightLE_const_of_mem_totalWeightLE [PartialOrder M] [IsOrderedAddMonoid M] {k : ℕ}
    {c : M} (hc : 0 ≤ c) (hP : P ∈ totalWeightLE p K n k) :
    P ∈ weightLE K (coordWeight p n fun _ => c) (k • c) :=
  weightLE_le_weightLE_nsmul hc (by simp [coordWeight]) hP
theorem coordWeight_one_ne_zero [NeZero p] (v : WittIndex ι n) :
    coordWeight p n (1 : ι → ℕ) v ≠ 0 := by
  simp [coordWeight, NeZero.ne p]
theorem totalDegree_le_of_mem_totalWeightLE [NeZero p] {d : ℕ} (hP : P ∈ totalWeightLE p K n d) :
    P.totalDegree ≤ d := by
  simpa using mem_weightLE_one_iff_totalDegree_le.1 <| weightLE_le_weightLE_nsmul zero_le_one
    (by simp [Nat.one_le_iff_ne_zero, coordWeight_one_ne_zero]) hP
theorem monomialWeight_pos [NeZero p] {I : WittIndex ι n →₀ ℕ} (hI : I ≠ 0) :
    0 < monomialWeight p I :=
  have ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  (Nat.pos_of_ne_zero hv).trans_le (Finsupp.le_weight _ (coordWeight_one_ne_zero v) I)
variable (p) in
def multidegree (I : WittIndex ι n →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.weight (coordWeight p n fun l => Finsupp.single l 1) I
theorem weight_multidegree (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight ω (multidegree p I) = Finsupp.weight (coordWeight p n ω) I := by
  simp only [multidegree, ← weight_coordWeight_map, Finsupp.weight_single, one_smul]
variable [Fintype ι]
theorem multidegree_apply (I : WittIndex ι n →₀ ℕ) (l : ι) :
    multidegree p I l = ∑ j : Fin n, p ^ (j : ℕ) * I ⟨l, j⟩ := by
  classical
  simp [multidegree, Finsupp.weight_eq_sum, Fintype.sum_sigma, coordWeight, Finsupp.single_apply,
    mul_comm]
theorem weight_eq_sum_multidegree_smul (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n ω) I = ∑ l, multidegree p I l • ω l := by
  rw [← weight_multidegree, Finsupp.weight_eq_sum]
variable {e : ℕ} (hP : ∀ α ∈ P.support, ∀ l, multidegree p α l ≤ e)
include hP
theorem mem_weightLE_smul_sum_of_multidegree_le [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
    (hω : 0 ≤ ω) : P ∈ weightLE K (coordWeight p n ω) (e • ∑ l, ω l) :=
  mem_weightLE.2 fun α hα ↦ by
    rw [weight_eq_sum_multidegree_smul, Finset.smul_sum]
    exact Finset.sum_le_sum fun l _ ↦ nsmul_le_nsmul_left (hω l) (hP α hα l)
theorem mem_totalWeightLE_of_multidegree_le : P ∈ totalWeightLE p K n (Fintype.card ι * e) := by
  simpa [mul_comm] using mem_weightLE_smul_sum_of_multidegree_le hP (ω := (1 : ι → ℕ)) bot_le
end Weight
variable (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
def genericWittPoint : ι → WittVector p (JetRing K ι n) := fun l =>
  WittVector.mk p fun j => if h : j < n then X ⟨l, j, h⟩ else 0
variable {p} in
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2
variable {p K n} {S S' : Type*} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
theorem coeff_genericWittPoint (v : WittIndex ι n) :
    (genericWittPoint p K n v.1).coeff v.2 = X v := by
  simp [genericWittPoint]
@[simp]
theorem eval_X (z : ι → WittVector p S) (v : WittIndex ι n) :
    eval K n z (X v) = (z v.1).coeff v.2 :=
  aeval_X _ v
theorem eval_genericWittPoint (F : JetRing K ι n) :
    eval K n (genericWittPoint p S n) F = map (algebraMap K S) F := by
  simp only [eval, coeff_genericWittPoint, map_eq_eval₂Hom_C_comp]
  rfl
section Isobaric
variable {M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜]
  {ω : ι → M} {z : ι → WittVector p S} {P : JetRing K ι n} {c : M}
theorem isIsobaricBelow_genericWittPoint {ℬ : M → Submodule K (JetRing S ι n)} {l : ι}
    (h : ∀ j : Fin n, X ⟨l, j⟩ ∈ ℬ (p ^ (j : ℕ) • c)) :
    IsIsobaricBelow ℬ n c (genericWittPoint p S n l) :=
  fun j hj ↦ by simpa [genericWittPoint, hj] using h ⟨j, hj⟩
variable [PartialOrder M]
theorem eval_mem_of_isIsobaricBelow (mono : Monotone 𝒜)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n (ω l) (z l))
    (hP : P ∈ weightLE K (coordWeight p n ω) c) :
    eval K n z P ∈ 𝒜 c :=
  aeval_mem_of_mem_weightLE 𝒜 mono (fun v : WittIndex ι n => hz v.1 v.2 v.2.isLt) hP
variable [IsOrderedAddMonoid M]
theorem eval_mem_nsmul_of_mem_totalWeightLE (mono : Monotone 𝒜) (hc : 0 ≤ c)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n c (z l)) {k : ℕ}
    (hP : P ∈ totalWeightLE p K n k) : eval K n z P ∈ 𝒜 (k • c) :=
  eval_mem_of_isIsobaricBelow mono hz (mem_weightLE_const_of_mem_totalWeightLE hc hP)
end Isobaric
variable [Fact p.Prime]
theorem eval_zero (F : JetRing K ι n) :
    eval K n (0 : ι → WittVector p K) F = MvPolynomial.constantCoeff F := by
  simp [eval]
theorem exists_eval_eq (f : JetRing K ι n →ₐ[K] S) : ∃ z : ι → WittVector p S, eval K n z = f :=
  ⟨map f.toRingHom ∘ genericWittPoint p K n, by ext; simp [coeff_genericWittPoint]⟩
theorem eval_injective {K : Type*} [Field K] [Infinite K] :
    Function.Injective fun (P : JetRing K ι n) (ξ : ι → WittVector p K) => eval K n ξ P := by
  refine fun P Q h => MvPolynomial.funext fun a => ?_
  obtain ⟨ξ, hξ⟩ := exists_eval_eq (p := p) (K := K) (aeval a)
  simpa [hξ] using congrFun h ξ
theorem exists_eval_ne_zero {K : Type*} [Field K] [Infinite K] {P : JetRing K ι n} (ne : P ≠ 0) :
    ∃ ξ : ι → WittVector p K, eval K n ξ P ≠ 0 := by
  simpa [_root_.funext_iff] using (eval_injective (p := p)).ne ne
theorem eval_eq_of_truncate_eq {z z' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l)) :
    eval K n z = eval K n z' := by
  ext ⟨l, j⟩
  simpa using congrArg (TruncatedWittVector.coeff j) (h l)
theorem apply_eval_of_truncate_eq (f : S →ₐ[K] S') {z : ι → WittVector p S}
    {z' : ι → WittVector p S'}
    (h : ∀ l, truncate n (WittVector.map (f : S →+* S') (z l)) = truncate n (z' l))
    (F : JetRing K ι n) : f (eval K n z F) = eval K n z' F :=
  eval_eq_of_truncate_eq (K := K) h ▸ comp_aeval_apply ..
end WittJet
end
end

section
open MvPolynomial WittVector
noncomputable section
namespace WittJet
variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K S T : Type*} [CommRing K] [CommRing S]
  [CommRing T] [Algebra K S]
def pullback (n : ℕ) (Ξ : κ → MvPolynomial ι (WittVector p S)) :
    JetRing K κ n →ₐ[K] JetRing S ι n :=
  eval K n fun c => valueAt (genericWittPoint p S n) (Ξ c)
variable {n : ℕ} {Ξ : κ → MvPolynomial ι (WittVector p S)}
section Eval
variable [Algebra S T] [Algebra K T] [IsScalarTower K S T]
theorem eval_pullback (z : ι → WittVector p T) (P : JetRing K κ n) :
    eval S n z (pullback n Ξ P) = eval K n (fun c => valueAt z (Ξ c)) P := by
  refine apply_eval_of_truncate_eq ((eval S n z).restrictScalars K) (fun c => ?_) P
  simp only [eval₂_comp_left]
  congr 1
  · ext a j
    simp
  · ext l j
    simp [genericWittPoint]
end Eval
section Weight
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
  {ω' : κ → M} {c : M} {P : JetRing K κ n}
theorem pullback_mem_weightLE (hΞ : ∀ c, Ξ c ∈ weightLE _ ω (ω' c))
    (hP : P ∈ weightLE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightLE S (coordWeight p n ω) c := by
  let 𝒜 := weightLE S (coordWeight p n ω)
  have mono : Monotone 𝒜 := weightLE_mono
  have value (i) : (valueAt (genericWittPoint p S n) (Ξ i)).IsIsobaricBelow 𝒜 n (ω' i) :=
    isIsobaricBelow_eval₂ mono (fun l ↦ isIsobaricBelow_genericWittPoint fun j ↦
      X_mem_weightLE (w := coordWeight p n ω) ⟨l, j⟩) (hΞ i)
  have const (a : K) : C (algebraMap K S a) ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 _
  exact eval₂_mem_of_mem_weightLE 𝒜 mono const (fun v ↦ value v.1 v.2 v.2.isLt) hP
theorem pullback_mem_totalWeightLE {k d : ℕ} (hΞ : ∀ c, (Ξ c).totalDegree ≤ k)
    (hP : P ∈ totalWeightLE p K n d) : pullback n Ξ P ∈ totalWeightLE p S n (d * k) :=
  pullback_mem_weightLE (fun c ↦ mem_weightLE_one_iff_totalDegree_le.2 (hΞ c))
    (mem_weightLE_const_of_mem_totalWeightLE k.zero_le hP)
theorem pullback_mem_weightGE (hΞ : ∀ c, Ξ c ∈ weightGE _ ω (ω' c))
    (hP : P ∈ weightGE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightGE S (coordWeight p n ω) c :=
  pullback_mem_weightLE (M := Mᵒᵈ) hΞ hP
end Weight
end WittJet
end
end

section
open MvPolynomial Finsupp
noncomputable section
namespace WittJet
variable {ι : Type*} (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] (n : ℕ)
variable {p K} in
def translate {S : Type*} [CommRing S] [Algebra K S] (y : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] JetRing S ι n :=
  pullback n fun l => C (y l) + X l
variable {n} in
def hasseDeriv (I : WittIndex ι n →₀ ℕ) : Module.End K (JetRing K ι n) :=
  (lcoeff (JetRing K ι n) I).restrictScalars K ∘ₗ
    (translate n (genericWittPoint p K n)).toLinearMap
variable {p K n} {S : Type*} [CommRing S] [Algebra K S] {F G : JetRing K ι n}
  {I J a : WittIndex ι n →₀ ℕ}
theorem hasseDeriv_eq_coeff_taylor (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    hasseDeriv p K I F = (translate n (genericWittPoint p K n) F).coeff I := rfl
section Translate
theorem translate_eq_eval (y : ι → WittVector p S) : translate n y =
    eval K n fun l => WittVector.map C (y l) + genericWittPoint p S n l := by
  simp [translate, pullback]
theorem eval_translate {S' : Type*} [CommRing S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower K S S']
    (z : ι → WittVector p S') (y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) =
      eval K n (fun l => WittVector.map (algebraMap S S') (y l) + z l) F := by
  simp [translate, eval_pullback]
theorem eval_translate_eq_eval_add (z y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) = eval K n (y + z) F := by
  simp [eval_translate, WittVector.map_id, Pi.add_def]
@[simp] theorem translate_zero (F : JetRing K ι n) :
    translate n (0 : ι → WittVector p K) F = F := by
  simp [translate_eq_eval, eval_genericWittPoint, map_id]
theorem translate_translate (y y' : ι → WittVector p K) (F : JetRing K ι n) :
    translate n y (translate n y' F) = translate n (y + y') F := by
  simp [translate_eq_eval y, eval_translate, translate_eq_eval (y + y'), add_left_comm, add_assoc]
theorem coeff_translate (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    (translate n y F).coeff I = eval K n y (hasseDeriv p K I F) := by
  have specialize :
      mapAlgHom (eval K n y) (translate n (genericWittPoint p K n) F) = translate n y F := by
    rw [translate_eq_eval, translate_eq_eval]
    refine apply_eval_of_truncate_eq _ (fun l => ?_) F
    simp only [map_add]
    congr 1 <;> ext j <;> simp [genericWittPoint]
  rw [← specialize, mapAlgHom_apply, coeff_map]
  rfl
theorem translate_hasseDeriv (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    translate n y (hasseDeriv p K I F) = hasseDeriv p S I (translate n y F) := by
  conv_lhs => rw [translate_eq_eval, ← coeff_translate, translate_eq_eval]
  conv_rhs => rw [hasseDeriv_eq_coeff_taylor, translate_eq_eval (genericWittPoint p S n),
    eval_translate]
  simp only [map_add, add_assoc]
  rfl
theorem translate_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {c : M} (hω : 0 ≤ ω) (y : ι → WittVector p S)
    (hF : F ∈ weightLE K (coordWeight p n ω) c) :
    translate n y F ∈ weightLE S (coordWeight p n ω) c :=
  pullback_mem_weightLE
    (fun l ↦ add_mem (weightLE_mono (hω l) (monomial_mem_weightLE 0 _)) (X_mem_weightLE l)) hF
end Translate
section Rules
@[simp]
theorem hasseDeriv_zero (F : JetRing K ι n) : hasseDeriv p K 0 F = F := by
  rw [hasseDeriv_eq_coeff_taylor, ← constantCoeff_eq, ← eval_zero (p := p)]
  simp [eval_translate, eval_genericWittPoint, map_id, WittVector.map_id]
theorem translate_sub_mem {N : Submodule K (JetRing K ι n)} (y : ι → WittVector p K)
    (mem : ∀ I ≠ 0, hasseDeriv p K I F ∈ N) : translate n y F - F ∈ N := by
  let G := translate n (genericWittPoint p K n) F - C F
  have coeff_mem (I) : G.coeff I ∈ N := by
    obtain rfl | ne := eq_or_ne I 0
    · simp [G, ← hasseDeriv_eq_coeff_taylor]
    · simpa [G, coeff_C_of_ne_zero ne] using! mem I ne
  have taylor := calc translate n y F - F
    _ = eval _ n (WittVector.map C ∘ y) G := by
      simp [G, eval_translate_eq_eval_add, translate_eq_eval y, Pi.add_def, add_comm]
    _ = ∑ I ∈ G.support, (∏ v ∈ I.support, (y v.1).coeff v.2 ^ I v) • G.coeff I := by
      simp [eval, eval_eq, smul_eq_C_mul, mul_comm]
  exact taylor ▸ sum_mem fun I _ ↦ N.smul_mem _ (coeff_mem I)
theorem hasseDeriv_mul_of_forall_eq_zero (F : JetRing K ι n) {H : JetRing K ι n}
    (zero : ∀ J ≤ I, J ≠ 0 → hasseDeriv p K J H = 0) :
    hasseDeriv p K I (F * H) = hasseDeriv p K I F * H := by
  classical
  rw [hasseDeriv_eq_coeff_taylor, map_mul, coeff_mul, Finset.sum_eq_single_of_mem (I, 0) (by simp)]
  · simp only [← hasseDeriv_eq_coeff_taylor, hasseDeriv_zero]
  · rintro ⟨L, J⟩ mem ne
    obtain rfl : L + J = I := by simpa using mem
    exact mul_eq_zero_of_right _ (zero J le_add_self (by rintro rfl; simp at ne))
theorem hasseDeriv_mul_pow_char_pow_of_lt [CharP K p] {m : ℕ} (hI : ∀ v, I v < p ^ m)
    (F H : JetRing K ι n) :
    hasseDeriv p K I (F * H ^ p ^ m) = hasseDeriv p K I F * H ^ p ^ m := by
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have not_dvd : ¬p ^ m ∣ J v :=
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) ((le v).trans_lt (hI v))
  rw [hasseDeriv_eq_coeff_taylor, map_pow, ← map_iterateFrobenius_expand, coeff_map,
    coeff_expand_of_not_dvd _ not_dvd, map_zero]
end Rules
section Support
variable {S : Set (WittIndex ι n)}
theorem eval_add_mem_of_mem_supported {T : Type*} [CommRing T] [Algebra K T] {A : Subalgebra K T}
    (hS : IsLowerSet S) (hF : F ∈ supported K S) {x z : ι → WittVector p T}
    (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) (hz : ∀ v ∈ S, (z v.1).coeff v.2 ∈ A) :
    eval K n (fun l ↦ x l + z l) F ∈ A := by
  refine Algebra.adjoin_le (S := A.comap (eval K n fun l ↦ x l + z l)) ?_ hF
  rintro _ ⟨⟨l, j⟩, hj, rfl⟩
  have mem {x : ι → WittVector p T} (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) :
      x l ∈ WittVector.coeffSubring p (j + 1) A.toSubring :=
    WittVector.mem_coeffSubring.2 fun i hi ↦
      hx ⟨l, i, hi.trans_le j.2⟩ (hS (Sigma.mk_le_mk_iff.2 (Nat.le_of_lt_succ hi)) hj)
  simpa using WittVector.mem_coeffSubring.1 (add_mem (mem hx) (mem hz)) j j.val.lt_succ_self
set_option maxHeartbeats 900000 in
theorem translate_mem_supported {T : Type*} [CommRing T] [Algebra K T] (hS : IsLowerSet S)
    (hF : F ∈ supported K S) (y : ι → WittVector p T) : translate n y F ∈ supported T S := by
  rw [translate_eq_eval]
  exact eval_add_mem_of_mem_supported (A := (supported T S).restrictScalars K) hS hF
    (fun v _ ↦ (supported T S).algebraMap_mem _)
    fun v hv ↦ Algebra.subset_adjoin ⟨v, hv, (coeff_genericWittPoint v).symm⟩
theorem hasseDeriv_mem_supported (hS : IsLowerSet S) (hF : F ∈ supported K S)
    (I : WittIndex ι n →₀ ℕ) : hasseDeriv p K I F ∈ supported K S := by
  obtain ⟨G, hG⟩ :
      translate n (genericWittPoint p K n) F ∈ (mapAlgHom (supported K S).val).range := by
    rw [translate_eq_eval]
    refine eval_add_mem_of_mem_supported (T := JetRing (JetRing K ι n) ι n) hS hF
      (fun v hv => ?_) fun v _ => ?_
    · exact ⟨C ⟨X v, Algebra.subset_adjoin ⟨v, hv, rfl⟩⟩, by simp [coeff_genericWittPoint]⟩
    · exact ⟨X v, by simp [coeff_genericWittPoint]⟩
  simp [hasseDeriv_eq_coeff_taylor, ← hG, coeff_map]
theorem hasseDeriv_mul_of_mem_supported (hS : IsLowerSet S) (hG : G ∈ supported K S)
    (hI : ∀ v ∈ S, I v = 0) (F : JetRing K ι n) :
    hasseDeriv p K I (G * F) = G * hasseDeriv p K I F := by
  rw [mul_comm, mul_comm G]
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ by_contra fun hJ ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have v_mem : v ∈ S := MvPolynomial.mem_supported.1 (translate_mem_supported hS hG _)
    (support_subset_vars_of_mem_support (MvPolynomial.mem_support_iff.2 hJ) (by simpa using hv))
  exact hv (by simpa [hI v v_mem] using le v)
end Support
end WittJet
end
end

section
open MvPolynomial
noncomputable section
namespace WittJet
variable {ι : Type*} (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
variable {n} in
abbrev normalizedWeight (ω : ι → ℝ) : WittIndex ι n → ℝ :=
  coordWeight p n (ω / (p : ι → ℝ) ^ (n - 1))
variable {n} in
theorem weight_normalizedWeight (a : WittIndex ι n →₀ ℕ) :
    a.weight (normalizedWeight p 1) = monomialWeight p a / p ^ (n - 1) :=
  (weight_coordWeight_const (1 / p ^ (n - 1) : ℝ) a).trans (by ring)
theorem weightLE_normalizedWeight_one [NeZero p] (k : ℕ) :
    weightLE K (normalizedWeight p (1 : ι → ℝ)) k = totalWeightLE p K n (k * p ^ (n - 1)) := by
  ext F
  have pos : (0 : ℝ) < p ^ (n - 1) := mod_cast Nat.pos_of_neZero _
  simp_rw [mem_weightLE, weight_normalizedWeight, div_le_iff₀ pos]
  norm_cast
variable {p K n} {ω : ι → ℝ} {c : ℝ}
theorem translate_mem_weightLE_normalizedWeight [Fact p.Prime] (hω : 0 ≤ ω) (y : ι → WittVector p K)
    {F : JetRing K ι n} (hF : F ∈ weightLE K (normalizedWeight p ω) c) :
    translate n y F ∈ weightLE K (normalizedWeight p ω) c :=
  translate_mem_weightLE (fun l => div_nonneg (hω l) (by simp)) y hF
theorem pow_prime_pow_mem_graded [NeZero p] {S : Type*} [CommRing S] [Algebra K S]
    {𝒜 : ℝ → Submodule K S} [SetLike.GradedMonoid 𝒜] {y : S} {n j : ℕ} (hj : j < n)
    (hy : y ∈ 𝒜 (p ^ j • (c / p ^ (n - 1)))) :
    y ^ p ^ (n - 1 - j) ∈ 𝒜 c := by
  have power := SetLike.pow_mem_graded (p ^ (n - 1 - j)) hy
  rw [smul_smul, pow_sub_mul_pow p (Nat.le_sub_one_of_lt hj)] at power
  simpa [mul_div_cancel₀, NeZero.ne p] using power
end WittJet
end
end

section
open MvPolynomial WittJet WittVector Real
open scoped NNReal
namespace Valuation
section Jet
variable {p : ℕ} [Fact p.Prime] (K : Type*) {S ι : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c
variable {K v} {m n e : ℕ} {c c' t s γ d : ℝ} {x u : WittVector p S}
    {z : ι → WittVector p S} {τ : ι → ℝ}
theorem wittSizeLE_iff_coeff_pow_mem_ball :
    v.WittSizeLE K n c x ↔ ∀ j < n, x.coeff j ^ p ^ (n - 1 - j) ∈ v.ball K (c * p ^ (n - 1)) := by
  refine forall₂_congr fun j hj ↦ ?_
  have weight_eq : c * p ^ (n - 1) = (p ^ (n - 1 - j) : ℕ) * p ^ j • c := by
    simp [← mul_assoc, pow_sub_mul_pow _ (Nat.le_sub_one_of_lt hj), mul_comm c]
  exact weight_eq ▸ (pow_mem_ball_iff (NeZero.ne _)).symm
namespace WittSizeLE
omit [Fact p.Prime] in
theorem mono (hx : v.WittSizeLE K n c x) (le : c ≤ c') : v.WittSizeLE K n c' x :=
  IsIsobaricBelow.mono ball_mono hx le
theorem ghostComponent_mem_ball [CharP S p] (hn : 0 < n) (hx : v.WittSizeLE K n c x) :
    ghostComponent (n - 1) x ∈ v.ball K (c * p ^ (n - 1)) := by
  simpa [mul_comm c] using hx.ghostComponent_mem hn (n - 1)
theorem exp_neg_le_of_mul_eq_one (hx : v.WittSizeLE K (m + 1) c x) (inverse : u * x = 1) :
    exp (-c) ≤ v (u.coeff 0) := by
  have inverse_le : v (x.coeff 0) ≤ exp c := hx.coeff_zero_mem m.succ_pos
  grw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), ← inverse_le]
  simp [← NNReal.coe_mul, ← map_mul, ← mul_coeff_zero, inverse]
theorem of_pow_mul [CharP S p] (hn : n ≤ m + 1) (hu : v.WittSizeLE K n c u) (ne : v (u.coeff 0) ≠ 0)
    (hx : v.WittSizeLE K n c' (u ^ e * x)) :
    v.WittSizeLE K n (c' + m * c - (e + m) * log (v (u.coeff 0))) x := fun j hj ↦ by
  have cleared : (u.coeff 0 ^ (e + m)) ^ p ^ j * x.coeff j ∈ v.ball K (p ^ j • (m • c + c')) :=
    coeff_teichmuller_mul _ x j ▸ hu.teichmuller_pow_mul hn hx j hj
  have log_factor : log (v ((u.coeff 0 ^ (e + m)) ^ p ^ j)) =
      p ^ j * ((e + m) * log (v (u.coeff 0))) := by simp
  refine ball_mono (le_of_eq ?_) (mul_mem_ball_iff.1 cleared (by simp [ne]))
  rw [log_factor]
  ring
theorem mem_ball_of_clear_denominator [CharP S p] (hn : 0 < n) (he : 0 < e)
    (hu : v.WittSizeLE K n c u) {w : ι → ℕ}
    (hz : ∀ l, v.WittSizeLE K n (τ l + w l * c) (u ^ w l * z l)) {a : S}
    (ha : ∀ s ≥ 0, (∀ l, v.WittSizeLE K n (τ l + (w l + n) * s) (z l)) →
      a ∈ v.ball K ((γ + e * s) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  refine mul_mem_ball_iff.2 fun ne_pow ↦ ?_
  have ne : v (u.coeff 0) ≠ 0 := by simpa [ghostComponent_eq_pow, he.ne', NeZero.ne p] using ne_pow
  set size := log (v (u.coeff 0))
  have size_le : size ≤ c := log_le_of_mem_ball ne (hu.coeff_zero_mem hn)
  have a_mem : a ∈ v.ball K ((γ + e * (c - size)) * p ^ (n - 1)) :=
    ha _ (sub_nonneg.2 size_le) fun l ↦
      (hu.of_pow_mul n.le_succ ne (hz l)).mono (le_of_eq (by ring))
  refine ball_mono (le_of_eq ?_) a_mem
  simp [ghostComponent_eq_pow, size]
  ring
theorem mem_ball_of_common_denominator [CharP S p] (hn : 0 < n) (he : 0 < e) {k : ℕ}
    (le : k * (1 + n) ≤ e) (hu : v.WittSizeLE K n c u)
    (hz : ∀ l, v.WittSizeLE K n (τ l + c) (u * z l)) {a : S}
    (ha : ∀ r ≥ 0, (∀ l, v.WittSizeLE K n (τ l + r) (z l)) →
      a ∈ v.ball K ((γ + k * r) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  refine hu.mem_ball_of_clear_denominator (w := 1) hn he (by simpa using hz) fun s hs z_le ↦ ?_
  have mem : a ∈ v.ball K ((γ + k * ((1 + n) * s)) * p ^ (n - 1)) :=
    ha _ (by positivity) (by simpa using z_le)
  refine ball_mono ?_ mem
  grw [← le, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc (k : ℝ)]
end WittSizeLE
end Jet
section Polydisc
variable {K S T σ : Type*} [CommRing K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  (v : Valuation S ℝ≥0) (p n : ℕ) (w : σ → ℝ)
noncomputable def polydiscNorm : Valuation (JetRing S σ n) ℝ≥0 :=
  v.monoidGauss ⟨fun I ↦ (exp (I.weight (coordWeight p n w))).toNNReal, by simp,
    by simp [exp_add, toNNReal_mul, exp_nonneg]⟩
variable {v p n w}
@[simp] theorem polydiscNorm_C (a : S) : v.polydiscNorm p n w (C a) = v a :=
  (v.supTerms_single ..).trans (by simp)
@[simp] theorem coe_polydiscNorm_X (s) :
    v.polydiscNorm p n w (X s) = exp (coordWeight p n w s) :=
  (congrArg _ (v.supTerms_single ..)).trans (by simp [Finsupp.weight_single, exp_nonneg])
variable [v.IsTrivialOn K] {v' : Valuation T ℝ≥0} [v'.IsTrivialOn K] {c : ℝ}
  {F : JetRing S σ n}
instance : (v.polydiscNorm p n w).IsTrivialOn K :=
  ⟨fun a ha ↦ (polydiscNorm_C _).trans (IsTrivialOn.eq_one a ha)⟩
theorem mem_ball_polydiscNorm : F ∈ (v.polydiscNorm p n w).ball K c ↔
    ∀ I : WittIndex σ n →₀ ℕ, F.coeff I ∈ v.ball K (c - I.weight (coordWeight p n w)) := by
  rw [mem_ball, ← le_toNNReal_iff_coe_le (exp_nonneg c)]
  refine (v.supTerms_le_iff _).trans ?_
  simp [mem_ball, ← NNReal.coe_le_coe, exp_nonneg, exp_sub, le_div_iff₀, exp_pos]
  rfl
theorem eval_mem_ball_of_mem_ball_polydiscNorm [Algebra S T]
    (extends_eq : ∀ a, v' (algebraMap S T a) = v a) {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) (hF : F ∈ (v.polydiscNorm p n w).ball K c) :
    WittJet.eval S n z F ∈ v'.ball K c := by
  rw [WittJet.eval, aeval_def, eval₂_eq]
  refine sum_mem fun I _ ↦ ?_
  have coeff_mem : algebraMap S T (F.coeff I) ∈ v'.ball K (c - I.weight (coordWeight p n w)) := by
    simpa only [mem_ball, extends_eq] using mem_ball_polydiscNorm.1 hF I
  have monomial_mem :
      ∏ i ∈ I.support, (z i.1).coeff i.2 ^ I i ∈ v'.ball K (I.weight (coordWeight p n w)) :=
    SetLike.prod_pow_mem_graded _ _ _ _ fun ⟨l, j, hj⟩ _ ↦ hz l j hj
  simpa using mul_mem_ball coeff_mem monomial_mem
theorem wittSizeLE_genericWittPoint (l : σ) :
    (v.polydiscNorm p n w).WittSizeLE K n (w l) (genericWittPoint p S n l) :=
  isIsobaricBelow_genericWittPoint fun j ↦ by simp [mem_ball, coordWeight]
variable {M : Type*} [AddCommMonoid M] {ω ω' ω₀ : σ → M} {A A' : Set M}
variable (v K p ω A) in
def HasSmallTerms (c : ℝ) (F : JetRing S σ n) : Prop :=
  ∀ I : WittIndex σ n →₀ ℕ, I.weight (coordWeight p n ω) ∈ A → F.coeff I ∈ v.ball K c
theorem HasSmallTerms.mono {s : ℝ} (small : v.HasSmallTerms K p ω A c F) (le : c ≤ s) :
    v.HasSmallTerms K p ω A s F :=
  fun I mem ↦ ball_mono le (small I mem)
theorem HasSmallTerms.of_mem_weightLE [PartialOrder M] [IsOrderedAddMonoid M] {b : M}
    (small : v.HasSmallTerms K p ω₀ A c F) (lower : IsLowerSet A) (eq : ∀ l, ω₀ l = ω l + ω' l)
    (hF : F ∈ weightLE S (coordWeight p n ω') b) (hA : ∀ a ∈ A', a + b ∈ A) :
    v.HasSmallTerms K p ω A' c F := fun I mem ↦ by
  by_cases! occurs : I ∉ F.support
  · simp [notMem_support_iff.1 occurs]
  refine small I (lower ?_ (hA _ mem))
  grw [funext eq, weight_coordWeight_add, mem_weightLE.1 hF I occurs]
variable [Fact p.Prime] {f : S →+* T} (extends_eq : ∀ a, v' (f a) = v a)
include extends_eq
theorem WittSizeLE.map {y : WittVector p S} (hy : v.WittSizeLE K n c y) :
    v'.WittSizeLE K n c (y.map f) :=
  fun j hj ↦ by simpa [mem_ball, extends_eq] using hy j hj
theorem wittSizeLE_dotProduct [Fintype σ] {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) {a : σ → WittVector p S}
    (ha : ∀ l, v.WittSizeLE K n (c - w l) (a l)) :
    v'.WittSizeLE K n c (WittVector.map f ∘ a ⬝ᵥ z) :=
  .sum fun l _ ↦ by simpa using ((ha l).map extends_eq).mul (hz l)
end Polydisc
section Trivial
variable {K S σ : Type*} [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [DecidablePred fun a : S ↦ a = 0]
instance : (1 : Valuation S ℝ≥0).IsTrivialOn K := ⟨fun a ha ↦ by simp [one_apply_def, ha]⟩
theorem mem_ball_one {a : S} {c : ℝ} : a ∈ (1 : Valuation S ℝ≥0).ball K c ↔ (a ≠ 0 → 0 ≤ c) := by
  by_cases zero : a = 0 <;> simp [zero, mem_ball, one_apply_def]
end Trivial
end Valuation
variable {K S : Type*} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S] {v : Valuation S ℝ≥0}
  [v.IsTrivialOn K]
open Polynomial in
theorem Valuation.exists_isRoot_one_le_aeval {f : K[X]} (degree_ne : f.degree ≠ 0)
    (separable : f.Separable) (b : S) :
    ∃ a, f.IsRoot a ∧ ∀ g, f = (.X - .C a) * g → 1 ≤ v (g.aeval b) := by
  let l (a : K) := b - algebraMap K S a
  obtain ⟨a, root, nearest⟩ := Set.exists_min_image _ (v <| l ·)
    (finite_setOfPred_isRoot separable.ne_zero) (IsAlgClosed.exists_root _ degree_ne)
  refine ⟨a, root, ?_⟩
  rintro g rfl
  have not_root : ¬g.IsRoot a := by simpa using separable.aeval_derivative_ne_zero root
  have far (a') (ha' : a' ∈ g.roots) := calc
    1 = v (algebraMap K S (a' - a)) :=
      (IsTrivialOn.eq_one _ (sub_ne_zero.2 (ne_of_mem_of_not_mem ha' (by simp_all)))).symm
    _ = v (l a - l a') := by simp [l]
    _ ≤ v (l a') := v.map_sub_le (nearest a' (by simp_all)) le_rfl
  have lead : v (algebraMap K S g.leadingCoeff) = 1 := IsTrivialOn.eq_one _ fun _ ↦ by simp_all
  rw [(IsAlgClosed.splits g).eq_prod_roots]
  simpa [map_multiset_prod, lead, l] using
    Multiset.one_le_prod_of_one_le (Multiset.forall_mem_map_iff.2 far)
open Valuation Polynomial in
theorem WittJet.exists_root_wittSizeLE_sub_mul {p m d : ℕ} [Fact p.Prime] [CharP K p] [CharP S p]
    {f : (WittVector p K)[X]} (degree_le : f.natDegree ≤ d)
    (degree_ne : (f.map WittVector.constantCoeff).degree ≠ 0)
    (separable : (f.map WittVector.constantCoeff).Separable) {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE K (m + 1) s β) :
    ∃ α : f.rootSet (WittVector p K), ∀ r y,
      v.WittSizeLE K (m + 1) r (f.eval₂ (WittVector.map (algebraMap K S)) β * y) →
        v.WittSizeLE K (m + 1) (r + m * (d * s)) ((β - map (algebraMap K S) α.1) * y) := by
  obtain ⟨a, root, nearest⟩ := v.exists_isRoot_one_le_aeval degree_ne separable (β.coeff 0)
  obtain ⟨α, lift, rfl⟩ := exists_isRoot_lift (constantCoeff_surjective p) root
    (separable.aeval_derivative_ne_zero root)
  have ne_zero : f ≠ 0 := ne_zero_of_map (f := mapRingHom _) separable.ne_zero
  refine ⟨⟨α, (mem_rootSet_of_ne ne_zero).2 lift⟩, fun r y small ↦ ?_⟩
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 lift
  let U := g.eval₂ (WittVector.map (algebraMap K S)) β
  have coeff_eq : (g.map WittVector.constantCoeff).aeval (β.coeff 0) = U.coeff 0 :=
    (g.eval₂_map ..).trans (g.hom_eval₂ (WittVector.map _) WittVector.constantCoeff β).symm
  have one_le : 1 ≤ v (U.coeff 0) := coeff_eq ▸ nearest _ (by simp)
  have g_le : g.natDegree ≤ d := (natDegree_le_of_dvd (dvd_mul_left ..) ne_zero).trans degree_le
  have hU : v.WittSizeLE K (m + 1) (d * s) U := by
    unfold U
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine IsIsobaricBelow.sum fun i hi ↦ ?_
    refine WittSizeLE.mono ((IsIsobaricBelow.const (g.coeff i)).mul (hβ.pow i)) ?_
    grw [zero_add, nsmul_eq_mul, le_natDegree_of_mem_supp i hi, g_le]
  have quotient_le : v.WittSizeLE K (m + 1) (r + m * (d * s) - ((1 : ℕ) + m) * log (v (U.coeff 0)))
      ((β - map (algebraMap K S) α) * y) := hU.of_pow_mul le_rfl (one_pos.trans_le one_le).ne'
    (by simpa [U, mul_left_comm, mul_assoc] using small)
  exact quotient_le.mono (sub_le_self _ (mul_nonneg (by positivity) (log_nonneg one_le)))
end
end

section
section
open MvPolynomial WittJet Valuation
open scoped NNReal
noncomputable section
namespace WittVanishing
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S]
  {η η' : Type} (n k : ℕ)
variable (S) in
abbrev baseChange {A : Type} [CommRing A] (σ : A →+* WittVector p (AlgebraicClosure (ZMod p))) :
    A →+* WittVector p S :=
  (WittVector.map (algebraMap (AlgebraicClosure (ZMod p)) S)).comp σ
def valuesWeightLE (x : η → WittVector p S) (k : ℕ) : Submodule (AlgebraicClosure (ZMod p)) S :=
  (totalWeightLE p (AlgebraicClosure (ZMod p)) n k).map (eval (AlgebraicClosure (ZMod p)) _ x).toLinearMap
abbrev valuesDegreeLE (x : η → WittVector p S) : Submodule (AlgebraicClosure (ZMod p)) S :=
  valuesWeightLE n x (k * p ^ (n - 1))
variable {n k} {k' : ℕ} {x : η → WittVector p S} {G : S}
instance : SetLike.GradedMonoid (valuesWeightLE n x) := .map _
theorem valuesWeightLE_mono : Monotone (valuesWeightLE n x) :=
  fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)
variable (n x) in
theorem isIsobaricBelow_valuesWeightLE (l) : (x l).IsIsobaricBelow (valuesWeightLE n x) n 1 :=
  fun j hj ↦ ⟨_, X_mem_weightLE (σ := WittIndex _ n) ⟨l, j, hj⟩, WittJet.eval_X ..⟩
theorem valuesWeightLE_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {c : M} (hc : 0 ≤ c)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) : valuesWeightLE n x k ≤ 𝒜 (k • c) :=
  Submodule.map_le_iff_le_comap.2 fun _ ↦ eval_mem_nsmul_of_mem_totalWeightLE mono hc hx
theorem pow_mul_mem_of_mem_valuesWeightLE {𝒜 : ℝ → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜]
    {s : S} {c} (hs : s ∈ 𝒜 c) (hx : ∀ l, (.teichmuller p s * x l).IsIsobaricBelow 𝒜 n c)
    (hG : G ∈ valuesWeightLE n x k) : s ^ k * G ∈ 𝒜 (k * c) := by
  let ℬ (i : ℕ) := (𝒜 (i * c)).comap (LinearMap.mulLeft (AlgebraicClosure (ZMod p)) (s ^ i))
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := by simp [ℬ, SetLike.one_mem_graded]
      mul_mem _ _ _ _ ha hb := by
        simpa [ℬ, pow_add, add_mul, mul_assoc, mul_left_comm] using
          SetLike.mul_mem_graded (A := 𝒜) ha hb }
  have mono : Monotone ℬ := monotone_nat_of_le_succ fun i a ha ↦ by
    simpa [ℬ, pow_succ', add_mul, add_comm, mul_assoc] using SetLike.mul_mem_graded hs ha
  have isobaric (l) : (x l).IsIsobaricBelow ℬ n 1 := fun j hj ↦ by
    simpa [ℬ, WittVector.coeff_teichmuller_mul] using hx l j hj
  simpa [ℬ] using valuesWeightLE_le mono zero_le_one isobaric hG
theorem valuesDegreeLE_mono (hk : k ≤ k') : valuesDegreeLE n k x ≤ valuesDegreeLE n k' x :=
  valuesWeightLE_mono (by gcongr)
theorem valuesWeightLE_comp_le (f : η' → η) :
    valuesWeightLE n (x ∘ f) k ≤ valuesWeightLE n x k := by
  simpa using! valuesWeightLE_le valuesWeightLE_mono zero_le_one
    fun l ↦ isIsobaricBelow_valuesWeightLE n x (f l)
theorem one_mem_valuesDegreeLE : 1 ∈ valuesDegreeLE n k x :=
  valuesWeightLE_mono bot_le (SetLike.one_mem_graded _)
theorem mul_mem_valuesDegreeLE {G' : S} (hG : G ∈ valuesDegreeLE n k x)
    (hG' : G' ∈ valuesDegreeLE n k' x) : G * G' ∈ valuesDegreeLE n (k + k') x := by
  simpa only [← add_mul] using SetLike.mul_mem_graded (A := valuesWeightLE n x) hG hG'
theorem ghostComponent_mem_valuesDegreeLE [CharP S p] (hn : 0 < n) (l) :
    WittVector.ghostComponent (n - 1) (x l) ∈ valuesDegreeLE n 1 x := by
  simpa [valuesDegreeLE] using (isIsobaricBelow_valuesWeightLE n x l).ghostComponent_mem hn (n - 1)
instance (v : Valuation S ℝ≥0) : v.IsTrivialOn (AlgebraicClosure (ZMod p)) where
  eq_one a ha := by_contra fun ne ↦
    (v.comap (algebraMap (AlgebraicClosure (ZMod p)) S)).transcendental_of_ne_one (ZMod p) a ha ne
      (Algebra.IsAlgebraic.isAlgebraic a)
variable (n) in
structure BoundedValuation (x : η → WittVector p S) where
  v : Valuation S ℝ≥0
  bound : ℝ≥0
  le : ∀ l, v.WittSizeLE (AlgebraicClosure (ZMod p)) n bound (x l)
namespace BoundedValuation
variable (V : BoundedValuation n x)
abbrev decayGE (k : ℕ) : Submodule (AlgebraicClosure (ZMod p)) S := V.v.ball (AlgebraicClosure (ZMod p)) (-(k * V.bound) * p ^ (n - 1))
theorem mem_ball {w : ℕ} (hG : G ∈ valuesWeightLE n x w) :
    G ∈ V.v.ball (AlgebraicClosure (ZMod p)) (w * V.bound) := by
  simpa using valuesWeightLE_le ball_mono V.bound.coe_nonneg V.le hG
end BoundedValuation
end WittVanishing
end
end

section
namespace Ideal
theorem sup_pow_add_le_pow_sup_pow_succ {R : Type*} [CommSemiring R] {I J : Ideal R} {i m : ℕ} :
    (I ⊔ J) ^ (i + m) ≤ I ^ i ⊔ J ^ (m + 1) := by
  rw [← add_eq_sup, add_pow, sum_eq_sup]
  refine Finset.sup_le fun j _ ↦ mul_le_left.trans ?_
  obtain le | lt := le_or_gt i j
  · exact mul_le_left.trans ((pow_le_pow_right le).trans le_sup_left)
  · exact mul_le_right.trans ((pow_le_pow_right (by omega)).trans le_sup_right)
theorem comap_pow_le_map_sup_ker_pow {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ε : B →ₐ[A] A) (I : Ideal A) (i m : ℕ) :
    I.comap ε ^ (i + m) ≤ (I ^ i).map (algebraMap A B) ⊔ RingHom.ker ε ^ (m + 1) := by
  have le : I.comap ε ≤ I.map (algebraMap A B) ⊔ RingHom.ker ε := fun b hb ↦
    Submodule.mem_sup.2 ⟨_, mem_map_of_mem _ hb, b - algebraMap A B (ε b), by simp, by simp⟩
  grw [le, sup_pow_add_le_pow_sup_pow_succ, Ideal.map_pow]
end Ideal
open Ideal in
theorem Subring.mem_of_forall_exists_mul_mem {A B : Type*} [CommRing A] [CommRing B]
    {ε : B →+* A} {S : Subring B} (onto : Function.Surjective (ε.comp S.subtype)) {n : ℕ}
    (ker_le : ∀ c ∈ RingHom.ker ε ^ n, c ∈ S) {b : B}
    (locally : ∀ 𝔭 : Ideal A, 𝔭.IsMaximal → ∃ s ∈ S, ε s ∉ 𝔭 ∧ s * b ∈ S) : b ∈ S := by
  let 𝔠 : Ideal S := (1 : Submodule S B).colon {b}
  have mem_iff (s : S) : s ∈ 𝔠 ↔ s * b ∈ S := by
    simp [𝔠, Submodule.mem_one, Subring.smul_def, Algebra.algebraMap_ofSubring]
  by_contra notMem
  obtain ⟨𝔪, maximal, le⟩ := 𝔠.exists_le_maximal (by simpa [eq_top_iff_one, mem_iff])
  have kernel : RingHom.ker (ε.comp S.subtype) ≤ 𝔪 := fun c hc ↦
    maximal.isPrime.mem_of_pow_mem n <| le <| (mem_iff _).2 <|
      ker_le _ (mul_mem_right b _ (pow_mem_pow (x := c.1) hc n))
  obtain ⟨s, hs, off, mem⟩ := locally _ (IsMaximal.map_of_surjective_of_ker_le onto kernel)
  exact off <| mem_map_of_mem _ <| le ((mem_iff ⟨s, hs⟩).2 mem)
end

section
open NumberField Module Finset MvPolynomial Pointwise
noncomputable section
namespace WittVanishing
theorem pow_add_pow_le_pow {Y : ℝ} (hY : 2 ≤ Y) {j k l : ℕ} (lt : max j k < l) :
    Y ^ j + Y ^ k ≤ Y ^ l :=
  have one_le : 1 ≤ Y := by linarith
  calc _ ≤ Y ^ max j k + Y ^ max j k := by gcongr <;> simp
    _ ≤ Y ^ (max j k + 1) := by grw [← mul_two, pow_succ, hY]
    _ ≤ _ := pow_le_pow_right₀ one_le lt
variable {F : Type} [Field F] [NumberField F]
variable (F) in
structure BoundsDegreeDiscr (X : ℝ) : Prop where
  field_le : Real.exp (logDegreeRootDiscr F) ≤ X
namespace BoundsDegreeDiscr
variable {X : ℝ} (h : BoundsDegreeDiscr F X)
include h
theorem mono {Y : ℝ} (le : X ≤ Y) : BoundsDegreeDiscr F Y := ⟨h.field_le.trans le⟩
theorem hundred_mul_le : 100 * finrank ℚ F ≤ X := (hundred_mul_finrank_le_exp F).trans h.field_le
theorem hundred_le : 100 ≤ X := by
  grw [← h.hundred_mul_le, ← Nat.one_le_cast.2 finrank_pos, mul_one]
theorem two_le : 2 ≤ X := by linarith [h.hundred_le]
theorem one_le : 1 ≤ X := by linarith [h.hundred_le]
theorem two_mul_finrank_le : 2 * finrank ℚ F ≤ X := by linarith [h.hundred_mul_le, h.one_le]
theorem finrank_le : finrank ℚ F ≤ X := by linarith [h.two_mul_finrank_le, h.one_le]
theorem add_one_le_pow (j : ℕ) : j + 1 ≤ X ^ j := by
  grw [← h.two_le]
  exact_mod_cast j.lt_two_pow_self
end BoundsDegreeDiscr
variable (F) in
abbrev IntegerVarPolynomial : Type := MvPolynomial (𝓞 F) F
instance : Algebra (𝓞 F) (IntegerVarPolynomial F) := AddMonoidAlgebra.algebra
namespace IntegerVarPolynomial
variable {A : Type} [CommRing A] [Algebra A F] {S S' : Finset (𝓞 F)} {Y Y' : ℝ} {j k k' : ℕ}
  {P Q : IntegerVarPolynomial F} {m : 𝓞 F →₀ ℕ} {x : 𝓞 F}
section
omit [NumberField F]
section
variable {B : Type} [CommRing B] [Algebra (𝓞 F) B]
def value : MvPolynomial (𝓞 F) B →ₐ[B] B := aeval (algebraMap (𝓞 F) B)
@[simp] theorem value_X (x : 𝓞 F) : value (X x : MvPolynomial (𝓞 F) B) = algebraMap _ B x :=
  aeval_X ..
abbrev vanishingIdealAt : Ideal (MvPolynomial (𝓞 F) B) := RingHom.ker value
end
def conjValue (σ τ : F →+* ℂ) : IntegerVarPolynomial F →+* ℂ := eval₂Hom τ fun x => σ x
theorem conjValue_self (σ : F →+* ℂ) (P : IntegerVarPolynomial F) : conjValue σ σ P = σ (value P) :=
  (eval₂_comp σ _ P).symm
theorem smul_def (x : 𝓞 F) (P : IntegerVarPolynomial F) :
    x • P = C (x : F) * P := Algebra.smul_def x P
open Classical in
def exponents (S : Finset (𝓞 F)) (k : ℕ) : Finset (𝓞 F →₀ ℕ) :=
  k • insert 0 (S.image (Finsupp.single · 1))
theorem exponents_induction {p : ℕ → (𝓞 F →₀ ℕ) → Prop} (hm : m ∈ exponents S k) (one : p 0 0)
    (succ : ∀ k m, p k m → p (k + 1) m)
    (mul_X : ∀ k, ∀ m ∈ exponents S k, ∀ x ∈ S, p k m → p (k + 1) (m + .single x 1)) : p k m := by
  classical
  induction k generalizing m with
  | zero => rwa [Finset.mem_zero.1 hm]
  | succ k ih =>
    obtain ⟨m, lower, e, he, rfl⟩ := Finset.mem_add.1 hm
    obtain rfl | ⟨x, hx, rfl⟩ : e = 0 ∨ ∃ x ∈ S, .single x 1 = e := by simpa using he
    · simpa using succ k m (ih lower)
    · exact mul_X k m lower x hx (ih lower)
variable (A) in
def ofDegreeLE (S : Finset (𝓞 F)) (k : ℕ) : Submodule A (IntegerVarPolynomial F) :=
  .span A ((monomial · 1) '' exponents S k)
theorem monomial_mem_ofDegreeLE (hm : m ∈ exponents S k) : monomial m 1 ∈ ofDegreeLE A S k :=
  Submodule.subset_span ⟨m, hm, rfl⟩
theorem mem_ofDegreeLE : P ∈ ofDegreeLE A S k ↔
    P.support ⊆ exponents S k ∧ ∀ m, ∃ z : A, algebraMap A F z = P.coeff m := by
  refine ⟨fun hP => ?_, fun ⟨subset, coeff_mem⟩ => ?_⟩
  ·
    have support : P ∈ restrictSupport F (exponents S k) := by
      rw [restrictSupport_eq_span]
      exact Submodule.span_subset_span A F _ hP
    have coeffs : ofDegreeLE A S k ≤ coeffsIn _ 1 := Submodule.span_le.2 <|
      Set.image_subset_iff.2 fun _ _ => monomial_mem_coeffsIn.2 (Submodule.one_le.1 le_rfl)
    exact ⟨support, fun m => Submodule.mem_one.1 (coeffs hP m)⟩
  · choose z hz using coeff_mem
    rw [P.as_sum]
    refine sum_mem fun m hm => ?_
    rw [← hz, Algebra.algebraMap_eq_smul_one, ← smul_monomial]
    exact Submodule.smul_mem _ (z m) (monomial_mem_ofDegreeLE (subset hm))
theorem ofDegreeLE_mono (hP : P ∈ ofDegreeLE A S k) (hk : k ≤ k' := by omega)
    (hS : S ⊆ S' := by rfl) : P ∈ ofDegreeLE A S' k' := by
  classical
  exact Submodule.span_mono (Set.image_mono <|
    coe_subset.2 (nsmul_subset_nsmul (by gcongr) (mem_insert_self 0 _) hk)) hP
theorem mem_ofDegreeLE_of_tower (B : Type) [CommRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] (hP : P ∈ ofDegreeLE A S k) : P ∈ ofDegreeLE B S k :=
  Submodule.span_subset_span A B _ hP
theorem ofDegreeLE_add : ofDegreeLE A S (j + k) = ofDegreeLE A S j * ofDegreeLE A S k := by
  classical
  simp only [ofDegreeLE, Submodule.span_mul_span, exponents, add_nsmul, Finset.coe_add]
  exact congrArg _ (Set.image_image2_distrib (by simp))
instance : SetLike.GradedMonoid (ofDegreeLE A S) where
  one_mem := monomial_mem_ofDegreeLE Finset.zero_mem_zero
  mul_mem _ _ _ _ hP hQ := ofDegreeLE_add.ge (Submodule.mul_mem_mul hP hQ)
theorem C_mem_ofDegreeLE (z : A) : C (algebraMap A F z) ∈ ofDegreeLE A S k :=
  ofDegreeLE_mono (SetLike.algebraMap_mem_graded _ z)
theorem X_mem_ofDegreeLE (hx : x ∈ S) : X x ∈ ofDegreeLE A S 1 := by
  classical
  exact monomial_mem_ofDegreeLE (by simpa [exponents] using ⟨x, hx, rfl⟩)
theorem map_mem_of_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra A B]
    (φ : IntegerVarPolynomial F →ₐ[A] B) {N : ℕ → Submodule A B} [SetLike.GradedMonoid N]
    (mono : Monotone N) (hφ : ∀ x ∈ S, φ (X x) ∈ N 1) (hP : P ∈ ofDegreeLE A S k) : φ P ∈ N k := by
  suffices ∀ m ∈ exponents S k, φ (monomial m 1) ∈ N k from
    (φ.toLinearMap.map_span_le _ _).2 (Set.forall_mem_image.2 this) (Submodule.mem_map_of_mem hP)
  refine fun m hm => exponents_induction (p := fun k m ↦ φ (monomial m 1) ∈ N k) hm ?one (fun k m => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using SetLike.one_mem_graded N
  case succ => apply mono k.le_succ
  case mul_X => simpa [monomial_add_single] using SetLike.mul_mem_graded ih (hφ x hx)
theorem value_mem (hP : P ∈ ofDegreeLE A S k) {R : Subalgebra A F} (hS : ∀ x ∈ S, ↑x ∈ R) :
    value P ∈ R :=
  have : SetLike.GradedMonoid fun _ : ℕ => R.toSubmodule :=
    { one_mem := R.one_mem, mul_mem _ _ _ _ := R.mul_mem }
  map_mem_of_mem_ofDegreeLE (value.restrictScalars A) (N := fun _ => R.toSubmodule) monotone_const
    (by simpa) hP
theorem exists_coe_eq_value [Algebra A (𝓞 F)] [IsScalarTower A (𝓞 F) F]
    (hP : P ∈ ofDegreeLE A S k) : ∃ x : 𝓞 F, x = value P :=
  value_mem hP (R := (IsScalarTower.toAlgHom A (𝓞 F) F).range) (by simp)
end
instance : Module.Finite ℚ (ofDegreeLE ℚ S k) := .span_of_finite _ (Set.toFinite _)
theorem finrank_ofDegreeLE_le : finrank ℚ (ofDegreeLE ℚ S k) ≤ (#S + 1) ^ k := by
  classical
  grw [ofDegreeLE, ← coe_image, ← Set.finrank, finrank_span_finset_le_card, card_image_le,
    exponents, card_nsmul_le, card_insert_le, card_image_le]
def houseNorm : RingSeminorm (IntegerVarPolynomial F) :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant F fun x : 𝓞 F ↦ ‖(x : F)‖₊
theorem houseNorm_sum_le {α : Type*} (s : Finset α) (f : α → IntegerVarPolynomial F) :
    houseNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, houseNorm (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons, sum_cons]
    exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
theorem houseNorm_apply (P : IntegerVarPolynomial F) :
    houseNorm P = ∑ m ∈ P.support, house (P.coeff m) * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_apply ..
theorem houseNorm_monomial (m : 𝓞 F →₀ ℕ) (z : F) :
    houseNorm (monomial m z) = house z * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_monomial ..
theorem houseNorm_C (z : F) : houseNorm (C z) = house z := by
  simpa using houseNorm_monomial 0 z
theorem houseNorm_smul_le (z : A) (P : IntegerVarPolynomial F) :
    houseNorm (z • P) ≤ house (algebraMap A F z) * houseNorm P := by
  grw [Algebra.smul_def, map_mul_le_mul, MvPolynomial.algebraMap_apply, houseNorm_C]
theorem norm_conjValue_le (σ τ : F →+* ℂ) (P : IntegerVarPolynomial F) :
    ‖conjValue σ τ P‖ ≤ houseNorm P := by
  rw [conjValue, coe_eval₂Hom, eval₂_eq, houseNorm_apply]
  refine norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le (norm_embedding_le_house ..) ?_
  simp only [norm_prod, norm_pow, Finsupp.prod]
  gcongr
  exact norm_embedding_le_house ..
variable (A) in
structure IsShort (S : Finset (𝓞 F)) (Y : ℝ) (k : ℕ) (P : IntegerVarPolynomial F) : Prop where
  mem : P ∈ ofDegreeLE A S k
  norm_le : houseNorm P ≤ Y ^ k
theorem isShort_C {z : A} (hz : house (algebraMap A F z) ≤ Y ^ k) :
    IsShort A S Y k (C (algebraMap A F z)) :=
  ⟨C_mem_ofDegreeLE z, (houseNorm_C _).trans_le hz⟩
theorem isShort_one : IsShort A S Y 0 1 := by
  simpa using isShort_C (F := F) (z := (1 : A)) (k := 0) (by simp [house])
theorem isShort_X (hx : x ∈ S) (house_le : house (x : F) ≤ Y) : IsShort A S Y 1 (X x) :=
  ⟨X_mem_ofDegreeLE hx, by simpa [X, houseNorm_monomial, house] using house_le⟩
namespace IsShort
theorem mono (h : IsShort A S Y k P) (hY : 1 ≤ Y) (hk : k ≤ k' := by omega) (hS : S ⊆ S' := by rfl)
    (le : Y ≤ Y' := by rfl) : IsShort A S' Y' k' P :=
  ⟨ofDegreeLE_mono h.mem hk hS, by grw [h.norm_le, pow_le_pow_right₀ hY hk, le]⟩
theorem pow_nonneg (h : IsShort A S Y k P) : 0 ≤ Y ^ k := (apply_nonneg ..).trans h.norm_le
theorem mul (h : IsShort A S Y k P) (h' : IsShort A S Y k' Q) : IsShort A S Y (k + k') (P * Q) :=
  have := h.pow_nonneg
  ⟨SetLike.mul_mem_graded h.mem h'.mem, by grw [map_mul_le_mul, h.norm_le, h'.norm_le, pow_add]⟩
theorem smul (h : IsShort A S Y k P) {z : A} (hz : house (algebraMap A F z) ≤ Y ^ j) :
    IsShort A S Y (j + k) (z • P) := by
  simpa [Algebra.smul_def] using (isShort_C hz).mul h
theorem sum {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F} (hY : 1 ≤ Y)
    (card_le : #I ≤ Y ^ j)
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) : IsShort A S Y (j + k) (∑ i ∈ I, p i) where
  mem := ofDegreeLE_mono (sum_mem fun i hi => (h i hi).mem)
  norm_le := by
    grw [houseNorm_sum_le, sum_le_card_nsmul _ _ _ fun i hi => (h i hi).norm_le, nsmul_eq_mul,
      card_le, pow_add]
theorem sub (hY : 2 ≤ Y) (h : IsShort A S Y j P) (h' : IsShort A S Y k Q)
    (lt : max j k < k' := by omega) : IsShort A S Y k' (P - Q) :=
  ⟨sub_mem (ofDegreeLE_mono h.mem) (ofDegreeLE_mono h'.mem),
    by grw [map_sub_le_add, h.norm_le, h'.norm_le, pow_add_pow_le_pow hY lt]⟩
theorem prod {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F}
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) :
    IsShort A S Y (#I * k) (∏ i ∈ I, p i) := by
  induction I using Finset.cons_induction with
  | empty => simpa using isShort_one
  | cons i I hi ih =>
    rw [forall_mem_cons] at h
    simpa [add_mul, add_comm] using h.1.mul (ih h.2)
theorem pow (h : IsShort A S Y k P) (j : ℕ) : IsShort A S Y (j * k) (P ^ j) := by
  simpa using prod (I := range j) fun _ _ => h
theorem house_value_le (h : IsShort A S Y k P) : house (value P) ≤ Y ^ k :=
  house_le_iff_forall_embedding.2 fun σ => by grw [← conjValue_self, norm_conjValue_le, h.norm_le]
end IsShort
theorem isShort_map_monomial (hY : 1 ≤ Y) {φ : IntegerVarPolynomial F →ₐ[F] IntegerVarPolynomial F}
    (hφ : ∀ x ∈ S, IsShort A S Y j (φ (X x))) (hm : m ∈ exponents S k) :
    IsShort A S Y (k * j) (φ (monomial m 1)) := by
  refine exponents_induction (p := fun k m ↦ IsShort A S Y (k * j) (φ (monomial m 1))) hm ?one (fun k m ih => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using isShort_one
  case succ => exact ih.mono hY (by grind)
  case mul_X => simpa [monomial_add_single, add_one_mul] using ih.mul (hφ x hx)
theorem isShort_monomial (hY : 1 ≤ Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y) (hm : m ∈ exponents S k) :
    IsShort A S Y k (monomial m 1) := by
  simpa using isShort_map_monomial hY (φ := .id F _) (fun x hx => isShort_X hx (hS x hx)) hm
theorem isShort_sum_zsmul (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F}
    (hp : ∀ i, IsShort A S Y k (p i)) {c : _ → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ Y ^ j) :
    IsShort A S Y (1 + (j + k)) (∑ i, c i • p i) :=
  .sum h.one_le (by simpa using h.two_mul_finrank_le) fun i _ =>
    Int.cast_smul_eq_zsmul A (c i) (p i) ▸ (hp i).smul (by simpa using hc i)
theorem exists_value_sum_zsmul_eq_zero (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F} (hp : ∀ i, IsShort ℤ S Y k (p i)) :
    ∃ c : _ → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ Y ^ (k + 3)) ∧ value (∑ i, c i • p i) = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  choose a ha using fun i => exists_coe_eq_value (hp i).mem
  let A (j i) := Algebra.trace ℤ (𝓞 F) (a i * ⟨b j, (hb j).1⟩)
  have cast_A (j i) : A j i = Algebra.trace ℚ F (value (p i) * b j) :=
    ha i ▸ Algebra.coe_trace_int _
  have one_le := h.one_le
  have A_le (j i) : |(A j i : ℝ)| ≤ Y ^ (k + 2) := by
    have nonneg := house_nonneg (b j)
    grw [← Rat.cast_intCast, cast_A, abs_trace_le_finrank_mul_house, house_mul_le,
      (hp i).house_value_le, (hb j).2, h.field_le, h.finrank_le, ← pow_succ, ← pow_succ']
  have := Fin.pos_iff_nonempty.1 (mul_pos two_pos (finrank_pos (R := ℚ) (M := F)))
  obtain ⟨c, ne, zero, c_le⟩ := Int.exists_dotProduct_eq_zero_norm_le (by simp) (one_le_pow₀ one_le)
    fun j => (pi_norm_le_iff_of_nonempty (A j)).2 (A_le j)
  refine ⟨c, ne, fun i => (norm_le_pi_norm c i).trans ?_, b.traceDual.ext_elem fun j => ?_⟩
  · grw [c_le, pow_succ' Y (k + 2), ← h.two_mul_finrank_le]
    simp
  · simpa [dotProduct, cast_A, mul_comm, -zsmul_eq_mul, zsmul_eq_mul (_ : ℚ)] using
      congr(($(zero j) : ℚ))
end IntegerVarPolynomial
end WittVanishing
end
end

section
namespace MvPolynomial
variable {σ R S : Type*} [CommRing R] [CommRing S] {P : MvPolynomial σ R} {x : σ → R} {t : ℕ}
noncomputable def taylor (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  .ofAlgHom (aeval fun i ↦ X i + C (x i)) (aeval fun i ↦ X i - C (x i))
    (algHom_ext (by simp)) (algHom_ext (by simp))
@[simp] theorem taylor_X (i) : taylor x (X i) = X i + C (x i) := aeval_X ..
@[simp] theorem taylor_symm_X (i) : (taylor x).symm (X i) = X i - C (x i) := aeval_X ..
@[simp] theorem taylor_C (r) : taylor x (C r) = C r := (taylor x).commutes r
theorem constantCoeff_taylor : constantCoeff (taylor x P) = eval x P := by
  induction P using induction_on <;> simp_all
theorem mem_ker_eval_pow_iff :
    P ∈ RingHom.ker (eval x) ^ t ↔ ∀ α, α.degree < t → (taylor x P).coeff α = 0 := by
  have eq : (idealOfVars σ R).comap (taylor x).toRingEquiv = RingHom.ker (eval x) := by
    ext P
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, ← constantCoeff_taylor, constantCoeff_eq]
  rw [← mem_pow_idealOfVars_iff', ← eq, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
  rfl
theorem map_mem_ker_eval_pow_iff {f : R →+* S} (hf : Function.Injective f) :
    map f P ∈ RingHom.ker (eval (f ∘ x)) ^ t ↔ P ∈ RingHom.ker (eval x) ^ t := by
  have commutes : taylor (f ∘ x) (map f P) = map f (taylor x P) := by
    induction P using induction_on <;> simp_all
  simp only [mem_ker_eval_pow_iff, commutes, coeff_map, map_eq_zero_iff f hf]
variable (t x P) in
def Interpolates (y : R) : Prop := P - C y ∈ RingHom.ker (eval x) ^ t
theorem Interpolates.mono {y s} (h : Interpolates P x t y) (le : s ≤ t) : Interpolates P x s y :=
  Ideal.pow_le_pow_right le h
theorem Interpolates.comp {y} (h : Interpolates P x t y) {τ : Type*} {z : τ → R}
    {φ : σ → MvPolynomial τ R} (value_eq : ∀ i, eval z (φ i) = x i) :
    Interpolates (aeval φ P) z t y := by
  have comp_eq : (aeval z).comp (aeval φ) = aeval (R := R) x := algHom_ext (by simpa)
  have comap_eq : (RingHom.ker (eval z)).comap (aeval φ) = RingHom.ker (eval x) :=
    congr(RingHom.ker $comp_eq)
  rw [Interpolates, ← comap_eq] at h
  simpa [Interpolates] using Ideal.le_comap_pow _ t h
end MvPolynomial
namespace MvPowerSeries
variable {σ A : Type*} [CommRing A] (y : σ → A)
end MvPowerSeries
end

section
open NumberField Module Finset MvPolynomial
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace WittVanishing.IntegerVarPolynomial
variable {A : Type} [CommRing A] [Algebra A F] {S : Finset (𝓞 F)} {Y : ℝ} {j k n : ℕ}
  {P E : IntegerVarPolynomial F} (L : F →+ F)
omit [NumberField F] in
theorem map_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra B F] (hP : P ∈ ofDegreeLE A S k)
    (mem : ∀ z : A, ∃ c, algebraMap B F c = L (algebraMap A F z)) :
    AddMonoidAlgebra.map L P ∈ ofDegreeLE B S k :=
  have ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  mem_ofDegreeLE.2 ⟨(Finsupp.support_mapRange (hf := L.map_zero)).trans subset,
    fun m => (coeffs m).elim fun z hz => by simpa [← hz] using mem z⟩
theorem houseNorm_map_le {c : ℝ} (le : ∀ z, house (L z) ≤ c * house z)
    (P : IntegerVarPolynomial F) : houseNorm (AddMonoidAlgebra.map L P) ≤ c * houseNorm P := by
  have terms : AddMonoidAlgebra.map L P = ∑ m ∈ P.support, monomial m (L (P.coeff m)) := by
    classical
    ext
    simp +contextual [coeff_monomial, coeff_sum]
  grw [terms, houseNorm_sum_le, houseNorm_apply P, mul_sum]
  simp only [houseNorm_monomial, ← mul_assoc, Finsupp.prod]
  gcongr
  · exact prod_nonneg fun x _ => pow_nonneg (house_nonneg _) _
  · apply le
def trace : IntegerVarPolynomial F →ₗ[ℚ] IntegerVarPolynomial F := AddMonoidHom.toRatLinearMap <|
  .mk' (AddMonoidAlgebra.map (Algebra.linearMap ℚ F ∘ₗ Algebra.trace ℚ F).toAddMonoidHom)
    (AddMonoidAlgebra.map_add _)
@[simp] theorem coeff_trace (P : IntegerVarPolynomial F) (m) :
    (trace P).coeff m = Algebra.trace ℚ F (P.coeff m) := rfl
theorem trace_mem (hP : P ∈ ofDegreeLE A S k) : trace P ∈ ofDegreeLE ℚ S k :=
  map_mem_ofDegreeLE _ hP fun _ => ⟨_, rfl⟩
theorem trace_mem_ofDegreeLE_int (hP : P ∈ ofDegreeLE (𝓞 F) S k) : trace P ∈ ofDegreeLE ℤ S k :=
  map_mem_ofDegreeLE _ hP fun z => ⟨Algebra.trace ℤ _ z, by simp [← Algebra.coe_trace_int]⟩
theorem houseNorm_trace_le (P : IntegerVarPolynomial F) :
    houseNorm (trace P) ≤ finrank ℚ F * houseNorm P :=
  houseNorm_map_le _ (fun z => house_le_iff_forall_embedding.2 fun _ => by
    simpa using abs_trace_le_finrank_mul_house z) P
theorem IsShort.trace (h : IsShort (𝓞 F) S Y k P) (large : BoundsDegreeDiscr F Y) :
    IsShort ℤ S Y (k + 1) (trace P) :=
  have := large.one_le
  ⟨ofDegreeLE_mono (trace_mem_ofDegreeLE_int h.mem),
    by grw [houseNorm_trace_le, large.finrank_le, h.norm_le, pow_succ']⟩
theorem trace_mul (hP : P ∈ ofDegreeLE ℚ S k) (Q : IntegerVarPolynomial F) :
    trace (P * Q) = P * trace Q := by
  classical
  choose q hq using (mem_ofDegreeLE.1 hP).2
  ext m
  simp [coeff_mul, ← hq, ← Rat.smul_def]
def SeparatesConjugates (E : IntegerVarPolynomial F) : Prop :=
  Pairwise fun σ τ => conjValue σ τ E = 0
theorem SeparatesConjugates.trace_sub_mem_of_pow_dvd (h : SeparatesConjugates E)
    (dvd : E ^ n ∣ P) : trace P - P ∈ vanishingIdealAt ^ n := by
  classical
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have others : map σ (trace P - P) = ∑ τ ∈ univ.erase σ, map τ P := by
    ext
    simp [coeff_map, coeff_sum, ratCast_trace_eq_sum]
  refine (map_mem_ker_eval_pow_iff σ.injective).1 ?_
  rw [others]
  refine sum_mem fun τ hτ => Ideal.mem_of_dvd _ (map_dvd (map τ) dvd) ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow ((eval_map ..).trans (h (ne_of_mem_erase hτ).symm)) n
theorem SeparatesConjugates.value_trace_smul_pow (h : SeparatesConjugates E) (hn : 0 < n)
    (q : 𝓞 F) : value (trace (q • E ^ n)) = value (E ^ n) * q := by
  simpa [smul_def, sub_eq_zero, mul_comm] using
    Ideal.pow_le_self hn.ne' (h.trace_sub_mem_of_pow_dvd (dvd_smul_of_dvd q dvd_rfl))
theorem SeparatesConjugates.trace_hermite_interpolation (h : SeparatesConjugates E)
    (value_eq : value E = 1) {i : ℕ} (hP : P ∈ vanishingIdealAt ^ i) (hn : n = i + j) :
    trace (P * (1 - (1 - E ^ n) ^ j)) - P ∈ vanishingIdealAt ^ n := by
  set R := P * (1 - (1 - E ^ n) ^ j)
  have factor : E ^ n ∣ R := by
    simpa using (one_sub_dvd_one_sub_pow (1 - E ^ n) j).mul_left P
  have trace_error : trace R - R ∈ vanishingIdealAt ^ n := h.trace_sub_mem_of_pow_dvd factor
  have zero : 1 - E ^ n ∈ vanishingIdealAt := by simp [value_eq]
  have product_error : P - R ∈ vanishingIdealAt ^ n := by
    simpa [R, mul_sub, hn, pow_add] using Ideal.mul_mem_mul hP (Ideal.pow_mem_pow zero j)
  simpa using sub_mem trace_error product_error
open Classical in
theorem separatesConjugates_of_eq_ite (unit : ∀ σ τ, conjValue σ τ E = if σ = τ then 1 else 0) :
    SeparatesConjugates E ∧ value E = 1 := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  exact ⟨fun σ τ ne => by simp [unit, ne], σ.injective (by simp [← conjValue_self, unit])⟩
variable (F) in
theorem exists_separatesConjugates_mem_coeffsIn_inverseDifferent :
    ∃ E ∈ coeffsIn (𝓞 F) (inverseDifferent ℚ F), SeparatesConjugates E ∧ value E = 1 := by
  classical
  obtain ⟨β, mem, dual⟩ := exists_mem_inverseDifferent_sum_mul_eq_ite F ℂ
  let E : IntegerVarPolynomial F := ∑ i, C (β i) * X (RingOfIntegers.basis F i)
  have diagonal (σ τ : F →+* ℂ) : conjValue σ τ E = if σ = τ then 1 else 0 := by
    simpa [E, conjValue, mul_comm] using dual σ τ
  exact ⟨E, sum_mem fun i _ => by simp [mem], separatesConjugates_of_eq_ite diagonal⟩
end WittVanishing.IntegerVarPolynomial
end
end

section
open NumberField MvPolynomial IsDedekindDomain
noncomputable section
namespace WittVanishing
open IntegerVarPolynomial
variable {F : Type} [Field F] {S : Finset (𝓞 F)} {k m n : ℕ} {x : 𝓞 F}
  {P : MvPolynomial (𝓞 F) (𝓞 F)}
variable (F n) in
def intCoeffsToOrder : Subring (MvPolynomial (𝓞 F) (𝓞 F)) :=
  ((Ideal.Quotient.mk (vanishingIdealAt ^ n)).comp (map (algebraMap ℤ F))).range.comap
    ((Ideal.Quotient.mk _).comp (map (algebraMap _ F)))
theorem mem_intCoeffsToOrder : P ∈ intCoeffsToOrder F n ↔
    ∃ c, map (algebraMap ℤ F) c - map (algebraMap _ F) P ∈ vanishingIdealAt ^ n := by
  simp [intCoeffsToOrder, Ideal.Quotient.eq]
theorem X_mem_intCoeffsToOrder : X x ∈ intCoeffsToOrder F n := mem_intCoeffsToOrder.2 ⟨X x, by simp⟩
def IsCriticalValue (n : ℕ) (x : 𝓞 F) : Prop := C x ∈ intCoeffsToOrder F n
section
variable (presented : ∀ a : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ S k, value c = a)
include presented
theorem ofDegreeLE_add_le_sup_pow (n : ℕ) : ofDegreeLE ℤ S (2 * n * k + k) ≤
    ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) * k + k = 2 * k + (2 * n * k + k) by ring, ofDegreeLE_add]
    refine Submodule.mul_le.2 fun u hu v hv => ?_
    obtain ⟨a, ha⟩ := exists_coe_eq_value hu
    obtain ⟨u', hu', value_eq⟩ := presented a
    obtain ⟨v', hv', w, hw, eq⟩ := Submodule.mem_sup.1 (ih hv)
    have difference : u - u' ∈ ofDegreeLE ℤ S (2 * k) :=
      sub_mem hu (ofDegreeLE_mono hu')
    have low : u' * v + (u - u') * v' ∈ ofDegreeLE ℤ S (2 * (n + 1) * k) :=
      add_mem (ofDegreeLE_mono (SetLike.mul_mem_graded hu' hv) (by linarith))
        (ofDegreeLE_mono (SetLike.mul_mem_graded difference hv') (by linarith))
    have high : w * (u - u') ∈ vanishingIdealAt ^ (n + 1) :=
      Ideal.mul_mem_mul hw (by simp [value_eq, ha])
    exact Submodule.mem_sup.2 ⟨_, low, _, high, by linear_combination (u - u') * eq⟩
theorem IsCriticalValue.exists_mem_ofDegreeLE (hx : IsCriticalValue n x) :
    ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x := by
  have lower := ofDegreeLE_add_le_sup_pow presented n
  choose T hT value_T using presented
  obtain ⟨c, hc⟩ := mem_intCoeffsToOrder.1 hx
  have interpolates : (map (algebraMap ℤ F) c).Interpolates (↑) n x := by simpa using! hc
  have near : (aeval T c).Interpolates (↑) n x :=
    aeval_map_algebraMap F T c ▸ interpolates.comp value_T
  have reduced (P : MvPolynomial (𝓞 F) ℤ) :
      aeval T P ∈ ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
    induction P using MvPolynomial.induction_on with
    | C z => exact Submodule.mem_sup_left (aeval_C T z ▸ C_mem_ofDegreeLE z)
    | add P P' hP hP' => simpa using add_mem hP hP'
    | mul_X P b hP =>
      obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 hP
      rw [map_mul, aeval_X, ← eq, add_mul]
      exact add_mem (lower (SetLike.mul_mem_graded hu (hT b)))
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hw))
  obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 (reduced c)
  exact ⟨u, hu, by simpa [Interpolates, ← eq, sub_right_comm] using! sub_mem near hw⟩
end
theorem map_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    map (algebraMap _ F) P ∈ vanishingIdealAt ^ n :=
  (map_mem_ker_eval_pow_iff (x := id) RingOfIntegers.coe_injective).2 hP
theorem C_mem_comap_pow {I : Ideal (𝓞 F)} (hx : x ∈ I ^ n) :
    C x ∈ I.comap (value (F := F)) ^ n :=
  Ideal.le_comap_pow C n (Ideal.pow_right_mono (fun a => by simp) n hx)
theorem mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    P ∈ intCoeffsToOrder F n :=
  mem_intCoeffsToOrder.2 ⟨0, by simpa using map_mem_vanishingIdealAt_pow hP⟩
variable [NumberField F]
theorem mem_intCoeffsToOrder_of_mem_map_different_pow_sup {i : ℕ} (hi : (m + 1) * m ≤ i + 1)
    (hP : P ∈ (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i).map C ⊔ vanishingIdealAt ^ (m + 1))
    (zero : value P = 0) : P ∈ intCoeffsToOrder F (m + 1) := by
  obtain ⟨P, coeff_mem, ν, hν, rfl⟩ := Submodule.mem_sup.1 hP
  refine add_mem ?_ (mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow hν)
  replace zero : value P = 0 := by simpa using sub_mem zero (Ideal.pow_le_self m.succ_ne_zero hν)
  obtain ⟨E, E_mem, hE, value_eq⟩ := exists_separatesConjugates_mem_coeffsIn_inverseDifferent F
  set I := inverseDifferent ℚ F
  let Q := map (algebraMap _ F) P
  let R := 1 - (1 - E ^ (m + 1)) ^ m
  have near : trace (Q * R) - Q ∈ vanishingIdealAt ^ (m + 1) :=
    hE.trace_hermite_interpolation value_eq (map_mem_vanishingIdealAt_pow (by simpa)) (add_comm m 1)
  let M := coeffsIn (𝓞 F) I
  have one_le : 1 ≤ M := by simpa [M] using Submodule.one_le_traceDual_one
  have one_mem (j : ℕ) : 1 ∈ M ^ j := Submodule.one_le.1 (one_le_pow_of_one_le' one_le j)
  have power : (1 - E ^ (m + 1)) ^ m ∈ M ^ ((m + 1) * m) :=
    pow_mul M .. ▸ Submodule.pow_mem_pow _ (sub_mem (one_mem _) (M.pow_mem_pow E_mem _)) m
  have R_mem : R ∈ M ^ (i + 1) := pow_le_pow_right' one_le hi (sub_mem (one_mem _) power)
  have Q_mem : Q ∈ coeffsIn (𝓞 F) ((1 / I) ^ i) := fun a => by
    rw [coeff_map, ← coeSubmodule_differentIdeal (𝓞 ℚ) ℚ]
    exact (Submodule.map_pow _ (Algebra.ofId _ F) _).le
      (Submodule.mem_map_of_mem (mem_map_C_iff.1 coeff_mem a))
  have cleared : (1 / I) ^ i * I ^ (i + 1) ≤ I := by
    grw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (1 / I), Submodule.mul_one_div_le_one, one_pow,
      one_mul]
  have product : Q * R ∈ coeffsIn (𝓞 F) ((1 / I) ^ i * I ^ (i + 1)) :=
    (coeffsIn_mul ..).ge (Submodule.mul_mem_mul Q_mem (le_coeffsIn_pow R_mem))
  obtain ⟨c, hc⟩ : trace (Q * R) ∈ Set.range (map (algebraMap ℤ F)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => by
      obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hz
      exact (mem_inverseDifferent.1 (cleared (product a)) 1).imp fun c hc => by simp_all
  exact mem_intCoeffsToOrder.2 ⟨c, by rwa [hc]⟩
variable (n) in
def criticalValueExponent (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.differentExponent ℚ = 0 then 0 else v.differentExponent ℚ * (n * (n - 1) - 1) + (n - 1)
theorem criticalValueExponent_le (v : HeightOneSpectrum (𝓞 F)) :
    criticalValueExponent n v ≤ n ^ 2 * v.differentExponent ℚ := by
  rw [criticalValueExponent]
  set δ := v.differentExponent ℚ
  split_ifs with unramified
  · simp
  have le_mul : n ≤ δ * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero unramified)
  calc δ * (n * (n - 1) - 1) + (n - 1)
    _ ≤ δ * (n * (n - 1)) + δ * n := by gcongr <;> omega
    _ = n ^ 2 * δ := by cases n <;> grind
theorem exists_mul_mem_intCoeffsToOrder (v : HeightOneSpectrum (𝓞 F))
    (hP : P ∈ v.asIdeal.comap value ^ criticalValueExponent (m + 1) v)
    (zero : value P = 0) : ∃ s ∈ intCoeffsToOrder F (m + 1),
      value s ∉ v.asIdeal ∧ s * P ∈ intCoeffsToOrder F (m + 1) := by
  set δ := v.differentExponent ℚ
  obtain ⟨J, split, not_dvd⟩ : ∃ J, differentIdeal (𝓞 ℚ) (𝓞 F) = v.asIdeal ^ δ * J ∧
      ¬ v.asIdeal ∣ J :=
    (FiniteMultiplicity.of_prime_left v.prime differentIdeal_ne_bot).exists_eq_pow_mul_and_not_dvd
  obtain ⟨z, hz, notMem⟩ := Set.not_subset.mp (mt Ideal.dvd_iff_le.2 not_dvd)
  let i := (m + 1) * m - 1
  refine ⟨X z ^ (i + m), pow_mem X_mem_intCoeffsToOrder _,
    by simpa using mt (v.isPrime.mem_of_pow_mem _) notMem, ?_⟩
  let W (I : Ideal (𝓞 F)) := I.map C ⊔ vanishingIdealAt (F := F) ^ (m + 1)
  have taylor (I : Ideal (𝓞 F)) (j) : I.comap (value (F := F)) ^ (j + m) ≤ W (I ^ j) :=
    Ideal.comap_pow_le_map_sup_ker_pow value I j m
  have s_mem : X z ^ (i + m) ∈ W (J ^ i) := taylor J i (Ideal.pow_mem_pow (by simpa) _)
  have P_mem : P ∈ W (v.asIdeal ^ (δ * i)) := by
    by_cases unramified : δ = 0
    · simp [W, unramified, Ideal.map_top]
    · exact taylor _ _ ((if_neg unramified : criticalValueExponent (m + 1) v = _) ▸ hP)
  have product : W (v.asIdeal ^ (δ * i)) * W (J ^ i) ≤ W (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i) := by
    rw [split, mul_pow, ← pow_mul]
    simp only [W, Ideal.map_mul, Ideal.sup_mul, Ideal.mul_sup, sup_assoc]
    gcongr
    simp [Ideal.mul_le_left, Ideal.mul_le_right]
  exact mem_intCoeffsToOrder_of_mem_map_different_pow_sup (by omega)
    (product (Ideal.mul_mem_mul_rev P_mem s_mem)) (by simp [zero])
theorem isCriticalValue_of_locally_intCoeffsToOrder
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ Q ∈ intCoeffsToOrder F n, C x - Q ∈
      v.asIdeal.comap value ^ criticalValueExponent n v) :
    IsCriticalValue n x := by
  obtain _ | m := n
  · simp [IsCriticalValue, mem_intCoeffsToOrder]
  set R := intCoeffsToOrder F (m + 1)
  let π := value.toRingHom.comp R.subtype
  have onto : Function.Surjective π := fun a => ⟨⟨_, X_mem_intCoeffsToOrder⟩, value_X a⟩
  refine Subring.mem_of_forall_exists_mul_mem onto
    (fun _ => mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow) fun 𝔭 maximal => ?_
  let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, maximal.isPrime, NeZero.ne 𝔭⟩
  obtain ⟨Q, hQ, close⟩ := near v
  set e := criticalValueExponent (m + 1) v
  obtain ⟨c, hc, value_eq⟩ : ∃ c ∈ 𝔭.comap π ^ e, π c = value (C x - Q) := by
    rw [← Ideal.mem_map_iff_of_surjective π onto, Ideal.map_pow, 𝔭.map_comap_of_surjective π onto]
    exact Ideal.le_comap_pow _ e close
  have error : C x - Q - c.1 ∈ 𝔭.comap value ^ e :=
    sub_mem close (Ideal.le_comap_pow R.subtype (K := 𝔭.comap value) e hc)
  obtain ⟨s, hs, unit, mem⟩ :=
    exists_mul_mem_intCoeffsToOrder v error (by rw [map_sub, ← value_eq]; simp [π])
  exact ⟨s, hs, unit, by simpa [← mul_add, sub_sub] using add_mem mem (mul_mem hs (add_mem hQ c.2))⟩
theorem isCriticalValue_of_forall_sub_mem
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ y, IsCriticalValue n y ∧
    x - y ∈ v.asIdeal ^ criticalValueExponent n v) :
    IsCriticalValue n x :=
  isCriticalValue_of_locally_intCoeffsToOrder fun v =>
    have ⟨y, hy, close⟩ := near v
    ⟨C y, hy, by simpa using C_mem_comap_pow close⟩
structure FewSmallIntegers (S : Finset (𝓞 F)) (k : ℕ) (Y : ℝ) : Prop where
  card_le : S.card ≤ k
  house_le : ∀ x ∈ S, house (x : F) ≤ Y
namespace FewSmallIntegers
variable {S' : Finset (𝓞 F)} {k' : ℕ} {Y Y' : ℝ} (h : FewSmallIntegers S k Y)
include h
theorem mono (hk : k ≤ k') (hY : Y ≤ Y') : FewSmallIntegers S k' Y' :=
  ⟨h.card_le.trans hk, fun x hx => (h.house_le x hx).trans hY⟩
theorem union [DecidableEq (𝓞 F)] (h' : FewSmallIntegers S' k' Y) :
    FewSmallIntegers (S ∪ S') (k + k') Y :=
  ⟨by grw [Finset.card_union_le, h.card_le, h'.card_le],
    Finset.forall_mem_union.2 ⟨h.house_le, h'.house_le⟩⟩
end FewSmallIntegers
def HasInterpolantIn (S : Finset (𝓞 F)) (n k : ℕ) (x : F) (B : ℝ) : Prop :=
  ∃ c ∈ ofDegreeLE ℤ S k, c.Interpolates (↑) n x ∧ houseNorm c ≤ B
end WittVanishing
end
end

section
open NumberField IsDedekindDomain Function Real
noncomputable section
namespace WittVanishing
variable (F : Type) [Field F] [NumberField F]
structure OrderWithModulus extends Subring (𝓞 F) where
  exponent : HeightOneSpectrum (𝓞 F) → ℕ
  finite : HasFiniteSupport exponent
  mem_of_forall : ∀ z, (∀ v, ∃ y ∈ toSubring, z - y ∈ v.asIdeal ^ exponent v) → z ∈ toSubring
  exists_sub_mem : ∀ β : HeightOneSpectrum (𝓞 F) → 𝓞 F,
    ∃ y ∈ toSubring, ∀ v, exponent v ≠ 0 → y - β v ∈ v.asIdeal
variable {F}
namespace OrderWithModulus
variable (R : OrderWithModulus F)
def modulusSize : Place F → ℝ := Place.divisorSize (R.exponent ·)
theorem modulusSize_nonneg : ∀ v, 0 ≤ R.modulusSize v := Place.divisorSize_nonneg (by simp)
theorem modulusSize_mem : ∀ v, R.modulusSize v ∈ v.valueGroup :=
  Place.divisorSize_mem (R.exponent ·)
theorem hasFiniteSupport_modulusSize : HasFiniteSupport R.modulusSize :=
  Place.hasFiniteSupport_divisorSize (R.finite.subset (by simp))
def minkowskiThreshold : ℝ := logDegreeRootDiscr F + placeAverage R.modulusSize
theorem logDegreeRootDiscr_le_minkowskiThreshold : logDegreeRootDiscr F ≤ R.minkowskiThreshold :=
  le_add_of_nonneg_right (placeAverage_nonneg R.modulusSize_nonneg)
section Radii
variable {r : Place F → ℝ} (finite : r.HasFiniteSupport) (mem : ∀ v, r v ∈ v.valueGroup)
  (volume : R.minkowskiThreshold ≤ placeAverage r)
include finite mem volume
theorem exists_ne_zero_abs_le :
    ∃ c ≠ 0, ∀ v, v.abs c ≤ exp (r v - R.modulusSize v) := by
  have mf := R.hasFiniteSupport_modulusSize
  refine exists_ne_zero_abs_le_exp
    (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_
  rwa [placeAverage_sub, le_sub_iff_add_le]
end Radii
def IsNear (τ : ℝ) (z : F) : Place F → Prop
  | .infinite w => w z ≤ exp τ
  | .finite v =>
    ∃ y ∈ R.toSubring, (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v))
variable {R} {τ : ℝ} {z : F}
theorem IsNear.of_abs_le :
    ∀ {v : Place F}, v.abs z ≤ exp (v.arch * τ - R.modulusSize v) → R.IsNear τ z v
  | .infinite _, le => by simpa [IsNear, modulusSize, Place.divisorSize] using! le
  | .finite _, le => ⟨0, zero_mem _, by simpa using le⟩
variable (R) in
theorem isNear_one : ∀ v, R.IsNear 0 1 v
  | .infinite _ => by simp [IsNear]
  | .finite _ => ⟨1, one_mem _, by simp [exp_nonneg]⟩
theorem IsNear.abs_le : ∀ {v : Place F}, R.IsNear τ z v → v.abs z ≤ exp (v.arch * τ)
  | .infinite _, le => by simpa using! le
  | .finite v, ⟨y, _, close⟩ => by
    grw [← sub_add_cancel z y, Place.isNonarchimedean_abs_finite v _ _, close,
      Place.abs_finite_le_one_of_isIntegral v y.isIntegral_coe, ← R.modulusSize_nonneg]
    simp
theorem abs_le_iff_mem {v : HeightOneSpectrum (𝓞 F)} {y : 𝓞 F} :
    (Place.finite v).abs y ≤ exp (-R.modulusSize (.finite v)) ↔ y ∈ v.asIdeal ^ R.exponent v := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := F),
    ← Place.abs_finite_le_exp_mul_valueGroupStep_iff, Int.cast_neg, neg_mul]
  rfl
theorem exists_mem_logHouseBall_of_forall_isNear (near : ∀ v, R.IsNear τ z v) :
    ∃ y ∈ R.logHouseBall τ, (y : F) = z := by
  obtain ⟨integral, house_le⟩ := isIntegral_and_house_le_iff.2 fun v ↦ (near v).abs_le
  obtain ⟨c, rfl⟩ : ∃ c : 𝓞 F, c = z := ⟨⟨z, integral⟩, rfl⟩
  have mem : c ∈ R.toSubring := R.mem_of_forall c fun v ↦
    (near (.finite v)).imp fun y ↦ .imp_right fun close ↦ abs_le_iff_mem.1 close
  exact ⟨c, ⟨mem, house_le⟩, rfl⟩
variable (R) in
theorem exists_ne_zero_mul_mem :
    ∃ m ≠ (0 : 𝓞 F), house (m : F) ≤ exp R.minkowskiThreshold ∧ ∀ x, m * x ∈ R.toSubring := by
  set φ := R.minkowskiThreshold
  have af := Place.hasFiniteSupport_arch (K := F)
  obtain ⟨c, ne, small⟩ : ∃ c ≠ 0, ∀ v : Place F, v.abs c ≤ exp (v.arch * φ - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp) (placeAverage_arch_mul φ).ge
  obtain ⟨m, ⟨-, size_le⟩, rfl⟩ : ∃ m ∈ R.logHouseBall φ, m = c :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small v)
  have mem (v : HeightOneSpectrum (𝓞 F)) : m ∈ v.asIdeal ^ R.exponent v :=
    abs_le_iff_mem.1 (by simpa using small (.finite v))
  refine ⟨m, by simpa using ne, size_le, fun x ↦ R.mem_of_forall _ fun v ↦ ⟨0, zero_mem _, ?_⟩⟩
  exact sub_mem (Ideal.mul_mem_right x _ (mem v)) (zero_mem _)
variable (F)
def top : OrderWithModulus F :=
  ⟨⊤, 0, hasFiniteSupport_zero, fun _ _ => trivial, fun _ ↦ ⟨0, trivial, by simp⟩⟩
theorem modulusSize_top : (top F).modulusSize = fun _ ↦ 0 := by
  ext (_ | _) <;> simp [modulusSize, top, Place.divisorSize]
variable {F} in
theorem isNear_top {v : Place F} (le : v.abs z ≤ exp (v.arch * τ)) : (top F).IsNear τ z v :=
  .of_abs_le (by simpa [modulusSize_top])
theorem minkowskiThreshold_top : (top F).minkowskiThreshold = logDegreeRootDiscr F := by
  simp [minkowskiThreshold, modulusSize_top]
variable {F} in
theorem hasFiniteSupport_criticalValueExponent (n : ℕ) :
    HasFiniteSupport (criticalValueExponent (F := F) n) :=
  (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).subset
    fun v ↦ by simp +contextual [criticalValueExponent]
open MvPolynomial in
variable {F} in
theorem exists_isCriticalValue_sub_mem (n : ℕ) (β : HeightOneSpectrum (𝓞 F) → 𝓞 F) :
    ∃ y, IsCriticalValue n y ∧ ∀ v, criticalValueExponent n v ≠ 0 → y - β v ∈ v.asIdeal := by
  let e := criticalValueExponent (F := F) n
  let q (v : HeightOneSpectrum (𝓞 F)) := Ideal.absNorm v.asIdeal ^ e v
  obtain ⟨y, near⟩ : ∃ y, ∀ v, y - β v ^ q v ∈ v.asIdeal ^ e v :=
    HeightOneSpectrum.exists_forall_sub_mem_pow (hasFiniteSupport_criticalValueExponent n) _
  refine ⟨y, isCriticalValue_of_locally_intCoeffsToOrder fun v ↦ ?_, fun v ne ↦ ?_⟩
  ·
    let I := v.asIdeal.comap (MvPolynomial.eval id)
    have congruent : C (β v) ≡ X (β v) [SMOD I] := SModEq.sub_mem.2 (by simp [I])
    have powers : C (β v) ^ q v ≡ X (β v) ^ q v [SMOD I ^ (e v + 1)] :=
      congruent.pow_pow_add_one (by simp [I, Ideal.absNorm_mem]) _
    have constant : C (y - β v ^ q v) ∈ I ^ e v := C_mem_comap_pow (near v)
    have close : C y - X (β v) ^ q v ∈ I ^ e v := by
      simpa using add_mem constant (Ideal.pow_le_pow_right (by omega) (SModEq.sub_mem.1 powers))
    exact ⟨_, pow_mem X_mem_intCoeffsToOrder _, close⟩
  · simpa [q] using add_mem (Ideal.pow_le_self ne (near v)) (v.pow_absNorm_pow_sub_mem (β v) (e v))
def criticalValues (n : ℕ) : OrderWithModulus F where
  toSubring := (intCoeffsToOrder F n).comap MvPolynomial.C
  exponent := criticalValueExponent n
  finite := hasFiniteSupport_criticalValueExponent n
  mem_of_forall _ := isCriticalValue_of_forall_sub_mem
  exists_sub_mem := exists_isCriticalValue_sub_mem n
theorem placeAverage_modulusSize_criticalValues_le (n : ℕ) :
    placeAverage (criticalValues F n).modulusSize ≤ n ^ 2 * log (rootDiscr F) := by
  rw [modulusSize, placeAverage_divisorSize, log_rootDiscr_eq_primeAverage,
    ← primeAverage_const_mul]
  have df := HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F
  exact primeAverage_mono (fun v ↦ mod_cast criticalValueExponent_le v)
    ((hasFiniteSupport_criticalValueExponent n).subset (by simp [criticalValues]))
end OrderWithModulus
end WittVanishing
end
end

section
open MvPolynomial WittJet NumberField Size
open WittVector (ghostComponent)
noncomputable section
namespace WittVanishing
structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  (ChartIndex CoordIndex : Type)
  [fintypeChartIndex : Fintype ChartIndex]
  [fintypeCoordIndex : Fintype CoordIndex]
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  coordWeight : CoordIndex → ℝ
  multiplier : ChartIndex → MvPolynomial η A
  γ : ℝ
structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  J : Type
  [fintypeFamilyIndex : Fintype J]
  den : δ → MvPolynomial ι A
  chartFamily : J → ChartFamily A (ι ⊕ δ)
variable {A : Type} [CommRing A] {η ι δ : Type} {F : Type} [Field F] [NumberField F]
  {R : OrderWithModulus F} {n s k Y : ℕ} {H H' g g' : ℝ}
instance (c : ChartFamily A η) : Fintype c.ChartIndex := c.fintypeChartIndex
instance (c : ChartFamily A η) : Fintype c.CoordIndex := c.fintypeCoordIndex
instance (c : Atlas A ι δ) : Fintype c.J := c.fintypeFamilyIndex
namespace ChartFamily
variable (ρ : ChartFamily A η) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  [Algebra (AlgebraicClosure (ZMod p)) S] (σ : A →+* WittVector p (AlgebraicClosure (ZMod p))) (x : η → WittVector p S)
  (v : Valuation S NNReal) (G : S)
variable (n k) in
def ClearsPoles : Prop :=
  ∀ chart : ρ.ChartIndex, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
    (∀ i, v.WittSizeLE (AlgebraicClosure (ZMod p)) n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord chart i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier chart)) * G ∈
        v.ball (AlgebraicClosure (ZMod p)) ((α * ρ.γ + k * r) * p ^ (n - 1))
end ChartFamily
namespace Atlas
variable (𝒜 : Atlas A ι δ)
def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1
variable (n s k) in
structure VanishingChain where
  p : ℕ
  [prime : Fact p.Prime]
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra (AlgebraicClosure (ZMod p)) S]
  σ : A →+* WittVector p (AlgebraicClosure (ZMod p))
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  T : ℕ → Set (BoundedValuation n x)
  π : S →ₐ[(AlgebraicClosure (ZMod p))] (AlgebraicClosure (ZMod p))
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k x,
    (∀ V ∈ T a, (𝒜.chartFamily j).ClearsPoles n k σ x V.v G) →
      (∀ V ∈ T (a + 1), G ∈ V.decayGE k) ∧ (a < s → π G = 0)
instance (c : 𝒜.VanishingChain n s k) : Fact c.p.Prime := c.prime
instance (c : 𝒜.VanishingChain n s k) : CommRing c.S := c.commRing
instance (c : 𝒜.VanishingChain n s k) : Algebra (AlgebraicClosure (ZMod c.p)) c.S := c.algebra
instance (𝒯 : 𝒜.VanishingChain n s k) : CharP 𝒯.S 𝒯.p :=
  charP_of_injective_algebraMap (Function.LeftInverse.injective 𝒯.π.commutes) 𝒯.p
variable {𝒜} in
abbrev VanishingChain.value (𝒯 : 𝒜.VanishingChain n s k) :
    MvPolynomial (ι ⊕ δ) A → WittVector 𝒯.p 𝒯.S :=
  eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x
variable {𝒜} in
def VanishingChain.pullback {ι' δ' : Type} {𝒜' : Atlas A ι' δ'} {k' : ℕ}
    (𝒯 : 𝒜'.VanishingChain n s k') {f : ι → ι'} {g : δ → δ'}
    (den_eq : ∀ j, 𝒜'.den (g j) = rename f (𝒜.den j))
    (cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k 𝒯.x,
      (∀ V ∈ 𝒯.T a, (𝒜.chartFamily j).ClearsPoles n k 𝒯.σ (𝒯.x ∘ Sum.map f g) V.v G) →
        (∀ V ∈ 𝒯.T (a + 1), G ∈ V.decayGE k) ∧ (a < s → 𝒯.π G = 0)) : 𝒜.VanishingChain n s k :=
  { 𝒯 with
    x := 𝒯.x ∘ Sum.map f g
    isPoint j := by simpa [den_eq, eval₂_rename] using! 𝒯.isPoint (g j)
    T a := (𝒯.T a).image fun V ↦ { V with le _ := V.le _ }
    cleared j a G hG := by
      simpa only [Set.forall_mem_image] using cleared j a G (valuesWeightLE_comp_le _ hG) }
open Fintype in
def width [Fintype ι] [Fintype δ] : ℕ :=
  card δ + card ι + card 𝒜.J + 2 +
    ∑ j, card (𝒜.chartFamily j).ChartIndex * (card (𝒜.chartFamily j).CoordIndex + 2)
variable (Y) in
structure SizeLE (C : Set A) : Prop where
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)
variable (R H g) in
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  abs_coordWeight_le : ∀ j i, |(𝒜.chartFamily j).coordWeight i| ≤ H
  abs_γ_le : ∀ j, |(𝒜.chartFamily j).γ| ≤ H
  exists_chart : ∀ j, let ρ := 𝒜.chartFamily j
    ∃ chart : Place F → ρ.ChartIndex,
      (∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v) ∧
      (∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0) ∧
      ρ.γ + g ≤ placeAverage fun v ↦ Real.log (v.abs (aeval x (ρ.multiplier (chart v))))
theorem HasLargeMultipliers.mono {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}
    (large : 𝒜.HasLargeMultipliers R H g x) (hH : H ≤ H')
    (hg : g' ≤ g) : 𝒜.HasLargeMultipliers R H' g' x where
  isPoint := large.isPoint
  height_le l := (large.height_le l).trans hH
  abs_coordWeight_le j i := (large.abs_coordWeight_le j i).trans hH
  abs_γ_le j := (large.abs_γ_le j).trans hH
  exists_chart j := (large.exists_chart j).imp fun _ ⟨near, ne_zero, le_mean⟩ ↦
    ⟨near, ne_zero, le_mean.trans' (by gcongr)⟩
end Atlas
theorem eval₂_det_X {B μ : Type} [CommRing B] [Fintype μ] [DecidableEq μ] (φ : A →+* B) (x : ι → B)
    (e : μ → μ → ι) :
    eval₂ φ x (Matrix.of fun a b ↦ X (e a b)).det = (Matrix.of fun a b ↦ x (e a b)).det :=
  ((eval₂Hom φ x).map_det _).trans (congrArg Matrix.det (Matrix.ext fun _ _ ↦ eval₂_X ..))
variable (i : ι) (j : δ) (b : Bool) (e : ℤ)
variable {i j}
end WittVanishing
end
end
end

section
section
open Real
open scoped BigOperators
namespace Finset
variable {Ω Ω' α β : Type*} (s : Finset Ω)
open Classical in
noncomputable def fibre (X : Ω → α) (ω : Ω) : Finset Ω := {ω' ∈ s | X ω' = X ω}
open Classical in
noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s
variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}
@[simp] theorem mem_fibre {ω ω' : Ω} : ω' ∈ s.fibre X ω ↔ ω' ∈ s ∧ X ω' = X ω := by
  simp [fibre]
theorem fibre_nonempty {ω : Ω} (hω : ω ∈ s) : (s.fibre X ω).Nonempty := ⟨ω, by simp [hω]⟩
theorem fibre_congr {ω ω' : Ω} (h : X ω = X ω') : s.fibre X ω = s.fibre X ω' := by
  rw [fibre, fibre, h]
theorem fibre_prod (ω : Ω) : s.fibre (fun ω ↦ (X ω, Y ω)) ω = (s.fibre X ω).fibre Y ω := by
  ext
  simp [and_assoc]
theorem prob_nonneg : 0 ≤ s.prob E := by
  unfold prob
  positivity
theorem prob_eq_expect [DecidablePred E] : s.prob E = 𝔼 ω ∈ s, if E ω then (1 : ℝ) else 0 := by
  rw [prob, expect_eq_sum_div_card, sum_boole]
  congr!
theorem expect_comp_eq_sum {t : Finset α} (maps : ∀ ω ∈ s, X ω ∈ t) (f : α → ℝ) :
    𝔼 ω ∈ s, f (X ω) = ∑ a ∈ t, s.prob (X · = a) * f a := by
  classical
  simp only [prob_eq_expect, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (by simp +contextual [maps])
theorem expect_expect_fibre_self (Y : Ω → β) (f : Finset Ω → Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f (s.fibre Y ω) ω' = 𝔼 ω ∈ s, f (s.fibre Y ω) ω := by
  set t := s.fibre Y
  simp only [expect_eq_sum_div_card, sum_div (t _)]
  congr 1
  calc _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω) ω' / #(t ω) := sum_comm' (by grind [mem_fibre])
    _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω') ω' / #(t ω') := by
        congr! 2 with _ _ _ mem
        rw [show t _ = t _ from fibre_congr (mem_fibre.1 mem).2]
    _ = _ := sum_congr rfl fun _ mem ↦ by simp [t, mul_div_cancel₀, (fibre_nonempty mem).ne_empty]
theorem expect_expect_fibre (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f ω' = 𝔼 ω ∈ s, f ω :=
  expect_expect_fibre_self Y fun _ ↦ f
theorem prob_mono (h : ∀ ω ∈ s, E ω → F ω) : s.prob E ≤ s.prob F := by
  classical
  simp only [prob_eq_expect]
  exact expect_le_expect (by grind)
theorem prob_eq_zero_iff : s.prob E = 0 ↔ ∀ ω ∈ s, ¬ E ω := by
  simp +contextual [prob, eq_empty_iff_forall_notMem]
theorem prob_pos {ω : Ω} (hω : ω ∈ s) (hE : E ω) : 0 < s.prob E :=
  prob_nonneg.lt_of_ne' fun zero ↦ prob_eq_zero_iff.1 zero ω hω hE
end Finset
end

section
open Real
open scoped BigOperators
namespace Finset
variable {Ω α β : Type*} (s : Finset Ω)
noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))
protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)
noncomputable abbrev condSurprisal (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  (s.fibre Y ω).surprisal X (X ω)
noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := 𝔼 ω ∈ s, s.condSurprisal X Y ω
variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}
@[simp] theorem surprisal_const (a : α) : s.surprisal (fun _ ↦ a) a = 0 := by simp [surprisal, prob]
theorem surprisal_eq_log_sub (hω : ω ∈ s) : s.surprisal X (X ω) = log #s - log #(s.fibre X ω) := by
  rw [surprisal, prob, ← fibre, log_div, neg_sub]
  · exact mod_cast (fibre_nonempty hω).card_ne_zero
  · exact mod_cast card_ne_zero_of_mem hω
theorem surprisal_le_surprisal (hω : ω ∈ s) (h : ∀ χ ∈ s, X χ = X ω → Y χ = Y ω) :
    s.surprisal Y (Y ω) ≤ s.surprisal X (X ω) :=
  neg_le_neg (log_le_log (prob_pos hω rfl) (prob_mono h))
theorem entropy_le_of_factorsThrough (h : Y.FactorsThrough X) : s.entropy Y ≤ s.entropy X :=
  expect_le_expect fun _ hω ↦ surprisal_le_surprisal hω fun _ _ ↦ (h ·)
theorem sum_prob_eq_one (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    ∑ a ∈ t, s.prob (X · = a) = 1 := by
  simpa [hs] using (expect_comp_eq_sum ht 1).symm
theorem gibbs_inequality (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) (ℓ : α → ℝ) :
    s.entropy X ≤ 𝔼 ω ∈ s, ℓ (X ω) + log (∑ a ∈ t, exp (-ℓ a)) := by
  let p (a : α) := s.prob (X · = a)
  have exp_le := calc exp (s.entropy X - 𝔼 ω ∈ s, ℓ (X ω))
    _ = exp (∑ a ∈ t, p a * (s.surprisal X a - ℓ a)) := by
        rw [← expect_comp_eq_sum ht, expect_sub_distrib, Finset.entropy]
    _ ≤ ∑ a ∈ t, p a * exp (s.surprisal X a - ℓ a) :=
        convexOn_exp.map_sum_le (fun _ _ ↦ prob_nonneg) (sum_prob_eq_one hs ht) (by simp)
    _ ≤ ∑ a ∈ t, exp (-ℓ a) := sum_le_sum fun a _ ↦ by
        grw [le_exp_log (p a), ← exp_add]
        grind [surprisal]
  rwa [← sub_le_iff_le_add', le_log_iff_exp_le ((exp_pos _).trans_le exp_le)]
theorem entropy_le_log_card (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    s.entropy X ≤ log #t := by
  simpa using gibbs_inequality hs ht 0
theorem condEntropy_le_expect {t : β → Finset α} (ht : ∀ ω ∈ s, X ω ∈ t (Y ω)) (ℓ : β → α → ℝ) :
    s.condEntropy X Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (X ω) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
  calc s.condEntropy X Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy X :=
        (expect_expect_fibre_self Y fun t χ ↦ t.surprisal X (X χ)).symm
    _ ≤ 𝔼 ω ∈ s, (𝔼 χ ∈ s.fibre Y ω, ℓ (Y ω) (X χ) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
        expect_le_expect fun ω hω ↦ gibbs_inequality (fibre_nonempty hω) (by grind [mem_fibre]) _
    _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← expect_expect_fibre Y fun ω ↦ ℓ (Y ω) (X ω)]
        congr! 4 with ω _ χ hχ
        exact (mem_fibre.1 hχ).2.symm
theorem entropy_prod_eq : s.entropy (fun ω ↦ (X ω, Y ω)) = s.entropy X + s.condEntropy Y X := by
  refine (expect_congr rfl fun ω hω ↦ ?_).trans (expect_add_distrib ..)
  calc _ = log #s - log #((s.fibre X ω).fibre Y ω) := by
        rw [← fibre_prod, ← surprisal_eq_log_sub hω]
    _ = s.surprisal X (X ω) + s.condSurprisal Y X ω := by simp [surprisal_eq_log_sub, hω]
theorem condEntropy_le_entropy : s.condEntropy X Y ≤ s.entropy X := by
  classical
  have weight : ∀ a ∈ s.image X, exp (-s.surprisal X a) = s.prob (X · = a) :=
    forall_mem_image.2 fun ω hω ↦ by rw [surprisal, neg_neg, exp_log (prob_pos hω (by rfl))]
  grw [condEntropy_le_expect (t := fun _ ↦ s.image X) (fun _ ↦ mem_image_of_mem X)
    fun _ ↦ s.surprisal X, sum_congr rfl weight]
  exact expect_le_expect fun ω hω ↦ by simp [sum_prob_eq_one ⟨ω, hω⟩ fun _ ↦ mem_image_of_mem X]
end Finset
end

section
open Function Filter
namespace Discrete
abbrev Site : Type := ℕ+ × ℕ
abbrev Symbol (n : Site) : Type := ZMod n.1
abbrev SampleSpace : Type := ∀ n : Site, Symbol n
abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n
def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n
variable {α β : Type*}
def DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)
abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)
variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}
theorem pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w
theorem pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩
theorem _root_.Function.FactorsThrough.pattern_mono (hX : X.FactorsThrough (pattern I))
    (le : I ⊆ J) : X.FactorsThrough (pattern J) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨n, le n.2⟩)
def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I
theorem comp_ofPattern_comp_pattern (hX : X.FactorsThrough (pattern I)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX (pattern_updateFinset ..)
theorem DependsOnFinite.eventually_factorsThrough (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, X.FactorsThrough (pattern I) :=
  hX.elim fun I hI => (eventually_ge_atTop I).mono fun _ => hI.pattern_mono
protected theorem DependsOnFinite.exists_eq_comp_pattern (hX : DependsOnFinite X) :
    ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ h => ⟨_, (comp_ofPattern_comp_pattern h).symm⟩
theorem DependsOnFinite.eventually_comp_pattern (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  hX.eventually_factorsThrough.mono fun _ => comp_ofPattern_comp_pattern
theorem dependsOnFinite_pattern (I : Finset Site) : DependsOnFinite (pattern I) := ⟨I, .rfl⟩
theorem dependsOnFinite_apply (n : Site) : DependsOnFinite (· n) :=
  ⟨{n}, fun _ _ agree => congrFun agree ⟨n, by simp⟩⟩
theorem DependsOnFinite.const (a : α) : DependsOnFinite fun _ => a := ⟨∅, fun _ _ _ => rfl⟩
theorem DependsOnFinite.of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    DependsOnFinite Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩
theorem DependsOnFinite.comp (hX : DependsOnFinite X) (f : α → β) : DependsOnFinite (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f
theorem DependsOnFinite.exists_eq_comp_pattern_and (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    ∃ I f g, X = f ∘ pattern I ∧ Y = g ∘ pattern I :=
  have ⟨I, left, right⟩ := (hX.eventually_comp_pattern.and hY.eventually_comp_pattern).exists
  ⟨I, _, _, left.symm, right.symm⟩
theorem DependsOnFinite.prodMk (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    DependsOnFinite (pair X Y) := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  exact (dependsOnFinite_pattern I).comp (pair f g)
theorem DependsOnFinite.add [Add α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2
theorem DependsOnFinite.finite_range (hX : DependsOnFinite X) : (Set.range X).Finite := by
  obtain ⟨I, f, rfl⟩ := hX.exists_eq_comp_pattern
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)
def extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl
theorem extendPerm_apply (e ω) : extendPerm I e ω = updateFinset ω I (e (pattern I ω)) := rfl
theorem pattern_extendPerm (e ω) : pattern I (extendPerm I e ω) = e (pattern I ω) :=
  pattern_updateFinset ..
def localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range
theorem apply_eq_of_mem_localPermsOn {g} (hg : g ∈ localPermsOn I) (ω) : ∀ n ∉ I, g ω n = ω n := by
  obtain ⟨e, rfl⟩ := hg
  simp +contextual [extendPerm_apply, updateFinset]
theorem exists_pattern_apply {g} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨e, pattern_extendPerm e⟩
def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := .of_forall fun _ => one_mem _
  mul_mem' hg hk := hg.mp (hk.mono fun _ hk hg => mul_mem hg hk)
  inv_mem' hg := hg.mono fun _ => inv_mem
theorem mem_localPerms {g : Equiv.Perm SampleSpace} (outside : ∀ ω, ∀ n ∉ I, g ω n = ω n)
    (inside : ∀ n ∈ I, DependsOnFinite (g · n)) : g ∈ localPerms := by
  filter_upwards [eventually_ge_atTop I,
    (eventually_all_finset I).2 (inside · · |>.eventually_factorsThrough)] with J le known
  obtain ⟨e, he⟩ : ∃ e, pattern J ∘ g = e ∘ pattern J :=
    (factorsThrough_iff _).1 fun ω ω' agree => funext fun n => by
      by_cases hn : n.1 ∈ I
      · exact known n hn agree
      · simpa [pattern, outside _ n hn] using congrFun agree n
  have onto : Surjective (e ∘ pattern J) := he ▸ (pattern_surjective J).comp g.surjective
  have bijective : Bijective e := onto.of_comp.bijective_of_finite
  refine ⟨.ofBijective e bijective, Equiv.ext fun ω => funext fun n => ?_⟩
  have moved : e (pattern J ω) = pattern J (g ω) := (congrFun he ω).symm
  by_cases hn : n ∈ J
  · simp [extendPerm_apply, moved, updateFinset, pattern, hn]
  · simp [extendPerm_apply, updateFinset, hn, outside ω n (mt (le ·) hn)]
abbrev LocalPerm : Type := localPerms
theorem LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) :
    ∀ᶠ I in atTop, g.1 ∈ localPermsOn I := g.2
theorem exists_localPerm_pattern_eq (e : Equiv.Perm (Pattern I)) :
    ∃ g : LocalPerm, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) :=
  have mem : extendPerm I e ∈ localPerms := mem_localPerms (apply_eq_of_mem_localPermsOn ⟨e, rfl⟩)
    fun n hn => ⟨I, fun _ _ agree => by simp [extendPerm_apply, updateFinset, hn, agree]⟩
  ⟨⟨_, mem⟩, pattern_extendPerm e⟩
instance (I : Finset Site) : Finite ((localPermsOn I).subgroupOf localPerms) :=
  show (Subtype.val ⁻¹' Set.range (extendPerm I) : Set LocalPerm).Finite from
    (Set.finite_range (extendPerm I)).preimage Subtype.val_injective.injOn
variable {g : LocalPerm}
instance : MulAction LocalPerm (SampleSpace → α) := arrowAction
theorem smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)
theorem smul_eq_self_of_disjoint (hX : X.FactorsThrough (pattern J)) (hIJ : Disjoint I J)
    (hg : g.1 ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX <| funext fun n =>
    apply_eq_of_mem_localPermsOn (inv_mem hg) ω n (Finset.disjoint_right.1 hIJ n.2)
theorem factorsThrough_smul (hg : g.1 ∈ localPermsOn I) (hX : X.FactorsThrough (pattern I)) :
    (g • X).FactorsThrough (pattern I) := by
  obtain ⟨e, he⟩ := exists_pattern_apply (inv_mem hg)
  intro ω ω' agree
  have same : pattern I (g.1⁻¹ ω) = pattern I (g.1⁻¹ ω') := by rw [he, he, agree]
  exact hX same
theorem DependsOnFinite.smul (hX : DependsOnFinite X) (g : LocalPerm) :
    DependsOnFinite (g • X) := by
  obtain ⟨I, hI, hg⟩ := (hX.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  exact ⟨I, factorsThrough_smul hg hI⟩
end Discrete
end

section
open Function
namespace Discrete
variable {α β γ δ : Type} {f f' : α → β}
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)
theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩
theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩
namespace IsBalanced
theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩
theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩
theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩
theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩
theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2
theorem of_fibre_equiv (e : ∀ b, {a // f a = b} ≃ γ) : IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e)).bijective⟩
theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  of_fibre_equiv (f.fiberEquivKerOfSurjective hf)
variable [Finite α] [Nonempty α]
theorem card_preimage (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} = Nat.card {b // p b} * (Nat.card α / Nat.card β) := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.map f ‹_›
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  simp [Nat.card_congr part, Nat.card_congr e, Nat.card_pos]
theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  have same (b) : Nat.card {a // f' a = b} = Nat.card {a // f a = b} :=
    (hf'.card_preimage (· = b)).trans (hf.card_preimage (· = b)).symm
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (same b)).some)⟩
theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  have := Finite.of_surjective f hf.surjective
  let k := Nat.card α / Nat.card β
  have ne : k ≠ 0 := fun zero => by simpa [k, zero, Nat.card_pos.ne'] using hf.card_preimage ⊤
  have fibre (c) : Nat.card {b // g b = c} * k = Nat.card α / Nat.card γ := by
    simpa [k, ← hf.card_preimage] using h.card_preimage (· = c)
  exact of_fibre_equiv fun c => Finite.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left ne (fibre c))
end IsBalanced
theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id
theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩
theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩
theorem bijective_shear [AddGroup α] (κ : β → α) : Bijective fun q : α × β => (q.1 + κ q.2, q.2) :=
  (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective
end Discrete
end

section
open Function Filter
namespace Discrete
variable {α β γ δ σ τ : Type} {I J : Finset Site}
theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h
theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I
variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}
theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩
namespace Uniform
theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩
section
variable (h : Uniform E)
include h
theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩
theorem comp_equiv {F : Type} [EquivLike F α β] (e : F) : Uniform (e ∘ E) :=
  h.comp (.of_bijective (EquivLike.bijective e))
theorem dependsOnFinite : DependsOnFinite E :=
  h.elim fun I ⟨π, _, eq⟩ => eq ▸ (dependsOnFinite_pattern I).comp π
theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)
theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective
theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩
theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ
theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg, π, hπ, rfl⟩ :=
    (g⁻¹.eventually_mem_localPermsOn.and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  exact ⟨I, π ∘ e, hπ.comp (.of_bijective e.bijective), funext fun ω => congrArg π (he ω)⟩
end
theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, acts⟩ := exists_localPerm_pattern_eq e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (acts ω)⟩
theorem exists_smul_eq_and {D' : SampleSpace → β} (h₁ : Uniform (pair E₁ E'))
    (h₂ : Uniform (pair E₂ D')) : ∃ g : LocalPerm, g • E₁ = E₂ ∧ g • E' = D' :=
  (h₁.exists_smul_eq h₂).imp fun _ eq => ⟨congrArg (Prod.fst ∘ ·) eq, congrArg (Prod.snd ∘ ·) eq⟩
theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst
theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd
theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) :=
  h.comp (.of_bijective Prod.swap_bijective)
theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (bijective_shear κ))
variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h
theorem subfamily {i : τ → σ} (hi : Injective i) : Uniform fun ω t => E ω (i t) :=
  h.comp (isBalanced_restrict hi)
theorem apply (i : σ) : Uniform (E · i) := h.comp (isBalanced_eval i)
theorem splitAt (i : σ) : Uniform (pair (E · i) fun ω (j : {j // j ≠ i}) => E ω j) := by
  classical exact h.comp_equiv (Equiv.piSplitAt i α)
end Uniform
variable (α) in
theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = .ker (pattern J) := by
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  let J : Finset Site := {(⟨Nat.card α, Nat.card_pos⟩, l)}
  obtain ⟨e⟩ : Nonempty (Pattern J ≃ α) := Finite.card_eq.1 (by simp [J])
  exact ⟨J, by grind [Finset.disjoint_left], _, (uniform_pattern J).comp_equiv e,
    Setoid.ext fun _ _ => e.injective.eq_iff⟩
theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩
variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'
theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', id, id, h, rfl, rfl⟩
theorem Independent.uniform_pair (h : Independent E E') (hE : Uniform E) (hE' : Uniform E') :
    Uniform (pair E E') := by
  obtain ⟨_, _, A, A', f, f', both, rfl, rfl⟩ := h
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))
theorem Independent.comp (h : Independent Z Z') (g : α → γ) (g' : β → δ) :
    Independent (g ∘ Z) (g' ∘ Z') := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  exact ⟨_, _, E, E', g ∘ f, g' ∘ f', both, rfl, rfl⟩
theorem Independent.mono (h : Independent Z Z') (hY : Y.FactorsThrough Z)
    (hY' : Y'.FactorsThrough Z') : Independent Y Y' := by
  rw [← hY.extend_comp fun _ => Y 0, ← hY'.extend_comp fun _ => Y' 0]
  exact h.comp _ _
theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  Uniform.independent <| (uniform_pattern _).comp_equiv (Equiv.piFinsetUnion Symbol disjoint).symm
theorem DependsOnFinite.independent_unit (hZ : DependsOnFinite Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI =>
    (independent_pattern (Finset.disjoint_empty_right I)).mono hI fun _ _ _ => rfl
variable (α) in
theorem DependsOnFinite.exists_uniform_independent [Finite α] [Nonempty α]
    (hY : DependsOnFinite Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, (independent_pattern fresh).mono reads.ge hI⟩
variable (α) in
theorem Uniform.exists_uniform_pair [Finite α] [Nonempty α] (h : Uniform E') :
    ∃ E : SampleSpace → α, Uniform (pair E E') :=
  have ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent α
  ⟨E, fresh.uniform_pair hE h⟩
namespace Independent
theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, _, _, both, left, right⟩ => ⟨_, _, _, _, _, _, both.swap, right, left⟩
theorem left : Independent Z Z' → DependsOnFinite Z :=
  fun ⟨_, _, _, _, f, _, both, left, _⟩ => left ▸ both.fst.dependsOnFinite.comp f
theorem right (h : Independent Z Z') : DependsOnFinite Z' := h.symm.left
theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id
theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y := h.comp id Prod.fst
theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' := h.comp id Prod.snd
theorem exists_fixing_factorsThrough (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J, Disjoint I J ∧ (g • Z').FactorsThrough (pattern J) := by
  obtain ⟨_, γ, E, E', f, f', both, rfl, rfl⟩ := h
  obtain ⟨K, hK⟩ := both.fst.dependsOnFinite
  obtain ⟨_, _⟩ := And.intro both.snd.finite both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern γ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have target : Uniform (pair E W) :=
    ((independent_pattern hJK.symm).mono hK reads.ge).uniform_pair both.fst hW
  obtain ⟨g, fixes, rfl⟩ := both.exists_smul_eq_and target
  exact ⟨g, congrArg (f ∘ ·) fixes, J, hJI.symm, fun _ _ agree => congrArg f' (reads.ge agree)⟩
end Independent
namespace Uniform
theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (δ : Type) (T : SampleSpace → δ) (f : δ → γ), Uniform (pair E T) ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, T, _, f, both, rfl, eq⟩ := hY
  exact ⟨δ, T, f, (both.independent.comp_left _).uniform_pair h both.snd, eq⟩
theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩
theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regrouped : Uniform (pair E (pair E' T)) := joint.comp_equiv (Equiv.prodAssoc ..)
  exact regrouped.independent.comp id fun p => (f p.2, p.1)
section Tuple
variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h
theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E · i) fun ω (j : s) => E ω j :=
  (h.splitAt i).independent.comp id fun x (j : s) => x ⟨j, ne_of_mem_of_not_mem j.2 hi⟩
end Tuple
open QuotientAddGroup
variable [AddCommGroup α]
theorem add_of_uniform_mk {H : AddSubgroup α} {U : SampleSpace → H} {T : SampleSpace → α}
    (h : Uniform U) (hT : Independent U T) (low : Uniform (mk' H ∘ T)) :
    Uniform (T + Subtype.val ∘ U) := by
  let high (a : α) : H := ⟨-(a : α ⧸ H).out + a, QuotientAddGroup.eq.1 (out_eq' _)⟩
  have digits : Bijective fun p : H × α ⧸ H => p.2.out + p.1 :=
    bijective_iff_has_inverse.2
      ⟨fun a => (high a, a), fun p => by simp [high], fun a => by simp [high]⟩
  obtain ⟨uniform, indep⟩ := h.add_comp_and_independent hT high
  have joint : Uniform (pair (U + high ∘ T) (mk' H ∘ T)) :=
    (indep.comp id _).uniform_pair uniform low
  convert joint.comp (.of_bijective digits) using 1
  funext ω
  simp [high]
  abel
theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  let p := map Λ (Λ ⊔ Λ') (.id α) le_sup_left
  obtain ⟨τ, r, bijective⟩ : ∃ (τ : Type) (r : α ⧸ Λ → τ), Bijective fun c => (p c, r c) :=
    IsBalanced.of_surjective_addMonoidHom p (.of_comp (g := mk) mk_surjective)
  have eq_iff (x y : α) : (x : α ⧸ Λ) = y ↔ (x : α ⧸ Λ ⊔ Λ') = y ∧ r x = r y :=
    bijective.1.eq_iff.symm.trans Prod.ext_iff
  let ψ (c : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left c), map _ Λ' (.id α) inf_le_right c)
  have ψ_eq (x : α) : ψ x = (r x, ↑x) := rfl
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    rw [ψ_eq, ψ_eq, Prod.mk.injEq, QuotientAddGroup.eq] at same
    obtain ⟨same_r, mem : -x + y ∈ Λ'⟩ := same
    have left : (x : α ⧸ Λ) = y :=
      (eq_iff x y).2 ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right mem), same_r⟩
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, mem⟩
  have onto : Surjective ψ := fun (u, y) => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum : v + v' = -x + y⟩ :=
      AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    have right : (↑(x + v) : α ⧸ Λ') = y :=
      QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv')
    exact ⟨↑(x + v), by rw [ψ_eq, mk_add_of_mem x hv, right]⟩
  refine ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩), Setoid.ext fun _ _ => ?_⟩
  exact Prod.ext_iff.trans (eq_iff ..).symm
end Uniform
end Discrete
end

section
open Function Filter Real Finset
open scoped BigOperators
namespace Discrete
variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]
theorem IsBalanced.expect_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (φ : Δ → ℝ) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  obtain ⟨γ, r, bijective⟩ := hf
  have : Nonempty Δ := .map f ‹_›
  have : Nonempty γ := .map r ‹_›
  have := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  have := Fintype.ofFinite γ
  calc 𝔼 x, φ (f x) = 𝔼 p : Δ × γ, φ p.1 := Fintype.expect_bijective _ bijective _ _ fun _ ↦ rfl
    _ = 𝔼 y, φ y := by simp [← univ_product_univ, expect_product]
theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    univ.prob (p <| f ·) = univ.prob p := by
  classical simpa only [prob_eq_expect] using hf.expect_comp (if p · then 1 else 0)
theorem IsBalanced.entropy_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (κ : Δ → α) :
    univ.entropy (κ ∘ f) = univ.entropy κ := by
  simp only [Finset.entropy, surprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply]
theorem entropy_le_of_expect_abs_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) :
    univ.entropy κ ≤ Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  classical
  let ℓ (z : ℤ) := s * |(z : ℝ)|
  let t := insert 0 (univ.image (uncurry κ))
  have total : ∑ z ∈ t, exp (-ℓ z) ≤ 1 + 2 / s := by
    simpa [ℓ, ← exp_nat_mul, mul_comm] using sum_exp_neg_pow_natAbs_le pos t
  calc univ.entropy κ ≤ 𝔼 x, ∑ i, ℓ (κ x i) + log (∏ _ : Δ, ∑ z ∈ t, exp (-ℓ z)) := by
        grw [gibbs_inequality univ_nonempty (t := Fintype.piFinset fun _ => t)
          (by simp [t]) fun a => ∑ i, ℓ (a i)]
        simp only [← sum_neg_distrib, exp_sum, prod_univ_sum, le_rfl]
    _ = ∑ i, (log (∑ z ∈ t, exp (-ℓ z)) + s * 𝔼 x, |(κ x i : ℝ)|) := by
        simp [ℓ, expect_sum_comm, mul_expect, sum_add_distrib, add_comm]
    _ ≤ _ := by grw [le, total, sum_const, card_univ, nsmul_eq_mul]
noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)
variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}
theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) : entropy (κ ∘ T) = univ.entropy κ := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [← hf.entropy_comp κ, comp_def, ofPattern, pattern_updateFinset]
theorem entropy_pair_le (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  calc _ = univ.entropy fun w => (f w, g w) := (uniform_pattern I).entropy_comp fun w => (f w, g w)
    _ ≤ univ.entropy f + univ.entropy g := by grw [entropy_prod_eq, condEntropy_le_entropy]
    _ = _ := by simp only [(uniform_pattern I).entropy_comp]
end Discrete
end

section
open Function Discrete Module Filter
noncomputable section
namespace LatticeBox
variable {Λ δ α β : Type} [AddCommGroup Λ] [Fintype δ] (ω : Basis δ ℤ Λ)
def coordMod (q : ℕ) : Λ →+ δ → ZMod q :=
  ((Int.castAddHom _).compLeft δ).comp ω.equivFun.toAddMonoidHom
def boxRep {q : ℕ} (y : δ → ZMod q) : Λ := ω.equivFun.symm fun i => (y i).cast
def boxDiv (q : ℕ) (x : Λ) : Λ := ω.equivFun.symm fun i => ω.repr x i / q
structure UniformMod (m : ℕ) (V : SampleSpace → Λ) (Z : SampleSpace → β := by exact fun _ => ()) :
    Prop where
  dependsOnFinite : DependsOnFinite V
  uniform_comp {G : Type} [AddCommGroup G] (π : Λ →+ G) (onto : Surjective π)
    (kills : ∀ x, π (m • x) = 0) : Uniform (π ∘ V) ∧ Independent (π ∘ V) Z
section Arithmetic
variable (q : ℕ) (x y : Λ)
@[simp] theorem repr_boxRep (y : δ → ZMod q) (i : δ) : ω.repr (boxRep ω y) i = (y i).cast :=
  ω.coord_equivFun_symm i _
@[simp] theorem repr_boxDiv (i : δ) : ω.repr (boxDiv ω q x) i = ω.repr x i / q :=
  ω.coord_equivFun_symm i _
theorem boxRep_add_smul_boxDiv : boxRep ω (coordMod ω q x) + q • boxDiv ω q x = x :=
  ω.ext_elem fun i => by simp [coordMod, ZMod.coe_intCast, Int.emod_add_mul_ediv]
theorem boxRep_add_smul_boxDiv_comp (V : α → Λ) :
    boxRep ω ∘ coordMod ω q ∘ V + q • (boxDiv ω q ∘ V) = V :=
  funext fun o => boxRep_add_smul_boxDiv ω q (V o)
@[simp] theorem coordMod_boxRep (y : δ → ZMod q) : coordMod ω q (boxRep ω y) = y :=
  funext fun i => by simp [coordMod]
theorem coordMod_surjective : Surjective (coordMod ω q) :=
  RightInverse.surjective (coordMod_boxRep ω q)
theorem coordMod_smul_self : coordMod ω q (q • x) = 0 := funext fun i => by simp [coordMod]
variable {q}
theorem repr_boxRep_mem [NeZero q] (y : δ → ZMod q) (i : δ) :
    ω.repr (boxRep ω y) i ∈ Set.Ico (0 : ℤ) q := by
  simpa [← ZMod.natCast_val] using (y i).val_lt
variable {ω x} in
theorem coordMod_eq_zero_iff : coordMod ω q x = 0 ↔ ∃ y, x = q • y :=
  ⟨fun zero => ⟨_, by simpa [zero, boxRep] using (boxRep_add_smul_boxDiv ω q x).symm⟩,
    fun ⟨_, eq⟩ => eq ▸ coordMod_smul_self ..⟩
end Arithmetic
variable {ω} {m q q' : ℕ} {U V T : SampleSpace → Λ} {Z : SampleSpace → β} {Z' : SampleSpace → α}
namespace UniformMod
variable {Λ' G : Type} [AddCommGroup Λ'] [AddCommGroup G]
section
variable (h : UniformMod m V Z)
include h
theorem uniform : Uniform (coordMod ω m ∘ V) :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).1
theorem independent : Independent (coordMod ω m ∘ V) Z :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).2
theorem dependsOnFinite_right : DependsOnFinite Z :=
  (h.uniform_comp (G := Unit) 0 (surjective_to_subsingleton _) fun _ => rfl).2.right
theorem of_independent (indep : Independent V Z') : UniformMod m V Z' :=
  ⟨h.dependsOnFinite, fun π onto kills => ⟨(h.uniform_comp π onto kills).1, indep.comp_left π⟩⟩
theorem unconditional : UniformMod m V := h.of_independent h.dependsOnFinite.independent_unit
theorem uniform_comp_pair {U : SampleSpace → Λ'} (hU : UniformMod q U V) {π : Λ × Λ' →+ G}
    (onto : Surjective π) (left : ∀ x, ∃ y, (m • x, y) ∈ π.ker) (right : ∀ y, (0, q • y) ∈ π.ker) :
    Uniform (π ∘ pair V U) := by
  obtain ⟨f, g, rfl⟩ : ∃ f g, π = .coprod f g := ⟨_, _, π.coprod_unique.symm⟩
  let φ := QuotientAddGroup.mk' g.range
  have same (x y) : φ (f x) = φ (f.coprod g (x, y)) := by simp [φ]
  obtain ⟨second, indep⟩ : Uniform (g.rangeRestrict ∘ U) ∧ Independent (g.rangeRestrict ∘ U) V :=
    hU.uniform_comp _ g.rangeRestrict_surjective fun y => Subtype.ext (by simpa using right y)
  have covers : Surjective (φ.comp f) :=
    ((QuotientAddGroup.mk'_surjective _).comp onto).forall.2 fun x => ⟨x.1, same ..⟩
  have kills (x) : φ (f (m • x)) = 0 := by
    obtain ⟨y, mem⟩ := left x
    rw [same _ y, AddMonoidHom.mem_ker.1 mem, map_zero]
  have first : Uniform (φ ∘ f ∘ V) := (h.uniform_comp _ covers kills).1
  exact second.add_of_uniform_mk (indep.comp id f) first
theorem mono (hq : q ∣ m) : UniformMod q V Z := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨h.dependsOnFinite, fun π onto kills =>
    h.uniform_comp π onto fun x => by simp [mul_smul, kills]⟩
theorem add (hT : T.FactorsThrough Z) : UniformMod m (V + T) Z := by
  obtain ⟨t, rfl⟩ := (factorsThrough_iff T).1 hT
  refine ⟨h.dependsOnFinite.add (h.dependsOnFinite_right.comp t), fun π onto kills => ?_⟩
  obtain ⟨uniform, indep⟩ := h.uniform_comp π onto kills
  simpa only [map_comp_add] using! uniform.add_comp_and_independent indep (π ∘ t)
end
variable {U : SampleSpace → Λ'} (h : UniformMod m (pair V U) Z)
include h
end UniformMod
variable (ω) in
theorem uniformMod_boxRep {E : SampleSpace → δ → ZMod q} (hE : Uniform E)
    (indep : Independent E Z) : UniformMod q (boxRep ω ∘ E) Z := by
  refine ⟨hE.dependsOnFinite.comp _, fun π onto kills => ⟨?_, indep.comp_left (π ∘ boxRep ω)⟩⟩
  have ker : (coordMod ω q).ker ≤ π.ker := fun _ zero =>
    have ⟨y, eq⟩ := coordMod_eq_zero_iff.1 zero
    eq ▸ kills y
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →+ _, φ.comp (coordMod ω q) = π :=
    ⟨(coordMod ω q).liftOfSurjective (coordMod_surjective ω q) ⟨π, ker⟩, by simp⟩
  simpa [comp_def] using
    hE.comp (.of_surjective_addMonoidHom φ (.of_comp (g := coordMod ω q) onto))
variable (m) in
theorem _root_.Discrete.DependsOnFinite.exists_uniformMod [NeZero m] (hZ : DependsOnFinite Z)
    (ω : Basis δ ℤ Λ) :
    ∃ U : SampleSpace → Λ, UniformMod m U Z ∧ Independent U Z :=
  have ⟨_, hE, fresh⟩ := hZ.exists_uniform_independent (δ → ZMod m)
  ⟨_, uniformMod_boxRep ω hE fresh, fresh.comp_left _⟩
section Norm
variable (ω) in
def CoordLE (V : α → Λ) (B : ℕ) : Prop := ∀ o i, |ω.repr (V o) i| ≤ B
variable {D : α → Λ} {B B' : ℕ}
omit [Fintype δ] in
theorem CoordLE.mono (h : CoordLE ω D B) (le : B ≤ B') : CoordLE ω D B' :=
  fun o i => by grw [h o i, le]
omit [Fintype δ] in
theorem CoordLE.nsmul (h : CoordLE ω D B) (q : ℕ) : CoordLE ω (q • D) (q * B) :=
  fun o i => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (h o i) q.cast_nonneg
variable (ω)
theorem exists_coordLE (finite : (Set.range D).Finite) : ∃ B, CoordLE ω D B := by
  obtain ⟨B, le⟩ := (finite.image2 (fun x i => (ω.repr x i).natAbs) Set.finite_univ).bddAbove
  exact ⟨B, fun o i => by simpa [← Int.ofNat_le] using le ⟨_, ⟨o, rfl⟩, i, trivial, rfl⟩⟩
theorem exists_coordLE_comp (f : Λ →+ Λ) :
    ∃ C, ∀ {D : α → Λ} {B}, CoordLE ω D B → CoordLE ω (f ∘ D) (C * B) := by
  obtain ⟨C, bounded⟩ := exists_coordLE ω (Set.finite_range (f <| ω ·))
  refine ⟨Fintype.card δ * C, fun {D B} h o i => ?_⟩
  calc |ω.repr (f (D o)) i| = |∑ j, ω.repr (D o) j * ω.repr (f (ω j)) i| := by
        conv_lhs => rw [← ω.sum_repr (D o)]
        simp [-Basis.sum_repr]
    _ ≤ ∑ _ : δ, (B * C : ℤ) := by grw [Finset.abs_sum_le_sum_abs, (abs_mul ..).le, bounded _, h o]
    _ = _ := by simp [mul_assoc, mul_comm (B : ℤ)]
structure FillsBox (q B : ℕ) (V : SampleSpace → Λ) : Prop extends UniformMod q V where
  near : ∀ o i, ω.repr (V o) i ∈ Set.Ico (-B : ℤ) (q + B)
theorem fillsBox_boxRep [NeZero q] {E : SampleSpace → δ → ZMod q} (hE : Uniform E) :
    FillsBox ω q 0 (boxRep ω ∘ E) where
  toUniformMod := uniformMod_boxRep ω hE hE.dependsOnFinite.independent_unit
  near o := by simpa using repr_boxRep_mem ω (E o)
variable {ω}
section
omit [Fintype δ]
theorem FillsBox.add (h : FillsBox ω q B V) (indep : Independent V T) (short : CoordLE ω T B') :
    FillsBox ω q (B' + B) (V + T) where
  toUniformMod := ((h.of_independent indep).add .rfl).unconditional
  near o i := by simpa using by grind [h.near o i, short o i]
theorem FillsBox.mono (h : FillsBox ω q B V) (le : B ≤ B') : FillsBox ω q B' V :=
  { h with near o i := by grind [h.near o i] }
theorem FillsBox.coordLE (h : FillsBox ω q B V) : CoordLE ω V (q + B) :=
  fun o i => by grind [h.near o i]
end
open Finset in
open scoped BigOperators in
theorem expect_abs_ediv_le [NeZero q] [Fintype α] [Nonempty α] {s : α → ℤ}
    (balanced : IsBalanced fun w => (s w : ZMod q)) (near : ∀ w, s w ∈ Set.Ico (-B : ℤ) (q + B))
    (le : B ≤ q) : 𝔼 w, |((s w / q : ℤ) : ℝ)| ≤ 2 * B / q := by
  let edge : Finset (ZMod q) := (Ico (-B : ℤ) B).image Int.cast
  have values (w) : |s w / q| ≤ if (s w : ZMod q) ∈ edge then 1 else 0 := by
    have pos : (0 : ℤ) < q := mod_cast NeZero.pos _
    have lower : s w ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge := mem_image_of_mem _
    have upper : s w - q ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge :=
      fun mem => mem_image.2 ⟨_, mem, by simp⟩
    rw [abs_le, Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
    grind [near w]
  calc _ ≤ univ.prob (· ∈ edge) := by
        rw [← balanced.prob_comp, prob_eq_expect]
        exact expect_le_expect fun w _ => mod_cast values w
    _ = #edge / q := by simp [prob]
    _ ≤ 2 * B / q := by
        grw [card_image_le, show #(Ico (-B : ℤ) B) = 2 * B by grind [Int.card_Ico], Nat.cast_mul]
        rfl
open Real in
open scoped BigOperators in
theorem FillsBox.sqrt_entropy_sub_boxRep_le [NeZero q] (h : FillsBox ω q B V) {K : ℝ} (hK : 1 ≤ K)
    (le : K ^ 4 * B ≤ q) :
    √(entropy (V - boxRep ω ∘ coordMod ω q ∘ V)) ≤ 2 * √(Fintype.card δ) / K := by
  obtain ⟨I, v, rfl⟩ := h.dependsOnFinite.exists_eq_comp_pattern
  let c (w i) : ℤ := ω.repr (v w) i / q
  have B_le : B ≤ q := mod_cast (le_mul_of_one_le_left B.cast_nonneg (one_le_pow₀ hK)).trans le
  have rare (i) : 𝔼 w, |(c w i : ℝ)| ≤ 2 / K ^ 4 := by
    have balanced : IsBalanced fun w => (ω.repr (v w) i : ZMod q) :=
      (uniform_pattern I).isBalanced_of_comp (h.uniform.apply i)
    grw [expect_abs_ediv_le balanced ((pattern_surjective I).forall.2 (h.near · i)) B_le]
    rw [div_le_div_iff₀ (mod_cast NeZero.pos q) (by positivity)]
    linarith
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ = entropy ((q • boxDiv ω q ∘ v) ∘ pattern I) :=
        congrArg _ (sub_eq_of_eq_add' (boxRep_add_smul_boxDiv_comp ..).symm)
    _ = Finset.univ.entropy (q • boxDiv ω q ∘ v) := (uniform_pattern I).entropy_comp _
    _ ≤ Finset.univ.entropy c :=
        Finset.entropy_le_of_factorsThrough fun _ _ => congrArg (q • ω.equivFun.symm ·)
    _ ≤ Fintype.card δ * (log (1 + 2 / K ^ 2) + K ^ 2 * (2 / K ^ 4)) :=
        entropy_le_of_expect_abs_le (by positivity) rare
    _ ≤ _ := by
        grw [log_le_sub_one_of_pos (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
        exact le_of_eq (by field)
end Norm
end LatticeBox
end
end

section
open MeasureTheory Set NNReal Filter Topology
namespace Real
variable {a b : ℝ}
noncomputable def mulHaar : Measure ℝ := volume.map exp
deriving SFinite
theorem mulHaar_apply (U : Set ℝ) : mulHaar U = volume (exp ⁻¹' U) :=
  isOpenEmbedding_exp.measurableEmbedding.map_apply ..
theorem mulHaar_absolutelyContinuous : mulHaar ≪ volume := fun U null => by
  have subset : exp ⁻¹' U ⊆ log '' (U \ {0}) :=
    fun x mem => ⟨exp x, ⟨mem, exp_ne_zero x⟩, log_exp x⟩
  rw [mulHaar_apply]
  exact measure_mono_null subset <| addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (differentiableOn_log.mono (sdiff_subset_compl ..)) (measure_mono_null sdiff_subset null)
theorem integral_comp_exp (g : ℝ → ℝ) :
    ∫ x, exp x • g (exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
theorem integral_mulHaar (f : ℝ → ℝ) : ∫ μ, f μ ∂mulHaar = ∫ μ in Ioi 0, f μ / μ := by
  rw [mulHaar, isOpenEmbedding_exp.measurableEmbedding.integral_map, ← integral_comp_exp]
  simp [mul_div_cancel₀]
theorem mulHaar_Ioc (ha : 0 < a) (hb : 0 < b) : mulHaar (Ioc a b) = .ofReal (log (b / a)) := by
  have preimage : exp ⁻¹' Ioc a b = Ioc (log a) (log b) := by
    simp [Set.ext_iff, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb]
  rw [mulHaar_apply, preimage, volume_Ioc, log_div hb.ne' ha.ne']
theorem isFiniteMeasure_mulHaar_restrict_Ioc (pos : 0 < a) (b : ℝ) :
    IsFiniteMeasure (mulHaar.restrict (Ioc a b)) := by
  rw [isFiniteMeasure_restrict]
  obtain le | le := le_total a b
  · simp [mulHaar_Ioc pos (pos.trans_le le)]
  · simp [le]
theorem measurePreserving_rpow_div (one_lt : 1 < a) (pos : 0 < b) :
    MeasurePreserving (a ^ · / b) (ENNReal.ofReal (log a) • volume.restrict (Icc (0 : ℝ) 1))
      (mulHaar.restrict (Ioc (1 / b) (a / b))) := by
  have slope := log_pos one_lt
  have affine : (a ^ · / b) = exp ∘ (· + -log b) ∘ (log a * ·) := funext fun u => by
    simp [← sub_eq_add_neg, exp_sub, exp_log pos, rpow_def_of_pos (one_pos.trans one_lt)]
  have scale : MeasurePreserving (log a * ·) (ENNReal.ofReal |log a| • volume) volume :=
    ⟨by fun_prop, by rw [Measure.map_smul, smul_map_volume_mul_left slope.ne']⟩
  have whole : MeasurePreserving (a ^ · / b : ℝ → ℝ) (ENNReal.ofReal |log a| • volume) mulHaar :=
    affine ▸ .comp ⟨measurable_exp, rfl⟩ ((measurePreserving_add_right ..).comp scale)
  have mono := (strictMono_rpow_of_base_gt_one one_lt).div_const pos
  have interval : (a ^ · / b) ⁻¹' Ioc (1 / b) (a / b) = Ioc (0 : ℝ) 1 := by
    simpa [preimage] using (OrderEmbedding.ofStrictMono _ mono).preimage_Ioc 0 1
  rw [← restrict_Ioc_eq_restrict_Icc, ← interval, ← Measure.restrict_smul, ← abs_of_pos slope]
  exact whole.restrict_preimage measurableSet_Ioc
end Real
namespace MeasureTheory
def profiles : Subalgebra ℝ≥0 (ℝ → ℝ≥0) where
  carrier := {f | Measurable f ∧ BddAbove (range f)}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.range_add hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.range_mul hg.2⟩
  algebraMap_mem' c := ⟨measurable_const, c, forall_mem_range.2 fun _ => le_rfl⟩
def Profile : Type := profiles
deriving CommSemiring, Algebra ℝ≥0
namespace Profile
instance : FunLike Profile ℝ ℝ≥0 := ⟨Subtype.val, Subtype.val_injective⟩
theorem ext {γ δ : Profile} (h : ∀ μ, γ μ = δ μ) : γ = δ := DFunLike.ext _ _ h
theorem measurable (γ : Profile) : Measurable γ := γ.2.1
theorem exists_upper_bound (γ : Profile) : ∃ C : ℝ≥0, ∀ μ, γ μ ≤ C :=
  γ.2.2.imp fun _ hC μ => hC (mem_range_self μ)
theorem exists_uniform_bound_of_finite {σ : Type*} [Finite σ] (γ : σ → Profile) :
    ∃ C : ℝ≥0, ∀ s μ, γ s μ ≤ C := by
  choose C le using fun s => (γ s).exists_upper_bound
  exact (Finite.exists_le C).imp fun _ bound s μ => (le s μ).trans (bound s)
def ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (h : ∀ μ, f μ ≤ γ μ) : Profile :=
  ⟨f, hf, .range_mono γ h γ.2.2⟩
noncomputable instance : Sub Profile :=
  ⟨fun γ δ => ofLE (fun μ => γ μ - δ μ) (γ.measurable.sub δ.measurable) γ fun _ => tsub_le_self⟩
noncomputable instance : Min Profile :=
  ⟨fun γ δ => ofLE (fun μ => min (γ μ) (δ μ)) (γ.measurable.min δ.measurable) γ
    fun _ => min_le_left ..⟩
instance : PartialOrder Profile := .lift (fun γ => (γ : ℝ → ℝ≥0)) DFunLike.coe_injective
@[simp] theorem zero_apply (x : ℝ) : (0 : Profile) x = 0 := rfl
@[simp] theorem one_apply (x : ℝ) : (1 : Profile) x = 1 := rfl
@[simp] theorem add_apply (f g : Profile) (x : ℝ) : (f+g) x = f x+g x := rfl
@[simp] theorem mul_apply (f g : Profile) (x : ℝ) : (f*g) x = f x*g x := rfl
@[simp] theorem smul_apply (c : ℝ≥0) (f : Profile) (x : ℝ) : (c • f) x = c * f x := rfl
@[simp] theorem sub_apply (f g : Profile) (x : ℝ) : (f-g) x = f x-g x := rfl
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Profile) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

noncomputable def indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S := by measurability) :
    Profile :=
  ofLE (S.indicator γ) (γ.measurable.indicator hS) γ (indicator_le_self S γ ·)
@[simp] theorem coe_indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S) :
    ⇑(γ.indicator S hS) = S.indicator γ := rfl
noncomputable def ramp (t : ℝ≥0) : Profile :=
  ofLE (fun μ => min μ.toNNReal t) (by fun_prop) (t • 1) fun _ =>
    (min_le_right ..).trans (by simp)
variable (m : Measure ℝ) [IsFiniteMeasure m]
theorem integrable (γ : Profile) : Integrable (fun μ => (γ μ : ℝ)) m :=
  have ⟨C, le⟩ := γ.exists_upper_bound
  .of_bound (γ.measurable.coe_nnreal_real.aestronglyMeasurable) C (.of_forall (by simpa))
theorem integrable_mul (γ δ : Profile) : Integrable (fun μ => (γ μ * δ μ : ℝ)) m :=
  (γ * δ).integrable m
def superlevel (γ : Profile) (θ : ℝ≥0) : {U : Set ℝ // MeasurableSet U} :=
  ⟨{μ | θ ≤ γ μ}, measurableSet_le measurable_const γ.measurable⟩
theorem superlevel_mono {γ δ : Profile} {θ θ' : ℝ≥0} (le : γ ≤ δ) (ge : θ' ≤ θ) :
    γ.superlevel θ ≤ δ.superlevel θ' :=
  fun μ mem => ge.trans (le_trans mem (le μ))
theorem superlevel_eq_top {γ : Profile} {θ : ℝ≥0} (le : ∀ μ, θ ≤ γ μ) : γ.superlevel θ = ⊤ :=
  top_unique fun μ _ => le μ
theorem superlevel_eq_bot {γ : Profile} {θ : ℝ≥0} (lt : ∀ μ, γ μ < θ) : γ.superlevel θ = ⊥ :=
  bot_unique fun μ => (lt μ).not_ge
theorem tendsto_measureReal_superlevel (γ : Profile) (θ : ℝ≥0) :
    Tendsto (fun s => m.real (γ.superlevel s)) (𝓝[<] θ) (𝓝 (m.real (γ.superlevel θ))) := by
  refine (ENNReal.tendsto_toReal (by finiteness)).comp <|
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ m
      (fun s => (γ.superlevel s).2) fun μ => ?_
  obtain le | lt := le_or_gt θ (γ μ)
  · exact eventually_nhdsWithin_of_forall fun s below => iff_of_true (le_trans below.le le) le
  · filter_upwards [Ioo_mem_nhdsLT lt] with s mem using iff_of_false mem.1.not_ge lt.not_ge
theorem integral_sum_measureReal_superlevel {ι : Type} (s : Finset ι) (γ : ι → Profile)
    (m : ι → Measure ℝ) [∀ i, IsFiniteMeasure (m i)] :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (m i).real ((γ i).superlevel t.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂m i := by
  have nonneg (i) : 0 ≤ᵐ[m i] fun μ => (γ i μ : ℝ) := .of_forall fun μ => coe_nonneg _
  have integrableOn (i) : IntegrableOn (fun t : ℝ => (m i).real {μ | t ≤ γ i μ}) (Ioi 0) := by
    refine integrable_toReal_of_lintegral_ne_top
      (Antitone.measurable fun _ _ le => by gcongr).aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_le _ (nonneg i) ((γ i).measurable.coe_nnreal_real.aemeasurable)]
    exact (integrable _ _).lintegral_lt_top.ne
  simp only [superlevel, Real.toNNReal_le_iff_le_coe,
    integral_finsetSum s fun i _ => integrableOn i,
    (integrable _ _).integral_eq_integral_meas_le (nonneg _)]
theorem integral_integral_sum_superlevel {ι : Type} (s : Finset ι) (γ δ : ι → Profile) :
    ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ),
      ∑ i ∈ s, m.real ((γ i).superlevel t.toNNReal ∩ (δ i).superlevel t'.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ * δ i μ : ℝ) ∂m := by
  let weighted (i) := m.withDensity fun μ => δ i μ
  have finite (i) : IsFiniteMeasure (weighted i) := by
    simpa using isFiniteMeasure_withDensity_ofReal ((δ i).integrable m).2
  have weighted_apply (i U) : (weighted i).real U = ∫ μ in U, (δ i μ : ℝ) ∂m := by
    simp [weighted, Measure.real, withDensity_apply', lintegral_coe_eq_integral _ (integrable _ _),
      integral_nonneg, Pi.le_def]
  calc _ = ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (weighted i).real ((γ i).superlevel t.toNNReal) := by
        simp [weighted_apply, ← integral_sum_measureReal_superlevel,
          measureReal_restrict_apply (superlevel _ _).2, inter_comm]
    _ = ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂weighted i := integral_sum_measureReal_superlevel s γ weighted
    _ = _ := by
        simp [weighted, integral_withDensity_eq_integral_smul (measurable _), NNReal.smul_def,
          mul_comm]
end Profile
end MeasureTheory
end

section
open Asymptotics Filter
theorem le_apply_zero {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α] {a : α}
    {f : ℝ → α} (le : ∀ ε > 0, a ≤ f ε) (hf : Continuous f := by fun_prop) : a ≤ f 0 :=
  ge_of_tendsto hf.continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi 0) le)
section
variable {ι : Type*} {l : Filter ι} {r e : ι → ℝ} {a b c : ℝ} (hr : Tendsto r l atTop)
include hr
theorem le_of_frequently_mul_le_add_of_isLittleO (he : e =o[l] r)
    (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) : a ≤ b := by
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)
theorem le_of_frequently_mul_le_add (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h
end
theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add tendsto_natCast_atTop_atTop (.of_forall h)
theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  have shift : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have error : (fun x => a - b + c + d * Real.log x) =o[atTop] id :=
    (isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left d)
  refine le_of_frequently_mul_le_add_of_isLittleO shift (error.comp_tendsto shift)
    (h.mono fun n le => ?_)
  simp only [Function.comp]
  linarith
theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  choose j lower upper using fun k => exists_nat_pow_near (Nat.one_le_pow k M hM) hN
  have log_ge (k : ℕ) : j k * Real.log N ≤ k * Real.log M := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (lower k))
  have log_le (k : ℕ) : k * Real.log M ≤ (j k + 1) * Real.log N := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (upper k).le)
  have value_le (k : ℕ) : k * a ≤ (j k + 1) * b := mod_cast le k _ (upper k).le
  apply le_antisymm <;> refine le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => ?_
  · linear_combination Real.log N * value_le k + b * log_ge k
  · linear_combination Real.log N * ge _ k (lower k) + b * log_le k
open NNReal in
theorem Real.eq_mul_of_superadditive {g : ℝ≥0 → ℝ} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t))
    (scaling : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v) (v : ℝ≥0) : g v = v * g 1 := by
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    refine le_of_frequently_mul_le_add (c := g d) (tendsto_coe_atTop.2 tendsto_id)
      (scaling.mono fun r scale => show r * (a * g d) ≤ r * g (a * d) + g d from ?_)
    let n := ⌊r * a⌋₊
    obtain ⟨u, eq⟩ : ∃ u, r * a = n + u := exists_add_of_le (Nat.floor_le zero_le)
    have lt : (r * a : ℝ) < n + 1 := mod_cast Nat.lt_floor_add_one (r * a)
    have fits : n * g d ≤ r * g (a * d) := by grw [← scale, ← mul_assoc, eq, add_mul, ← multiples]
    have near : r * a * g d ≤ (n + 1) * g d := mul_le_mul_of_nonneg_right lt.le (nonneg d)
    linear_combination near + fits
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d)
    ((eventually_gt_atTop 0).frequently.mono fun n pos => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n pos)
theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)
theorem Real.le_mul_exp_of_forall_lt_exp {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, b < exp x → a ≤ exp (c + x)) : a ≤ b * exp c :=
  (div_le_iff₀ (exp_pos c)).1 <| le_of_forall_lt_exp hb fun x lt => by
    simpa [div_le_iff₀' (exp_pos c), exp_add] using h x lt
end

section
open MeasureTheory Set NNReal Filter Topology Metric
namespace MeasureTheory.Profile
theorem le_mul_of_superlevel {p : Profile → ℝ} (add : ∀ γ δ, p (γ + δ) ≤ p γ + p δ)
    (smul : ∀ (c : ℝ≥0) γ, p (c • γ) = c * p γ) {K : ℝ} (bounded : ∀ δ ≤ 1, p δ ≤ K)
    {γ : Profile} {C : ℕ} (le : ∀ μ, γ μ ≤ C) {x : ℝ}
    (level : ∀ t : ℝ≥0, p (indicator 1 {μ | t < γ μ} (measurableSet_lt measurable_const γ.measurable)) ≤ x) : p γ ≤ C * x := by
  have zero : p 0 = 0 := by simpa using smul 0 0
  refine le_of_frequently_mul_le_add (c := K) tendsto_natCast_atTop_atTop
    ((eventually_gt_atTop 0).frequently.mono fun N pos => ?_)
  let s := ∑ i ∈ .range (C * N), indicator 1 {μ | ((i + 1) / N : ℝ≥0) < γ μ} (measurableSet_lt measurable_const γ.measurable)
  have value (μ) : s μ = ⌈N * γ μ⌉₊ - 1 := by
    set y := ⌈N * γ μ⌉₊
    have few : y ≤ C * N := Nat.ceil_le.2 (by grw [le, Nat.cast_mul, mul_comm])
    have count : {i ∈ Finset.range (C * N) | i + 1 < y} = .range (y - 1) := by grind
    simpa [s, y, indicator_apply, div_lt_iff₀', pos, Nat.lt_ceil] using
      congr((Finset.card $count : ℝ≥0))
  let r := (N : ℝ≥0) • γ - s
  have split : (N : ℝ≥0) • γ = s + r := ext fun μ => .symm <| add_tsub_cancel_of_le <| by
    change s μ ≤ (N : ℝ≥0) * γ μ
    rw [value]
    exact tsub_le_iff_right.mpr (Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ N * γ μ from zero_le)).le
  have rest : r ≤ 1 := fun μ => by
    simpa [r, value] using (Nat.le_ceil ((N:ℝ≥0) * γ μ)).trans le_add_tsub
  calc N * p γ ≤ p s + p r := by grw [← add, ← split, smul, NNReal.coe_natCast]
    _ ≤ N * (C * x) + K := by
        grw [bounded r rest, Finset.le_sum_of_subadditive p zero.le add, level]
        simp [mul_comm C, mul_assoc]
theorem induction_on_Ioc {κ : Type} [Fintype κ] [DecidableEq κ] {P : (κ → Profile) → Prop}
    (zero : P 0) (interval : ∀ k s t, P (Pi.single k (indicator 1 (Ioc s t))))
    (add : ∀ γ δ, P γ → P δ → P (γ + δ)) (smul : ∀ (c : ℝ≥0) γ, P γ → P (c • γ))
    (limit : ∀ {γ} {δ : ℕ → κ → Profile} {C : ℝ≥0}, (∀ n, P (δ n)) →
      (∀ n, δ n ≤ C • 1) → γ ≤ C • 1 →
      (∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (γ k μ))) → P γ)
    (γ : κ → Profile) : P γ := by
  obtain ⟨C, le⟩ := exists_uniform_bound_of_finite γ
  obtain ⟨r, -, pos, fine⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let mean (k n) (z : ℤ) := min C (⨍ x in closedBall (z * r n) (r n), (γ k x : ℝ)).toNNReal
  let index (n) (μ : ℝ) := ⌈μ / r n⌉
  let cells (n : ℕ) := Finset.Icc (index n (-n)) (index n n)
  let δ (n) : κ → Profile :=
    ∑ k, ∑ z ∈ cells n, mean k n z • Pi.single k (indicator 1 (Ioc ((z - 1) * r n) (z * r n)))
  have cell {n μ} (z : ℤ) : μ ∈ Ioc ((z - 1) * r n) (z * r n) ↔ index n μ = z := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ (pos n), div_le_iff₀ (pos n), mem_Ioc]
  have value (n k μ) : δ n k μ = if index n μ ∈ cells n then mean k n (index n μ) else 0 := by
    simp [δ, Pi.single_apply, indicator_apply, cell, -mem_Ioc]
  have steps (n) : P (δ n) := Finset.sum_induction _ P add zero fun k _ =>
    Finset.sum_induction _ P add zero fun z _ => smul _ _ (interval ..)
  refine limit (C := C) steps (fun n k μ => by simp [value, apply_ite (· ≤ C), mean])
    (fun k μ => by simp [le]) (ae_all_iff.2 fun k => ?_)
  have integrable : LocallyIntegrable (γ k · : ℝ → ℝ) :=
    (memLp_top_of_bound ((γ k).measurable.coe_nnreal_real.aestronglyMeasurable) C (.of_forall (by simp [le]))).locallyIntegrable le_top
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume integrable 1] with μ lebesgue
  have near (n) : μ ∈ closedBall (index n μ * r n) (1 * r n) := by
    grind [Real.closedBall_eq_Icc, (cell (index n μ)).2 rfl]
  have means : Tendsto (fun n => mean k n (index n μ)) atTop (𝓝 (γ k μ)) := by
    simpa [le] using tendsto_const_nhds (x := C).min
      (tendsto_real_toNNReal (lebesgue _ r fine (.of_forall near)))
  refine means.congr' ((eventually_ge_atTop ⌈|μ|⌉₊).mono fun n large => ?_)
  obtain ⟨lower, upper⟩ : -(n : ℝ) ≤ μ ∧ μ ≤ n := abs_le.1 (Nat.ceil_le.1 large)
  have mono : Monotone (index n) := Int.ceil_mono.comp (monotone_id.div_const (pos n).le)
  have mem : index n μ ∈ cells n := Finset.mem_Icc.2 ⟨mono lower, mono upper⟩
  simp [value, mem]
end MeasureTheory.Profile
end

section
namespace AddChar
def laurentMonomial {ι K : Type*} [Fintype ι] [Field K] (x : ι → K) [∀ i, NeZero (x i)] :
    AddChar (ι → ℤ) K where
  toFun e := ∏ i, x i ^ e i
  map_zero_eq_one' := by simp
  map_add_eq_mul' e e' := by simp [zpow_add₀ (NeZero.ne (x _)), Finset.prod_mul_distrib]
end AddChar
end

section
open Finset AddChar
structure Magnitudes {k : ℕ} (K : Fin k → ℕ+) where
  var : Fin k → ℝ
  le_var : ∀ i, (K i : ℝ) ≤ var i
namespace Magnitudes
variable {k : ℕ} {K : Fin k → ℕ+} (𝓜 : Magnitudes K)
theorem var_pos (i : Fin k) : 0 < 𝓜.var i := (Nat.cast_pos.2 (K i).pos).trans_le (𝓜.le_var i)
instance (i : Fin k) : NeZero (𝓜.var i) := ⟨(𝓜.var_pos i).ne'⟩
def monomialBound (K : Fin k → ℕ+) (e : Fin k → ℤ) : ℚ :=
  ∏ i, (K i : ℚ) ^ max (e i) (-99)
variable {c c' : ℚ} {e e' : Fin k → ℤ} {x y : ℝ}
theorem monomial_pos (e : Fin k → ℤ) : 0 < laurentMonomial 𝓜.var e :=
  prod_pos (s := univ) fun i _ => zpow_pos (𝓜.var_pos i) _
theorem monomial_le_monomialBound (nonpos : e ≤ 0) :
    laurentMonomial 𝓜.var e ≤ monomialBound K e := by
  push_cast [laurentMonomial, monomialBound, coe_mk]
  refine prod_le_prod (fun i _ => (zpow_pos (𝓜.var_pos i) _).le) fun i _ => ?_
  calc 𝓜.var i ^ e i ≤ (K i : ℝ) ^ e i := mod_cast
        Real.rpow_le_rpow_of_nonpos (z := e i) (by positivity) (𝓜.le_var i) (mod_cast nonpos i)
    _ ≤ (K i : ℝ) ^ max (e i) (-99) := zpow_le_zpow_right₀ (mod_cast (K i).pos) (le_max_left ..)
class IsMonomial (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  eq : x = c * laurentMonomial 𝓜.var e
class IsBoundedBy (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  abs_le : |x| ≤ c * laurentMonomial 𝓜.var e
section IsMonomial
instance : 𝓜.IsMonomial 1 1 0 := ⟨by simp⟩
instance (n : ℕ) [n.AtLeastTwo] : 𝓜.IsMonomial ofNat(n) n 0 := ⟨by simp; rfl⟩
variable [hx : 𝓜.IsMonomial x c e] [hy : 𝓜.IsMonomial y c' e']
instance : 𝓜.IsMonomial (x * y) (c * c') (e + e') :=
  ⟨by rw [hx.eq, hy.eq, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]⟩
instance : 𝓜.IsMonomial x⁻¹ c⁻¹ (-e) := ⟨by rw [hx.eq, Rat.cast_inv, map_neg_eq_inv, mul_inv]⟩
instance : 𝓜.IsMonomial (x / y) (c * c'⁻¹) (e + -e') := div_eq_mul_inv x y ▸ inferInstance
instance (n : ℕ) : 𝓜.IsMonomial (x ^ n) (c ^ n) (n • e) :=
  ⟨by rw [hx.eq, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩
instance (priority := low) : 𝓜.IsBoundedBy x |c| e :=
  ⟨by rw [hx.eq, Rat.cast_abs, abs_mul, abs_of_pos (𝓜.monomial_pos e)]⟩
end IsMonomial
theorem pos_of_isMonomial [hx : 𝓜.IsMonomial x c e] (coeff_pos : 0 < c := by decide +kernel) :
    0 < x :=
  hx.eq ▸ mul_pos (mod_cast coeff_pos) (𝓜.monomial_pos e)
theorem isMonomial_var (i : Fin k) : 𝓜.IsMonomial (𝓜.var i) 1 (Pi.single i 1) :=
  ⟨by simp [laurentMonomial, Pi.single_apply]⟩
theorem isMonomial_of_var_eq (i : Fin k) (x : ℝ) [hx : 𝓜.IsMonomial x c e]
    (eq : 𝓜.var i = y / x := by rfl)
    (expands : c = c' ∧ e + Pi.single i 1 = e' := by decide +kernel) : 𝓜.IsMonomial y c' e' := by
  obtain ⟨rfl, rfl⟩ := expands
  have ne : x ≠ 0 := (div_ne_zero_iff.1 (eq ▸ (𝓜.var_pos i).ne')).2
  have := 𝓜.isMonomial_var i
  have product : 𝓜.IsMonomial (x * 𝓜.var i) (c * 1) (e + Pi.single i 1) := inferInstance
  rwa [eq, mul_div_cancel₀ _ ne, mul_one] at product
section IsBounded
variable [hx : 𝓜.IsBoundedBy x c e]
theorem abs_le_of_exponent_le (x : ℝ) [hx : 𝓜.IsBoundedBy x c e] (le : e ≤ e') :
    |x| ≤ c * monomialBound K (e - e') * laurentMonomial 𝓜.var e' := by
  have nonneg : (0 : ℝ) ≤ c :=
    nonneg_of_mul_nonneg_left ((abs_nonneg x).trans hx.abs_le) (𝓜.monomial_pos e)
  have pos := 𝓜.monomial_pos e'
  calc |x| ≤ c * laurentMonomial 𝓜.var e := hx.abs_le
    _ = c * laurentMonomial 𝓜.var (e - e') * laurentMonomial 𝓜.var e' := by
      rw [mul_assoc, ← map_add_eq_mul, sub_add_cancel]
    _ ≤ _ := by grw [𝓜.monomial_le_monomialBound (sub_nonpos.2 le)]
instance : 𝓜.IsBoundedBy |x| c e := ⟨(abs_abs x).trans_le hx.abs_le⟩
instance (n : ℕ) : 𝓜.IsBoundedBy (x ^ n) (c ^ n) (n • e) :=
  ⟨by grw [abs_pow, hx.abs_le, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x * y) (c * c') (e + e') :=
  ⟨by
    rw [abs_mul, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg hx.abs_le hy.abs_le (abs_nonneg x) ((abs_nonneg y).trans hy.abs_le)⟩
instance [𝓜.IsBoundedBy y⁻¹ c' e'] : 𝓜.IsBoundedBy (x / y) (c * c') (e + e') :=
  div_eq_mul_inv x y ▸ inferInstance
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x + y)
    (c * monomialBound K (e - e ⊔ e') + c' * monomialBound K (e' - e ⊔ e')) (e ⊔ e') :=
  ⟨by
    grw [abs_add_le, 𝓜.abs_le_of_exponent_le x (le_sup_left (b := e')),
      𝓜.abs_le_of_exponent_le y (le_sup_right (a := e))]
    simp [add_mul]⟩
theorem boundedBy_of_nonneg_of_le (le : y ≤ x)
    (nonneg : 0 ≤ y := by positivity) : 𝓜.IsBoundedBy y c e :=
  ⟨((abs_of_nonneg nonneg).trans_le le).trans ((le_abs_self x).trans hx.abs_le)⟩
theorem le_monomial [hy : 𝓜.IsMonomial y c' e']
    (le : (∀ i, e i ≤ e' i) ∧ c * monomialBound K (e - e') ≤ c' := by decide +kernel) :
    x ≤ y := by
  grw [le_abs_self x, 𝓜.abs_le_of_exponent_le x le.1, hy.eq]
  exact mul_le_mul_of_nonneg_right (mod_cast le.2) (𝓜.monomial_pos e').le
end IsBounded
end Magnitudes
end
end

section
section
open NumberField Module Finset MvPolynomial SetLike
open scoped Matrix
noncomputable section
namespace WittVanishing.IntegerVarPolynomial
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {k : ℕ}
variable (S) in
def centeredVar (x : S) : IntegerVarPolynomial F := X x.1 - C (x.1 : F)
variable (large : BoundsDegreeDiscr F Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y)
include large hS
theorem exists_differenceQuotients_monomial {m : 𝓞 F →₀ ℕ} (hm : m ∈ exponents S k) :
    ∃ h : S → IntegerVarPolynomial F, (∀ x, IsShort (𝓞 F) S Y (2 * k) (h x)) ∧
      monomial m 1 = C (value (monomial m (1 : F))) + h ⬝ᵥ centeredVar S := by
  classical
  refine exponents_induction (p := fun k m => ∃ h : S → IntegerVarPolynomial F,
    (∀ x, IsShort (𝓞 F) S Y (2 * k) (h x)) ∧ monomial m 1 =
    C (value (monomial m (1 : F))) + h ⬝ᵥ centeredVar S) hm ?one (fun k m ⟨h, short, eq⟩ => ?succ)
    fun k m lower x hx ⟨h, short, eq⟩ => ?mul_X
  case one => exact ⟨0, fun _ => ⟨zero_mem _, by simp⟩, by simp⟩
  case succ => exact ⟨h, fun y => (short y).mono large.one_le, eq⟩
  have hM : IsShort (𝓞 F) S Y k (monomial m 1) := isShort_monomial large.one_le hS lower
  rw [monomial_add_single, pow_one]
  generalize (monomial m 1 : IntegerVarPolynomial F) = M at eq hM ⊢
  have first (y : S) : IsShort (𝓞 F) S Y k (Pi.single (M := fun _ => _) ⟨x, hx⟩ M y) := by
    rw [Pi.single_apply]
    split_ifs
    · exact hM
    · exact ⟨zero_mem _, by simpa using hM.pow_nonneg⟩
  have second (y) : IsShort (𝓞 F) S Y (1 + 2 * k) ((-x) • h y) :=
    (short y).smul (by simpa [house] using hS x hx)
  refine ⟨Pi.single ⟨x, hx⟩ M - (-x) • h,
    fun y => (first y).sub large.two_le (second y), ?_⟩
  simp [smul_dotProduct, smul_def, centeredVar]
  linear_combination C (x : F) * eq
variable (rational : ∀ P ∈ ofDegreeLE F S 1, ∃ p ∈ ofDegreeLE ℚ S k, p - P ∈ vanishingIdealAt ^ 2)
include rational
theorem span_gradient_eq_top : Submodule.span F ((value ∘ ·) '' {h : S → IntegerVarPolynomial F |
    (∀ x, IsShort (𝓞 F) S Y (3 * k + 4) (h x)) ∧ ∀ σ τ, conjValue σ τ
    (h ⬝ᵥ centeredVar S) = 0}) = ⊤ := by
  classical
  by_contra ne
  obtain ⟨φ, hφ, kills⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  let D := mkDerivation F fun x : 𝓞 F =>
    (C (φ fun y => if x = y then 1 else 0) : IntegerVarPolynomial F)
  let Φ : IntegerVarPolynomial F →ₗ[ℚ] F × F :=
    (value.toLinearMap.prod (value.toLinearMap ∘ₗ D.toLinearMap)).restrictScalars ℚ
  have Φ_apply (z : F) (h : S → IntegerVarPolynomial F) :
      Φ (C z + h ⬝ᵥ centeredVar S) = (z, φ (value ∘ h)) := by
    simp [Φ, D, dotProduct, centeredVar, mkDerivation_X, φ.pi_apply_eq_sum_univ (value ∘ h)]
  have onto : (ofDegreeLE ℚ S k).map Φ = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun ⟨z, y⟩ => ?_
    obtain ⟨v, rfl⟩ := φ.surjective hφ y
    let P : IntegerVarPolynomial F := C z + (C ∘ v) ⬝ᵥ centeredVar S
    have linear : P ∈ ofDegreeLE F S (0 + 1) := add_mem (C_mem_ofDegreeLE z) <| sum_mem fun x _ =>
      mul_mem_graded (C_mem_ofDegreeLE _) (sub_mem (X_mem_ofDegreeLE x.2) (C_mem_ofDegreeLE _))
    obtain ⟨p, hp, near⟩ := rational P linear
    have same : Φ (p - P) = 0 := Submodule.mul_induction_on ((sq vanishingIdealAt).le near)
      (by simp +contextual [Φ]) (by simp +contextual)
    exact ⟨p, hp, by simpa [sub_eq_zero, P, Φ_apply, Function.comp_def, -map_add] using same⟩
  rw [ofDegreeLE, Submodule.map_span, Set.image_image] at onto
  obtain ⟨e, mem⟩ := (finBasisOfFinrankEq (n := 2 * finrank ℚ F) _ _
    (by simp [two_mul])).exists_forall_mem_of_span_eq_top onto
  choose m hm basis using mem
  obtain ⟨c, ne_zero, c_le, relation⟩ :=
    exists_value_sum_zsmul_eq_zero large fun i => isShort_monomial large.one_le hS (hm i)
  choose q q_short q_eq using fun i => exists_differenceQuotients_monomial large hS (hm i)
  set f : IntegerVarPolynomial F := ∑ i, c i • monomial (m i) 1
  let h := ∑ i, c i • q i
  have f_eq : f = C (value f) + h ⬝ᵥ centeredVar S := by
    simp only [f, h, map_sum, map_zsmul, sum_dotProduct, smul_dotProduct, ← sum_add_distrib,
      ← smul_add, ← q_eq]
  have short (x : S) : IsShort (𝓞 F) S Y (3 * k + 4) (h x) := by
    simpa [h] using (isShort_sum_zsmul large (q_short · x) c_le).mono large.one_le
  have vanishes (σ τ) : conjValue σ τ (h ⬝ᵥ centeredVar S) = 0 :=
    calc _ = conjValue σ τ f := by rw [f_eq, relation, C_0, zero_add]
      _ = conjValue σ σ f := by simp [f, conjValue, eval₂Hom_monomial, -coe_eval₂Hom]
      _ = 0 := by rw [conjValue_self, relation, map_zero]
  have image_eq : Φ f = 0 := by
    rw [f_eq, Φ_apply, relation, kills (Submodule.subset_span ⟨h, ⟨short, vanishes⟩, rfl⟩)]
    rfl
  have combination : ∑ i, c i • e i = 0 := by
    simpa only [← basis, f, map_sum, map_zsmul] using image_eq
  exact ne_zero (funext <|
    Fintype.linearIndependent_iff.1 (e.linearIndependent.restrict_scalars' ℤ) c combination)
theorem exists_bezoutian :
    ∃ Γ, IsShort (𝓞 F) S Y (#S * (3 * k + 4 + #S)) Γ ∧ SeparatesConjugates Γ ∧ value Γ ≠ 0 := by
  classical
  obtain ⟨h, det_ne⟩ := Matrix.exists_det_ne_zero_of_span_eq_top
    (Set.image_eq_range _ _ ▸ span_gradient_eq_top large hS rational)
  let H : Matrix S S (IntegerVarPolynomial F) := .of fun i => (h i).1
  have short (i x) : IsShort (𝓞 F) S Y (3 * k + 4) (H i x) := (h i).2.1 x
  have vanishes (i σ τ) : conjValue σ τ (H i ⬝ᵥ centeredVar S) = 0 := (h i).2.2 σ τ
  have jacobian : value H.det ≠ 0 := by rwa [AlgHom.map_det]
  have term_short (π : Equiv.Perm S) :
      IsShort (𝓞 F) S Y (0 + #univ * (3 * k + 4)) (((π.sign : ℤ) : 𝓞 F) • ∏ i, H (π i) i) :=
    (IsShort.prod fun i _ => short _ _).smul (by simp [-Int.cast_abs, π.sign_abs])
  have count_le : #(univ : Finset (Equiv.Perm S)) ≤ Y ^ (#S * #S) := by
    grw [card_univ, Fintype.card_perm, Nat.factorial_le_pow, Fintype.card_coe, Nat.cast_pow,
      pow_mul, ← large.add_one_le_pow, ← zero_le_one, add_zero]
  have det_short : IsShort (𝓞 F) S Y (#S * (3 * k + 4 + #S)) H.det := by
    convert IsShort.sum large.one_le count_le fun π _ => term_short π using 1
    · simp
      ring
    · simp [Matrix.det_apply', smul_def]
  refine ⟨H.det, det_short, fun σ τ ne => ?_, jacobian⟩
  let u : S → ℂ := conjValue σ τ ∘ centeredVar S
  have kernel : H.map (conjValue σ τ) *ᵥ u = 0 :=
    funext fun i => (RingHom.map_dotProduct ..).symm.trans (vanishes i σ τ)
  have apart : u ≠ 0 := fun zero => ne <| RingHom.ext fun y => by
    have agree (x) (hx : x ∈ S) : σ x = τ x := by
      simpa [u, conjValue, centeredVar, sub_eq_zero] using congrFun zero ⟨x, hx⟩
    obtain ⟨p, hp, near⟩ := rational _ (C_mem_ofDegreeLE y)
    obtain rfl : value p = y := by simpa [sub_eq_zero] using Ideal.pow_le_self two_ne_zero near
    exact value_mem hp (R := AlgHom.equalizer σ.toRatAlgHom τ.toRatAlgHom) agree
  calc conjValue σ τ H.det = (H.map (conjValue σ τ)).det := RingHom.map_det ..
    _ = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, apart, kernel⟩
end WittVanishing.IntegerVarPolynomial
end
end

section
open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {k : ℕ}
theorem IntegerVarPolynomial.IsShort.exists_separatesConjugates {E : IntegerVarPolynomial F}
    (hE : IsShort F S 3 k E) (value_eq : value E = 1)
    (small : Pairwise fun τ σ => ‖conjValue τ σ E‖ ≤ 1 / (2 * finrank ℚ F)) :
    ∃ E', IsShort F S 3 (k + 1) E' ∧ SeparatesConjugates E' ∧ value E' = 1 := by
  classical
  let Ψ (Q : IntegerVarPolynomial F) : F →ₗ[ℚ] F :=
    (AddMonoidAlgebra.coeff Q).sum fun m c => (Algebra.traceForm ℚ F (value (monomial m 1))).smulRight c
  have matrix (Q) (σ : F →+* ℂ) (x) : ∑ τ, conjValue τ σ Q * τ x = σ (Ψ Q x) := by
    have expand (τ) : conjValue τ σ Q = (AddMonoidAlgebra.coeff Q).sum fun m c => σ c * m.prod (τ · ^ ·) := rfl
    simp [expand, Ψ, Rat.smul_def, ratCast_trace_eq_sum, value, aeval_monomial, Finsupp.prod,
      Finsupp.sum, sum_mul, sum_comm (γ := F →+* ℂ), mul_rotate (σ _)]
  have error (x : F) : house (Ψ E x - x) ≤ house x / 2 := house_le_iff_forall_embedding.2 fun σ =>
    calc ‖σ (Ψ E x - x)‖ = ‖∑ τ ∈ univ.erase σ, conjValue τ σ E * τ x‖ := by
          simp [← matrix, conjValue_self, value_eq]
      _ ≤ ∑ _τ ∈ univ.erase σ, 1 / (2 * finrank ℚ F) * house x := norm_sum_le_of_le _ fun τ hτ =>
          norm_mul_le_of_le (small (ne_of_mem_erase hτ)) (norm_embedding_le_house x τ)
      _ ≤ house x / 2 := by
          have nonneg := house_nonneg x
          have degree_pos : 0 < finrank ℚ F := finrank_pos
          grw [erase_subset]
          simp [Embeddings.card, field]
  have house_le (x : F) : house x ≤ 2 * house (Ψ E x) := by
    have triangle : house x ≤ house (Ψ E x) + house (Ψ E x - x) := by
      simpa using house_sub_le (Ψ E x) (Ψ E x - x)
    linarith [error x]
  have injective : Function.Injective (Ψ E) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by simpa [hx, house] using house_le x
  let L := LinearEquiv.ofInjectiveEndo (Ψ E) injective |>.symm
  have right (y) : Ψ E (L y) = y := L.symm_apply_apply y
  let E' : IntegerVarPolynomial F := AddMonoidAlgebra.map (L : F →+ F) E
  have inverse (x : F) : Ψ E' x = x := calc
    Ψ E' x = L (Ψ E x) := by simp [Ψ, E', Finsupp.sum_mapRange_index, map_finsuppSum]
    _ = x := L.apply_symm_apply x
  have independent : LinearIndependent ℂ fun τ : F →+* ℂ => ⇑τ :=
    (linearIndependent_monoidHom F ℂ).comp RingHom.toMonoidHom (fun _ _ h => RingHom.ext fun x => DFunLike.congr_fun h x)
  have unit (σ) : ∀ τ, conjValue τ σ E' = if τ = σ then 1 else 0 :=
    Fintype.linearIndependent_iffₛ.1 independent _ _ (by simp [_root_.funext_iff, matrix, inverse])
  exact ⟨E',
    { mem := ofDegreeLE_mono (map_mem_ofDegreeLE _ hE.mem fun _ => ⟨_, rfl⟩)
      norm_le := by
        grw [houseNorm_map_le _ fun y => by simpa [right] using house_le (L y), hE.norm_le,
          show (2 : ℝ) ≤ 3 by norm_num, pow_succ'] },
    separatesConjugates_of_eq_ite fun τ σ => unit σ τ⟩
open ComplexEmbedding Complex in
theorem BoundsDegreeDiscr.exists_nearly_opposite {X ρ : ℝ} (h : BoundsDegreeDiscr F X) (hρ : X ≤ ρ)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ a : Fin l ⊕ Fin l → 𝓞 F, (∀ j (σ : F →+* ℂ), ‖σ (a j)‖ ∈ Set.Icc ρ (3 * ρ)) ∧
      Pairwise fun σ τ : F →+* ℂ => ∃ j, ‖σ (a j) + τ (a j)‖ ≤ 2 * X := by
  obtain ⟨label⟩ : Nonempty ((F →+* ℂ) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Embeddings.card] using hl)
  let ζ (j σ) : ℂ := if j ∈ label σ then if j ∈ label (conjugate σ) then 1 else I
    else if j ∈ label (conjugate σ) then -I else -1
  let ε := Sum.elim ζ (ζ ^ 2)
  have norm_eq : ∀ j σ, ‖ε j σ‖ = 1 := by simp [ε, ζ, apply_ite norm]
  have conj_eq : ∀ j σ, ε j (conjugate σ) = star (ε j σ) := by
    have eq (j σ) : ζ j (conjugate σ) = star (ζ j σ) := by
      simp only [ζ, conjugate, star_star]
      split_ifs <;> simp
    simp [ε, eq]
  have opposite {σ τ} (ne : σ ≠ τ) : ∃ j, ε j σ = -ε j τ := by
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ label σ ↔ j ∈ label τ) :=
      not_forall.1 (mt Finset.ext (label.injective.ne ne))
    refine Sum.exists.2 (exists_or.1 ⟨j, ?_⟩)
    simp only [ε, ζ, Sum.elim_inl, Sum.elim_inr, Pi.pow_apply]
    split_ifs <;> simp_all
  have ρ_pos : 0 < ρ := by linarith [h.one_le]
  choose a near using fun j => exists_integer_norm_sub_le
    (x := fun σ => 2 * ρ * ε j σ) fun σ => by simp [conj_eq, map_ofNat]
  refine ⟨a, fun j σ => ?_, fun σ τ ne => (opposite ne).imp fun j hj => ?_⟩
  · have close : |2 * ρ - ‖σ (a j)‖| ≤ ρ := by
      simpa [norm_eq, abs_of_pos ρ_pos] using
        (abs_norm_sub_norm_le _ _).trans ((near j σ).trans (h.field_le.trans hρ))
    constructor <;> linarith [abs_le.1 close]
  · calc _ = ‖(2 * ρ * ε j σ - σ (a j)) + (2 * ρ * ε j τ - τ (a j))‖ := by
          rw [hj, ← norm_neg]
          ring_nf
      _ ≤ 2 * X := by grw [norm_add_le, near, near, h.field_le, two_mul]
theorem BoundsDegreeDiscr.exists_isShort_separatesConjugates {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (2 * l) (X ^ (2 * l + 3)) ∧
      ∃ E, IsShort F S 3 (2 * l + 1) E ∧ SeparatesConjugates E ∧ value E = 1 := by
  classical
  let ρ := X ^ (2 * l + 2)
  have one_le := h.one_le
  have three_le : 3 ≤ X := by linarith [h.hundred_le]
  have le_ρ : X ≤ ρ := le_self_pow₀ one_le (by omega)
  obtain ⟨a, size, opposite⟩ := h.exists_nearly_opposite le_ρ hl
  let S := univ.image a
  have house_le (j) : house (a j : F) ≤ 3 * ρ :=
    house_le_iff_forall_embedding.2 fun σ => (size j σ).2
  have inv_le (j) (σ : F →+* ℂ) : ‖σ (2 * a j : F)⁻¹‖ ≤ (2 * ρ)⁻¹ := by
    grw [(size j σ).1]
    simp [map_ofNat]
  let f (j) : IntegerVarPolynomial F := (2 * a j : F)⁻¹ • (C (a j : F) + .X (a j))
  have short (j) : IsShort F S 3 1 (f j) :=
    have hX : IsShort F S (3 * ρ) 1 (.X (a j)) := isShort_X (by simp [S]) (house_le j)
    { mem := Submodule.smul_mem _ _ (add_mem (C_mem_ofDegreeLE _) hX.mem)
      norm_le :=
        calc _ ≤ (2 * ρ)⁻¹ * (3 * ρ + (3 * ρ) ^ 1) := by
              grw [IntegerVarPolynomial.houseNorm_smul_le, Algebra.algebraMap_self_apply,
                house_le_iff_forall_embedding.2 (inv_le j), map_add_le_add, houseNorm_C, house_le,
                  hX.norm_le]
          _ = _ := by field }
  have short_prod (I) : IsShort F S 3 (2 * l) (∏ j ∈ I, f j) :=
    (IsShort.prod fun j _ => short j).mono (by norm_num) (by simpa [two_mul] using card_le_univ I)
  have value_eq (j) : value (f j) = 1 := by
    have ne : (a j : F) ≠ 0 := fun zero => by
      linarith [show ρ ≤ 0 by simpa [zero] using (size j (Classical.arbitrary _)).1]
    simp [f, ← two_mul, field]
  have small ⦃τ σ⦄ (ne : τ ≠ σ) : ‖conjValue τ σ (∏ j, f j)‖ ≤ 1 / (2 * finrank ℚ F) := by
    obtain ⟨j, cancel⟩ := opposite ne.symm
    have conjValue_eq : conjValue τ σ (f j) = σ (2 * a j : F)⁻¹ * (σ (a j) + τ (a j)) := by
      simp [f, conjValue, smul_eq_C_mul, mul_add]
    have pos : 0 < finrank ℚ F := finrank_pos
    calc _ = ‖conjValue τ σ (f j)‖ * ‖conjValue τ σ (∏ i ∈ univ.erase j, f i)‖ := by
          rw [← mul_prod_erase _ _ (mem_univ j), map_mul, norm_mul]
      _ ≤ (2 * ρ)⁻¹ * (2 * X) * X ^ (2 * l) := by
          grw [conjValue_eq, norm_mul, inv_le, cancel, norm_conjValue_le, (short_prod _).norm_le,
            three_le]
      _ = 1 / X := by simp [ρ, pow_add, field]
      _ ≤ _ := by grw [h.two_mul_finrank_le]
  exact ⟨S,
    { card_le := card_image_le.trans (by simp [two_mul])
      house_le := forall_mem_image.2 fun j _ => by grw [house_le, three_le, ← pow_succ'] },
    (short_prod univ).exists_separatesConjugates (by simp [value_eq]) small⟩
theorem BoundsDegreeDiscr.exists_finset_rat_approx_houseNorm_le {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (2 * l) (X ^ (2 * l + 3)) ∧
      ∀ {n i : ℕ}, (n + 1) ^ 2 * (2 * l + 2) ≤ i → ∀ P ∈ ofDegreeLE F S 1,
        ∃ p ∈ ofDegreeLE ℚ S i,
          p - P ∈ vanishingIdealAt ^ n ∧ houseNorm p ≤ 3 ^ i * houseNorm P := by
  obtain ⟨S, hS, E, short, separates, value_eq⟩ := h.exists_isShort_separatesConjugates hl
  refine ⟨S, hS, fun {n i} hi P hP => ?_⟩
  set k := 2 * l + 1
  have one_le : (1 : ℝ) ≤ 3 := by norm_num
  have one_sub {l Q} (hQ : IsShort F S 3 l Q) : IsShort F S 3 (l + 1) (1 - Q) :=
    isShort_one.sub (by norm_num) hQ
  let R := 1 - (1 - E ^ n) ^ n
  have hR : IsShort F S 3 (n * (n * k + 1) + 1) R := one_sub ((one_sub (short.pow n)).pow n)
  have near : trace (P * R) - P ∈ vanishingIdealAt ^ n :=
    separates.trace_hermite_interpolation value_eq (by simp) (zero_add n).symm
  have finrank_le : finrank ℚ F ≤ 3 ^ k := hl.trans (by gcongr <;> omega)
  have level_le : k + (n * (n * k + 1) + 1) ≤ i := by grind
  refine ⟨_, ofDegreeLE_mono (trace_mem (SetLike.mul_mem_graded hP hR.mem)), near, ?_⟩
  calc _ ≤ (3 ^ k : ℕ) * (houseNorm P * 3 ^ (n * (n * k + 1) + 1)) := by
        grw [houseNorm_trace_le, map_mul_le_mul, hR.norm_le, finrank_le]
    _ = 3 ^ (k + (n * (n * k + 1) + 1)) * houseNorm P := by grind
    _ ≤ _ := by grw [level_le]
end WittVanishing
end
end

section
open Module Finset IsDedekindDomain
namespace NumberField
variable {F : Type*} [Field F] [NumberField F] {l : ℕ}
theorem exists_label_injOn_primesOver (hl : finrank ℚ F ≤ 2 ^ l) (p : Ideal ℤ)
    (prime : p.IsPrime) :
    ∃ label : Ideal (𝓞 F) → Finset (Fin l), Set.InjOn label (p.primesOver (𝓞 F)) := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) p).fintype
  have card_le := calc Fintype.card (p.primesOver (𝓞 F))
    _ ≤ ∑ q : p.primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        rw [Fintype.card_eq_sum_ones]
        exact sum_le_sum fun q _ => mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)
    _ ≤ 2 ^ l := by rwa [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  obtain ⟨f⟩ : Nonempty (p.primesOver (𝓞 F) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_finset, Fintype.card_fin])
  exact Set.exists_injOn_iff_injective.2 ⟨f, f.injective⟩
variable (hl : finrank ℚ F ≤ 2 ^ l) {I : Ideal (𝓞 F)} (hI : I ≠ 0)
include hl hI
theorem exists_generators_mod_radical : ∃ g : Fin (l + 1) → 𝓞 F,
    ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I.radical := by
  let S := I.minimalPrimes
  have : Finite S := I.finite_minimalPrimes_of_isNoetherianRing
  have (v : S) : v.1.IsMaximal := v.2.isPrime.isMaximal (ne_bot_of_le_ne_bot hI v.2.le)
  let _ (v : S) := Ideal.Quotient.field v.1
  choose θ primitive using fun v : S => IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.1)ˣ)
  choose! labels injective using exists_label_injOn_primesOver hl
  let label (v : S) := labels (v.1.under ℤ) v
  choose g hg using fun j : Fin (l + 1) => Ideal.pi_quotient_surjective
    (fun v w ne => Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.2 ne))
    fun v : S => j.cases (θ v) fun j => if j ∈ label v then 0 else 1
  have bit_iff (v : S) (j : Fin l) : j ∈ label v ↔ g j.succ ∈ v.1 := by
    simp [← Ideal.Quotient.eq_zero_iff_mem, hg]
  let R := Algebra.adjoin ℤ (Set.range g)
  have g_mem (j) : g j ∈ R := Algebra.subset_adjoin (by simp)
  have : Algebra.IsIntegral R (𝓞 F) := .tower_top ℤ
  have coprime (v w : S) (ne : v ≠ w) : IsCoprime (v.1.under R) (w.1.under R) := by
    refine Ideal.isCoprime_of_isMaximal fun eq => ne (Subtype.ext ?_)
    have under_eq : v.1.under ℤ = w.1.under ℤ := by
      simpa only [Ideal.under_under] using congr(Ideal.under ℤ $eq)
    have label_eq : label v = label w := Finset.ext fun j => by
      rw [bit_iff, bit_iff]
      exact SetLike.ext_iff.1 eq ⟨g j.succ, g_mem _⟩
    exact injective _ (w.2.isPrime.under ℤ _) ⟨v.2.isPrime, ⟨under_eq.symm⟩⟩ ⟨w.2.isPrime, ⟨rfl⟩⟩
      (by simpa only [label, under_eq] using label_eq)
  refine ⟨g, fun x => ?_⟩
  have onto (v : S) : ∃ r : R, x - r ∈ v.1 := by
    by_cases hx : x ∈ v.1
    · exact ⟨0, by simpa⟩
    obtain ⟨n, hn⟩ := primitive v (.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hx))
    refine ⟨⟨g 0, g_mem 0⟩ ^ n, Ideal.Quotient.eq.1 ?_⟩
    simpa [hg] using congrArg Units.val hn.symm
  choose r hr using onto
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, ∀ v, r₀ - r v ∈ v.1.under R :=
    Ideal.exists_forall_sub_mem_ideal coprime r
  refine ⟨r₀, r₀.2, I.sInf_minimalPrimes.le (Ideal.mem_sInf.2 fun v hv => ?_)⟩
  simpa using sub_mem (hr ⟨v, hv⟩) (hr₀ ⟨v, hv⟩)
theorem exists_generators_mod_ideal :
    ∃ g : Fin (l + 2) → 𝓞 F, ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I := by
  obtain ⟨g, onto⟩ := exists_generators_mod_radical hl hI
  obtain ⟨ϖ, radical_eq⟩ : ∃ ϖ, I ⊔ Ideal.span {ϖ} = I.radical :=
    exists_sup_span_eq Ideal.le_radical hI
  refine ⟨Fin.cons ϖ g, fun x => ?_⟩
  set R := Algebra.adjoin ℤ (Set.range (Fin.cons ϖ g))
  have ϖ_mem : ϖ ∈ R := Algebra.subset_adjoin (by simp)
  have expand (k : ℕ) : ∃ r ∈ R, ∃ y, x - r - y * ϖ ^ k ∈ I := by
    induction k with
    | zero => exact ⟨0, zero_mem R, x, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr, y, rest⟩ := ih
      obtain ⟨s, hs, near⟩ := onto y
      obtain ⟨y', z, hz, digit⟩ : ∃ y', ∃ z ∈ I, y' * ϖ + z = y - s := by
        rwa [← Ideal.mem_span_singleton_sup, sup_comm, radical_eq]
      have s_mem : s ∈ R := Algebra.adjoin_mono (by simp) hs
      refine ⟨r + s * ϖ ^ k, add_mem hr (mul_mem s_mem (pow_mem ϖ_mem k)), y', ?_⟩
      convert add_mem rest (I.mul_mem_left (ϖ ^ k) hz) using 1
      linear_combination -ϖ ^ k * digit
  obtain ⟨k, nilpotent⟩ : ϖ ∈ I.radical :=
    radical_eq.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self ϖ))
  obtain ⟨r, hr, y, rest⟩ := expand k
  exact ⟨r, hr, by simpa using add_mem rest (I.mul_mem_left y nilpotent)⟩
end NumberField
end

section
open NumberField Module Real Finset MvPolynomial
noncomputable section
namespace WittVanishing
open Polynomial in
theorem eq_zero_of_sum_mul_inv_pow_eq_zero {H m : ℕ} (pos : 0 < H) {c : Fin m → ℤ}
    (lt : ∀ j, |c j| < H) (eq : ∑ i : Fin m, c i * (H : ℚ)⁻¹ ^ (i : ℕ) = 0) : c = 0 := by
  let P := ofFn m c
  have coeff_lt (i) : |P.coeff i| < H := by
    obtain lt_m | le := lt_or_ge i m <;> simp [P, *]
  have root : P.aeval (H : ℚ)⁻¹ = 0 := by simpa [P, ofFn_eq_sum_monomial] using eq
  have dvd := den_dvd_of_is_root root
  rw [← Int.natAbs_dvd, Rat.isFractionRingDen, Rat.inv_natCast_den_of_pos pos] at dvd
  simpa [P, map_eq_zero_iff _ (injective_ofFn m)] using Int.eq_zero_of_abs_lt_dvd dvd (coeff_lt _)
variable {F : Type} [Field F] [NumberField F] {S S' : Finset (𝓞 F)} {a : 𝓞 F} {Y : ℝ} {j k : ℕ}
namespace IntegerVarPolynomial
def smallMultipleSpan (S : Finset (𝓞 F)) (Y : ℝ) (a : F) (k : ℕ) :
    Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {p | IsShort ℤ S Y k p ∧ ∃ q : 𝓞 F, value p = a * q ∧ house (q : F) ≤ Y ^ k}
theorem smallMultipleSpan_mono {a : F} (hY : 1 ≤ Y) (hS : S ⊆ S') :
    smallMultipleSpan S Y a k ≤ smallMultipleSpan S' Y a k :=
  Submodule.span_mono fun _ => .imp_left (·.mono hY le_rfl hS)
structure Approximates (S : Finset (𝓞 F)) (Y : ℝ) (a : 𝓞 F) (k : ℕ) (P : IntegerVarPolynomial F)
    (u : 𝓞 F ⧸ Ideal.span {a}) (ξ : F) : Prop where
  short : IsShort ℤ S Y k P
  congruent : ∃ y : 𝓞 F, value P = y ∧ y = u
  near : house ((value P - ξ) / a) + house ξ ≤ Y ^ k
namespace Approximates
variable {P P' : IntegerVarPolynomial F} {u u' : 𝓞 F ⧸ Ideal.span {a}} {ξ ξ' : F}
theorem natCast {H : ℕ} (le : H ≤ Y ^ k) : Approximates S Y a k H H H where
  short := by simpa using isShort_C (F := F) (S := S) (z := (H : ℤ)) (by simpa [house])
  congruent := ⟨H, by simp, by simp⟩
  near := by simpa [house]
theorem one : Approximates S Y a 0 1 1 1 := by simpa using natCast (H := 1) (by simp)
theorem mono (h : Approximates S Y a j P u ξ) (hY : 1 ≤ Y) (hk : j ≤ k) (hS : S ⊆ S') :
    Approximates S' Y a k P u ξ :=
  ⟨h.short.mono hY hk hS, h.congruent, h.near.trans (pow_le_pow_right₀ hY hk)⟩
theorem mul (h : Approximates S Y a j P u ξ) (h' : Approximates S Y a k P' u' ξ') :
    Approximates S Y a (j + k) (P * P') (u * u') (ξ * ξ') where
  short := h.short.mul h'.short
  congruent := by
    obtain ⟨y, value_eq, rfl⟩ := h.congruent
    obtain ⟨y', value_eq', rfl⟩ := h'.congruent
    exact ⟨y * y', by simp [value_eq, value_eq'], rfl⟩
  near := by
    let w := (value P - ξ) / a
    let w' := (value P' - ξ') / a
    have error_eq : (value (P * P') - ξ * ξ') / a = w * value P' + ξ * w' := by
      rw [map_mul]
      ring
    have nonneg := house_nonneg (K := F)
    calc _ ≤ house w * house (value P') + house ξ * (house w' + house ξ') := by
          grw [error_eq, house_add_le, house_mul_le, house_mul_le, house_mul_le, mul_add, add_assoc]
      _ ≤ (house w + house ξ) * Y ^ k := by
          grw [h'.short.house_value_le, h'.near, add_mul] <;> apply nonneg
      _ ≤ Y ^ (j + k) := by
          have := h'.short.pow_nonneg
          grw [h.near, pow_add]
theorem smodEq (h : Approximates S Y a j P u ξ) (h' : Approximates S Y a k P' u ξ) (hY : 2 ≤ Y)
    (ha : a ≠ 0) {l : ℕ} (lt : max j k < l := by omega) :
    P ≡ P' [SMOD smallMultipleSpan S Y a l] := by
  obtain ⟨y, value_eq, rfl⟩ := h.congruent
  obtain ⟨y', value_eq', same⟩ := h'.congruent
  obtain ⟨q, eq⟩ : a ∣ y - y' := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 same.symm)
  replace eq : value P - value P' = a * q := by
    rw [value_eq, value_eq']
    exact_mod_cast eq
  refine SModEq.sub_mem.2 (Submodule.subset_span ⟨h.short.sub hY h'.short, q, by rwa [map_sub], ?_⟩)
  calc house (q : F) = house ((value P - ξ) / a - (value P' - ξ) / a) := by simp [← sub_div, eq, ha]
    _ ≤ Y ^ j + Y ^ k := by
        grw [house_sub_le]
        linarith [h.near, h'.near, house_nonneg ξ]
    _ ≤ Y ^ l := pow_add_pow_le_pow hY lt
end Approximates
end IntegerVarPolynomial
open IntegerVarPolynomial
theorem smodEq_inv_pow (hY : 2 ≤ Y) (ha : a ≠ 0) {H l m : ℕ} {u : 𝓞 F ⧸ Ideal.span {a}}
    (inverse : H * u = 1) (pos : 0 < H) (H_le : H ≤ Y ^ j)
    {p : ℕ → IntegerVarPolynomial F}
    (hp : ∀ i ≤ m, Approximates S Y a l (p i) (u ^ i) ((H : F)⁻¹ ^ i)) (lt : j + l < k) :
    p m ≡ (H : ℚ)⁻¹ ^ m • 1 [SMOD smallMultipleSpan S Y a k] := by
  induction m with
  | zero =>
    have first : Approximates S Y a l (p 0) 1 1 := by simpa using hp
    simpa using first.smodEq .one hY ha (l := k)
  | succ i ih =>
    have next : Approximates S Y a (j + l) (H * p (i + 1)) (u ^ i) ((H : F)⁻¹ ^ i) := by
      simpa [pow_succ', ← mul_assoc, inverse, pos.ne', -inv_pow] using
        (Approximates.natCast H_le).mul (hp _ le_rfl)
    have step : H * p (i + 1) ≡ (H : ℚ)⁻¹ ^ i • 1 [SMOD smallMultipleSpan S Y a k] :=
      (next.smodEq (hp i i.le_succ) hY ha).trans (ih fun i le => hp i le.step)
    simpa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, pos.ne', smul_smul, pow_succ'] using
      step.smul (H : ℚ)⁻¹
variable (ha : a ≠ 0) (a_le : 1 + exp (logDegreeRootDiscr F) * house (a : F) ≤ Y)
include ha a_le
theorem exists_approximates_X (u : 𝓞 F ⧸ Ideal.span {a}) {ξ : F} (hξ : house ξ ≤ 1) :
    ∃ t : 𝓞 F, house (t : F) ≤ Y ∧ Approximates {t} Y a 1 (X t) u ξ := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  let ρ := exp (logDegreeRootDiscr F)
  obtain ⟨q, near⟩ : ∃ q : 𝓞 F, house ((x - ξ) / a - q : F) ≤ ρ := by
    simpa [house_le_iff_forall_embedding] using
      exists_integer_norm_sub_le (x := fun σ => σ ((x - ξ) / a : F)) (by simp)
  set w : F := (x - ξ) / a - q
  let t := x - q * a
  have t_eq : t = ξ + w * a := by simp [t, w, sub_mul, ha, ← add_sub_assoc]
  have one_le : 1 ≤ house (a : F) :=
    one_le_house_of_isIntegral a.isIntegral_coe (by simpa using ha)
  have t_le : house (t : F) ≤ Y := by
    grw [t_eq, house_add_le, house_mul_le, near, hξ, a_le]
  refine ⟨t, t_le, isShort_X (mem_singleton_self t) t_le, ⟨t, value_X t, by simp [t]⟩, ?_⟩
  calc house ((value (X t) - ξ) / a) + house ξ = house w + house ξ := by simp [t_eq, ha]
    _ ≤ 1 + ρ * house (a : F) := by grw [← one_le, near, hξ, mul_one, add_comm]
    _ ≤ Y ^ 1 := by simpa using a_le
theorem exists_approximates_pow (u : 𝓞 F ⧸ Ideal.span {a}) {ξ : F} (hξ : house ξ ≤ 1) (l : ℕ) :
    ∃ U : Finset (𝓞 F), FewSmallIntegers U l Y ∧
      ∀ i < 2 ^ l, ∃ p, Approximates U Y a l p (u ^ i) (ξ ^ i) := by
  classical
  have one_le : 1 ≤ Y := by
    grw [← a_le, ← house_nonneg, mul_zero, add_zero]
  induction l with
  | zero => exact ⟨∅, ⟨le_rfl, by simp⟩, by simpa using ⟨1, Approximates.one⟩⟩
  | succ l ih =>
    obtain ⟨U, hU, powers⟩ := ih
    obtain ⟨t, t_le, ht⟩ := exists_approximates_X ha a_le (u ^ 2 ^ l) (ξ := ξ ^ 2 ^ l)
      (house_le_iff_forall_embedding.2 fun σ => by
        rw [map_pow, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) ((norm_embedding_le_house ξ σ).trans hξ))
    refine ⟨U ∪ {t}, hU.union ⟨le_rfl, by simpa⟩, fun i hi => ?_⟩
    obtain lt | le := lt_or_ge i (2 ^ l)
    · exact (powers i lt).imp fun p hp => hp.mono one_le l.le_succ subset_union_left
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨p, hp⟩ := powers i (by omega)
    rw [pow_add, pow_add]
    exact ⟨p * X t, (hp.mono one_le le_rfl (by simp)).mul (ht.mono one_le le_rfl (by simp))⟩
theorem exists_eq_value_add_mul {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ G : Finset (𝓞 F), FewSmallIntegers G ((l + 2) * l) Y ∧
      ∀ x : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, x = value c + a * q := by
  classical
  obtain ⟨g, generates⟩ :=
    exists_generators_mod_ideal hl (I := .span {a}) (by simpa using ha)
  choose U hU powers using fun j =>
    exists_approximates_pow ha a_le (g j) (ξ := 0) (by simp [house]) l
  choose p hp using fun j (i : Fin (2 ^ l)) => powers j i i.2
  choose y value_eq congruent using fun j i => (hp j i).congruent
  let G := univ.biUnion U
  have hG : FewSmallIntegers G ((l + 2) * l) Y :=
    { card_le := by grw [card_biUnion_le_card_mul _ _ l fun j _ => (hU j).card_le, card_fin]
      house_le x hx := (mem_biUnion.1 hx).elim fun j hj => (hU j).house_le x hj.2 }
  refine ⟨G, hG, fun x => ?_⟩
  obtain ⟨r, hr, near⟩ := generates x
  have degree (j) : (minpoly ℤ (g j)).natDegree ≤ 2 ^ l := by
    grw [minpoly.natDegree_le, RingOfIntegers.rank, hl]
  obtain ⟨z, rfl⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (Algebra.mem_span_prod_pow degree hr)
  obtain ⟨q, eq⟩ : a ∣ x - ∑ e, z e • ∏ j, y j (e j) := by
    simpa [← Ideal.Quotient.eq_zero_iff_dvd, congruent] using Ideal.Quotient.eq_zero_iff_mem.2 near
  have mem (e : Fin (l + 2) → Fin (2 ^ l)) :
      ∏ j, p j (e j) ∈ ofDegreeLE ℤ G ((l + 2) * l) := by
    simpa using SetLike.prod_mem_graded _ (fun _ => l) _ (F := univ) fun j hj =>
      ofDegreeLE_mono (hp j (e j)).short.mem le_rfl (subset_biUnion_of_mem U hj)
  refine ⟨∑ e, z e • ∏ j, p j (e j), sum_mem fun e _ => zsmul_mem (mem e) _, q, ?_⟩
  simp [value_eq, eq_add_of_sub_eq' eq]
theorem exists_one_mem_smallMultipleSpan (large : BoundsDegreeDiscr F Y) {r : ℕ}
    (hr : 2 * finrank ℚ F ≤ 2 ^ r) (hk : 3 * r + 7 ≤ k) :
    ∃ U : Finset (𝓞 F), FewSmallIntegers U r Y ∧ 1 ∈ smallMultipleSpan U Y a k := by
  have one_le := large.one_le
  have le_pow : Y ≤ Y ^ (r + 3) := le_self_pow₀ one_le (by omega)
  have mul_log_le : finrank ℚ F * log (house (a : F)) ≤ Y := by
    have nonneg := house_nonneg (a : F)
    grw [log_le_self nonneg]
    nlinarith [a_le, hundred_mul_finrank_le_exp F]
  obtain ⟨H, coprime, lt_H, H_le⟩ : ∃ H : ℕ, IsCoprime (H : 𝓞 F) a ∧
      (H : ℝ) ∈ Set.Ioc (Y ^ (r + 3)) ((Y ^ (r + 3)) ^ 2) :=
    exists_isCoprime_mem_Ioc ha le_rfl (large.hundred_le.trans le_pow) (mul_log_le.trans le_pow)
  rw [← pow_mul] at H_le
  have pos : 0 < H := Nat.cast_pos.1 (lt_H.trans' (by positivity))
  obtain ⟨u, inverse⟩ : ∃ u : 𝓞 F ⧸ Ideal.span {a}, H * u = 1 := by
    simpa [isCoprime_zero_right, isUnit_iff_exists_inv] using
      coprime.map (Ideal.Quotient.mk (.span {a}))
  have inv_le : house (H : F)⁻¹ ≤ 1 := by
    simp [house_le_iff_forall_embedding, inv_le_one_of_one_le₀, pos.nat_succ_le]
  obtain ⟨U, hU, powers⟩ := exists_approximates_pow ha a_le u inv_le r
  choose! p hp using powers
  refine ⟨U, hU, ?_⟩
  set N := smallMultipleSpan U Y a k
  have short (i : Fin (2 * finrank ℚ F)) : IsShort ℤ U Y r (p i) := (hp i (by omega)).short
  have congruent (i : Fin (2 * finrank ℚ F)) : p i ≡ (H : ℚ)⁻¹ ^ (i : ℕ) • 1 [SMOD N] :=
    smodEq_inv_pow large.two_le ha inverse pos H_le (fun i _ => hp i (by omega)) (by omega)
  obtain ⟨c, c_ne, c_le, value_eq⟩ := exists_value_sum_zsmul_eq_zero large short
  have relation_mem : ∑ i, c i • p i ∈ N := Submodule.subset_span
    ⟨(isShort_sum_zsmul large short c_le).mono one_le, 0, by simpa using value_eq,
      by simpa [house] using by positivity⟩
  let κ := ∑ i : Fin (2 * finrank ℚ F), c i * (H : ℚ)⁻¹ ^ (i : ℕ)
  have constant_mem : κ • 1 ∈ N := SModEq.zero.1 <|
    calc κ • 1 ≡ ∑ i, c i • p i [SMOD N] := by
          simp only [κ, sum_smul, mul_smul, ← Int.cast_smul_eq_zsmul ℚ]
          exact SModEq.sum fun i _ => (congruent i).symm.smul _
      _ ≡ 0 [SMOD N] := SModEq.zero.2 relation_mem
  have ne_zero : κ ≠ 0 :=
    mt (eq_zero_of_sum_mul_inv_pow_eq_zero pos fun i => mod_cast (c_le i).trans_lt lt_H) c_ne
  exact (N.smul_mem_iff ne_zero).1 constant_mem
end WittVanishing
end
end
end

section
section
open NumberField Module Finset MvPolynomial SetLike
noncomputable section
namespace WittVanishing.IntegerVarPolynomial
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {j k k' n n' : ℕ}
  {Θ Θ' Γ : IntegerVarPolynomial F}
def shortRelationSpan (S : Finset (𝓞 F)) (Y : ℝ) (n k : ℕ) : Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {c | IsShort ℤ S Y k c ∧ c ∈ vanishingIdealAt ^ n}
theorem shortRelationSpan_mono (hY : 1 ≤ Y) (hn : n' ≤ n) (hk : k ≤ k') :
    shortRelationSpan S Y n k ≤ shortRelationSpan S Y n' k' :=
  Submodule.span_mono fun _ ⟨short, vanishes⟩ =>
    ⟨short.mono hY hk, Ideal.pow_le_pow_right hn vanishes⟩
theorem mul_mem_shortRelationSpan (h : Θ ∈ shortRelationSpan S Y n k)
    (h' : Θ' ∈ shortRelationSpan S Y n' k') :
    Θ * Θ' ∈ shortRelationSpan S Y (n + n') (k + k') := by
  refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_))
    (Submodule.mul_mem_mul h h')
  rintro _ ⟨c, ⟨short, vanishes⟩, c', ⟨short', vanishes'⟩, rfl⟩
  exact ⟨short.mul short',
    (pow_add vanishingIdealAt n n').ge (Ideal.mul_mem_mul vanishes vanishes')⟩
omit [NumberField F] in
theorem taylor_mem_ofDegreeLE (hΘ : Θ ∈ ofDegreeLE F S j) : taylor (↑) Θ ∈ ofDegreeLE F S j :=
  map_mem_of_mem_ofDegreeLE (taylor _).toAlgHom (fun _ _ le _ h => ofDegreeLE_mono h le)
    (fun x hx => by simpa using add_mem (X_mem_ofDegreeLE hx) (C_mem_ofDegreeLE (x : F))) hΘ
theorem exists_near_of_mem_shortRelationSpan (hY : 0 ≤ Y) (hΘ : Θ ∈ shortRelationSpan S Y n k) :
    ∃ c ∈ ofDegreeLE ℤ S k,
      c ∈ vanishingIdealAt ^ n ∧ houseNorm (Θ - c) ≤ (#S + 1) ^ k * Y ^ k := by
  have le : shortRelationSpan S Y n k ≤ ofDegreeLE ℚ S k :=
    Submodule.span_le.2 fun c hc => mem_ofDegreeLE_of_tower ℚ hc.1.mem
  unfold shortRelationSpan at le
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨θ, card_le, hθ, rfl⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.1 hΘ
  have error_le (v) (hv : v ∈ θ.support) : houseNorm (θ v • v - ⌊θ v⌋ • v) ≤ Y ^ k := by
    have fract_le : house (algebraMap ℚ F (Int.fract (θ v))) ≤ 1 := by
      simp [house_le_iff_forall_embedding, Int.abs_fract, (Int.fract_lt_one _).le]
    grw [← Int.cast_smul_eq_zsmul ℚ, ← sub_smul, houseNorm_smul_le, Int.self_sub_floor, fract_le,
      one_mul, (hθ hv).1.norm_le]
  refine ⟨∑ v ∈ θ.support, ⌊θ v⌋ • v, sum_mem fun v hv => zsmul_mem (hθ hv).1.mem _,
    sum_mem fun v hv => zsmul_mem (hθ hv).2 _, ?_⟩
  grw [Finsupp.sum, ← sum_sub_distrib, houseNorm_sum_le, sum_le_card_nsmul _ _ _ error_le,
    nsmul_eq_mul, card_le, Submodule.finrank_mono le, finrank_ofDegreeLE_le]
  simp
variable (large : BoundsDegreeDiscr F Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y)
  (separates : SeparatesConjugates Γ) (Γ_short : IsShort (𝓞 F) S Y k (Γ ^ n))
include large hS separates Γ_short
theorem trace_mul_mem_shortRelationSpan (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE F S j) : trace (Θ * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) := by
  let P := taylor (↑) Θ
  have support : P.support ⊆ exponents S j := (mem_ofDegreeLE.1 (taylor_mem_ofDegreeLE hΘ)).1
  have order (m) (lt : m.degree < n) : m ∉ P.support :=
    notMem_support_iff.2 (mem_ker_eval_pow_iff.1 vanishes m lt)
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  let M (m) := (taylor ((↑) : 𝓞 F → F)).symm.toAlgHom (monomial m 1)
  have expand : Θ = ∑ m ∈ P.support, ∑ i, b.repr (P.coeff m) i • b i • M m := by
    simp only [← smul_assoc, ← sum_smul, b.sum_repr]
    simp [← map_smul, ← map_sum, M, P]
  have factor_short (x) (hx : x ∈ S) : IsShort (𝓞 F) S Y 2 (X x - C (x : F)) :=
    (isShort_X hx (hS x hx)).sub large.two_le
      (isShort_C (k := 1) (z := x) (by simpa using hS x hx))
  have term_mem {m} (hm : m ∈ P.support) (i) :
      trace (b i • M m * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) := by
    have power : IsShort (𝓞 F) S Y (j * 2) (M m) :=
      isShort_map_monomial large.one_le (hm := support hm) (by simpa using factor_short)
    have short : IsShort (𝓞 F) S Y (1 + j * 2) (b i • M m) :=
      power.smul (z := ⟨b i, (hb i).1⟩) (by simpa using! (hb i).2.trans large.field_le)
    have high : b i • M m ∈ vanishingIdealAt ^ n := Submodule.smul_of_tower_mem _ _ <|
      mem_ker_eval_pow_iff.2 fun α lt ↦ by
        classical simp [M, coeff_monomial, ne_of_mem_of_not_mem hm (order α lt)]
    have near : trace (b i • M m * Γ ^ n) - b i • M m * Γ ^ n ∈ vanishingIdealAt ^ n :=
      separates.trace_sub_mem_of_pow_dvd (dvd_mul_left ..)
    exact Submodule.subset_span ⟨((short.mul Γ_short).trace large).mono large.one_le,
      (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ high)).1 near⟩
  rw [expand]
  simp only [sum_mul, map_sum, smul_mul_assoc (_ : ℚ), map_smul]
  exact sum_mem fun m hm => sum_mem fun i _ => Submodule.smul_mem _ _ (term_mem hm i)
theorem mem_shortRelationSpan_of_one_mem_smallMultipleSpan (hn : 0 < n)
    (small : 1 ∈ smallMultipleSpan S Y (value (Γ ^ n)) k) (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE ℚ S j) : Θ ∈ shortRelationSpan S Y n (2 * j + n * (2 * k + 2)) := by
  let traces := trace ∘ₗ (LinearMap.toSpanSingleton F _ (Γ ^ n)).restrictScalars ℚ
  have le : smallMultipleSpan S Y (value (Γ ^ n)) k ≤
      shortRelationSpan S Y 1 (2 * k + 2) ⊔ traces.range := by
    refine Submodule.span_le.2 fun p ⟨hp, q, value_p, q_le⟩ => ?_
    have short : IsShort ℤ S Y (2 * k + 2) (p - trace (q • Γ ^ n)) :=
      hp.sub large.two_le ((Γ_short.smul q_le).trace large)
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span
      ⟨short, by simp [value_p, separates.value_trace_smul_pow hn]⟩, _, ⟨q, rfl⟩, sub_add_cancel ..⟩
  obtain ⟨ρ, hρ, _, ⟨q, rfl⟩, one_eq : ρ + trace (q • Γ ^ n) = 1⟩ := Submodule.mem_sup.1 (le small)
  have split : Θ * ρ + trace (q • Θ * Γ ^ n) = Θ := by
    rw [smul_mul_assoc, ← mul_smul_comm, trace_mul hΘ, ← mul_add, one_eq, mul_one]
  have trace_mem : trace (q • Θ * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) :=
    trace_mul_mem_shortRelationSpan large hS separates Γ_short
      (Submodule.smul_of_tower_mem _ q vanishes)
      (Submodule.smul_mem _ q (mem_ofDegreeLE_of_tower F hΘ))
  suffices ∀ i ≤ n, Θ ∈ shortRelationSpan S Y i (2 * j + i * (2 * k + 2)) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    refine Submodule.span_mono (Set.image_subset_iff.2 fun m hm => ?_) hΘ
    exact ⟨(isShort_monomial large.one_le hS hm).mono large.one_le, by simp⟩
  | succ i ih =>
    simpa only [split, add_one_mul i, ← add_assoc] using
      add_mem (mul_mem_shortRelationSpan (ih (by omega)) hρ)
        (shortRelationSpan_mono large.one_le hi (by omega) trace_mem)
end WittVanishing.IntegerVarPolynomial
end
end

section
open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem exists_int_interpolant_near_rat_interpolant {S₀ : Finset (𝓞 F)} {Y : ℝ}
    {Γ : IntegerVarPolynomial F} {i j k K l : ℕ} (large : BoundsDegreeDiscr F Y)
    (hS₀ : FewSmallIntegers S₀ i Y)
    (Γ_short : IsShort (𝓞 F) S₀ Y j (Γ ^ n)) (separates : SeparatesConjugates Γ)
    (value_ne : value Γ ≠ 0) (hn : 0 < n) (hl : finrank ℚ F ≤ 2 ^ l) (level_lt : j + 1 < k)
    (card_lt : i + (l + 3) ^ 2 < k) (le_K : 8 * n * k ≤ K) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S k (Y ^ k) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      ∀ p ∈ ofDegreeLE ℚ S₀ k, p.Interpolates (↑) n x →
        ∃ c ∈ ofDegreeLE ℤ S K, c.Interpolates (↑) n x ∧ houseNorm (p - c) ≤ (Y ^ k) ^ (2 * K) := by
  classical
  obtain ⟨a, value_eq⟩ : ∃ a : 𝓞 F, a = value (Γ ^ n) := exists_coe_eq_value Γ_short.mem
  have one_le := large.one_le
  have le_pow : Y ≤ Y ^ k := le_self_pow₀ one_le level_lt.ne_bot
  have large' : BoundsDegreeDiscr F (Y ^ k) := large.mono le_pow
  have ha : a ≠ 0 := fun zero => pow_ne_zero n value_ne (by simpa [zero] using value_eq.symm)
  have a_le : 1 + exp (logDegreeRootDiscr F) * house (a : F) ≤ Y ^ k := by
    grw [value_eq, Γ_short.house_value_le, large.field_le, ← pow_succ']
    simpa using pow_add_pow_le_pow large.two_le (j := 0) (k := j + 1) (by omega)
  obtain ⟨G_level, U_level⟩ : (l + 2) * l ≤ k ∧ 3 * (l + 1) + 7 ≤ k := by constructor <;> nlinarith
  obtain ⟨G, hG : FewSmallIntegers G ((l + 2) * l) (Y ^ k),
      generates : ∀ y : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, y = value c + a * q⟩ :=
    exists_eq_value_add_mul ha a_le hl
  obtain ⟨U, hU : FewSmallIntegers U (l + 1) (Y ^ k),
      small : 1 ∈ smallMultipleSpan U (Y ^ k) a k⟩ :=
    exists_one_mem_smallMultipleSpan ha a_le large' (by omega) U_level
  rw [value_eq] at generates small
  let S := S₀ ∪ G ∪ U
  obtain ⟨S₀_subset, G_subset⟩ : S₀ ⊆ S ∧ G ⊆ S := union_subset_iff.1 subset_union_left
  have card_le : i + (l + 2) * l + (l + 1) ≤ k := by linarith
  have few : FewSmallIntegers S k (Y ^ k) :=
    (((hS₀.mono le_rfl le_pow).union hG).union hU).mono card_le le_rfl
  have short : IsShort (𝓞 F) S (Y ^ k) k (Γ ^ n) := Γ_short.mono one_le (by omega) S₀_subset le_pow
  have one_mem : 1 ∈ smallMultipleSpan S (Y ^ k) (value (Γ ^ n)) k :=
    smallMultipleSpan_mono large'.one_le subset_union_right small
  have values (y : 𝓞 F) : ∃ c ∈ ofDegreeLE ℤ S k, value c = y := by
    obtain ⟨c, hc, q, y_eq⟩ := generates y
    refine ⟨c + trace (q • Γ ^ n), add_mem (ofDegreeLE_mono hc G_level G_subset)
      (trace_mem_ofDegreeLE_int (Submodule.smul_mem _ q short.mem)), ?_⟩
    rw [map_add, separates.value_trace_smul_pow hn, y_eq]
  refine ⟨S, few, fun x hx p hp p_near => ?_⟩
  obtain ⟨c, hc, c_near⟩ : ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x :=
    hx.exists_mem_ofDegreeLE values
  have sub_vanishes : p - c ∈ vanishingIdealAt ^ n := by simpa using! sub_mem p_near c_near
  have degree_le : p - c ∈ ofDegreeLE ℚ S (2 * n * k) :=
    sub_mem (ofDegreeLE_mono hp (by nlinarith) S₀_subset) (mem_ofDegreeLE_of_tower ℚ hc)
  have relation : p - c ∈ shortRelationSpan S (Y ^ k) n K :=
    have level_le : 2 * (2 * n * k) + n * (2 * k + 2) ≤ K := by nlinarith [level_lt.pos]
    shortRelationSpan_mono large'.one_le le_rfl level_le <|
      mem_shortRelationSpan_of_one_mem_smallMultipleSpan large' few.house_le separates short hn
        one_mem sub_vanishes degree_le
  obtain ⟨q, hq, vanishes, q_near⟩ : ∃ q ∈ ofDegreeLE ℤ S K,
      q ∈ vanishingIdealAt ^ n ∧ houseNorm (p - c - q) ≤ (#S + 1) ^ K * (Y ^ k) ^ K :=
    exists_near_of_mem_shortRelationSpan (by positivity) relation
  exact ⟨c + q, add_mem (ofDegreeLE_mono hc (by linarith)) hq,
    by simpa [Interpolates, add_sub_right_comm] using add_mem c_near vanishes,
    by grw [← sub_sub, q_near, few.card_le, large.add_one_le_pow k, two_mul, pow_add]⟩
theorem exists_small_interpolant_of_isCriticalValue (hn : 0 < n) {r : ℕ} {y : ℝ}
    (hr : log (finrank ℚ F) ≤ r) (le_r : 1000 * n ≤ r)
    (hy : 2 * r ^ 9 * logDegreeRootDiscr F ≤ y) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (r ^ 3) (exp y) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      HasInterpolantIn S n (r ^ 4) x (3 ^ r ^ 3 * house (x : F) + exp y) := by
  let X := exp (logDegreeRootDiscr F)
  have h : BoundsDegreeDiscr F X := ⟨le_rfl⟩
  have le_pow : finrank ℚ F ≤ 2 ^ (2 * r) :=
    mod_cast (le_exp_of_log_le hr).trans (Real.exp_le_two_pow (by simp))
  have le_sq : 1000 * r ≤ r ^ 2 := by nlinarith
  have le_cube : 1000 * n * r ^ 2 ≤ r ^ 3 := by grw [le_r, ← pow_succ']
  obtain ⟨S₀, few₀, frame⟩ := h.exists_finset_rat_approx_houseNorm_le le_pow
  have card₀ : #S₀ ≤ 2 * (2 * r) := few₀.card_le
  have large : BoundsDegreeDiscr F (X ^ r ^ 2) := h.mono (le_self_pow₀ h.one_le (by omega))
  have hS₀ : FewSmallIntegers S₀ (2 * (2 * r)) (X ^ r ^ 2) :=
    few₀.mono le_rfl (pow_le_pow_right₀ h.one_le (by omega))
  have rational (P) (hP : P ∈ ofDegreeLE F S₀ 1) :
      ∃ p ∈ ofDegreeLE ℚ S₀ (37 * r), p - P ∈ vanishingIdealAt ^ 2 :=
    (frame (by omega) P hP).imp fun _ => .imp_right And.left
  obtain ⟨Γ, Γ_short, separates, value_ne⟩ := exists_bezoutian large hS₀.house_le rational
  have level_lt : n * (#S₀ * (3 * (37 * r) + 4 + #S₀)) + 1 < r ^ 3 :=
    calc _ ≤ n * (4 * r * (116 * r)) + 1 := by gcongr <;> omega
      _ < r ^ 3 := by linarith [Nat.mul_pos hn (show 0 < r ^ 2 by omega)]
  have few : 2 * (2 * r) + (2 * r + 3) ^ 2 < r ^ 3 := by nlinarith
  have degree_le : 8 * n * r ^ 3 ≤ r ^ 4 := by grw [show 8 * n ≤ r by omega, ← pow_succ']
  obtain ⟨S, hS, rounding⟩ := exists_int_interpolant_near_rat_interpolant large hS₀
    (Γ_short.pow n) separates value_ne hn le_pow level_lt few degree_le
  have error_le : ((X ^ r ^ 2) ^ r ^ 3) ^ (2 * r ^ 4) ≤ exp y := by
    simp only [X, ← exp_nat_mul, exp_le_exp]
    push_cast
    linarith
  refine ⟨S, hS.mono le_rfl ?_, fun x hx => ?_⟩
  · exact (le_self_pow₀ (one_le_pow₀ large.one_le) (by simp; omega)).trans error_le
  have frame_le : (n + 1) ^ 2 * (2 * (2 * r) + 2) ≤ r ^ 3 :=
    calc _ ≤ 2 * n * r * (5 * r) := by grw [sq]; gcongr <;> omega
      _ ≤ r ^ 3 := by linarith
  obtain ⟨p, hp, p_near, p_le⟩ := frame frame_le (C x) (C_mem_ofDegreeLE (x : F))
  obtain ⟨c, hc, c_near, close⟩ := rounding x hx p hp p_near
  exact ⟨c, hc, c_near,
    by grw [le_map_add_map_sub' houseNorm c p, p_le, close, error_le, houseNorm_C]⟩
end WittVanishing
end
end
end

section
open NumberField Real Module WittVanishing WittVanishing.OrderWithModulus
open WittVanishing.IntegerVarPolynomial
open OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
theorem OMA.solution : OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro F fk nk
  apply (interpolation F).choose_spec.mpr
  intro D n L y hn hr le hy
  obtain ⟨m, ne, size_le, flat⟩ := (criticalValues F n).exists_ne_zero_mul_mem
  replace size_le : house (m : F) ≤ exp ((n ^ 2 + 1) * logDegreeRootDiscr F) := by
    grw [size_le, minkowskiThreshold, placeAverage_modulusSize_criticalValues_le,
      log_rootDiscr_le_logDegreeRootDiscr, add_one_mul, add_comm]
  obtain ⟨s, few, presents⟩ := exists_small_interpolant_of_isCriticalValue (F := F) hn hr le hy
  refine ⟨m, ne, size_le, s, few.card_le, few.house_le, fun x => ?_⟩
  obtain ⟨c, hc, hi, hsize⟩ := presents (m * x) (flat x)
  rw [houseNorm_apply] at hsize
  exact ⟨c, hc, hi, hsize⟩
end
