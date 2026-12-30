import OMAReductions.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1
/-
根据 OpenAI 的 openai/math (0364b3e06d1c3b91010358658966a9ae79491f15) 中
OAI/Analysis/CircleDomains 的证明移植，合并模块，重新组织引理并适配 v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section Work
open Set Function Filter MeasureTheory
open scoped Topology
namespace OMA.S_arxiv_2603_15098
section Group
open scoped Manifold ContDiff
def bt : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    volume (f '' {z | fderiv ℝ f z = 0}) = 0
end Group
end S_arxiv_2603_15098
namespace StableBernstein.W30
section Group
open scoped ContDiff BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem bhy (g : ℝ → ℝ) (s : Set ℝ) (a b : ℝ)
    (n : ℕ) (nb : ∀ k : ℕ, 1 ≤ k → k ≤ n → iteratedDerivWithin k g s a = 0) :
    taylorWithinEval g n s a b = g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [taylorWithinEval_succ, ih (fun k hk hkn => nb k hk (by omega)),
      nb (n + 1) (by omega) le_rfl]
    simp
theorem a1b {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (x v : E) (t : ℝ) (ht : x + t • v ∈ U) (k : ℕ) (hk : k ≤ 7) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let S : Set E := (fun z : E => x + z) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_const.add continuous_id)
  have hLS : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hs : ContDiffOn ℝ 7 (fun z : E => f (x + z)) S :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have htS : L t ∈ S := ht
  have h := L.iteratedFDerivWithin_comp_right hs hS.uniqueDiffOn
    hLS.uniqueDiffOn htS (i := k) (by exact_mod_cast hk)
  rw [(iteratedFDerivWithin_of_isOpen k hLS) htS,
    (iteratedFDerivWithin_of_isOpen k hS) htS] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [Function.comp_def, L, iteratedFDeriv_comp_add_left,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    congrArg (fun T => T (fun _ : Fin k => (1 : ℝ))) h
set_option maxHeartbeats 480000 in
theorem aIh {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (x y : E) (nT : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) (C : ℝ)
    (nb : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 := by
  let g : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hga (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 7 g t :=
    (hf.contDiffAt (hU.mem_nhds (nT t ht))).comp t
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt)
  have hg : ContDiffOn ℝ 7 g (Icc (0 : ℝ) 1) :=
    fun t ht => (hga t ht).contDiffWithinAt
  have hd (k : ℕ) (hk : k ≤ 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k g (Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ k f (x + t • (y - x)) (fun _ => y - x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hga t ht).of_le (by exact_mod_cast hk)) ht]
    exact a1b hU hf x (y - x) t (nT t ht) k hk
  have hp : taylorWithinEval g 6 (Icc (0 : ℝ) 1) 0 1 = g 0 := by
    apply bhy
    intro k hk hk6
    rw [hd k (by omega) 0 (by simp)]
    simpa using congrArg (fun T => T (fun _ : Fin k => y - x)) (nb k hk hk6)
  have hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 7 g (Icc (0 : ℝ) 1) t‖ ≤ C * ‖y - x‖ ^ 7 := by
    intro t ht
    rw [hd 7 le_rfl t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ * ‖y - x‖ ^ 7 := by
        simpa using (iteratedFDeriv ℝ 7 f (x + t • (y - x))).le_opNorm
          (fun _ : Fin 7 => y - x)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound t ht) (pow_nonneg (norm_nonneg _) _)
  have h := taylor_mean_remainder_bound (f := g) (n := 6)
    (a := 0) (b := 1) (x := 1) (C := C * ‖y - x‖ ^ 7)
    zero_le_one hg (by simp) hC
  rw [hp] at h
  simpa [g, Real.norm_eq_abs, Nat.factorial] using h
theorem aIg {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (C : ℝ) (nb : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  aIh hU hf x y
    (fun _parameter ht => hsU (hs.add_smul_sub_mem hx hy ht)) C nb fun _parameter ht =>
      hbound _ (hs.add_smul_sub_mem hx hy ht)
end Group
section Group
open scoped ContDiff NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem be8 {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s K : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) (hKs : K ⊆ s)
    (nb : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    HolderOnWith ⟨C / 720, div_nonneg hC (by norm_num)⟩ 7 f K := by
  intro x hx y hy
  have h := aIg hU hf hs hsU (hKs hx) (hKs hy) C (nb x hx) hbound
  have hd : dist (f x) (f y) ≤ (C / 720) * dist x y ^ 7 := by
    simpa [Real.dist_eq, dist_eq_norm, abs_sub_comm, norm_sub_rev,
      div_mul_eq_mul_div] using h
  have he := ENNReal.ofReal_le_ofReal hd
  have agk : 0 ≤ C / 720 := div_nonneg hC (by norm_num)
  rw [ENNReal.ofReal_mul agk, ENNReal.ofReal_pow dist_nonneg,
    ENNReal.ofReal_eq_coe_nnreal agk] at he
  simpa only [edist_dist, NNReal.coe_ofNat, ENNReal.rpow_natCast, ENNReal.rpow_ofNat,
    NNReal.mk] using he
theorem bjk [FiniteDimensional ℝ E]
    (qW : (Module.finrank ℝ E : ℝ) < 7) {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s K : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) (hKs : K ⊆ s)
    (nb : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    volume (f '' K) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hH := (be8 hU hf hs hsU hKs nb C hC hbound).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ≥0) < 7) (d := 1) (by norm_num)
  have hzero : (Measure.hausdorffMeasure 7 : Measure E) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (E := E) (d := 7)
      qW
  have hz : volume (f '' K) ≤ 0 := by
    simpa [MeasureTheory.hausdorffMeasure_real, hzero] using hH
  exact le_antisymm hz zero_le
theorem aAN [FiniteDimensional ℝ E]
    (qW : (Module.finrank ℝ E : ℝ) < 7)
    {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (hKU : K ⊆ U)
    (nb : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    {x : E} (hx : x ∈ K) :
    ∃ r : ℝ, 0 < r ∧ volume (f '' (K ∩ Metric.ball x r)) = 0 := by
  let C : ℝ := ‖iteratedFDeriv ℝ 7 f x‖ + 1
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
  have hc : ContinuousAt (fun z => ‖iteratedFDeriv ℝ 7 f z‖) x :=
    ((hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by norm_num)).norm
  have he : {z : E | ‖iteratedFDeriv ℝ 7 f z‖ < C} ∈ 𝓝 x :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, bV⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds (hKU hx)) he)
  refine ⟨r, hr, ?_⟩
  apply bjk qW hU hf (convex_ball x r)
    (fun _ hz => (bV hz).1) inter_subset_right
    (fun z hz => nb z hz.1) C hC
  intro z hz
  exact (bV hz).2.le
end Group
end StableBernstein.W30
namespace Bernstein.Sard
section Group
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem aoi [FiniteDimensional ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) : L.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  exact L.toLinearMap.surjective (fun h => hL (ContinuousLinearMap.coe_injective h))
theorem bda (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    Module.finrank ℝ L.ker + 1 = Module.finrank ℝ E := by
  have hd := L.toLinearMap.finrank_range_add_finrank_ker
  have hr := aoi L hL
  change L.toLinearMap.range = ⊤ at hr
  rw [hr] at hd
  simpa only [finrank_top, Module.finrank_self, Nat.add_comm] using hd
set_option maxHeartbeats 480000 in
theorem aF4 (U : Set E) (hU : IsOpen U)
    (h : E → ℝ) (hh : ContDiffOn ℝ ∞ h U) (a : E) (ha : a ∈ U)
    (_ha0 : h a = 0) (fF : fderiv ℝ h a ≠ 0) :
    ∃ (V : Set E) (W : Set (fderiv ℝ h a).ker)
      (ψ : (fderiv ℝ h a).ker → E) (q : E → (fderiv ℝ h a).ker),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧ MapsTo ψ W U ∧
      (∀ t ∈ W, h (ψ t) = 0 ∧ q (ψ t) = t) ∧
      (∀ x ∈ V, h x = 0 → q x ∈ W ∧ ψ (q x) = x) := by
  let L := fderiv ℝ h a
  have hr : L.range = ⊤ := aoi L fF
  have hs : HasStrictFDerivAt h L a :=
    (hh.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt (by simp)
  let agV := L.ker_closedComplemented_of_finiteDimensional_range
  let P : E →L[ℝ] L.ker := Classical.choose agV
  let φ := hs.implicitFunctionDataOfComplemented h L hr agV
  let e := φ.toOpenPartialHomeomorph
  have hae : a ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hg : ContDiffOn ℝ ∞ φ.prodFun U := by
    change ContDiffOn ℝ ∞ (fun x => (h x, P (x - a))) U
    exact hh.prodMk
      ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hcg : ContinuousAt (fderiv ℝ φ.prodFun) a :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds ha)
  obtain ⟨e₀, Tm⟩ := φ.isInvertible_fderiv_prodFun
  have aO : φ.pt = a := rfl
  have eb : {x : E | ∃ A : E ≃L[ℝ] (ℝ × L.ker),
      (A : E →L[ℝ] (ℝ × L.ker)) = fderiv ℝ φ.prodFun x} ∈ 𝓝 a := by
    have H : Set.range ((↑) : (E ≃L[ℝ] (ℝ × L.ker)) →
        E →L[ℝ] (ℝ × L.ker)) ∈ 𝓝 (fderiv ℝ φ.prodFun a) := by
      simpa only [Tm, aO] using e₀.nhds
    exact hcg.preimage_mem_nhds H
  have aQ6 : {x : E | x ∈ U ∧ x ∈ e.source ∧
      ∃ A : E ≃L[ℝ] (ℝ × L.ker),
        (A : E →L[ℝ] (ℝ × L.ker)) = fderiv ℝ φ.prodFun x} ∈ 𝓝 a :=
    inter_mem (hU.mem_nhds ha) (inter_mem (e.open_source.mem_nhds hae) eb)
  obtain ⟨V, hVs, hV, haV⟩ := mem_nhds_iff.mp aQ6
  have hVU : V ⊆ U := fun x hx => (hVs hx).1
  have hVe : V ⊆ e.source := fun x hx => (hVs hx).2.1
  let T := e.target ∩ e.symm ⁻¹' V
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hV
  have aLf : ContDiffOn ℝ ∞ e.symm T := by
    intro p hp
    obtain ⟨A, hA⟩ := (hVs hp.2).2.2
    have hd : HasFDerivAt e (A : E →L[ℝ] (ℝ × L.ker)) (e.symm p) := by
      rw [hA]
      exact ((hg.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hVU hp.2))).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm p) :=
      hg.contDiffAt (hU.mem_nhds (hVU hp.2))
    exact (e.contDiffAt_symm hp.1 hd hc).contDiffWithinAt
  let W : Set L.ker := (fun t : L.ker => ((0 : ℝ), t)) ⁻¹' T
  let ψ : L.ker → E := fun t => e.symm (0, t)
  let q : E → L.ker := fun x => (e x).2
  have hW : IsOpen W := hT.preimage (continuous_const.prodMk continuous_id)
  have hψ : ContDiffOn ℝ ∞ ψ W :=
    aLf.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ ht => ht)
  refine ⟨V, W, ψ, q, hV, haV, hVU, hW, hψ, ?_, ?_, ?_⟩
  · intro t ht
    exact hVU ht.2
  · intro t ht
    have hi := e.right_inv ht.1
    constructor
    · have fh := congrArg Prod.fst hi
      change h (ψ t) = 0 at fh
      exact fh
    · change (e (e.symm (0, t))).2 = t
      rw [hi]
  · intro x hx hx0
    have rK : e x = (0, (e x).2) := by
      apply Prod.ext
      · change h x = 0
        exact hx0
      · rfl
    have ht : (0, (e x).2) ∈ T := by
      rw [← rK]
      refine ⟨e.map_source (hVe hx), ?_⟩
      change e.symm (e x) ∈ V
      rw [e.left_inv (hVe hx)]
      exact hx
    refine ⟨ht, ?_⟩
    change e.symm (0, (e x).2) = x
    rw [← rK, e.left_inv (hVe hx)]
end Group
section Group
open scoped ContDiff
theorem bdO {E K : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (U : Set E) (hU : IsOpen U) (W : Set K) (hW : IsOpen W)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (ψ : K → E) (hψ : ContDiffOn ℝ ∞ ψ W) (bn : MapsTo ψ W U)
    {t : K} (ht : t ∈ W) (hzero : fderiv ℝ f (ψ t) = 0) :
    fderiv ℝ (f ∘ ψ) t = 0 := by
  have hdf := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (bn ht))
  have CN := (hψ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ht)
  rw [fderiv_comp t hdf CN, hzero, ContinuousLinearMap.zero_comp]
end Group
section Group
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem bdb
    (U : Set E) (hU : IsOpen U) (f h : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (S : Set E) (qV : ∀ x ∈ S, fderiv ℝ f x = 0)
    (a9 : ∀ x ∈ S, h x = 0) (a : E) (haU : a ∈ U) (haS : a ∈ S)
    (fF : fderiv ℝ h a ≠ 0)
    (lowerSard : ∀ W : Set (fderiv ℝ h a).ker, IsOpen W →
      ∀ g : (fderiv ℝ h a).ker → ℝ, ContDiffOn ℝ ∞ g W →
        volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ volume (f '' (S ∩ V)) = 0 := by
  obtain ⟨V, W, ψ, q, hV, haV, hVU, hW, hψ, bn, _, ni⟩ :=
    aF4 U hU h hh a haU (a9 a haS) fF
  refine ⟨V, hV, haV, hVU, ?_⟩
  have hsm : ContDiffOn ℝ ∞ (f ∘ ψ) W := hf.comp hψ bn
  have dK := lowerSard W hW (f ∘ ψ) hsm
  apply measure_mono_null _ dK
  rintro r ⟨x, ⟨hxS, hxV⟩, hxr⟩
  obtain ⟨hqx, aiJ⟩ := ni x hxV (a9 x hxS)
  refine ⟨q x, ⟨hqx, ?_⟩, ?_⟩
  · apply bdO U hU W hW f hf ψ hψ bn hqx
    simpa only [aiJ] using qV x hxS
  · simpa only [Function.comp_apply, aiJ] using hxr
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem awA [FiniteDimensional ℝ E] [CompleteSpace E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (v : Fin k → E) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k f x v) U := by
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v
  intro x hx
  have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤ from le_top))
  exact (ev.contDiff.contDiffAt.comp x hd).contDiffWithinAt
theorem ayw
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (v : Fin k → E) (S : Set E)
    (qV : ∀ x ∈ S, fderiv ℝ f x = 0)
    (nb : ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0)
    (a : E) (haU : a ∈ U) (haS : a ∈ S)
    (fF : fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a ≠ 0)
    (lowerSard : ∀ W : Set (fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a).ker,
      IsOpen W → ∀ g : (fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a).ker → ℝ,
      ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ volume (f '' (S ∩ V)) = 0 := by
  apply bdb U hU f
    (fun x => iteratedFDeriv ℝ k f x v) hf
    (awA U hU f hf k v) S qV
    (fun x hx => by rw [nb x hx]; rfl) a haU haS fF lowerSard
end Group
section Group
open scoped ContDiff
theorem aE7
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (a : E) (ha : a ∈ U) (k : ℕ)
    (hne : iteratedFDeriv ℝ (k + 1) f a ≠ 0) :
    ∃ v : Fin k → E, fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a ≠ 0 := by
  by_contra L9
  push Not at L9
  apply hne
  have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) a :=
    ((hf.contDiffAt (hU.mem_nhds ha)).iteratedFDeriv_right
      (m := ∞)
      (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by simp)
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDeriv_succ_apply_left]
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail m)
  have heval : fderiv ℝ (fun x => iteratedFDeriv ℝ k f x (Fin.tail m)) a =
      ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) a) :=
    (ev.hasFDerivAt.comp a hD.hasFDerivAt).fderiv
  have hz := congrArg (fun L : E →L[ℝ] ℝ => L (m 0)) (L9 (Fin.tail m))
  rw [heval] at hz
  exact hz
theorem aiM
    {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    (f : E → ℝ) (S : Set E)
    (cd : ∀ a ∈ S, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧
      volume (f '' (S ∩ V)) = 0) : volume (f '' S) = 0 := by
  choose V hV haV dK using fun a : S => cd a a.property
  obtain ⟨C, hC, ay⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  have aq : f '' S ⊆ ⋃ a ∈ C, f '' (S ∩ V a) := by
    rintro r ⟨x, hx, hxr⟩
    have hxV : x ∈ ⋃ a : S, V a := mem_iUnion.mpr ⟨⟨x, hx⟩, haV ⟨x, hx⟩⟩
    rw [← ay] at hxV
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxV
    obtain ⟨haC, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haC, ⟨x, ⟨hx, hxa⟩, hxr⟩⟩⟩
  exact measure_mono_null aq ((measure_biUnion_null_iff hC).mpr (fun a _ => dK a))
theorem a6j
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (S : Set E) (hSU : S ⊆ U)
    (qV : ∀ x ∈ S, fderiv ℝ f x = 0)
    (nb : ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0)
    (nh : ∀ x ∈ S, iteratedFDeriv ℝ (k + 1) f x ≠ 0)
    (lowerSard : ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
      ∀ W : Set L.ker, IsOpen W → ∀ g : L.ker → ℝ,
      ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    volume (f '' S) = 0 := by
  apply aiM f S
  intro a ha
  obtain ⟨v, hv⟩ := aE7 U hU f hf a (hSU ha) k
    (nh a ha)
  obtain ⟨V, hV, haV, _, dK⟩ := ayw
    U hU f hf k v S qV nb a (hSU ha) ha hv (lowerSard _ hv)
  exact ⟨V, hV, haV, dK⟩
end Group
section Group
open Manifold
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Jh (U : Set E) (f : E → ℝ) : Set E :=
  {x | x ∈ U ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0}
def NK (U : Set E) (f : E → ℝ) (k : ℕ) : Set E :=
  {x | x ∈ U ∧ fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ k f x = 0 ∧
    iteratedFDeriv ℝ (k + 1) f x ≠ 0}
theorem ax0 (U : Set E) (f : E → ℝ) :
    {x | x ∈ U ∧ fderiv ℝ f x = 0} ⊆
      Jh U f ∪ ⋃ i : Fin 5, NK U f (i.val + 1) := by
  intro x hx
  have h1 : iteratedFDeriv ℝ 1 f x = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_one_apply, hx.2]
    rfl
  by_cases h2 : iteratedFDeriv ℝ 2 f x = 0
  · by_cases h3 : iteratedFDeriv ℝ 3 f x = 0
    · by_cases h4 : iteratedFDeriv ℝ 4 f x = 0
      · by_cases h5 : iteratedFDeriv ℝ 5 f x = 0
        · by_cases h6 : iteratedFDeriv ℝ 6 f x = 0
          · left
            refine ⟨hx.1, ?_⟩
            intro k hk1 hk6
            interval_cases k <;> assumption
          · right
            exact mem_iUnion.mpr ⟨⟨4, by decide⟩, hx.1, hx.2, h5, h6⟩
        · right
          exact mem_iUnion.mpr ⟨⟨3, by decide⟩, hx.1, hx.2, h4, h5⟩
      · right
        exact mem_iUnion.mpr ⟨⟨2, by decide⟩, hx.1, hx.2, h3, h4⟩
    · right
      exact mem_iUnion.mpr ⟨⟨1, by decide⟩, hx.1, hx.2, h2, h3⟩
  · right
    exact mem_iUnion.mpr ⟨⟨0, by decide⟩, hx.1, hx.2, h1, h2⟩
theorem be7 [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (qW : (Module.finrank ℝ E : ℝ) < 7)
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' Jh U f) = 0 := by
  apply aiM f (Jh U f)
  intro x hx
  have hf7 : ContDiffOn ℝ 7 f U := hf.of_le
    (WithTop.coe_le_coe.mpr (show (7 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨r, hr, dK⟩ := StableBernstein.W30.aAN
    qW hU hf7 (fun _ hz => hz.1) (fun z hz => hz.2) hx
  exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, dK⟩
end Group
section Group
open Manifold
open scoped ContDiff
set_option maxHeartbeats 480000 in
theorem bd8 (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E],
      Module.finrank ℝ E = n → n ≤ 6 →
      ∀ (U : Set E), IsOpen U → ∀ (f : E → ℝ), ContDiffOn ℝ ∞ f U →
        volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E instN instS instF instC inst2 qW hn U hU f hf
    by_cases hn0 : n = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp (qW.trans hn0)
      have hz : volume ({f 0} : Set ℝ) = 0 := measure_singleton _
      apply measure_mono_null _ hz
      rintro t ⟨x, _, hxt⟩
      simpa only [mem_singleton_iff, Subsingleton.elim x 0] using hxt.symm
    · have gH : ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
          ∀ W : Set L.ker, IsOpen W → ∀ g : L.ker → ℝ,
          ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0 := by
        intro L hL W hW g hg
        have hk := bda L hL
        rw [qW] at hk
        have hkn : Module.finrank ℝ L.ker < n := by omega
        have hk6 : Module.finrank ℝ L.ker ≤ 6 := by omega
        exact ih (Module.finrank ℝ L.ker) hkn L.ker rfl hk6 W hW g hg
      have nb : volume (f '' Jh U f) = 0 := by
        apply be7 _ U hU f hf
        have : Module.finrank ℝ E ≤ 6 := by simpa only [qW] using hn
        exact lt_of_le_of_lt (Nat.cast_le.mpr this) (by norm_num)
      have aTf : ∀ i : Fin 5,
          volume (f '' NK U f (i.val + 1)) = 0 := by
        intro i
        apply a6j U hU f hf (i.val + 1)
          (NK U f (i.val + 1))
          (fun _ hx => hx.1) (fun _ hx => hx.2.1)
          (fun _ hx => hx.2.2.1) (fun _ hx => hx.2.2.2) gH
      have dK : volume (f '' Jh U f ∪
          ⋃ i : Fin 5, f '' NK U f (i.val + 1)) = 0 :=
        measure_union_null nb (measure_iUnion_null_iff.mpr aTf)
      apply measure_mono_null _ dK
      rintro t ⟨x, hx, hxt⟩
      rcases ax0 U f hx with hxf | hxs
      · exact Or.inl ⟨x, hxf, hxt⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxs
        exact Or.inr (mem_iUnion.mpr ⟨i, x, hxi, hxt⟩)
theorem bd9
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (qW : Module.finrank ℝ E ≤ 6)
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 :=
  bd8 (Module.finrank ℝ E) E rfl qW U hU f hf

end Group
end Bernstein.Sard
namespace S_arxiv_2603_15098
section Group
open scoped ContDiff
theorem bfy : bt := by
  intro f hf _
  have h := Bernstein.Sard.bd9 (E := ℂ)
    (by rw [Complex.finrank_real_complex]; norm_num) univ isOpen_univ f hf.contDiffOn
  simpa only [mem_univ, true_and] using h
end Group
end OMA.S_arxiv_2603_15098
end Work

open OMA.S_arxiv_2603_15098 in
theorem OMA.solution : OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1.H2 := by
  exact bfy
