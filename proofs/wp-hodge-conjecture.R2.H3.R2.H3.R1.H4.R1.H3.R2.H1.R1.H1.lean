import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2_H1_R1
import Mathlib

-- Credit: @drdedge. Uses the chart transport of #414188 and the
-- denominator and rescaling calculations by @chrisneeley.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414188
/-!
# Moving regular graphs over a transcendental parameter
First recover a regular projective map from tangent compatibility.
The graph has a finite model over a plane curve. On that model,
move free coordinates near a normalized Segre representative via the
inverse function theorem. Compactness and smooth bump functions allow
finitely many moves to cover the source. Uniqueness of the simple
branch then identifies the image for every nearby conjugate.
-/

section
/-!
Real analytic chart germs in complex analytic zero loci.
One-variable continuation of immersed real arcs suffices to recover a complex tangent.
-/
noncomputable section
namespace MarkedComplex
open Filter Set FormalMultilinearSeries
open scoped Topology ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem complex_arc {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    ∃ g : ℂ → F, AnalyticAt ℂ g 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, g t = f t := by
  obtain ⟨p,r,hp⟩ := hf
  let q : FormalMultilinearSeries ℂ ℂ F :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
  have le : p.radius ≤ q.radius := by
    apply radius_le_of_le
    intro n
    rw [norm_apply_eq_norm_coef (p := p)]
    exact le_of_eq (ContinuousMultilinearMap.norm_mkPiRing _)
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans le))
  refine ⟨q.sum,hq.analyticAt,?_⟩
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hp.r_pos] with t ht
  have h := hp.hasSum ht
  rw [zero_add] at h
  rw [← h.tsum_eq, FormalMultilinearSeries.sum]
  apply tsum_congr
  intro n
  have ee : q.coeff n = p.coeff n := by
    simp only [FormalMultilinearSeries.coeff, q, ContinuousMultilinearMap.mkPiRing_apply, Pi.one_apply, Finset.prod_const_one, one_smul]
  rw [apply_eq_pow_smul_coeff, apply_eq_pow_smul_coeff, ee, ← Complex.ofReal_pow]
  exact IsScalarTower.algebraMap_smul ℂ (t^n) _

def ZeroLocus (S : Set F) : Prop :=
  ∃ P : Set (F → ℂ), (∀ p ∈ P, ∀ x, AnalyticAt ℂ p x) ∧
    ∀ x, x ∈ S ↔ ∀ p ∈ P, p x = 0

theorem ZeroLocus.arc {S : Set F} (hS : ZeroLocus S) {f : ℝ → F}
    (hf : AnalyticAt ℝ f 0) (hfS : ∀ᶠ t in 𝓝 0, f t ∈ S) :
    ∃ g : ℂ → F, AnalyticAt ℂ g 0 ∧ (∀ᶠ t : ℝ in 𝓝 0, g t = f t) ∧
      ∀ᶠ z in 𝓝 0, g z ∈ S := by
  obtain ⟨P,ap,hP⟩ := hS
  obtain ⟨g,hg,eg⟩ := complex_arc hf
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  refine ⟨g,hg,eg,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  apply (hP _).mpr
  intro p hp
  have h : AnalyticOnNhd ℂ (p ∘ g) (Metric.ball (0:ℂ) r) :=
    fun x hx => (ap p hp _).comp (ball hx)
  have hz0 : ∃ᶠ z in 𝓝[≠] (0:ℂ), (p ∘ g) z = 0 := by
    have tend : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact_mod_cast Complex.continuous_ofReal.continuousAt.continuousWithinAt (x := 0)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    apply tend.frequently
    apply Eventually.frequently
    filter_upwards [eg.filter_mono nhdsWithin_le_nhds,
      hfS.filter_mono nhdsWithin_le_nhds] with t et ht
    exact (congrArg p et).trans ((hP _).mp ht p hp)
  exact h.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℂ) r).isPreconnected (Metric.mem_ball_self hr) hz0 hz

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {S : Set F} {x : E} {f : E → F}

/-- Differentiating the complexified arc inside a local real retract proves that
the retract's differential fixes all complex multiples of the given velocity. -/
theorem ZeroLocus.fixed (hS : ZeroLocus S)
    (hf : AnalyticAt ℝ f x) (mem : ∀ᶠ u in 𝓝 x, f u ∈ S)
    {r : F → F} {B : F →L[ℝ] F} (hr : HasFDerivAt r B (f x))
    (ret : ∀ᶠ y in 𝓝[S] (f x), r y = y) (v : E) (z : ℂ) :
    B (z • fderiv ℝ f x v) = z • fderiv ℝ f x v := by
  let c : ℝ → E := fun t => x + t • v
  have c0 : c 0 = x := by simp [c]
  have ca : AnalyticAt ℝ c 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ct : Tendsto c (𝓝 0) (𝓝 x) := c0 ▸ ca.continuousAt
  have cd : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have af : AnalyticAt ℝ f (c 0) := c0.symm ▸ hf
  obtain ⟨g,ag,eg,mg⟩ := hS.arc (af.comp ca) (ct.eventually mem)
  have g0 : g 0 = f x := by simpa [c] using eg.self_of_nhds
  have G := ag.differentiableAt.hasFDerivAt
  let D := fderiv ℂ g 0
  have A : D 1 = fderiv ℝ f x v := by
    have dl : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
      have hd := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := 0)
      rw [show Complex.ofRealCLM 1 = 1 by simp] at hd
      exact hd
    have aa : HasDerivAt (f ∘ c) (D 1) 0 := by
      have gr : HasFDerivAt g (D.restrictScalars ℝ) ((0:ℝ):ℂ) := by
        rw [Complex.ofReal_zero]; exact G.restrictScalars ℝ
      exact (gr.comp_hasDerivAt _ dl).congr_of_eventuallyEq (eg.mono fun _ e => e.symm)
    have df : HasFDerivAt f (fderiv ℝ f x) (c 0) := by
      rw [c0]; exact hf.differentiableAt.hasFDerivAt
    exact aa.unique (df.comp_hasDerivAt _ cd)
  have tg : Tendsto g (𝓝 0) (𝓝[S] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨g0 ▸ ag.continuousAt,mg⟩
  have rr : HasFDerivAt r B (g 0) := g0.symm ▸ hr
  have eq := (rr.comp 0 (G.restrictScalars ℝ)).unique
    ((G.restrictScalars ℝ).congr_of_eventuallyEq (tg.eventually ret))
  have h : B (D z) = D z := DFunLike.congr_fun eq z
  rw [← A, ← map_smul, smul_eq_mul, mul_one]
  exact h

theorem ZeroLocus.tangent (hS : ZeroLocus S)
    (hf : AnalyticAt ℝ f x) (mem : ∀ᶠ u in 𝓝 x, f u ∈ S)
    {g : F → E} (hg : DifferentiableAt ℝ g (f x)) (inv : g (f x) = x)
    (ret : ∀ᶠ y in 𝓝[S] (f x), f (g y) = y) (v : E) (z : ℂ) :
    ∃ w, fderiv ℝ f x w = z • fderiv ℝ f x v := by
  have d : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
    rw [inv]; exact hf.differentiableAt.hasFDerivAt
  exact ⟨_,hS.fixed hf mem (d.comp _ hg.hasFDerivAt) ret v z⟩

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set Module
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem projection {A : E →L[ℝ] F} (ha : Function.Injective A)
    (stable : ∀ v (z : ℂ), ∃ w, A w = z • A v) :
    ∃ (P : F →L[ℂ] E) (e : E ≃L[ℝ] E),
      (P.restrictScalars ℝ).comp A = (e : E →L[ℝ] E) := by
  let K : Submodule ℂ F := {
    carrier := range A
    zero_mem' := ⟨0,map_zero A⟩
    add_mem' := by
      rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
      exact ⟨v+w,map_add A v w⟩
    smul_mem' := by
      rintro z _ ⟨v,rfl⟩
      exact stable v z }
  let a : E →ₗ[ℝ] K := A.toLinearMap.codRestrict (K.restrictScalars ℝ) (fun x => ⟨x,rfl⟩)
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ e => ha (congrArg Subtype.val e),?_⟩
    rintro ⟨x,y,hy⟩
    exact ⟨y,Subtype.ext hy⟩
  let b := LinearEquiv.ofBijective a bij
  have dim : finrank ℂ E = finrank ℂ K := by
    have h := b.finrank_eq
    rw [← finrank_mul_finrank ℝ ℂ E,← finrank_mul_finrank ℝ ℂ K, Complex.finrank_real_complex] at h
    omega
  let d := LinearEquiv.ofFinrankEq K E dim.symm
  let P := (d.toLinearMap.comp K.subtype.leftInverse).toContinuousLinearMap
  let e := (b.trans (d.restrictScalars ℝ)).toContinuousLinearEquiv
  refine ⟨P,e,ContinuousLinearMap.ext fun v => ?_⟩
  change d (K.subtype.leftInverse (K.subtype (a v))) = d (a v)
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr K.subtype_injective)]

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[ℝ] F}
    (smooth : ContDiffAt ℝ ω f x) (diff : HasFDerivAt f (e : E →L[ℝ] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt ℝ ω g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have st := smooth.hasStrictFDerivAt' diff (by simp)
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]; exact diff
  · rw [pt]; exact smooth

theorem retraction {S : Set F} {f : E → F} {x : E} (smooth : ContDiffAt ℝ ω f x)
    (inj : Function.Injective (fderiv ℝ f x))
    (cover : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝[S] (f x), y ∈ f '' W) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt ℝ ω g (f x) ∧
      (∀ᶠ y in 𝓝[S] (f x), f (g y) = y) := by
  let A := fderiv ℝ f x
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (fun v => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) v)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
    have h := P.hasFDerivAt.comp x (smooth.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) x at h
    rw [iden] at h
    exact h
  obtain ⟨g,gx,reg,_,ret⟩ := inverse_patch (P.contDiff.contDiffAt.comp x smooth) der
  refine ⟨g ∘ P,gx,reg.comp (f x) P.contDiff.contDiffAt,?_⟩
  filter_upwards [cover _ ret] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  exact congrArg f hv

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {S : Set F}

theorem ZeroLocus.project (hS : ZeroLocus S) {x : E} {f : E → F}
    (smooth : ContDiffAt ℝ ω f x) (inj : Function.Injective (fderiv ℝ f x))
    (mem : ∀ᶠ v in 𝓝 x, f v ∈ S)
    (cover : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝[S] (f x), y ∈ f '' W) :
    ∃ (P : F →L[ℂ] E) (g : E → F), g (P (f x)) = f x ∧
      ContDiffAt ℝ ω g (P (f x)) ∧
      (∀ᶠ v in 𝓝 (P (f x)), g v ∈ S ∧ P (g v) = v) ∧
      (∀ᶠ y in 𝓝 (f x), y ∈ S → g (P y) = y) := by
  obtain ⟨r,rx,reg,ret⟩ := retraction smooth inj cover
  obtain ⟨P,e,he⟩ := projection inj
    (hS.tangent smooth.analyticAt mem (reg.differentiableAt (by simp)) rx ret)
  let L := P.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp x (smooth.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (L ∘ f) ((P.restrictScalars ℝ).comp (fderiv ℝ f x)) x at hd
  rw [he] at hd
  obtain ⟨u,ux,su,inv,rinv⟩ := inverse_patch (L.contDiff.contDiffAt.comp x smooth) hd
  have tf : ContDiffAt ℝ ω f (u (P (f x))) := by
    change ContDiffAt ℝ ω f (u ((L ∘ f) x))
    rwa [ux]
  refine ⟨P, f ∘ u,congrArg f ux,tf.comp _ su,?_,?_⟩
  · have hu : Tendsto u (𝓝 (P (f x))) (𝓝 x) := by
      have hu := su.continuousAt.tendsto
      rw [ux] at hu
      exact hu
    exact (hu.eventually mem).and inv
  · apply eventually_nhdsWithin_iff.mp
    filter_upwards [cover _ rinv] with y hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact congrArg f hv

omit [FiniteDimensional ℂ E] in
theorem ZeroLocus.differentiable (hS : ZeroLocus S) {P : F →L[ℂ] E} {g : E → F} {a : E}
    (smooth : ContDiffAt ℝ ω g a) (mem : ∀ᶠ v in 𝓝 a, g v ∈ S ∧ P (g v) = v)
    (ret : ∀ᶠ y in 𝓝 (g a), y ∈ S → g (P y) = y) :
    DifferentiableAt ℂ g a ∧ Function.Injective (fderiv ℝ g a) := by
  let D := fderiv ℝ g a
  let L := P.restrictScalars ℝ
  have hd : HasFDerivAt g D a := (smooth.differentiableAt (by simp)).hasFDerivAt
  have iden := (L.hasFDerivAt.comp a hd).unique
    ((hasFDerivAt_id a).congr_of_eventuallyEq (mem.mono fun _ h => h.2))
  have left : Function.LeftInverse P D := fun v => DFunLike.congr_fun iden v
  refine ⟨?_,left.injective⟩
  have lin : ∀ z : ℂ, ∀ v, D (z • v) = z • D v := by
    intro z v
    obtain ⟨w,hw⟩ := hS.tangent smooth.analyticAt (mem.mono fun _ h => h.1)
      L.differentiableAt mem.self_of_nhds.2 (eventually_nhdsWithin_iff.mpr ret) v z
    have eq : w = z • v := by
      calc
        w = P (D w) := (left w).symm
        _ = P (z • D v) := congrArg P hw
        _ = z • v := by rw [map_smul, left v]
    exact eq ▸ hw
  let A : E →L[ℂ] F := {
    toFun := D
    map_add' := map_add D
    map_smul' := lin
    cont := D.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := A) hd rfl).differentiableAt

theorem ZeroLocus.chart (hS : ZeroLocus S) {x : E} {f : E → F}
    (smooth : ContDiffAt ℝ ω f x) (inj : Function.Injective (fderiv ℝ f x))
    (mem : ∀ᶠ v in 𝓝 x, f v ∈ S)
    (cover : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝[S] (f x), y ∈ f '' W) :
    ∃ (P : F →L[ℂ] E) (g : E → F), g (P (f x)) = f x ∧
      (∀ᶠ v in 𝓝 (P (f x)), g v ∈ S ∧ P (g v) = v ∧
        DifferentiableAt ℂ g v ∧ Function.Injective (fderiv ℝ g v)) ∧
      (∀ᶠ y in 𝓝 (f x), y ∈ S → g (P y) = y) := by
  obtain ⟨P,g,gx,reg,hg,ret⟩ := hS.project smooth inj mem cover
  refine ⟨P,g,gx,?_,ret⟩
  have tg : Tendsto g (𝓝 (P (f x))) (𝓝 (f x)) := by
    simpa only [gx] using (show Tendsto g _ (𝓝 (g (P (f x)))) from reg.continuousAt)
  filter_upwards [reg.eventually (by simp),eventually_eventually_nhds.mpr hg,
    tg.eventually (eventually_eventually_nhds.mpr ret)] with v sv mv rv
  exact ⟨mv.self_of_nhds.1,mv.self_of_nhds.2,hS.differentiable sv mv rv⟩

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set
open scoped Topology ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def RealChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set F) (p : F) : Prop :=
  ∃ (x : E) (f : E → F), f x = p ∧ ContDiffAt ℝ ω f x ∧
    Function.Injective (fderiv ℝ f x) ∧ (∀ᶠ u in 𝓝 x, f u ∈ S) ∧
    ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝[S] p, y ∈ f '' W

theorem recover_inj {f : E → F} {g : E → G} {h : G → F} {x : E}
    (inj : Function.Injective (fderiv ℝ f x)) (dg : DifferentiableAt ℝ g x)
    (dh : DifferentiableAt ℝ h (g x)) (inv : ∀ᶠ v in 𝓝 x, h (g v) = f v) :
    Function.Injective (fderiv ℝ g x) := by
  have e : h ∘ g =ᶠ[𝓝 x] f := inv
  rw [← e.fderiv_eq, fderiv_comp _ dh dg] at inj
  exact fun v w eq => inj (congrArg (fderiv ℝ h (g x)) eq)

theorem RealChart.transport {S : Set F} {T : Set G} {p : F} (h : RealChart E S p)
    (a : F → G) (b : G → F)
    (sa : ContDiffAt ℝ ω a p) (sb : ContDiffAt ℝ ω b (a p)) (inv : b (a p) = p)
    (ha : ∀ᶠ y in 𝓝[S] p, a y ∈ T ∧ b (a y) = y)
    (hb : ∀ᶠ z in 𝓝[T] (a p), b z ∈ S ∧ a (b z) = z) :
    RealChart E T (a p) := by
  obtain ⟨x,f,rfl,sf,inj,mem,cover⟩ := h
  have tf : Tendsto f (𝓝 x) (𝓝[S] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨sf.continuousAt,mem⟩
  have tb : Tendsto b (𝓝[T] (a (f x))) (𝓝[S] (f x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hb.mono (fun _ h => h.1)⟩
    have tb := sb.continuousAt.tendsto
    rw [inv] at tb
    exact tb.mono_left nhdsWithin_le_nhds
  have ok := tf.eventually ha
  have reg := sa.comp x sf
  refine ⟨x,a ∘ f,rfl,reg,?_,ok.mono (fun _ h => h.1),?_⟩
  · exact recover_inj inj (reg.differentiableAt (by simp)) (sb.differentiableAt (by simp))
      (ok.mono fun _ h => h.2)
  · intro W hw
    filter_upwards [hb,tb.eventually (cover _ hw)] with z hz h
    obtain ⟨u,hu,eu⟩ := h
    exact ⟨u,hu,(congrArg a eu).trans hz.2⟩

end MarkedComplex
end
end

section
-- Credit: @drdedge. Source credits for reused arguments appear with the corresponding lemmas.
-- One compact-chart proof supplies regularity and the equations of the Segre cone.
namespace OMA.S_wp_hodge_conjecture
open Set
def CompactCharted (n d : ℕ) (X : Set (HSpace n)) : Prop :=
  IsCompact X ∧ IsConnected X ∧ ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

end OMA.S_wp_hodge_conjecture


section
open Set Filter Topology OMA.S_wp_hodge_conjecture
def ProjectiveRegularity : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) → Reg m X F

end



section
-- Credit: @drdedge.
/-!
# Algebraicity via sampling the projective graph

H1 has no differentiability assumption on the map. It asks for
regularity from polynomial dependence of every a+2 linear coordinates
on the affine cone of the graph.

H2 packages local lifts into finitely many charts by compactness.
H3 uses O(k^(2a)) samples testing every form of degree 2k².
The 1/k mesh is important here. On the naive 1/k² mesh the exponent
would double. H4 converts this sharp growth exponent into polynomial
dependence by counting homogeneous monomials.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ProjectiveGraph

/-- The algebraic input. On a smooth connected projective source,
show that a continuous projective graph with Segre cone of dimension
at most a+1 is regular. This bound is stated via polynomial dependence. -/
def H1 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) →
  (∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0) → Reg m X F

/-- A finite family of normalized holomorphic Segre representatives.
The smaller closed balls cover the graph up to nonzero scaling. -/
def H2 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) →
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) ∧
  ∃ (r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) ∧
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) ∧
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x)

/-- An analytic family of representatives in a normalized annulus
has finite samples detecting every homogeneous form of degree 2k².
The samples may depend on k but do not depend on the form. -/
def H3 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V)
    (a r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) →
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) →
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x) →
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0

/-- Count homogeneous monomials at one sufficiently large degree.
The conclusion is polynomial dependence of every list of a+2 linear
coordinates on the affine cone. -/
def H4 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V) (a : ℕ),
    (∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0) →
    ∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0

theorem main : H1 → H2 → H3 → H4 → ProjectiveRegularity := by
  intro regular charts sample depend m n a X F sx Reg lifts
  obtain ⟨projective,r,g,dg,bound,cover⟩ := charts m n a X F sx lifts
  exact regular m n a X F sx projective (depend _ _ a (sample _ _ a r g dg bound cover))

end ProjectiveGraph
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Compactness and scaling proof from @chrisneeley.
/-!
# Finite normalized charts for a projective graph

In each chart normalize the target by a fixed coordinate. This lets
us differentiate the same lift at every point even when the witnesses
vary with the point. Form the tensor product and rescale by constants
in the domain and image. Compactness gives a finite subcover.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GraphAtlas

variable {m n a d : ℕ}
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]

-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)

lemma chart_coord {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ (projPt ∘ g)) x := by
  have e : DifferentiableAt ℂ (fun t => g t k) x := (differentiableAt_pi.mp hg) k
  refine (e.inv hk |>.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [e.continuousAt.eventually_ne hk] with y hy
  exact normalize hy

lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (projector_diff nz).comp x (hg.restrictScalars ℝ)


/-- All nonzero representatives in the same projector fibre are proportional. -/
lemma proportional {z w : Fin (n+1) → ℂ} (_hz : z ≠ 0) (hw : w ≠ 0)
    (eq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have nk : z k ≠ 0 := nonzero_at (eq.symm ▸ diagonal hk)
  have e := congrArg (coord k) eq
  rw [normalize nk,normalize hk] at e
  exact ⟨z k * (w k)⁻¹,mul_ne_zero nk (inv_ne_zero hk),by
    rw [mul_smul,← e,smul_inv_smul₀ nk]⟩

abbrev Ambient (m n : ℕ) := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))

def fibre (F : C(HSpace m,HSpace n)) (x : HSpace m) (v : Ambient m n) : Prop :=
  ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
    projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2

variable {F : C(HSpace m,HSpace n)} {X : Set (HSpace m)}

lemma fibre_ne {x : HSpace m} {v : Ambient m n} (h : fibre F x v) : v ≠ 0 := by
  obtain ⟨z,w,nz,nw,_,_,e⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  intro zero
  have t := e (i,j)
  rw [zero] at t
  exact mul_ne_zero hi hj t.symm

lemma fibre_scale {x : HSpace m} {v : Ambient m n} (h : fibre F x v)
    {c : ℂ} (nc : c ≠ 0) : fibre F x (c • v) := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  refine ⟨c • z,w,smul_ne_zero nc nz,nw,(projPt_smul z nc).trans ez,ew,fun i => ?_⟩
  change c * v i = c * z i.1 * w i.2
  rw [e,mul_assoc]

lemma fibre_eq {x : HSpace m} {v u : Ambient m n} (h : fibre F x v)
    (h' : fibre F x u) : ∃ c : ℂ, c ≠ 0 ∧ v = c • u := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  obtain ⟨z',w',nz',nw',ez',ew',e'⟩ := h'
  obtain ⟨c,nc,rfl⟩ := proportional nz nz' (ez.trans ez'.symm)
  obtain ⟨d,nd,rfl⟩ := proportional nw nw' (ew.trans ew'.symm)
  refine ⟨c*d,mul_ne_zero nc nd,PiLp.ext fun i => ?_⟩
  change v i = c*d*u i
  rw [e,e']
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma local_lifts {W : Set (HChartSpace a)} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X W g)
    (lift : ∀ x ∈ W, ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {x : HChartSpace a} (hx : x ∈ W) :
    ∃ B : HChartSpace a → Ambient m n, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y) := by
  obtain ⟨f,_,law⟩ := lift x hx
  obtain ⟨nz,eq⟩ := law.self_of_nhds
  obtain ⟨k,hk⟩ : ∃ k, f x k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let A := F ∘ (projPt ∘ g)
  let R := coord k ∘ A
  let T := fun y (i : Fin (m+1) × Fin (n+1)) => g y i.1 * R y i.2
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m+1) × Fin (n+1) => ℂ)).symm
  have ca : ContinuousAt A x := F.continuous.continuousAt.comp
    (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1).continuousAt
  have nk : A x (k,k) ≠ 0 := by
    rw [show A x = projPt (f x) from eq.symm]
    exact diagonal hk
  have ck : ContinuousAt (fun y => A y (k,k)) x := (continuous_apply _).continuousAt.comp ca
  refine ⟨L ∘ T,?_⟩
  filter_upwards [ck.eventually_ne nk,hg.1.mem_nhds hx] with y ny hy
  obtain ⟨b,db,lb⟩ := lift y hy
  obtain ⟨nb,eb⟩ := lb.self_of_nhds
  have e : A y = projPt (b y) := eb.symm
  rw [e] at ny
  have h := nonzero_at ny
  have dr : DifferentiableAt ℂ R y := by
    refine (chart_coord db h).congr_of_eventuallyEq ?_
    exact lb.mono fun t ht => congrArg (coord k) ht.2.symm
  have dt : DifferentiableAt ℂ T y := differentiableAt_pi.mpr fun i =>
    (differentiableAt_pi.mp (hg.2.1.differentiableAt (hg.1.mem_nhds hy)) i.1).mul
      (differentiableAt_pi.mp dr i.2)
  refine ⟨L.differentiableAt.comp y dt,(hg.2.2 y hy).2,g y,R y,(hg.2.2 y hy).1,?_,rfl,?_,fun _ => rfl⟩
  · change coord k (A y) ≠ 0
    rw [e,normalize h]
    exact smul_ne_zero (inv_ne_zero h) nb
  · change projPt (coord k (A y)) = A y
    rw [e,normalize_point h]

/-- Center a lift at the chart point and rescale both source and image
so that all charts have the same radii and norm bounds. -/
lemma shrink {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B : E → V} {x : E} (nz : 0 < ‖B x‖)
    {Q : E → V → Prop}
    (near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y ∧ Q y (B y))
    (scale : ∀ y v, Q y v → ∀ c : ℂ, c ≠ 0 → Q y (c • v)) :
    ∃ H : E → V, DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : E) 2, (∃ y, Q y (H t)) ∧ 1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : E) 1, Q y (H t) := by
  let c := Complex.ofReal (3 / (2 * ‖B x‖))
  have cn : ‖c‖ = 3 / (2 * ‖B x‖) := Complex.norm_of_nonneg (by positivity)
  have nc : c ≠ 0 := norm_pos_iff.mp (by rw [cn]; positivity)
  let G := fun y => c • B y
  have gx : ‖G x‖ = 3/2 := by
    rw [show G x = c • B x from rfl,norm_smul,cn]
    field_simp
  have cg : ContinuousAt (fun y => ‖G y‖) x :=
    (continuousAt_const.smul near.self_of_nhds.1.continuousAt).norm
  have bounds := cg.preimage_mem_nhds (Ioo_mem_nhds
    (show 1 < ‖G x‖ by rw [gx];norm_num) (show ‖G x‖ < 2 by rw [gx];norm_num))
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near bounds)
  let b := Complex.ofReal (r/2)
  have bn : ‖b‖ = r/2 := Complex.norm_of_nonneg (by positivity)
  have nb : b ≠ 0 := norm_pos_iff.mp (by rw [bn]; positivity)
  let h := fun t : E => x + b • t
  have hb (t : E) (ht : t ∈ ball 0 2) : h t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,show h t = x + b • t from rfl,add_sub_cancel_left,norm_smul,bn]
    rw [mem_ball,dist_zero_right] at ht
    nlinarith
  refine ⟨G ∘ h,?_,?_,?_⟩
  · intro t ht
    have d : DifferentiableAt ℂ h t := differentiableAt_const _ |>.add
      (differentiableAt_const _ |>.smul differentiableAt_id)
    have db : DifferentiableAt ℂ B (h t) := (sub (hb t ht)).1.1
    exact ((differentiableAt_const c |>.smul db).comp t d).differentiableWithinAt
  · intro t ht
    obtain ⟨⟨_,fy⟩,lo,hi⟩ := sub (hb t ht)
    exact ⟨⟨_,scale _ _ fy _ nc⟩,lo.le,hi.le⟩
  · let u := fun y => b⁻¹ • (y-x)
    have cu : ContinuousAt u x := continuousAt_const.smul (continuousAt_id.sub continuousAt_const)
    have ux : u x = 0 := by simp [u]
    have nu : ∀ᶠ y in 𝓝 x, u y ∈ closedBall 0 1 := cu.preimage_mem_nhds
      (ux.symm ▸ closedBall_mem_nhds (0 : E) one_pos)
    filter_upwards [near,nu] with y hy hyu
    refine ⟨u y,hyu,?_⟩
    have he : h (u y) = y := by
      unfold u h
      rw [smul_inv_smul₀ nb,add_sub_cancel]
    rw [Function.comp_apply,he]
    exact scale _ _ hy.2 _ nc

/-- Center a lift at the chart point and rescale both source and image
so that all charts have the same radii and norm bounds. -/
lemma uniform_lift {g : HChartSpace a → Fin (m+1) → ℂ}
    {B : HChartSpace a → Ambient m n} {x : HChartSpace a}
    (near : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y)) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F (projPt (g y)) (H t) := by
  have nz : 0 < ‖B x‖ := norm_pos_iff.mpr (fibre_ne near.self_of_nhds.2.2)
  obtain ⟨H,dH,hH,cover⟩ := shrink (B := B) (x := x) nz
    (Q := fun y v => projPt (g y) ∈ X ∧ fibre F (projPt (g y)) v)
    near (fun _ _ h _ nc => ⟨h.1,fibre_scale h.2 nc⟩)
  refine ⟨H,dH,?_,?_⟩
  · intro t ht
    obtain ⟨⟨y,hy,fy⟩,bd⟩ := hH t ht
    exact ⟨⟨_,hy,fy⟩,bd⟩
  · filter_upwards [cover] with y hy
    obtain ⟨t,ht,_,ft⟩ := hy
    exact ⟨t,ht,ft⟩

lemma local_chart (sx : CompactCharted m a X)
    (lift : ∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
      ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
        ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {z : HSpace m} (hz : z ∈ X) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F y (H t) := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨B,near⟩ := local_lifts hg (lift W g hg) hw
  obtain ⟨H,dH,bH,rep⟩ := uniform_lift near
  have ret := eventually_nhdsWithin_iff.mp ((inv z ⟨hz,hv⟩).tendsto.eventually rep)
  refine ⟨H,dH,bH,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨t,ht,fy⟩ := hy ⟨xy,vy⟩
  refine ⟨t,ht,?_⟩
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  rw [← eu,e u hu] at fy
  rwa [← eu]

end GraphAtlas
open GraphAtlas

theorem chartCover : ProjectiveGraph.H2 := by
  classical
  intro m n a X F sx V C lift
  have atlas := fun z : X => local_chart sx lift z.property
  choose H dH bH near using atlas
  choose U law op mem using fun z => _root_.eventually_nhds_iff.mp (near z)
  have covers : X ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem ⟨z,hz⟩⟩
  obtain ⟨S,cover⟩ := sx.1.elim_finite_subcover U op covers
  let e := Fintype.equivFin S
  refine ⟨?_,Fintype.card S,fun i => H (e.symm i).val,fun i => dH _,fun i => bH _,?_⟩
  · intro x hx
    obtain ⟨t,_,_,w,_,nw,_,ew,_⟩ := law ⟨x,hx⟩ x (mem ⟨x,hx⟩) hx
    exact ⟨w,nw,ew⟩
  · rintro v ⟨x,hx,hv⟩
    obtain ⟨z,hz,uz⟩ := mem_iUnion₂.mp (cover hx)
    obtain ⟨t,ht,h⟩ := law z x uz hx
    refine ⟨e ⟨z,hz⟩,t,ht,?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact fibre_eq hv h
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# Sampling forms on an analytic cone

A form of degree 2k² is determined on the cone by O(k^(2a)) values,
where a is the complex chart dimension. At a maximum of its weighted
norm, multiply by the exponential of a complex linear functional to
cancel first order norm growth. On a ball of radius 1/(4k), the
remaining growth is bounded by a constant. Schwarz then excludes a
zero at distance at most 1/(32k) unless the maximum vanishes. A single
grid therefore works simultaneously for all the forms.
-/
open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Sampling

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def tilt (k : ℕ) (v w : V) : ℂ :=
  Complex.exp (Complex.ofReal (-(↑(k*k) : ℝ) * 2 / ‖v‖^2) * innerSL ℂ v (w-v))

@[simp] lemma tilt_self (k : ℕ) (v : V) : tilt k v v = 1 := by
  simp [tilt]

/-- Holomorphic compensation cancels first order growth of the norm
at a peak. The cost on a ball of radius 1/k is bounded independently
of the degree 2k². -/
lemma tilt_cost {k : ℕ} (hk : 0 < k) {v w : V} (hv : 1 ≤ ‖v‖) (dw : ‖w-v‖ ≤ 1/(k:ℝ)) :
    ‖w‖^(2*(k*k)) * ‖tilt k v w‖ ≤ ‖v‖^(2*(k*k)) * 3 := by
  let A := 2 * (innerSL ℂ v (w-v)).re / ‖v‖^2
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hv' : 0 < ‖v‖ := by linarith
  have eq : ‖w‖^2 = ‖v‖^2 + 2 * (innerSL ℂ v (w-v)).re + ‖w-v‖^2 := by
    have e := norm_add_sq (𝕜 := ℂ) v (w-v)
    rw [add_sub_cancel] at e
    exact e
  have bd : ‖w-v‖^2 ≤ ‖v‖^2 * (1/((k*k:ℕ):ℝ)) := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) dw 2)
    rw [div_pow,one_pow,Nat.cast_mul,← pow_two]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv)
  have key : ‖w‖^2 ≤ ‖v‖^2 * Real.exp (A + 1/((k*k:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg ‖v‖))
    have e : ‖v‖^2 * A = 2 * (innerSL ℂ v (w-v)).re := by
      unfold A
      field_simp
    rw [mul_add,mul_add,e,mul_one,eq]
    linarith
  have htilt : ‖tilt k v w‖ = Real.exp (-(↑(k*k) : ℝ) * A) := by
    rw [tilt,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold A
    congr 1
    ring
  rw [pow_mul ‖w‖ 2 (k*k),pow_mul ‖v‖ 2 (k*k),htilt]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) key (k*k)) (Real.exp_pos _).le)
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nz : ((k*k:ℕ):ℝ) ≠ 0 := by positivity
  rw [show ((k*k:ℕ):ℝ) * (A + 1/((k*k:ℕ):ℝ)) + -((k*k:ℕ):ℝ) * A = 1 by field_simp; ring]
  linarith [Real.exp_one_lt_d9]

lemma peak {k : ℕ} (hk : 0 < k) {g : E → V}
    (dg : DifferentiableOn ℂ g (ball 0 2)) (hg : ∀ y ∈ ball (0:E) 2, 1 ≤ ‖g y‖ ∧ ‖g y‖ ≤ 2)
    {p : V → ℂ} (dp : Differentiable ℂ p) {x y : E} (hx : x ∈ closedBall (0:E) 1)
    (d : dist y x ≤ 1 / (32*(k:ℝ))) (zero : p (g y) = 0)
    (mx : ∀ z ∈ ball (0:E) 2, ‖p (g z)‖ * ‖g x‖^(2*(k*k)) ≤ ‖p (g x)‖ * ‖g z‖^(2*(k*k))) :
    p (g x) = 0 := by
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith
  let r := 1 / (4*(k:ℝ))
  have pr : 0 < r := by unfold r; positivity
  have sr : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have sub : ball x 1 ⊆ ball (0:E) 2 := by
    intro z hz
    exact (dist_triangle z x 0).trans_lt (by linarith [mem_ball.mp hz,mem_closedBall.mp hx])
  have sx := sub (mem_ball_self one_pos)
  have gx := hg x sx
  have lip : ∀ z ∈ ball x r, ‖g z - g x‖ ≤ 1/(k:ℝ) := by
    intro z hz
    have maps : MapsTo g (ball x 1) (closedBall (g x) 4) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hg w (sub hw)).2,gx.2])
    rw [← dist_eq_norm]
    apply le_trans (Complex.dist_le_div_mul_dist_of_mapsTo_ball (dg.mono sub) maps
      (ball_subset_ball sr hz))
    have h : 4 * r = 1/(k:ℝ) := by unfold r; field_simp
    linarith [mem_ball.mp hz]
  let f := fun z => p (g z) * tilt k (g x) (g z)
  have df : DifferentiableOn ℂ f (ball x r) := by
    have dd : DifferentiableOn ℂ g (ball x r) := dg.mono ((ball_subset_ball sr).trans sub)
    have dl := (innerSL ℂ (g x)).differentiable.comp_differentiableOn (dd.sub_const (g x))
    exact (dp.comp_differentiableOn dd).mul
      (Complex.differentiable_exp.comp_differentiableOn (dl.const_mul _))
  have fe : f x = p (g x) := by simp [f]
  have mf : MapsTo f (ball x r) (closedBall (f x) (4 * ‖p (g x)‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,fe]
    apply le_trans (norm_sub_le _ _)
    have e := mx z (sub (ball_subset_ball sr hz))
    have h := tilt_cost hk gx.1 (lip z hz)
    have l : ‖f z‖ ≤ ‖p (g x)‖ * 3 := by
      have pg : 0 < ‖g x‖ := by linarith [gx.1]
      apply le_of_mul_le_mul_right _ (pow_pos pg (2*(k*k)))
      change ‖p (g z) * tilt k (g x) (g z)‖ * _ ≤ _
      rw [norm_mul]
      calc
        _ = ‖p (g z)‖ * ‖g x‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = ‖p (g x)‖ * (‖g z‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := by ring
    linarith
  have dy : dist y x ≤ r/8 := d.trans_eq (by unfold r; ring)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball df mf
    (show y ∈ ball x r from mem_ball.mpr (by linarith))
  rw [show f y = 0 by simp [f,zero],fe,dist_zero_left] at h
  have b := h.trans (mul_le_mul_of_nonneg_left dy (by positivity))
  rw [show 4 * ‖p (g x)‖ / r * (r / 8) = ‖p (g x)‖/2 by field_simp;ring] at b
  exact norm_le_zero_iff.mp (by linarith)



-- See also cube_net for real cubes in the Hodge chain argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410829
lemma grid {a k : ℕ} (hk : 0 < k) :
    ∃ S : Finset (Fin a → ℂ), S.card ≤ 129^(2*a) * k^(2*a) ∧
    (∀ y ∈ S, y ∈ closedBall (0:Fin a → ℂ) 1) ∧
    ∀ x ∈ closedBall (0:Fin a → ℂ) 1, ∃ y ∈ S, dist y x ≤ 1 / (32*(k:ℝ)) := by
  classical
  let U := (closedBall (0:Fin a → ℂ) 1)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let code := fun t : ℝ => ⌊(t+1)*(64*k)⌋₊
  have ub (t : ℝ) (ht : |t| ≤ 1) : code t < 129*k := by
    have h : (t+1)*(64*(k:ℝ)) ≤ ↑(128*k:ℕ) := by
      push_cast
      nlinarith [(abs_le.mp ht).2]
    exact Nat.lt_of_le_of_lt (Nat.floor_le_of_le h) (by omega)
  have close (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (e : code s = code t) :
      |s-t| ≤ 1 / (64*(k:ℝ)) := by
    have h1 := Nat.floor_le (show 0 ≤ (s+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp hs).1]) (by positivity))
    have h2 := Nat.floor_le (show 0 ≤ (t+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity))
    have h3 := Nat.lt_floor_add_one ((s+1)*(64*(k:ℝ)))
    have h4 := Nat.lt_floor_add_one ((t+1)*(64*(k:ℝ)))
    unfold code at e
    rw [e] at h1 h3
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have bound (x : U) (i : Fin a) : ‖x.val i‖ ≤ 1 :=
    (norm_le_pi_norm x.val i).trans (by simpa only [U,mem_closedBall,dist_zero_right] using x.property)
  have re (x : U) (i : Fin a) := (Complex.abs_re_le_norm (x.val i)).trans (bound x i)
  have im (x : U) (i : Fin a) := (Complex.abs_im_le_norm (x.val i)).trans (bound x i)
  let I := Fin a → (Fin (129*k) × Fin (129*k))
  let bucket : U → I := fun x i =>
    (⟨_,ub _ (re x i)⟩,⟨_,ub _ (im x i)⟩)
  let pick : range bucket → U := fun v => Classical.choose v.property
  have eq : ∀ v, bucket (pick v) = v.val := fun v => Classical.choose_spec v.property
  refine ⟨Finset.univ.image (fun v => (pick v).val), Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_univ]
    apply (Fintype.card_subtype_le _).trans
    simp only [I,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_two,← pow_mul,mul_pow]
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (pick v).property
  · intro x hx
    let v : range bucket := ⟨bucket ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
    refine ⟨(pick v).val,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have e : bucket (pick v) i = bucket ⟨x,hx⟩ i := congrFun (eq v) i
    have r := close _ _ (re (pick v) i) (re ⟨x,hx⟩ i) (congrArg (fun p => p.1.val) e)
    have b := close _ _ (im (pick v) i) (im ⟨x,hx⟩ i) (congrArg (fun p => p.2.val) e)
    rw [dist_eq_norm]
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add r b).trans_eq (by ring)
end Sampling
open Sampling

theorem samplingBound : ProjectiveGraph.H3 := by
  classical
  intro V _ _ C a r g dg hg cover
  refine ⟨r * 129^(2*a),fun k hk => ?_⟩
  obtain ⟨S,card,sub,net⟩ := grid (a := a) hk
  let T : Finset (Fin r × (Fin a → ℂ)) := Finset.univ ×ˢ S
  let G := fun w : Fin r × (Fin a → ℂ) => g w.1 w.2
  have inc : closedBall (0 : Fin a → ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  refine ⟨T.image G,?_,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (hg w.1 w.2 (inc (sub w.2 (Finset.mem_product.mp hw).2))).1
  · apply Finset.card_image_le.trans
    rw [show T = Finset.univ ×ˢ S from rfl,Finset.card_product,Finset.card_univ,
      Fintype.card_fin,mul_assoc]
    exact Nat.mul_le_mul_left _ card
  intro p dp hom zero v hv
  let A := (univ : Set (Fin r)) ×ˢ closedBall (0 : Fin a → ℂ) 1
  let D := 2*(k*k)
  let f := fun w => ‖p (G w)‖ / ‖G w‖^D
  have compact : IsCompact A := isCompact_univ.prod (isCompact_closedBall _ _)
  have cg : ContinuousOn G A := by
    intro w hw
    have h := (dg w.1).continuousOn.continuousAt (isOpen_ball.mem_nhds (inc hw.2))
    apply ContinuousAt.continuousWithinAt
    refine (h.comp (continuous_snd.continuousAt (x := w))).congr_of_eventuallyEq ?_
    have constant : ∀ᶠ z : Fin r × (Fin a → ℂ) in 𝓝 w, z.1 = w.1 :=
      (continuous_fst.tendsto w).eventually (show ∀ᶠ i in 𝓝 w.1, i = w.1 by simp)
    filter_upwards [constant] with z hz
    simp only [G,Function.comp_apply,hz]
  have pos : ∀ w ∈ A, 0 < ‖G w‖ :=
    fun w hw => lt_of_lt_of_le zero_lt_one (hg _ _ (inc hw.2)).2.1
  have cf : ContinuousOn f A :=
    (dp.continuous.comp_continuousOn cg).norm.div (cg.norm.pow D)
      (fun w hw => (pow_pos (pos w hw) D).ne')
  obtain ⟨j,u,hu,c,hc,vc⟩ := cover v hv
  obtain ⟨⟨i,x⟩,hx,mx⟩ := compact.exists_isMaxOn (show A.Nonempty from
    ⟨(j,u),mem_univ _,hu⟩) cf
  have bound : ∀ z ∈ C, ‖p z‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖z‖^D := by
    intro z hz
    obtain ⟨l,y,hy,t,_,rfl⟩ := cover z hz
    have ha : (l,y) ∈ A := ⟨mem_univ _,hy⟩
    have b : ‖p (g l y)‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖g l y‖^D :=
      (div_le_div_iff₀ (pow_pos (pos _ ha) D) (pow_pos (pos _ hx) D)).mp (mx ha)
    rw [hom,norm_mul,norm_pow,norm_smul,mul_pow]
    calc
      _ = ‖t‖^D * (‖p (g l y)‖ * ‖g i x‖^D) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  obtain ⟨y,hy,dy⟩ := net x hx.2
  have zy : p (g i y) = 0 := zero _ (Finset.mem_image_of_mem G
    (show (i,y) ∈ T from Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩))
  have zx := peak hk (dg i) (fun z hz => (hg i z hz).2) dp hx.2 dy zy
    (fun z hz => bound _ (hg i z hz).1)
  have e := bound v hv
  rw [zx,norm_zero,zero_mul] at e
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left e (pow_pos (pos _ hx) D))
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# Polynomial dependence from sample growth

Choose a box of exponents for the last a+1 variables. The first
variable absorbs the remaining degree. The resulting homogeneous
monomials are distinct and outnumber the samples. A nonzero linear
relation after evaluation on the sample set holds on the entire cone.
-/
open MvPolynomial

namespace ConeRank

lemma numbers (a B : ℕ) : ∃ k b : ℕ, 0 < k ∧ (a+1)*b ≤ 2*(k*k) ∧ B*k^(2*a) < b^(a+1) := by
  let h := (a+1)^a * (B+1)
  let k := (a+1)*h
  have hp : 0 < h := by unfold h;positivity
  have kp : 0 < k := by unfold k;positivity
  refine ⟨k,k*h,kp,?_,?_⟩
  · rw [show (a+1)*(k*h) = k*k by unfold k;ring]
    omega
  · have e : (k*h)^(a+1) = (((a+1)^a * (B+1)) * k) * (k*h)^a := by
      rw [pow_succ',show (a+1)^a * (B+1) = h from rfl,mul_comm h k]
    have d : k^(2*a) = (a+1)^a * (k*h)^a := by
      rw [pow_mul,← mul_pow]
      congr 1
      unfold k
      ring
    rw [e,d,← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    calc
      _ < (a+1)^a * (B+1) := by nlinarith [show 0 < (a+1)^a by positivity]
      _ ≤ _ := Nat.le_mul_of_pos_right _ kp

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma differentiable {j : ℕ} (L : Fin j → V →L[ℂ] ℂ) (P : MvPolynomial (Fin j) ℂ) :
    Differentiable ℂ (fun x => eval (fun i => L i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (L i).differentiable

end ConeRank

open ConeRank
theorem coneDependence : ProjectiveGraph.H4 := by
  classical
  intro V _ _ C a samples L
  obtain ⟨B,sample⟩ := samples
  obtain ⟨k,b,kp,ub,lt⟩ := numbers a B
  obtain ⟨S,_,card,test⟩ := sample k kp
  let I := Fin (a+1) → Fin b
  let D := 2*(k*k)
  let e := fun d : I => Finsupp.equivFunOnFinite.symm
    (show Fin (a+2) → ℕ from Fin.cons (D - ∑ j, (d j).val) (fun j => (d j).val))
  have val (d : I) (j : Fin (a+1)) : e d j.succ = (d j).val := by
    change Finsupp.equivFunOnFinite (e d) j.succ = _
    simp [e]
  have inj : Function.Injective e := by
    intro x y h
    funext j
    apply Fin.ext
    rw [← val,← val,h]
  have sum (d : I) : ∑ j, e d j = D := by
    have u : ∑ j, (d j).val ≤ D := by
      apply le_trans (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => (d j).isLt.le))
      simpa using ub
    rw [Fin.sum_univ_succ]
    simp_rw [val]
    change Finsupp.equivFunOnFinite (e d) 0 + _ = _
    unfold e
    rw [Equiv.apply_symm_apply,Fin.cons_zero,Nat.sub_add_cancel u]
  let A := fun (d : I) (v : S) => ∏ j, L j v.val ^ e d j
  have dep : ¬ LinearIndependent ℂ A := by
    intro ind
    have bound := ind.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_coe,I,Fintype.card_fun,Fintype.card_fin] at bound
    exact lt.not_ge (bound.trans card)
  obtain ⟨c,zero,i,ni⟩ := Fintype.not_linearIndependent_iff.mp dep
  let P := ∑ d : I, MvPolynomial.monomial (e d) (c d)
  have nz : P ≠ 0 := by
    intro z
    apply ni
    have h := congrArg (MvPolynomial.coeff (e i)) z
    simp only [P,coeff_sum,coeff_monomial,inj.eq_iff,coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ ne
      simp [ne]
    · simp
  let p := fun v => MvPolynomial.eval (fun j => L j v) P
  have ev (v) : p v = ∑ d : I, c d * ∏ j, L j v ^ e d j := by
    unfold p P
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  refine ⟨P,nz,test p (ConeRank.differentiable L P) ?_ ?_⟩
  · intro t v
    rw [ev,ev,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_smul,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum]
    unfold D
    ring
  · intro v hv
    rw [ev]
    have h := congrFun zero (⟨v,hv⟩ : S)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A,Pi.zero_apply] using h
end

section
-- Credit: @drdedge.
/-!
# From polynomial dependence on a projective graph to scalar algebraic roots

H1 now concerns a scalar continuous root of a single polynomial on
a dense open subset of the source cone. No projective map occurs in
that hypothesis.

The other steps find an open linear image of the source cone, choose
one affine target chart on a dense set and prove that its missing
locus lies over an explicit proper hypersurface. Density alone would
not suffice for the scalar question, as a branch cut shows.

The proof below then clears denominators and extracts homogeneous
components of the same degree along scalar lines.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ScalarDescent

/-- Scalar continuous algebraic functions on the punctured cone.
The domain may omit points only over a proper hypersurface of
a dominant linear projection. Neither homogeneity of the function
nor a homogeneous presentation is required. -/
def H1 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (U : Set (Fin (m+1) → ℂ)) (f : (Fin (m+1) → ℂ) → ℂ),
  (∃ b, L '' T ∈ 𝓝 b) → U ⊆ T → (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
    ∀ x ∈ T, MvPolynomial.eval (L x) q ≠ 0 → x ∈ U) →
  ContinuousOn f U →
  (∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval (Fin.cons (f x) (L x)) P = 0) →
  ∀ z ∈ U, ∃ A B : MvPolynomial (Fin (m+1)) ℂ,
    MvPolynomial.eval z B ≠ 0 ∧
    ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x

/-- A smooth point already yields a linear projection of the
punctured cone with interior in dimension a+1. -/
def H2 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  ∃ L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ),
    ∃ b, L '' {z | z ≠ 0 ∧ projPt z ∈ X} ∈ 𝓝 b

/-- Homogenize scalar root equations in the chart denominator.
One nonzero polynomial on the projected base then covers the
missing locus, even if the base is only a topological space. -/
def H3 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] (n a : ℕ) (T U : Set A)
    (Y : A → HSpace n) (L : A → Fin (a+1) → ℂ)
    (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (f : A → Fin (n+1) → ℂ),
  ContinuousOn Y T → ContinuousOn L T → U ⊆ T → T ⊆ closure U →
  (∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x) →
  (∀ x ∈ T, ∀ w, w ≠ 0 → projPt w = Y x → (x ∈ U ↔ K w ≠ 0)) →
  (∀ x ∈ U, K (f x) = 1 ∧ projPt (f x) = Y x) →
  (∀ i, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval (Fin.cons (L x 0 * f x i) (L x)) P = 0) →
  ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
    ∀ x ∈ T, MvPolynomial.eval (L x) q ≠ 0 → x ∈ U

/-- A single normalizing functional works at a prescribed point
and on a dense open subset of a second countable source. -/
def H4 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [SecondCountableTopology A]
    (n : ℕ) (T : Set A) (Y : A → HSpace n),
  ContinuousOn Y T → (∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x) →
  ∀ z ∈ T, ∃ (U : Set A) (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (f : A → Fin (n+1) → ℂ),
    z ∈ U ∧ U ⊆ T ∧ T ⊆ closure U ∧ (∀ x ∈ U, U ∈ 𝓝[T] x) ∧
    (∀ x ∈ T, ∀ w, w ≠ 0 → projPt w = Y x → (x ∈ U ↔ K w ≠ 0)) ∧
    (∀ x ∈ U, K (f x) = 1 ∧ projPt (f x) = Y x) ∧
    ContinuousOn f U ∧ ∀ x ∈ U, ∀ y ∈ U, Y x = Y y → f x = f y

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (GraphAtlas.normSum_ne_zero' nz))

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

open MvPolynomial
variable {a m n : ℕ}

/-- Substitution of t by x₀t is injective, including when the
actual source has points at which x₀ vanishes. -/
lemma unscale (P : MvPolynomial (Fin (a+2)) ℂ) (ne : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin (a+2)) ℂ, Q ≠ 0 ∧ ∀ (s : Fin (a+1) → ℂ) (t : ℂ),
      eval (Fin.cons t s) Q = eval (Fin.cons (s 0*t) s) P := by
  let σ : Fin (a+2) → MvPolynomial (Fin (a+2)) ℂ :=
    Fin.cons (X (Fin.succ 0) * X 0) (fun i => X i.succ)
  let Q := bind₁ σ P
  have eq (s : Fin (a+1) → ℂ) (t : ℂ) :
      eval (Fin.cons t s) Q = eval (Fin.cons (s 0*t) s) P := by
    have h := aeval_bind₁ (Fin.cons (α := fun _ => ℂ) t s) σ P
    simp only [aeval_eq_eval] at h
    rw [show Q = _ from rfl,h]
    congr 2
    funext i
    cases i using Fin.cases <;> simp [σ]
  refine ⟨Q,?_,eq⟩
  intro zero
  apply ne
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  have nz : Fin.tail x 0 ≠ 0 := hx (Fin.succ 0) (mem_univ _)
  have h := eq (Fin.tail x) (x 0 / Fin.tail x 0)
  rw [zero,map_zero,mul_div_cancel₀ _ nz,Fin.cons_self_tail] at h
  exact h.symm.trans (map_zero _).symm

lemma homogeneous_ratio (P Q : MvPolynomial (Fin (m+1)) ℂ) (x : Fin (m+1) → ℂ) (b : ℂ)
    (he : ∀ c : ℂ, c ≠ 0 → eval (c • x) P = eval (c • x) Q * b) (d : ℕ) :
    eval x (homogeneousComponent d P) = eval x (homogeneousComponent d Q) * b := by
  let R := fun p : MvPolynomial (Fin (m+1)) ℂ =>
    ∑ i ∈ Finset.range (p.totalDegree+1), Polynomial.monomial i (eval x (homogeneousComponent i p))
  have value (p) (t : ℂ) : Polynomial.eval t (R p) = eval (t • x) p := by
    unfold R
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent p,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial,eval_smul (homogeneousComponent_mem i p),mul_comm]
  have coeff (p) : (R p).coeff d = eval x (homogeneousComponent d p) := by
    unfold R
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
    split
    · rfl
    next h =>
      rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
  have poly : R P = R Q * Polynomial.C b := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono ?_
    intro t ht
    change Polynomial.eval t (R P) = Polynomial.eval t (R Q * Polynomial.C b)
    rw [value,Polynomial.eval_mul,value,Polynomial.eval_C,he t ht]
  rw [← coeff,← coeff,poly,Polynomial.coeff_mul_C]

lemma common_presentation (U : Set (Fin (m+1) → ℂ)) (f : (Fin (m+1) → ℂ) → Fin (n+1) → ℂ)
    (z : Fin (m+1) → ℂ) (hz : z ∈ U) (nz : f z ≠ 0)
    (sc : ∀ x ∈ U, ∀ c : ℂ, c ≠ 0 → c • x ∈ U ∧ f (c • x) = f x)
    (rat : ∀ i, ∃ A B : MvPolynomial (Fin (m+1)) ℂ,
        eval z B ≠ 0 ∧ ∀ x ∈ U, eval x A = eval x B * f x i) :
    ∃ (d : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous d) ∧ (fun i => eval z (P i)) ≠ 0 ∧
      ∀ x ∈ U, ∃ c : ℂ, (fun i => eval x (P i)) = c • f x := by
  choose A B nb eq using rat
  let Q := ∏ i, B i
  let R := fun i => (∏ k ∈ Finset.univ.erase i, B k) * A i
  have formula (i) (x) (hx : x ∈ U) : eval x (R i) = eval x Q * f x i := by
    dsimp only [R,Q]
    rw [map_mul,eq i x hx,← mul_assoc,← map_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have q : eval z Q ≠ 0 := by
    rw [show Q = ∏ i, B i from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nb i
  have sum : ∑ d ∈ Finset.range (Q.totalDegree+1), eval z (homogeneousComponent d Q) ≠ 0 := by
    rw [← map_sum,sum_homogeneousComponent]
    exact q
  obtain ⟨d,_,nd⟩ := Finset.exists_ne_zero_of_sum_ne_zero sum
  let P := fun i => homogeneousComponent d (R i)
  have hom (x) (hx : x ∈ U) :
      (fun i => eval x (P i)) = eval x (homogeneousComponent d Q) • f x := by
    funext i
    apply homogeneous_ratio
    intro c hc
    obtain ⟨mem,same⟩ := sc x hx c hc
    rw [formula i _ mem,same]
  refine ⟨d,P,fun i => homogeneousComponent_mem d (R i),?_,fun x hx => ⟨_,hom x hx⟩⟩
  rw [hom z hz]
  exact smul_ne_zero nd nz

theorem main : H1 → H2 → H3 → H4 → ProjectiveGraph.H1 := by
  intro scalar projection boundary generic m n a X F sx V C Reg projective dependence z nz xz
  let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
  let Y := F ∘ projPt
  have cy : ContinuousOn Y T := fun _ h =>
    (F.continuous.continuousAt.comp (projector_diff h.1).continuousAt).continuousWithinAt
  have py : ∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x :=
    fun _ h => projective _ h.2
  obtain ⟨L,dominant⟩ := projection m a X sx
  obtain ⟨U,K,f,zu,sub,dense,op,chart,norm,cf,constant⟩ := generic _ n T Y cy py z ⟨nz,xz⟩
  have fnz (x) (hx : x ∈ U) : f x ≠ 0 := by
    intro e
    have h := (norm x hx).1
    rw [e,map_zero] at h
    exact zero_ne_one h
  have roots (i : Fin (n+1)) : ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ x ∈ U, eval (Fin.cons (L x 0 * f x i) (L x)) P = 0 := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) :=
      ContinuousLinearMap.pi fun j =>
        K.comp (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (j,k))
    let col : V →L[ℂ] (Fin (m+1) → ℂ) :=
      ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,i)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons ((p 0).comp (L.comp col)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := dependence M
    refine ⟨P,ne,?_⟩
    intro x hx
    let v : V := WithLp.toLp 2 (fun jk => x jk.1 * f x jk.2)
    have h : v ∈ C := ⟨projPt x,(sub hx).2,x,f x,(sub hx).1,fnz x hx,rfl,(norm x hx).2,
      fun _ => rfl⟩
    have rv : row v = x := by
      funext j
      change K (x j • f x) = x j
      rw [map_smul,(norm x hx).1,smul_eq_mul,mul_one]
    have cv : col v = f x i • x := by
      funext j
      exact mul_comm _ _
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (L x 0 * f x i) (L x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        change L (col v) 0 = L x 0 * f x i
        rw [cv,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        change L (row v) j = L x j
        rw [rv]
    rw [← read]
    exact zero v h
  have divisor := boundary _ n a T U Y L K f cy L.continuous.continuousOn sub dense py chart norm roots
  have rational (i : Fin (n+1)) := scalar m a X sx L U (fun x => f x i) dominant sub op divisor
    ((continuous_apply i).comp_continuousOn cf)
    (by
      obtain ⟨P,np,h⟩ := roots i
      obtain ⟨Q,nq,e⟩ := unscale P np
      exact ⟨Q,nq,fun x hx => (e (L x) (f x i)).trans (h x hx)⟩) z zu
  have sc (x) (hx : x ∈ U) (c : ℂ) (hc : c ≠ 0) : c • x ∈ U ∧ f (c • x) = f x := by
    have e := GraphAtlas.projPt_smul x hc
    have t : c • x ∈ T := ⟨smul_ne_zero hc (sub hx).1,e.symm ▸ (sub hx).2⟩
    have eq : Y (c • x) = Y x := congrArg F e
    have u := (chart _ t (f x) (fnz x hx) ((norm x hx).2.trans eq.symm)).mpr
      (by rw [(norm x hx).1]; exact one_ne_zero)
    exact ⟨u,constant _ u x hx eq⟩
  obtain ⟨d,P,hom,nonzero,formula⟩ := common_presentation U f z zu (fnz z zu) sc rational
  refine ⟨d,P,hom,nonzero,?_⟩
  intro w nw xw ne
  let R := fun y i => eval y (P i)
  have ct : Continuous R := continuous_pi fun i => (P i).continuous_eval
  have t : w ∈ T := ⟨nw,xw⟩
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense t)
  have rt : Tendsto R (𝓝[U] w) (𝓝 (R w)) := ct.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq
    ((projector_diff ne).continuousAt.tendsto.comp rt) ((cy w t).mono sub).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,rt.eventually_ne ne] with y hy ny
  obtain ⟨c,eq⟩ := formula y hy
  have nc : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at eq
    exact ny eq
  change projPt (fun i => eval y (P i)) = Y y
  rw [eq,GraphAtlas.projPt_smul _ nc,(norm y hy).2]

end ScalarDescent
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
/-!
# Open linear projection of a smooth punctured cone
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

namespace ConeProjection

/-- Apply Schwarz to the first order remainder, on balls centered
at a moving point. This argument works in several variables. -/
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (GraphAtlas.normSum_ne_zero' nz))


end ConeProjection
open ConeProjection

theorem sourceProjection : ScalarDescent.H2 := by
  intro m a X sx
  obtain ⟨x,hx⟩ := sx.2.1.nonempty
  obtain ⟨U,V,g,_,hg,_,xV,img,_,_,imm⟩ := sx.2.2 x hx
  obtain ⟨u,hu,_⟩ := img.symm ▸ (show x ∈ X ∩ V from ⟨hx,xV⟩)
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (1,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    D.comp (ContinuousLinearMap.snd ℂ ℂ _) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    rw [show (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)) p = 1 from rfl,one_smul] at h
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne one_ne_zero
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact GraphAtlas.projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by simpa only [f,p,one_smul] using nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change D y + b • g u = D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  let B : E ≃L[ℂ] (Fin (a+1) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,HChartSpace,Module.finrank_prod,add_comm])
  let L := B.toContinuousLinearMap.comp A.toContinuousLinearMap
  have split : L.comp J = B.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change B ((A.comp J.toLinearMap) v) = B v
    rw [hA]
    rfl
  have dh := L.hasStrictFDerivAt.comp p df
  rw [split] at dh
  refine ⟨L,L (f p),?_⟩
  rw [← dh.map_nhds_eq_of_equiv,Filter.mem_map]
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  filter_upwards [fst_ne,snd_mem] with t ht hu'
  obtain ⟨gn,gx⟩ := hg.2.2 t.2 hu'
  exact ⟨f t,⟨smul_ne_zero ht gn,by rw [show f t = t.1 • g t.2 from rfl,GraphAtlas.projPt_smul _ ht]; exact gx⟩,rfl⟩
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# The missing affine chart lies over a proper hypersurface
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
namespace Missing
open Polynomial
variable {n a : ℕ}

noncomputable def form (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u v : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    MvPolynomial.eval s (P.coeff j) * u^j * v^(P.natDegree-j)

lemma scale (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u v : ℂ) :
    form P s (v*u) v = eval₂ (MvPolynomial.eval s) u P * v^P.natDegree := by
  rw [form,eval₂_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow,show v^P.natDegree = v^j * v^(P.natDegree-j) by rw [← pow_add,Nat.add_sub_of_le le]]
  ring

lemma at_infinity (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u : ℂ) :
    form P s u 0 = MvPolynomial.eval s P.leadingCoeff * u^P.natDegree := by
  rw [form,Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  intro j hj ne
  have le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [zero_pow (show P.natDegree-j ≠ 0 by omega),mul_zero]

lemma column (w : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (fun j => projPt w (j,i)) =
      (star (w i) / ∑ j, w j * star (w j)) • w := by
  funext j
  simp only [projPt,Pi.smul_apply,smul_eq_mul]
  ring

end Missing
open Missing

theorem divisorBoundary : ScalarDescent.H3 := by
  intro A _ n a T U Y L K f cy cl sub dense projective chart normalized roots
  choose Q hQ zeros using roots
  let P := fun i => MvPolynomial.finSuccEquiv ℂ (a+1) (Q i)
  have ne (i) : (P i).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ (a+1)).injective).mpr (hQ i))
  refine ⟨MvPolynomial.X 0 * ∏ i, (P i).leadingCoeff,
    mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => ne i),?_⟩
  intro x hx nonzero
  obtain ⟨w,nw,ew⟩ := projective x hx
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  rw [map_mul,MvPolynomial.eval_X,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at nonzero
  let col := fun y j => Y y (j,i)
  let b := fun y => K (col y)
  let u := fun y => L y 0 * col y i
  let Φ := fun y => form (P i) (L y) (u y) (b y)
  have cc : ContinuousOn col T := continuousOn_pi.mpr fun j =>
    (continuous_apply (j,i)).comp_continuousOn cy
  have cb : ContinuousOn b T := K.continuous.comp_continuousOn cc
  have cu : ContinuousOn u T := ((continuous_apply 0).comp_continuousOn cl).mul
    ((continuous_apply i).comp_continuousOn cc)
  have cf : ContinuousOn Φ T := by
    apply continuousOn_finsetSum
    intro j _
    exact ((((P i).coeff j).continuous_eval.comp_continuousOn cl).mul (cu.pow j)).mul (cb.pow _)
  have vanish : EqOn Φ (fun _ => 0) U := by
    intro y hy
    obtain ⟨norm,point⟩ := normalized y hy
    have e : col y = b y • f y := by
      dsimp only [b,col]
      rw [← point,column,map_smul,norm,smul_eq_mul,mul_one]
    have eq : u y = b y * (L y 0 * f y i) := by
      unfold u
      rw [e,Pi.smul_apply,smul_eq_mul]
      ring
    have zero := zeros i y hy
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at zero
    change form (P i) (L y) (u y) (b y) = 0
    rw [eq,scale]
    exact mul_eq_zero_of_left zero _
  have h : form (P i) (L x) (u x) (b x) = 0 :=
    vanish.of_subset_closure cf continuousOn_const sub dense hx
  rw [chart x hx w nw ew]
  intro hw
  have z : b x = 0 := by
    dsimp only [b,col]
    rw [← ew,column,map_smul,hw,smul_zero]
  have nz : u x ≠ 0 := by
    refine mul_ne_zero nonzero.1 ?_
    dsimp only [col]
    rw [← ew]
    exact div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi)) (GraphAtlas.normSum_ne_zero' nw)
  rw [z,at_infinity] at h
  exact mul_ne_zero (nonzero.2 i (Finset.mem_univ _)) (pow_ne_zero _ nz) h
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# A dense affine chart through a prescribed point
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
namespace GenericChart

variable {n : ℕ}

lemma avoids {ι : Type} [Countable ι] (w : ι → Fin (n+1) → ℂ) (nz : ∀ i, w i ≠ 0) :
    ∃ K : (Fin (n+1) → ℂ) →L[ℂ] ℂ, ∀ i, K (w i) ≠ 0 := by
  let ev := fun i => ContinuousLinearMap.apply ℂ ℂ (w i)
  have surj (i) : Function.Surjective (ev i) := by
    obtain ⟨j,hj⟩ : ∃ j, w i j ≠ 0 := by
      by_contra! h
      exact nz i (funext h)
    intro t
    refine ⟨(t / w i j) • ContinuousLinearMap.proj (R := ℂ) j,?_⟩
    exact div_mul_cancel₀ t hj
  have d : Dense (⋂ i, ev i ⁻¹' ({0} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (ev i).continuous)
      (fun i => (dense_compl_singleton (0 : ℂ)).preimage ((ev i).isOpenMap (surj i)))
  obtain ⟨K,hK⟩ := d.nonempty
  exact ⟨K,fun i => mem_iInter.mp hK i⟩

lemma column (w : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (fun j => projPt w (j,i)) =
      (star (w i) / ∑ j, w j * star (w j)) • w := by
  funext j
  simp only [projPt,Pi.smul_apply,smul_eq_mul]
  ring

lemma criterion (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (w : Fin (n+1) → ℂ) (nw : w ≠ 0) :
    K w ≠ 0 ↔ ∃ i, K (fun j => projPt w (j,i)) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h'
      exact nw (funext h')
    refine ⟨i,?_⟩
    rw [column,map_smul,smul_eq_mul]
    exact mul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (GraphAtlas.normSum_ne_zero' nw)) h
  rintro ⟨i,hi⟩ h
  rw [column,map_smul,h,smul_zero] at hi
  exact hi rfl

end GenericChart

open GenericChart

theorem genericChart : ScalarDescent.H4 := by
  intro A _ _ n T Y cy projective z hz
  choose! w nw ew using projective
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense T
  let E := insert (⟨z,hz⟩ : T) D
  have : Countable E := (count.insert _).to_subtype
  obtain ⟨K,hK⟩ := avoids (fun x : E => w x.val.val) (fun x => nw _ x.val.property)
  let c := fun (i : Fin (n+1)) x j => Y x (j,i)
  let U := {x | x ∈ T ∧ ∃ i, K (c i x) ≠ 0}
  have chart (x) (hx : x ∈ T) (v) (nv : v ≠ 0) (pv : projPt v = Y x) :
      x ∈ U ↔ K v ≠ 0 := by
    rw [criterion K v nv,pv]
    exact and_iff_right hx
  have inside (x : E) : x.val.val ∈ U :=
    (chart _ x.val.property _ (nw _ x.val.property) (ew _ x.val.property)).mpr (hK x)
  have sub : U ⊆ T := fun _ p => p.1
  have all : T ⊆ closure U := by
    intro x hx
    have h := mem_closure_image continuous_subtype_val.continuousAt (dense (⟨x,hx⟩ : T))
    exact closure_mono (show Subtype.val '' D ⊆ U from by
      rintro _ ⟨d,hd,rfl⟩
      exact inside ⟨d,mem_insert_of_mem _ hd⟩) h
  have cc (i) : ContinuousOn (c i) T := continuousOn_pi.mpr fun j =>
    (continuous_apply (j,i)).comp_continuousOn cy
  have ck (i) := K.continuous.comp_continuousOn (cc i)
  have op (x) (hx : x ∈ U) : U ∈ 𝓝[T] x := by
    obtain ⟨i,hi⟩ := hx.2
    filter_upwards [self_mem_nhdsWithin, (ck i x hx.1).tendsto.eventually (eventually_ne_nhds hi)]
      with y hy hy'
    exact ⟨hy,i,hy'⟩
  let f := fun x => (K (w x))⁻¹ • w x
  have normalized (x) (hx : x ∈ U) : K (f x) = 1 ∧ projPt (f x) = Y x := by
    have h := (chart x hx.1 _ (nw x hx.1) (ew x hx.1)).mp hx
    unfold f
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h,GraphAtlas.projPt_smul _ (inv_ne_zero h)]
    exact ⟨rfl,ew x hx.1⟩
  have loc (x) (hx : x ∈ U) (i) (hi : K (c i x) ≠ 0) :
      f x = (K (c i x))⁻¹ • c i x := by
    obtain ⟨norm,proj⟩ := normalized x hx
    have e : c i x = K (c i x) • f x := by
      dsimp only [c]
      rw [← proj,column,map_smul,norm,smul_eq_mul,mul_one]
    exact (inv_smul_eq_iff₀ hi).mpr e |>.symm
  refine ⟨U,K,f,inside ⟨⟨z,hz⟩,mem_insert _ _⟩,sub,all,op,chart,normalized,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hx.2
    refine ((((ck i).mono sub x hx).inv₀ hi).smul ((cc i).mono sub x hx)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin, ((ck i).mono sub x hx).tendsto.eventually (eventually_ne_nhds hi)]
      with y hy hy'
    exact loc y hy i hy'
  intro x hx y hy eq
  obtain ⟨i,hi⟩ := hx.2
  have ce : c i x = c i y := by simp only [c,eq]
  rw [loc x hx i hi,loc y hy i (ce ▸ hi),ce]
end

section
-- Credit: @drdedge.
/-!
# Descent of a scalar algebraic root by symmetric interpolation

Replace the given projection by one adapted to the point where a
regular formula is wanted. Use a separating coordinate to interpolate
along the finite fibres. Numerator and denominator are symmetric in
the sheets, so each gives one continuous algebraic function on an
affine open with one extra coordinate. Only the special fibre needs
a nonzero interpolation denominator.

The remaining geometric projection and affine scalar questions are
independent. No normality theorem on the source is used separately.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace FiniteDescent

/-- The affine scalar input. The source is now a full complex
vector space and the equation is polynomial in its own coordinates. -/
def H1 : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ),
    IsOpen U → (∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, MvPolynomial.eval x q ≠ 0 → x ∈ U) →
    ContinuousOn f U →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       MvPolynomial.eval (Fin.cons (f x) x) P = 0) →
    ∀ z ∈ U, ∃ A B : MvPolynomial (Fin d) ℂ,
       MvPolynomial.eval z B ≠ 0 ∧
       ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x

/-- Geometric input. Use a finite linear projection adapted to
a prescribed point. The sheets over V need only be continuously
labelled locally, and a linear form separates one fibre. The
polynomial functions on the cone should form a domain algebraic
over the projected polynomial ring. -/
def H2 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ U ⊆ T, (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ p : MvPolynomial (Fin (m+1)) ℂ, (∃ t ∈ T, MvPolynomial.eval t p ≠ 0) ∧
    ∀ x ∈ T, MvPolynomial.eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
      (θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ) (V : Set (Fin (a+1) → ℂ)) (r : ℕ)
      (g : (Fin (a+1) → ℂ) → Fin r → Fin (m+1) → ℂ),
    IsOpen V ∧ M z ∈ V ∧
    (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
      ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ V) ∧
    (∀ y ∈ V, (∀ i, g y i ∈ U ∧ M (g y i) = y) ∧
      (∀ t ∈ T, M t = y → ∃ i, g y i = t)) ∧
    T ⊆ closure {t | t ∈ T ∧ M t ∈ V} ∧
    Function.Injective (fun i => θ (g (M z) i)) ∧
    (∀ y ∈ V, ∃ σ : (Fin (a+1) → ℂ) → Equiv.Perm (Fin r),
      ∀ i, ContinuousAt (fun x => g x (σ x i)) y) ∧
    (∀ A B : MvPolynomial (Fin (m+1)) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) ∧
    (∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0)

/-- Change the dominant projection in a polynomial root relation.
There is no regularity requirement on the root function. -/
def H3 : Prop :=
  ∀ (m d : ℕ) (T : Set (Fin m → ℂ))
    (L M : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) (f : (Fin m → ℂ) → ℂ),
    (∃ b, L '' T ∈ 𝓝 b) →
    (∀ A B : MvPolynomial (Fin m) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) →
    (∀ A : MvPolynomial (Fin m) ℂ,
      ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0) →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (f x) (L x)) P = 0) →
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (f x) (M x)) P = 0

/-- Interpolate algebraic values on unordered finite sheets without
division. The interpolated numerator and denominator are continuous
algebraic functions of the base and one extra variable. -/
def H4 : Prop :=
  ∀ (d r : ℕ) (V : Set (Fin d → ℂ)) (v w : (Fin d → ℂ) → Fin r → ℂ),
  let roots := fun h : (Fin d → ℂ) → Fin r → ℂ => ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
    ∀ x ∈ V, ∀ i : Fin r, MvPolynomial.eval (Fin.cons (h x i) x) P = 0
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let good := fun F : (Fin (d+1) → ℂ) → ℂ => ContinuousOn F W ∧
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t ∈ W, MvPolynomial.eval (Fin.cons (F t) t) P = 0
  roots v → roots w →
  (∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
    ContinuousAt (fun x => v x (σ x i)) y ∧ ContinuousAt (fun x => w x (σ x i)) y) →
  ∃ N D : (Fin (d+1) → ℂ) → ℂ, good N ∧ good D ∧
    ∀ x ∈ V, ∀ i, N (Fin.cons (v x i) x) = D (Fin.cons (v x i) x) * w x i ∧
      (Function.Injective (v x) → D (Fin.cons (v x i) x) ≠ 0)

open MvPolynomial

variable {m d : ℕ}

lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k

lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'

lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi


lemma all_root {U T : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    {L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)}
    {q : MvPolynomial (Fin d) ℂ} (nq : q ≠ 0)
    (op : ∀ x ∈ T, eval (L x) q ≠ 0 → x ∈ U)
    (h : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
      eval (Fin.cons (f x) (L x)) P = 0) :
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
      eval (Fin.cons (f x) (L x)) P = 0 := by
  obtain ⟨P,np,eq⟩ := h
  refine ⟨P * rename Fin.succ q,mul_ne_zero np
    ((map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nq),?_⟩
  intro x hx
  rw [map_mul,eval_rename]
  by_cases z : eval (L x) q = 0
  · apply mul_eq_zero_of_right
    simpa only [Function.comp_def,Fin.cons_succ] using z
  rw [eq x (op x hx z),zero_mul]

lemma formula_on_sheets {r : ℕ} (V : Set (Fin d → ℂ)) (op : IsOpen V)
    (U : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) (cf : ContinuousOn f U)
    (g : (Fin d → ℂ) → Fin r → Fin m → ℂ) (θ : (Fin m → ℂ) →L[ℂ] ℂ)
    (sub : ∀ y ∈ V, ∀ i, g y i ∈ U)
    (localSplit : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r),
       ∀ i, ContinuousAt (fun x => g x (σ x i)) y) :
    ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
       ContinuousAt (fun x => θ (g x (σ x i))) y ∧
       ContinuousAt (fun x => f (g x (σ x i))) y := by
  intro y hy
  obtain ⟨σ,h⟩ := localSplit y hy
  refine ⟨σ,fun i => ⟨θ.continuous.continuousAt.comp (h i),?_⟩⟩
  have t : Tendsto (fun x => g x (σ x i)) (𝓝 y) (𝓝[U] g y (σ y i)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨h i, (show ∀ᶠ x in 𝓝 y, x ∈ V from op.mem_nhds hy).mono fun x hx => sub x hx _⟩
  exact (cf _ (sub y hy _)).tendsto.comp t

theorem main : H1 → H2 → H3 → H4 → ScalarDescent.H1 := by
  intro affine project transfer interp m a X sx T L U f dom sub op basic cf hp z hz
  obtain ⟨q,nq,cover⟩ := basic
  obtain ⟨l,hl⟩ := linear_pull L
  obtain ⟨_,⟨y,hy,rfl⟩,ny⟩ := dominant_nonzero dom nq
  obtain ⟨M,θ,V,r,g,vo,vz,base,sheets,dense,separate,loc,domain,alg⟩ :=
    project m a X sx U sub op ⟨l q,⟨y,hy,(hl q y).symm ▸ ny⟩,
      fun x hx h => cover x hx (by rwa [hl] at h)⟩ z hz
  obtain ⟨p,pe⟩ := linear_poly θ
  obtain ⟨P,np,hP⟩ := alg p
  obtain ⟨Q,nQ,hQ⟩ := transfer _ _ T L M f dom domain alg (all_root nq cover hp)
  let v := fun x i => θ (g x i)
  let w := fun x i => f (g x i)
  have vp : ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0 := by
    intro x hx i
    obtain ⟨u,h⟩ := (sheets x hx).1 i
    have e := hP _ (sub u)
    rw [pe,h] at e
    exact e
  have wp : ∀ x ∈ V, ∀ i, eval (Fin.cons (w x i) x) Q = 0 := by
    intro x hx i
    obtain ⟨u,h⟩ := (sheets x hx).1 i
    have e := hQ _ (sub u)
    rw [h] at e
    exact e
  obtain ⟨N,D,hn,hd,ch⟩ := interp _ _ V v w ⟨P,np,vp⟩ ⟨Q,nQ,wp⟩
    (formula_on_sheets V vo U f cf g θ (fun y h i => ((sheets y h).1 i).1) loc)
  let W := {t : Fin (a+2) → ℂ | Fin.tail t ∈ V}
  have wo : IsOpen W :=
    vo.preimage (show Continuous (fun t : Fin (a+2) → ℂ => Fin.tail t) from
      continuous_pi fun i => continuous_apply i.succ)
  obtain ⟨b,nb,hb⟩ := base
  have wb : ∃ q : MvPolynomial (Fin (a+2)) ℂ, q ≠ 0 ∧ ∀ t, eval t q ≠ 0 → t ∈ W := by
    refine ⟨rename Fin.succ b,(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nb,?_⟩
    intro t ht
    rw [eval_rename] at ht
    exact hb _ ht
  let J : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+2) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin (m+1) → ℂ) →L[ℂ] ℂ)
      θ (fun j => (ContinuousLinearMap.proj j).comp M))
  have je (x) : J x = Fin.cons (α := fun _ => ℂ) (θ x) (M x) := by
    funext i
    cases i using Fin.cases <;> simp [J]
  have jm (x) (h : M x ∈ V) : J x ∈ W := by
    change Fin.tail (J x) ∈ V
    rwa [je,Fin.tail_cons]
  have vals (x) (t : x ∈ T) (h : M x ∈ V) :
      N (J x) = D (J x) * f x ∧ (Function.Injective (v (M x)) → D (J x) ≠ 0) := by
    obtain ⟨i,e⟩ := (sheets _ h).2 x t rfl
    have s := ch _ h i
    rw [show v (M x) i = θ x from congrArg θ e,show w (M x) i = f x from congrArg f e,← je] at s
    exact s
  obtain ⟨A,B,nb,ea⟩ := affine _ W N wo wb hn.1 hn.2 _ (jm z vz)
  obtain ⟨C,D',nd,ec⟩ := affine _ W D wo wb hd.1 hd.2 _ (jm z vz)
  obtain ⟨F,ef⟩ := linear_pull J
  refine ⟨F (A*D'),F (B*C),?_,?_⟩
  · rw [ef,map_mul,ec _ (jm _ vz)]
    exact mul_ne_zero nb (mul_ne_zero nd ((vals z (sub hz) vz).2 separate))
  let S := {x | x ∈ T ∧ M x ∈ V}
  have su : S ⊆ U := by
    intro x hx
    obtain ⟨i,e⟩ := (sheets _ hx.2).2 x hx.1 rfl
    exact e ▸ ((sheets _ hx.2).1 i).1
  have e : EqOn (fun x => eval x (F (A*D'))) (fun x => eval x (F (B*C)) * f x) S := by
    intro x hx
    dsimp only
    rw [ef,ef,map_mul,map_mul,ea _ (jm _ hx.2),ec _ (jm _ hx.2),(vals _ hx.1 hx.2).1]
    ring
  have agree := e.of_subset_closure (F (A*D')).continuous_eval.continuousOn
    ((F (B*C)).continuous_eval.continuousOn.mul cf) su (sub.trans dense)
  exact fun x hx => agree hx

end FiniteDescent
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# Change of dominant projection in algebraic root equations
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

open MvPolynomial

variable {m d : ℕ}

lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k

lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'

lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi

open MvPolynomial

variable {k : ℕ} {I : Type}

noncomputable def table (l : I → Fin k → ℂ) :
    MvPolynomial (Fin k) ℂ →+* (I → ℂ) where
  toFun p i := eval (l i) p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _


def rootOver {R A : Type} [CommRing R] [CommRing A] (e : R →+* A) (a : A) : Prop :=
  ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.eval₂ e a p = 0

lemma root_iff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    rootOver (algebraMap R A) a ↔ IsAlgebraic R a := by
  simp only [rootOver,IsAlgebraic,Polynomial.aeval_def]

lemma change_ring {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [NoZeroDivisors S] (i l : R →+* S) (j : S →+* A) (hi : Function.Injective i)
    (hl : ∀ s, rootOver l s) (a : A) (h : rootOver (j.comp i) a) :
    rootOver (j.comp l) a := by
  let : Algebra R S := l.toAlgebra
  let : Algebra S A := j.toAlgebra
  let : Algebra R A := (j.comp l).toAlgebra
  have tower : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have base : Algebra.IsAlgebraic R S := ⟨fun s => (root_iff s (R := R)).mp (hl s)⟩
  have alg : IsAlgebraic S a := by
    obtain ⟨p,np,z⟩ := h
    refine ⟨p.map i,(Polynomial.map_ne_zero_iff hi).mpr np,?_⟩
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    exact z
  exact (root_iff a (R := R)).mpr (alg.restrictScalars R)

lemma table_apply (l : I → Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) (i : I) :
    table l p i = eval (l i) p := rfl

lemma at_one (l : I → Fin k → ℂ) (f : I → ℂ)
    (P : Polynomial (MvPolynomial (Fin k) ℂ)) (i : I) :
    Polynomial.eval₂ (eval (l i)) (f i) P = (Polynomial.eval₂ (table l) f P) i := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.pow_apply,table_apply]

lemma table_roots (l : I → Fin k → ℂ) (f : I → ℂ) :
    rootOver (table l) f ↔
    ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧ ∀ i, eval (Fin.cons (f i) (l i)) P = 0 := by
  unfold rootOver
  rw [(finSuccEquiv ℂ k).surjective.exists]
  apply exists_congr
  intro P
  rw [map_ne_zero_iff _ (finSuccEquiv ℂ k).injective]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map,at_one,Pi.zero_apply]

theorem algebraicValues : FiniteDescent.H3 := by
  intro m d T L M f dom domain coord old
  obtain ⟨ls,rl⟩ := linear_pull L
  obtain ⟨ms,rm⟩ := linear_pull M
  let e := table (fun x : T => x.val)
  let R := MvPolynomial (Fin d) ℂ
  let S := e.range
  let A := T → ℂ
  let l : R →+* S := e.rangeRestrict.comp ls
  let m' : R →+* S := e.rangeRestrict.comp ms
  let j : S →+* A := S.subtype
  have eval_l (p : R) (x : T) : j (l p) x = eval (L x.val) p := rl p x.val
  have ev_m (p : R) (x : T) : j (m' p) x = eval (M x.val) p := rm p x.val
  have inj : Function.Injective l := by
    intro p q eq
    by_contra ne
    obtain ⟨_,⟨x,hx,rfl⟩,neq⟩ := dominant_nonzero dom (sub_ne_zero.mpr ne)
    have h := congrArg (fun t => j t ⟨x,hx⟩) eq
    change j (l p) _ = j (l q) _ at h
    rw [eval_l,eval_l] at h
    exact neq ((map_sub _ _ _).trans (sub_eq_zero.mpr h))
  have nz : NoZeroDivisors S := by
    constructor
    intro u v uv
    obtain ⟨P,hp⟩ := u.property
    obtain ⟨Q,hq⟩ := v.property
    have h : ∀ x ∈ T, eval x P * eval x Q = 0 := by
      intro x hx
      change (e P * e Q) (⟨x,hx⟩ : T) = 0
      rw [hp,hq]
      exact congrFun (congrArg j uv) ⟨x,hx⟩
    rcases domain P Q h with h|h
    · left
      apply Subtype.ext
      exact hp.symm.trans (funext fun x => h x.val x.property)
    right
    apply Subtype.ext
    exact hq.symm.trans (funext fun x => h x.val x.property)
  have alg (u : S) : rootOver m' u := by
    obtain ⟨P,hp⟩ := u.property
    obtain ⟨Q,nq,eq⟩ := coord P
    have a : rootOver (table (fun x : T => M x.val)) (j u) := by
      apply (table_roots (fun x : T => M x.val) (j u)).mpr
      refine ⟨Q,nq,fun x => ?_⟩
      change eval (Fin.cons (u.val x) (M x.val)) Q = 0
      rw [← hp]
      exact eq x.val x.property
    obtain ⟨p,np,z⟩ := a
    refine ⟨p,np,?_⟩
    have ev : j.comp m' = table (fun x : T => M x.val) := by
      apply RingHom.ext
      intro q
      funext x
      rw [RingHom.comp_apply,table_apply]
      exact ev_m q x
    apply (show Function.Injective j from Subtype.val_injective)
    rw [Polynomial.hom_eval₂,ev,z,map_zero]
  let F := fun x : T => f x.val
  have root : rootOver (j.comp l) F := by
    have ev : j.comp l = table (fun x : T => L x.val) := by
      apply RingHom.ext
      intro q
      funext x
      rw [RingHom.comp_apply,table_apply]
      exact eval_l q x
    rw [ev,table_roots]
    obtain ⟨Q,nq,eq⟩ := old
    exact ⟨Q,nq,fun x => eq x.val x.property⟩
  have c := change_ring l m' j inj alg F root
  have ev : j.comp m' = table (fun x : T => M x.val) := by
    apply RingHom.ext
    intro q
    funext x
    rw [RingHom.comp_apply,table_apply]
    exact ev_m q x
  rw [ev,table_roots] at c
  obtain ⟨P,np,zero⟩ := c
  exact ⟨P,np,fun x hx => zero ⟨x,hx⟩⟩
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# Interpolation of unordered finite algebraic data
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

open MvPolynomial

variable {k : ℕ} {I : Type}

variable {r d : ℕ}

noncomputable def interp (v w : Fin r → ℂ) (u : ℂ) : ℂ :=
  ∑ i, (∏ j, if j = i then 1 else u - v j) * w i

lemma permute (v w : Fin r → ℂ) (u : ℂ) (σ : Equiv.Perm (Fin r)) :
    interp (v ∘ σ) (w ∘ σ) u = interp v w u := by
  apply Fintype.sum_equiv σ
  intro i
  congr 1
  apply Fintype.prod_equiv σ
  intro j
  simp only [Function.comp_apply,σ.injective.eq_iff]

lemma plug (v w : Fin r → ℂ) (i : Fin r) :
    interp v w (v i) = (∏ j, if j = i then 1 else v i - v j) * w i := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro k _ ne
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [if_neg ne.symm,sub_self]

noncomputable def sectionValue (v w : (Fin d → ℂ) → Fin r → ℂ)
    (t : Fin (d+1) → ℂ) : ℂ := interp (v (Fin.tail t)) (w (Fin.tail t)) (t 0)

lemma csum {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x :=
  tendsto_finsetSum _ fun i _ => hf i

lemma cprod {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∏ i, f i y) x :=
  tendsto_finsetProd _ fun i _ => hf i

lemma cont_value (V : Set (Fin d → ℂ)) (v w : (Fin d → ℂ) → Fin r → ℂ)
    (localSplit : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
      ContinuousAt (fun x => v x (σ x i)) y ∧ ContinuousAt (fun x => w x (σ x i)) y) :
    ContinuousOn (sectionValue v w) {t | Fin.tail t ∈ V} := by
  intro t ht
  obtain ⟨σ,h⟩ := localSplit (Fin.tail t) ht
  have tail : ContinuousAt (fun x : Fin (d+1) → ℂ => Fin.tail x) t :=
    (continuous_pi fun i => continuous_apply i.succ).continuousAt
  have e : sectionValue v w = fun x =>
      interp (v (Fin.tail x) ∘ σ (Fin.tail x)) (w (Fin.tail x) ∘ σ (Fin.tail x)) (x 0) :=
    funext fun x => (permute _ _ _ _).symm
  rw [e]
  apply ContinuousAt.continuousWithinAt
  unfold interp
  apply csum
  intro i
  apply ContinuousAt.mul _ ((h i).2.comp tail)
  apply cprod
  intro j
  by_cases eq : j = i
  · simp only [if_pos eq]
    exact continuousAt_const
  simp only [if_neg eq]
  exact (continuous_apply 0).continuousAt.sub ((h j).1.comp tail)

lemma lifted {V : Set (Fin d → ℂ)} (h : (Fin d → ℂ) → Fin r → ℂ)
    (p : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (h x i) x) P = 0)
    (W : Set (Fin (d+1) → ℂ)) (sub : ∀ t ∈ W, Fin.tail t ∈ V) (i : Fin r) :
    rootOver (table (fun t : W => t.val)) (fun t => h (Fin.tail t.val) i) := by
  let l : W → Fin d → ℂ := fun t => Fin.tail t.val
  let g : W → ℂ := fun t => h (l t) i
  have a : rootOver (table l) g := by
    obtain ⟨P,np,eq⟩ := p
    exact (table_roots l g).mpr ⟨P,np,fun t => eq _ (sub _ t.property) i⟩
  let sh : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin (d+1)) ℂ := (rename Fin.succ).toRingHom
  have inj : Function.Injective sh := rename_injective _ (Fin.succ_injective _)
  have e : (table (fun t : W => t.val)).comp sh = table l := by
    apply RingHom.ext
    intro q
    exact funext fun t => eval_rename Fin.succ t.val q
  obtain ⟨P,np,zero⟩ := a
  refine ⟨P.map sh,(Polynomial.map_ne_zero_iff inj).mpr np,?_⟩
  rw [Polynomial.eval₂_map,e]
  exact zero

lemma interpolate_alg {V : Set (Fin d → ℂ)} (v w : (Fin d → ℂ) → Fin r → ℂ)
    (pv : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0)
    (pw : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (w x i) x) P = 0) :
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t : Fin (d+1) → ℂ, Fin.tail t ∈ V →
        eval (Fin.cons (sectionValue v w t) t) P = 0 := by
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let R := MvPolynomial (Fin (d+1)) ℂ
  let ρ := table (fun t : W => t.val)
  let : Algebra R (W → ℂ) := ρ.toAlgebra
  let S := Subalgebra.algebraicClosure R (W → ℂ)
  let u := fun t : W => t.val 0
  let a := fun i (t : W) => v (Fin.tail t.val) i
  let b := fun i (t : W) => w (Fin.tail t.val) i
  have hu : u ∈ S := by
    have e : u = algebraMap R (W → ℂ) (X 0) := funext fun t => (eval_X (f := t.val) 0).symm
    rw [e]
    exact S.algebraMap_mem _
  have ha (i) : a i ∈ S :=
    (root_iff _ (R := R)).mp (lifted v pv W (fun _ h => h) i)
  have hb (i) : b i ∈ S :=
    (root_iff _ (R := R)).mp (lifted w pw W (fun _ h => h) i)
  let F := fun t : W => sectionValue v w t.val
  have mem : F ∈ S := by
    have e : F = ∑ i, (∏ j, if j = i then (1 : W → ℂ) else u - a j) * b i := by
      funext t
      simp only [F,sectionValue,interp,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,
        ite_apply,Pi.one_apply,Pi.sub_apply,u,a,b]
    rw [e]
    apply S.sum_mem
    intro i _
    apply S.mul_mem _ (hb i)
    apply S.prod_mem
    intro j _
    split
    · exact S.one_mem
    exact S.sub_mem hu (ha j)
  have root : rootOver ρ F := (root_iff F (R := R)).mpr mem
  obtain ⟨P,np,z⟩ := (table_roots _ _).mp root
  exact ⟨P,np,fun t ht => z ⟨t,ht⟩⟩

theorem sheetInterpolation : FiniteDescent.H4 := by
  intro d r V v w roots W good pv pw localSplit
  let ones : (Fin d → ℂ) → Fin r → ℂ := fun _ _ => 1
  have po : roots ones := by
    refine ⟨X 0 - 1,?_,fun _ _ _ => ?_⟩
    · intro h
      have e := congrArg (eval (fun _ => (0 : ℂ))) h
      simp at e
    simp [ones]
  refine ⟨sectionValue v w,sectionValue v ones,
    ⟨cont_value V v w localSplit,interpolate_alg v w pv pw⟩,
    ⟨cont_value V v ones ?_,interpolate_alg v ones pv po⟩,?_⟩
  · intro y hy
    obtain ⟨σ,h⟩ := localSplit y hy
    exact ⟨σ,fun i => ⟨(h i).1,continuousAt_const⟩⟩
  intro x _ i
  simp only [sectionValue,Fin.tail_cons,Fin.cons_zero,plug,ones,mul_one,true_and]
  intro inj
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  next ne => exact sub_ne_zero.mpr (inj.ne (Ne.symm ne))
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1. Credit: @drdedge.
/-!
# A continuous algebraic branch on a principal open is regular

A complex affine space is the only source used here. The result
allows an arbitrary Euclidean open containing a principal Zariski
open. We obtain one denominator nonzero everywhere on that set.

1. LocalRegular removes common factors from a continuous rational
   function. On the quotient by a prime polynomial, a translation
   parameter is algebraic over the translated coordinates. If the
   numerator is nonzero in the quotient, the corresponding family
   of lines meeting both zero loci cannot contain a neighborhood.
   The maximum principle on moving discs gives the converse at any
   common zero near which all denominator zeros force numerator zeros.
2. PlaneRoot gives differentiability away from finitely many base
   points by factoring polynomials over the univariate coefficient
   ring. A difference quotient gives the derivative at simple roots.
   Multiplication by the leading coefficient controls the size,
   and a factor for the omitted locus gives a continuous extension.
   Removable singularities and Liouville give polynomiality.
3. LineTest obtains uniform bounds on lines through each point
   of a generic open ball. Tensor interpolation on that ball and
   polynomial identity along lines suffice for a global numerator.
-/

open Filter Topology Set Metric
namespace LocalRegular
open MvPolynomial
variable {d : ℕ}

lemma polynomial_value {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {u : A} (hu : IsAlgebraic R u) (p : Polynomial R) :
    IsAlgebraic R (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C]; exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c _ =>
    rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap _).mul (hu.pow _)

lemma evalC {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) (x : R) :
    Polynomial.eval₂RingHom a u (Polynomial.C x) = a x := by simp

lemma evalX {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) :
    Polynomial.eval₂RingHom a u Polynomial.X = u := by simp

lemma obs {p A : MvPolynomial (Fin d) ℂ} (np : p ≠ 0) (v : Fin d → ℂ)
    {D : Type} [CommRing D] [IsDomain D] (j : MvPolynomial (Fin d) ℂ →+* D)
    (u : D) (jp : j p = 0) (ja : j A ≠ 0) :
    let α := eval₂Hom (j.comp C) (fun i => j (X i) - u * j (C (v i)))
    ∃ R, R ≠ 0 ∧ j A ∣ α R := by
  intro α
  let S := MvPolynomial (Fin d) ℂ
  let π : S →+* Polynomial S := eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i)))
  have split : (Polynomial.evalRingHom (0 : S)).comp π = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [π]
    intro i
    simp [π]
    rfl
  have aC (r) : α (C r) = j (C r) := MvPolynomial.eval₂Hom_C _ _ _
  have aX (i) : α (X i) = j (X i) - u * j (C (v i)) := MvPolynomial.eval₂Hom_X' _ _ _
  have comp : (Polynomial.eval₂RingHom α u).comp π = j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show π (C r) = Polynomial.C (C r) from eval₂Hom_C _ _ _,evalC,aC]
    intro i
    rw [RingHom.comp_apply,show π (X i) = Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i))
      from eval₂Hom_X' _ _ _,map_add,map_mul,evalC,evalX,evalC,aX,aC,sub_add_cancel]
  let : Algebra S D := α.toAlgebra
  have eq (g : S) : Polynomial.aeval u (π g) = j g := DFunLike.congr_fun comp g
  have alg : IsAlgebraic S u := by
    refine ⟨π p,?_,?_⟩
    · intro he
      have h := DFunLike.congr_fun split p
      rw [RingHom.comp_apply,he,map_zero] at h
      exact np h.symm
    rw [eq,jp]
  have algA : IsAlgebraic S (j A) := eq A ▸ polynomial_value alg (π A)
  exact algA.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ja)

/-- Eliminate a translation parameter on the hypersurface ring.
This gives one nonzero obstruction that works for the whole set
of lines meeting both zero loci. -/
lemma eliminate {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p) (nd : ¬ p ∣ A)
    (v : Fin d → ℂ) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ (y : Fin d → ℂ) (t : ℂ), eval y p = 0 → eval y A = 0 → eval (y - t • v) R = 0 := by
  let S := MvPolynomial (Fin d) ℂ
  let I : Ideal S := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := S ⧸ I
  let j : S →+* Polynomial B := Polynomial.C.comp (Ideal.Quotient.mk I)
  let α : S →+* Polynomial B := eval₂Hom (j.comp C)
    (fun i => j (X i) - Polynomial.X * j (C (v i)))
  have jp : j p = 0 := by
    have he : Ideal.Quotient.mk I p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    rw [show j p = Polynomial.C (Ideal.Quotient.mk I p) from rfl,he,map_zero]
  have na : j A ≠ 0 :=
    Polynomial.C_ne_zero.mpr fun h => nd (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨R,nR,D,hD⟩ := obs (A := A) (D := Polynomial B) hp.ne_zero v j (Polynomial.X : Polynomial B) jp na
  refine ⟨R,nR,?_⟩
  intro y t yp ya
  have van (a : S) (h : a ∈ I) : eval y a = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let ρ := Polynomial.eval₂RingHom (Ideal.Quotient.lift I (eval y) van) t
  have e (q) : ρ (j q) = eval y q := by
    simp [ρ,j]
    rfl
  have shift : ρ.comp α = eval (y - t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show α (C r) = j (C r) from eval₂Hom_C _ _ _,e,eval_C,eval_C]
    intro i
    rw [RingHom.comp_apply,show α (X i) = j (X i) - Polynomial.X * j (C (v i))
      from eval₂Hom_X' _ _ _,map_sub,map_mul,e,e,eval_X,eval_C,eval_X]
    simp [ρ]
  change α R = j A * D at hD
  rw [← shift,RingHom.comp_apply,hD,map_mul,e,ya,zero_mul]
open MvPolynomial
variable {d : ℕ}

lemma ray_diff (p : MvPolynomial (Fin d) ℂ) (z v : Fin d → ℂ) :
    Differentiable ℂ (fun t : ℂ => eval (z + t • v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hp.mul ((differentiable_const _).add (differentiable_id.mul_const _))

lemma interior_zero {g : ℂ → ℂ} (dg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (greater : ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g 0‖ < ‖g t‖) :
    ∃ t ∈ closedBall (0 : ℂ) r, g t = 0 := by
  by_contra! h
  have hn : 0 < ‖g 0‖ := norm_pos_iff.mpr (h 0 (mem_closedBall_self hr.le))
  have r0 : (0 : ℂ) ∈ closure (ball 0 r) := subset_closure (mem_ball_self hr)
  have diff : DifferentiableOn ℂ (fun t => (g t)⁻¹) (closure (ball 0 r)) := by
    rw [closure_ball _ hr.ne']
    exact dg.differentiableOn.inv h
  have cmp (t) (ht : t ∈ frontier (ball (0 : ℂ) r)) : ‖(g t)⁻¹‖ ≤ (2*‖g 0‖)⁻¹ := by
    rw [frontier_ball _ hr.ne'] at ht
    rw [norm_inv]
    exact (inv_strictAnti₀ (by positivity) (greater t ht)).le
  have bad := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball diff.diffContOnCl cmp r0
  rw [norm_inv] at bad
  exact (not_lt.mpr bad) (inv_strictAnti₀ hn (by linarith))

lemma nearby {p : MvPolynomial (Fin d) ℂ} {z v : Fin d → ℂ} (zero : eval z p = 0)
    (one : eval (z + v) p ≠ 0) {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝 z, ∃ t : ℂ, x + t • v ∈ U ∧ eval (x + t • v) p = 0 := by
  let g := fun x (t : ℂ) => eval (x + t • v) p
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g z t ≠ 0 := by
    rcases ((ray_diff p z v).analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have eq : EqOn (g z) (fun _ => 0) univ :=
        (show AnalyticOnNhd ℂ (g z) univ from fun x _ => (ray_diff p z v).analyticAt x).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h
      exact (one (by simpa [g] using eq (mem_univ (1 : ℂ)))).elim
    exact h
  have cc : Continuous (fun q : (Fin d → ℂ) × ℂ => q.1 + q.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), z + t • v ∈ U :=
    (show Continuous (fun t : ℂ => z + t • v) from continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hz))
  obtain ⟨δ,hd,mem⟩ := Metric.eventually_nhds_iff.mp
    (near.and (eventually_nhdsWithin_iff.mp h))
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have all : ∀ᶠ x in 𝓝 z, ∀ t ∈ closedBall (0 : ℂ) r, x + t • v ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    exact cc.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (mem (lt_of_le_of_lt (mem_closedBall.mp ht) (by unfold r; linarith))).1)
  have bound : ∀ᶠ x in 𝓝 z, ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g x 0‖ < ‖g x t‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    have h0 : t ≠ 0 := by
      intro ht'
      rw [mem_sphere,ht',dist_self] at ht
      exact hr.ne ht
    have nz : g z t ≠ 0 :=
      (mem (show dist t 0 < δ by rw [mem_sphere.mp ht]; unfold r; linarith)).2 h0
    have d1 : Continuous (fun q : (Fin d → ℂ) × ℂ => 2 * ‖g q.1 0‖) := by
      simp only [g,zero_smul,add_zero]
      exact continuous_const.mul (p.continuous_eval.comp continuous_fst).norm
    have d2 : Continuous (fun q : (Fin d → ℂ) × ℂ => ‖g q.1 q.2‖) :=
      (p.continuous_eval.comp cc).norm
    exact (isOpen_lt d1 d2).mem_nhds (show 2 * ‖g z 0‖ < ‖g z t‖ by
      simpa [g,zero] using (norm_pos_iff.mpr nz))
  filter_upwards [all,bound] with x hx hb
  obtain ⟨t,ht,e⟩ := interior_zero (ray_diff p x v) hr hb
  exact ⟨t,hx t ht,e⟩
lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi

lemma local_divides {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p)
    {z : Fin d → ℂ} {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) (pz : eval z p = 0)
    (van : ∀ y ∈ U, eval y p = 0 → eval y A = 0) : p ∣ A := by
  obtain ⟨x,_,nx⟩ := dominant_nonzero (s := univ) ⟨z,univ_mem⟩ hp.ne_zero
  let v := x-z
  by_contra h
  obtain ⟨R,nr,e⟩ := eliminate hp h v
  have ev := nearby (v := v) pz (by simpa [v] using nx) hu hz
  obtain ⟨y,⟨t,mem,zero⟩,ny⟩ := dominant_nonzero ⟨z,ev⟩ nr
  exact ny (by simpa using e _ t zero (van _ mem zero))

lemma prime_at {B : MvPolynomial (Fin d) ℂ} {z : Fin d → ℂ} (nb : B ≠ 0) (zero : eval z B = 0) :
    ∃ p, Prime p ∧ p ∣ B ∧ eval z p = 0 := by
  induction B using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nb rfl).elim
  | h₂ b hb => exact ((hb.map (eval z)).ne_zero zero).elim
  | h₃ a p na hp ih =>
    rw [map_mul,mul_eq_zero] at zero
    rcases zero with h|h
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    obtain ⟨q,hq,dq,zq⟩ := ih na h
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,zq⟩

theorem affine_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (hu : IsOpen U) (cf : ContinuousOn f U)
    (rat : ∃ A B : MvPolynomial (Fin d) ℂ, B ≠ 0 ∧
      ∀ x ∈ U, eval x A = eval x B * f x) :
    ∃ A B : MvPolynomial (Fin d) ℂ,
      ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨A,B,nb,eq⟩ := rat
  obtain ⟨a,b,c,copr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B nb
  obtain ⟨nc,nb'⟩ := mul_ne_zero_iff.mp nb
  have simple (x) (hx : x ∈ U) : eval x a = eval x b * f x := by
    by_contra ne
    have cont := a.continuous_eval.continuousAt.sub (b.continuous_eval.continuousAt.mul
      ((cf x hx).continuousAt (hu.mem_nhds hx)))
    have ev := (cont.eventually_ne (sub_ne_zero.mpr ne)).and
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hu.mem_nhds hx)
    obtain ⟨y,⟨h,hy⟩,ny⟩ := dominant_nonzero ⟨x,ev⟩ nc
    have e := eq y hy
    rw [map_mul,map_mul,mul_assoc] at e
    exact h (sub_eq_zero.mpr (mul_left_cancel₀ ny e))
  refine ⟨a,b,fun x hx => ⟨?_,simple x hx⟩⟩
  intro h
  obtain ⟨p,hp,dv,z⟩ := prime_at nb' h
  refine hp.not_isUnit (copr (local_divides hp hu hx z ?_) dv)
  intro y hy pz
  have bv : eval y b = 0 := zero_dvd_iff.mp (pz ▸ map_dvd (eval y) dv)
  rw [simple y hy,bv,zero_mul]

end LocalRegular

namespace PlaneRoot
open Polynomial
abbrev R := Polynomial ℂ
abbrev F := Polynomial R

noncomputable def atXY (x y : ℂ) : F →+* ℂ := eval₂RingHom (evalRingHom x) y
@[simp] lemma xy_C (x y : ℂ) (p : R) : atXY x y (C p) = eval x p := by simp [atXY]
@[simp] lemma xy_X (x y : ℂ) : atXY x y X = y := by simp [atXY]

lemma xy_cont (p : F) {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun t => atXY t (f t) p) z := by
  induction p using Polynomial.induction_on with
  | C c => simp only [xy_C]; exact c.continuous.continuousAt
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n c _ =>
    simp only [map_mul,map_pow,xy_C,xy_X]
    exact c.continuous.continuousAt.mul (hf.pow _)

lemma eliminate_t {K : Type} [CommRing K] [IsDomain K] {p q : Polynomial K} (hp : Prime p) (nd : ¬p ∣ q) :
    ∃ b : K, b ≠ 0 ∧ ∀ φ : Polynomial K →+* ℂ, φ p = 0 → φ q = 0 → φ (C b) = 0 := by
  let I : Ideal (Polynomial K) := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := Polynomial K ⧸ I
  let j := Ideal.Quotient.mk I
  let : Algebra K B := @RingHom.toAlgebra K B _ _ (j.comp C)
  have e (r : Polynomial K) : aeval (j X) r = j r := by
    induction r using Polynomial.induction_on with
    | C c => rw [aeval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | monomial n c _ =>
      rw [map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
      rfl
  have alg : IsAlgebraic K (j X) :=
    ⟨p,hp.ne_zero,(e p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr dvd_rfl))⟩
  have aq : IsAlgebraic K (j q) := e q ▸ LocalRegular.polynomial_value alg q
  have nq : j q ≠ 0 :=
    fun h => nd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨b,nb,D,eD⟩ := aq.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nq)
  change j (C b) = j q * D at eD
  refine ⟨b,nb,?_⟩
  intro φ yp yq
  have van (a : Polynomial K) (h : a ∈ I) : φ a = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let l := Ideal.Quotient.lift I φ van
  have h := congrArg l eD
  rw [map_mul] at h
  change φ (C b) = φ q * l D at h
  rw [h,yq,zero_mul]

private lemma away_from_roots {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ x in cofinite, p.eval x ≠ 0 :=
  (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite

lemma avoid {p q : F} (hp : Prime p) (nd : ¬p ∣ q) :
    ∀ᶠ t : ℂ in cofinite, ∀ y, atXY t y p = 0 → atXY t y q ≠ 0 := by
  obtain ⟨b,nb,h⟩ := eliminate_t hp nd
  filter_upwards [away_from_roots nb] with x hx
  intro y yp yq
  exact hx ((xy_C x y b).symm.trans (h (atXY x y) yp yq))

lemma regular_root (p : F) {z : ℂ} {f : ℂ → ℂ} (cf : ContinuousAt f z)
    (root : ∀ᶠ x in 𝓝 z, atXY x (f x) p = 0)
    (simple : atXY z (f z) (derivative p) ≠ 0) : DifferentiableAt ℂ f z := by
  let c : R := C (f z)
  let q := p /ₘ (X - C c)
  let a := eval c p
  let g := fun t => atXY t (f t) q
  have nz : g z ≠ 0 := by
    have e := congrArg (atXY z (f z)) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p c)
    simp only [map_add,map_mul,map_sub,xy_X,xy_C,c,eval_C,sub_self,zero_mul,add_zero] at e
    exact fun h => simple (e.symm.trans h)
  have identity (x) (hx : atXY x (f x) p = 0) : (f x-f z) * g x = -eval x a := by
    have e := congrArg (atXY x (f x)) (X_sub_C_mul_divByMonic_eq_sub_modByMonic p c)
    rw [map_mul,map_sub,xy_X,xy_C,show eval x c = f z from eval_C,map_sub,hx,zero_sub,
      modByMonic_X_sub_C_eq_C_eval,xy_C] at e
    exact e
  have az : eval z a = 0 := by
    have e := identity z root.self_of_nhds
    simpa using e.symm
  have cg : ContinuousAt g z := xy_cont q cf
  have h := hasDerivAt_iff_tendsto_slope.mp (a.differentiable z).hasDerivAt
  have d := (h.neg.div (cg.tendsto.mono_left nhdsWithin_le_nhds) nz)
  refine (hasDerivAt_iff_tendsto_slope.mpr (d.congr' (f₂ := slope f z) ?_)).differentiableAt
  filter_upwards [root.filter_mono nhdsWithin_le_nhds,
    cg.tendsto.eventually_ne nz |>.filter_mono nhdsWithin_le_nhds] with x hx hn
  simp only [Pi.div_apply,slope_def_field,az,sub_zero]
  rw [← neg_div,← identity x hx]
  field_simp

lemma generic_root (p : F) (np : p ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, ∀ f : ℂ → ℂ, ContinuousAt f z →
      (∀ᶠ x in 𝓝 z, atXY x (f x) p = 0) → DifferentiableAt ℂ f z := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (np rfl).elim
  | h₂ b hb =>
    exact Eventually.of_forall fun z f _ h => ((hb.map (atXY z (f z))).ne_zero h.self_of_nhds).elim
  | h₃ a p na hp ih =>
    by_cases dv : p ∣ a
    · filter_upwards [ih na] with z hz
      intro f cf eq
      apply hz f cf
      filter_upwards [eq] with x hx
      rw [map_mul,mul_eq_zero] at hx
      rcases hx with h|h
      · have d := map_dvd (atXY x (f x)) dv
        rwa [h,zero_dvd_iff] at d
      exact h
    by_cases deg : p.natDegree = 0
    · have nc : p.coeff 0 ≠ 0 := fun h => hp.ne_zero
        ((eq_C_of_natDegree_eq_zero deg).trans (by rw [h,map_zero]))
      filter_upwards [ih na,away_from_roots nc] with z hz hn
      intro f cf eq
      apply hz f cf
      filter_upwards [eq,(p.coeff 0).continuous.continuousAt.eventually_ne hn] with x hx hnx
      rw [map_mul,eq_C_of_natDegree_eq_zero deg,xy_C] at hx
      exact (mul_eq_zero.mp hx).resolve_left hnx
    have simple : ¬p ∣ derivative p := fun h =>
      (natDegree_derivative_lt deg).not_ge (natDegree_le_of_dvd h (derivative_ne_zero.mpr deg))
    filter_upwards [ih na,avoid hp dv,avoid hp simple] with z hz sep good
    intro f cf eq
    by_cases zero : atXY z (f z) p = 0
    · apply regular_root p cf _ (good _ zero)
      filter_upwards [eq,(xy_cont a cf).eventually_ne (sep _ zero)] with x hx h
      rw [map_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_right h
    apply hz f cf
    filter_upwards [eq,(xy_cont p cf).eventually_ne zero] with x hx h
    rw [map_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left h
lemma coeff_bound (p : F) (t y : ℂ) (root : atXY t y p = 0) :
    ‖eval t p.leadingCoeff * y‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval t (p.coeff i)‖ := by
  rw [Finset.sum_range_succ,coeff_natDegree]
  change eval₂ (evalRingHom t) y p = 0 at root
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,coeff_natDegree] at root
  simp only [coe_evalRingHom] at root
  rcases le_or_gt ‖y‖ 1 with h|h
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
      (le_add_of_nonneg_left (by positivity)))
  by_cases pn : p.natDegree = 0
  · simp [pn] at root
    rw [root,zero_mul,norm_zero]
    positivity
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < ‖y‖ by linarith) (p.natDegree-1))
  rw [norm_mul,mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pn),
    ← norm_pow,← norm_mul]
  have e := eq_neg_of_add_eq_zero_right root
  rw [e,norm_neg,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le
    (show i ≤ p.natDegree - 1 by have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)

lemma extend (p : F) (np : p ≠ 0) (q : R) (nq : q ≠ 0)
    (f : ℂ → ℂ) (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (root : ∀ x, eval x q ≠ 0 → atXY x (f x) p = 0) :
    let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
    Differentiable ℂ h ∧
      ∀ x, ‖h x‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖ := by
  intro h
  let H := fun x => ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖
  have bound (x) : ‖h x‖ ≤ H x := by
    by_cases qx : eval x q = 0
    · simp only [h,qx,zero_mul,norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [h,H,eval_mul,norm_mul,← Finset.mul_sum]
    have b := coeff_bound p x (f x) (root x qx)
    rw [norm_mul] at b
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  refine ⟨?_,bound⟩
  have diff : ∀ᶠ t in cofinite, DifferentiableAt ℂ h t := by
    filter_upwards [generic_root p np,away_from_roots nq] with t ht qt
    have df := ht f (cf t qt) ((q.continuous.continuousAt.eventually_ne qt).mono root)
    exact (q.differentiable _).mul ((p.leadingCoeff.differentiable _).mul df)
  intro x
  apply AnalyticAt.differentiableAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.filter_mono (nhdsNE_le_cofinite _))
  by_cases hx : eval x q = 0
  · have ct : Continuous H := continuous_finsetSum _ fun i _ => (q*p.coeff i).continuous.norm
    have zero : H x = 0 := by simp [H,hx]
    have hx' : h x = 0 := by simp [h,hx]
    rw [ContinuousAt,hx']
    exact squeeze_zero_norm bound (zero ▸ ct.continuousAt.tendsto)
  exact q.continuous.continuousAt.mul
    (p.leadingCoeff.continuous.continuousAt.mul (cf x hx))

lemma entire_polynomial (f : ℂ → ℂ) (df : Differentiable ℂ f) (D : ℕ) (C₀ : ℝ)
    (bound : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C₀ * ‖z‖^D) :
    ∃ p : R, p.natDegree ≤ D ∧ ∀ z, eval z p = f z := by
  induction D generalizing f C₀ with
  | zero =>
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      df.continuous.continuousOn
    have b : Bornology.IsBounded (range f) := by
      apply (isBounded_closedBall (x := (0 : ℂ)) (r := max K C₀)).subset
      rintro _ ⟨z,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      rcases le_total ‖z‖ 1 with le|le
      · exact (hK z (by simpa using le)).trans (le_max_left _ _)
      exact le_max_of_le_right (by simpa using bound z le)
    exact ⟨C (f 0),by simp,fun z => (eval_C).trans (df.apply_eq_apply_of_bounded b 0 z)⟩
  | succ d ih =>
    let g := dslope f 0
    have dg : Differentiable ℂ g :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr df.differentiableOn)
    have formula (z) : z * g z = f z - f 0 := by
      simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
    have b (z) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ (C₀+‖f 0‖)*‖z‖^d := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖z‖ by linarith)
      rw [← norm_mul,formula]
      apply (norm_sub_le _ _).trans
      calc
        _ ≤ C₀ * ‖z‖^(d+1) + ‖f 0‖ * ‖z‖^(d+1) :=
          add_le_add (bound z hz) (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
        _ = _ := by ring
    obtain ⟨p,hp,e⟩ := ih g dg _ b
    refine ⟨X*p+C (f 0),natDegree_add_le_of_degree_le ?_ ?_,?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · simp
    intro z
    rw [eval_add,eval_mul,eval_X,eval_C,e,formula,sub_add_cancel]
end PlaneRoot

namespace LineTest
open MvPolynomial
variable {d : ℕ}

noncomputable def ray (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))

lemma eval_ray (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (ray b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (ray b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ray]
    intro i
    simp [ray]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p

lemma substitute (x : Fin (d+1) → ℂ) (c : ℂ) (p : Polynomial ℂ) :
    eval x (Polynomial.eval₂ C (X 0 - C c) p) = Polynomial.eval (x 0 - c) p := by
  rw [Polynomial.hom_eval₂,map_sub,eval_X,eval_C]
  have e : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun t => eval_C _
  rw [e]
  rfl

lemma box (D d : ℕ) (V : Fin d → Set ℂ) (c : Fin d → ℂ)
    (mem : ∀ i, V i ∈ 𝓝 (c i)) (h : (Fin d → ℂ) → ℂ)
    (line : ∀ b, (∀ i, b i ∈ V i) → ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (b + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ b, (∀ i, b i ∈ V i) → eval b P = h b := by
  induction d with
  | zero =>
    refine ⟨C (h c),fun b _ => ?_⟩
    rw [eval_C,Subsingleton.elim b c]
  | succ d ih =>
    let W : Set ℂ := {t | c 0 + t ∈ V 0}
    have big : W.Infinite := infinite_of_mem_nhds (0 : ℂ)
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (show V 0 ∈ 𝓝 (c 0 + (0 : ℂ)) by simpa using mem 0))
    let a := fun i : Fin (D+1) => (big.natEmbedding W i.val).val
    have inj : Function.Injective a := fun i j e => Fin.ext
      ((big.natEmbedding W).injective (Subtype.ext e))
    let add := fun (t : ℂ) (x : Fin d → ℂ) => Fin.cons (α := fun _ => ℂ) t x
    let U := fun i : Fin d => V i.succ
    have lift (t) (ht : t ∈ V 0) (x) (hx : ∀ i, x i ∈ U i) : ∀ i, add t x i ∈ V i := by
      intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => exact hx i
    have child (i : Fin (D+1)) : ∃ P : MvPolynomial (Fin d) ℂ, ∀ x,
        (∀ j, x j ∈ U j) → eval x P = h (add (c 0 + a i) x) := by
      apply ih U (Fin.tail c) (fun j => mem j.succ) (fun x => h (add (c 0+a i) x))
      intro b hb v
      have hi : c 0 + a i ∈ V 0 := (big.natEmbedding W i.val).property
      obtain ⟨p,hp,e⟩ := line _ (lift _ hi b hb) (add 0 v)
      refine ⟨p,hp,fun t => ?_⟩
      rw [e]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    choose P e using child
    let Q := fun i => Polynomial.eval₂ C (X (0 : Fin (d+1)) - C (c 0))
      (Lagrange.basis Finset.univ a i)
    refine ⟨∑ i, rename Fin.succ (P i) * Q i,?_⟩
    intro b hb
    let x := Fin.tail b
    have hx : ∀ j, x j ∈ U j := fun j => hb j.succ
    obtain ⟨p,hp,ep⟩ := line _ (lift _ (mem_of_mem_nhds (mem 0)) x hx) (add 1 0)
    have formula (t : ℂ) : Polynomial.eval t p = h (add (c 0 + t) x) := by
      rw [ep]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    have deg : p.degree < ↑(Finset.univ : Finset (Fin (D+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le hp)
    have same := formula (b 0 - c 0)
    rw [add_sub_cancel,show add (b 0) x = b from Fin.cons_self_tail b,
      Lagrange.eq_interpolate inj.injOn deg,Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at same
    rw [← same,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,eval_rename,show b ∘ Fin.succ = x from rfl,e i _ hx,Polynomial.eval_mul,
      Polynomial.eval_C,formula,show Q i = _ from rfl,substitute]

lemma polynomial (h : (Fin d → ℂ) → ℂ) (D : ℕ) (b : Fin d → ℂ)
    (line : ∀ᶠ x in 𝓝 b, ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (x + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ x, eval x P = h x := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp line
  let V := fun i => ball (b i) r
  have cond (x : Fin d → ℂ) : (∀ i, x i ∈ V i) ↔ dist x b < r := by
    rw [dist_eq_norm_sub,pi_norm_lt_iff hr]
    simp [V,dist_eq_norm_sub]
  obtain ⟨P,e⟩ := box D d V b (fun _ => ball_mem_nhds _ hr) h
    (fun x hx => hr' ((cond x).mp hx))
  refine ⟨P,fun x => ?_⟩
  let v := x-b
  obtain ⟨p,_,hp⟩ := line.self_of_nhds v
  have eq : ray b v P = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℂ)
    have ct : Continuous (fun t : ℂ => b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [ct.continuousAt.preimage_mem_nhds
      (show ball b r ∈ 𝓝 (b + (0 : ℂ) • v) by simpa using ball_mem_nhds b hr)] with t ht
    change Polynomial.eval t (ray b v P) = Polynomial.eval t p
    rw [eval_ray,hp,e _ ((cond _).mpr ht)]
  have g := hp 1
  rw [← eq,eval_ray] at g
  simpa [v] using g

end LineTest
namespace LineTest
open MvPolynomial
variable {d : ℕ}

lemma power_bound (p : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ,
      1 ≤ ‖t‖ → ‖eval (b + t • v) p‖ ≤ K * ‖t‖^D := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ _ => ⟨‖c‖,norm_nonneg _,fun _ _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    obtain ⟨N,nn,bn⟩ := hn b v
    refine ⟨M+N,add_nonneg nm nn,fun t ht => ?_⟩
    rw [map_add,add_mul]
    apply (norm_add_le _ _).trans
    exact add_le_add ((bm t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nm))
      ((bn t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nn))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨m+1,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    refine ⟨M*(‖b i‖+‖v i‖),by positivity,fun t ht => ?_⟩
    rw [map_mul,norm_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ,
      mul_mul_mul_comm M]
    apply mul_le_mul (bm t ht) _ (by positivity) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,add_mul,mul_comm ‖v i‖]
    exact add_le_add
      (le_mul_of_one_le_right (norm_nonneg _) ht) (le_refl _)

lemma sum_bound (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D := by
  let S := Finset.range (p.natDegree+1)
  choose D hD using fun i => power_bound (q*p.coeff i)
  refine ⟨∑ i ∈ S, D i,fun b v => ?_⟩
  choose K nK hK using fun i => hD i b v
  refine ⟨∑ i ∈ S, K i,fun t ht => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact (hK i t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Finset.single_le_sum (fun i _ => Nat.zero_le (D i)) hi)) (nK i))

end LineTest

namespace LineTest
open MvPolynomial
variable {d : ℕ}

lemma on_line (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ)
    (f : (Fin d → ℂ) → ℂ)
    (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (eq : ∀ x, eval x q ≠ 0 → Polynomial.eval₂ (eval x) (f x) p = 0)
    (b v : Fin d → ℂ) (qb : eval b q ≠ 0) (pb : eval b p.leadingCoeff ≠ 0)
    (D : ℕ) (K : ℝ) (bound : ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D) :
    ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧ ∀ t : ℂ,
      Polynomial.eval t r = eval (b + t • v) q *
        (eval (b + t • v) p.leadingCoeff * f (b + t • v)) := by
  let z := fun t : ℂ => b + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  let ψ := ray b v
  have nz (A) (n : eval b A ≠ 0) : ψ A ≠ 0 := by
    intro h
    have e := eval_ray b v A 0
    rw [show ray b v A = 0 from h,Polynomial.eval_zero,zero_smul,add_zero] at e
    exact n e.symm
  have lc : (p.map ψ).leadingCoeff = ψ p.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ (nz _ pb)
  have np : p.map ψ ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (by rw [lc]; exact nz _ pb)
  have em (t) : (Polynomial.evalRingHom t).comp ψ = eval (z t) :=
    RingHom.ext fun A => eval_ray b v A t
  have c (t) (h : Polynomial.eval t (ψ q) ≠ 0) : ContinuousAt (f ∘ z) t :=
    (cf _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])).comp
      ct.continuousAt
  have e (t) (h : Polynomial.eval t (ψ q) ≠ 0) :
      PlaneRoot.atXY t ((f ∘ z) t) (p.map ψ) = 0 := by
    change Polynomial.eval₂ (Polynomial.evalRingHom t) (f (z t)) (p.map ψ) = 0
    rw [Polynomial.eval₂_map,em]
    exact eq _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])
  obtain ⟨df,H⟩ := PlaneRoot.extend (p.map ψ) np (ψ q) (nz _ qb) (f ∘ z) c e
  obtain ⟨r,dr,er⟩ := PlaneRoot.entire_polynomial _ df D K (fun t ht => (H t).trans (by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ (nz _ pb)]
    apply le_trans _ (bound t ht)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_map,← map_mul]
    exact congrArg norm (eval_ray b v _ t)))
  refine ⟨r,dr,fun t => ?_⟩
  rw [er,lc]
  simp only [ψ,eval_ray,Function.comp_apply,z]

/-- Continuous algebraic functions on a complex Euclidean open
containing a principal Zariski open admit a single quotient formula
whose denominator is nowhere zero on the specified open. -/
theorem affine_root_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (big : ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, eval x q ≠ 0 → x ∈ U)
    (cf : ContinuousOn f U)
    (root : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       eval (Fin.cons (f x) x) P = 0) :
    ∃ A B : MvPolynomial (Fin d) ℂ, ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨q,nq,mem⟩ := big
  obtain ⟨P,nP,zero⟩ := root
  let p := finSuccEquiv ℂ d P
  have np : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℂ d).injective).mpr nP
  have eq (x) (n : eval x q ≠ 0) : Polynomial.eval₂ (eval x) (f x) p = 0 := by
    have e := zero x (mem _ n)
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at e
    exact e
  have ct (x) (n : eval x q ≠ 0) : ContinuousAt f x :=
    (cf x (mem _ n)).continuousAt (op.mem_nhds (mem _ n))
  let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
  let B := q * p.leadingCoeff
  have nb : B ≠ 0 := mul_ne_zero nq (Polynomial.leadingCoeff_ne_zero.mpr np)
  obtain ⟨b,_,ne⟩ := LocalRegular.dominant_nonzero (s := univ) ⟨0,univ_mem⟩ nb
  obtain ⟨D,k⟩ := sum_bound p q
  have all : ∀ᶠ x in 𝓝 b, ∀ v, ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t r = h (x + t • v) := by
    filter_upwards [B.continuous_eval.continuousAt.eventually_ne ne] with x nx
    intro v
    rw [show B = q * p.leadingCoeff from rfl,map_mul,mul_ne_zero_iff] at nx
    obtain ⟨K,hK⟩ := k x v
    exact on_line p q f ct eq x v nx.1 nx.2 D K hK
  obtain ⟨A,hA⟩ := polynomial h D b all
  apply LocalRegular.affine_regular d U f op cf
  refine ⟨A,B,nb,fun x _ => ?_⟩
  rw [hA,show B = q*p.leadingCoeff from rfl,map_mul,mul_assoc]

end LineTest

theorem scalarRegularity : FiniteDescent.H1 := by
  intro d U f op big cf root z hz
  obtain ⟨A,B,h⟩ := LineTest.affine_root_regular d U f op big cf root
  exact ⟨A,B,(h z hz).1,fun x hx => (h x hx).2⟩
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ConeFacts
open MvPolynomial

variable {k : ℕ} {I : Type}

noncomputable def table (l : I → Fin k → ℂ) :
    MvPolynomial (Fin k) ℂ →+* (I → ℂ) where
  toFun p i := eval (l i) p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _


def rootOver {R A : Type} [CommRing R] [CommRing A] (e : R →+* A) (a : A) : Prop :=
  ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.eval₂ e a p = 0

lemma root_iff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    rootOver (algebraMap R A) a ↔ IsAlgebraic R a := by
  simp only [rootOver,IsAlgebraic,Polynomial.aeval_def]

lemma table_apply (l : I → Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) (i : I) :
    table l p i = eval (l i) p := rfl

lemma at_one (l : I → Fin k → ℂ) (f : I → ℂ)
    (P : Polynomial (MvPolynomial (Fin k) ℂ)) (i : I) :
    Polynomial.eval₂ (eval (l i)) (f i) P = (Polynomial.eval₂ (table l) f P) i := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.pow_apply,table_apply]

lemma table_roots (l : I → Fin k → ℂ) (f : I → ℂ) :
    rootOver (table l) f ↔
    ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧ ∀ i, eval (Fin.cons (f i) (l i)) P = 0 := by
  unfold rootOver
  rw [(finSuccEquiv ℂ k).surjective.exists]
  apply exists_congr
  intro P
  rw [map_ne_zero_iff _ (finSuccEquiv ℂ k).injective]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map,at_one,Pi.zero_apply]

theorem projection_algebraic {m a : ℕ} {X : Set (HSpace m)} (sx : CompactCharted m a X)
    (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ)) :
    let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
    ∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        eval (Fin.cons (eval x A) (L x)) P = 0 := by
  intro T A
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (0+1))
  let w : Fin (0+1) → ℂ := 1
  have nw : w ≠ 0 := one_ne_zero
  let F : C(HSpace m,HSpace 0) := ContinuousMap.const _ (projPt w)
  let D := {v : V | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (t : Fin (0+1) → ℂ), z ≠ 0 ∧ t ≠ 0 ∧
      projPt z = x ∧ projPt t = F x ∧ ∀ i, v i = z i.1 * t i.2}
  obtain ⟨_,r,g,dg,bounds,cover⟩ := chartCover m 0 a X F sx
    (fun _ _ _ _ _ => ⟨fun _ => w,differentiableAt_const _,Eventually.of_forall fun _ => ⟨nw,rfl⟩⟩)
  have samples := samplingBound _ D a r g dg bounds cover
  have rel := coneDependence _ D a samples
  let R := MvPolynomial (Fin (a+1)) ℂ
  let l := fun t : T => L t.val
  let : Algebra R (T → ℂ) := (table l).toAlgebra
  let S := Subalgebra.algebraicClosure R (T → ℂ)
  let U := table (fun t : T => t.val)
  have coord (i : Fin (m+1)) : U (MvPolynomial.X i) ∈ S := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) := ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,0)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons (EuclideanSpace.proj (i,0)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := rel M
    apply (root_iff _ (R := R)).mp
    apply (table_roots l _).mpr
    refine ⟨P,ne,?_⟩
    intro x
    let v : V := WithLp.toLp 2 (fun jk => x.val jk.1)
    have h : v ∈ D := ⟨projPt x.val,x.property.2,x.val,w,x.property.1,nw,rfl,rfl,
      fun _ => (mul_one _).symm⟩
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (U (MvPolynomial.X i) x) (l x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        exact (eval_X (f := x.val) i).symm
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        rfl
    rw [← read]
    exact zero v h
  have mem : U A ∈ S := by
    induction A using MvPolynomial.induction_on with
    | C c =>
      have e : U (C c) = algebraMap R (T → ℂ) (C c) :=
        funext fun t => (eval_C (f := t.val) c).trans (eval_C (f := l t) c).symm
      rw [e]
      exact S.algebraMap_mem _
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul_X x i hx => rw [map_mul]; exact S.mul_mem hx (coord i)
  obtain ⟨P,nP,h⟩ := (table_roots l (U A)).mp ((root_iff _ (R := R)).mpr mem)
  exact ⟨P,nP,fun x hx => h ⟨x,hx⟩⟩

end ConeFacts
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open MvPolynomial
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev R (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
def cone (X : Set (HSpace m)) : Set (V m) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma poly (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m) :
    ∃ F : Polynomial (R a), F ≠ 0 ∧ ∀ x ∈ cone X,
      (F.map (eval (L x))).eval (eval x A) = 0 := by
  obtain ⟨P,hP,h⟩ := ConeFacts.projection_algebraic sx L A
  refine ⟨finSuccEquiv ℂ (a+1) P, (map_ne_zero_iff _ (finSuccEquiv ℂ (a+1)).injective).mpr hP, ?_⟩
  intro x hx
  have t := h x hx
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at t
  exact t

lemma finite (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → {x ∈ cone X | L x = y}.Finite := by
  classical
  choose F ne h using fun i => poly sx L (MvPolynomial.X i)
  refine ⟨∏ i, (F i).leadingCoeff, Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (ne i)), ?_⟩
  intro y hy
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  let S := fun i => (↑((F i).map (eval y)).roots.toFinset : Set ℂ)
  refine (Set.Finite.pi' (t := fun i => S i) (fun i => Finset.finite_toSet _)).subset ?_
  rintro x ⟨hx,rfl⟩ i
  have z : (F i).map (eval (L x)) ≠ 0 := by
    intro he
    apply hy i (Finset.mem_univ i)
    unfold Polynomial.leadingCoeff
    rw [← Polynomial.coeff_map, he, Polynomial.coeff_zero]
  have eq := h i x hx
  rw [eval_X] at eq
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots z).mpr eq)

lemma avoid (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (L x) q ≠ 0 → eval x A ≠ 0 := by
  obtain ⟨F,nF,hF⟩ := poly sx L A
  obtain ⟨G,hG,g⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nF 0
  rw [map_zero,sub_zero] at hG g
  refine ⟨G.coeff 0, mt Polynomial.X_dvd_iff.mpr g, ?_⟩
  let f := fun x => (G.map (eval (L x))).eval (eval x A)
  have cont : Continuous f := by
    simp only [f, Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
    apply continuous_finsetSum
    intro i _
    exact ((continuous_eval _).comp L.continuous).mul ((continuous_eval A).pow i)
  have sub : closure {x ∈ cone X | eval x A ≠ 0} ⊆ {x | f x = 0} := by
    apply closure_minimal _ (isClosed_eq cont continuous_const)
    rintro x ⟨hx,hn⟩
    have t := hF x hx
    rw [hG,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at t
    exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ hn)
  intro x hx hq hz
  have e : f x = 0 := sub (dense hx)
  unfold f at e
  rw [hz,Polynomial.eval_zero_map,← Polynomial.coeff_zero_eq_eval_zero] at e
  exact hq e

theorem finite_good (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      {x ∈ cone X | L x = y}.Finite ∧ ∀ x ∈ cone X, L x = y → eval x A ≠ 0 := by
  obtain ⟨r,nr,hr⟩ := finite sx L
  obtain ⟨s,ns,hs⟩ := avoid sx L A dense
  refine ⟨r*s,mul_ne_zero nr ns,?_⟩
  intro y hy
  rw [map_mul,mul_ne_zero_iff] at hy
  exact ⟨hr y hy.1,fun x hx e => hs x hx (e.symm ▸ hy.2)⟩
end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture GraphAtlas
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

lemma closed_full (sx : CompactCharted m a X) : IsClosed (insert 0 (cone X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have nz : x ≠ 0 := fun e => hx (Or.inl e)
  have cp : ContinuousAt projPt x := by
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
  have out : projPt x ∈ Xᶜ := fun h => hx (Or.inr ⟨nz,h⟩)
  filter_upwards [cp.preimage_mem_nhds (sx.1.isClosed.isOpen_compl.mem_nhds out),
    isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set (V m))ᶜ from nz)] with z hz hn
  rintro (e|h)
  · exact hn e
  · exact hz h.2

lemma coercive (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cone X, c * ‖x‖ ≤ ‖L x‖ := by
  let K := sphere (0 : V m) 1 ∩ insert 0 (cone X)
  have compact : IsCompact K := (isCompact_sphere _ _).inter_right (closed_full sx)
  have normed : ∀ x ∈ cone X, (‖x‖ : ℂ)⁻¹ • x ∈ K := by
    intro x hx
    have hn := norm_ne_zero_iff.mpr hx.1
    have nc : (‖x‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    refine ⟨?_,Or.inr ⟨smul_ne_zero nc hx.1,?_⟩⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
    · rw [projPt_smul _ nc]
      exact hx.2
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,minz⟩ := compact.exists_isMinOn h L.continuous.norm.continuousOn
    have nz : z ≠ 0 := by
      intro e
      have t := hz.1
      rw [e,mem_sphere,dist_self] at t
      exact zero_ne_one t
    refine ⟨‖L z‖,norm_pos_iff.mpr (ker z (hz.2.resolve_left nz)),?_⟩
    intro x hx
    have t : ‖L z‖ ≤ ‖L ((‖x‖ : ℂ)⁻¹ • x)‖ := minz (normed x hx)
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_eq_div] at t
    exact (le_div_iff₀ (norm_pos_iff.mpr hx.1)).mp t
  · exact ⟨1,one_pos,fun x hx => False.elim (h ⟨_,normed x hx⟩)⟩

theorem no_escape (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (W : Set (V m)) (oW : IsOpen W) (hit : ∀ x ∈ cone X, L x = y → x ∈ W) :
    ∀ᶠ v in 𝓝 y, ∀ x ∈ cone X, L x = v → x ∈ W := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  let B := ‖y‖ + 1
  let K := closedBall (0 : V m) (B/c) ∩ insert 0 (cone X) ∩ Wᶜ
  have compact : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right oW.isClosed_compl
  have out : y ∈ (L '' K)ᶜ := by
    rintro ⟨x,⟨⟨_,hx⟩,hw⟩,eq⟩
    rcases hx with h|h
    · exact ny (eq.symm.trans (h ▸ map_zero L))
    · exact hw (hit x h eq)
  filter_upwards [(compact.image L.continuous).isClosed.isOpen_compl.mem_nhds out,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖y‖ < B by unfold B; linarith))]
    with v hv hnorm
  intro x hx e
  by_contra hn
  apply hv
  refine ⟨x,⟨⟨?_,Or.inr hx⟩,hn⟩,e⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
  exact (b x hx).trans ((congrArg norm e).le.trans (le_of_lt hnorm))

end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
def fiber (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) :=
  {x ∈ cone X | L x = y}

def branch (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) (x : V m) :=
  ∃ g : V a → V m, ContinuousAt g y ∧ g y = x ∧
    (∀ᶠ v in 𝓝 y, g v ∈ cone X ∧ L (g v) = v) ∧
    (∀ᶠ t in 𝓝 x, t ∈ cone X → g (L t) = t)

theorem sheets (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (fin : (fiber X L y).Finite)
    (br : ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ g : fiber X L y → V a → V m,
      (∀ i, ContinuousAt (g i) y ∧ g i y = i.val) ∧
      ∀ᶠ v in 𝓝 y, Function.Injective (fun i => g i v) ∧
        range (fun i => g i v) = fiber X L v := by
  classical
  let I := ↥(fiber X L y)
  let : Fintype I := fin.fintype
  choose g cg eq fg inv using fun i : I => br i.val i.property
  refine ⟨g, fun i => ⟨cg i,eq i⟩, ?_⟩
  let W := ⋃ i : I, interior {t | t ∈ cone X → g i (L t) = t}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ W := by
    intro x hx e
    let i : I := ⟨x,hx,e⟩
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (inv i)⟩
  have inj : ∀ᶠ v in 𝓝 y, ∀ i j : I, i ≠ j → g i v ≠ g j v := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => False.elim (ne e)
    have ne : g i y ≠ g j y := by rw [eq,eq]; exact fun t => e (Subtype.ext t)
    filter_upwards [((cg i).ne_iff_eventually_ne (cg j)).mp ne] with v hv
    exact fun _ => hv
  filter_upwards [inj,eventually_all.mpr fg,no_escape sx L ker ny W
    (isOpen_iUnion fun _ => isOpen_interior) hit] with v hi hf he
  refine ⟨fun i j t => Classical.byContradiction fun n => hi i j n t,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hf i
  · rintro ⟨hx,e⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he x hx e)
    have h : g i (L x) = x := interior_subset hi hx
    exact ⟨i,e ▸ h⟩
end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

lemma matching {r : ℕ} (f g : Fin r → V m)
    (fi : Function.Injective f) (_gi : Function.Injective g) (h : range f = range g) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, g (σ i) = f i := by
  classical
  choose σ s using fun i => show ∃ j, g j = f i from (show f i ∈ range g by rw [← h]; exact mem_range_self i)
  have inj : Function.Injective σ := fun i j e => fi ((s i).symm.trans ((congrArg g e).trans (s j)))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),s⟩

theorem globalize (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {U : Set (V a)} (oU : IsOpen U) (cU : IsPreconnected U)
    {z : V a} (hz : z ∈ U) (nz : ∀ y ∈ U, y ≠ 0)
    (fin : ∀ y ∈ U, (fiber X L y).Finite)
    (br : ∀ y ∈ U, ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ (r : ℕ) (g : V a → Fin r → V m),
      (∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y) ∧
      (∀ y ∈ U, ∃ σ : V a → Equiv.Perm (Fin r),
        ∀ i, ContinuousAt (fun v => g v (σ v i)) y) := by
  classical
  let n := fun y => Nat.card (fiber X L y)
  have ct : ContinuousOn n U := by
    intro y hy
    obtain ⟨g,_,h⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := n y)).congr_of_eventuallyEq
    filter_upwards [h] with v hv
    change Nat.card (fiber X L v) = Nat.card (fiber X L y)
    rw [← hv.2]
    exact (Nat.card_congr (Equiv.ofInjective _ hv.1)).symm
  let r := n z
  have eqv : ∀ y ∈ U, Nonempty (Fin r ≃ fiber X L y) := by
    intro y hy
    let : Finite (fiber X L y) := (fin y hy).to_subtype
    have e : r = Nat.card (fiber X L y) := cU.constant ct hz hy
    rw [e]
    exact ⟨(Finite.equivFin _).symm⟩
  let e := fun y hy => Classical.choice (eqv y hy)
  let g : V a → Fin r → V m := fun y i => if h : y ∈ U then (e y h i).val else 0
  have spec : ∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y := by
    intro y hy
    have eg : g y = fun i => (e y hy i).val := by funext i; simp only [g,dif_pos hy]
    rw [eg]
    refine ⟨Subtype.val_injective.comp (e y hy).injective,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (e y hy i).property
    · intro h
      exact ⟨(e y hy).symm ⟨x,h⟩,congrArg Subtype.val ((e y hy).apply_symm_apply _)⟩
  refine ⟨r,g,spec,?_⟩
  intro y hy
  obtain ⟨f,cf,hf⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
  let p := fun v i => f (e y hy i) v
  have loc : ∀ᶠ v in 𝓝 y, ∃ σ : Equiv.Perm (Fin r), ∀ i, g v (σ i) = p v i := by
    filter_upwards [hf,oU.mem_nhds hy] with v hv hu
    apply matching _ _ (hv.1.comp (e y hy).injective) (spec v hu).1
    rw [(spec v hu).2,← hv.2]
    exact (e y hy).surjective.range_comp (fun i => f i v)
  choose σ hσ using fun v => show ∃ σ : Equiv.Perm (Fin r),
      (∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i) → ∀ i, g v (σ i) = p v i from by
    by_cases b : ∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i
    · exact ⟨b.choose,fun _ => b.choose_spec⟩
    · exact ⟨1,fun h => (b h).elim⟩
  refine ⟨σ,fun i => (cf (e y hy i)).1.congr_of_eventuallyEq ?_⟩
  filter_upwards [loc] with v hv
  exact hσ v hv i
end GenericFiber
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas MvPolynomial
namespace ConeDomain
variable {a m : ℕ} {X : Set (HSpace m)}

def cone (X : Set (HSpace m)) : Set (Fin (m+1) → ℂ) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma chart (sx : CompactCharted m a X) {z : HSpace m} (hz : z ∈ X) :
    ∃ (u : HChartSpace a) (ε : ℝ) (g : HChartSpace a → Fin (m+1) → ℂ),
      HolLiftInto X (ball u ε) g ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ ball u ε, projPt (g t) = y := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨ε,hε,sub⟩ := isOpen_iff.mp hg.1 _ hw
  have ret := eventually_nhdsWithin_iff.mp
    ((inv z ⟨hz,hv⟩).tendsto.eventually (show ∀ᶠ y in 𝓝 (h z), y ∈ ball (h z) ε from ball_mem_nhds _ hε))
  refine ⟨h z,ε,g,⟨isOpen_ball,hg.2.1.mono sub,fun x hx => hg.2.2 x (sub hx)⟩,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  refine ⟨u,?_,eu⟩
  have hh := hy ⟨xy,vy⟩
  rwa [← eu,e u hu] at hh

lemma diff_eval (B : MvPolynomial (Fin (m+1)) ℂ) :
    Differentiable ℂ (fun x => eval x B) := by
  induction B using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply i)

lemma continue_ball {u v y : HChartSpace a} {ε : ℝ}
    {f : HChartSpace a → ℂ} (df : DifferentiableOn ℂ f (ball u ε))
    (hv : v ∈ ball u ε) (hy : y ∈ ball u ε) (h : ∀ᶠ x in 𝓝 v, f x = 0) :
    f y = 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (y-v)
  let l := fun t => v + L t
  let U := l ⁻¹' ball u ε
  have dl : Differentiable ℂ l := (differentiable_const v).add L.differentiable
  have o : IsOpen U := isOpen_ball.preimage dl.continuous
  have cv : Convex ℝ U := by
    let A : ℂ →ᵃ[ℝ] HChartSpace a :=
      (AffineMap.const ℝ ℂ v) + ((L.restrictScalars ℝ).toLinearMap.toAffineMap)
    exact (convex_ball u ε).affine_preimage A
  have e : l 0 = v := by simp [l]
  have r : l 1 = y := by simp [l,L]
  have hu : (0 : ℂ) ∈ U := show l 0 ∈ ball u ε by rwa [e]
  have hy' : (1 : ℂ) ∈ U := show l 1 ∈ ball u ε by rwa [r]
  have d : DifferentiableOn ℂ (f ∘ l) U := df.comp dl.differentiableOn (fun _ h => h)
  have b : (f ∘ l) =ᶠ[𝓝 0] fun _ => 0 :=
    (dl.continuous.tendsto 0).eventually (show ∀ᶠ y in 𝓝 (l 0), f y = 0 by rwa [e])
  have z := (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      cv.isPreconnected hu b hy'
  simpa only [Function.comp_apply,r] using z

def vanishes (B : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z B = 0

lemma unique_chart {u v : HChartSpace a} {ε : ℝ} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X (ball u ε) g)
    {B : MvPolynomial (Fin (m+1)) ℂ} (hv : v ∈ ball u ε)
    (h : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t))) :
    ∀ y ∈ ball u ε, vanishes B (projPt (g y)) := by
  intro y hy z nz ez
  obtain ⟨c,nc,rfl⟩ := proportional nz (hg.2.2 y hy).1 ez
  have d : DifferentiableOn ℂ (fun t => eval (c • g t) B) (ball u ε) :=
    (diff_eval B).comp_differentiableOn (hg.2.1.const_smul c)
  apply continue_ball d hv hy
  filter_upwards [h,hg.1.mem_nhds hv] with t ht htm
  exact ht _ (smul_ne_zero nc (hg.2.2 t htm).1) (projPt_smul _ nc)

def region (X : Set (HSpace m)) (B : MvPolynomial (Fin (m+1)) ℂ) :=
  {x | ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y}

lemma region_all (sx : CompactCharted m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : (X ∩ region X B).Nonempty) : X ⊆ region X B := by
  have op : IsOpen (region X B) := isOpen_setOfPred_eventually_nhds
  have closed : X ∩ closure (X ∩ region X B) ⊆ region X B := by
    rintro x ⟨hx,cl⟩
    obtain ⟨u,ε,g,hg,near⟩ := chart sx hx
    obtain ⟨y,hy,xy,ry⟩ := mem_closure_iff_nhds.mp cl _ near
    obtain ⟨v,hv,ev⟩ := hy xy
    have cv := (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hv)) (hg.2.2 v hv).1).continuousAt
    have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
      have rv : projPt (g v) ∈ region X B := ev.symm ▸ ry
      filter_upwards [cv.eventually (show ∀ᶠ z in 𝓝 (projPt (g v)), z ∈ X → vanishes B z from rv),
        hg.1.mem_nhds hv] with t ht hu
      exact ht (hg.2.2 t hu).2
    change ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro x hx
  by_contra nh
  let V := (closure (X ∩ region X B))ᶜ
  have sub : X ⊆ region X B ∪ V := fun y hy => or_iff_not_imp_right.mpr
    (fun ny => closed ⟨hy,not_not.mp ny⟩)
  obtain ⟨y,hy,ry,ny⟩ := sx.2.1.2 _ _ op isClosed_closure.isOpen_compl sub non
    ⟨x,hx,fun h => nh (closed ⟨hx,h⟩)⟩
  exact ny (subset_closure ⟨hy,ry⟩)

lemma lift_vanish {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    vanishes B (projPt z) := by
  intro w nw ew
  obtain ⟨c,_,rfl⟩ := proportional nw hz.1 ew
  let L := fun t : ℂ => t • z
  have d : Differentiable ℂ L := ((ContinuousLinearMap.id ℂ ℂ).smulRight z).differentiable
  have e : L 1 = z := one_smul _ _
  have zero : (fun t => eval (L t) B) =ᶠ[𝓝 1] fun _ => 0 := by
    have loc : ∀ᶠ w in 𝓝 (L 1), w ∈ cone X → eval w B = 0 := by rwa [e]
    filter_upwards [(d.continuous.tendsto 1).eventually loc,
      (continuousAt_id (x := (1 : ℂ))).eventually_ne one_ne_zero] with t ht nt
    exact ht ⟨smul_ne_zero nt hz.1,(projPt_smul z nt).symm ▸ hz.2⟩
  have a := (((diff_eval B).comp d).differentiableOn.analyticOnNhd isOpen_univ)
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 1) zero (mem_univ c)

lemma propagate (sx : CompactCharted m a X) {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    ∀ w ∈ cone X, eval w B = 0 := by
  obtain ⟨u,ε,g,hg,near⟩ := chart sx hz.2
  obtain ⟨v,hv,ev⟩ := near.self_of_nhds hz.2
  obtain ⟨c,nc,ec⟩ := proportional hz.1 (hg.2.2 v hv).1 ev.symm
  have cg : ContinuousAt (fun y => c • g y) v :=
    (hg.2.1.differentiableAt (hg.1.mem_nhds hv)).continuousAt.const_smul c
  have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
    have ss := h.eventually_nhds
    rw [ec] at ss
    filter_upwards [cg.eventually ss,hg.1.mem_nhds hv] with t ht hu
    rw [← projPt_smul (g t) nc]
    exact lift_vanish ⟨smul_ne_zero nc (hg.2.2 t hu).1,(projPt_smul _ nc).symm ▸ (hg.2.2 t hu).2⟩ ht
  have mem : projPt z ∈ region X B := by
    change ∀ᶠ y in 𝓝 (projPt z), y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro w hw
  have r : ∀ᶠ y in 𝓝 (projPt w), y ∈ X → vanishes B y := region_all sx ⟨_,hz.2,mem⟩ hw.2
  exact r.self_of_nhds hw.2 w hw.1 rfl

theorem cone_domain (sx : CompactCharted m a X)
    (A B : MvPolynomial (Fin (m+1)) ℂ)
    (h : ∀ x ∈ cone X, eval x A * eval x B = 0) :
    (∀ x ∈ cone X, eval x A = 0) ∨ (∀ x ∈ cone X, eval x B = 0) := by
  by_cases ha : ∀ x ∈ cone X, eval x A = 0
  · exact Or.inl ha
  push Not at ha
  obtain ⟨z,hz,nz⟩ := ha
  right
  apply propagate sx hz
  filter_upwards [A.continuous_eval.continuousAt.eventually_ne nz] with x nx hx
  exact (mul_eq_zero.mp (h x hx)).resolve_left nx

theorem cone_density (sx : CompactCharted m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : ∃ x ∈ cone X, eval x B ≠ 0) :
    cone X ⊆ closure {x | x ∈ cone X ∧ eval x B ≠ 0} := by
  obtain ⟨x,hx,nx⟩ := non
  intro z hz
  by_contra nh
  apply nx
  refine propagate sx hz ?_ x hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds nh] with t ht h
  exact not_not.mp fun n => ht (subset_closure ⟨h,n⟩)

end ConeDomain
end

section
namespace GoodProjection
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open MvPolynomial

variable {m d : ℕ}

lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k

lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'

lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi
variable {n : ℕ}
lemma avoids {ι : Type} [Countable ι] (w : ι → Fin (n+1) → ℂ) (nz : ∀ i, w i ≠ 0) :
    ∃ K : (Fin (n+1) → ℂ) →L[ℂ] ℂ, ∀ i, K (w i) ≠ 0 := by
  let ev := fun i => ContinuousLinearMap.apply ℂ ℂ (w i)
  have surj (i) : Function.Surjective (ev i) := by
    obtain ⟨j,hj⟩ : ∃ j, w i j ≠ 0 := by
      by_contra! h
      exact nz i (funext h)
    intro t
    refine ⟨(t / w i j) • ContinuousLinearMap.proj (R := ℂ) j,?_⟩
    exact div_mul_cancel₀ t hj
  have d : Dense (⋂ i, ev i ⁻¹' ({0} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (ev i).continuous)
      (fun i => (dense_compl_singleton (0 : ℂ)).preimage ((ev i).isOpenMap (surj i)))
  obtain ⟨K,hK⟩ := d.nonempty
  exact ⟨K,fun i => mem_iInter.mp hK i⟩


open ConeDomain
variable {a : ℕ} {X : Set (HSpace m)}

/-- A single form distinguishes the members of any countable family
of distinct points. No upper degree bound for the fibre is needed. -/
theorem separates {ι : Type} [Countable ι] (v : ι → Fin (m+1) → ℂ)
    (inj : Function.Injective v) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, Function.Injective (fun i => θ (v i)) := by
  let I := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨K,h⟩ := avoids (fun p : I => v p.val.1 - v p.val.2)
    (fun p => sub_ne_zero.mpr (inj.ne p.property))
  refine ⟨K,?_⟩
  intro i j e
  by_contra n
  apply h ⟨(i,j),n⟩
  rw [map_sub]
  exact sub_eq_zero.mpr e

theorem separates_set {S : Set (Fin (m+1) → ℂ)} (fin : S.Finite) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, InjOn θ S := by
  let : Countable S := fin.countable.to_subtype
  obtain ⟨θ,h⟩ := separates (fun x : S => x.val) Subtype.val_injective
  exact ⟨θ,fun x hx y hy e => congrArg Subtype.val (@h ⟨x,hx⟩ ⟨y,hy⟩ e)⟩

theorem pull_dense (sx : CompactCharted m a X)
    (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (dom : ∃ b, M '' cone X ∈ 𝓝 b)
    {V : Set (Fin (a+1) → ℂ)}
    (big : ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → y ∈ V) :
    cone X ⊆ closure {x | x ∈ cone X ∧ M x ∈ V} := by
  obtain ⟨q,nq,sub⟩ := big
  obtain ⟨_,⟨x,hx,rfl⟩,n⟩ := dominant_nonzero dom nq
  obtain ⟨F,hF⟩ := linear_pull M
  rw [← hF] at n
  apply (cone_density sx ⟨x,hx,n⟩).trans
  apply closure_mono
  rintro t ⟨ht,ne⟩
  rw [hF] at ne
  exact ⟨ht,sub _ ne⟩

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev RingOf (a : ℕ) := MvPolynomial (Fin (a+1)) ℂ
abbrev Space (a : ℕ) := Fin (a+1) → ℂ

lemma subst_poly (M : Space m →L[ℂ] Space a) (A : RingOf m)
    (F : Polynomial (RingOf a)) :
    ∃ P : RingOf m, ∀ x, eval x P = (F.map (eval (M x))).eval (eval x A) := by
  obtain ⟨L,e⟩ := linear_pull M
  refine ⟨Polynomial.eval₂ L A F,fun x => ?_⟩
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow,e]

theorem simple_relation (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) (A : RingOf m) :
    ∃ (F : Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 →
        ((Polynomial.derivative F).map (eval (M x))).eval (eval x A) ≠ 0) := by
  classical
  let Rel := fun n : ℕ => ∃ F : Polynomial (RingOf a), F ≠ 0 ∧ F.natDegree = n ∧
    ∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0
  have non : ∃ n, Rel n := by
    obtain ⟨F,hF,e⟩ := GenericFiber.poly sx M A
    exact ⟨_,F,hF,rfl,e⟩
  obtain ⟨F,nF,deg,zero⟩ := Nat.find_spec non
  have pos : F.natDegree ≠ 0 := by
    intro e
    have eq := Polynomial.eq_C_of_natDegree_eq_zero e
    have nz : F.coeff 0 ≠ 0 := fun h => nF (eq.trans (by rw [h,map_zero]))
    obtain ⟨_,⟨x,hx,rfl⟩,ne⟩ := dominant_nonzero dom nz
    apply ne
    have z := zero x hx
    rwa [eq,Polynomial.map_C,Polynomial.eval_C] at z
  obtain ⟨P,p⟩ := subst_poly M A (Polynomial.derivative F)
  have exists_ne : ∃ x ∈ cone X, eval x P ≠ 0 := by
    by_contra! z
    apply Nat.find_min non (show (Polynomial.derivative F).natDegree < Nat.find non from
      (Polynomial.natDegree_derivative_lt pos).trans_eq deg)
    exact ⟨_,Polynomial.derivative_ne_zero.mpr pos,rfl,fun x hx => (p x).symm.trans (z x hx)⟩
  obtain ⟨q,nq,hq⟩ := GenericFiber.avoid sx M P (cone_density sx exists_ne)
  exact ⟨F,q,nq,zero,fun x hx ne => (p x) ▸ hq x hx ne⟩

theorem simple_coordinates (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ (F : Fin (m+1) → Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, ∀ i, ((F i).map (eval (M x))).eval (x i) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 → ∀ i,
        ((Polynomial.derivative (F i)).map (eval (M x))).eval (x i) ≠ 0) := by
  choose F q n h g using fun i => simple_relation sx M dom (MvPolynomial.X i)
  refine ⟨F,∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ => n i),?_,?_⟩
  · intro x hx i
    simpa only [eval_X] using h i x hx
  intro x hx ne i
  rw [map_prod,Finset.prod_ne_zero_iff] at ne
  simpa only [eval_X] using g i x hx (ne i (Finset.mem_univ _))

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}

lemma curve_derivative {b : ℂ → Space a} {u : ℂ → ℂ} {c : ℂ}
    (db : HasDerivAt b 0 0) (du : HasDerivAt u c 0) (P : Polynomial (RingOf a)) :
    HasDerivAt (fun t => (P.map (eval (b t))).eval (u t))
      (((Polynomial.derivative P).map (eval (b 0))).eval (u 0) * c) 0 := by
  have coeff (A : RingOf a) : HasDerivAt (fun t => eval (b t) A) 0 0 := by
    have h := ((diff_eval A) (b 0)).hasFDerivAt.comp_hasDerivAt 0 db
    rw [map_zero] at h
    exact h
  induction P using Polynomial.induction_on with
  | C A =>
    simp only [Polynomial.derivative_C,Polynomial.map_C,Polynomial.eval_C,Polynomial.map_zero,
      Polynomial.eval_zero,zero_mul]
    exact coeff A
  | add P Q dp dq =>
    simp only [map_add,Polynomial.map_add,Polynomial.eval_add,add_mul]
    exact dp.add dq
  | monomial n A _ =>
    simp only [Polynomial.derivative_C_mul_X_pow,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,map_mul,map_natCast,Polynomial.map_natCast,Polynomial.eval_natCast]
    convert! (coeff A).mul (du.pow (n+1)) using 1
    all_goals first | rfl | simp only [Pi.pow_apply]; ring

/-- A tangent vector can be tested on holomorphic arcs. -/
def Regular (T : Set (Space m)) (M : Space m →L[ℂ] Space a) (x : Space m) : Prop :=
  ∀ (u : ℂ → Space m) (v : Space m), u 0 = x → HasDerivAt u v 0 →
    (∀ᶠ t in 𝓝 0, u t ∈ T) → M v = 0 → v = 0

theorem generic_regular (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 → Regular (cone X) M x := by
  obtain ⟨F,q,nq,h,d⟩ := simple_coordinates sx M dom
  refine ⟨q,nq,?_⟩
  rintro _ hx hn u v rfl du hu mv
  have db := M.hasFDerivAt.comp_hasDerivAt 0 du
  rw [mv] at db
  funext i
  let p : Space m →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have der := curve_derivative db (p.hasFDerivAt.comp_hasDerivAt 0 du) (F i)
  have eq : (fun t => (((F i).map (eval ((M ∘ u) t))).eval ((p ∘ u) t))) =ᶠ[𝓝 0]
      fun _ => 0 := hu.mono fun t ht => h (u t) ht i
  have z := (der.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const _ _)
  exact (mul_eq_zero.mp z).resolve_left (d _ hx hn i)

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
/-- Apply Schwarz to the first order remainder, on balls centered
at a moving point. This argument works in several variables. -/
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d


abbrev Param (a : ℕ) := ℂ × HChartSpace a

lemma lifted_chart (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}

/-- Transversality implies a continuous local section that is also
a left inverse on an entire relative neighborhood. -/
theorem local_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,ts,fs⟩ := lifted_chart sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · exact (show ContinuousAt f (r (M (f p))) by rw [e]; exact df.hasFDerivAt.continuousAt).comp d.localInverse_continuousAt
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq

theorem generic_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 →
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨q,nq,h⟩ := generic_regular sx M dom
  exact ⟨q,nq,fun x hx n => local_section sx M hx (h _ hx n)⟩
end GoodProjection
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

theorem finite_of_branch (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall 0 (‖y‖/c) ∩ insert 0 (cone X) ∩ L ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨hx,e⟩
      refine ⟨⟨?_,Or.inr hx⟩,e⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm,← e]
      exact b x hx
    · rintro ⟨⟨_,h⟩,e⟩
      refine ⟨h.resolve_left ?_,e⟩
      intro he
      subst x
      exact ny ((show L 0 = y from e).symm.trans (map_zero L))
  have compact : IsCompact (fiber X L y) := by
    rw [eq]
    exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
      (isClosed_singleton.preimage L.continuous)
  apply compact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,gx,_,loc⟩ := br x hx
  obtain ⟨W,sub,oW,hW⟩ := _root_.mem_nhds_iff.mp loc
  refine ⟨W,oW,Set.ext fun t => ⟨?_,?_⟩⟩
  · rintro ⟨ht,hc',e⟩
    have h : g (L t) = t := sub ht hc'
    rw [e,gx] at h
    exact h.symm
  · rintro rfl
    exact ⟨hW,hx⟩

theorem generic_branch (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (dom : ∃ b, L '' cone X ∈ 𝓝 b) {U : Set (V m)} {A : R m}
    (nA : ∃ x ∈ cone X, eval x A ≠ 0) (hA : ∀ x ∈ cone X, eval x A ≠ 0 → x ∈ U) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x := by
  obtain ⟨r,nr,hr⟩ := avoid sx L A (ConeDomain.cone_density sx nA)
  obtain ⟨s,ns,hs⟩ := GoodProjection.generic_section sx L dom
  refine ⟨r*s*MvPolynomial.X 0,mul_ne_zero (mul_ne_zero nr ns) (X_ne_zero _),?_⟩
  intro y hy
  rw [map_mul,map_mul,eval_X,mul_ne_zero_iff,mul_ne_zero_iff] at hy
  refine ⟨fun e => hy.2 (congrFun e 0),?_⟩
  rintro x ⟨hx,rfl⟩
  exact ⟨hA x hx (hr x hx hy.1.1),hs x hx hy.1.2⟩

end GenericFiber
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
lemma chart_open (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, ContinuousAt f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact continuousAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).continuousAt.comp continuousAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

/-- Transversality implies a continuous local section that is also
a left inverse on an entire relative neighborhood. -/
theorem open_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, (∀ᶠ y in 𝓝 (M x), ContinuousAt g y) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,cf,ts,fs⟩ := chart_open sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · let H := d.toOpenPartialHomeomorph (M ∘ f)
    have mem : H.target ∈ 𝓝 (M (f p)) := H.open_target.mem_nhds d.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [mem,tr.eventually cf] with y hy h
    exact h.comp (H.continuousAt_symm hy)
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq

theorem nearby_sections (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∀ᶠ w in 𝓝 x, w ∈ cone X →
    ∃ g : Space a → Space m, ContinuousAt g (M w) ∧ g (M w) = w ∧
      (∀ᶠ v in 𝓝 (M w), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 w, t ∈ cone X → g (M t) = t) := by
  obtain ⟨g,cg,_,right,left⟩ := open_section sx M hx regular
  filter_upwards [M.continuous.continuousAt.eventually cg,M.continuous.continuousAt.eventually right.eventually_nhds,
    left,left.eventually_nhds] with w cw rw' lw llw hw
  exact ⟨g,cw,lw hw,rw',llw⟩

end GoodProjection
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open GoodProjection
variable {m a : ℕ} {X : Set (HSpace m)}

lemma compact_fiber (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0) :
    IsCompact (fiber X L y) := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall (0 : V m) (‖y‖/c) ∩ insert 0 (cone X) ∩ {x | L x = y} := by
    ext x
    constructor
    · rintro ⟨hx,rfl⟩
      refine ⟨⟨?_,Or.inr hx⟩,rfl⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
      exact b _ hx
    rintro ⟨⟨_,hx⟩,e⟩
    rcases hx with h|h
    · exact False.elim (ny (Eq.trans (Eq.symm (show L x = y from e)) (h ▸ map_zero L)))
    exact ⟨h,e⟩
  rw [eq]
  exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
    (isClosed_eq L.continuous continuous_const)

theorem finite_branch_fiber (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  apply (compact_fiber sx L ker ny).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,e,_,inv⟩ := br x hx
  let U := interior {t | t ∈ cone X → g (L t) = t}
  refine ⟨U,isOpen_interior,Set.ext fun w => ⟨?_,?_⟩⟩
  · rintro ⟨hw,hn,he⟩
    have h : g (L w) = w := (interior_subset hw : w ∈ {t | t ∈ cone X → g (L t) = t}) hn
    rw [he,e] at h
    exact h.symm
  rintro rfl
  exact ⟨mem_interior_iff_mem_nhds.mpr inv,hx⟩

theorem near_special (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (reg : ∀ x ∈ fiber X L y, Regular (cone X) L x)
    {U : Set (V m)} (uop : ∀ x ∈ U, U ∈ 𝓝[cone X] x)
    (all : fiber X L y ⊆ U) :
    ∀ᶠ v in 𝓝 y, v ≠ 0 ∧ (fiber X L v).Finite ∧
      ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
  let W := {x | x ∈ cone X → x ∈ U ∧ branch X L (L x) x}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ interior W := by
    intro x hx e
    have r := nearby_sections sx L hx (reg x ⟨hx,e⟩)
    have t : ∀ᶠ w in 𝓝[cone X] x, w ∈ U := uop x (all ⟨hx,e⟩)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [r,eventually_nhdsWithin_iff.mp t] with w hw wu hc
    exact ⟨wu hc,hw hc⟩
  filter_upwards [no_escape sx L ker ny _ isOpen_interior hit,
    continuousAt_id.eventually_ne ny] with v hv nv
  have h : ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
    rintro x ⟨hx,rfl⟩
    exact (interior_subset (hv x hx rfl) : x ∈ W) hx
  exact ⟨nv,finite_branch_fiber sx L ker nv (fun x hx => (h _ hx).2),h⟩

end GenericFiber
end

section
namespace GenericFiber
open Set MvPolynomial

private noncomputable def joinRay {d : ℕ} (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))

private lemma eval_joinRay {d : ℕ} (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (joinRay b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (joinRay b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [joinRay]
    intro i
    simp [joinRay]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p

/-- Any set containing a principal open of complex affine space is connected
provided the defining polynomial is nonzero. Each complex line through two
points of the principal open loses only finitely many parameters. -/
theorem connected_big {a : ℕ} {U : Set (Fin (a+1) → ℂ)}
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0)
    (sub : ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ U) : IsPreconnected U := by
  let D := {y : Fin (a+1) → ℂ | eval y q ≠ 0}
  have dens : Dense D := by
    intro x
    rw [mem_closure_iff]
    intro s hs hxs
    obtain ⟨z,hz,hq⟩ := GoodProjection.dominant_nonzero ⟨x,hs.mem_nhds hxs⟩ nq
    exact ⟨z,hz,hq⟩
  suffices IsPreconnected D from this.subset_closure (fun y hy => sub y hy) (fun y _ => dens y)
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let P := joinRay x (y-x) q
  let f := fun t : ℂ => x + t • (y-x)
  have f0 : f 0 = x := by simp [f]
  have f1 : f 1 = y := by simp [f]
  have he (t : ℂ) : P.eval t = eval (f t) q := eval_joinRay _ _ _ _
  have ne : P ≠ 0 := by
    intro e
    apply hx
    have h := he 0
    rwa [f0,e,Polynomial.eval_zero,eq_comm] at h
  let T := {t : ℂ | P.IsRoot t}ᶜ
  have conn : IsPathConnected T :=
    (Polynomial.finite_setOfPred_isRoot ne).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have equiv (t) : t ∈ T ↔ f t ∈ D := by
    change P.eval t ≠ 0 ↔ eval (f t) q ≠ 0
    rw [he]
  refine ⟨f '' T, image_subset_iff.mpr (fun t ht => (equiv t).mp ht),
    ⟨0,(equiv 0).mpr (f0.symm ▸ hx),f0⟩,⟨1,(equiv 1).mpr (f1.symm ▸ hy),f1⟩,?_⟩
  exact conn.isConnected.isPreconnected.image f (show Continuous f by unfold f; fun_prop).continuousOn

end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber

def Adapted : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  ∀ U ⊆ cone X, (∀ x ∈ U, U ∈ 𝓝[cone X] x) →
  (∃ p : R m, (∃ t ∈ cone X, eval t p ≠ 0) ∧
    ∀ x ∈ cone X, eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ L : V m →L[ℂ] V a, (∀ x ∈ cone X, L x ≠ 0) ∧
    ∀ x ∈ cone X, L x = L z → x ∈ U ∧ GoodProjection.Regular (cone X) L x

def Goal : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ U ⊆ T, (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ p : MvPolynomial (Fin (m+1)) ℂ, (∃ t ∈ T, MvPolynomial.eval t p ≠ 0) ∧
    ∀ x ∈ T, MvPolynomial.eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
      (θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ) (V : Set (Fin (a+1) → ℂ)) (r : ℕ)
      (g : (Fin (a+1) → ℂ) → Fin r → Fin (m+1) → ℂ),
    IsOpen V ∧ M z ∈ V ∧
    (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
      ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ V) ∧
    (∀ y ∈ V, (∀ i, g y i ∈ U ∧ M (g y i) = y) ∧
      (∀ t ∈ T, M t = y → ∃ i, g y i = t)) ∧
    T ⊆ closure {t | t ∈ T ∧ M t ∈ V} ∧
    Function.Injective (fun i => θ (g (M z) i)) ∧
    (∀ y ∈ V, ∃ σ : (Fin (a+1) → ℂ) → Equiv.Perm (Fin r),
      ∀ i, ContinuousAt (fun x => g x (σ x i)) y) ∧
    (∀ A B : MvPolynomial (Fin (m+1)) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) ∧
    (∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0)

theorem complete (adapt : Adapted) : Goal := by
  intro m a X sx T U sub op big z hz
  obtain ⟨L,ker,regular⟩ := adapt m a X sx U sub op big z hz
  have hx : z ∈ cone X := sub hz
  obtain ⟨g,_,_,rg,_⟩ := GoodProjection.local_section sx L hx (regular z hx rfl).2
  have dom : ∃ b, L '' cone X ∈ 𝓝 b := by
    refine ⟨L z,?_⟩
    filter_upwards [rg] with v hv
    exact ⟨g v,hv⟩
  obtain ⟨A,nA,hA⟩ := big
  obtain ⟨q,nq,good⟩ := generic_branch sx L dom nA hA
  let B := {y | y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x}
  let S := interior B
  have center : L z ∈ S := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := near_special sx L ker (ker z hx) (fun x h => (regular _ h.1 h.2).2)
      op (fun x h => (regular _ h.1 h.2).1)
    exact h.mono fun v hv => ⟨hv.1,hv.2.2⟩
  have large : ∀ y, eval y q ≠ 0 → y ∈ S := fun y n =>
    mem_interior_iff_mem_nhds.mpr ((q.continuous_eval.continuousAt.eventually_ne n).mono good)
  have spec : ∀ y ∈ S, y ∈ B := fun _ h => interior_subset h
  have br : ∀ y ∈ S, ∀ x ∈ fiber X L y, branch X L y x :=
    fun y h x t => ((spec y h).2 x t).2
  have fin : ∀ y ∈ S, (fiber X L y).Finite := fun y h =>
    finite_of_branch sx L ker (spec y h).1 (br y h)
  obtain ⟨r,f,hf,cf⟩ := globalize sx L ker isOpen_interior (connected_big q nq large)
    center (fun y h => (spec y h).1) fin br
  obtain ⟨θ,sep⟩ := GoodProjection.separates_set (fin _ center)
  have mem : ∀ y ∈ S, ∀ i, f y i ∈ fiber X L y := by
    intro y hy i
    rw [← (hf y hy).2]
    exact mem_range_self i
  refine ⟨L,θ,S,r,f,isOpen_interior,center,⟨q,nq,large⟩,?_,
    GoodProjection.pull_dense sx L dom ⟨q,nq,large⟩,?_,cf,
    ConeDomain.cone_domain sx,ConeFacts.projection_algebraic sx L⟩
  · intro y hy
    refine ⟨fun i => ⟨((spec y hy).2 _ (mem y hy i)).1,(mem y hy i).2⟩,?_⟩
    intro t ht e
    change t ∈ range (f y)
    rw [(hf y hy).2]
    exact ⟨ht,e⟩
  · intro i j e
    exact (hf _ center).1 (sep (mem _ center i) (mem _ center j) e)
end GenericFiber
end

section
open MeasureTheory Set Filter Topology
namespace Transverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Real equal-dimensional Sard applied to a complex parameterization. -/
theorem singular_null (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (F : E → E) (S : Set E) (diff : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (sing : ∀ x ∈ S, ¬ Function.Surjective (fderiv ℂ F x)) :
    μ (F '' S) = 0 := by
  let J := fun x => (fderiv ℂ F x).restrictScalars ℝ
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := J) (fun x hx => ((diff x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  intro x hx
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot (f := (J x).toLinearMap)).mpr
  intro e
  apply sing x hx
  exact (LinearMap.injective_iff_surjective (f := (J x).toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp e)

abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev Mat (m a : ℕ) := V m →L[ℂ] V a
variable {m a : ℕ}

/-- Any holomorphic parametrization of an incidence relation M(t−z)=0
gives a null set of matrices at which the incidence is nontransverse. -/
theorem incident_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (F : Mat m a → Mat m a) (u : Mat m a → V m)
    (S : Set (Mat m a))
    (dF : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (du : ∀ x ∈ S, DifferentiableAt ℂ u x)
    (nz : ∀ x ∈ S, u x ≠ 0)
    (eq : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, F y (u y) = 0)
    (bad : ∀ x ∈ S, ¬ Function.Surjective ((F x).comp (fderiv ℂ u x))) :
    μ (F '' S) = 0 := by
  apply singular_null μ F S dF
  intro x hx sur
  have d := (dF x hx).hasFDerivAt.clm_apply (du x hx).hasFDerivAt
  have e := d.unique ((hasFDerivAt_const (𝕜 := ℂ) (0 : V a) x).congr_of_eventuallyEq (eq x hx))
  obtain ⟨j,nj⟩ : ∃ j, u x j ≠ 0 := by
    by_contra! h
    exact nz x hx (funext h)
  apply bad x hx
  intro v
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight ((u x j)⁻¹ • (-v))
  obtain ⟨h,hh⟩ := sur B
  refine ⟨h,?_⟩
  have z := DFunLike.congr_fun e h
  change F x (fderiv ℂ u x h) + fderiv ℂ F x h (u x) = 0 at z
  rw [hh,show B (u x) = -v from smul_inv_smul₀ nj _,← sub_eq_add_neg,sub_eq_zero] at z
  exact z
end Transverse
end

section
open Filter MeasureTheory Set Topology MvPolynomial
namespace Transverse

private lemma many_good {d : ℕ} (b v : Fin d → ℂ) (q : MvPolynomial (Fin d) ℂ)
    (good : eval b q ≠ 0) :
    ∀ᵐ t : ℂ, eval (b + t • v) q ≠ 0 := by
  let R := eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
  have he (t : ℂ) : Polynomial.eval t (R q) = eval (b + t • v) q := by
    have e : (Polynomial.evalRingHom t).comp R = eval (b + t • v) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [R]
      intro i
      simp [R]
      exact mul_comm _ _
    exact DFunLike.congr_fun e q
  have nq : R q ≠ 0 := by
    intro h
    exact good (by simpa [h] using (he 0).symm)
  rw [ae_iff]
  exact measure_mono_null (fun t h => (he t).trans (not_not.mp h))
    ((Polynomial.finite_setOfPred_isRoot nq).measure_zero volume)

/-- Apply Fubini to rays through one point off the divisor. Almost every
homothety pulls the divisor back to a null set, hence so does the identity. -/
theorem column_null {m a : ℕ} (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ {M : Mat m a | MvPolynomial.eval (M (Pi.single j 1)) q = 0} = 0 := by
  let e : V m := Pi.single j 1
  obtain ⟨b, hb⟩ : ∃ b, eval b q ≠ 0 := by
    by_contra! h
    exact nq (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight b
  have eb : B e = b := by simp only [B,e,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,Pi.single_eq_same,one_smul]
  let P := fun (M : Mat m a) (t : ℂ) => eval (b + t • M e) q ≠ 0
  have cp : Continuous (fun x : Mat m a × ℂ => b + x.2 • x.1 e) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.clm_apply continuous_const))
  have ms : MeasurableSet {x : Mat m a × ℂ | P x.1 x.2} :=
    (isOpen_ne.preimage (q.continuous_eval.comp cp)).measurableSet
  have tgood : ∀ᵐ t : ℂ, ∀ᵐ M ∂μ, P M t :=
    (Measure.ae_ae_comm (p := P) ms).mp (Eventually.of_forall fun M => many_good b (M e) q hb)
  have tn : ∀ᵐ t : ℂ, t ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton 0
  obtain ⟨t, ht, nt⟩ := (tgood.and tn).exists
  let F := fun M : Mat m a => B + t • M
  have df : Differentiable ℝ F :=
    (differentiable_const B).add (differentiable_id.const_smul t)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    df.differentiableOn (ae_iff.mp ht))
  intro M hM
  let A := t⁻¹ • (M - B)
  have h : F A = M := by simp only [F,A,smul_inv_smul₀ nt,add_sub_cancel]
  refine ⟨A,?_,h⟩
  intro n
  apply n
  change eval (M e) q = 0 at hM
  rwa [← h,show F A e = b + t • A e by change B e + t • A e = _; rw [eb]] at hM

end Transverse

open OMA.S_wp_hodge_conjecture
namespace Transverse
variable {m a : ℕ}

lemma radial_aux {x : V m} {M : Mat m a} {X : Set (HSpace m)}
    (hx : x ∈ ConeDomain.cone X) (reg : GoodProjection.Regular (ConeDomain.cone X) M x) :
    M x ≠ 0 := by
  intro zero
  apply hx.1
  apply reg (fun t => (1 + t) • x) x (by simp) _ _ zero
  · simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).const_add 1).smul_const x
  · have nz : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    filter_upwards [nz] with t ht
    exact ⟨smul_ne_zero ht hx.1,(GraphAtlas.projPt_smul x ht).symm ▸ hx.2⟩

theorem patch {A : Set (V m)} (μ : Measure (Mat m a))
    (Bad : V m → Set (Mat m a))
    (h : ∀ x ∈ A, ∃ s ∈ 𝓝[A] x, μ (⋃ y ∈ s, Bad y) = 0) :
    μ (⋃ y ∈ A, Bad y) = 0 := by
  choose! s loc nul using h
  obtain ⟨t, sub, cnt, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin loc
  have aux : μ (⋃ x ∈ t, ⋃ y ∈ s x, Bad y) = 0 :=
    (measure_biUnion_null_iff cnt).mpr fun x hx => nul x (sub hx)
  apply measure_mono_null _ aux
  intro M hM
  obtain ⟨y,hy,hmy⟩ := mem_iUnion₂.mp hM
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (cov hy)
  exact mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hyx,hmy⟩⟩
end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma strict_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} {J : E →L[ℂ] F}
    (hf : HasStrictFDerivAt f J x) (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    Tendsto (fderiv ℂ f) (𝓝 x) (𝓝 J) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have d := hf.sub J.hasStrictFDerivAt
  rw [sub_self] at d
  let b : NNReal := ⟨ε/2,(half_pos he).le⟩
  have hb : ‖(0 : E →L[ℂ] F)‖₊ < b := by rw [nnnorm_zero]; exact half_pos he
  obtain ⟨S,hS,L⟩ := d.exists_lipschitzOnWith_of_nnnorm_lt b hb
  have loc : ∀ᶠ y in 𝓝 x, S ∈ 𝓝 y := (show ∀ᶠ y in 𝓝 x, y ∈ S from hS).eventually_nhds
  filter_upwards [diff,loc] with y dy sy
  have bound := (dy.hasFDerivAt.sub J.hasFDerivAt).le_of_lipschitzOn sy L
  rw [dist_eq_norm_sub]
  exact bound.trans_lt (half_lt_self he)

lemma choose_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (J : E →L[ℂ] F) (inj : Function.Injective J) :
    ∃ L : F →L[ℂ] E, ∀ y, L (J y) = y := by
  obtain ⟨g,h⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨g.toContinuousLinearMap,fun y => LinearMap.congr_fun h y⟩

lemma inv_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} {J : E ≃L[ℂ] F}
    (hf : HasStrictFDerivAt f J.toContinuousLinearMap x)
    (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ∀ᶠ v in 𝓝 (f x), DifferentiableAt ℂ (hf.localInverse _ J x) v := by
  have hit : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℂ f y) :=
    (strict_diff hf diff).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show Function.Injective J.toContinuousLinearMap from J.injective))
  let g := hf.localInverse _ J x
  have l : ∀ᶠ y in 𝓝 x, g (f y) = y := hf.eventually_left_inverse
  rw [← hf.map_nhds_eq_of_equiv,Filter.eventually_map]
  filter_upwards [hit,diff.eventually_nhds,l.eventually_nhds] with y inj dy ly
  have sur : Function.Surjective (fderiv ℂ f y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℂ f y).toLinearMap)
      J.toLinearEquiv.finrank_eq).mp inj
  let K := (LinearEquiv.ofBijective (fderiv ℂ f y).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have df : HasStrictFDerivAt f K.toContinuousLinearMap y :=
    strict (U := {t | DifferentiableAt ℂ f t}) (fun _ h => h.differentiableWithinAt) dy
  exact (df.to_local_left_inverse ly).hasFDerivAt.differentiableAt

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain GraphAtlas
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma hol_lift (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : GoodProjection.Param a) (f : GoodProjection.Param a → Space m) (J : GoodProjection.Param a →L[ℂ] Space m) (s : Space m → GoodProjection.Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact differentiableAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).comp t differentiableAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

/-- Use an ambient projection as the coordinates on the smooth cone. -/
lemma projected (sx : CompactCharted m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ (L : Mat m a) (f : V a → V m),
      (∀ᶠ y in 𝓝 (L x), DifferentiableAt ℂ f y ∧ L (f y) = y) ∧
      ∀ᶠ t in 𝓝[cone X] x, f (L t) = t := by
  obtain ⟨u,g,J,s,rfl,dg,inj,_,near,ts,gs⟩ := hol_lift sx hx
  obtain ⟨P,l⟩ := choose_linear J inj
  have dim : Module.finrank ℂ (GoodProjection.Param a) = Module.finrank ℂ (V a) := by
    simp [GoodProjection.Param,V,HChartSpace,Module.finrank_prod,add_comm]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  let L := E.toContinuousLinearMap.comp P
  have iden : L.comp J = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro z
    exact congrArg E (l z)
  have df := L.hasStrictFDerivAt.comp u dg
  rw [iden] at df
  let r := df.localInverse _ E u
  have dn : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ (L ∘ g) y :=
    near.mono fun y hy => L.differentiableAt.comp y hy
  refine ⟨L,g ∘ r,?_,?_⟩
  · filter_upwards [inv_near df dn,df.localInverse_tendsto.eventually near,df.eventually_right_inverse]
      with y dy dg' hy
    exact ⟨dg'.comp y dy,hy⟩
  filter_upwards [gs, ts.eventually df.eventually_left_inverse] with t ht e
  change r (L (g (s t))) = s t at e
  rw [ht] at e
  exact (congrArg g e).trans ht

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma regular_of_injective {L M : Mat m a} {f : V a → V m} {x : V m}
    (diff : DifferentiableAt ℂ f (L x)) (inv : ∀ᶠ t in 𝓝[cone X] x, f (L t) = t)
    (inj : Function.Injective (M.comp (fderiv ℂ f (L x)))) : Regular (cone X) M x := by
  intro u v e d mem kill
  subst x
  have tend := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt.tendsto,mem⟩
  have eq : f ∘ L ∘ u =ᶠ[𝓝 0] u := tend.eventually inv
  have t : fderiv ℂ f (L (u 0)) (L v) = v :=
    ((diff.hasFDerivAt.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 d)).congr_of_eventuallyEq
      eq.symm).unique d
  have z : L v = 0 := by
    apply inj
    rw [map_zero,ContinuousLinearMap.comp_apply,t,kill]
  rw [z,map_zero] at t
  exact t.symm

lemma exists_regular (sx : CompactCharted m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ L : Mat m a, ∀ᶠ M in 𝓝 L, Regular (cone X) M x := by
  obtain ⟨L,f,near,inv⟩ := projected sx hx
  obtain ⟨diff,_⟩ := near.self_of_nhds
  let D := fderiv ℂ f (L x)
  have e : L.comp D = ContinuousLinearMap.id ℂ (V a) := by
    have eq : (L ∘ f) =ᶠ[𝓝 (L x)] id := near.mono fun _ h => h.2
    exact ((L.hasFDerivAt.comp (L x) diff.hasFDerivAt).congr_of_eventuallyEq eq.symm).unique
      (hasFDerivAt_id _)
  have stay : ∀ᶠ M in 𝓝 L, Function.Injective (M.comp D) := by
    have c : Continuous (fun M : Mat m a => M.comp D) :=
      ((ContinuousLinearMap.compL ℂ (V a) (V m) (V a)).continuous).clm_apply continuous_const
    have o : IsOpen {M : Mat m a | Function.Injective (M.comp D)} :=
      ContinuousLinearMap.isOpen_injective.preimage c
    exact o.mem_nhds (show Function.Injective (L.comp D) by rw [e]; exact Function.injective_id)
  exact ⟨L,stay.mono fun M h => regular_of_injective diff inv h⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology
namespace Transverse
variable {m a : ℕ}
noncomputable section

def col (j : Fin (m+1)) : Mat m a →L[ℂ] V a :=
  ContinuousLinearMap.apply ℂ (V a) (Pi.single j 1)

def ray (j : Fin (m+1)) : V a →L[ℂ] Mat m a :=
  ContinuousLinearMap.smulRightL ℂ (V m) (V a) (ContinuousLinearMap.proj j)

lemma ray_apply (j : Fin (m+1)) (v : V a) (x : V m) : ray j v x = x j • v := rfl

lemma col_ray (j : Fin (m+1)) (v : V a) : col j (ray j v) = v := by
  change ray j v (Pi.single j 1) = v
  rw [ray_apply,Pi.single_eq_same,one_smul]

def sweep (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) : Mat m a :=
  S - ray j ((u S j)⁻¹ • S (u S))

lemma sweep_eq (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0) :
    sweep j u S (u S) = 0 := by
  unfold sweep
  change S (u S) - ray j ((u S j)⁻¹ • S (u S)) (u S) = 0
  rw [ray_apply,smul_inv_smul₀ ne,sub_self]

lemma sweep_diff (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0)
    (du : DifferentiableAt ℂ u S) : DifferentiableAt ℂ (sweep j u) S := by
  have c : DifferentiableAt ℂ (fun T => u T j) S :=
    ((ContinuousLinearMap.proj j : V m →L[ℂ] ℂ).differentiableAt.comp S du)
  exact differentiableAt_id.sub ((ray (a:=a) j).differentiableAt.comp S
    ((c.inv ne).smul (differentiableAt_id.clm_apply du)))

lemma sweep_hit (j : Fin (m+1)) (φ : V a → V m) (M : Mat m a) (w : V a)
    (ne : φ w j ≠ 0) (kill : M (φ w) = 0) :
    ∃ S : Mat m a, col j S = w ∧ sweep j (φ ∘ col j) S = M := by
  let v := w - col j M
  let S := M + ray j v
  have e : col j S = w := by unfold S v; rw [map_add,col_ray,add_sub_cancel]
  refine ⟨S,e,?_⟩
  unfold sweep
  rw [Function.comp_apply,e]
  change M + ray j v - ray j ((φ w j)⁻¹ • (M (φ w) + ray j v (φ w))) = M
  rw [kill,zero_add,ray_apply,inv_smul_smul₀ ne,add_sub_cancel_right]

end
end Transverse
end

section
open MeasureTheory Set Filter Topology MvPolynomial
namespace Transverse
variable {m a : ℕ}

theorem swept_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (u : Mat m a → V m)
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ (sweep j u '' {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S ∧
      (eval (col j S) q = 0 ∨ ¬ Function.Surjective ((sweep j u S).comp (fderiv ℂ u S)))}) = 0 := by
  let F := sweep j u
  let D := {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S}
  let A := {S ∈ D | eval (col j S) q = 0}
  let B := {S ∈ D | ¬ Function.Surjective ((F S).comp (fderiv ℂ u S))}
  have nA : μ (F '' A) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    · exact fun S hS => ((sweep_diff j u S hS.1.1 hS.1.2).restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null (fun _ h => h.2) (column_null μ j q nq)
  have nB : μ (F '' B) = 0 := by
    refine incident_null μ F u B (fun S h => sweep_diff j u S h.1.1 h.1.2)
      (fun _ h => h.1.2) ?_ ?_ (fun _ h => h.2)
    · intro S h e
      exact h.1.1 (congrFun e j)
    · intro S h
      have c : ContinuousAt (fun T => u T j) S :=
        (continuous_apply j).continuousAt.comp h.1.2.continuousAt
      exact (c.eventually_ne h.1.1).mono fun T ht => sweep_eq j u T ht
  apply measure_mono_null _ (measure_union_null nA nB)
  rintro _ ⟨S,⟨ns,ds,h⟩,rfl⟩
  rcases h with h|h
  · exact Or.inl ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩
  · exact Or.inr ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture MvPolynomial
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma singular_of_not_regular {t z : V m} {L M : Mat m a} {f : V a → V m}
    (d : DifferentiableAt ℂ f (L t)) (inv : ∀ᶠ y in 𝓝[cone X] t, f (L y) = y)
    {j : Fin (m+1)} {S : Mat m a} (cs : col j S = L t)
    (bad : ¬ Regular (cone X) M t) :
    ¬ Function.Surjective (M.comp (fderiv ℂ ((fun w => f w - z) ∘ col j) S)) := by
  intro sur
  apply bad
  apply regular_of_injective d inv
  apply (LinearMap.injective_iff_surjective (f := (M.comp (fderiv ℂ f (L t))).toLinearMap)).mpr
  intro v
  obtain ⟨h,e⟩ := sur v
  refine ⟨col j h,?_⟩
  have df : HasFDerivAt (fun w => f w - z) (fderiv ℂ f (L t)) (col j S) := by
    rw [cs]
    exact d.hasFDerivAt.sub_const z
  have eq := (df.comp S (col j).hasFDerivAt).fderiv
  rw [eq] at e
  exact e

def bad (X : Set (HSpace m)) (U : Set (V m)) (z t : V m) : Set (Mat m a) :=
  {M | M (t-z) = 0 ∧ ¬ (t ∈ U ∧ Regular (cone X) M t)}

theorem bad_null (sx : CompactCharted m a X) (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    {U : Set (V m)} {p : MvPolynomial (Fin (m+1)) ℂ}
    (np : ∃ t ∈ cone X, eval t p ≠ 0) (sub : ∀ t ∈ cone X, eval t p ≠ 0 → t ∈ U)
    (z : V m) : μ (⋃ t ∈ cone X \ {z}, bad X U z t) = 0 := by
  apply patch μ
  rintro x ⟨hx,nx⟩
  obtain ⟨j,nj⟩ : ∃ j, (x-z) j ≠ 0 := by
    by_contra! e
    exact nx (sub_eq_zero.mp (funext e))
  obtain ⟨L,f,df,inv⟩ := projected sx hx
  obtain ⟨q,nq,avoid⟩ := GenericFiber.avoid sx L p (cone_density sx np)
  let φ := fun w => f w - z
  let u : Mat m a → V m := φ ∘ col j
  let W := {t | t ∈ cone X ∧ (t-z) j ≠ 0 ∧ f (L t) = t ∧
    DifferentiableAt ℂ f (L t) ∧ ∀ᶠ y in 𝓝[cone X] t, f (L y) = y}
  have w : W ∈ 𝓝[cone X] x := by
    have c : Continuous (fun t : V m => (t-z) j) :=
      (continuous_apply j).comp (continuous_id.sub continuous_const)
    have left : ∀ᶠ y in 𝓝 x, y ∈ cone X → f (L y) = y := eventually_nhdsWithin_iff.mp inv
    filter_upwards [self_mem_nhdsWithin, inv, (c.continuousAt.eventually_ne nj).filter_mono
      nhdsWithin_le_nhds, (L.continuous.continuousAt.eventually df).filter_mono nhdsWithin_le_nhds,
      left.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t h e ne d l
    exact ⟨h,ne,e,d.1,eventually_nhdsWithin_iff.mpr l⟩
  refine ⟨W,nhdsWithin_mono x sdiff_subset w,?_⟩
  apply measure_mono_null _ (swept_null μ j u q nq)
  intro M hm
  obtain ⟨t,⟨ht,ne,ft,dt,lt⟩,kill,b⟩ := mem_iUnion₂.mp hm
  have et : φ (L t) = t - z := by unfold φ; rw [ft]
  obtain ⟨S,cs,eq⟩ := sweep_hit j φ M (L t) (by rw [et]; exact ne) (by rw [et]; exact kill)
  have du : DifferentiableAt ℂ u S := by
    have d : DifferentiableAt ℂ φ (col j S) := by rw [cs]; exact dt.sub_const z
    exact d.comp S (col j).differentiableAt
  refine ⟨S,⟨?_,du,?_⟩,eq⟩
  · unfold u; rw [Function.comp_apply,cs,et]; exact ne
  · by_cases h : eval (col j S) q = 0
    · exact Or.inl h
    right
    change sweep j u S = M at eq
    rw [eq]
    apply singular_of_not_regular dt lt cs
    intro r
    rw [cs] at h
    exact b ⟨sub _ ht (avoid _ ht h),r⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

theorem adapted : GenericFiber.Adapted := by
  intro m a X sx U sub _ big z uz
  obtain ⟨p,np,hp⟩ := big
  have hz : z ∈ cone X := sub uz
  let μ : Measure (Mat m a) := Measure.addHaar
  obtain ⟨L,stay⟩ := exists_regular sx hz
  let B := fun c : V m => ⋃ t ∈ cone X \ {c}, (bad X U c t : Set (Mat m a))
  have none : μ (B 0 ∪ B z) = 0 := measure_union_null (bad_null sx μ np hp 0) (bad_null sx μ np hp z)
  obtain ⟨M,reg,out⟩ : ∃ M : Mat m a, Regular (cone X) M z ∧ M ∉ B 0 ∪ B z := by
    by_contra! h
    have small := measure_mono_null (show {M : Mat m a | Regular (cone X) M z} ⊆ B 0 ∪ B z
      from fun M hM => h M hM) none
    exact (Measure.measure_pos_of_mem_nhds μ (show {M : Mat m a | Regular (cone X) M z} ∈ 𝓝 L from stay)).ne' small
  refine ⟨M,?_,?_⟩
  · intro t ht kill
    apply out
    left
    apply mem_iUnion₂.mpr
    refine ⟨t,⟨ht,ht.1⟩,?_,fun h => radial_aux ht h.2 kill⟩
    rwa [sub_zero]
  · intro t ht eq
    by_cases e : t = z
    · subst t
      exact ⟨uz,reg⟩
    by_contra no
    apply out
    right
    exact mem_iUnion₂.mpr ⟨t,⟨ht,e⟩,by rw [map_sub,eq,sub_self],no⟩

theorem projection : GenericFiber.Goal := GenericFiber.complete adapted

end Transverse
end

theorem holomorphic_maps_are_regular : ProjectiveRegularity :=
  ProjectiveGraph.main
    (ScalarDescent.main
      (FiniteDescent.main scalarRegularity (Transverse.projection) algebraicValues sheetInterpolation)
      sourceProjection divisorBoundary genericChart)
    chartCover samplingBound coneDependence


section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial

namespace Chow
variable {d r : ℕ}

noncomputable def normForm (v : (Fin d → ℂ) → Fin r → ℂ) (t : Fin (d+1) → ℂ) :=
  ∏ i, (t 0 - v (Fin.tail t) i)

lemma norm_cont (V : Set (Fin d → ℂ)) (v : (Fin d → ℂ) → Fin r → ℂ)
    (loc : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
      ContinuousAt (fun x => v x (σ x i)) y) :
    ContinuousOn (normForm v) {t | Fin.tail t ∈ V} := by
  intro t ht
  obtain ⟨σ,h⟩ := loc (Fin.tail t) ht
  have tail : ContinuousAt (fun x : Fin (d+1) → ℂ => Fin.tail x) t :=
    (continuous_pi fun i => continuous_apply i.succ).continuousAt
  have e : normForm v = fun x => ∏ i, (x 0 - v (Fin.tail x) (σ (Fin.tail x) i)) := by
    funext x
    exact (Fintype.prod_equiv (σ (Fin.tail x))
      (fun i => x 0 - v (Fin.tail x) (σ (Fin.tail x) i))
      (fun i => x 0 - v (Fin.tail x) i) (fun i => rfl)).symm
  rw [e]
  apply ContinuousAt.continuousWithinAt
  apply cprod
  intro j
  exact (continuous_apply 0).continuousAt.sub ((h j).comp tail)

lemma norm_alg {V : Set (Fin d → ℂ)} (v : (Fin d → ℂ) → Fin r → ℂ)
    (pv : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0) :
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t : Fin (d+1) → ℂ, Fin.tail t ∈ V →
        eval (Fin.cons (normForm v t) t) P = 0 := by
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let R := MvPolynomial (Fin (d+1)) ℂ
  let ρ := table (fun t : W => t.val)
  let : Algebra R (W → ℂ) := ρ.toAlgebra
  let S := Subalgebra.algebraicClosure R (W → ℂ)
  let u := fun t : W => t.val 0
  let a := fun i (t : W) => v (Fin.tail t.val) i
  have hu : u ∈ S := by
    have e : u = algebraMap R (W → ℂ) (X 0) := funext fun t => (eval_X (f := t.val) 0).symm
    rw [e]
    exact S.algebraMap_mem _
  have ha (i) : a i ∈ S :=
    (root_iff _ (R := R)).mp (lifted v pv W (fun _ h => h) i)
  let F := fun t : W => normForm v t.val
  have mem : F ∈ S := by
    have e : F = ∏ i, (u - a i) := by
      funext t
      simp only [F,normForm,Finset.prod_apply,Pi.sub_apply,u,a]
    rw [e]
    apply S.prod_mem
    intro j _
    exact S.sub_mem hu (ha j)
  have root : rootOver ρ F := (root_iff F (R := R)).mpr mem
  obtain ⟨P,np,z⟩ := (table_roots _ _).mp root
  exact ⟨P,np,fun t ht => z ⟨t,ht⟩⟩

end Chow

end
section

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
open FiniteDescent Chow
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
theorem jacobian (sx : CompactCharted m a X) {z : V m} (hz : z ∈ cone X) :
    ∃ L : V m →L[ℂ] V a, ∀ w : V m, L w = 0 → w ≠ 0 →
      ∃ P : R m, (∀ t ∈ cone X, eval t P = 0) ∧
        fderiv ℂ (fun t => eval t P) z w ≠ 0 := by
  have nA : ∃ t ∈ cone X, eval t (1 : R m) ≠ 0 := ⟨z,hz,by simp⟩
  let U := cone X
  have op : ∀ x ∈ U, U ∈ 𝓝[cone X] x := fun _ _ => self_mem_nhdsWithin
  obtain ⟨L,ker,reg⟩ := Transverse.adapted m a X sx U (Subset.rfl) op
    ⟨1,nA,fun _ h _ => h⟩ z hz
  have regular := fun t ht h => (reg t ht h).2
  have ln := ker _ hz
  obtain ⟨g0,_,_,rg,_⟩ := GoodProjection.local_section sx L hz (regular z hz rfl)
  have dom : ∃ b, L '' cone X ∈ 𝓝 b := by
    refine ⟨L z,?_⟩
    filter_upwards [rg] with v hv
    exact ⟨g0 v,hv⟩
  obtain ⟨q,nq,good⟩ := generic_branch sx L dom nA (fun t ht _ => show t ∈ U from ht)
  let B := {y | y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x}
  let S := interior B
  have center : L z ∈ S := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := near_special sx L ker ln (fun x h => regular _ h.1 h.2)
      op (fun _ h => h.1)
    exact h.mono fun v hv => ⟨hv.1,hv.2.2⟩
  have large : ∀ y, eval y q ≠ 0 → y ∈ S := fun y n =>
    mem_interior_iff_mem_nhds.mpr ((q.continuous_eval.continuousAt.eventually_ne n).mono good)
  have spec : ∀ y ∈ S, y ∈ B := fun _ h => interior_subset h
  have br : ∀ y ∈ S, ∀ x ∈ fiber X L y, branch X L y x :=
    fun y h x t => ((spec y h).2 x t).2
  have fin : ∀ y ∈ S, (fiber X L y).Finite := fun y h =>
    finite_of_branch sx L ker (spec y h).1 (br y h)
  obtain ⟨r,f,hf,cf⟩ := globalize sx L ker isOpen_interior (connected_big q nq large)
    center (fun y h => (spec y h).1) fin br
  refine ⟨L,?_⟩
  intro w lw nw
  obtain ⟨θ,sep⟩ := GoodProjection.separates_set (((fin _ center).insert 0).insert w)
  have tw : θ w ≠ 0 := by
    intro h
    exact nw (sep (mem_insert w _) (mem_insert_of_mem _ (mem_insert 0 _)) (by rw [map_zero]; exact h))
  have mem : ∀ y ∈ S, ∀ i, f y i ∈ fiber X L y := by
    intro y hy i
    rw [← (hf y hy).2]
    exact mem_range_self i
  obtain ⟨p,pe⟩ := FiniteDescent.linear_poly θ
  obtain ⟨P,np,hP⟩ := ConeFacts.projection_algebraic sx L p
  let v := fun y i => θ (f y i)
  have vp : ∀ y ∈ S, ∀ i, eval (Fin.cons (v y i) y) P = 0 := by
    intro y hy i
    have e := hP _ (mem y hy i).1
    rw [pe,(mem y hy i).2] at e
    exact e
  have cv := norm_cont S v (by
    intro y hy
    obtain ⟨σ,hs⟩ := cf y hy
    exact ⟨σ, fun i => θ.continuous.continuousAt.comp (hs i)⟩)
  have av := norm_alg (V := S) v ⟨P,np,vp⟩
  let M := L
  let V := S
  have vo : IsOpen V := isOpen_interior
  let b := q
  have nb := nq
  have hb := large
  let W := {t : Fin (a+2) → ℂ | Fin.tail t ∈ V}
  have wo : IsOpen W :=
    vo.preimage (show Continuous (fun t : Fin (a+2) → ℂ => Fin.tail t) from
      continuous_pi fun i => continuous_apply i.succ)
  have wb : ∃ q : MvPolynomial (Fin (a+2)) ℂ, q ≠ 0 ∧ ∀ t, eval t q ≠ 0 → t ∈ W := by
    refine ⟨rename Fin.succ b,(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nb,?_⟩
    intro t ht
    rw [eval_rename] at ht
    exact hb _ ht
  let J : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+2) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin (m+1) → ℂ) →L[ℂ] ℂ)
      θ (fun j => (ContinuousLinearMap.proj j).comp M))
  have je (x) : J x = Fin.cons (α := fun _ => ℂ) (θ x) (M x) := by
    funext i
    cases i using Fin.cases <;> simp [J]
  have jm (x) (h : M x ∈ V) : J x ∈ W := by
    change Fin.tail (J x) ∈ V
    rwa [je,Fin.tail_cons]
  obtain ⟨A,D,nd,ea⟩ := scalarRegularity _ W (normForm v) wo wb cv av _ (jm z center)
  obtain ⟨F,ef⟩ := FiniteDescent.linear_pull J
  refine ⟨F A,?_,?_⟩
  · have dense := GoodProjection.pull_dense sx L dom (V := S) ⟨q,nq,large⟩
    let D0 := {x | x ∈ cone X ∧ L x ∈ S}
    have vanish : EqOn (fun x => eval x (F A)) (fun _ => (0 : ℂ)) D0 := by
      intro t ht
      have tv : t ∈ range (f (L t)) := by rw [(hf _ ht.2).2]; exact ⟨ht.1,rfl⟩
      obtain ⟨i,hi⟩ := tv
      dsimp only
      rw [ef,ea _ (jm _ ht.2),je]
      simp only [normForm,Fin.tail_cons,Fin.cons_zero]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact sub_eq_zero.mpr (congrArg θ hi.symm)
    exact fun t ht => vanish.of_subset_closure (F A).continuous_eval.continuousOn
      continuousOn_const (show D0 ⊆ cone X from fun _ h => h.1) dense ht
  · have tv : z ∈ range (f (L z)) := by rw [(hf _ center).2]; exact ⟨hz,rfl⟩
    obtain ⟨i,hi⟩ := tv
    let line := fun c : ℂ => z + c • w
    have dl : HasDerivAt line w 0 := by
      simpa [line] using (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add z)
    have le : line 0 = z := by simp [line]
    have ml (c) : M (line c) = L z := by simp [M,line,lw]
    let B := fun c : ℂ => eval (J (line c)) D *
      ∏ j ∈ Finset.univ.erase i, (θ (line c) - v (L z) j)
    have pos : B 0 ≠ 0 := by
      unfold B
      rw [le]
      apply mul_ne_zero nd
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      apply sub_ne_zero.mpr
      intro e
      have inj : InjOn θ (fiber X L (L z)) :=
        sep.mono (fun _ h => Or.inr (Or.inr h))
      have eq := inj (show z ∈ fiber X L (L z) from ⟨hz,rfl⟩) (mem _ center j) e
      exact (Finset.mem_erase.mp hj).1 ((hf _ center).1 (eq.symm.trans hi.symm))
    have form : (fun c => eval (line c) (F A)) = fun c => (c * θ w) * B c := by
      funext c
      rw [ef,ea _ (jm _ (by rw [ml]; exact center))]
      unfold B
      rw [je]
      simp only [normForm,Fin.tail_cons,Fin.cons_zero,ml]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have e : θ (line c) - v (L z) i = c * θ w := by
        simp [v,hi,line]
      rw [e]
      ring
    have db : DifferentiableAt ℂ B 0 := by
      have de := ((ConeDomain.diff_eval D).differentiableAt (x := J (line 0))).comp 0
        (J.differentiableAt.comp 0 dl.differentiableAt)
      unfold B
      apply de.mul
      fun_prop
    have d := ((ConeDomain.diff_eval (F A)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 dl
    change HasDerivAt (fun c => eval (line c) (F A)) _ 0 at d
    rw [form,le] at d
    have e := d.unique (((hasDerivAt_id' (0:ℂ)).mul_const (θ w)).mul db.hasDerivAt)
    rw [e]
    simpa using mul_ne_zero tw pos
end GenericFiber

end

section
open OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

noncomputable def grad (z : V m) (P : R m) := fderiv ℂ (fun t => eval t P) z

theorem component {z w : V m} (P : R m) (hp : ∀ t ∈ cone X, eval t P = 0)
    (ne : grad z P w ≠ 0) :
    ∃ Q : R m, (∃ d, Q.IsHomogeneous d) ∧ (∀ t ∈ cone X, eval t Q = 0) ∧ grad z Q w ≠ 0 := by
  let A := fun d => homogeneousComponent d P
  let S := Finset.range (P.totalDegree+1)
  have der : HasFDerivAt (fun x => ∑ d ∈ S, eval x (A d)) (∑ d ∈ S, grad z (A d)) z :=
    HasFDerivAt.fun_sum (A := fun d x => eval x (A d))
      fun d _ => ((ConeDomain.diff_eval (A d)) z).hasFDerivAt
  have eq : (fun x => ∑ d ∈ S, eval x (A d)) = fun x => eval x P := by
    funext x
    unfold A S
    rw [← map_sum,sum_homogeneousComponent]
  rw [eq] at der
  have e : grad z P = ∑ d ∈ S, grad z (A d) := der.fderiv
  rw [e, sum_apply] at ne
  obtain ⟨d,_,nd⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  refine ⟨A d,⟨d,homogeneousComponent_mem d P⟩,fun t ht => ?_,nd⟩
  have h : ∀ c : ℂ, c ≠ 0 → eval (c • t) P = eval (c • t) P * 0 := by
    intro c nc
    rw [mul_zero]
    exact hp _ ⟨smul_ne_zero nc ht.1,by rw [GraphAtlas.projPt_smul t nc]; exact ht.2⟩
  simpa [A] using ScalarDescent.homogeneous_ratio P P t 0 h d
end GenericFiber

end

section
open Module
namespace Chow

theorem select {E I : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (f : I → E →ₗ[ℂ] ℂ) (sep : ∀ x : E, x ≠ 0 → ∃ i, f i x ≠ 0)
    (n : ℕ) (h : n ≤ finrank ℂ E) :
    ∃ g : Fin n → I, Function.Surjective (fun x : E => fun i => f (g i) x) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun _ => ⟨0,funext (fun i => Fin.elim0 i)⟩⟩
  | succ n ih =>
    obtain ⟨g,sur⟩ := ih (by omega)
    let L : E →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => f (g i)
    have non : ¬ Function.Injective L := by
      intro inj
      have le := LinearMap.finrank_le_finrank_of_injective inj
      simp at le
      omega
    obtain ⟨w,hw,nw⟩ : ∃ w, L w = 0 ∧ w ≠ 0 := by
      by_contra! hz
      apply non
      intro x y e
      exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,e,sub_self]))
    obtain ⟨j,hj⟩ := sep w nw
    refine ⟨Fin.cons j g,fun b => ?_⟩
    obtain ⟨x,hx⟩ := sur (Fin.tail b)
    refine ⟨x + ((b 0 - f j x) / f j w) • w,?_⟩
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hj]
      ring
    | succ i =>
      have e : f (g i) w = 0 := congrFun hw i
      simp only [Fin.cons_succ,map_add,map_smul,e,smul_zero,add_zero]
      exact congrFun hx i

end Chow

end

section

open OMA.S_wp_hodge_conjecture MvPolynomial Module
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

theorem rank (sx : CompactCharted m a X) {z : V m} (hz : z ∈ cone X) :
    ∃ P : Fin (m-a) → R m, (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      (∀ i, ∀ t ∈ cone X, eval t (P i) = 0) ∧
      Function.Surjective (fderiv ℂ (fun t i => eval t (P i)) z) := by
  obtain ⟨L,reg⟩ := jacobian sx hz
  let K := LinearMap.ker L.toLinearMap
  let I := {P : R m // (∃ d, P.IsHomogeneous d) ∧ (∀ t ∈ cone X, eval t P = 0)}
  let f : I → K →ₗ[ℂ] ℂ := fun p => (grad z p.val).toLinearMap.comp K.subtype
  have sep : ∀ w : K, w ≠ 0 → ∃ p, f p w ≠ 0 := by
    intro w nw
    obtain ⟨P,hp,ne⟩ := reg w.val w.property (fun h => nw (Subtype.ext h))
    obtain ⟨Q,hq,vq,dq⟩ := component (z := z) (w := w.val) P hp ne
    exact ⟨⟨Q,hq,vq⟩,dq⟩
  have dim : m - a ≤ finrank ℂ K := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have le := Submodule.finrank_le (LinearMap.range L.toLinearMap)
    change _ + finrank ℂ K = _ at h
    simp only [V,finrank_pi,Fintype.card_fin] at h le ⊢
    omega
  obtain ⟨g,sur⟩ := Chow.select f sep (m-a) dim
  let P := fun i => (g i).val
  refine ⟨P,fun i => (g i).property.1,fun i => (g i).property.2,?_⟩
  have d : HasFDerivAt (fun t i => eval t (P i))
      (ContinuousLinearMap.pi fun i => grad z (P i)) z :=
    hasFDerivAt_pi.mpr (fun i => ((ConeDomain.diff_eval (P i)) z).hasFDerivAt)
  rw [d.fderiv]
  intro y
  obtain ⟨x,hx⟩ := sur y
  exact ⟨x.val,hx⟩
end GenericFiber

end

end

section
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace SegreGraph
variable {m n N d : ℕ} (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1))
abbrev V (k : ℕ) := Fin (k+1) → ℂ
noncomputable section

def enc (x : HSpace m) (y : HSpace n) : HSpace N :=
  fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)
def first (z : HSpace N) : HSpace m :=
  fun a => ∑ j, z (e.symm (a.1,j),e.symm (a.2,j))
def last (z : HSpace N) : HSpace n :=
  fun a => ∑ j, z (e.symm (j,a.1),e.symm (j,a.2))
def tens (v : V m) (w : V n) : V N :=
  fun i => v (e i).1 * w (e i).2
def row (i : Fin (m+1)) : Fin (n+1) → Fin (N+1) := fun j => e.symm (i,j)

lemma first_diff : ContDiff ℝ ω (first e) := by unfold first; fun_prop
lemma last_diff : ContDiff ℝ ω (last e) := by unfold last; fun_prop
lemma enc_diff : ContDiff ℝ ω (fun p : HSpace m × HSpace n => enc e p.1 p.2) := by
  unfold enc
  fun_prop

lemma row_tens (v : V m) (w : V n) (i) :
    tens e v w ∘ row e i = v i • w := by
  funext j
  simp [tens,row]

lemma ne_tens {v : V m} {w : V n} (nv : v ≠ 0) (nw : w ≠ 0) : tens e v w ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  intro he
  exact smul_ne_zero hi nw ((row_tens e v w i).symm.trans (congrArg (· ∘ row e i) he))

lemma proj_tens (v : V m) (w : V n) :
    projPt (tens e v w) = enc e (projPt v) (projPt w) := by
  have eq : ∑ i, tens e v w i * star (tens e v w i) =
      (∑ i, v i * star (v i)) * ∑ j, w j * star (w j) := by
    unfold tens
    rw [e.sum_comp (fun p => v p.1 * w p.2 * star (v p.1 * w p.2)),
      Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul]
    ring
  funext a
  simp only [projPt,enc,eq,div_mul_div_comm]
  congr 1
  simp only [tens,star_mul]
  ring

lemma trace {k : ℕ} {v : V k} (nv : v ≠ 0) : ∑ j, projPt v (j,j) = 1 := by
  simp only [projPt,← Finset.sum_div]
  exact div_self (GraphAtlas.normSum_ne_zero' nv)

lemma first_enc (x : HSpace m) {w : V n} (nw : w ≠ 0) :
    first e (enc e x (projPt w)) = x := by
  funext i
  simp [first,enc,← Finset.mul_sum,trace nw]

lemma last_enc {v : V m} (nv : v ≠ 0) (y : HSpace n) :
    last e (enc e (projPt v) y) = y := by
  funext i
  simp [last,enc,← Finset.sum_mul,trace nv]

lemma row_proj {v : V m} {w : V n} (nv : v ≠ 0) (nw : w ≠ 0)
    {z : V N} (nz : z ≠ 0) (eq : projPt z = enc e (projPt v) (projPt w)) (i)
    (nr : z ∘ row e i ≠ 0) : projPt (z ∘ row e i) = projPt w := by
  obtain ⟨c,nc,rfl⟩ := GraphAtlas.proportional nz (ne_tens e nv nw) (eq.trans (proj_tens e v w).symm)
  have e' : (c • tens e v w) ∘ row e i = (c * v i) • w := by
    rw [mul_smul,← row_tens e]
    rfl
  rw [e'] at nr ⊢
  exact GraphAtlas.projPt_smul _ (fun h => nr (by rw [h,zero_smul]))
end
end SegreGraph
namespace SegreGraph
variable {m n N d : ℕ} (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1))
variable {M : Set (HSpace m)} {F : HSpace m → HSpace n}
noncomputable section

def lifted (M : Set (HSpace m)) (F : HSpace m → HSpace n) (d : ℕ) : Prop :=
  ∀ {U : Set (HChartSpace d)} {g : HChartSpace d → V m},
    HolLiftInto M U g → ∀ a ∈ U,
    ∃ (U' : Set (HChartSpace d)) (f : HChartSpace d → V n),
      IsOpen U' ∧ a ∈ U' ∧ U' ⊆ U ∧ DifferentiableOn ℂ f U' ∧
      ∀ u ∈ U', f u ≠ 0 ∧ projPt (f u) = F (projPt (g u))

def graph (M : Set (HSpace m)) (F : HSpace m → HSpace n) :=
  (fun x => enc e x (F x)) '' M

lemma image_reps (sm : SmoothProj m d M) (H : lifted M F d) {x} (hx : x ∈ M) :
    ∃ (v : V m) (w : V n), v ≠ 0 ∧ w ≠ 0 ∧ projPt v = x ∧ projPt w = F x := by
  obtain ⟨U,V',g,_,hg,_,hv,img,_⟩ := sm.2.2 x hx
  obtain ⟨a,ha,rfl⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨_,f,_,hf,_,_,good⟩ := H hg a ha
  exact ⟨g a,f a,(hg.2.2 a ha).1,(good a hf).1,rfl,(good a hf).2⟩

lemma first_graph (sm : SmoothProj m d M) (H : lifted M F d) {x} (hx : x ∈ M) :
    first e (enc e x (F x)) = x := by
  obtain ⟨_,w,_,nw,_,ew⟩ := image_reps sm H hx
  rw [← ew,first_enc e _ nw]

lemma last_graph (sm : SmoothProj m d M) (H : lifted M F d) {x} (hx : x ∈ M) :
    last e (enc e x (F x)) = F x := by
  obtain ⟨v,_,nv,_,rfl,_⟩ := image_reps sm H hx
  rw [last_enc e nv]

lemma compact_graph (sm : SmoothProj m d M) (cf : ContinuousOn F M) (H : lifted M F d) :
    CompactCharted N d (graph e M F) := by
  have c : ContinuousOn (fun x => enc e x (F x)) M :=
    (enc_diff e).continuous.comp_continuousOn (continuousOn_id.prodMk cf)
  refine ⟨(GraphAtlas.projective_compact sm.1).image_of_continuousOn c,
    sm.2.1.image _ c,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,V',g,k,hg,op,hv,img,inv,ek,imm⟩ := sm.2.2 x hx
  obtain ⟨a,ha,ea⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨B,f,ob,ab,sub,df,good⟩ := H hg a ha
  obtain ⟨O,oo,eo⟩ := continuousOn_iff'.mp inv B ob
  let J := fun u => tens e (g u) (f u)
  let W := first e ⁻¹' (V' ∩ O)
  have back (u) (hu : u ∈ U) : projPt (g u) ∈ M ∩ V' := by
    rw [← img]
    exact mem_image_of_mem _ hu
  have eq (u) (hu : u ∈ B) :
      projPt (J u) = enc e (projPt (g u)) (F (projPt (g u))) := by
    unfold J
    rw [proj_tens,(good u hu).2]
  have left (u) (hu : u ∈ B) : first e (projPt (J u)) = projPt (g u) := by
    rw [eq u hu,first_graph e sm H (back u (sub hu)).1]
  have hJ : HolLiftInto (graph e M F) B J := by
    refine ⟨ob,?_,?_⟩
    · intro u hu
      apply differentiableWithinAt_pi.mpr
      intro i
      exact (differentiableWithinAt_pi.mp ((hg.2.1.mono sub) u hu) (e i).1).mul
        (differentiableWithinAt_pi.mp (df u hu) (e i).2)
    intro u hu
    exact ⟨ne_tens e (hg.2.2 u (sub hu)).1 (good u hu).1,
      projPt (g u),(back u (sub hu)).1,(eq u hu).symm⟩
  have o : IsOpen W := (op.inter oo).preimage (first_diff e).continuous
  have fw : MapsTo (first e) (graph e M F ∩ W) (M ∩ V') := by
    rintro z ⟨⟨y,hy,rfl⟩,hw⟩
    exact ⟨(first_graph e sm H hy).symm ▸ hy,hw.1⟩
  refine ⟨B,W,J,k ∘ first e,hJ,o,?_,?_,inv.comp (first_diff e).continuous.continuousOn fw,?_,?_⟩
  · change first e (enc e x (F x)) ∈ V' ∩ O
    rw [first_graph e sm H hx]
    refine ⟨hv,?_⟩
    have hk : k x ∈ B := by rw [← ea,ek _ ha]; exact ab
    exact (show x ∈ O ∩ (M ∩ V') from eo ▸ (show x ∈ k ⁻¹' B ∩ (M ∩ V') from ⟨hk,hx,hv⟩)).1
  · ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(hJ.2.2 u hu).2,?_⟩
      change first e (projPt (J u)) ∈ V' ∩ O
      rw [left u hu]
      have hm := back u (sub hu)
      have ko : projPt (g u) ∈ k ⁻¹' B ∩ (M ∩ V') :=
        ⟨by change k (projPt (g u)) ∈ B; rw [ek _ (sub hu)]; exact hu,hm⟩
      rw [eo] at ko
      exact ⟨hm.2,ko.1⟩
    rintro ⟨⟨x,hx,rfl⟩,hw⟩
    change first e (enc e x (F x)) ∈ V' ∩ O at hw
    rw [first_graph e sm H hx] at hw
    have ko : x ∈ O ∩ (M ∩ V') := ⟨hw.2,hx,hw.1⟩
    rw [← eo] at ko
    obtain ⟨u,hu,eu⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ko.2
    have bu : u ∈ B := by
      have kx : k x ∈ B := ko.1
      rwa [← eu,ek _ hu] at kx
    exact ⟨u,bu,(eq u bu).trans (congrArg (fun t => enc e t (F t)) eu)⟩
  · intro u hu
    rw [Function.comp_apply,left u hu,ek _ (sub hu)]
  intro u hu
  have dJ := GraphAtlas.chart_proj (hJ.2.1.differentiableAt (ob.mem_nhds hu)) (hJ.2.2 u hu).1
  have dfj := ((first_diff e).differentiable (by simp) (projPt (J u))).hasFDerivAt.comp u dJ.hasFDerivAt
  have agree : (fun v => projPt (g v)) =ᶠ[𝓝 u] first e ∘ (projPt ∘ J) :=
    (ob.eventually_mem hu).mono fun y hy => (left y hy).symm
  have deq := (dfj.congr_of_eventuallyEq agree).fderiv
  intro v w he
  apply imm u (sub hu)
  rw [deq]
  exact congrArg (fderiv ℝ (first e) (projPt (J u))) he
end
end SegreGraph
namespace SegreGraph
variable {m n d : ℕ} {M : Set (HSpace m)} {F : HSpace m → HSpace n}

theorem continuous_lifted (sm : SmoothProj m d M) (H : lifted M F d) : ContinuousOn F M := by
  intro x hx
  obtain ⟨U,V',g,k,hg,op,hv,img,inv,ek,_⟩ := sm.2.2 x hx
  obtain ⟨a,ha,ea⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨B,f,ob,ab,_,df,good⟩ := H hg a ha
  have ht : Tendsto k (𝓝[M] x) (𝓝 a) := by
    have h := (inv x ⟨hx,hv⟩).tendsto
    rw [nhdsWithin_inter_of_mem' (s := M) (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hv))] at h
    have eq : k x = a := ea ▸ ek a ha
    rwa [eq] at h
  have r : Tendsto (projPt ∘ f ∘ k) (𝓝[M] x) (𝓝 (projPt (f a))) :=
    ((GraphAtlas.chart_proj (df.differentiableAt (ob.mem_nhds ab)) (good a ab).1).continuousAt.tendsto).comp ht
  have eq : projPt (f a) = F x := (good _ ab).2.trans (congrArg F ea)
  rw [eq] at r
  apply r.congr'
  have v : ∀ᶠ y in 𝓝[M] x, y ∈ V' := (op.eventually_mem hv).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht.eventually (ob.eventually_mem ab),self_mem_nhdsWithin,v] with y ym hy vy
  obtain ⟨b,hb,rfl⟩ : y ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hy,vy⟩
  exact (good _ ym).2.trans (congrArg (fun v => F (projPt (g v))) (ek b hb))
end SegreGraph
open Set Filter Topology OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff
namespace SegreGraph
variable {m n d : ℕ} {M : Set (HSpace m)} {F : HSpace m → HSpace n}

lemma lifted_regular (reg : ∀ z : V m, z ≠ 0 → projPt z ∈ M →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = F (projPt w)) : lifted M F d := by
  intro U g hg a ha
  obtain ⟨_,P,_,nz,eq⟩ := reg _ (hg.2.2 a ha).1 (hg.2.2 a ha).2
  let f := fun u i => eval (g u) (P i)
  have df : DifferentiableOn ℂ f U := by
    intro u hu
    exact differentiableWithinAt_pi.mpr fun i =>
      (ConeDomain.diff_eval (P i)).differentiableAt.comp_differentiableWithinAt u (hg.2.1 u hu)
  let B := {u | u ∈ U ∧ f u ≠ 0}
  have op : IsOpen B := df.continuousOn.isOpen_inter_preimage hg.1
    (isOpen_ne_fun continuous_id continuous_const)
  refine ⟨B,f,op,⟨ha,nz⟩,fun u h => h.1,df.mono (fun u h => h.1),?_⟩
  intro u hu
  exact ⟨hu.2,eq _ (hg.2.2 u hu.1).1 (hg.2.2 u hu.1).2 hu.2⟩
end SegreGraph
end
namespace Resolve
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff
variable {m n : ℕ}
lemma projector_analytic {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    ContDiffAt ℝ ω projPt z := by
  apply contDiffAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have h (j k : Fin (n+1)) :
      ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (e k))
  have d : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (GraphAtlas.normSum_ne_zero' nz))
end Resolve
section
noncomputable section
namespace SegreGraph
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {s n k a m : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (a+1) ≃ Fin 3 × Fin (k+1))
abbrev Triple (s n : ℕ) := ℂ × ℂ × HSpace s × HSpace n
def base (u b : ℂ) : V 2 := ![1,u,b]
lemma base0 (u b : ℂ) : base u b 0 ≠ 0 := one_ne_zero
lemma basene (u b : ℂ) : base u b ≠ 0 := fun h => base0 u b (congrFun h 0)

abbrev D (s n : ℕ) := Fin 3 × Fin (s+1) × Fin (n+1)
def raw (r : V 2) (v : V s) (w : V n) (i : D s n) : ℂ :=
  r i.1 * v i.2.1 * w i.2.2
def family (T : Set (D s n → ℂ)) (u b : ℂ) :=
  {x : HSpace s × HSpace n | ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ (projPt v,projPt w) = x ∧
      raw (base u b) v w ∈ T}
open MvPolynomial
variable {L : Type} [CommRing L] [Algebra L ℂ]
def zeros (T : Set (MvPolynomial (D s n) L)) :=
  {z : D s n → ℂ | ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) z P = 0}
end SegreGraph
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set GraphAtlas MvPolynomial OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n j : ℕ} {X : Set (HSpace n)} {k : Fin (n+1)} {z : Fin (n+1) → ℂ}

def slice (k : Fin (n+1)) (X : Set (HSpace n)) :=
  {z : Fin (n+1) → ℂ | z k = 1 ∧ projPt z ∈ X}

lemma slice_nonzero (h : z ∈ slice k X) : z k ≠ 0 := h.1.symm ▸ one_ne_zero

lemma slice_nz (h : z ∈ slice k X) : z ≠ 0 := fun e => slice_nonzero h (congrFun e k)

lemma slice_coord (h : z ∈ slice k X) : coord k (projPt z) = z := by
  rw [normalize (slice_nonzero h), h.1, inv_one, one_smul]

lemma polynomial_complex {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ) :
    ContDiff ℂ ω (fun v => eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx =>
      simp only [map_mul,eval_X]
      exact dx.mul (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : ι => ℂ) i).contDiff

lemma slice_zero (h : ProjAlg n X) (k : Fin (n+1)) : ZeroLocus (slice k X) := by
  obtain ⟨S,hom,hS⟩ := h
  let T := insert (MvPolynomial.X k - 1) S
  refine ⟨(fun P w => eval w P) '' T,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩ x
    exact (polynomial_complex p).contDiffAt.analyticAt
  intro v
  constructor
  · rintro hv _ ⟨P,hP,rfl⟩
    rcases hP with rfl|hP
    · simp [hv.1]
    obtain ⟨d,hd⟩ := hom _ hP
    obtain ⟨w,nw,ew,hw⟩ := (hS _).mp hv.2
    obtain ⟨c,_,ec⟩ := proportional (slice_nz hv) nw ew.symm
    change eval v P = 0
    rw [ec,eval_smul hd,hw _ hP,mul_zero]
  · intro hv
    have e : eval v (MvPolynomial.X k - 1) = 0 :=
      hv _ ⟨_,mem_insert _ _,rfl⟩
    simp only [map_sub,eval_X,map_one,sub_eq_zero] at e
    have nz : v ≠ 0 := by rintro rfl; simp at e
    exact ⟨e,(hS _).mpr ⟨v,nz,rfl,fun P hP => hv _ ⟨P,Or.inr hP,rfl⟩⟩⟩

lemma coord_analytic {x : HSpace n} (hx : x (k,k) ≠ 0) :
    ContDiffAt ℝ ω (coord k) x := by
  apply contDiffAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : ContDiffAt ℝ ω (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℂ) (j,k)).contDiff.contDiffAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv hx)

lemma normal {x : HSpace n} (h : ProjAlg n X) (hx : x ∈ X) (hk : x (k,k) ≠ 0) :
    coord k x ∈ slice k X ∧ projPt (coord k x) = x := by
  obtain ⟨z,_,rfl,_⟩ := h.choose_spec.2 x |>.mp hx
  have e := normalize_point (nonzero_at hk)
  exact ⟨⟨div_self hk,e.symm ▸ hx⟩,e⟩

theorem slice_chart (h : ProjAlg n X) {x : HSpace n} (hx : x ∈ X)
    (hk : x (k,k) ≠ 0) (hc : RealChart (HChartSpace j) X x) :
    RealChart (HChartSpace j) (slice k X) (coord k x) := by
  obtain ⟨hs,e⟩ := normal h hx hk
  apply hc.transport (coord k) projPt (coord_analytic hk)
    (Resolve.projector_analytic (slice_nz hs)) e
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(continuous_apply (k,k)).continuousAt.eventually_ne hk] with y hy
    exact fun h' => normal h h' hy
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact ⟨hv.2,slice_coord hv⟩

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set GraphAtlas OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n j : ℕ} {X : Set (HSpace n)}

theorem compact_charted (h : ProjAlg n X) (conn : IsConnected X)
    (charts : ∀ x ∈ X, RealChart (HChartSpace j) X x) : CompactCharted n j X := by
  refine ⟨projective_compact h,conn,?_⟩
  intro x hx
  obtain ⟨z,nz,ex,_⟩ := (h.choose_spec.2 x).mp hx
  obtain ⟨k,nk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! e
    exact nz (funext e)
  have hk : x (k,k) ≠ 0 := ex ▸ diagonal nk
  obtain ⟨u,f,ef,sf,inj,mem,cover⟩ := slice_chart h hx hk (charts x hx)
  rw [← ef] at cover
  obtain ⟨P,g,_,good,ret⟩ := (slice_zero h k).chart sf inj mem cover
  rw [ef] at good ret
  obtain ⟨W,hw,ow,inW⟩ := mem_nhds_iff.mp good
  let r := fun y => P (coord k y)
  have cr {y : HSpace n} (ne : y (k,k) ≠ 0) : ContinuousAt r y :=
    P.continuous.continuousAt.comp (coord_analytic ne).continuousAt
  have near : ∀ᶠ y in 𝓝 x, y (k,k) ≠ 0 ∧ r y ∈ W ∧ (y ∈ X → g (r y) = coord k y) := by
    filter_upwards [(continuous_apply (k,k)).continuousAt.eventually_ne hk,
      (cr hk).eventually (ow.mem_nhds inW), (coord_analytic hk).continuousAt.eventually ret]
      with y ny wy ry
    exact ⟨ny,wy,fun hy => ry (normal h hy ny).1⟩
  obtain ⟨V,hv,ov,inV⟩ := mem_nhds_iff.mp near
  let a := fun v => projPt (g v)
  let U := W ∩ a ⁻¹' V
  have da {v} (h : v ∈ W) : DifferentiableAt ℝ a v :=
    (projector_diff (slice_nz (hw h).1)).comp v ((hw h).2.2.1.restrictScalars ℝ)
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv'
    exact inter_mem (ow.mem_nhds hv'.1) ((da hv'.1).continuousAt (ov.mem_nhds hv'.2))
  have left {v} (h : v ∈ W) : r (a v) = v := by
    unfold r a
    rw [slice_coord (hw h).1,(hw h).2.1]
  refine ⟨U,V,g,r,⟨ou,fun v hv' => (hw hv'.1).2.2.1.differentiableWithinAt,
    fun v hv' => ⟨slice_nz (hw hv'.1).1,(hw hv'.1).1.2⟩⟩,ov,inV,?_,
    fun y hy => (cr (hv hy.2).1).continuousWithinAt,fun v h => left h.1,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨v,hu,rfl⟩
      exact ⟨(hw hu.1).1.2,hu.2⟩
    · rintro y ⟨hy,vy⟩
      obtain ⟨ny,wy,eq⟩ := hv vy
      have e : a (r y) = y := (congrArg projPt (eq hy)).trans (normal h hy ny).2
      exact ⟨r y,⟨wy,show a (r y) ∈ V by rwa [e]⟩,e⟩
  · intro v hu
    have hk' : a v (k,k) ≠ 0 := diagonal (slice_nonzero (hw hu.1).1)
    apply recover_inj (hw hu.1).2.2.2 (da hu.1) (coord_diff hk')
    filter_upwards [ow.mem_nhds hu.1] with w hw'
    exact slice_coord (hw hw').1

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph MvPolynomial Set Filter
open scoped Topology ContDiff
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]

def pair (x : HSpace s × HSpace n) := enc d x.1 x.2
def recover (y : HSpace k) := (first d y, last d y)

def liftvec (t b : ℂ) (z : V k) (i : D s n) := base t b i.1 * z (d.symm i.2)

theorem lift_tens (t b : ℂ) (v : V s) (w : V n) :
    liftvec d t b (tens d v w) = raw (base t b) v w := by
  funext i
  simp [liftvec,tens,raw,mul_assoc]

theorem lift_factor {t b : ℂ} {z : V k} (nz : z ≠ 0)
    {r : V 2} {v : V s} {w : V n}
    (hr : liftvec d t b z = raw r v w) :
    ∃ v' w', v' ≠ 0 ∧ w' ≠ 0 ∧ z = tens d v' w' := by
  have hz : z = tens d (r 0 • v) w := by
    funext i
    have e := congrFun hr (0,d i)
    simpa [liftvec,base,tens,raw] using e
  refine ⟨r 0 • v,w,?_,?_,hz⟩
  · intro h
    rw [hz,h] at nz
    exact nz (by ext; simp [tens])
  · intro h
    rw [hz,h] at nz
    exact nz (by ext; simp [tens])

def subvec (t b : ℂ) (i : D s n) : MvPolynomial (Fin (k+1)) ℂ :=
  C (base t b i.1) * X (d.symm i.2)

theorem lift_eval (t b : ℂ) (P : MvPolynomial (D s n) L) (z : V k) :
    eval z (aeval (subvec d t b) P) =
      eval₂Hom (algebraMap L ℂ) (liftvec d t b z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp]
      simp [subvec,liftvec]

theorem segre_algebraic (T : Set (MvPolynomial (D s n) L)) (t b : ℂ)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w) :
    ProjAlg k (pair d '' family (zeros T) t b) := by
  refine ⟨aeval (subvec d t b) '' T,?_,?_⟩
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨e,he⟩ := hom P hP
    exact ⟨1*e,he.aeval _ (fun i => (isHomogeneous_X _ _).C_mul _)⟩
  intro y
  constructor
  · rintro ⟨_,⟨v,w,nv,nw,rfl,h⟩,rfl⟩
    refine ⟨tens d v w,ne_tens d nv nw,proj_tens d v w,?_⟩
    rintro _ ⟨P,hP,rfl⟩
    rw [lift_eval,lift_tens]
    exact h P hP
  · rintro ⟨z,nz,rfl,h⟩
    have hs : liftvec d t b z ∈ zeros T := by
      intro P hP
      rw [← lift_eval]
      exact h _ ⟨P,hP,rfl⟩
    obtain ⟨r,v,w,e⟩ := pure _ hs
    obtain ⟨v',w',nv,nw,eq⟩ := lift_factor d nz e
    rw [eq,lift_tens] at hs
    rw [eq,proj_tens]
    exact ⟨_,⟨v',w',nv,nw,rfl,hs⟩,rfl⟩

theorem recover_pair {T : Set (D s n → ℂ)} {t b : ℂ} {x : HSpace s × HSpace n}
    (h : x ∈ family T t b) : recover d (pair d x) = x := by
  obtain ⟨v,w,nv,nw,rfl,_⟩ := h
  simp only [recover,pair,first_enc d _ nw,last_enc d nv]

theorem segre_chart {T : Set (D s n → ℂ)} {t b : ℂ}
    (charts : ∀ x ∈ family T t b, RealChart (HChartSpace j) (family T t b) x) :
    ∀ y ∈ pair d '' family T t b,
      RealChart (HChartSpace j) (pair d '' family T t b) y := by
  rintro _ ⟨x,hx,rfl⟩
  apply (charts x hx).transport (pair d) (recover d)
    (enc_diff d).contDiffAt ((first_diff d).contDiffAt.prodMk (last_diff d).contDiffAt)
    (recover_pair d hx)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨mem_image_of_mem _ hy,recover_pair d hy⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨x',hx',rfl⟩ := hy
    rw [recover_pair d hx']
    exact ⟨hx',rfl⟩

end MarkedComplex
end
end

section
/-! Detect local functions by probing lines in a coordinate chart.
No simultaneous evaluation of the local ring away from the centre is used. -/
namespace TangentRays
open MvPolynomial Filter Topology
noncomputable section
variable {R ι : Type} [CommRing R] [Algebra ℂ R]

structure Chart (m : Ideal R) (p : ι → R) where
  dir : Set (ι → ℂ)
  dense : ∀ P : MvPolynomial ι ℂ, (∀ w ∈ dir, eval w P = 0) → P = 0
  gen : Ideal.span (Set.range p) ≤ m
  e : R →ₐ[ℂ] ℂ
  res : ∀ a, a - algebraMap ℂ R (e a) ∈ m
  g : R → (ι → ℂ) → ℂ → ℂ
  lim : ∀ x w, w ∈ dir → Tendsto (g x w) (𝓝[≠] (0:ℂ)) (𝓝 (e x))
  coord : ∀ i w, w ∈ dir → Tendsto (fun t => g (p i) w t / t) (𝓝[≠] (0:ℂ)) (𝓝 (w i))
  add : ∀ x y w, w ∈ dir → ∀ᶠ t in 𝓝[≠] (0:ℂ), g (x+y) w t = g x w t + g y w t
  mul : ∀ x y w, w ∈ dir → ∀ᶠ t in 𝓝[≠] (0:ℂ), g (x*y) w t = g x w t * g y w t

namespace Chart
variable {m : Ideal R} {p : ι → R} (C : Chart m p)
def Lead (n : ℕ) (x : R) : Prop :=
  ∃ P : MvPolynomial ι ℂ, x - aeval p P ∈ m^(n+1) ∧
    ∀ w ∈ C.dir, Tendsto (fun t => C.g x w t / t^n) (𝓝[≠] (0:ℂ)) (𝓝 (eval w P))

lemma plus {n : ℕ} {x y : R} (h : C.Lead n x) (k : C.Lead n y) : C.Lead n (x+y) := by
  obtain ⟨P,hP,lp⟩ := h
  obtain ⟨Q,hQ,lq⟩ := k
  refine ⟨P+Q,?_,fun w hw => ?_⟩
  · rw [map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hP hQ
  rw [map_add]
  apply ((lp w hw).add (lq w hw)).congr'
  filter_upwards [C.add x y w hw] with t ht
  simp only [ht,add_div]

lemma step {n : ℕ} {x : R} (h : C.Lead n x) (i : ι) : C.Lead (n+1) (x*p i) := by
  obtain ⟨P,hP,lp⟩ := h
  refine ⟨P * X i,?_,fun w hw => ?_⟩
  · rw [map_mul,aeval_X,← sub_mul,pow_succ]
    exact Ideal.mul_mem_mul hP (C.gen (Ideal.subset_span (Set.mem_range_self i)))
  rw [map_mul,eval_X]
  apply ((lp w hw).mul (C.coord i w hw)).congr'
  filter_upwards [C.mul x (p i) w hw,self_mem_nhdsWithin] with t ht hn
  have hne : t ≠ 0 := hn
  simp only [ht,pow_succ]
  field_simp

theorem lead (n : ℕ) (x : R) (hx : x ∈ (Ideal.span (Set.range p))^n) : C.Lead n x := by
  induction n generalizing x with
  | zero =>
    refine ⟨MvPolynomial.C (C.e x),by simpa using C.res x,fun w hw => ?_⟩
    simpa using C.lim x w hw
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.smul_induction_on hx (fun a ha b hb => ?_) (fun _ _ => C.plus)
    change C.Lead (n+1) (a*b)
    induction hb using Submodule.span_induction generalizing a with
    | mem b h =>
      obtain ⟨i,rfl⟩ := h
      exact C.step (ih a ha) i
    | zero =>
      rw [mul_zero]
      exact ⟨0,by simp,fun w hw => by
        simp only [map_zero]
        apply tendsto_const_nhds.congr'
        filter_upwards [C.add 0 0 w hw] with t h
        rw [zero_add] at h
        rw [show C.g 0 w t = 0 from by linear_combination -h,zero_div]⟩
    | add b c _ _ hb hc =>
      rw [mul_add]
      exact C.plus (hb a ha) (hc a ha)
    | smul r b _ hb =>
      rw [smul_eq_mul,← mul_assoc]
      exact hb _ (Ideal.mul_mem_right r _ ha)

theorem higher {n : ℕ} (x : R) (hx : x ∈ (Ideal.span (Set.range p))^n)
    (zero : ∀ w ∈ C.dir, ∀ᶠ t in 𝓝[≠] (0:ℂ), C.g x w t = 0) : x ∈ m^(n+1) := by
  obtain ⟨P,hP,lim⟩ := C.lead n x hx
  have eq : P = 0 := by
    apply C.dense
    intro w hw
    apply tendsto_nhds_unique (lim w hw)
    apply tendsto_const_nhds.congr'
    filter_upwards [zero w hw] with t h
    rw [h,zero_div]
  simpa [eq] using hP

theorem localized [IsNoetherianRing R] [m.IsPrime]
    (span : m ≤ Ideal.span (Set.range p) ⊔ m^2)
    (x : R) (zero : ∀ w ∈ C.dir, ∀ᶠ t in 𝓝[≠] (0:ℂ), C.g x w t = 0) :
    ∃ s : R, s ∉ m ∧ s*x = 0 := by
  let A := Localization.AtPrime m
  let f := algebraMap R A
  let M := IsLocalRing.maximalIdeal A
  let P := Ideal.span (Set.range p)
  have eq : m.map f = M := IsLocalization.AtPrime.map_eq_maximalIdeal m A
  have le : M ≤ P.map f ⊔ M^2 := by
    have q := Ideal.map_mono (f := f) span
    rw [Ideal.map_sup,Ideal.map_pow,eq] at q
    exact q
  have small : M ≤ P.map f := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := M) (IsNoetherian.noetherian _)
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    · rw [pow_two] at le
      exact le
  have powers : ∀ n : ℕ, f x ∈ M^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have bound : f x ∈ (P^n).map f := by
        rw [Ideal.map_pow]
        exact (Ideal.pow_right_mono small n) ih
      obtain ⟨s,hs,h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        m.primeCompl A (P^n) x).mp bound
      have more := C.higher (s*x) h fun w hw => by
        filter_upwards [C.mul s x w hw,zero w hw] with t ht h0
        rw [ht,h0,mul_zero]
      rw [← eq,← Ideal.map_pow]
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff
        m.primeCompl A (m^(n+1)) x).mpr ⟨s,hs,more⟩
  have h := (Ideal.mem_iInf.mpr powers : f x ∈ ⨅ n : ℕ, M^n)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing M (IsLocalRing.maximalIdeal.isMaximal A).ne_top,
      Ideal.mem_bot] at h
  obtain ⟨s,hs⟩ := (IsLocalization.eq_iff_exists m.primeCompl A (x := x) (y := 0)).mp
    (h.trans (map_zero f).symm)
  exact ⟨s,s.property,by simpa using hs⟩


end Chart
end
end TangentRays
open Filter Topology
namespace TangentRays.Chart
variable {R ι : Type} [CommRing R] [Algebra ℂ R] {m : Ideal R} {p : ι → R}
    (C : Chart m p) [IsNoetherianRing R] [m.IsPrime]

theorem patch (span : m ≤ Ideal.span (Set.range p) ⊔ m^2)
    (J : Ideal R) (zero : ∀ x ∈ J, ∀ w ∈ C.dir, ∀ᶠ t in 𝓝[≠] (0:ℂ), C.g x w t = 0) :
    ∃ s : R, s ∉ m ∧ ∀ x ∈ J, s*x = 0 := by
  classical
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian J
  have fin (T : Finset R) (sub : ∀ x ∈ T, x ∈ J) :
      ∃ s : R, s ∉ m ∧ ∀ x ∈ T, s*x = 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, m.primeCompl.one_mem, by simp⟩
    | @insert a T _ ih =>
      obtain ⟨u,hu,eu⟩ := ih (fun y hy => sub y (Finset.mem_insert_of_mem hy))
      obtain ⟨v,hv,ev⟩ := C.localized span a (zero a (sub a (Finset.mem_insert_self a T)))
      refine ⟨u*v,m.primeCompl.mul_mem hu hv,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · rw [mul_assoc,ev,mul_zero]
      · rw [mul_comm u,mul_assoc,eu _ h,mul_zero]
  obtain ⟨s,hs,es⟩ := fin S fun x hx => hS ▸ Submodule.subset_span hx
  refine ⟨s,hs,fun x hx => ?_⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem y h => exact es y h
  | zero => exact mul_zero _
  | add a b _ _ ha hb => rw [mul_add,ha,hb,zero_add]
  | smul a b _ hb => rw [smul_eq_mul,mul_left_comm,hb,mul_zero]

/-- In the affine chart quotient by I, the remaining equations J disappear
on a single principal open containing the marked point. -/
theorem compare {B : Type} [CommRing B] (f : B →+* R)
    (surj : Function.Surjective f)
    (span : m ≤ Ideal.span (Set.range p) ⊔ m^2)
    (J : Ideal B)
    (van : ∀ x ∈ J, ∀ w ∈ C.dir, ∀ᶠ t in 𝓝[≠] (0:ℂ), C.g (f x) w t = 0) :
    ∃ s : B, f s ∉ m ∧ ∀ x ∈ J, s*x ∈ RingHom.ker f := by
  obtain ⟨u,hu,h⟩ := C.patch span (J.map f) fun y hy => by
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective f surj).mp hy
    exact van x hx
  obtain ⟨s,rfl⟩ := surj u
  refine ⟨s,hu,fun x hx => ?_⟩
  rw [RingHom.mem_ker,map_mul]
  exact h _ (Ideal.mem_map_of_mem f hx)

/-- The two defining ideals agree scheme-theoretically after shrinking
to a principal open around the point. No radical is taken. -/
theorem basic_open {B : Type} [CommRing B] (f : B →+* R)
    (surj : Function.Surjective f)
    (span : m ≤ Ideal.span (Set.range p) ⊔ m^2)
    (J : Ideal B) (inc : RingHom.ker f ≤ J)
    (van : ∀ x ∈ J, ∀ w ∈ C.dir, ∀ᶠ t in 𝓝[≠] (0:ℂ), C.g (f x) w t = 0) :
    ∃ s : B, f s ∉ m ∧
      J.map (algebraMap B (Localization.Away s)) =
        (RingHom.ker f).map (algebraMap B (Localization.Away s)) := by
  obtain ⟨s,hs,ann⟩ := C.compare f surj span J van
  refine ⟨s,hs,le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono inc)⟩
  intro x hx
  let φ := algebraMap B (Localization.Away s)
  change φ x ∈ (RingHom.ker f).map φ
  have h : IsUnit (φ s) := IsLocalization.Away.algebraMap_isUnit s
  rw [← Ideal.unit_mul_mem_iff_mem _ h,← map_mul]
  exact Ideal.mem_map_of_mem φ (ann x hx)


end TangentRays.Chart

namespace TangentRays
open MvPolynomial Filter Topology
/-- A test entirely on the affine quotient by the chosen equations.
The coefficient ring need not be a domain or reduced. Only the coordinate
functions have a first-order condition along the test arcs. -/
theorem ideal_equality {B ι : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
    (I J : Ideal B) (inc : I ≤ J)
    (e : (B ⧸ I) →ₐ[ℂ] ℂ)
    (p : ι → (B ⧸ I))
    (centred : ∀ i, e (p i) = 0)
    (span : RingHom.ker e ≤ Ideal.span (Set.range p) ⊔ (RingHom.ker e)^2)
    (D : Set (ι → ℂ))
    (dense : ∀ P : MvPolynomial ι ℂ, (∀ w ∈ D, eval w P = 0) → P = 0)
    (arc : (ι → ℂ) → ℂ → (B ⧸ I) →ₐ[ℂ] ℂ)
    (lim : ∀ x w, w ∈ D → Tendsto (fun t => arc w t x) (𝓝[≠] (0:ℂ)) (𝓝 (e x)))
    (tangent : ∀ i w, w ∈ D →
      Tendsto (fun t => arc w t (p i) / t) (𝓝[≠] (0:ℂ)) (𝓝 (w i)))
    (van : ∀ x ∈ J, ∀ w ∈ D, ∀ᶠ t in 𝓝[≠] (0:ℂ), arc w t (Ideal.Quotient.mk I x) = 0) :
    ∃ s : B, e (Ideal.Quotient.mk I s) ≠ 0 ∧
      J.map (algebraMap B (Localization.Away s)) =
        I.map (algebraMap B (Localization.Away s)) := by
  let C : Chart (RingHom.ker e) p :=
    { dir := D
      dense := dense
      gen := Ideal.span_le.mpr (Set.range_subset_iff.mpr centred)
      e := e
      res := fun x => by rw [RingHom.mem_ker,map_sub,AlgHom.commutes]; exact sub_self (e x)
      g := fun x w t => arc w t x
      lim := lim
      coord := tangent
      add := fun x y w _ => Eventually.of_forall fun t => map_add (arc w t) x y
      mul := fun x y w _ => Eventually.of_forall fun t => map_mul (arc w t) x y }
  have eq : RingHom.ker (Ideal.Quotient.mk I) = I := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let : (RingHom.ker e).IsPrime := by
    refine ⟨fun hh => ?_,fun {a b} hab => ?_⟩
    · have one : (1 : B ⧸ I) ∈ RingHom.ker e := hh.symm ▸ (show (1 : B ⧸ I) ∈ (⊤ : Ideal (B ⧸ I)) from trivial)
      rw [RingHom.mem_ker,map_one] at one
      exact one_ne_zero one
    · rw [RingHom.mem_ker,map_mul,mul_eq_zero] at hab
      exact hab
  obtain ⟨s,hs,h⟩ := C.basic_open (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    span J (eq.symm ▸ inc) van
  rw [eq] at h
  exact ⟨s,hs,h⟩


end TangentRays

namespace TangentRays
open Filter Topology
/-- Specialization to a continuous section in the free coordinates.
The equations only have to vanish in a neighbourhood of the origin. -/
theorem of_section {B ι : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
    (I J : Ideal B) (inc : I ≤ J)
    (σ : (ι → ℂ) → (B ⧸ I) →ₐ[ℂ] ℂ)
    (p : ι → (B ⧸ I))
    (coord : ∀ i, ∀ᶠ u in 𝓝 (0 : ι → ℂ), σ u (p i) = u i)
    (span : RingHom.ker (σ 0) ≤ Ideal.span (Set.range p) ⊔ (RingHom.ker (σ 0))^2)
    (cont : ∀ x, ContinuousAt (fun u => σ u x) 0)
    (van : ∀ x ∈ J, ∀ᶠ u in 𝓝 (0 : ι → ℂ), σ u (Ideal.Quotient.mk I x) = 0) :
    ∃ s : B, σ 0 (Ideal.Quotient.mk I s) ≠ 0 ∧
      J.map (algebraMap B (Localization.Away s)) =
        I.map (algebraMap B (Localization.Away s)) := by
  have ray (w : ι → ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ => t • w) := continuous_id.smul continuous_const
    have h : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 ((0 : ℂ) • w)) :=
      hc.continuousWithinAt.tendsto
    rw [zero_smul] at h
    exact h
  refine ideal_equality I J inc (σ 0) p (fun i => (coord i).self_of_nhds) span Set.univ
    ?_ (fun w t => σ (t • w)) (fun x w _ => (cont x).tendsto.comp (ray w)) ?_ ?_
  · intro P h
    exact MvPolynomial.funext fun w => (h w trivial).trans (map_zero _).symm
  · intro i w _
    apply tendsto_const_nhds.congr'
    filter_upwards [(ray w).eventually (coord i),self_mem_nhdsWithin] with t ht hn
    have hne : t ≠ 0 := hn
    rw [ht,Pi.smul_apply,smul_eq_mul]
    field_simp
  · exact fun x hx w _ => (ray w).eventually (van x hx)


end TangentRays
end

section
/-!
# Regularity of the coefficient hull along a transcendental fibre

The central fibre is given by polynomial equations over a ring L with a
transcendental parameter t. In an implicit chart over the parameter and
free coordinate entries, assume local uniqueness of solutions near the
central fibre and existence over the central slice. Then every equation
holds throughout the chart.

The proof moves the coordinates simultaneously into germs at t, keeping
free entries over L[i] fixed. The identity theorem extends along each
parameter disc. Density and continuity in the free entries finish the
proof. The coordinate chart can have arbitrary complex coefficients.

The intermediate theorem Chow.family supplies the chart by completing a full-rank
system with coordinate entries and applying the inverse function theorem.
A central immersion of the predicted dimension suffices. In particular no
analytic variation of the central parameterization is assumed.

Marked.regular_hull applies this criterion to the coefficient hull.
It lifts the central equations by field descent and uses the simple plane
equation to give a full rank local description. It does not assert existence
of the global resolution or an algebraic smoothness criterion for schemes.

Germ construction adapted from the R2 coefficient motion proof by @drdedge.
-/
noncomputable section
open Filter Polynomial Topology
namespace PencilArc
abbrev G (t : ℂ) := Germ (𝓝 t) ℂ
variable {t : ℂ}
abbrev valAt (t : ℂ) : G t →+* ℂ := Germ.valueRingHom
abbrev germ (t : ℂ) : (ℂ → ℂ) →+* G t := Germ.coeRingHom _
def Reg (u : G t) : Prop := ∃ f : ℂ → ℂ, germ t f = u ∧ ContDiffAt ℂ 1 f t

lemma reg_const (c : ℂ) : Reg (germ t (fun _ => c)) :=
  ⟨_,rfl,contDiffAt_const⟩

lemma reg_unit {u : G t} (h : Reg u) (ne : valAt t u ≠ 0) : IsUnit u := by
  obtain ⟨f,rfl,hf⟩ := h
  change f t ≠ 0 at ne
  refine .of_mul_eq_one (germ t (fun x => (f x)⁻¹)) ?_
  rw [← map_mul, ← map_one (germ t)]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne ne] with x hx
  exact mul_inv_cancel₀ hx

variable {R : Type} [CommRing R] (a : R →+* G t)
def atPt : R →+* ℂ := (valAt t).comp a

lemma implicit_root (h : ∀ r, Reg (a r)) (p : R[X]) (c : ℂ)
    (hc : (p.map (atPt a)).eval c = 0)
    (hd : ((p.map (atPt a)).derivative).eval c ≠ 0) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧ p.eval₂ a u = 0 := by
  choose f hf df using h
  let F := fun z : ℂ × ℂ =>
    ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z.1 * z.2 ^ i
  have ft (r : R) : f r t = atPt a r := congrArg (valAt t) (hf r)
  have eq (y : ℂ) : F (t,y) = (p.map (atPt a)).eval y := by
    rw [← eval₂_eq_eval_map, eval₂_eq_sum_range]
    simp only [F,ft]
  have dc : ContDiffAt ℂ 1 F (t,c) := by
    apply ContDiffAt.sum
    intro i _
    exact ((df _).comp (t,c) contDiffAt_fst).mul (contDiffAt_snd.pow _)
  let u := ((p.map (atPt a)).derivative).eval c
  have ds : fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ u := by
    have e : HasFDerivAt (fun w => F (t,w))
        (ContinuousLinearMap.toSpanSingleton ℂ u) c := by
      simp_rw [eq]
      exact ((p.map (atPt a)).hasDerivAt c).hasFDerivAt
    exact (((dc.differentiableAt one_ne_zero).hasFDerivAt).comp c
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) t c)).unique e
  have inv : (fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [ds]
    refine ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℂ u) (LinearMap.ker_eq_bot.mpr ?_)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · exact fun x y hxy => mul_right_cancel₀ hd hxy
    · exact fun y => ⟨y / u, div_mul_cancel₀ y hd⟩
  let g := dc.implicitFunction one_ne_zero inv
  refine ⟨germ t g, ⟨g,rfl,dc.contDiffAt_implicitFunction one_ne_zero inv⟩,
    dc.implicitFunction_apply_self one_ne_zero inv, ?_⟩
  have vanish : germ t (fun x => F (x,g x)) = 0 := by
    rw [← map_zero (germ t)]
    apply Germ.coe_eq.mpr
    filter_upwards [dc.eventually_apply_implicitFunction one_ne_zero inv] with x hx
    exact hx.trans ((eq c).trans hc)
  rw [eval₂_eq_sum_range]
  have aux : (fun x => F (x,g x)) = ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g ^ i := by
    funext x
    simp only [F,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [aux] at vanish
  simpa only [map_sum,map_mul,map_pow,hf] using vanish
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {R : Type} [CommRing R] [IsDomain R]
lemma pseudo_step {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (le : p.natDegree ≤ q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)).degree <
      q.degree := by
  have pc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have qc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have f : (C p.leadingCoeff * q).degree = q.degree := by
    rw [degree_mul,degree_C pc,zero_add]
  conv_rhs => rw [← f]
  refine degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr pc) hq) ?_
  · rw [f,degree_mul_X_pow,degree_mul,degree_C qc,zero_add,
      degree_eq_natDegree hq,degree_eq_natDegree hp,← Nat.cast_add,Nat.add_sub_of_le le]
  · rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,mul_comm]

variable {t : ℂ} (a : R →+* G t)

lemma lift_all (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x))
    (c : ℂ) (p : R[X]) (hp : p ≠ 0) (root : p.eval₂ (atPt a) c = 0)
    (low : ∀ q : R[X], q ≠ 0 → q.eval₂ (atPt a) c = 0 → p.natDegree ≤ q.natDegree)
    (u : G t) (hu : p.eval₂ a u = 0) (q : R[X]) (hq : q.eval₂ (atPt a) c = 0) :
    q.eval₂ a u = 0 := by
  by_cases z : q = 0
  · simp [z]
  let r := C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)
  have small : r.degree < q.degree := pseudo_step hp z (low q z hq)
  have hr : r.eval₂ (atPt a) c = 0 := by simp [r,eval₂_mul,root,hq]
  have van : r.eval₂ a u = 0 := by
    by_cases hz : r = 0
    · simp [hz]
    have size : r.natDegree < q.natDegree := (natDegree_lt_natDegree_iff hz).mpr small
    exact lift_all ha reg c p hp root low u hu r hr
  have unit : IsUnit (a p.leadingCoeff) :=
    reg_unit (reg _) (fun h => leadingCoeff_ne_zero.mpr hp (ha (h.trans (map_zero (atPt a)).symm)))
  apply unit.mul_right_inj.mp
  simpa [r,eval₂_mul,hu] using van
termination_by q.natDegree

omit [IsDomain R] in
lemma extension (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x)) (c : ℂ) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧
      ∀ p : R[X], p.eval₂ (atPt a) c = 0 → p.eval₂ a u = 0 := by
  classical
  let := ha.isDomain (atPt a)
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ (atPt a) c = 0 ∧ p.natDegree = n
  by_cases h : ∃ n, P n
  · obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
    have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ (atPt a) c = 0) : p.natDegree ≤ q.natDegree :=
      deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
    have pos : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq,eval₂_C] at hc
      exact hp (eq.trans (by rw [ha (hc.trans (map_zero (atPt a)).symm),map_zero]))
    have hd : ((p.map (atPt a)).derivative).eval c ≠ 0 := by
      have nz : p.derivative ≠ 0 := by
        intro bad
        have ne : (p.map (atPt a)).derivative ≠ 0 :=
          derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective ha])
        exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
      rw [derivative_map,← eval₂_eq_eval_map]
      exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
    obtain ⟨u,hu,uc,up⟩ := implicit_root a reg p c (by rwa [← eval₂_eq_eval_map]) hd
    exact ⟨u,hu,uc,lift_all a ha reg c p hp hc low u up⟩
  · refine ⟨_,reg_const c,rfl,?_⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact h ⟨_,p,hn,hp,rfl⟩
    simp [z]
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {t : ℂ}

def Good (S : Subring (G t)) : Prop := ∀ u ∈ S, Reg u ∧ (valAt t u = 0 → u = 0)

lemma good_extend {R : Type} [CommRing R] (a : R →+* G t) (reg : ∀ r, Reg (a r))
    (u : G t) (hu : Reg u)
    (all : ∀ p : R[X], p.eval₂ (atPt a) (valAt t u) = 0 → p.eval₂ a u = 0) :
    Good (eval₂RingHom a u).range := by
  rintro _ ⟨p,rfl⟩
  change Reg (p.eval₂ a u) ∧ (valAt t (p.eval₂ a u) = 0 → p.eval₂ a u = 0)
  rw [hom_eval₂]
  refine ⟨?_,all p⟩
  obtain ⟨g,rfl,dg⟩ := hu
  choose f hf df using reg
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i, ?_, ?_⟩
  · simp only [map_sum,map_mul,map_pow,hf,eval₂_eq_sum_range]
  · simp only [show (∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i) =
        fun z => ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z * g z ^ i from by
          funext z; simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]]
    exact ContDiffAt.sum (fun i _ => (df _).mul (dg.pow i))

lemma good_inj {S : Subring (G t)} (h : Good S) : Function.Injective (atPt S.subtype) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (h _ (S.sub_mem x.2 y.2)).2 (by rw [map_sub]; exact sub_eq_zero.mpr he)

lemma good_max (S : Subring (G t)) (h : Good S) :
    ∃ T : Subring (G t), S ≤ T ∧ Maximal Good T := by
  refine zorn_le_nonempty₀ {A : Subring (G t) | Good A} ?_ S h
  intro c hc ch y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed
    (directedOn_iff_directed.mp ch.directedOn)).mp hx
  exact (show Good i.val from hc i.property) x hi

lemma good_surj {S : Subring (G t)} (maxi : Maximal Good S) :
    Function.Surjective (atPt S.subtype) := by
  intro c
  have reg : ∀ r : S, Reg (S.subtype r) := fun r => (maxi.1 _ r.property).1
  obtain ⟨u,hu,uc,up⟩ := extension S.subtype (good_inj maxi.1) reg c
  rw [← uc] at up
  have inc : S ≤ (eval₂RingHom S.subtype u).range := by
    intro r hr
    exact ⟨C (⟨r,hr⟩ : S), eval₂_C _ _⟩
  have back := maxi.2 (good_extend S.subtype reg u hu up) inc
  exact ⟨⟨u,back ⟨X,eval₂_X _ _⟩⟩, uc⟩

abbrev kConst (t : ℂ) : ℂ →+* G t := (germ t).comp (Pi.constRingHom ℂ ℂ)

theorem section_at {K : Type} [CommRing K] [Algebra K ℂ] (ht : Transcendental K t) :
    ∃ σ : ℂ →+* G t, σ t = germ t id ∧
      (∀ x : K, σ (algebraMap K ℂ x) = kConst t (algebraMap K ℂ x)) ∧
      ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  let a := (kConst t).comp (algebraMap K ℂ)
  let u := germ t id
  let S := (eval₂RingHom a u).range
  have hs : Good S := by
    apply good_extend a (fun r => reg_const _) u ⟨id,rfl,contDiffAt_id⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact ht ⟨p,hn,hp⟩
    simp [z]
  obtain ⟨T,le,mx⟩ := good_max S hs
  let e := RingEquiv.ofBijective (atPt T.subtype) ⟨good_inj mx.1,good_surj mx⟩
  let σ := T.subtype.comp e.symm.toRingHom
  have keep (x : G t) (hx : x ∈ S) : σ (valAt t x) = x :=
    congrArg T.subtype (e.symm_apply_apply ⟨x,le hx⟩)
  refine ⟨σ,keep u ⟨X,eval₂_X _ _⟩,fun x => keep (a x) ⟨C x,eval₂_C _ _⟩,?_⟩
  intro c
  exact ⟨(mx.1 _ (e.symm c).property).1,e.apply_symm_apply c⟩
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
namespace PencilArc
variable {R ι : Type} [CommRing R] {t : ℂ}
lemma uniform_zero [Finite ι] (P : Set (MvPolynomial ι ℂ)) (v : ℂ → ι → ℂ)
    (ev : ∀ p ∈ P, ∀ᶠ u in 𝓝 t, eval (v u) p = 0) :
    ∀ᶠ u in 𝓝 t, ∀ p ∈ P, eval (v u) p = 0 := by
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  have ev' : ∀ᶠ u in 𝓝 t, ∀ p ∈ s, eval (v u) p = 0 :=
    (eventually_all_finset s).mpr fun p hp => ev p (sub hp)
  filter_upwards [ev'] with u hu
  have le : Ideal.span P ≤ RingHom.ker (eval (v u)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
    rw [eq,Ideal.span_le]
    exact fun p hp => hu p hp
  exact fun p hp => le (Ideal.subset_span hp)

lemma uniform_relations [Finite ι] (a : R →+* ℂ) (σ : ℂ →+* G t)
    (fix : ∀ r : R, σ (a r) = kConst t (a r))
    (x : ι → ℂ) (v : ℂ → ι → ℂ)
    (eq : ∀ i, germ t (fun u => v u i) = σ (x i)) :
    ∀ᶠ u in 𝓝 t, ∀ p : MvPolynomial ι R, eval₂ a x p = 0 → eval₂ a (v u) p = 0 := by
  let P := MvPolynomial.map a '' {p : MvPolynomial ι R | eval₂ a x p = 0}
  have ev (p : MvPolynomial ι ℂ) (hp : p ∈ P) : ∀ᶠ u in 𝓝 t, eval (v u) p = 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    change eval₂ a x q = 0 at hq
    let b : R →+* (ℂ → ℂ) := (Pi.constRingHom ℂ ℂ).comp a
    let y := fun i u => v u i
    have val (u : ℂ) : eval₂ b y q u = eval (v u) (MvPolynomial.map a q) := by
      rw [eval_map]
      exact hom_eval₂ q b (Pi.evalRingHom _ u) y
    have gz : germ t (eval₂ b y q) = germ t 0 := by
      have coef : (germ t).comp b = σ.comp a := RingHom.ext fun r => (fix r).symm
      rw [hom_eval₂,coef,show (fun i => germ t (y i)) = (fun i => σ (x i)) from funext eq,
        ← hom_eval₂,hq,map_zero,map_zero]
    filter_upwards [Germ.coe_eq.mp gz] with u hu
    exact (val u).symm.trans hu
  filter_upwards [uniform_zero P v ev] with u hu p hp
  rw [← eval_map]
  exact hu _ ⟨p,hp,rfl⟩
end PencilArc
end

open Set Filter Topology MvPolynomial
namespace Saturate
variable {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t : ℂ}
lemma dense_translate (B : Subalgebra L ℂ) (hi : Complex.I ∈ B) (t : ℂ) :
    Dense {u | u - t ∈ B} := by
    let g : ℝ × ℝ → ℂ := fun z => t + Complex.equivRealProdCLM.symm z
    have hg : DenseRange g := Function.Surjective.denseRange
      (fun z => ⟨Complex.equivRealProdCLM (z-t), by unfold g; rw [ContinuousLinearEquiv.symm_apply_apply]; abel⟩)
    have hq : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    apply (hg.comp hq (by unfold g; fun_prop)).mono
    rintro _ ⟨⟨r,s⟩,rfl⟩
    have rat (q : ℚ) : (q : ℂ) ∈ B := by
      have h : (q : ℂ) ∈ L := by
        have mem := L.algebraMap_mem (algebraMap ℚ K q)
        rw [← IsScalarTower.algebraMap_apply] at mem
        exact mem
      exact B.algebraMap_mem ⟨_,h⟩
    change g _ - t ∈ B
    simp only [g,add_sub_cancel_left,Complex.equivRealProdCLM_symm_apply,
      Prod.map_fst,Prod.map_snd,Complex.ofReal_ratCast]
    exact B.add_mem (rat _) (B.mul_mem (rat _) hi)

/-- Local uniqueness over free coordinates propagates a transcendental
central fibre to an open family. The chart itself can have arbitrary
complex coefficients. -/
theorem chart_fill {ι J : Type} [Fintype ι] [Fintype J]
    (ht : Transcendental L t)
    (T : Set (MvPolynomial ι L))
    (Z : Set (ι → ℂ)) (eqZ : ∀ x, x ∈ Z ↔ ∀ p ∈ T, eval₂ (algebraMap L ℂ) x p = 0)
    {U : Set ℂ} (op : IsOpen U) (co : IsPreconnected U) (ut : t ∈ U)
    {V : Set (J → ℂ)} (ov : IsOpen V)
    (g : ℂ → (J → ℂ) → (ι → ℂ)) (e : J → ι) (i : ι)
    (free : ∀ y ∈ V, ∀ j, g t y (e j) = y j)
    (base : ∀ y ∈ V, g t y i = t)
    (uniq : ∀ y ∈ V, ∀ᶠ x in 𝓝 (g t y), x ∈ Z →
      (∀ j, x (e j) = y j) → x = g (x i) y)
    (van : ∀ y ∈ V, g t y ∈ Z)
    (vertical : ∀ y ∈ V, DifferentiableOn ℂ (fun u => g u y) U)
    (horiz : ∀ u ∈ U, ContinuousOn (g u) V) :
    ∀ u ∈ U, ∀ y ∈ V, g u y ∈ Z := by
  let B : Subalgebra L ℂ := Algebra.adjoin L ({Complex.I} : Set ℂ)
  let : Algebra.IsIntegral L B := Algebra.IsIntegral.adjoin (by
    rintro x (rfl : x = Complex.I)
    exact ⟨Polynomial.X ^ 2 + Polynomial.C (1 : L),
      Polynomial.monic_X_pow_add_C _ two_ne_zero, by simp⟩)
  have hi : Complex.I ∈ B := Algebra.subset_adjoin (by simp)
  have dense : Dense (B : Set ℂ) := by simpa using dense_translate B hi 0
  let D := Set.pi (Set.univ : Set J) (fun _ => (B : Set ℂ))
  have hd : Dense D := dense_pi _ (fun _ _ => dense)
  have htB : Transcendental B t := fun h => ht (h.restrictScalars L)
  obtain ⟨σ,σt,fix,sec⟩ := PencilArc.section_at htB
  choose f hf df using fun c => (sec c).1
  let v := fun u c => f c u
  have fixL : ∀ z : L, σ (algebraMap L ℂ z) = PencilArc.kConst t (algebraMap L ℂ z) :=
    fun z => fix (algebraMap L B z)
  have near (w) (hw : w ∈ V) (wd : w ∈ D) : ∀ᶠ u in 𝓝 t, g u w ∈ Z := by
    let x := g t w
    have mov := PencilArc.uniform_relations (algebraMap L ℂ) σ fixL x (fun u => v u ∘ x)
      (fun j => hf (x j))
    have cv : ContinuousAt (fun u => v u ∘ x) t :=
      continuousAt_pi.mpr (fun j => (df (x j)).continuousAt)
    have eq : v t ∘ x = x :=
      funext fun j => (congrArg (PencilArc.valAt t) (hf (x j))).trans (sec (x j)).2
    have tend : Tendsto (fun u => v u ∘ x) (𝓝 t) (𝓝 (g t w)) := by
      have c := cv.tendsto
      rw [eq] at c
      exact c
    have stable : ∀ᶠ u in 𝓝 t, ∀ j, v u (w j) = w j := by
      apply eventually_all.mpr
      intro j
      exact Filter.Germ.coe_eq.mp ((hf (w j)).trans (fix ⟨w j,wd j (mem_univ _)⟩))
    have param : ∀ᶠ u in 𝓝 t, v u t = u := Filter.Germ.coe_eq.mp ((hf t).trans σt)
    filter_upwards [mov,tend.eventually (uniq w hw),stable,param] with u hu loc st tu
    have mem : v u ∘ x ∈ Z := (eqZ _).mpr (fun p hp => hu p ((eqZ _).mp (van w hw) p hp))
    have E := loc mem (fun j => by simp only [Function.comp_apply,x,free w hw,st])
    rw [Function.comp_apply,show x i = t from base w hw,tu] at E
    exact E ▸ mem
  intro u hu y hy
  apply (eqZ _).mpr
  intro p hp
  let P := MvPolynomial.map (algebraMap L ℂ) p
  have ev (x : ι → ℂ) : eval x P = eval₂ (algebraMap L ℂ) x p := eval_map _ _ _
  have dif : Differentiable ℂ (fun x => eval x P) := by
    suffices ∀ q : MvPolynomial ι ℂ, Differentiable ℂ (fun x => eval x q) from this P
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact differentiable_const _
    | add x y dx dy => simp only [map_add]; exact dx.add dy
    | mul_X x j dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply _)
  have zero : EqOn (fun y => eval (g u y) P) (fun _ => (0:ℂ)) (V ∩ D) := by
    rintro w ⟨hw,wd⟩
    have vert := (dif.comp_differentiableOn (vertical w hw)).analyticOnNhd op
    exact vert.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const co ut
      ((near w hw wd).mono fun v h => (ev _).trans ((eqZ _).mp h p hp)) hu
  rw [← ev]
  exact zero.of_subset_closure (dif.continuous.comp_continuousOn (horiz u hu))
    continuousOn_const inter_subset_left (hd.open_subset_closure_inter ov) hy
end Saturate


section
open Module
namespace Chow
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- A full rank polynomial system can be completed to local coordinates by
selecting coordinate entries. This avoids introducing extra coefficients
that might move under conjugation. -/
theorem complete_coordinates (L : (ι → ℂ) →L[ℂ] E)
    (sur : Function.Surjective L) (d : ℕ) (dim : Fintype.card ι = finrank ℂ E + d) :
    ∃ (e : Fin d → ι) (A : (ι → ℂ) ≃L[ℂ] (E × (Fin d → ℂ))),
      ∀ x, A x = (L x, fun j => x (e j)) := by
  let K := LinearMap.ker L.toLinearMap
  let f : ι → K →ₗ[ℂ] ℂ := fun j => (LinearMap.proj j).comp K.subtype
  have sep : ∀ x : K, x ≠ 0 → ∃ j, f j x ≠ 0 := by
    intro x nx
    by_contra! h
    exact nx (Subtype.ext (funext h))
  have n : finrank ℂ K = d := by
    have e := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,dim] at e
    exact Nat.add_left_cancel e
  obtain ⟨e,h⟩ := select f sep d n.ge
  let p : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)
  let A := L.prod p
  have onto : Function.Surjective A := by
    rintro ⟨b,c⟩
    obtain ⟨x,hx⟩ := sur b
    obtain ⟨y,hy⟩ := h (c - p x)
    have zero : L y.val = 0 := y.property
    have val : p y.val = c - p x := hy
    refine ⟨y.val + x,?_⟩
    change (L (y.val + x),p (y.val + x)) = _
    rw [map_add,map_add,zero,zero_add,hx,val,sub_add_cancel]
  have eq : finrank ℂ (ι → ℂ) = finrank ℂ (E × (Fin d → ℂ)) := by
    simp [finrank_prod,dim]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq (f := A.toLinearMap)).mpr onto
  exact ⟨e,(LinearEquiv.ofBijective A.toLinearMap ⟨inj,onto⟩).toContinuousLinearEquiv,fun x => rfl⟩
end Chow


end

section
open Set Filter Topology Module
open scoped ContDiff
namespace Chow
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {d : ℕ} {Z : Set (ι → ℂ)} {z : ι → ℂ}

theorem central {p : Fin d → ℂ} {f : (Fin d → ℂ) → (ι → ℂ)}
    {J : (Fin d → ℂ) →L[ℂ] (ι → ℂ)} (df : HasStrictFDerivAt f J p)
    (ij : Function.Injective J) (fp : f p = z)
    {F : (ι → ℂ) → E} {L : (ι → ℂ) →L[ℂ] E} (der : HasFDerivAt F L z)
    (near : ∀ᶠ x in 𝓝 p, f x ∈ Z ∧ F (f x) = F z)
    (P : (ι → ℂ) →L[ℂ] (Fin d → ℂ)) (joint : Function.Injective (L.prod P))
    {G : E × (Fin d → ℂ) → (ι → ℂ)}
    (inv : ∀ᶠ x in 𝓝 z, G (F x,P x) = x) :
    ∀ᶠ y in 𝓝 (P z), G (F z,y) ∈ Z := by
  have comp : HasFDerivAt (F ∘ f) (L.comp J) p :=
    (show HasFDerivAt F L (f p) by rw [fp]; exact der).comp p df.hasFDerivAt
  have zero : L.comp J = 0 := by
    have e : F ∘ f =ᶠ[𝓝 p] (fun _ => F z) := near.mono fun _ h => h.2
    exact (comp.congr_of_eventuallyEq e.symm).unique (hasFDerivAt_const _ _)
  let D := P.comp J
  have inj : Function.Injective D := by
    intro x y h
    apply ij
    apply joint
    have a (u) : L (J u) = 0 := DFunLike.congr_fun zero u
    change (L (J x), D x) = (L (J y), D y)
    rw [a,a,h]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have dh : HasStrictFDerivAt (P ∘ f) B.toContinuousLinearMap p := P.hasStrictFDerivAt.comp p df
  have ret : ∀ᶠ x in 𝓝 p, G (F (f x),P (f x)) = f x := by
    have c := df.hasFDerivAt.continuousAt.tendsto
    rw [fp] at c
    exact c.eventually inv
  rw [← fp]
  have tr := dh.localInverse_tendsto
  filter_upwards [tr.eventually near,tr.eventually ret,dh.eventually_right_inverse] with y hy hr he
  rw [hy.2] at hr
  change P (f _) = y at he
  rw [he] at hr
  rw [fp,hr]
  exact hy.1
end Chow

end

section
open Set Filter Topology Module MvPolynomial
open scoped ContDiff
namespace Chow
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {d : ℕ} {Z : Set (ι → ℂ)} {z : ι → ℂ}
  {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ}

/-- A full rank subsystem on a smooth transcendental slice controls the
entire family in a neighbourhood of the marked point. -/
theorem family (i : ι) (ht : Transcendental L (z i))
    (T : Set (MvPolynomial ι L)) (eqZ : ∀ x, x ∈ Z ↔ ∀ p ∈ T, eval₂ (algebraMap L ℂ) x p = 0)
    {F : (ι → ℂ) → ℂ × E} (analytic : ContDiffAt ℂ ω F z)
    (van : ∀ x ∈ Z, F x = (x i,0)) (hz : z ∈ Z)
    (sur : Function.Surjective (fderiv ℂ F z)) (dim : Fintype.card ι = finrank ℂ (ℂ × E) + d)
    {p : Fin d → ℂ} {f : (Fin d → ℂ) → (ι → ℂ)}
    {J : (Fin d → ℂ) →L[ℂ] (ι → ℂ)} (df : HasStrictFDerivAt f J p)
    (ij : Function.Injective J) (fp : f p = z)
    (near : ∀ᶠ x in 𝓝 p, f x ∈ Z ∧ f x i = z i) :
    ∀ᶠ x in 𝓝 z, x ∈ Z ↔ F x = (x i,0) := by
  obtain ⟨e,A,eq⟩ := complete_coordinates _ sur d dim
  let P : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)
  let H := fun x => (F x,P x)
  have der := (analytic.differentiableAt (by simp)).hasFDerivAt
  have same : (fderiv ℂ F z).prod P = A.toContinuousLinearMap := by
    ext1 x
    exact (eq x).symm
  have dH : HasFDerivAt H A.toContinuousLinearMap z := by
    rw [← same]
    exact der.prodMk P.hasFDerivAt
  have cH : ContDiffAt ℂ ω H z := analytic.prodMk P.contDiff.contDiffAt
  have nz : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := cH.localInverse dH nz
  have cg : ContDiffAt ℂ ω G (H z) := cH.to_localInverse dH nz
  have ds := cH.hasStrictFDerivAt' dH nz
  have left : ∀ᶠ x in 𝓝 z, G (F x,P x) = x := ds.eventually_left_inverse
  have right : ∀ᶠ a in 𝓝 (H z), H (G a) = a := ds.eventually_right_inverse
  have inj : Function.Injective ((fderiv ℂ F z).prod P) := by rw [same]; exact A.injective
  have axis := central df ij fp der (Z:=Z)
    (near.mono fun x hx => ⟨hx.1,by rw [van _ hx.1,van _ hz,hx.2]⟩) P inj left
  let I := fun q : ℂ × (Fin d → ℂ) => ((q.1,(0:E)),q.2)
  let g := fun u y => G ((u,(0:E)),y)
  have ic : Tendsto I (𝓝 (z i,P z)) (𝓝 (H z)) := by
    have c : Continuous I := by unfold I; fun_prop
    simpa only [I,H,van _ hz] using (c.continuousAt (x := (z i,P z))).tendsto
  have tr : Tendsto G (𝓝 (H z)) (𝓝 z) := ds.localInverse_tendsto
  have ok := ic.eventually (right.and ((cg.eventually (by simp)).and
    (tr.eventually (eventually_eventually_nhds.mpr left))))
  rw [nhds_prod_eq] at ok
  obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp ok
  obtain ⟨r,nr,br⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨W,sw,ow,pw⟩ := mem_nhds_iff.mp (inter_mem hV axis)
  let B := Metric.ball (z i) r
  have tb : z i ∈ B := Metric.mem_ball_self nr
  have ob : IsOpen B := Metric.isOpen_ball
  have good (u) (hu : u ∈ B) (y) (hy : y ∈ W) :=
    sub (show (u,y) ∈ U ×ˢ V from ⟨br hu,(sw hy).1⟩)
  have fill : ∀ u ∈ B, ∀ y ∈ W, g u y ∈ Z := by
    apply Saturate.chart_fill ht T Z eqZ ob (convex_ball _ _).isPreconnected tb ow g e i
    · intro y hy j
      exact congrFun (congrArg Prod.snd (good _ tb _ hy).1) j
    · intro y hy
      have mem : g (z i) y ∈ Z := by
        have h := (sw hy).2
        rw [van _ hz] at h
        exact h
      have h : F (g (z i) y) = (z i,0) := congrArg Prod.fst (good _ tb _ hy).1
      rw [van _ mem] at h
      exact congrArg Prod.fst h
    · intro y hy
      filter_upwards [(good _ tb _ hy).2.2] with x hx zx ex
      have pxy : P x = y := funext ex
      rw [van _ zx,pxy] at hx
      exact hx.symm
    · intro y hy
      have h := (sw hy).2
      rw [van _ hz] at h
      exact h
    · intro y hy u hu
      have a := (good u hu y hy).2.1.differentiableAt (by simp)
      exact (a.comp u (show DifferentiableAt ℂ (fun s : ℂ => ((s,(0:E)),y)) u by fun_prop)).differentiableWithinAt
    · intro u hu y hy
      have a : ContinuousAt G ((u,(0:E)),y) := (good u hu y hy).2.1.continuousAt
      exact (a.comp (show ContinuousAt (fun s => ((u,(0:E)),s)) y by fun_prop)).continuousWithinAt
  filter_upwards [left,(continuous_apply i).continuousAt.preimage_mem_nhds (ob.mem_nhds tb),
    P.continuous.continuousAt.preimage_mem_nhds (ow.mem_nhds pw)] with x hx bx wx
  refine ⟨van x,fun h => ?_⟩
  rw [h] at hx
  exact hx ▸ fill (x i) bx (P x) wx
end Chow


end

section

/-!
# Recovering the central vanishing ideal from a coefficient hull

Fix a plane parameter (t,a), and take the smallest closed algebraic locus
over L containing the marked affine fibre S. If S is invariant under
automorphisms fixing L,t,a and ℂ is algebraic over L[t], then restriction
of its vanishing ideal gives exactly the vanishing ideal of S. This is
an equality of polynomial ideals, including first-order information.

Descend any invariant subspace by taking a counterexample of smallest
support and canceling each coefficient against an automorphic conjugate.
Two such cancellations force every coefficient ratio into the fixed
field. Denominator clearing produces an equation over the parameter ring,
with scaling nonzero at the marked pair.
-/
section
open Set MvPolynomial
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)

end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

def pair (t a : ℂ) := fun i : Bool => if i then t else a
def joint (t a : ℂ) (x : ι → ℂ) := Sum.elim x (pair t a)

end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι R : Type} [CommRing R]

/-- Lift a polynomial over a field of fractions to one with coefficients in the ring.
The common denominator remains nonzero at the original specialization. -/
lemma clear_scale (φ : R →+* ℂ) (p : MvPolynomial ι ℂ)
    (mem : ∀ i ∈ p.support, coeff i p ∈ Subfield.closure (φ.range : Set ℂ)) :
    ∃ (q : MvPolynomial ι R) (d : R), φ d ≠ 0 ∧ MvPolynomial.map φ q = φ d • p := by
  classical
  have lift : ∀ s : Finset (ι →₀ ℕ), s ⊆ p.support →
      ∃ (q : MvPolynomial ι R) (d : R), φ d ≠ 0 ∧
      MvPolynomial.map φ q = C (φ d) * ∑ i ∈ s, monomial i (coeff i p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0,1,by simp,by simp⟩
    | @insert i s ni ih =>
      intro sub
      have h := mem i (sub (Finset.mem_insert_self _ _))
      rw [Subfield.mem_closure_iff, Subring.closure_eq] at h
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := h
      have nb : φ b ≠ 0 := by
        intro e
        have hn := mem_support_iff.mp (sub (Finset.mem_insert_self i s))
        exact hn (he.symm.trans (by rw [e,div_zero]))
      obtain ⟨q,d,nd,eq⟩ := ih (fun j hj => sub (Finset.mem_insert_of_mem hj))
      refine ⟨C d * monomial i a + C b * q,b*d,by rw [map_mul]; exact mul_ne_zero nb nd,?_⟩
      rw [map_add,map_mul,map_mul,map_C,map_C,map_monomial,eq,map_mul,
        Finset.sum_insert ni,monomial_eq,monomial_eq,(div_eq_iff nb).mp he,map_mul,map_mul]
      ring
  obtain ⟨q,d,nd,eq⟩ := lift p.support (by rfl)
  rw [← p.as_sum] at eq
  exact ⟨q,d,nd,eq.trans C_mul'⟩
end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι : Type}
theorem descend (K : Subfield ℂ) [IsGalois K ℂ] (W V : Submodule ℂ (MvPolynomial ι ℂ))
    (stable : ∀ p ∈ W, ∀ τ : ℂ ≃ₐ[K] ℂ, MvPolynomial.map τ.toRingEquiv.toRingHom p ∈ W)
    (known : ∀ p ∈ W, (∀ i ∈ p.support, coeff i p ∈ K) → p ∈ V) :
    W ≤ V := by
  classical
  intro p hp
  by_contra bad
  have h : ∃ n, ∃ p ∈ W, p ∉ V ∧ p.support.card = n := ⟨_,p,hp,bad,rfl⟩
  obtain ⟨q,hq,nq,d⟩ := Nat.find_spec h
  have mini (r : MvPolynomial ι ℂ) (hr : r ∈ W) (small : r.support ⊂ q.support) : r ∈ V := by
    by_contra n
    exact Nat.find_min h (Finset.card_lt_card small |>.trans_eq d) ⟨r,hr,n,rfl⟩
  have qn : q ≠ 0 := fun e => nq (e.symm ▸ V.zero_mem)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp qn)
  let a := coeff i q
  have na : a ≠ 0 := mem_support_iff.mp hi
  have sub (x : ℂ) : (x • q).support ⊆ q.support := by
    intro k hk
    rw [mem_support_iff,coeff_smul,smul_eq_mul] at hk
    exact mem_support_iff.mpr (right_ne_zero_of_mul hk)
  have rat (j : ι →₀ ℕ) (hj : j ∈ (a⁻¹ • q).support) : coeff j (a⁻¹ • q) ∈ K := by
    have fix : ∀ τ : ℂ ≃ₐ[K] ℂ, τ (coeff j (a⁻¹ • q)) = coeff j (a⁻¹ • q) := by
      intro τ
      let r := MvPolynomial.map τ.toRingEquiv.toRingHom q
      have red (k : ι →₀ ℕ) (hk : k ∈ q.support) :
          τ (coeff k q) • q - coeff k q • r ∈ V := by
        refine mini _ (W.sub_mem (W.smul_mem _ hq) (W.smul_mem _ (stable q hq τ))) ?_
        have eq (l : ι →₀ ℕ) : coeff l (τ (coeff k q) • q - coeff k q • r) =
            τ (coeff k q) * coeff l q - coeff k q * τ (coeff l q) := by
          rw [coeff_sub,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul, coeff_map]
          rfl
        have le : (τ (coeff k q) • q - coeff k q • r).support ⊆ q.support := by
          intro l hl
          rw [mem_support_iff,eq] at hl
          exact mem_support_iff.mpr (fun n => hl (by simp [n]))
        exact (Finset.ssubset_iff_of_subset le).mpr ⟨k,hk,by
          rw [mem_support_iff,eq]; simp [mul_comm]⟩
      let b := coeff j q
      have mem := V.sub_mem (V.smul_mem a (red j (sub _ hj))) (V.smul_mem b (red i hi))
      have lin : (a * τ b - b * τ a) • q ∈ V := by
        convert mem using 1
        change _ = a • (τ b • q - b • r) - b • (τ a • q - a • r)
        module
      have e : a * τ b - b * τ a = 0 := by
        by_contra ne
        exact nq (by simpa only [inv_smul_smul₀ ne] using V.smul_mem (a * τ b - b * τ a)⁻¹ (show
          (a * τ b - b * τ a) • q ∈ V from lin))
      rw [coeff_smul,smul_eq_mul,map_mul,map_inv₀]
      change (τ a)⁻¹ * τ b = a⁻¹ * b
      rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff ((map_ne_zero_iff _ τ.injective).mpr na) na]
      exact (mul_comm _ _).trans (sub_eq_zero.mp e)
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr fix
    exact hu ▸ u.property
  exact nq (by simpa only [smul_inv_smul₀ na] using V.smul_mem a (known _ (W.smul_mem _ hq) rat))
end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem finite_point (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ) (a : ℂ) :
    Algebra.IsAlgebraic (Subfield.closure ((pt L t a).range : Set ℂ)) ℂ := by
  let A := Algebra.adjoin L ({t} : Set ℂ)
  let K := Subfield.closure ((pt L t a).range : Set ℂ)
  have hle : A.toSubring ≤ K.toSubring := by
    intro x hx
    apply Subfield.subset_closure
    change x ∈ Algebra.adjoin L ({t} : Set ℂ) at hx
    change x ∈ (pt L t a).range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = t := hx
      exact ⟨X true,by simp [pt]⟩
    | algebraMap x => exact ⟨C x,by simp [pt]⟩
    | add x y _ _ h k => exact (pt L t a).range.add_mem h k
    | mul x y _ _ h k => exact (pt L t a).range.mul_mem h k
  let i : A →+* K := Subring.inclusion hle
  let : Algebra A K := i.toAlgebra
  let : IsScalarTower A K ℂ := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A ℂ := ha
  have inj : Function.Injective i := fun x y e => Subtype.ext (congrArg (fun z : K => z.val) e)
  exact Algebra.IsAlgebraic.extendScalars inj

def central (φ : R →+* ℂ) (S : Set (ι → ℂ)) : Set (MvPolynomial ι ℂ) :=
  {p | ∃ q : MvPolynomial ι R, MvPolynomial.map φ q = p ∧ ∀ x ∈ S, eval x p = 0}

theorem span_specializations (φ : R →+* ℂ)
    [Algebra.IsAlgebraic (Subfield.closure (φ.range : Set ℂ)) ℂ]
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c, τ (φ c) = φ c) →
      ∀ x ∈ S, τ ∘ x ∈ S) (p : MvPolynomial ι ℂ) (hp : ∀ x ∈ S, eval x p = 0) :
    p ∈ Submodule.span ℂ (central φ S) := by
  let K := Subfield.closure (φ.range : Set ℂ)
  let : IsAlgClosure K ℂ := ⟨inferInstance,inferInstance⟩
  let : IsGalois K ℂ := IsGalois.mk
  let W : Submodule ℂ (MvPolynomial ι ℂ) :=
    { carrier := {q | ∀ x ∈ S, eval x q = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {x y} h k z hz => by rw [map_add, h z hz, k z hz,add_zero]
      smul_mem' := fun c {p} h x hx => by rw [← C_mul',map_mul,h x hx,mul_zero] }
  refine descend K W _ ?_ ?_ (show p ∈ W from hp)
  · intro q hq τ x hx
    have inv : τ.symm ∘ x ∈ S := stable τ.symm.toRingEquiv (fun c =>
      τ.symm.commutes (⟨φ c,Subfield.subset_closure (show φ c ∈ φ.range from ⟨_,rfl⟩)⟩ : K)) x hx
    have e := map_eval τ.toRingEquiv.toRingHom (τ.symm ∘ x) q
    rw [hq _ inv,map_zero] at e
    have h : τ.toRingEquiv.toRingHom ∘ (τ.symm ∘ x) = x := funext fun i =>
      τ.apply_symm_apply _
    rw [h] at e
    exact e.symm
  · intro q hq mem
    obtain ⟨r,d,nd,e⟩ := clear_scale φ q mem
    have h : φ d • q ∈ Submodule.span ℂ (central φ S) :=
      Submodule.subset_span ⟨r,e,W.smul_mem (φ d) hq⟩
    simpa only [inv_smul_smul₀ nd] using
      (Submodule.span ℂ (central φ S)).smul_mem (φ d)⁻¹ h
end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

def hull (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) (S : Set (ι → ℂ)) :
    Set ((ι ⊕ Bool) → ℂ) := {y | ∀ Q : MvPolynomial (ι ⊕ Bool) L,
      (∀ x ∈ S, eval₂Hom (algebraMap L ℂ) (joint t a x) Q = 0) →
        eval₂Hom (algebraMap L ℂ) y Q = 0}

noncomputable def overBase : MvPolynomial ι (MvPolynomial Bool L) →+* MvPolynomial (ι ⊕ Bool) L :=
  eval₂Hom (rename Sum.inr).toRingHom (fun i => X (Sum.inl i))

lemma over_eval (x : ι → ℂ) (q : MvPolynomial ι (MvPolynomial Bool L)) :
    eval₂Hom (algebraMap L ℂ) (joint t a x) (overBase q) = eval₂Hom (pt L t a) x q := by
  suffices h : (eval₂Hom (algebraMap L ℂ) (joint t a x)).comp overBase = eval₂Hom (pt L t a) x from
    DFunLike.congr_fun h q
  apply MvPolynomial.ringHom_ext
  · intro p
    rw [RingHom.comp_apply,overBase,eval₂Hom_C,eval₂Hom_C]
    suffices h : (eval₂Hom (algebraMap L ℂ) (joint t a x)).comp
        (rename Sum.inr).toRingHom = pt L t a from DFunLike.congr_fun h p
    apply MvPolynomial.ringHom_ext
    · intro c; simp [pt]
    · intro i; simp [joint,pair,pt]
  · intro i
    simp [overBase,joint]

theorem lift_hull (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) =
      algebraMap L ℂ c) → τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (p : MvPolynomial ι ℂ) (hp : ∀ x ∈ S, eval x p = 0) :
    ∃ P : MvPolynomial (ι ⊕ Bool) ℂ,
      (∀ y ∈ hull L t a S, eval y P = 0) ∧
      ∀ x, eval (joint t a x) P = eval x p := by
  let : Algebra.IsAlgebraic (Subfield.closure ((pt L t a).range : Set ℂ)) ℂ := finite_point ha a
  have st : ∀ τ : ℂ ≃+* ℂ, (∀ c, τ (pt L t a c) = pt L t a c) → ∀ x ∈ S, τ ∘ x ∈ S := by
    intro τ fix
    exact stable τ (fun c => by simpa [pt] using fix (C c))
      (by simpa [pt] using fix (X true)) (by simpa [pt] using fix (X false))
  have h := span_specializations (pt L t a) S st p hp
  clear hp
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨q,rfl,van⟩ := hq
    let Q := MvPolynomial.map (algebraMap L ℂ) (overBase q)
    have eq (y : (ι ⊕ Bool) → ℂ) : eval y Q = eval₂Hom (algebraMap L ℂ) y (overBase q) := eval_map _ _ _
    have e (x : ι → ℂ) : eval (joint t a x) Q = eval x (MvPolynomial.map (pt L t a) q) := by
      rw [eq,over_eval,eval_map]
      rfl
    refine ⟨Q,fun y hy => ?_,e⟩
    rw [eq]
    exact hy (overBase q) (fun x hx => (eq _).symm.trans ((e x).trans (van x hx)))
  | zero => exact ⟨0,by simp,by simp⟩
  | add p q _ _ vp vq =>
    obtain ⟨P,hP,eP⟩ := vp
    obtain ⟨Q,hQ,eQ⟩ := vq
    exact ⟨P+Q,fun y hy => by rw [map_add,hP _ hy,hQ _ hy,add_zero],
      fun x => by rw [map_add,eP,eQ,map_add]⟩
  | smul c p _ vp =>
    obtain ⟨P,hP,eP⟩ := vp
    exact ⟨C c * P,fun y hy => by rw [map_mul,hP _ hy,mul_zero],
      fun x => by rw [← C_mul',map_mul,eval_C,eP,map_mul,eval_C]⟩
end Orbit

end

section
open MvPolynomial Set
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

lemma hull_project (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ)
    {S : Set (ι → ℂ)} {x : ι → ℂ} (hx : x ∈ S) : joint t a x ∈ hull L t a S :=
  fun _ h => h x hx

lemma hull_equations (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) (S : Set (ι → ℂ)) :
    ∃ T : Set (MvPolynomial (ι ⊕ Bool) L),
    ∀ y, y ∈ hull L t a S ↔ ∀ P ∈ T, eval₂ (algebraMap L ℂ) y P = 0 := by
  exact ⟨{Q | ∀ x ∈ S, eval₂Hom (algebraMap L ℂ) (joint t a x) Q = 0},fun _ => Iff.rfl⟩

theorem fibre_kernel (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) =
      algebraMap L ℂ c) → τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (p : MvPolynomial ι ℂ) :
    (∀ x ∈ S, eval x p = 0) ↔
    ∃ P : MvPolynomial (ι ⊕ Bool) ℂ, (∀ y ∈ hull L t a S, eval y P = 0) ∧
      ∀ x, eval (joint t a x) P = eval x p := by
  refine ⟨lift_hull ha S stable p,?_⟩
  rintro ⟨P,v,e⟩ x hx
  exact (e x).symm.trans (v _ (hull_project L t a hx))

theorem fibre_exact (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) =
      algebraMap L ℂ c) → τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (E : Set (MvPolynomial ι ℂ)) (closed : ∀ x, x ∈ S ↔ ∀ P ∈ E, eval x P = 0) :
    ∀ x, joint t a x ∈ hull L t a S ↔ x ∈ S := by
  intro x
  refine ⟨?_,hull_project L t a⟩
  intro hx
  apply (closed _).mpr
  intro p hp
  obtain ⟨P,v,e⟩ := lift_hull ha S stable p (fun y hy => (closed _).mp hy p hp)
  exact (e x).symm.trans (v _ hx)
end Orbit

end

section
open MvPolynomial
namespace Orbit
variable {E D F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma triangular {x : E} {y : D} (f : E × D → F) (g : D → G)
    (df : DifferentiableAt ℂ f (x,y)) (dg : DifferentiableAt ℂ g y)
    (sf : Function.Surjective (fderiv ℂ (fun u => f (u,y)) x))
    (sg : Function.Surjective (fderiv ℂ g y)) :
    Function.Surjective (fderiv ℂ (fun z : E × D => (f z,g z.2)) (x,y)) := by
  have lhs := df.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x y)
  change Function.Surjective (fderiv ℂ (f ∘ fun u => (u,y)) x) at sf
  rw [lhs.fderiv] at sf
  have rhs := df.hasFDerivAt.prodMk
    (dg.hasFDerivAt.comp (x,y) (ContinuousLinearMap.snd ℂ E D).hasFDerivAt)
  change Function.Surjective (fderiv ℂ (fun z => (f z,(g ∘ ContinuousLinearMap.snd ℂ E D) z)) (x,y))
  rw [rhs.fderiv]
  rintro ⟨a,b⟩
  obtain ⟨v,hv⟩ := sg b
  obtain ⟨u,hu⟩ := sf (a - fderiv ℂ f (x,y) (0,v))
  refine ⟨(u,v),Prod.ext ?_ hv⟩
  change fderiv ℂ f (x,y) (u,v) = a
  change fderiv ℂ f (x,y) (u,0) = _ at hu
  rw [show (u,v) = (u,(0:D)) + ((0:E),v) by simp,map_add,hu,sub_add_cancel]

lemma diff_eval {ι : Type} [Fintype ι] (B : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun x => eval x B) := by
  induction B using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply i)
end Orbit

end

section
open MvPolynomial Set
namespace Orbit
variable {ι κ : Type} [Fintype ι] [Fintype κ] {t a : ℂ}

lemma pair_rank {q : ℂ × ℂ → ℂ} (h : DifferentiableAt ℂ q (a,t))
    (dq : deriv (fun b => q (b,t)) a ≠ 0) :
    Function.Surjective (fderiv ℂ (fun u : ℂ × ℂ => (q u,u.2)) (a,t)) := by
  apply triangular (x := a) (y := t) q id h differentiableAt_id
  · let D := fderiv ℂ (fun b => q (b,t)) a
    have ne : D 1 ≠ 0 := dq
    intro v
    change ∃ x, D x = v
    refine ⟨(v / D 1) • (1:ℂ),?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne]
  · rw [fderiv_id]
    exact fun v => ⟨v,rfl⟩

lemma full_rank (q : ℂ × ℂ → ℂ) (h : DifferentiableAt ℂ q (a,t))
    (dq : deriv (fun b => q (b,t)) a ≠ 0)
    (P : κ → MvPolynomial (ι ⊕ Bool) ℂ)
    (x : ι → ℂ) (rk : Function.Surjective (fderiv ℂ (fun z i => eval (joint t a z) (P i)) x)) :
    Function.Surjective (fderiv ℂ
          (fun u : (ι → ℂ) × ℂ × ℂ => ((fun i => eval (joint u.2.2 u.2.1 u.1) (P i)),
            q u.2,u.2.2)) (x,a,t)) := by
  let j := fun u : (ι → ℂ) × ℂ × ℂ => joint u.2.2 u.2.1 u.1
  let f := fun u i => eval (j u) (P i)
  have dj : Differentiable ℂ j := by
    apply differentiable_pi.mpr
    rintro (i|i)
    · change Differentiable ℂ (fun u : (ι → ℂ) × ℂ × ℂ => u.1 i)
      fun_prop
    · cases i
      · change Differentiable ℂ (fun u : (ι → ℂ) × ℂ × ℂ => u.2.1)
        fun_prop
      · change Differentiable ℂ (fun u : (ι → ℂ) × ℂ × ℂ => u.2.2)
        fun_prop
  have df : Differentiable ℂ f := by
    apply differentiable_pi.mpr
    intro i
    exact (diff_eval (P i)).comp dj
  let g := fun u : ℂ × ℂ => (q u,u.2)
  have dg : DifferentiableAt ℂ g (a,t) := h.prodMk differentiableAt_snd
  exact triangular (x := x) (y := (a,t)) f g (df _) dg rk (pair_rank h dq)
end Orbit

end

section
open MvPolynomial Set
namespace Orbit
variable {ι κ L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem family (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) =
      algebraMap L ℂ c) → τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ i, ∀ x ∈ S, eval x (p i) = 0) :
    ∃ P : κ → MvPolynomial (ι ⊕ Bool) ℂ,
      (∀ i, ∀ y ∈ hull L t a S, eval y (P i) = 0) ∧
      (∀ i z, eval (joint t a z) (P i) = eval z (p i)) := by
  choose P van eq using fun i => lift_hull ha S stable (p i) (hp i)
  exact ⟨P,van,eq⟩
end Orbit

end

section
open MvPolynomial
namespace Orbit
variable {ι κ : Type} [Fintype ι] [Fintype κ] {t a : ℂ}
omit [Fintype ι] [Fintype κ] in
lemma jac_congr (f g : (ι → ℂ) → κ → ℂ) (h : ∀ i z, f z i = g z i) (x : ι → ℂ)
    (sur : Function.Surjective (fderiv ℂ g x)) :
    Function.Surjective (fderiv ℂ f x) := by
  rwa [show f = g from funext fun z => funext fun i => h i z]
theorem rank_extension (p : κ → MvPolynomial ι ℂ) (P : κ → MvPolynomial (ι ⊕ Bool) ℂ)
    (eq : ∀ i z, eval (joint t a z) (P i) = eval z (p i)) :
      ∀ (x : ι → ℂ) (q : ℂ × ℂ → ℂ), DifferentiableAt ℂ q (a,t) →
        deriv (fun b => q (b,t)) a ≠ 0 →
        Function.Surjective (fderiv ℂ (fun z i => eval z (p i)) x) →
        Function.Surjective (fderiv ℂ
          (fun u : (ι → ℂ) × ℂ × ℂ => ((fun i => eval (joint u.2.2 u.2.1 u.1) (P i)),
            q u.2,u.2.2)) (x,a,t)) := by
  intro x q d dq rk
  exact full_rank q d dq P x
    (jac_congr (fun z i => eval (joint t a z) (P i)) (fun z i => eval z (p i)) eq x rk)
end Orbit

end

section
open MvPolynomial Set
namespace Orbit
variable {ι κ L : Type} [Fintype ι] [Fintype κ] [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem rank_transfer (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) =
      algebraMap L ℂ c) → τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ i, ∀ x ∈ S, eval x (p i) = 0) :
    ∃ P : κ → MvPolynomial (ι ⊕ Bool) ℂ,
      (∀ i, ∀ y ∈ hull L t a S, eval y (P i) = 0) ∧
      (∀ i z, eval (joint t a z) (P i) = eval z (p i)) ∧
      ∀ (x : ι → ℂ) (q : ℂ × ℂ → ℂ), DifferentiableAt ℂ q (a,t) →
        deriv (fun b => q (b,t)) a ≠ 0 →
        Function.Surjective (fderiv ℂ (fun z i => eval z (p i)) x) →
        Function.Surjective (fderiv ℂ
          (fun u : (ι → ℂ) × ℂ × ℂ => ((fun i => eval (joint u.2.2 u.2.1 u.1) (P i)),
            q u.2,u.2.2)) (x,a,t)) := by
  obtain ⟨P,van,e⟩ := family ha S stable p hp
  exact ⟨P,van,e,rank_extension p P e⟩
end Orbit

end

section
-- Adapted from @drdedge's freezing argument, generalized to integral domains.
-- Source: https://github.com/drdedge/open-math-agents/blob/2eea21bb0a7de00af343fead67a60ac43301018c/proofs/wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.lean
noncomputable section
open Filter Topology Set Algebra
namespace PencilArc
variable {K : Type} [CommRing K] [IsDomain K] [Algebra K ℂ] {t : ℂ}

theorem frozen (ht : Transcendental K t) :
    ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ := by
  have ht' : AlgebraicIndepOn K id {t} :=
    (algebraicIndependent_singleton_iff (⟨t,rfl⟩ : ({t} : Set ℂ))).mpr ht
  obtain ⟨S,sub,b⟩ := exists_isTranscendenceBasis_superset ht'
  let i : S := ⟨t,sub rfl⟩
  let W : Set ℂ := ((↑) : S → ℂ) '' {i}ᶜ
  have e : Set.range ((↑) : S → ℂ) = W ∪ {t} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j = i
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl ⟨j,h,rfl⟩
    · rintro (⟨j,_,rfl⟩ | h)
      · exact ⟨j,rfl⟩
      · exact ⟨i,Eq.symm h⟩
  refine ⟨Algebra.adjoin K W,b.1.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp),?_⟩
  have ha := b.isAlgebraic
  rw [e,Algebra.adjoin_union_eq_adjoin_adjoin] at ha
  exact ha
end PencilArc
end

end
end
section
open Set Filter Topology Module MvPolynomial
open scoped ContDiff
namespace Marked
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}
  {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ}

def j (t a : ℂ) (x : ι → ℂ) : ι ⊕ Bool → ℂ :=
  Sum.elim x (fun i : Bool => if i then t else a)

abbrev V (ι : Type) := (ι → ℂ) × ℂ × ℂ
abbrev D (ι : Type) := ι ⊕ Bool → ℂ

noncomputable def join : V ι →L[ℂ] D ι :=
  ContinuousLinearMap.pi (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℂ (ι → ℂ) (ℂ × ℂ))) (fun b =>
    (if b then ContinuousLinearMap.snd ℂ ℂ ℂ else ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ (ι → ℂ) (ℂ × ℂ))))

noncomputable def rotate : (ℂ × (κ → ℂ) × ℂ) →L[ℂ] V κ :=
  let f := ContinuousLinearMap.fst ℂ ℂ ((κ → ℂ) × ℂ)
  let s := ContinuousLinearMap.snd ℂ ℂ ((κ → ℂ) × ℂ)
  ((ContinuousLinearMap.fst ℂ (κ → ℂ) ℂ).comp s).prod
    (((ContinuousLinearMap.snd ℂ (κ → ℂ) ℂ).comp s).prod f)

theorem unpack (F : D ι → ℂ × (κ → ℂ) × ℂ) (p : V ι)
    (c : DifferentiableAt ℂ F (join p))
    (sur : Function.Surjective (fderiv ℂ (fun x => rotate (F (join x))) p)) :
    Function.Surjective (fderiv ℂ F (join p)) := by
  have eq := (rotate.hasFDerivAt.comp p (c.hasFDerivAt.comp p join.hasFDerivAt)).fderiv
  change Function.Surjective (fderiv ℂ (rotate ∘ F ∘ join) p) at sur
  rw [eq] at sur
  intro y
  obtain ⟨x,hx⟩ := sur (rotate y)
  refine ⟨join x,?_⟩
  let r := fun z : V κ => (z.2.2,z.1,z.2.1)
  exact congrArg r hx
end Marked

end

section
open Set Filter Topology Module MvPolynomial
open scoped ContDiff
namespace Marked
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}
  {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t a : ℂ}

omit [Fintype ι] in
lemma join_eq (u : V ι) : join u = Orbit.joint u.2.2 u.2.1 u.1 := by
  funext i
  rcases i with i|b
  · rfl
  · cases b <;> rfl

theorem regular_hull (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ c = c.val) →
      τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ i, ∀ x ∈ S, eval x (p i) = 0)
    (x : ι → ℂ) (hx : x ∈ S)
    (rk : Function.Surjective (fderiv ℂ (fun z i => eval z (p i)) x))
    (q : ℂ × ℂ → ℂ) (cq : ContDiffAt ℂ ω q (a,t))
    (dq : deriv (fun b => q (b,t)) a ≠ 0)
    (vq : ∀ y ∈ Orbit.hull L t a S, q (y (.inr false), y (.inr true)) = 0)
    (dim : Fintype.card ι = Fintype.card κ + d)
    {b : Fin d → ℂ} {f : (Fin d → ℂ) → D ι}
    {J : (Fin d → ℂ) →L[ℂ] D ι} (df : HasStrictFDerivAt f J b)
    (ij : Function.Injective J) (fp : f b = Orbit.joint t a x)
    (near : ∀ᶠ u in 𝓝 b, ∃ w ∈ S, f u = Orbit.joint t a w) :
    ∃ F : D ι → ℂ × (κ → ℂ) × ℂ,
      ContDiffAt ℂ ω F (Orbit.joint t a x) ∧
      Function.Surjective (fderiv ℂ F (Orbit.joint t a x)) ∧
      ∀ᶠ y in 𝓝 (Orbit.joint t a x), y ∈ Orbit.hull L t a S ↔ F y = (y (.inr true),0) := by
  obtain ⟨P,van,_,rank⟩ := Orbit.rank_transfer ha S (a:=a) stable p hp
  let z := Orbit.joint t a x
  let H := Orbit.hull L t a S
  let F := fun y : D ι => (y (.inr true),(fun j => eval y (P j)),q (y (.inr false), y (.inr true)))
  have poly (Q : MvPolynomial (ι ⊕ Bool) ℂ) : ContDiff ℂ ω (fun y => eval y Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact contDiff_const
    | add x y dx dy => simp only [map_add]; exact dx.add dy
    | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (contDiff_apply ℂ ℂ i)
  have cf : ContDiffAt ℂ ω F z := by
    refine (contDiff_apply ℂ ℂ (Sum.inr true : ι ⊕ Bool)).contDiffAt.prodMk ((contDiff_pi.mpr (fun j => poly (P j))).contDiffAt.prodMk ?_)
    exact cq.comp z (show ContDiffAt ℂ ω (fun y : D ι => (y (.inr false), y (.inr true))) z by fun_prop)
  have sr : Function.Surjective (fderiv ℂ F z) := by
    have eq : (fun y : V ι => rotate (F (join y))) =
        (fun u : V ι => ((fun j => eval (Orbit.joint u.2.2 u.2.1 u.1) (P j)), q u.2,u.2.2)) := by
      funext y
      rw [join_eq]
      rfl
    have h := unpack F (x,a,t) (by rw [join_eq]; exact cf.differentiableAt (by simp))
      (by rw [eq]; exact rank x q (cq.differentiableAt (by simp)) dq rk)
    rw [join_eq] at h
    exact h
  refine ⟨F,cf,sr,?_⟩
  let T := {Q : MvPolynomial (ι ⊕ Bool) L |
    ∀ v ∈ S, eval₂Hom (algebraMap L ℂ) (Orbit.joint t a v) Q = 0}
  have cent (v) (hv : v ∈ S) : Orbit.joint t a v ∈ H := fun _ h => h v hv
  have dh : Fintype.card (ι ⊕ Bool) = finrank ℂ (ℂ × (κ → ℂ) × ℂ) + d := by
    simp [finrank_prod,dim]
    <;> omega
  have zero (u) (hu : u ∈ H) : F u = (u (.inr true),0) := by
    have E : (fun j => eval u (P j)) = 0 := funext fun j => van j u hu
    unfold F
    rw [E,vq u hu]
    rfl
  refine Chow.family (Sum.inr true) (z := z) (L := L) ht T (Z:=H) (fun _ => Iff.rfl)
    cf zero (cent _ hx) sr dh df ij fp ?_
  filter_upwards [near] with u hu
  obtain ⟨v,hv,e⟩ := hu
  rw [e]
  exact ⟨cent _ hv,rfl⟩
end Marked


end
end

section
/-! # The cotangent test on an affine quotient

For a quotient by a finite list of equations, a collection of coordinates
injective on their joint tangent space generates the maximal ideal modulo
its square. This argument uses neither smoothness nor radicality.
-/
noncomputable section
namespace ChartIdeal
open MvPolynomial Set Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι]
abbrev A (ι : Type) := MvPolynomial ι ℂ
abbrev V (ι : Type) := ι → ℂ

theorem poly_diff (P : A ι) : ContDiff ℂ ω (fun z => eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (contDiff_apply ℂ ℂ i)

variable (I : Ideal (A ι)) (x : V ι)
abbrev π := Ideal.Quotient.mkₐ ℂ I
def centre (P : A ι) : A ι ⧸ I := π I P - algebraMap ℂ _ (eval x P)

omit [Fintype ι] in
lemma centre_mem (e : (A ι ⧸ I) →ₐ[ℂ] ℂ)
    (he : ∀ P, e (π I P) = eval x P) (P : A ι) :
    centre I x P ∈ RingHom.ker e := by
  rw [RingHom.mem_ker,centre,map_sub,he,AlgHom.commutes]
  exact sub_self _

omit [Fintype ι] in
lemma centre_mul (P Q : A ι) :
    centre I x (P*Q) = eval x P • centre I x Q + eval x Q • centre I x P +
      centre I x P * centre I x Q := by
  have h (a : ℂ) (b : A ι ⧸ I) : a • b = algebraMap ℂ _ a * b := Algebra.smul_def a b
  rw [h,h]
  simp only [centre,map_mul]
  ring

lemma derivative (e : (A ι ⧸ I) →ₐ[ℂ] ℂ)
    (he : ∀ P, e (π I P) = eval x P)
    (l : (A ι ⧸ I) →ₗ[ℂ] ℂ)
    (kill : ∀ a ∈ (RingHom.ker e)^2, l a = 0) (P : A ι) :
    fderiv ℂ (fun y => eval y P) x (fun i => l (centre I x (X i))) = l (centre I x P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : π I (C c) = algebraMap ℂ _ c := (π I).commutes c
    simp [centre,h]
  | add P Q a b =>
    have plus : centre I x (P+Q) = centre I x P + centre I x Q := by
      simp only [centre,map_add]
      abel
    simp only [map_add,plus]
    rw [fderiv_fun_add ((poly_diff P).differentiable (by simp) x)
      ((poly_diff Q).differentiable (by simp) x)]
    exact congrArg₂ (· + ·) a b
  | mul_X P i a =>
    have h : l (centre I x P * centre I x (X i)) = 0 := by
      apply kill
      rw [pow_two]
      exact Ideal.mul_mem_mul (centre_mem I x e he _) (centre_mem I x e he _)
    rw [centre_mul,map_add,h,add_zero,map_add,map_smul,map_smul]
    simp only [map_mul,eval_X]
    rw [fderiv_fun_mul ((poly_diff P).differentiable (by simp) x)
      (differentiableAt_apply i x), (hasFDerivAt_apply i x).fderiv]
    change (eval x P) • (l (centre I x (X i))) + x i • (fderiv ℂ (fun y => eval y P) x (fun i => l (centre I x (X i)))) = _
    rw [a]

theorem spans {δ : Type} (u : δ → ι)
    (e : (A ι ⧸ I) →ₐ[ℂ] ℂ) (he : ∀ P, e (π I P) = eval x P)
    (test : ∀ v : V ι, (∀ P ∈ I, fderiv ℂ (fun y => eval y P) x v = 0) →
      (∀ i, v (u i) = 0) → v = 0) :
    RingHom.ker e ≤ Ideal.span (range (fun i => centre I x (X (u i)))) ⊔ (RingHom.ker e)^2 := by
  let M := Ideal.span (range (fun i => centre I x (X (u i)))) ⊔ (RingHom.ker e)^2
  let N := M.restrictScalars ℂ
  intro a ha
  change a ∈ N
  by_contra no
  obtain ⟨l,ne,hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
  have zero (b) (hb : b ∈ M) : l b = 0 := by
    have h : l b ∈ N.map l := ⟨b,hb,rfl⟩
    rwa [hl,Submodule.mem_bot] at h
  have der := derivative I x e he l (fun b hb => zero b ((show (RingHom.ker e)^2 ≤ M from le_sup_right) hb))
  let v := fun i => l (centre I x (X i))
  have hv : v = 0 := by
    apply test
    · intro P hP
      have hp : π I P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hP
      rw [show fderiv ℂ (fun y => eval y P) x v = _ from der P,centre,← he,hp]
      simp
    · intro i
      exact zero _ ((show Ideal.span (range (fun i => centre I x (X (u i)))) ≤ M from le_sup_left) (Ideal.subset_span (mem_range_self i)))
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I a
  have ev : eval x P = 0 := (he P).symm.trans ha
  apply ne
  have h : fderiv ℂ (fun y => eval y P) x v = l (centre I x P) := der P
  simpa only [hv,map_zero,centre,ev,sub_zero] using h.symm

end ChartIdeal
end
end

section
noncomputable section
namespace ChartIdeal
open MvPolynomial Set Filter Topology Module
open scoped ContDiff
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
variable (I J : Ideal (A ι)) (x : V ι)

theorem local_equations (inc : I ≤ J) (F : V ι → E)
    (zero : F x = 0) (analytic : ContDiffAt ℂ ω F x)
    (sur : Function.Surjective (fderiv ℂ F x))
    (d : ℕ) (dim : Fintype.card ι = finrank ℂ E + d)
    (tangent : ∀ v, (∀ Q ∈ I, fderiv ℂ (fun y => eval y Q) x v = 0) →
      fderiv ℂ F x v = 0)
    (van : ∀ᶠ y in 𝓝 x, F y = 0 → ∀ Q ∈ J, eval y Q = 0) :
    ∃ s : A ι, eval x s ≠ 0 ∧ J.map (algebraMap (A ι) (Localization.Away s)) =
      I.map (algebraMap (A ι) (Localization.Away s)) := by
  classical
  obtain ⟨e,L,eq⟩ := Chow.complete_coordinates _ sur d dim
  let P : V ι →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)
  let H := fun y => (F y,P y)
  have der := (analytic.differentiableAt (by simp)).hasFDerivAt
  have same : (fderiv ℂ F x).prod P = L.toContinuousLinearMap := by
    ext1 y
    exact (eq y).symm
  have dH : HasFDerivAt H L.toContinuousLinearMap x := by
    rw [← same]
    exact der.prodMk P.hasFDerivAt
  have cH : ContDiffAt ℂ ω H x := analytic.prodMk P.contDiff.contDiffAt
  have nz : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := cH.localInverse dH nz
  have ds := cH.hasStrictFDerivAt' dH nz
  have right : ∀ᶠ a in 𝓝 (H x), H (G a) = a := ds.eventually_right_inverse
  have tr : Tendsto G (𝓝 (H x)) (𝓝 x) := ds.localInverse_tendsto
  let g := fun u => G ((0:E),P x + u)
  have ct : Tendsto (fun u => ((0:E),P x + u)) (𝓝 0) (𝓝 (H x)) := by
    have c : Continuous (fun u => ((0:E),P x + u)) := by fun_prop
    simpa only [H,zero,add_zero] using (c.continuousAt (x := 0)).tendsto
  have tg : Tendsto g (𝓝 0) (𝓝 x) := tr.comp ct
  have gx : g 0 = x := by
    have le : G (H x) = x := ds.eventually_left_inverse.self_of_nhds
    simpa only [H,zero,g,add_zero] using le
  have ok : ∀ᶠ u in 𝓝 0, (∀ Q ∈ J, eval (g u) Q = 0) ∧ P (g u) = P x + u := by
    filter_upwards [ct.eventually right,tg.eventually van] with u hu hv
    exact ⟨hv (congrArg Prod.fst hu),congrArg Prod.snd hu⟩
  let h := fun u => if ∀ Q ∈ J, eval (g u) Q = 0 then g u else x
  have heq : h =ᶠ[𝓝 0] g := ok.mono fun u hu => if_pos hu.1
  have hx : h 0 = x := heq.self_of_nhds.trans gx
  have mem (u) : ∀ Q ∈ J, eval (h u) Q = 0 := by
    unfold h
    split
    · assumption
    · exact van.self_of_nhds zero
  let σ := fun u => Ideal.Quotient.liftₐ I (aeval (h u)) (fun Q hQ => by
    rw [aeval_eq_eval]; exact mem u Q (inc hQ))
  have hev (u Q) : σ u (π I Q) = eval (h u) Q := by
    change aeval (h u) Q = _
    rw [aeval_eq_eval]
  have ev (Q) : σ 0 (π I Q) = eval x Q := by rw [hev,hx]
  have span := spans I x e (σ 0) ev (by
    intro v hv hv'
    apply L.injective
    rw [eq,map_zero,tangent _ hv]
    exact Prod.ext rfl (funext hv'))
  have coord (i) : ∀ᶠ u in 𝓝 0, σ u (centre I x (X (e i))) = u i := by
    filter_upwards [ok,heq] with u hu hh
    rw [centre,map_sub,hev,AlgHom.commutes,eval_X,eval_X,hh]
    change P (g u) i - P x i = _
    rw [hu.2,Pi.add_apply,add_sub_cancel_left]
  obtain ⟨s,hs,loc⟩ := TangentRays.of_section I J inc σ _ coord span (by
    intro b
    obtain ⟨Q,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I b
    change ContinuousAt (fun u => σ u (π I Q)) 0
    simp_rw [hev]
    have ch : ContinuousAt h 0 := by rw [ContinuousAt,hx]; exact tg.congr' heq.symm
    exact (poly_diff Q).continuous.continuousAt.comp ch) (by
    intro Q hQ
    exact Eventually.of_forall fun u => (hev u Q).trans (mem u Q hQ))
  exact ⟨s,fun h0 => hs ((ev s).trans h0),loc⟩


end ChartIdeal
end
end

section
noncomputable section
namespace ChartIdeal
open MvPolynomial Set Filter Topology Module
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev system (p : κ → A ι) : V ι → V κ := fun y i => eval y (p i)

theorem equations (p : κ → A ι) (x : V ι) (H : Set (V ι))
    (hx : x ∈ H) (van : ∀ i, ∀ y ∈ H, eval y (p i) = 0)
    (sur : Function.Surjective (fderiv ℂ (system p) x))
    (d : ℕ) (dim : Fintype.card ι = Fintype.card κ + d)
    (near : ∀ᶠ y in 𝓝 x, system p y = 0 → y ∈ H) :
    ∃ s : A ι, eval x s ≠ 0 ∧ (vanishingIdeal ℂ H).map (algebraMap (A ι) (Localization.Away s)) =
      (Ideal.span (range p)).map (algebraMap (A ι) (Localization.Away s)) := by
  have c : ContDiffAt ℂ ω (system p) x := (contDiff_pi.mpr fun i => poly_diff (p i)).contDiffAt
  refine local_equations _ _ x ?_ (system p) (funext fun i => van i x hx) c sur d
    (by simpa [V] using dim) ?_ ?_
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_vanishingIdeal_iff.mpr fun y hy => by rw [aeval_eq_eval]; exact van i y hy
  · intro v hv
    funext i
    have h := hv (p i) (Ideal.subset_span (mem_range_self i))
    change fderiv ℂ (fun y => system p y i) x v = 0 at h
    rw [fderiv_apply (c.differentiableAt (by simp))] at h
    exact h
  · filter_upwards [near] with y hy
    intro h Q hQ
    have h0 := mem_vanishingIdeal_iff.mp hQ y (hy h)
    rw [aeval_eq_eval] at h0
    exact h0

abbrev unpack (κ : Type) : (ℂ × (κ → ℂ) × ℂ) →L[ℂ] (Option κ → ℂ) :=
  let s := ContinuousLinearMap.snd ℂ ℂ ((κ → ℂ) × ℂ)
  ContinuousLinearMap.pi (fun i => match i with
    | none => (ContinuousLinearMap.snd ℂ (κ → ℂ) ℂ).comp s
    | some j => (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℂ (κ → ℂ) ℂ).comp s))

lemma unpack_sur (F : V ι → ℂ × (κ → ℂ) × ℂ) (x : V ι)
    (c : DifferentiableAt ℂ F x) (sur : Function.Surjective (fderiv ℂ F x)) :
    Function.Surjective (fderiv ℂ (unpack κ ∘ F) x) := by
  rw [((unpack κ).hasFDerivAt.comp x c.hasFDerivAt).fderiv]
  intro y
  obtain ⟨v,hv⟩ := sur (0,fun j => y (some j),y none)
  refine ⟨v,?_⟩
  change unpack κ (fderiv ℂ F x v) = _
  rw [hv]
  funext i
  cases i <;> rfl


end ChartIdeal
end
end

section
noncomputable section
open Set Filter Topology Module MvPolynomial
open scoped ContDiff
namespace Marked
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}
  {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t a : ℂ}

set_option maxHeartbeats 800000 in
theorem ideal_hull (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ c = c.val) →
      τ t = t → τ a = a → ∀ x ∈ S, τ ∘ x ∈ S)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ i, ∀ x ∈ S, eval x (p i) = 0)
    (x : ι → ℂ) (hx : x ∈ S)
    (rk : Function.Surjective (fderiv ℂ (fun z i => eval z (p i)) x))
    (q : ℂ × ℂ → ℂ) (cq : ContDiffAt ℂ ω q (a,t))
    (dq : deriv (fun b => q (b,t)) a ≠ 0)
    (vq : ∀ y ∈ Orbit.hull L t a S, q (y (.inr false), y (.inr true)) = 0)
    (Q : MvPolynomial (ι ⊕ Bool) ℂ) (eqQ : ∀ y, eval y Q = q (y (.inr false),y (.inr true)))
    (dim : Fintype.card ι = Fintype.card κ + d)
    {b : Fin d → ℂ} {f : (Fin d → ℂ) → D ι}
    {J : (Fin d → ℂ) →L[ℂ] D ι} (df : HasStrictFDerivAt f J b)
    (ij : Function.Injective J) (fp : f b = Orbit.joint t a x)
    (near : ∀ᶠ u in 𝓝 b, ∃ w ∈ S, f u = Orbit.joint t a w) :
    ∃ (r : Option κ → MvPolynomial (ι ⊕ Bool) ℂ) (s : MvPolynomial (ι ⊕ Bool) ℂ),
      eval (Orbit.joint t a x) s ≠ 0 ∧
      Function.Surjective (fderiv ℂ (ChartIdeal.system r) (Orbit.joint t a x)) ∧
      Ideal.span (range r) ≤ vanishingIdeal ℂ (Orbit.hull L t a S) ∧
      (vanishingIdeal ℂ (Orbit.hull L t a S)).map (algebraMap _ (Localization.Away s)) =
        (Ideal.span (range r)).map (algebraMap _ (Localization.Away s)) ∧
      Function.Surjective (fderiv ℂ (fun y : D ι => (y (.inr true), ChartIdeal.system r y))
        (Orbit.joint t a x)) := by
  obtain ⟨P,van,_,rank⟩ := Orbit.rank_transfer ha S (a:=a) stable p hp
  let z := Orbit.joint t a x
  let H := Orbit.hull L t a S
  let F := fun y : D ι => (y (.inr true),(fun j => eval y (P j)),q (y (.inr false), y (.inr true)))
  have poly (Q : MvPolynomial (ι ⊕ Bool) ℂ) : ContDiff ℂ ω (fun y => eval y Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact contDiff_const
    | add x y dx dy => simp only [map_add]; exact dx.add dy
    | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (contDiff_apply ℂ ℂ i)
  have cf : ContDiffAt ℂ ω F z := by
    refine (contDiff_apply ℂ ℂ (Sum.inr true : ι ⊕ Bool)).contDiffAt.prodMk ((contDiff_pi.mpr (fun j => poly (P j))).contDiffAt.prodMk ?_)
    exact cq.comp z (show ContDiffAt ℂ ω (fun y : D ι => (y (.inr false), y (.inr true))) z by fun_prop)
  have sr : Function.Surjective (fderiv ℂ F z) := by
    have eq : (fun y : V ι => rotate (F (join y))) =
        (fun u : V ι => ((fun j => eval (Orbit.joint u.2.2 u.2.1 u.1) (P j)), q u.2,u.2.2)) := by
      funext y
      rw [join_eq]
      rfl
    have h := unpack F (x,a,t) (by rw [join_eq]; exact cf.differentiableAt (by simp))
      (by rw [eq]; exact rank x q (cq.differentiableAt (by simp)) dq rk)
    rw [join_eq] at h
    exact h

  let T := {Q : MvPolynomial (ι ⊕ Bool) L |
    ∀ v ∈ S, eval₂Hom (algebraMap L ℂ) (Orbit.joint t a v) Q = 0}
  have cent (v) (hv : v ∈ S) : Orbit.joint t a v ∈ H := fun _ h => h v hv
  have dh : Fintype.card (ι ⊕ Bool) = finrank ℂ (ℂ × (κ → ℂ) × ℂ) + d := by
    simp [finrank_prod,dim]
    <;> omega
  have zero (u) (hu : u ∈ H) : F u = (u (.inr true),0) := by
    have E : (fun j => eval u (P j)) = 0 := funext fun j => van j u hu
    unfold F
    rw [E,vq u hu]
    rfl
  have nearH : ∀ᶠ u in 𝓝 z, u ∈ H ↔ F u = (u (.inr true),0) := by
    refine Chow.family (Sum.inr true) (z := z) (L := L) ht T (Z:=H) (fun _ => Iff.rfl)
      cf zero (cent _ hx) sr dh df ij fp ?_
    filter_upwards [near] with u hu
    obtain ⟨v,hv,e⟩ := hu
    rw [e]
    exact ⟨cent _ hv,rfl⟩
  let r : Option κ → MvPolynomial (ι ⊕ Bool) ℂ := fun i => Option.elim i Q P
  have eq : ChartIdeal.system r = ChartIdeal.unpack κ ∘ F := by
    funext y i
    cases i with
    | none => exact eqQ y
    | some _ => rfl
  have rs : Function.Surjective (fderiv ℂ (ChartIdeal.system r) z) := by
    rw [eq]; exact ChartIdeal.unpack_sur F z (cf.differentiableAt (by simp)) sr
  have rv (i) (y) (hy : y ∈ H) : eval y (r i) = 0 := by
    cases i with
    | none => exact (eqQ y).trans (vq y hy)
    | some j => exact van j y hy
  have rn : ∀ᶠ y in 𝓝 z, ChartIdeal.system r y = 0 → y ∈ H := by
    filter_upwards [nearH] with y hy
    intro h
    apply hy.mpr
    have zq : q (y (.inr false),y (.inr true)) = 0 :=
      (eqQ y).symm.trans (congrFun h none)
    have zp : (fun j => eval y (P j)) = 0 := funext fun j => congrFun h (some j)
    unfold F
    rw [zp,zq]
    rfl
  obtain ⟨s,hs,h⟩ := ChartIdeal.equations r z H (cent _ hx) rv rs (d+1)
    (by simp [dim]; omega) rn
  have joint : Function.Surjective (fderiv ℂ (fun y : D ι => (y (.inr true), ChartIdeal.system r y)) z) := by
    let U := (ContinuousLinearMap.fst ℂ ℂ ((κ → ℂ) × ℂ)).prod (ChartIdeal.unpack κ)
    rw [eq]
    change Function.Surjective (fderiv ℂ (U ∘ F) z)
    rw [(U.hasFDerivAt.comp z (cf.differentiableAt (by simp)).hasFDerivAt).fderiv]
    intro w
    obtain ⟨v,hv⟩ := sr (w.1,fun j => w.2 (some j),w.2 none)
    refine ⟨v,?_⟩
    change U (fderiv ℂ F z v) = _
    rw [hv]
    refine Prod.ext rfl ?_
    funext i
    cases i <;> rfl
  refine ⟨r,s,hs,rs,Ideal.span_le.mpr ?_,h,joint⟩
  rintro _ ⟨i,rfl⟩
  exact mem_vanishingIdeal_iff.mpr fun y hy => by rw [aeval_eq_eval]; exact rv i y hy

end Marked
end
end

section
-- Extra lemmas from PatchLocal.lean after the common coefficient-hull core
section
open Set MvPolynomial
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

lemma stable_polynomial (E : Set (MvPolynomial ι (MvPolynomial Bool L)))
    (τ : ℂ ≃+* ℂ) (fix : ∀ c : L, τ (algebraMap L ℂ c) = algebraMap L ℂ c)
    (et : τ t = t) (ea : τ a = a) (x : ι → ℂ)
    (hx : ∀ P ∈ E, eval₂Hom (pt L t a) x P = 0) :
    ∀ P ∈ E, eval₂Hom (pt L t a) (τ ∘ x) P = 0 := by
  intro P hP
  have h : τ.toRingHom.comp (pt L t a) = pt L t a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,pt,eval₂Hom_C]
      exact fix c
    · intro i
      cases i <;> simp [pt,et,ea]
  have e := map_eval₂Hom (pt L t a) x τ.toRingHom P
  rw [h,hx P hP,map_zero] at e
  exact e.symm

theorem exact_reduced_fibre (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (E : Set (MvPolynomial ι (MvPolynomial Bool L))) (a : ℂ)
    (p : MvPolynomial ι ℂ) :
    let S := {x | ∀ P ∈ E, eval₂Hom (pt L t a) x P = 0}
    (∀ x ∈ S, eval x p = 0) ↔
    ∃ P : MvPolynomial (ι ⊕ Bool) ℂ, (∀ y ∈ hull L t a S, eval y P = 0) ∧
      ∀ x, eval (joint t a x) P = eval x p := by
  intro S
  exact fibre_kernel ha S (stable_polynomial E) p
end Orbit
end
section
open Set MvPolynomial
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

lemma hull_incidence (E : Set (MvPolynomial ι (MvPolynomial Bool L)))
    (S : Set (ι → ℂ)) (hS : ∀ x ∈ S, ∀ P ∈ E, eval₂Hom (pt L t a) x P = 0)
    {x : ι → ℂ} {u b : ℂ} (h : joint u b x ∈ hull L t a S) :
    ∀ P ∈ E, eval₂Hom (pt L u b) x P = 0 := by
  intro P hP
  rw [← over_eval]
  exact h (overBase P) (fun z hz => (over_eval z P).trans (hS z hz P hP))

lemma hull_plane (Q : MvPolynomial Bool L) (hQ : pt L t a Q = 0)
    {S : Set (ι → ℂ)} {x : ι → ℂ} {u b : ℂ} (h : joint u b x ∈ hull L t a S) :
    pt L u b Q = 0 := by
  have e := h (overBase (C Q)) (fun z _ => by rw [over_eval,eval₂Hom_C,hQ])
  rwa [over_eval,eval₂Hom_C] at e

variable {s n : ℕ}
abbrev PairV (s n : ℕ) := Fin (s+1) ⊕ Fin (n+1)
abbrev SegV (s n : ℕ) := Fin 3 × Fin (s+1) × Fin (n+1)

noncomputable def segEncode : MvPolynomial (SegV s n) L →+* MvPolynomial (PairV s n) (MvPolynomial Bool L) :=
  eval₂Hom (C.comp C) (fun i => ![1,C (X true),C (X false)] i.1 * X (Sum.inl i.2.1) * X (Sum.inr i.2.2))

noncomputable def vector (t a : ℂ) (x : PairV s n → ℂ) (i : SegV s n) :=
  ![1,t,a] i.1 * x (Sum.inl i.2.1) * x (Sum.inr i.2.2)

lemma segEncode_eval (x : PairV s n → ℂ) (P : MvPolynomial (SegV s n) L) :
    eval₂Hom (pt L t a) x (segEncode P) = eval₂Hom (algebraMap L ℂ) (vector t a x) P := by
  suffices h : (eval₂Hom (pt L t a) x).comp segEncode = eval₂Hom (algebraMap L ℂ)
      (vector t a x) from DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [segEncode,pt]
  · rintro ⟨i,j,k⟩
    fin_cases i <;> simp [segEncode,pt,vector]

def patchSystem (i : Fin (s+1)) (j : Fin (n+1)) (T : Set (MvPolynomial (SegV s n) L)) :
    Set (MvPolynomial (PairV s n) (MvPolynomial Bool L)) :=
  insert (X (Sum.inl i) - 1) (insert (X (Sum.inr j) - 1) (segEncode '' T))

def onPatch (i : Fin (s+1)) (j : Fin (n+1)) (T : Set (MvPolynomial (SegV s n) L))
    (t a : ℂ) (x : PairV s n → ℂ) : Prop :=
  x (Sum.inl i) = 1 ∧ x (Sum.inr j) = 1 ∧
    ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) (vector t a x) P = 0

lemma onPatch_iff (i : Fin (s+1)) (j : Fin (n+1)) (T : Set (MvPolynomial (SegV s n) L))
    (x : PairV s n → ℂ) :
    onPatch i j T t a x ↔ ∀ P ∈ patchSystem i j T, eval₂Hom (pt L t a) x P = 0 := by
  simp only [onPatch,patchSystem,Set.forall_mem_insert,Set.forall_mem_image,map_sub, map_one,sub_eq_zero,segEncode_eval]
  simp

theorem hull_patch (i : Fin (s+1)) (j : Fin (n+1)) (T : Set (MvPolynomial (SegV s n) L))
    (Q : MvPolynomial Bool L) (hQ : pt L t a Q = 0) :
    let S := {x | onPatch i j T t a x}
    (∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) = algebraMap L ℂ c) → τ t = t → τ a = a →
      ∀ x ∈ S, τ ∘ x ∈ S) ∧
    (∀ u b x, joint u b x ∈ hull L t a S → pt L u b Q = 0 ∧ onPatch i j T u b x) ∧
    (∀ x, joint t a x ∈ hull L t a S ↔ x ∈ S) := by
  intro S
  have hh : ∀ u b x, joint u b x ∈ hull L t a S → pt L u b Q = 0 ∧ onPatch i j T u b x := by
    intro u b x hx
    exact ⟨hull_plane Q hQ hx,(onPatch_iff i j T x).mpr
      (hull_incidence (patchSystem i j T) S (fun y hy => (onPatch_iff i j T y).mp hy) hx)⟩
  refine ⟨?_,hh,fun x => ⟨fun h => (hh t a x h).2,fun hx _ h => h x hx⟩⟩
  intro τ fix et ea x hx
  exact (onPatch_iff i j T _).mpr (stable_polynomial _ τ fix et ea x ((onPatch_iff i j T _).mp hx))
end Orbit
end
section
open Set MvPolynomial Filter Topology PencilArc
namespace Orbit
variable {ι R : Type} [CommRing R] [Finite ι] {t : ℂ}

theorem radical_move (e : R →+* ℂ) (v : R →+* (ℂ → ℂ))
    (σ : ℂ →+* G t) (h : (germ t).comp v = σ.comp e)
    (E : Set (MvPolynomial ι R)) (p : MvPolynomial ι R)
    (hp : ∀ x : ι → ℂ, (∀ r ∈ E, eval₂ e x r = 0) → eval₂ e x p = 0) :
    ∀ᶠ u in 𝓝 t, ∀ x : ι → ℂ, (∀ r ∈ E, eval₂ ((Pi.evalRingHom _ u).comp v) x r = 0) →
      eval₂ ((Pi.evalRingHom _ u).comp v) x p = 0 := by
  classical
  let F := MvPolynomial.map e '' E
  have hrad : MvPolynomial.map e p ∈ (Ideal.span F).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff,zeroLocus_span]
    intro x hx
    change eval x (MvPolynomial.map e p) = 0
    rw [eval_map]
    apply hp
    intro r hr
    rw [← eval_map]
    exact hx _ ⟨r,hr,rfl⟩
  obtain ⟨n,hn⟩ := hrad
  let cond (u : ℂ) (x : ι → ℂ) := ∀ r ∈ E, eval₂ ((Pi.evalRingHom _ u).comp v) x r = 0
  let bad (u : ℂ) (x : ι → ℂ) := cond u x ∧ eval₂ ((Pi.evalRingHom _ u).comp v) x p ≠ 0
  let x (u : ℂ) := Classical.epsilon (bad u)
  let m (u : ℂ) : ℂ := if cond u (x u) then 1 else 0
  let y (i : ι) (u : ℂ) := x u i
  let φ := eval₂Hom σ (fun i => germ t (y i))
  have eq (r : MvPolynomial ι R) : φ (MvPolynomial.map e r) = germ t (eval₂ v y r) := by
    rw [hom_eval₂,h]
    exact eval₂_map e (fun i => germ t (y i)) σ r
  have van : ∀ q ∈ Ideal.span F, germ t m * φ q = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hh =>
      obtain ⟨r,hr,rfl⟩ := hh
      rw [eq,← map_mul,← map_zero (germ t)]
      apply Germ.coe_eq.mpr
      filter_upwards with u
      change m u * eval₂ v y r u = 0
      by_cases hc : cond u (x u)
      · have h' : eval₂ v y r u = 0 := (hom_eval₂ r v (Pi.evalRingHom _ u) y).trans (hc r hr)
        rw [h',mul_zero]
      · simp [m,hc]
    | zero => rw [map_zero,mul_zero]
    | add a b _ _ ha hb => rw [map_add,mul_add,ha,hb,add_zero]
    | smul c a _ ha => rw [smul_eq_mul,map_mul,mul_left_comm,ha,mul_zero]
  have hz := van _ hn
  rw [map_pow,eq,← map_pow,← map_mul,← map_zero (germ t)] at hz
  filter_upwards [Germ.coe_eq.mp hz] with u hu z hc
  by_contra ne
  have hb : bad u (x u) := Classical.epsilon_spec (show ∃ z, bad u z from ⟨z,hc,ne⟩)
  change m u * (eval₂ v y p u)^n = 0 at hu
  have hm : m u = 1 := by simp [m,hb.1]
  rw [hm,one_mul] at hu
  have nz : eval₂ v y p u ≠ 0 := fun he => hb.2 ((hom_eval₂ p v (Pi.evalRingHom _ u) y).symm.trans he)
  exact pow_ne_zero n nz hu
end Orbit
end
section
open Set MvPolynomial Filter Topology PencilArc
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

noncomputable def unpack : MvPolynomial (ι ⊕ Bool) L →+* MvPolynomial ι (MvPolynomial Bool L) :=
  eval₂Hom (C.comp C) (Sum.elim X (fun i => C (X i)))

lemma unpack_eval (x : ι → ℂ) (p : MvPolynomial (ι ⊕ Bool) L) :
    eval₂Hom (pt L t a) x (unpack p) = eval₂Hom (algebraMap L ℂ) (joint t a x) p := by
  suffices h : (eval₂Hom (pt L t a) x).comp unpack = eval₂Hom (algebraMap L ℂ)
      (joint t a x) from DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c; simp [pt,unpack]
  · rintro (i|i) <;> simp [pt,unpack,joint,pair]

theorem sweep [Finite ι] (σ : ℂ →+* G t) (b : ℂ → ℂ)
    (fix : ∀ c : L, σ (algebraMap L ℂ c) = germ t (fun _ => algebraMap L ℂ c))
    (et : σ t = germ t id) (ea : σ a = germ t b)
    (E : Set (MvPolynomial ι (MvPolynomial Bool L))) :
    let S := {x | ∀ p ∈ E, eval₂Hom (pt L t a) x p = 0}
    ∀ᶠ u in 𝓝 t, ∀ x : ι → ℂ,
      (∀ p ∈ E, eval₂Hom (pt L u (b u)) x p = 0) → joint u (b u) x ∈ hull L t a S := by
  intro S
  let v : MvPolynomial Bool L →+* (ℂ → ℂ) := RingHom.pi (fun u => pt L u (b u))
  have hv : (germ t).comp v = σ.comp (pt L t a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,RingHom.comp_apply,pt,eval₂Hom_C,fix]
      congr 1
      ext u
      change pt L u (b u) (C c) = _
      simp [pt]
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,pt]
      cases i <;> simp [et,ea] <;> filter_upwards with u <;> simp [v,pt]
  let P := MvPolynomial.map (algebraMap L ℂ) '' {q : MvPolynomial (ι ⊕ Bool) L |
    ∀ x ∈ S, eval₂Hom (algebraMap L ℂ) (joint t a x) q = 0}
  have ev : ∀ p ∈ P, ∀ᶠ u in 𝓝 t, ∀ x : ι → ℂ,
      (∀ r ∈ E, eval₂Hom (pt L u (b u)) x r = 0) → eval (joint u (b u) x) p = 0 := by
    rintro _ ⟨q,hq,rfl⟩
    have hq' : ∀ x ∈ S, eval₂Hom (pt L t a) x (unpack q) = 0 := fun x hx =>
      (unpack_eval x q).trans (hq x hx)
    filter_upwards [radical_move (pt L t a) v σ hv E (unpack q) hq'] with u hu x hx
    rw [eval_map]
    exact (unpack_eval x q).symm.trans (hu x hx)
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (ι ⊕ Bool) ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  filter_upwards [(eventually_all_finset s).mpr (fun p hp => ev p (sub hp))] with u hu x hx
  have le : Ideal.span P ≤ RingHom.ker (eval (joint u (b u) x)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial (ι ⊕ Bool) ℂ)) at eq
    rw [eq,Ideal.span_le]
    exact fun p hp => hu p hp x hx
  intro q hq
  exact (eval_map _ _ _).symm.trans (le (Ideal.subset_span ⟨q,hq,rfl⟩))
end Orbit
end
section
open Set MvPolynomial Filter Topology PencilArc
namespace Orbit
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem patch_exact (ht : Transcendental L t)
    (i : Fin (s+1)) (j : Fin (n+1)) (T : Set (MvPolynomial (SegV s n) L))
    (Q : MvPolynomial Bool L) (hQ : pt L t a Q = 0)
    {U W : Set ℂ} (hu : U ∈ 𝓝 t) (hw : W ∈ 𝓝 a)
    (uniq : ∀ u ∈ U, ∀ b ∈ W, ∀ c ∈ W,
      pt L u b Q = 0 → pt L u c Q = 0 → b = c) :
    let S := {x | onPatch i j T t a x}
    ∀ᶠ u in 𝓝 t, ∀ d ∈ W, ∀ x, joint u d x ∈ hull L t a S ↔
      pt L u d Q = 0 ∧ onPatch i j T u d x := by
  intro S
  obtain ⟨σ,et,fix,hσ⟩ := section_at ht
  obtain ⟨⟨b,eb,hb⟩,va⟩ := hσ a
  have eq : b t = a := (congrArg (valAt t) eb).trans va
  have near : ∀ᶠ u in 𝓝 t, b u ∈ W := hb.continuousAt.eventually (eq.symm ▸ hw)
  have er : ∀ᶠ u in 𝓝 t, pt L u (b u) Q = 0 := by
    have hh : ∀ i : Bool, germ t (fun u => pair u (b u) i) = σ (pair t a i) := by
      intro k
      cases k
      · exact eb
      · exact et.symm
    filter_upwards [uniform_relations (algebraMap L ℂ) σ fix (pair t a) (fun u => pair u (b u)) hh]
      with u hu'
    exact hu' Q hQ
  have hs := sweep σ b fix et eb.symm (patchSystem i j T)
  filter_upwards [hu,near,er,hs] with u hU hW hz hx d hd x
  refine ⟨(hull_patch i j T Q hQ).2.1 u d x,?_⟩
  rintro ⟨h,hy⟩
  have hdq := uniq u hU d hd _ hW h hz
  subst d
  have e : S = {x | ∀ p ∈ patchSystem i j T, eval₂Hom (pt L t a) x p = 0} :=
    Set.ext (fun y => onPatch_iff i j T y)
  rw [e]
  exact hx x ((onPatch_iff i j T x).mp hy)
end Orbit
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set GraphAtlas MvPolynomial OMA.S_wp_hodge_conjecture SegreGraph
open scoped Topology ContDiff
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]

def pencil : MvPolynomial (D s n) L →+* MvPolynomial (Fin (k+1)) (MvPolynomial Bool L) :=
  eval₂Hom (C.comp C)
    (fun i => ![1,C (X true),C (X false)] i.1 * X (d.symm i.2))

theorem pencil_eval (t b : ℂ) (P : MvPolynomial (D s n) L) (z : V k) :
    eval₂Hom (Orbit.pt L t b) z (pencil d P) =
      eval₂Hom (algebraMap L ℂ) (liftvec d t b z) P := by
  suffices h : (eval₂Hom (Orbit.pt L t b) z).comp (pencil d) =
      eval₂Hom (algebraMap L ℂ) (liftvec d t b z) from DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [pencil,Orbit.pt]
  · rintro ⟨i,v⟩
    fin_cases i <;> simp [pencil,Orbit.pt,liftvec,base]

def equations (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) :=
  insert (X i - 1) (pencil d '' T)

def normalized (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (t b : ℂ) :=
  {z : V k | ∀ P ∈ equations d i T, eval₂Hom (Orbit.pt L t b) z P = 0}

theorem normalized_iff (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (t b : ℂ) (z : V k) :
    z ∈ normalized d i T t b ↔ z i = 1 ∧ liftvec d t b z ∈ zeros T := by
  constructor
  · intro h
    refine ⟨?_,fun P hP => ?_⟩
    · simpa [sub_eq_zero] using h _ (mem_insert _ _)
    · rw [← pencil_eval]
      exact h _ (Or.inr ⟨P,hP,rfl⟩)
  · rintro ⟨e,h⟩ P (rfl|⟨P,hP,rfl⟩)
    · simp [e]
    · rw [pencil_eval]
      exact h P hP

theorem normalized_eq (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (t b : ℂ)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w) :
    normalized d i T t b = slice i (pair d '' family (zeros T) t b) := by
  ext z
  rw [normalized_iff]
  constructor
  · rintro ⟨hi,h⟩
    have nz : z ≠ 0 := by rintro rfl; simp at hi
    obtain ⟨r,v,w,e⟩ := pure _ h
    obtain ⟨v',w',nv,nw,eq⟩ := lift_factor d nz e
    rw [eq,lift_tens] at h
    exact ⟨hi,_,⟨v',w',nv,nw,rfl,h⟩,by rw [eq,proj_tens]; rfl⟩
  · intro hs
    refine ⟨hs.1,?_⟩
    obtain ⟨_,⟨v,w,nv,nw,rfl,h⟩,eq⟩ := hs.2
    obtain ⟨c,_,ec⟩ := proportional (slice_nz hs) (ne_tens d nv nw)
      (eq.symm.trans (proj_tens d v w).symm)
    intro P hP
    obtain ⟨r,hr⟩ := hom P hP
    rw [← lift_eval,ec,eval_smul (hr.aeval (subvec d t b) (n:=1)
      (fun _ => (isHomogeneous_X _ _).C_mul _)),lift_eval,lift_tens,h P hP,mul_zero]

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]

/-- The normalized affine chart of the actual moving graph, with the two
base coordinates stored at inr true (parameter) and inr false (simple root). -/
def moving (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L) :
    Set (Marked.D (Fin (k+1))) :=
  {y | Orbit.pt L (y (.inr true)) (y (.inr false)) Q = 0 ∧
    (y ∘ Sum.inl) ∈ slice i (pair d '' family (zeros T) (y (.inr true)) (y (.inr false)))}

def ChartRank (j : ℕ) (S : Set (Marked.D (Fin (k+1)))) (x : Marked.D (Fin (k+1))) : Prop :=
  ∃ r : Option (Option (Fin (k-j))) → MvPolynomial (Fin (k+1) ⊕ Bool) ℂ,
    (∀ᶠ y in 𝓝 x, y ∈ S ↔ ChartIdeal.system r y = 0) ∧
    Function.Surjective (fderiv ℂ (fun y : Marked.D (Fin (k+1)) =>
      (y (.inr true), ChartIdeal.system r y)) x)

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph GraphAtlas Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]
abbrev Ambient (k : ℕ) := ℂ × ℂ × HSpace k
abbrev Ax (k : ℕ) := Marked.D (Fin (k+1))
def inside (i : Fin (k+1)) (p : Ambient k) : ℂ × Ax k :=
  (p.1,Marked.join (coord i p.2.2,p.2.1,p.1))
def outside (v : Ax k) : ℂ × HSpace k := (v (.inr false),projPt (v ∘ Sum.inl))

def space (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L) : Set (Ambient k) :=
  {p | Orbit.pt L p.1 p.2.1 Q = 0 ∧ p.2.2 ∈ pair d '' family (zeros T) p.1 p.2.1}

lemma c_inside (i : Fin (k+1)) (p : Ambient k) (hp : p.2.2 (i,i) ≠ 0) :
    ContDiffAt ℝ ω (inside i) p := by
  have a := (coord_analytic hp).comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have cj : ContDiff ℝ ω (Marked.join (ι:=Fin (k+1))) :=
    ((Marked.join (ι:=Fin (k+1))).restrictScalars ℝ).contDiff
  have h := cj.contDiffAt.comp p
    (a.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk contDiffAt_fst))
  exact contDiffAt_fst.prodMk h

lemma c_outside (v : Ax k) (h : v ∘ Sum.inl ≠ 0) : ContDiffAt ℝ ω outside v := by
  have a : ContDiffAt ℝ ω (fun y : Ax k => y ∘ Sum.inl) v :=
    contDiffAt_pi.mpr fun i => (contDiff_apply ℝ ℂ (Sum.inl i)).contDiffAt
  have h1 := (Resolve.projector_analytic (n:=k) (z:=v ∘ Sum.inl) h).comp v a
  exact (contDiff_apply ℝ ℂ (Sum.inr false)).contDiffAt.prodMk h1

variable (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L)
lemma inside_mem (i : Fin (k+1)) (p : Ambient k) (hp : p.2.2 (i,i) ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (mem : p ∈ space d T Q) :
    (inside i p).2 ∈ moving d i T Q ∧ outside (inside i p).2 = p.2 := by
  obtain ⟨h,e⟩ := normal (segre_algebraic d T _ _ hom pure) mem.2 hp
  exact ⟨⟨mem.1,h⟩,Prod.ext rfl e⟩
end MarkedComplex
end
end

section
noncomputable section
namespace ChartIdeal
open MvPolynomial Set Filter Topology Module
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem retract (i : ι) (r : κ → A ι) (S : Set (V ι)) (x : V ι) (hx : x ∈ S)
    (loc : ∀ᶠ y in 𝓝 x, y ∈ S ↔ system r y = 0)
    (sur : Function.Surjective (fderiv ℂ (fun y : V ι => (y i,system r y)) x)) :
    ∃ R : ℂ × V ι → V ι, ContDiffAt ℂ ω R (x i,x) ∧
      ∀ᶠ p in 𝓝 (x i,x), R p ∈ S ∧ R p i = p.1 ∧
        (p.2 ∈ S → p.2 i = p.1 → R p = p.2) := by
  let F := fun y : V ι => (y i,system r y)
  have c : ContDiffAt ℂ ω F x := (contDiff_apply ℂ ℂ i).contDiffAt.prodMk
    (contDiff_pi.mpr fun j => poly_diff (r j)).contDiffAt
  have dim := LinearMap.finrank_le_finrank_of_surjective (show Function.Surjective (fderiv ℂ F x).toLinearMap from sur)
  rw [show finrank ℂ (V ι) = Fintype.card ι by simp [V]] at dim
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le dim
  obtain ⟨e,L,eq⟩ := Chow.complete_coordinates (fderiv ℂ F x) sur d hd
  let P : V ι →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)
  let H := fun y => (F y,P y)
  have same : (fderiv ℂ F x).prod P = L.toContinuousLinearMap := by
    ext1 y
    exact (eq y).symm
  have dH : HasFDerivAt H L.toContinuousLinearMap x := by
    rw [← same]
    exact (c.differentiableAt (by simp)).hasFDerivAt.prodMk P.hasFDerivAt
  have cH : ContDiffAt ℂ ω H x := c.prodMk P.contDiff.contDiffAt
  have nz : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := cH.localInverse dH nz
  have cg : ContDiffAt ℂ ω G (H x) := cH.to_localInverse dH nz
  have ds := cH.hasStrictFDerivAt' dH nz
  have left : ∀ᶠ y in 𝓝 x, G (H y) = y := ds.eventually_left_inverse
  have right : ∀ᶠ a in 𝓝 (H x), H (G a) = a := ds.eventually_right_inverse
  have tr : Tendsto G (𝓝 (H x)) (𝓝 x) := ds.localInverse_tendsto
  let f := fun p : ℂ × V ι => ((p.1,(0 : V κ)),P p.2)
  have cf : ContDiffAt ℂ ω f (x i,x) := by unfold f; fun_prop
  have fx : f (x i,x) = H x := by simp only [f,H,F,loc.self_of_nhds.mp hx]
  have tf : Tendsto f (𝓝 (x i,x)) (𝓝 (H x)) := by rw [← fx]; exact cf.continuousAt.tendsto
  refine ⟨G ∘ f,(show ContDiffAt ℂ ω G (f (x i,x)) by rw [fx]; exact cg).comp _ cf,?_⟩
  have snd : Tendsto Prod.snd (𝓝 (x i,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [tf.eventually right, (tr.comp tf).eventually loc, snd.eventually left,
      snd.eventually loc] with p hp hy hl he
  refine ⟨hy.mpr (congrArg (fun z => z.1.2) hp), congrArg (fun z => z.1.1) hp,?_⟩
  intro h1 h2
  have hf : f p = H p.2 := by simp only [f,H,F,he.mp h1,h2]
  exact (congrArg G hf).trans hl

end ChartIdeal
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph GraphAtlas Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]
variable (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L)

theorem local_motion (i : Fin (k+1)) (p : Ambient k) (hp : p.2.2 (i,i) ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (mem : p ∈ space d T Q)
    (rk : ChartRank j (moving d i T Q) (inside i p).2) :
    ∃ U ∈ 𝓝 p, ∃ R : Ambient k → ℂ × HSpace k, ContDiffOn ℝ ∞ R U ∧
      ∀ v ∈ U, (v.1,R v) ∈ space d T Q ∧ (v ∈ space d T Q → R v = v.2) := by
  obtain ⟨r,loc,sur⟩ := rk
  obtain ⟨im,ext⟩ := inside_mem d T Q i p hp hom pure mem
  obtain ⟨R,cR,good⟩ := ChartIdeal.retract _ _ _ _ im loc sur
  have ci := c_inside i p hp
  change ContDiffAt ℂ ω R (inside i p) at cR
  change ∀ᶠ w in 𝓝 (inside i p), _ at good
  have eq : R (inside i p) = (inside i p).2 := good.self_of_nhds.2.2 im rfl
  have co : ContDiffAt ℝ ω outside (R (inside i p)) := by
    rw [eq]
    exact c_outside _ (slice_nz im.2)
  let f := outside ∘ R ∘ inside i
  have cf : ContDiffAt ℝ ω f p := co.comp p ((cR.restrict_scalars ℝ).comp p ci)
  have ne : ∀ᶠ v in 𝓝 p, v.2.2 (i,i) ≠ 0 :=
    ((continuous_apply (i,i)).comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_ne hp
  have h : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ω f v ∧ (v.1,f v) ∈ space d T Q ∧
      (v ∈ space d T Q → f v = v.2) := by
    filter_upwards [cf.eventually (by simp),ci.continuousAt.tendsto.eventually good,ne]
      with v cv hv hne
    let y := R (inside i v)
    have h1 : y (.inr true) = v.1 := hv.2.1
    have h2 : (y (.inr true),outside y) ∈ space d T Q := ⟨hv.1.1,hv.1.2.2⟩
    rw [h1] at h2
    refine ⟨cv,h2,?_⟩
    intro hvv
    obtain ⟨h3,h4⟩ := inside_mem d T Q i v hne hom pure hvv
    exact (congrArg outside (hv.2.2 h3 rfl)).trans h4
  exact ⟨_,h,f,fun v hv => (hv.1.of_le (by simp)).contDiffWithinAt,fun _ hv => hv.2⟩

end MarkedComplex
end
end

section
namespace FamilyMotion

open Filter Topology Set
open scoped ContDiff Manifold

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Only the central inclusion and individual chart maps need smooth extension.
The target here is the ambient vector space, so the constraints are convex. -/
lemma ambient_extension {Z : Set E} (closed : IsClosed Z) {i : E → V}
    (loc : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, ∃ g : E → V, ContDiffOn ℝ ∞ g U ∧ EqOn g i (U ∩ Z)) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ EqOn g i Z := by
  classical
  let A := fun x => if x ∈ Z then ({i x} : Set V) else univ
  have cv : ∀ x, Convex ℝ (A x) := by
    intro x
    dsimp [A]
    split
    · exact convex_singleton _
    · exact convex_univ
  have aux : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ g : E → V, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ A y := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨U,hU,g,sg,eg⟩ := loc x hx
      refine ⟨U,hU,g,sg,fun y hy => ?_⟩
      by_cases hz : y ∈ Z
      · simpa [A,hz] using eg (show y ∈ U ∩ Z from ⟨hy,hz⟩)
      · simp [A,hz]
    · refine ⟨Zᶜ,closed.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,fun y hy => ?_⟩
      simp [A,show y ∉ Z from hy]
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) (n := ⊤) cv
    (fun x => by
      obtain ⟨U,hU,g,sg,hg⟩ := aux x
      exact ⟨U,hU,g,contMDiffOn_iff_contDiffOn.mpr sg,hg⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff, fun x hx => by simpa [A,hx] using hg x⟩

omit [FiniteDimensional ℝ V] in
lemma extend_germ {x : E} {f : E → V} {U : Set E} (hU : U ∈ 𝓝 x) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨W,subW,opW,hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opW.mem_nhds hxW)
  have closed : IsClosed (Metric.closedBall x r) := Metric.isClosed_closedBall
  obtain ⟨g,sg,eg⟩ := ambient_extension (i := f) closed
    (fun _ hx => ⟨W, opW.mem_nhds (sub hx), f,hf.mono subW,fun _ _ => rfl⟩)
  exact ⟨g,sg,mem_of_superset (Metric.closedBall_mem_nhds x hr) (fun _ hw => eg hw)⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma uniform_near {Z : Set E} (compact : IsCompact Z) {t : ℂ} {P : ℂ × E → Prop}
    (loc : ∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → P w) :
    ∀ᶠ u in 𝓝 t, ∀ z ∈ Z, P (u,z) := by
  let A := {w : ℂ × E | w.2 ∈ Z → P w}
  have sub : {t} ×ˢ Z ⊆ interior A := by
    rintro ⟨u,z⟩ ⟨h,hz⟩
    obtain rfl : u = t := h
    exact mem_interior_iff_mem_nhds.mpr (loc z hz)
  obtain ⟨U,W,oU,_,ht,hZ,h⟩ := generalized_tube_lemma isCompact_singleton compact isOpen_interior sub
  filter_upwards [oU.mem_nhds (ht (mem_singleton t))] with u hu
  exact fun z hz => (show (u,z) ∈ A from interior_subset (h ⟨hu,hZ hz⟩)) hz

omit [FiniteDimensional ℝ V] in
/-- Advance the base coordinate to its desired value near one source
point. Subtracting the old retraction value makes the move identically
zero outside the bump, where neither chart law need hold. -/
lemma step {Z : Set E} {t : ℂ} {i : E → V} (si : ContDiff ℝ ∞ i)
    {A : Set (ℂ × V)} {a : E}
    {R : ℂ × V → V} (sR : ContDiff ℝ ∞ R)
    (law : ∀ᶠ v in 𝓝 (t,i a), (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2)) :
    ∃ W ∈ 𝓝[Z] a, ∀ (q : ℂ × E → ℂ) (T : ℂ × E → V),
      ContDiff ℝ ∞ q → ContDiff ℝ ∞ T →
      (∀ z ∈ Z, q (t,z) = t ∧ T (t,z) = i z) →
      (∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → (q w,T w) ∈ A) →
      ∃ (p : ℂ × E → ℂ) (S : ℂ × E → V),
        ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ S ∧
        (∀ z ∈ Z, p (t,z) = t ∧ S (t,z) = i z) ∧
        (∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → (p w,S w) ∈ A) ∧
        ∀ w, w.2 ∈ W ∨ q w = w.1 → p w = w.1 := by
  have h : ∀ᶠ z in 𝓝 a, ∀ᶠ v in 𝓝 (t,i z), (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2) :=
    ((continuous_const.prodMk si.continuous).tendsto a).eventually law.eventually_nhds
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨Metric.closedBall a b.rIn,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds a b.rIn_pos), ?_⟩
  intro q T sq sT center near
  let p := fun w : ℂ × E => q w + b w.2 • (w.1 - q w)
  let S := fun w : ℂ × E => T w + (R (p w,T w) - R (q w,T w))
  have sb : ContDiff ℝ ∞ (fun w : ℂ × E => b w.2) :=
    (b.contDiff (n := ⊤)).comp contDiff_snd
  have sp : ContDiff ℝ ∞ p := sq.add (sb.smul (contDiff_fst.sub sq))
  have sS : ContDiff ℝ ∞ S :=
    sT.add ((sR.comp (sp.prodMk sT)).sub (sR.comp (sq.prodMk sT)))
  have pc : ∀ z ∈ Z, p (t,z) = t := fun z hz => by simp [p,(center z hz).1]
  refine ⟨p,S,sp,sS,fun z hz => ⟨pc z hz,by simp [S,pc z hz,(center z hz).1,(center z hz).2]⟩,
    ?_,?_⟩
  · intro z hz
    by_cases hin : z ∈ Metric.closedBall a r
    · have aux : ∀ᶠ v in 𝓝 (t,i z), (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2) := sub hin
      have tend : Tendsto (fun w => (p w,T w)) (𝓝 (t,z)) (𝓝 (t,i z)) := by
        simpa only [pc z hz,(center z hz).2] using (sp.prodMk sT).continuous.tendsto (t,z)
      have old : Tendsto (fun w => (q w,T w)) (𝓝 (t,z)) (𝓝 (t,i z)) := by
        simpa only [(center z hz).1,(center z hz).2] using (sq.prodMk sT).continuous.tendsto (t,z)
      filter_upwards [near z hz,tend.eventually aux,old.eventually aux] with w hw hn ho hwZ
      have eq : R (q w,T w) = T w := ho.2 (hw hwZ)
      simpa only [S,eq,add_sub_cancel] using hn.1
    · have off : ∀ᶠ w : ℂ × E in 𝓝 (t,z), w.2 ∉ Metric.closedBall a r :=
        (continuous_snd.tendsto (t,z)).eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hin)
      filter_upwards [near z hz,off] with w hw hno hwZ
      have zero : b w.2 = 0 := b.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr hno)).le
      simpa [S,p,zero] using hw hwZ
  · intro w hw
    rcases hw with hw|hw
    · simp [p,b.one_of_mem_closedBall hw]
    · simp [p,hw]

/-- Compact transport uses only ambient local retractions onto the
fibres. The first coordinate of the retraction is prescribed. The
remaining coordinates need not be injective on the transported slice. -/
lemma transport {Z : Set E} (compact : IsCompact Z) {t : ℂ} {A : Set (ℂ × V)} {i : E → V}
    (ini : ∀ z ∈ Z, (t,i z) ∈ A)
    (loc : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, ∃ g : E → V, ContDiffOn ℝ ∞ g U ∧ EqOn g i (U ∩ Z))
    (ret : ∀ z ∈ Z, ∃ U ∈ 𝓝 (t,i z), ∃ R : ℂ × V → V, ContDiffOn ℝ ∞ R U ∧
      ∀ v ∈ U, (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2)) :
    ∃ T : ℂ × E → V, ContDiff ℝ ∞ T ∧
      (∀ z ∈ Z, T (t,z) = i z) ∧ ∀ᶠ u in 𝓝 t, ∀ z ∈ Z, (u,T (u,z)) ∈ A := by
  obtain ⟨g,sg,eg⟩ := ambient_extension compact.isClosed loc
  let good := fun (q : ℂ × E → ℂ) (T : ℂ × E → V) =>
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ T ∧
      (∀ z ∈ Z, q (t,z) = t ∧ T (t,z) = g z) ∧
      (∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → (q w,T w) ∈ A)
  let advance := fun W : Set E => ∀ q T, good q T →
    ∃ p S, good p S ∧ ∀ w : ℂ × E, w.2 ∈ W ∨ q w = w.1 → p w = w.1
  have total : advance Z := by
    refine compact.induction_on (p := advance) ?_ ?_ ?_ ?_
    · exact fun q T h => ⟨q,T,h,fun _ hw => hw.resolve_left (notMem_empty _)⟩
    · intro U W sub hw q T h
      obtain ⟨p,S,hp,eq⟩ := hw q T h
      exact ⟨p,S,hp,fun w h => eq w (h.imp_left (fun hm => sub hm))⟩
    · intro U W hu hw q T h
      obtain ⟨p,S,hp,eq⟩ := hu q T h
      obtain ⟨r,D,hr,eq'⟩ := hw p S hp
      refine ⟨r,D,hr,fun w hh => eq' w ?_⟩
      rcases hh with (hU|hW)|he
      · exact .inr (eq w (.inl hU))
      · exact .inl hW
      · exact .inr (eq w (.inr he))
    · intro a ha
      obtain ⟨U,hU,R,sR,law⟩ := ret a ha
      obtain ⟨f,sf,ef⟩ := extend_germ hU sR
      have h : ∀ᶠ v in 𝓝 (t,g a), (v.1,f v) ∈ A ∧ (v ∈ A → f v = v.2) := by
        rw [eg ha]
        filter_upwards [hU,ef] with v hv he
        rw [he]
        exact law v hv
      obtain ⟨W,hW,go⟩ := step (Z := Z) sg sf h
      refine ⟨W,hW,fun q T hq => ?_⟩
      obtain ⟨p,S,hp,hs,hc,hn,eq⟩ := go q T hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
      exact ⟨p,S,⟨hp,hs,hc,hn⟩,eq⟩
  have start : good (fun _ => t) (fun w => g w.2) := by
    refine ⟨contDiff_const, sg.comp contDiff_snd, fun _ _ => ⟨rfl,rfl⟩, fun z _ => ?_⟩
    exact Eventually.of_forall fun w hw => by simpa only [eg hw] using ini w.2 hw
  obtain ⟨p,T,valid,eq⟩ := total _ _ start
  refine ⟨T,valid.2.1,fun z hz => ((valid.2.2.1 z hz).2).trans (eg hz), ?_⟩
  filter_upwards [uniform_near compact (P := fun w => (p w,T w) ∈ A) valid.2.2.2] with u hu z hz
  have e := hu z hz
  rw [eq (u,z) (.inl hz)] at e
  exact e
end FamilyMotion
end

section
noncomputable section
namespace MarkedComplex
open Filter Set MvPolynomial
open scoped Topology ContDiff
variable {a t : ℂ}
theorem plane_unique {q : ℂ × ℂ → ℂ} (cq : ContDiffAt ℂ ω q (a,t))
    (dq : deriv (fun b => q (b,t)) a ≠ 0) :
    ∃ U ∈ 𝓝 t, ∃ W ∈ 𝓝 a, ∀ u ∈ U, ∀ b ∈ W, ∀ c ∈ W,
      q (b,u) = 0 → q (c,u) = 0 → b = c := by
  let D := fderiv ℂ q (a,t)
  have hd : HasFDerivAt q D (a,t) := (cq.differentiableAt (by simp)).hasFDerivAt
  have nd : D (1,0) ≠ 0 := by
    have c : HasDerivAt (fun z => (z,t)) (1,(0:ℂ)) a :=
      (hasDerivAt_id' a).prodMk (hasDerivAt_const a t)
    exact (hd.comp_hasDerivAt a c).deriv ▸ dq
  let L := D.prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have inj : Function.Injective L := by
    suffices h : ∀ x, L x = 0 → x = 0 by
      intro x y e
      exact sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
    rintro ⟨b,u⟩ e
    have eq : u = 0 := congrArg Prod.snd e
    subst u
    have db : D (b,0) = 0 := congrArg Prod.fst e
    rw [show ((b,0):ℂ × ℂ) = b • ((1,0):ℂ × ℂ) by simp, map_smul,smul_eq_mul] at db
    rw [(mul_eq_zero.mp db).resolve_right nd]
    rfl
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=L.toLinearMap) rfl).mp inj
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  let f := fun x => (q x,x.2)
  have df : HasFDerivAt f e.toContinuousLinearMap (a,t) :=
    hd.prodMk (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  have sf : ContDiffAt ℂ ω f (a,t) := cq.prodMk contDiffAt_snd
  have st := sf.hasStrictFDerivAt' df (by simp)
  let g := st.localInverse f _ _
  have left : ∀ᶠ x in 𝓝 (a,t), g (f x) = x := st.eventually_left_inverse
  obtain ⟨W,hw,U,hu,sub⟩ := mem_nhds_prod_iff.mp left
  refine ⟨U,hu,W,hw,?_⟩
  intro u iu b ib c ic hb hc
  have eb : g (q (b,u),u) = (b,u) := sub (show (b,u) ∈ W ×ˢ U from ⟨ib,iu⟩)
  have ec : g (q (c,u),u) = (c,u) := sub (show (c,u) ∈ W ×ˢ U from ⟨ic,iu⟩)
  rw [hb] at eb
  rw [hc] at ec
  exact congrArg Prod.fst (eb.symm.trans ec)

variable {L : Type} [CommRing L] [Algebra L ℂ]
def plane (Q : MvPolynomial Bool L) (x : ℂ × ℂ) := Orbit.pt L x.2 x.1 Q

theorem plane_smooth (Q : MvPolynomial Bool L) : ContDiff ℂ ω (plane Q) := by
  have h : ContDiff ℂ ω (fun x : ℂ × ℂ => Orbit.pair x.2 x.1) := by
    apply contDiff_pi.mpr
    intro i
    cases i
    · exact contDiff_fst
    · exact contDiff_snd
  have eq : plane Q = (fun v => eval v (MvPolynomial.map (algebraMap L ℂ) Q)) ∘
      (fun x : ℂ × ℂ => Orbit.pair x.2 x.1) := by
    funext x
    simp only [Function.comp_apply,eval_map]
    rfl
  rw [eq]
  exact (polynomial_complex _).comp h

def planeEq (ι : Type) (Q : MvPolynomial Bool L) : MvPolynomial (ι ⊕ Bool) ℂ :=
  rename Sum.inr (MvPolynomial.map (algebraMap L ℂ) Q)

theorem plane_eval {ι : Type} (Q : MvPolynomial Bool L) (y : (ι ⊕ Bool) → ℂ) :
    eval y (planeEq ι Q) = plane Q (y (.inr false),y (.inr true)) := by
  rw [planeEq,eval_rename,eval_map]
  have h : y ∘ Sum.inr = Orbit.pair (y (.inr true)) (y (.inr false)) := by
    funext i; cases i <;> rfl
  rw [h]
  rfl

theorem plane_vanish {ι : Type} {Q : MvPolynomial Bool L}
    (hq : Orbit.pt L t a Q = 0) {S : Set (ι → ℂ)}
    (y : ι ⊕ Bool → ℂ) (hy : y ∈ Orbit.hull L t a S) :
    plane Q (y (.inr false),y (.inr true)) = 0 := by
  have eq : y = Orbit.joint (y (.inr true)) (y (.inr false)) (y ∘ Sum.inl) := by
    funext i; rcases i with i|(_|_) <;> rfl
  exact Orbit.hull_plane Q hq (eq ▸ hy)

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph GraphAtlas Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]
variable (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L)

variable {Z : Set (HSpace s)} {G : HSpace s → HSpace n} {a t : ℂ}
theorem graph_motion (sm : SmoothProj s j Z) (lift : lifted Z G j)
    (cg : ContDiff ℝ ∞ G)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (root : Orbit.pt L t a Q = 0)
    (cent : graph d Z G ⊆ pair d '' family (zeros T) t a)
    (rank : ∀ i z, z ∈ slice i (graph d Z G) →
      ChartRank j (moving d i T Q) (Orbit.joint t a z)) :
    ∃ S : ℂ × HSpace s → ℂ × HSpace k, ContDiff ℝ ∞ S ∧
      (∀ x ∈ Z, S (t,x) = (a,enc d x (G x))) ∧
      ∀ᶠ u in 𝓝 t, ∀ x ∈ Z, (u,S (u,x)) ∈ space d T Q := by
  let I := fun x => (a,enc d x (G x))
  have cI : ContDiff ℝ ∞ I :=
    contDiff_const.prodMk (((enc_diff d).of_le (by simp)).comp (contDiff_id.prodMk cg))
  have ini (x) (hx : x ∈ Z) : (t,I x) ∈ space d T Q :=
    ⟨root,cent ⟨x,hx,rfl⟩⟩
  refine FamilyMotion.transport (projective_compact sm.1) ini
    (fun x _ => ⟨univ,univ_mem,I,cI.contDiffOn,fun _ _ => rfl⟩) ?_
  intro x hx
  obtain ⟨v,w,nv,nw,ev,ew⟩ := image_reps sm lift hx
  have e : projPt (tens d v w) = enc d x (G x) := by rw [proj_tens,ev,ew]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (ne_tens d nv nw)
  have hp : (I x).2 (i,i) ≠ 0 := by
    change enc d x (G x) (i,i) ≠ 0
    rw [← e]
    exact diagonal hi
  apply local_motion d T Q i (t,I x) hp hom pure (ini x hx) (j := j)
  have pt : projPt (coord i (I x).2) = (I x).2 :=
    (normal (segre_algebraic d T t a hom pure) (ini x hx).2 hp).2
  have h : coord i (I x).2 ∈ slice i (graph d Z G) :=
    ⟨div_self hp,pt.symm ▸ (show (I x).2 ∈ graph d Z G from ⟨x,hx,rfl⟩)⟩
  change ChartRank j _ (Marked.join (coord i (I x).2,a,t))
  rw [Marked.join_eq]
  exact rank _ _ h

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s n : ℕ} {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t a : ℂ}
  {T : Set (MvPolynomial (D s n) L)}
  {Z : Set (HSpace s)} {G : HSpace s → HSpace n}

theorem raw_apply (τ : ℂ ≃+* ℂ) (v : V s) (w : V n) :
    τ ∘ raw (base t a) v w = raw (base (τ t) (τ a)) (τ ∘ v) (τ ∘ w) := by
  funext i
  rcases i with ⟨i,r⟩
  fin_cases i <;> simp [raw,base]

theorem transported_image
    (eq : ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
      (raw (base t a) z w ∈ zeros T ↔ projPt z ∈ Z ∧ projPt w = G (projPt z)))
    (τ : ℂ ≃+* ℂ) (fix : ∀ c : L, τ c = c.val)
    (v : V s) (w : V n) (nv : v ≠ 0) (nw : w ≠ 0)
    (h : raw (base (τ t) (τ a)) v w ∈ zeros T) :
    ∃ w₀ : V n, w₀ ≠ 0 ∧ projPt w₀ ∈ G '' Z ∧ projPt w = projPt (τ ∘ w₀) := by
  have back {m : ℕ} (z : V m) : τ ∘ (τ.symm ∘ z) = z :=
    funext fun _ => τ.apply_symm_apply _
  have nz {m : ℕ} {z : V m} (ne : z ≠ 0) : τ.symm ∘ z ≠ 0 := by
    intro e
    have b := back z
    rw [e] at b
    exact ne (b.symm.trans (funext fun _ => map_zero τ))
  have g : raw (base t a) (τ.symm ∘ v) (τ.symm ∘ w) ∈ zeros T := by
    let y := raw (base t a) (τ.symm ∘ v) (τ.symm ∘ w)
    have im : τ ∘ y = raw (base (τ t) (τ a)) v w := by
      unfold y
      rw [raw_apply,back,back]
    intro P hP
    have e := map_eval₂Hom (algebraMap L ℂ) y τ.toRingHom P
    have baseeq : τ.toRingHom.comp (algebraMap L ℂ) = algebraMap L ℂ := RingHom.ext fix
    rw [baseeq] at e
    apply τ.injective
    rw [map_zero]
    exact e.trans ((congrArg (fun x => eval₂Hom (algebraMap L ℂ) x P) im).trans (h P hP))
  obtain ⟨hZ,hG⟩ := (eq _ (nz nv) _ (nz nw)).mp g
  exact ⟨_,nz nw,⟨_,hZ,hG.symm⟩,congrArg projPt (back w).symm⟩

end MarkedComplex
end
end

section
section
open Set MvPolynomial
namespace Orbit
abbrev Cube (s n : ℕ) := Fin 3 × Fin (s+1) × Fin (n+1)
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
noncomputable def segre (u b : ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (i : Cube s n) : ℂ := ![1,u,b] i.1 * z i.2.1 * w i.2.2

namespace Dehom
variable {D : Type} {a : D}
def Frac (L : Type) [CommRing L] [Algebra L ℂ] (a : D) (f : (D → ℂ) → ℂ) : Prop :=
  ∃ d : ℕ, ∃ Q : MvPolynomial D L, Q.IsHomogeneous d ∧
    ∀ x : D → ℂ, x a ≠ 0 → eval₂Hom (algebraMap L ℂ) x Q = (x a)^d * f x
variable {f g : (D → ℂ) → ℂ}

lemma Frac.add (h : Frac L a f) (k : Frac L a g) : Frac L a (fun x => f x + g x) := by
  obtain ⟨d,P,hP,eP⟩ := h
  obtain ⟨e,Q,hQ,eQ⟩ := k
  refine ⟨d+e,P*X a^e + X a^d*Q, (hP.mul (isHomogeneous_X_pow _ _)).add
    ((isHomogeneous_X_pow _ _).mul hQ),?_⟩
  intro x hx
  simp only [map_add,map_mul,map_pow,eP x hx,eQ x hx,pow_add]
  simp
  ring

lemma Frac.mul (h : Frac L a f) (k : Frac L a g) : Frac L a (fun x => f x * g x) := by
  obtain ⟨d,P,hP,eP⟩ := h
  obtain ⟨e,Q,hQ,eQ⟩ := k
  refine ⟨d+e,P*Q,hP.mul hQ,?_⟩
  intro x hx
  rw [map_mul,eP x hx,eQ x hx,pow_add]
  ring

lemma constant (a : D) (c : L) : Frac L a (fun _ => algebraMap L ℂ c) := by
  refine ⟨0,C c,isHomogeneous_C _ _,?_⟩
  intro x hx
  simp

lemma ratio (L : Type) [CommRing L] [Algebra L ℂ] (a b : D) :
    Frac L a (fun x => x b / x a) := by
  refine ⟨1,X b,isHomogeneous_X _ _,?_⟩
  intro x hx
  simp
  field_simp

lemma lift {ι R : Type} [CommRing R]
    (k : (D → ℂ) → R →+* ℂ) (v : (D → ℂ) → ι → ℂ)
    (hk : ∀ c, Frac L a (fun x => k x c)) (hv : ∀ j, Frac L a (fun x => v x j))
    (P : MvPolynomial ι R) : Frac L a (fun x => eval₂Hom (k x) (v x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hk c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hv i)

lemma test (h : Frac L a f) :
    ∃ Q : MvPolynomial D L, (∃ d, Q.IsHomogeneous d) ∧
      ∀ x : D → ℂ, eval₂Hom (algebraMap L ℂ) x Q = 0 ↔ (x a ≠ 0 → f x = 0) := by
  obtain ⟨d,P,hP,eP⟩ := h
  refine ⟨X a * P,⟨1+d,(isHomogeneous_X _ _).mul hP⟩,?_⟩
  intro x
  by_cases ha : x a = 0
  · simp [ha]
  rw [map_mul,eP x ha]
  simp [ha]

end Dehom
end Orbit
open Set MvPolynomial
namespace Orbit.Dehom
variable {s n : ℕ} {R : Type} [CommRing R]

lemma scales (k : R →+* ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) R) :
    ∃ Q : MvPolynomial Bool ℂ, ∀ x : Bool → ℂ,
      eval x Q = eval₂Hom k (Sum.elim (x true • z) (x false • w)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C (k c),fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun x => by rw [map_add,map_add,ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    cases i with
    | inl j =>
      exact ⟨a * (X true * C (z j)),fun x => by simp [ha, Pi.smul_apply]⟩
    | inr j =>
      exact ⟨a * (X false * C (w j)),fun x => by simp [ha, Pi.smul_apply]⟩

lemma grid (k : R →+* ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) R)
    (h : ∀ c d : ℕ, eval₂Hom k (Sum.elim (((c:ℂ)+1) • z) (((d:ℂ)+1) • w)) P = 0)
    (u b : ℂ) : eval₂Hom k (Sum.elim (u • z) (b • w)) P = 0 := by
  obtain ⟨Q,e⟩ := scales k z w P
  let A := Set.range (fun i : ℕ => (i : ℂ) + 1)
  have inf : A.Infinite := Set.infinite_range_of_injective fun i j h =>
    Nat.cast_injective (R := ℂ) (add_right_cancel h)
  have van : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => A) (fun _ => inf)
    intro x hx
    obtain ⟨c,hc⟩ := hx true (mem_univ _)
    obtain ⟨d,hd⟩ := hx false (mem_univ _)
    rw [e,map_zero,← hc,← hd]
    exact h c d
  have he := e (fun i => if i then u else b)
  rw [van,map_zero] at he
  exact he.symm
end Orbit.Dehom
open Set MvPolynomial
namespace Orbit.Dehom
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
noncomputable def nums (i : Fin (s+1)) (j : Fin (n+1))
    (c d : ℕ) (x : Cube s n → ℂ) : Fin (s+1) ⊕ Fin (n+1) → ℂ :=
  Sum.elim (fun l => ((c:ℂ)+1) * (x (0,l,j) / x (0,i,j)))
    (fun l => ((d:ℂ)+1) * (x (0,i,l) / x (0,i,j)))

noncomputable def pars (i : Fin (s+1)) (j : Fin (n+1))
    (x : Cube s n → ℂ) (l : Bool) := if l then x (1,i,j) / x (0,i,j) else x (2,i,j) / x (0,i,j)

lemma patch_test (i : Fin (s+1)) (j : Fin (n+1)) (c d : ℕ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)) :
    ∃ Q : MvPolynomial (Cube s n) L, (∃ e, Q.IsHomogeneous e) ∧
      ∀ x, eval₂Hom (algebraMap L ℂ) x Q = 0 ↔ (x (0,i,j) ≠ 0 →
        eval₂Hom (eval₂Hom (algebraMap L ℂ) (pars i j x)) (nums i j c d x) P = 0) := by
  apply test
  apply lift (fun x => eval₂Hom (algebraMap L ℂ) (pars i j x)) (nums i j c d)
  · intro p
    refine lift (fun _ => algebraMap L ℂ) (pars i j) (constant _) ?_ p
    intro k
    cases k
    · exact ratio L _ (2,i,j)
    · exact ratio L _ (1,i,j)
  rintro (k|k)
  · simpa [nums] using (constant (0,i,j) ((c:L)+1)).mul (ratio L _ (0,k,j))
  · simpa [nums] using (constant (0,i,j) ((d:L)+1)).mul (ratio L _ (0,i,k))

lemma patch_value (i : Fin (s+1)) (j : Fin (n+1)) (c d : ℕ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)) :
    ∃ Q : MvPolynomial (Cube s n) L, (∃ e, Q.IsHomogeneous e) ∧
      ∀ u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ),
      eval₂Hom (algebraMap L ℂ) (segre u b z w) Q = 0 ↔
      (z i ≠ 0 → w j ≠ 0 →
        eval₂Hom (pt L u b)
          (Sum.elim (((c:ℂ)+1) • ((z i)⁻¹ • z)) (((d:ℂ)+1) • ((w j)⁻¹ • w))) P = 0) := by
  obtain ⟨Q,hQ,eq⟩ := patch_test i j c d P
  refine ⟨Q,hQ,?_⟩
  intro u b z w
  rw [eq]
  have h : segre u b z w (0,i,j) = z i * w j := by simp [segre]
  rw [h,mul_ne_zero_iff,and_imp]
  by_cases hi : z i = 0
  · simp [hi]
  by_cases hj : w j = 0
  · simp [hj]
  have en : nums i j c d (segre u b z w) =
      Sum.elim (((c:ℂ)+1) • ((z i)⁻¹ • z)) (((d:ℂ)+1) • ((w j)⁻¹ • w)) := by
    funext k
    cases k <;> simp [nums,segre] <;> field_simp <;> simp
  have ep : pars i j (segre u b z w) = (fun l => if l then u else b) := by
    funext l
    cases l <;> simp [pars,segre] <;> field_simp
  rw [en,ep]
  rfl
end Orbit.Dehom
open Set MvPolynomial
namespace Orbit
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]

theorem segre_homogeneous
    (E : Set (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L))) :
    ∃ T : Set (MvPolynomial (Cube s n) L), (∀ Q ∈ T, ∃ e, Q.IsHomogeneous e) ∧
      ∀ u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 → w ≠ 0 →
      ((∀ Q ∈ T, eval₂Hom (algebraMap L ℂ) (segre u b z w) Q = 0) ↔
        ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → ∀ P ∈ E,
          eval₂Hom (pt L u b) (Sum.elim (c • z) (d • w)) P = 0) := by
  choose Q hQ eq using Dehom.patch_value (s := s) (n := n) (L := L)
  let T := {q | ∃ i j c d P, P ∈ E ∧ q = Q i j c d P}
  refine ⟨T,?_,?_⟩
  · rintro _ ⟨i,j,c,d,P,_,rfl⟩
    exact hQ i j c d P
  intro u b z w nz nw
  constructor
  · intro test c d _ _ P hP
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact nw (funext h)
    have all := Dehom.grid (pt L u b) ((z i)⁻¹ • z) ((w j)⁻¹ • w) P
      (fun r s => (eq i j r s P u b z w).mp (test _ ⟨i,j,r,s,P,hP,rfl⟩) hi hj)
      (c * z i) (d * w j)
    simpa only [mul_smul,smul_inv_smul₀ hi,smul_inv_smul₀ hj] using all
  · rintro van _ ⟨i,j,c,d,P,hP,rfl⟩
    apply (eq i j c d P u b z w).mpr
    intro hi hj
    rw [smul_smul,smul_smul]
    exact van _ _ (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero c) (inv_ne_zero hi))
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d) (inv_ne_zero hj)) P hP
end Orbit
open Set MvPolynomial
namespace Orbit
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]

noncomputable def tensor (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (i : Cube s n) : ℂ := r i.1 * z i.2.1 * w i.2.2

noncomputable def cubic (L : Type) [CommRing L] (p q : Cube s n) : MvPolynomial (Cube s n) L :=
  X q * (X p)^2 - X (q.1,p.2.1,p.2.2) * X (p.1,q.2.1,p.2.2) * X (p.1,p.2.1,q.2.2)

omit [Algebra L ℂ] in
lemma cubic_hom (p q : Cube s n) : (cubic L p q).IsHomogeneous 3 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X_pow _ _)).sub
    (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _))

lemma cubic_van (L : Type) [CommRing L] [Algebra L ℂ]
    (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ) (p q : Cube s n) :
    eval₂Hom (algebraMap L ℂ) (tensor r z w) (cubic L p q) = 0 := by
  simp [cubic,tensor]
  ring

lemma cubic_eq {x : Cube s n → ℂ}
    (h : ∀ p q, eval₂Hom (algebraMap L ℂ) x (cubic L p q) = 0) (p q : Cube s n) :
    x q * (x p)^2 = x (q.1,p.2.1,p.2.2) * x (p.1,q.2.1,p.2.2) * x (p.1,p.2.1,q.2.2) := by
  simpa [cubic,sub_eq_zero] using h p q

lemma cubic_tensor {x : Cube s n → ℂ}
    (h : ∀ p q, eval₂Hom (algebraMap L ℂ) x (cubic L p q) = 0)
    (p : Cube s n) (ne : x p ≠ 0) :
    x = tensor (fun l => x (l,p.2.1,p.2.2) / x p)
      (fun i => x (p.1,i,p.2.2)) (fun j => x (p.1,p.2.1,j) / x p) := by
  funext q
  unfold tensor
  field_simp
  linear_combination cubic_eq h p q

lemma cubic_pure {x : Cube s n → ℂ}
    (h : ∀ p q, eval₂Hom (algebraMap L ℂ) x (cubic L p q) = 0) :
    ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), x = tensor r z w := by
  by_cases e : x = 0
  · exact ⟨0,0,0,by ext; simp [tensor,e]⟩
  obtain ⟨p,ne⟩ : ∃ p, x p ≠ 0 := by
    by_contra! n
    exact e (funext n)
  exact ⟨_,_,_,cubic_tensor h p ne⟩

theorem segre_closure
    (E : Set (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L))) :
    ∃ T : Set (MvPolynomial (Cube s n) L), (∀ Q ∈ T, ∃ e, Q.IsHomogeneous e) ∧
      (∀ x, (∀ Q ∈ T, eval₂Hom (algebraMap L ℂ) x Q = 0) →
        ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ),
          ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) ∧
      ∀ u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 → w ≠ 0 →
      ((∀ Q ∈ T, eval₂Hom (algebraMap L ℂ) (segre u b z w) Q = 0) ↔
        ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → ∀ P ∈ E,
          eval₂Hom (pt L u b) (Sum.elim (c • z) (d • w)) P = 0) := by
  obtain ⟨T,hom,ok⟩ := segre_homogeneous E
  refine ⟨T ∪ {Q | ∃ p q, Q = cubic L p q},?_,?_,?_⟩
  · rintro Q (h|⟨p,q,rfl⟩)
    · exact hom Q h
    exact ⟨3,cubic_hom p q⟩
  · intro x h
    obtain ⟨r,z,w,e⟩ := cubic_pure (L := L) (x := x) fun p q => h _ (.inr ⟨p,q,rfl⟩)
    exact ⟨r,z,w,fun i => congrFun e i⟩
  intro u b z w nz nw
  rw [← ok u b z w nz nw]
  refine ⟨fun h Q hQ => h Q (.inl hQ),?_⟩
  rintro h Q (hQ|⟨p,q,rfl⟩)
  · exact h _ hQ
  exact cubic_van L ![1,u,b] z w p q
end Orbit
end
open Filter Topology Set Polynomial
open scoped ContDiff
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
lemma simple_relation (R : Type) [CommRing R] [Algebra R ℂ]
    (inj : Function.Injective (algebraMap R ℂ))
    (a : ℂ) (alg : IsAlgebraic R a) :
    ∃ p : R[X], (p.map (algebraMap R ℂ)).eval a = 0 ∧
      ((p.map (algebraMap R ℂ)).derivative).eval a ≠ 0 := by
  classical
  let f := algebraMap R ℂ
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ f a = 0 ∧ p.natDegree = n
  have h : ∃ n, P n := by
    obtain ⟨p,hp,hc⟩ := alg
    exact ⟨_,p,hp,hc,rfl⟩
  obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
  have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ f a = 0) : p.natDegree ≤ q.natDegree :=
    deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
  have pos : p.natDegree ≠ 0 := by
    intro h0
    have eq := eq_C_of_natDegree_eq_zero h0
    rw [eq,eval₂_C] at hc
    exact hp (eq.trans (by rw [inj (hc.trans (map_zero f).symm),map_zero]))
  have hd : ((p.map f).derivative).eval a ≠ 0 := by
    have nz : p.derivative ≠ 0 := by
      intro bad
      have ne : (p.map f).derivative ≠ 0 :=
        derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective inj])
      exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
    rw [derivative_map,← eval₂_eq_eval_map]
    exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
  exact ⟨p,by rwa [← eval₂_eq_eval_map],hd⟩

lemma plane_relation (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (a : ℂ) : ∃ Q : MvPolynomial Bool L, ∃ P : ℂ[X],
      (∀ b : ℂ, pt L t b Q = P.eval b) ∧
      P.eval a = 0 ∧ P.derivative.eval a ≠ 0 := by
  let R := Algebra.adjoin L ({t} : Set ℂ)
  obtain ⟨p,hp,dp⟩ := simple_relation R (fun _ _ h => Subtype.ext h) a (ha.1 a)
  choose q hq using fun r : R => Algebra.adjoin_mem_exists_aeval L t r.property
  let f := fun r : R => (q r).eval₂ MvPolynomial.C (MvPolynomial.X true)
  have hf (r : R) (b : ℂ) : pt L t b (f r) = algebraMap R ℂ r := by
    have e : (pt L t b).comp (MvPolynomial.C : L →+* MvPolynomial Bool L) = algebraMap L ℂ :=
      RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ _
    unfold f
    rw [hom_eval₂,e]
    have et : pt L t b (MvPolynomial.X true) = t := by simp [pt]
    rw [et]
    exact hq r
  let Q := ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * (MvPolynomial.X false) ^ i
  refine ⟨Q,p.map (algebraMap R ℂ),?_,hp,dp⟩
  intro b
  rw [← eval₂_eq_eval_map,eval₂_eq_sum_range]
  have eb : pt L t b (MvPolynomial.X false) = b := by simp [pt]
  simp only [Q,map_sum,map_mul,map_pow,hf,eb]

lemma plane_analytic (Q : MvPolynomial Bool L) :
    ContDiff ℂ ω (fun x : ℂ × ℂ => pt L x.1 x.2 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [pt,MvPolynomial.eval₂Hom_C]; exact contDiff_const
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx =>
    simp only [map_mul]
    apply dx.mul
    cases i
    · simp [pt]; exact contDiff_snd
    · simp [pt]; exact contDiff_fst
end Orbit
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph GraphAtlas Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]
variable {K : IntermediateField ℚ ℂ} {B : Subalgebra K ℂ}
  (T : Set (MvPolynomial (D s n) B)) (Q : MvPolynomial Bool B)
  {Z : Set (HSpace s)} {G : HSpace s → HSpace n} {a t : ℂ}

lemma shift_root (τ : ℂ ≃+* ℂ) (fix : ∀ c : B, τ c = c.val) (h : Orbit.pt B t a Q = 0) :
    Orbit.pt B (τ t) (τ a) Q = 0 := by
  have e : τ.toRingHom.comp (Orbit.pt B t a) = Orbit.pt B (τ t) (τ a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,Orbit.pt,eval₂Hom_C]
      exact fix c
    · intro i
      cases i <;> simp [Orbit.pt]
  rw [← e,RingHom.comp_apply,h,map_zero]

theorem image_motion (sm : SmoothProj s j Z) (lift : lifted Z G j)
    (root : Orbit.pt B t a Q = 0) (simple : deriv (fun b => Orbit.pt B t b Q) a ≠ 0)
    (eq : ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
      (raw (base t a) z w ∈ zeros T ↔ projPt z ∈ Z ∧ projPt w = G (projPt z)))
    (S : ℂ × HSpace s → ℂ × HSpace k) (cS : ContDiff ℝ ∞ S)
    (cen : ∀ x ∈ Z, S (t,x) = (a,enc d x (G x)))
    (near : ∀ᶠ u in 𝓝 t, ∀ x ∈ Z, (u,S (u,x)) ∈ space d T Q) :
    ∃ f : ℂ × HSpace s → HSpace n,
    ContDiff ℝ ∞ f ∧ (∀ x ∈ Z, f (t,x) = G x) ∧
    ∀ᶠ b : ℂ × ℂ in 𝓝 (t,a), ∀ τ : ℂ ≃+* ℂ,
      (∀ z : B, τ z = z.val) → τ t = b.1 → τ a = b.2 →
      ∀ y ∈ Z, ∃ w, w ≠ 0 ∧ projPt w ∈ G '' Z ∧ f (b.1,y) = projPt (τ ∘ w) := by
  let q := fun x : ℂ × ℂ => Orbit.pt B x.2 x.1 Q
  have cq : ContDiffAt ℂ ω q (a,t) :=
    ((Orbit.plane_analytic Q).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
  obtain ⟨U,hU,W,hW,unq⟩ := plane_unique cq simple
  let f := fun p => SegreGraph.last d (S p).2
  refine ⟨f,((last_diff d).of_le (by simp)).comp (contDiff_snd.comp cS),?_,?_⟩
  · intro x hx
    unfold f
    rw [cen x hx]
    exact last_graph d sm lift hx
  have close : ∀ᶠ u in 𝓝 t, ∀ x ∈ Z, (S (u,x)).1 ∈ W := by
    apply FamilyMotion.uniform_near (projective_compact sm.1) (P := fun p => (S p).1 ∈ W)
    intro z hz
    have e : (S (t,z)).1 = a := by rw [cen _ hz]
    have hw : W ∈ 𝓝 (S (t,z)).1 := by rwa [e]
    exact ((continuous_fst.comp cS.continuous).continuousAt.tendsto.eventually hw).mono
      fun _ h _ => h
  have fst : Tendsto Prod.fst (𝓝 (t,a)) (𝓝 t) := continuous_fst.continuousAt
  have snd : Tendsto Prod.snd (𝓝 (t,a)) (𝓝 a) := continuous_snd.continuousAt
  filter_upwards [fst.eventually near, fst.eventually close, fst.eventually hU, snd.eventually hW]
    with b hb hc hu hw τ fix ht ha y hy
  obtain ⟨rh,hp⟩ := hb y hy
  have rq := shift_root Q τ fix root
  rw [ht,ha] at rq
  have eh : (S (b.1,y)).1 = b.2 := unq b.1 hu _ (hc y hy) _ hw rh rq
  change (S (b.1,y)).2 ∈ pair d '' family (zeros T) b.1 (S (b.1,y)).1 at hp
  rw [eh,← ht,← ha] at hp
  obtain ⟨_,⟨v,w,nv,nw,rfl,rawh⟩,e⟩ := hp
  obtain ⟨z,nz,hz,ez⟩ := transported_image eq τ fix v w nv nw rawh
  refine ⟨z,nz,hz,?_⟩
  change SegreGraph.last d (S (b.1,y)).2 = _
  rw [← ht,← e]
  exact (last_enc d nv _).trans ez

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph GraphAtlas Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
  {Z : Set (HSpace s)} {G : HSpace s → HSpace n} {a t : ℂ}
lemma build_family (E : Finset (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)))
    (pres : ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
        ((∀ P ∈ E, eval₂Hom (Orbit.pt L t a) (Sum.elim z w) P = 0) ↔
          projPt z ∈ Z ∧ projPt w = G (projPt z))) :
    ∃ T : Set (MvPolynomial (D s n) L), (∀ P ∈ T, ∃ e, P.IsHomogeneous e) ∧
      (∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w) ∧
      ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
      (raw (base t a) z w ∈ zeros T ↔ projPt z ∈ Z ∧ projPt w = G (projPt z)) := by
  obtain ⟨T,hom,pure,h⟩ := Orbit.segre_closure (s:=s) (n:=n) (L:=L) ↑E
  refine ⟨T,hom,?_,?_⟩
  · intro z hz
    obtain ⟨r,v,w,e⟩ := pure z hz
    exact ⟨r,v,w,funext e⟩
  intro z nz w nw
  refine (h t a z w nz nw).trans ?_
  constructor
  · intro ok
    apply (pres z nz w nw).mp
    simpa only [one_smul,Finset.mem_coe] using ok 1 1 one_ne_zero one_ne_zero
  · intro ok c d nc nd
    apply (pres (c • z) (smul_ne_zero nc nz) (d • w) (smul_ne_zero nd nw)).mpr
    rwa [projPt_smul _ nc,projPt_smul _ nd]

lemma build_plane (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ) (a : ℂ) :
    ∃ Q : MvPolynomial Bool L, Orbit.pt L t a Q = 0 ∧
      deriv (fun b => Orbit.pt L t b Q) a ≠ 0 := by
  obtain ⟨Q,P,ev,root,dp⟩ := Orbit.plane_relation ha a
  refine ⟨Q,(ev a).trans root,?_⟩
  simp_rw [ev]
  rwa [(P.hasDerivAt a).deriv]
end MarkedComplex
end
end

section
-- From staged proof wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean
namespace Pencil19

/-!
# Encode the entire projective graph in a plane function field

Use all homogeneous presentations simultaneously, then extract a finite
set of equations by Noetherianity. A primitive element and denominator
clearing let one additional parameter suffice for every coefficient.
Transport back by the inverse automorphism, including the nonzero tests.

Projector and minor lemmas adapted from @William7743, with earlier credits below.
Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H3.R2.H1.lean
-/
namespace ImageSupport

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators


-- Projector calculations adapted from @AnilAlapati and @matthewalbert-tech.
namespace ConeChart
open OMA.S_wp_hodge_conjecture
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Cone/height tools adapted from @tharunekam. Projector identities from
-- @AnilAlapati. The growth argument adapts my earlier simultaneous-height proof.
open MvPolynomial
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

variable {n m k d : ℕ}
abbrev Vec (s : ℕ) := Fin (s+1) → ℂ
abbrev Poly (s : ℕ) := MvPolynomial (Fin (s+1)) ℂ
abbrev Tuple (m n : ℕ) := Fin (n+1) → Poly m

noncomputable def values (P : Tuple m n) (z : Vec m) : Vec n := fun i => eval z (P i)

def charts (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Set (Tuple m n) :=
  {P | (∃ e : ℕ, ∀ i, (P i).IsHomogeneous e) ∧
    ∀ z : Vec m, z ≠ 0 → projPt z ∈ A →
      values P z ≠ 0 → projPt (values P z) = F (projPt z)}

def Covered (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Prop :=
  ∀ z : Vec m, z ≠ 0 → projPt z ∈ A → ∃ P ∈ charts A F, values P z ≠ 0

lemma proportional_of_minors {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (cross : ∀ i j, y j * v i - y i * v j = 0) : projPt v = projPt y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
  change y j ≠ 0 at hj
  have h : v j ≠ 0 := by
    intro bad
    apply nv
    funext i
    have e := sub_eq_zero.mp (cross i j)
    rw [bad,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hj
  apply (projPt_eq_iff nv ny).mpr
  refine ⟨v j / y j,div_ne_zero h hj,fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  simpa only [mul_comm] using sub_eq_zero.mp (cross i j)

lemma minors_of_proportional {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (eq : projPt v = projPt y) (i j : Fin (n+1)) : y j * v i - y i * v j = 0 := by
  obtain ⟨a,_,ha⟩ := (projPt_eq_iff nv ny).mp eq
  rw [ha i,ha j]
  ring

end ConeChart
end ImageSupport

open Set MvPolynomial
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)

/-- Every finite tuple of complex coefficients lives in a single plane function field over L. -/
theorem primitive (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set ℂ) (fin : S.Finite) :
    ∃ a : ℂ, S ⊆ (Subfield.closure ((pt L t a).range : Set ℂ) : Set ℂ) := by
  classical
  let A := Algebra.adjoin L ({t} : Set ℂ)
  let K := Subfield.closure (A : Set ℂ)
  have hle : A.toSubring ≤ K.toSubring := Subfield.subset_closure
  let i : A →+* K := Subring.inclusion hle
  let : Algebra A K := i.toAlgebra
  let : IsScalarTower A K ℂ := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A ℂ := ha
  have inj : Function.Injective i := fun x y e => Subtype.ext (congrArg (fun z : K => z.val) e)
  let : Algebra.IsAlgebraic K ℂ := Algebra.IsAlgebraic.extendScalars inj
  let B := IntermediateField.adjoin K S
  let : Finite S := fin
  let : FiniteDimensional K B := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  obtain ⟨a,gen⟩ := Field.exists_primitive_element K B
  refine ⟨a.val,?_⟩
  let P := pt L t a.val
  let T := Subfield.closure (P.range : Set ℂ)
  have KT : K ≤ T := by
    apply Subfield.closure_le.mpr
    intro x hx
    apply Subfield.subset_closure
    change x ∈ Algebra.adjoin L ({t} : Set ℂ) at hx
    change x ∈ P.range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = t := hx
      exact ⟨X true,by simp [P,pt]⟩
    | algebraMap x => exact ⟨C x,by simp [P,pt]⟩
    | add x y _ _ h k => exact P.range.add_mem h k
    | mul x y _ _ h k => exact P.range.mul_mem h k
  let J : IntermediateField K B :=
    { T.comap B.toSubfield.subtype with
      algebraMap_mem' := fun x => KT x.property }
  have le : IntermediateField.adjoin K ({a} : Set B) ≤ J := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro b (rfl : b = a)
    change b.val ∈ T
    exact Subfield.subset_closure (show b.val ∈ P.range from ⟨X false,by simp [P,pt]⟩)
  rw [gen] at le
  intro x hx
  let b : B := ⟨x,IntermediateField.subset_adjoin K S hx⟩
  exact le (show b ∈ (⊤ : IntermediateField K B) from trivial)
end Orbit

open Set MvPolynomial
namespace Orbit
variable {ι R : Type} [CommRing R]

/-- Lift a polynomial over a field of fractions to one with coefficients in the ring.
The common denominator remains nonzero at the original specialization. -/
lemma clear_coeff (φ : R →+* ℂ) (p : MvPolynomial ι ℂ)
    (mem : ∀ i ∈ p.support, coeff i p ∈ Subfield.closure (φ.range : Set ℂ)) :
    ∃ q : MvPolynomial ι R, ∀ x,
      eval₂Hom φ x q = 0 ↔ eval x p = 0 := by
  classical
  have lift : ∀ s : Finset (ι →₀ ℕ), s ⊆ p.support →
      ∃ (q : MvPolynomial ι R) (d : R), φ d ≠ 0 ∧
      MvPolynomial.map φ q = C (φ d) * ∑ i ∈ s, monomial i (coeff i p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0,1,by simp,by simp⟩
    | @insert i s ni ih =>
      intro sub
      have h := mem i (sub (Finset.mem_insert_self _ _))
      rw [Subfield.mem_closure_iff, Subring.closure_eq] at h
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := h
      have nb : φ b ≠ 0 := by
        intro e
        have hn := mem_support_iff.mp (sub (Finset.mem_insert_self i s))
        exact hn (he.symm.trans (by rw [e,div_zero]))
      obtain ⟨q,d,nd,eq⟩ := ih (fun j hj => sub (Finset.mem_insert_of_mem hj))
      refine ⟨C d * monomial i a + C b * q,b*d,by rw [map_mul]; exact mul_ne_zero nb nd,?_⟩
      rw [map_add,map_mul,map_mul,map_C,map_C,map_monomial,eq,map_mul,
        Finset.sum_insert ni,monomial_eq,monomial_eq,(div_eq_iff nb).mp he,map_mul,map_mul]
      ring
  obtain ⟨q,d,nd,eq⟩ := lift p.support (by rfl)
  rw [← p.as_sum] at eq
  refine ⟨q,fun x => ?_⟩
  change eval₂ φ x q = 0 ↔ _
  rw [← eval_map,eq,map_mul,eval_C,mul_eq_zero]
  simp only [nd,false_or]
end Orbit

open Set MvPolynomial
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ} {ι : Type} [Finite ι]

theorem encode (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (MvPolynomial ι ℂ)) :
    ∃ (a : ℂ) (E : Finset (MvPolynomial ι (MvPolynomial Bool L))),
      ∀ x, (∀ P ∈ E, eval₂Hom (pt L t a) x P = 0) ↔ ∀ p ∈ S, eval x p = 0 := by
  classical
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) S).mp (Ideal.fg_of_isNoetherianRing (Ideal.span S))
  let A := ⋃ p ∈ s, (fun i => coeff i p) '' (p.support : Set (ι →₀ ℕ))
  have fin : A.Finite :=
    s.finite_toSet.biUnion fun p _ => p.support.finite_toSet.image _
  obtain ⟨a,mem⟩ := primitive ha A fin
  choose! f hf using fun p (hp : p ∈ s) => clear_coeff (pt L t a) p fun i hi =>
    mem (mem_iUnion₂.mpr ⟨p,hp,⟨i,hi,rfl⟩⟩)
  refine ⟨a,s.image f,fun x => ⟨?_,?_⟩⟩
  · intro he p hp
    have le : Ideal.span S ≤ RingHom.ker (eval x) := by
      change Ideal.span S = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
      rw [eq,Ideal.span_le]
      intro q hq
      exact (hf q hq x).mp (he _ (Finset.mem_image_of_mem f hq))
    exact le (Ideal.subset_span hp)
  · intro h p hp
    obtain ⟨p,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hf p hq x).mpr (h p (sub hq))

omit [Finite ι] in
lemma equiv {τ : ℂ ≃+* ℂ} (fix : ∀ z : L, τ (algebraMap L ℂ z) = algebraMap L ℂ z)
    (u b : ℂ) (x : ι → ℂ) (P : MvPolynomial ι (MvPolynomial Bool L)) :
    τ (eval₂Hom (pt L u b) x P) = eval₂Hom (pt L (τ u) (τ b)) (τ ∘ x) P := by
  have h : τ.toRingHom.comp (pt L u b) = pt L (τ u) (τ b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,pt,pt,eval₂Hom_C,eval₂Hom_C]
      exact fix c
    · intro i
      cases i <;> simp [pt]
  exact (map_eval₂Hom _ _ τ.toRingHom P).trans (eval₂Hom_congr h rfl rfl)
end Orbit

open Set MvPolynomial OMA.S_wp_hodge_conjecture ImageSupport.ConeChart
namespace Orbit
abbrev Idx (s n : ℕ) := Fin (s+1) ⊕ Fin (n+1)
abbrev Equations (s n : ℕ) (L : Type) [CommRing L] :=
  Finset (MvPolynomial (Idx s n) (MvPolynomial Bool L))
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}

def holds (E : Equations s n L) (t a : ℂ) (z : Vec s) (w : Vec n) : Prop :=
  ∀ P ∈ E, eval₂Hom (pt L t a) (Sum.elim z w) P = 0

def presents (E : Equations s n L) (t a : ℂ) (Z : Set (HSpace s))
    (G : C(HSpace s,HSpace n)) : Prop :=
  ∀ z : Vec s, z ≠ 0 → ∀ w : Vec n, w ≠ 0 →
    (holds E t a z w ↔ projPt z ∈ Z ∧ projPt w = G (projPt z))

theorem graph_plane {Z : Set (HSpace s)} {G : C(HSpace s,HSpace n)}
    (hZ : ProjAlg s Z) (reg : Covered Z G)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ) :
    ∃ (a : ℂ) (E : Equations s n L), presents E t a Z G := by
  classical
  obtain ⟨T,hom,descr⟩ := hZ
  let H := rename (Sum.inl : Fin (s+1) → Idx s n) (R := ℂ)
  let W (P : Tuple s n) (i j : Fin (n+1)) :=
    MvPolynomial.X (Sum.inr j) * H (P i) - MvPolynomial.X (Sum.inr i) * H (P j)
  let S := H '' T ∪ {f | ∃ P ∈ charts Z G, ∃ i j, W P i j = f}
  obtain ⟨a,E,he⟩ := encode ha S
  refine ⟨a,E,?_⟩
  intro z nz w nw
  have copy (f : Poly s) : eval (Sum.elim z w) (H f) = eval z f := eval_rename _ _ _
  have cross (P : Tuple s n) (i j) :
      eval (Sum.elim z w) (W P i j) = w j * values P z i - w i * values P z j := by
    simp only [W,map_sub,map_mul,eval_X,Sum.elim_inr,copy,values]
  rw [holds,he]
  constructor
  · intro h
    have hz : projPt z ∈ Z := (descr _).mpr ⟨z,nz,rfl,
      fun f hf => (copy f).symm.trans (h _ (.inl (mem_image_of_mem _ hf)))⟩
    obtain ⟨P,hP,v⟩ := reg z nz hz
    refine ⟨hz,Eq.trans (Eq.symm ?_) (hP.2 z nz hz v)⟩
    apply proportional_of_minors v nw
    intro i j
    rw [← cross]
    exact h _ (.inr ⟨P,hP,i,j,rfl⟩)
  · rintro ⟨hz,eq⟩ _ (⟨f,hf,rfl⟩ | ⟨P,hP,i,j,rfl⟩)
    · rw [copy]
      obtain ⟨u,nu,e,van⟩ := (descr _).mp hz
      obtain ⟨c,_,h⟩ := (projPt_eq_iff nz nu).mp e.symm
      have hu : z = c • u := funext h
      obtain ⟨d,hd⟩ := hom f hf
      rw [hu,eval_smul hd,van _ hf,mul_zero]
    · rw [cross]
      by_cases zero : values P z = 0
      · rw [zero,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero,sub_zero]
      exact minors_of_proportional zero nw ((hP.2 z nz hz zero).trans eq.symm) i j
end Orbit
end Pencil19
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
  {Z : Set (HSpace s)} {G : C(HSpace s,HSpace n)}

theorem graph_plane (az : ProjAlg s Z)
    (reg : ∀ z : V s, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = G (projPt w))
    (alg : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ) :
    ∃ (a : ℂ) (E : Finset (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L))),
      ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
        ((∀ P ∈ E, eval₂Hom (Orbit.pt L t a) (Sum.elim z w) P = 0) ↔
          projPt z ∈ Z ∧ projPt w = G (projPt z)) := by
  have loc : Pencil19.ImageSupport.ConeChart.Covered Z G := by
    intro z nz hz
    obtain ⟨e,P,hom,non,eq⟩ := reg z nz hz
    exact ⟨P,⟨⟨e,hom⟩,eq⟩,non⟩
  exact Pencil19.Orbit.graph_plane az loc alg



end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set GraphAtlas MvPolynomial OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n j : ℕ} {X : Set (HSpace n)} {k : Fin (n+1)} {z : Fin (n+1) → ℂ}

theorem slice_strict (h : ProjAlg n X)
    (charts : ∀ x ∈ X, RealChart (HChartSpace j) X x) (hz : z ∈ slice k X) :
    ∃ (b : HChartSpace j) (g : HChartSpace j → (Fin (n+1) → ℂ))
      (J : HChartSpace j →L[ℂ] (Fin (n+1) → ℂ)), HasStrictFDerivAt g J b ∧
      Function.Injective J ∧ g b = z ∧ (∀ᶠ v in 𝓝 b, g v ∈ slice k X) := by
  have hc := slice_chart h hz.2 (diagonal (slice_nonzero hz)) (charts _ hz.2)
  rw [slice_coord hz] at hc
  obtain ⟨x,f,ef,sf,inj,mem,cover⟩ := hc
  rw [← ef] at cover
  obtain ⟨P,g,gx,good,_⟩ := (slice_zero h k).chart sf inj mem cover
  rw [ef] at gx good
  obtain ⟨W,hw,ow,inW⟩ := mem_nhds_iff.mp good
  have df : DifferentiableOn ℂ g W := fun _ hu => (hw hu).2.2.1.differentiableWithinAt
  have d := GoodProjection.strict df (ow.mem_nhds inW)
  refine ⟨P z,g,_,d,?_,gx,good.mono fun _ h => h.1⟩
  have hi := good.self_of_nhds.2.2.2
  rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv] at hi
  exact hi

theorem cone_dim (sx : CompactCharted n j X) (hz : z ∈ slice k X) : j ≤ n := by
  obtain ⟨_,_,J,_,_,_,inj,_⟩ := GoodProjection.lifted_chart sx
    (show z ∈ ConeDomain.cone X from ⟨slice_nz hz,hz.2⟩)
  have e := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective J.toLinearMap from inj)
  simp [GoodProjection.Param,HChartSpace,GoodProjection.Space,Module.finrank_prod] at e
  omega

theorem radial {ι : Type} [Fintype ι] {P : Fin (n+1) → ℂ} (hp : P ≠ 0)
    {X : Set (HSpace n)} (hx : projPt P ∈ X) {f : (Fin (n+1) → ℂ) → (ι → ℂ)}
    (df : DifferentiableAt ℂ f P) (van : ∀ w ∈ ConeDomain.cone X, f w = 0) :
    fderiv ℂ f P P = 0 := by
  have hd : HasDerivAt (fun a : ℂ => a • P) P 1 := by
    simpa using (hasDerivAt_id' (1:ℂ)).smul_const P
  have df' : HasFDerivAt f (fderiv ℂ f P) ((1:ℂ) • P) := by
    rw [one_smul]; exact df.hasFDerivAt
  have eq : ∀ᶠ a : ℂ in 𝓝 1, f (a • P) = 0 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with a ha
    apply van
    exact ⟨smul_ne_zero ha hp,by rw [projPt_smul P ha]; exact hx⟩
  exact (df'.comp_hasDerivAt _ hd).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)

theorem slice_rank (sx : CompactCharted n j X) (hz : z ∈ slice k X) :
    ∃ P : Option (Fin (n-j)) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ i, ∀ w ∈ slice k X, eval w (P i) = 0) ∧
      Function.Surjective (fderiv ℂ (fun w i => eval w (P i)) z) := by
  obtain ⟨Q,_,van,sur⟩ := GenericFiber.rank sx
    (show z ∈ GenericFiber.cone X from ⟨slice_nz hz,hz.2⟩)
  let f : (Fin (n+1) → ℂ) → Fin (n-j) → ℂ := fun w i => eval w (Q i)
  have df : DifferentiableAt ℂ f z :=
    differentiableAt_pi.mpr (fun i => ConeDomain.diff_eval (Q i) z)
  have rad := radial (slice_nz hz) hz.2 df (fun w hw => funext fun i => van i w hw)
  let P : Option (Fin (n-j)) → MvPolynomial (Fin (n+1)) ℂ :=
    fun i => i.elim (MvPolynomial.X k - 1) Q
  refine ⟨P,?_,?_⟩
  · rintro (_ | i) w hw
    · simp [P,hw.1]
    · exact van i w ⟨slice_nz hw,hw.2⟩
  intro y
  obtain ⟨u,hu⟩ := sur (fun i => y (some i))
  let c := y none - u k
  let v := u + c • z
  have eq : fderiv ℂ f z v = fun i => y (some i) := by
    rw [show v = u + c • z from rfl,map_add,map_smul,rad,smul_zero,add_zero]
    exact hu
  let F := fun w i => eval w (P i)
  have dF : DifferentiableAt ℂ F z :=
    differentiableAt_pi.mpr (fun i => ConeDomain.diff_eval (P i) z)
  refine ⟨v,funext ?_⟩
  intro i
  let L := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ => ℂ) i
  have e := (L.hasFDerivAt.comp z dF.hasFDerivAt).fderiv
  change L (fderiv ℂ F z v) = y i
  rw [← ContinuousLinearMap.comp_apply,← e]
  cases i with
  | none =>
    let A := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) k
    have p : L ∘ F = fun w => A w - 1 := by
      funext w
      change eval w (MvPolynomial.X k - 1) = w k - 1
      simp
    rw [p,(A.hasFDerivAt.sub_const (1:ℂ)).fderiv]
    change u k + c * z k = y none
    rw [hz.1,mul_one]; unfold c; ring
  | some i =>
    let M := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ => ℂ) i
    have p : L ∘ F = M ∘ f := rfl
    rw [p,(M.hasFDerivAt.comp z df.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,eq]
    rfl

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ]

theorem rise {ι : Type} [Fintype ι] {t a : ℂ} {x : ι → ℂ} {S : Set (ι → ℂ)}
    {b : HChartSpace j} {g : HChartSpace j → (ι → ℂ)}
    {J : HChartSpace j →L[ℂ] (ι → ℂ)} (df : HasStrictFDerivAt g J b)
    (inj : Function.Injective J) (eq : g b = x) (near : ∀ᶠ v in 𝓝 b, g v ∈ S) :
    ∃ (f : HChartSpace j → Marked.D ι) (A : HChartSpace j →L[ℂ] Marked.D ι),
      HasStrictFDerivAt f A b ∧ Function.Injective A ∧ f b = Orbit.joint t a x ∧
      ∀ᶠ u in 𝓝 b, ∃ w ∈ S, f u = Orbit.joint t a w := by
  let c := fun _ : HChartSpace j => (a,t)
  let h := fun u => (g u,c u)
  have dc : HasStrictFDerivAt c (0 : HChartSpace j →L[ℂ] ℂ × ℂ) b :=
    hasStrictFDerivAt_const _ _
  have dh := Marked.join.hasStrictFDerivAt.comp b (df.prodMk dc)
  have e (u) : Marked.join (h u) = Orbit.joint t a (g u) := by
    funext i
    rcases i with i|(_|_) <;> rfl
  refine ⟨Marked.join ∘ h,_,dh,?_,(e b).trans (congrArg _ eq),?_⟩
  · intro v w hw
    exact inj (funext fun i => congrFun hw (.inl i))
  · exact near.mono fun u hu => ⟨g u,hu,e u⟩

theorem central (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (t a : ℂ)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (conn : IsConnected (family (zeros T) t a))
    (charts : ∀ x ∈ family (zeros T) t a, RealChart (HChartSpace j) (family (zeros T) t a) x)
    (z : V k) (hz : z ∈ normalized d i T t a) :
    let S := normalized d i T t a
    j ≤ k ∧
    (∃ P : Option (Fin (k-j)) → MvPolynomial (Fin (k+1)) ℂ,
      (∀ r, ∀ w ∈ S, eval w (P r) = 0) ∧
      Function.Surjective (fderiv ℂ (fun w r => eval w (P r)) z)) ∧
    ∃ (b : HChartSpace j) (f : HChartSpace j → Marked.D (Fin (k+1)))
      (A : HChartSpace j →L[ℂ] Marked.D (Fin (k+1))),
      HasStrictFDerivAt f A b ∧ Function.Injective A ∧ f b = Orbit.joint t a z ∧
      ∀ᶠ u in 𝓝 b, ∃ w ∈ S, f u = Orbit.joint t a w := by
  have alg := segre_algebraic d T t a hom pure
  have cs := conn.image (pair d) (enc_diff d).continuous.continuousOn
  have ch := segre_chart d charts
  have sx := compact_charted alg cs ch
  rw [normalized_eq d i T t a hom pure] at hz ⊢
  obtain ⟨b,g,J,df,inj,eq,near⟩ := slice_strict alg ch hz
  exact ⟨cone_dim sx hz,slice_rank sx hz,b,rise df inj eq near⟩


end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open Filter Set GraphAtlas MvPolynomial OMA.S_wp_hodge_conjecture SegreGraph
open scoped Topology ContDiff
variable {n j : ℕ} {X : Set (HSpace n)} {k : Fin (n+1)} {z : Fin (n+1) → ℂ}

/-- A compact charted variety admits a strict immersion into every normalized
affine slice.  No equations for the graph are needed. -/
theorem compact_strict (sx : CompactCharted n j X) (hz : z ∈ slice k X) :
    ∃ (b : HChartSpace j) (g : HChartSpace j → (Fin (n+1) → ℂ))
      (J : HChartSpace j →L[ℂ] (Fin (n+1) → ℂ)), HasStrictFDerivAt g J b ∧
      Function.Injective J ∧ g b = z ∧ (∀ᶠ v in 𝓝 b, g v ∈ slice k X) := by
  obtain ⟨U,V,g,_,hg,_,hv,img,_,_,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨b,hb,eb⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,hv⟩)
  change projPt (g b) = projPt z at eb
  have ne : g b k ≠ 0 := nonzero_at (eb.symm ▸ diagonal (slice_nonzero hz))
  let W := {u | u ∈ U ∧ g u k ≠ 0}
  let f := fun u => (g u k)⁻¹ • g u
  have w : W ∈ 𝓝 b := by
    have cg := (hg.2.1.differentiableAt (hg.1.mem_nhds hb)).continuousAt
    exact inter_mem (hg.1.mem_nhds hb)
      (((continuous_apply k).continuousAt.comp cg).eventually_ne ne)
  have df : DifferentiableOn ℂ f W := by
    intro u hu
    have du := hg.2.1.differentiableAt (hg.1.mem_nhds hu.1)
    exact (((differentiableAt_pi.mp du k).inv hu.2).smul du).differentiableWithinAt
  have d := GoodProjection.strict df w
  have e : f b = z := (normalize ne).symm.trans ((congrArg (coord k) eb).trans (slice_coord hz))
  have left : ∀ᶠ u in 𝓝 b, projPt (f u) = projPt (g u) :=
    Eventually.mono w fun u hu => projPt_smul _ (inv_ne_zero hu.2)
  refine ⟨b,f,_,d,?_,e,?_⟩
  · have nf : f b ≠ 0 := e.symm ▸ slice_nz hz
    have i := recover_inj (imm b hb) (d.hasFDerivAt.differentiableAt.restrictScalars ℝ)
      (projector_diff nf) left
    rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv] at i
    exact i
  · filter_upwards [w,left] with u hu he
    exact ⟨inv_mul_cancel₀ hu.2,he.symm ▸ (hg.2.2 u hu.1).2⟩

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial PencilArc
open scoped ContDiff Topology
variable {s n k : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem exact_near (ht : Transcendental L t) (i : Fin (k+1))
    (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L)
    (hQ : Orbit.pt L t a Q = 0) (dq : deriv (fun b => Orbit.pt L t b Q) a ≠ 0) :
    ∀ᶠ p in 𝓝 (a,t), ∀ x : V k,
      Orbit.joint p.2 p.1 x ∈ Orbit.hull L t a (normalized d i T t a) ↔
      Orbit.pt L p.2 p.1 Q = 0 ∧ x ∈ normalized d i T p.2 p.1 := by
  obtain ⟨U,hu,W,hw,uniq⟩ := plane_unique (a := a) (t := t) (plane_smooth Q).contDiffAt dq
  obtain ⟨σ,et,fix,hσ⟩ := section_at ht
  obtain ⟨⟨b,eb,hb⟩,va⟩ := hσ a
  have eq : b t = a := (congrArg (valAt t) eb).trans va
  have near : ∀ᶠ u in 𝓝 t, b u ∈ W := hb.continuousAt.eventually (eq.symm ▸ hw)
  have er : ∀ᶠ u in 𝓝 t, Orbit.pt L u (b u) Q = 0 := by
    have hh : ∀ i : Bool, germ t (fun u => Orbit.pair u (b u) i) =
        σ (Orbit.pair t a i) := by
      intro l
      cases l
      · exact eb
      · exact et.symm
    filter_upwards [uniform_relations (algebraMap L ℂ) σ fix (Orbit.pair t a)
      (fun u => Orbit.pair u (b u)) hh] with u hu'
    exact hu' Q hQ
  have hs := Orbit.sweep σ b fix et eb.symm (equations d i T)
  have good : ∀ᶠ u in 𝓝 t, u ∈ U ∧ b u ∈ W ∧ Orbit.pt L u (b u) Q = 0 ∧
      ∀ x : V k, x ∈ normalized d i T u (b u) →
        Orbit.joint u (b u) x ∈ Orbit.hull L t a (normalized d i T t a) :=
    (show ∀ᶠ u in 𝓝 t, u ∈ U from hu).and (near.and (er.and hs))
  filter_upwards [(continuousAt_fst (p := (a,t))).eventually (show ∀ᶠ c in 𝓝 a, c ∈ W from hw),
      (continuousAt_snd (p := (a,t))).eventually good] with p hc hp
  rcases p with ⟨c,u⟩
  obtain ⟨hU,hW,hz,hx⟩ := hp
  intro x
  constructor
  · intro h
    exact ⟨Orbit.hull_plane Q hQ h,
      Orbit.hull_incidence (equations d i T) _ (fun _ h => h) h⟩
  · rintro ⟨h,hy⟩
    have e : c = b u := uniq u hU c hc (b u) hW h hz
    subst c
    exact hx x hy

end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t a : ℂ}

def JacobianAt (j : ℕ) (H : Set (Marked.D (Fin (k+1)))) (x : Marked.D (Fin (k+1))) : Prop :=
  j ≤ k ∧ ∃ (r : Option (Option (Fin (k-j))) → MvPolynomial (Fin (k+1) ⊕ Bool) ℂ)
    (s : MvPolynomial (Fin (k+1) ⊕ Bool) ℂ),
    eval x s ≠ 0 ∧
    Function.Surjective (fderiv ℂ (ChartIdeal.system r) x) ∧
    Ideal.span (range r) ≤ vanishingIdeal ℂ H ∧
    (vanishingIdeal ℂ H).map (algebraMap _ (Localization.Away s)) =
      (Ideal.span (range r)).map (algebraMap _ (Localization.Away s)) ∧
    Function.Surjective (fderiv ℂ (fun y : Marked.D (Fin (k+1)) =>
      (y (.inr true), ChartIdeal.system r y)) x)

theorem normalized_hull (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L)
    (hQ : Orbit.pt L t a Q = 0) (dq : deriv (fun b => Orbit.pt L t b Q) a ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (conn : IsConnected (family (zeros T) t a))
    (charts : ∀ x ∈ family (zeros T) t a, RealChart (HChartSpace j) (family (zeros T) t a) x) :
    let S := normalized d i T t a
    let H := Orbit.hull L t a S
    (∀ z ∈ S, JacobianAt j H (Orbit.joint t a z)) ∧
    (∀ᶠ p in 𝓝 (a,t), ∀ x : V k, Orbit.joint p.2 p.1 x ∈ H ↔
      Orbit.pt L p.2 p.1 Q = 0 ∧ x ∈ normalized d i T p.2 p.1) := by
  intro S H
  refine ⟨?_,exact_near d ht i T Q hQ dq⟩
  intro z hz
  obtain ⟨dim,⟨P,hP,sur⟩,b,f,A,df,inj,eq,near⟩ :=
    central (j := j) d i T t a hom pure conn charts z hz
  refine ⟨dim,?_⟩
  exact Marked.ideal_hull ht ha S (Orbit.stable_polynomial (equations d i T))
    P hP z hz sur (plane Q) (plane_smooth Q).contDiffAt dq
    (plane_vanish hQ) (planeEq _ Q) (plane_eval Q)
    (by simp; omega) df inj eq near


end MarkedComplex
end
end

section
-- Vanishing19
noncomputable section
namespace MarkedComplex
open Filter Set MvPolynomial
open scoped Topology

variable {k j : ℕ} {L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem localized_zero {ι : Type} {I J : Ideal (MvPolynomial ι ℂ)}
    {s : MvPolynomial ι ℂ}
    (eq : J.map (algebraMap _ (Localization.Away s)) =
      I.map (algebraMap _ (Localization.Away s)))
    (u : ι → ℂ) (ne : eval u s ≠ 0) (ev : I ≤ RingHom.ker (eval u)) :
    J ≤ RingHom.ker (eval u) := by
  intro p hp
  have h : algebraMap _ (Localization.Away s) p ∈
      I.map (algebraMap _ (Localization.Away s)) := by
    rw [← eq]; exact Ideal.mem_map_of_mem _ hp
  obtain ⟨w,⟨m,em⟩,hw⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers s) (Localization.Away s) I p).mp h
  have ev' := ev hw
  rw [RingHom.mem_ker,← em,map_mul,map_pow] at ev'
  exact (mul_eq_zero.mp ev').resolve_left (pow_ne_zero _ ne)

theorem JacobianAt.hull_rank {S : Set (Fin (k+1) → ℂ)} {x : Marked.D (Fin (k+1))}
    (h : JacobianAt j (Orbit.hull L t a S) x) :
    ChartRank j (Orbit.hull L t a S) x := by
  obtain ⟨_,r,s,hs,_,inc,eq,sur⟩ := h
  refine ⟨r,?_,sur⟩
  filter_upwards [((polynomial_complex s).continuous.continuousAt.eventually_ne hs)] with y hy
  constructor
  · intro h
    funext i
    have v := mem_vanishingIdeal_iff.mp (inc (Ideal.subset_span (mem_range_self i))) y h
    rw [aeval_eq_eval] at v
    exact v
  · intro h
    have ev : Ideal.span (range r) ≤ RingHom.ker (eval y) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    have zero := localized_zero eq y hy ev
    intro Q hQ
    have mem : MvPolynomial.map (algebraMap L ℂ) Q ∈ vanishingIdeal ℂ (Orbit.hull L t a S) := by
      apply mem_vanishingIdeal_iff.mpr
      intro u hu
      rw [aeval_eq_eval,eval_map]
      exact hu Q hQ
    have e := zero mem
    rw [RingHom.mem_ker,eval_map] at e
    exact e
end MarkedComplex
end
-- Frozen19
noncomputable section
namespace MarkedComplex
open Set Filter MvPolynomial
open scoped Topology
variable {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t : ℂ}

theorem frozen_extension (ht : Transcendental L t) :
    ∃ B : Subalgebra K ℂ, L ≤ B ∧ Transcendental B t ∧
      Algebra.IsAlgebraic (Algebra.adjoin B {t}) ℂ := by
  obtain ⟨B,hb,ha⟩ := PencilArc.frozen ht
  let A : Subalgebra K ℂ := B.restrictScalars K
  refine ⟨A,?_,hb,ha⟩
  intro x hx
  exact B.algebraMap_mem (⟨x,hx⟩ : L)

variable {B : Subalgebra K ℂ} (h : L ≤ B)
theorem eval_inclusion {ι : Type} (P : MvPolynomial ι L) (z : ι → ℂ) :
    eval₂Hom (algebraMap B ℂ) z (MvPolynomial.map (Subalgebra.inclusion h).toRingHom P) =
    eval₂Hom (algebraMap L ℂ) z P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [MvPolynomial.map_C,eval₂Hom_C,eval₂Hom_C]
      rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.map_X]; simp

open OMA.S_wp_hodge_conjecture SegreGraph

variable {s n k : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
def push {ι : Type} := MvPolynomial.map (σ:=ι) (Subalgebra.inclusion h).toRingHom

theorem zeros_push (T : Set (MvPolynomial (D s n) L)) :
    zeros (push h '' T) = zeros T := by
  ext z
  constructor
  · intro hz P hP
    rw [← eval_inclusion h]
    exact hz _ ⟨P,hP,rfl⟩
  · rintro hz _ ⟨P,hP,rfl⟩
    exact (eval_inclusion h P z).trans (hz P hP)

theorem pt_push (Q : MvPolynomial Bool L) (u b : ℂ) :
    Orbit.pt B u b (push h Q) = Orbit.pt L u b Q :=
  eval_inclusion h Q _

theorem moving_push (i : Fin (k+1)) (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L) :
    moving d i (push h '' T) (push h Q) = moving d i T Q := by
  unfold moving
  simp_rw [pt_push,zeros_push]

end MarkedComplex
end
-- Actual19

noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}
  {T : Set (MvPolynomial (D s n) L)} {Q : MvPolynomial Bool L}
  {Z : Set (HSpace s)} {G : HSpace s → HSpace n}

theorem graph_eq (sm : SmoothProj s j Z) (hg : lifted Z G j)
    (eq : ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
      (raw (base t a) z w ∈ zeros T ↔ projPt z ∈ Z ∧ projPt w = G (projPt z))) :
    pair d '' family (zeros T) t a = graph d Z G := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨v,w,nv,nw,rfl,h⟩,rfl⟩
    obtain ⟨hz,ew⟩ := (eq v nv w nw).mp h
    exact ⟨projPt v,hz,congrArg (enc d (projPt v)) ew.symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,w,nv,nw,rfl,ew⟩ := image_reps sm hg hx
    exact ⟨_,⟨v,w,nv,nw,rfl,(eq v nv w nw).mpr ⟨hx,ew⟩⟩,congrArg (enc d (projPt v)) ew⟩

theorem chart_near_hull (ht : Transcendental L t) (i : Fin (k+1))
    (hQ : Orbit.pt L t a Q = 0) (dq : deriv (fun b => Orbit.pt L t b Q) a ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (z : V k) :
    ∀ᶠ y in 𝓝 (Orbit.joint t a z), y ∈ moving d i T Q ↔
      y ∈ Orbit.hull L t a (normalized d i T t a) := by
  let p := fun y : Marked.D (Fin (k+1)) => (y (.inr false), y (.inr true))
  have cp : Continuous p := by unfold p; fun_prop
  have lim : Tendsto p (𝓝 (Orbit.joint t a z)) (𝓝 (a,t)) := cp.continuousAt
  filter_upwards [lim.eventually (exact_near d ht i T Q hQ dq)] with y hy
  have e : Orbit.joint (p y).2 (p y).1 (y ∘ Sum.inl) = y := by
    funext i; rcases i with i|(_|_) <;> rfl
  have h := hy (y ∘ Sum.inl)
  rw [e,normalized_eq d i T (p y).2 (p y).1 hom pure] at h
  exact h.symm


variable {K : IntermediateField ℚ ℂ} {B : Subalgebra K ℂ}

theorem affine_rank (ht : Transcendental B t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin B {t}) ℂ)
    (i : Fin (k+1)) {T : Set (MvPolynomial (D s n) B)} {Q : MvPolynomial Bool B}
    (hQ : Orbit.pt B t a Q = 0) (dq : deriv (fun b => Orbit.pt B t b Q) a ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (sx : CompactCharted k j (pair d '' family (zeros T) t a))
    {z : V k} (hz : z ∈ slice i (pair d '' family (zeros T) t a)) :
    JacobianAt j (Orbit.hull B t a (normalized d i T t a)) (Orbit.joint t a z) ∧
    ChartRank j (moving d i T Q) (Orbit.joint t a z) := by
  have dim := cone_dim sx hz
  obtain ⟨P,hP,sur⟩ := slice_rank sx hz
  obtain ⟨b,g,J,hg,ij,eg,mg⟩ := compact_strict sx hz
  obtain ⟨f,A,df,inj,eq,near⟩ := rise (t:=t) (a:=a) hg ij eg mg
  have h := normalized_eq d i T t a hom pure
  rw [← h] at hz hP near
  let S := normalized d i T t a
  have jac : JacobianAt j (Orbit.hull B t a S) (Orbit.joint t a z) := by
    refine ⟨dim,?_⟩
    exact Marked.ideal_hull ht ha S (Orbit.stable_polynomial (equations d i T))
      P hP z hz sur (plane Q) (plane_smooth Q).contDiffAt dq
      (plane_vanish hQ) (planeEq _ Q) (plane_eval Q)
      (by simp; omega) df inj eq near
  obtain ⟨r,hr,rs⟩ := jac.hull_rank
  refine ⟨jac,r,?_,rs⟩
  filter_upwards [chart_near_hull d ht i hQ dq hom pure z,hr] with y hy ry
  exact hy.trans ry

end MarkedComplex
end
-- Final19

noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s n k j : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t a : ℂ}
  {T : Set (MvPolynomial (D s n) L)} {Q : MvPolynomial Bool L}
  {Z : Set (HSpace s)} {G : HSpace s → HSpace n}

theorem total_rank (ht : Transcendental L t) (i : Fin (k+1))
    (hQ : Orbit.pt L t a Q = 0) (dq : deriv (fun b => Orbit.pt L t b Q) a ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (sx : CompactCharted k j (pair d '' family (zeros T) t a))
    {z : V k} (hz : z ∈ slice i (pair d '' family (zeros T) t a)) :
    ChartRank j (moving d i T Q) (Orbit.joint t a z) := by
  obtain ⟨B,h,hB,ha⟩ := frozen_extension ht
  have hq : Orbit.pt B t a (push h Q) = 0 := (pt_push h Q t a).trans hQ
  have de : deriv (fun b => Orbit.pt B t b (push h Q)) a ≠ 0 := by
    simp_rw [pt_push h Q]; exact dq
  have hom' : ∀ P ∈ push h '' T, ∃ e, P.IsHomogeneous e := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨e,he⟩ := hom p hp
    exact ⟨e,he.map _⟩
  have pure' : ∀ z ∈ zeros (push h '' T), ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w := by
    rw [zeros_push h T]; exact pure
  rw [← moving_push h d i T Q]
  rw [← zeros_push h T] at sx hz
  exact (affine_rank d hB ha i hq de hom' pure' sx hz).2

theorem regular_rank (ht : Transcendental L t) (i : Fin (k+1))
    (hQ : Orbit.pt L t a Q = 0) (dq : deriv (fun b => Orbit.pt L t b Q) a ≠ 0)
    (hom : ∀ P ∈ T, ∃ e, P.IsHomogeneous e)
    (pure : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
    (sm : SmoothProj s j Z)
    (reg : ∀ z : V s, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = G (projPt w))
    (eq : ∀ z : V s, z ≠ 0 → ∀ w : V n, w ≠ 0 →
      (raw (base t a) z w ∈ zeros T ↔ projPt z ∈ Z ∧ projPt w = G (projPt z)))
    {z : V k} (hz : z ∈ slice i (graph d Z G)) :
    ChartRank j (moving d i T Q) (Orbit.joint t a z) := by
  have hg : lifted Z G j := lifted_regular reg
  have sx := compact_graph d sm (continuous_lifted sm hg) hg
  rw [← graph_eq d sm hg eq] at sx hz
  exact total_rank d ht i hQ dq hom pure sx hz


end MarkedComplex
end
end

section
noncomputable section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph GraphAtlas Set Filter MvPolynomial
open scoped ContDiff Topology
variable {s n j : ℕ} {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ}
  {Z : Set (HSpace s)} {G : C(HSpace s,HSpace n)} {t : ℂ}

/-- A smooth regular map moves with its conjugates. No projective compactification
of a family over the parameter line is used. -/
theorem regular_motion (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (sm : SmoothProj s j Z) (cg : ContDiff ℝ ∞ G)
    (reg : ∀ z : V s, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = G (projPt w)) :
    ∃ (a : ℂ) (f : ℂ × HSpace s → HSpace n),
    ContDiff ℝ ∞ f ∧ (∀ x ∈ Z, f (t,x) = G x) ∧
    ∀ᶠ b : ℂ × ℂ in 𝓝 (t,a), ∀ τ : ℂ ≃+* ℂ,
      (∀ z : L, τ z = z.val) → τ t = b.1 → τ a = b.2 →
      ∀ y ∈ Z, ∃ w, w ≠ 0 ∧ projPt w ∈ G '' Z ∧ f (b.1,y) = projPt (τ ∘ w) := by
  classical
  let k := s*n+s+n
  let d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1) :=
    Fintype.equivOfCardEq (by simp [k]; ring)
  have lift : lifted Z G j := lifted_regular reg
  obtain ⟨a,E,he⟩ := graph_plane (G:=G) sm.1 reg ha
  obtain ⟨Q,hq,dq⟩ := build_plane ha a
  obtain ⟨T,hom,pure,eq⟩ := build_family (G:=G) E he
  have cent := graph_eq d sm lift eq
  obtain ⟨S,cS,cen,near⟩ :=
    graph_motion d T Q sm lift cg hom pure hq cent.symm.subset
      (fun i _ hz => regular_rank d ht i hq dq hom pure sm reg eq hz)
  exact ⟨a,image_motion d T Q sm lift hq dq eq S cS cen near⟩


end MarkedComplex
end
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1475
-- Denominator and rescaling calculations from @chrisneeley.
open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace ProjectiveLift

variable {n d a b m : ℕ} {X : Set (HSpace m)} {Y : Set (HSpace n)}
  {F : C(HSpace m,HSpace n)}
open GraphAtlas
lemma complex_deriv {f : HChartSpace d → Fin (n+1) → ℂ} {x : HChartSpace d}
    (df : DifferentiableAt ℝ f x)
    (lin : ∀ (v : HChartSpace d) (z : ℂ), fderiv ℝ f x (z • v) = z • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let L : HChartSpace d →L[ℂ] (Fin (n+1) → ℂ) :=
    { toFun := fderiv ℝ f x
      map_add' := map_add _
      map_smul' := fun z v => lin v z
      cont := (fderiv ℝ f x).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ df.hasFDerivAt
    (show L.restrictScalars ℝ = fderiv ℝ f x from rfl)).differentiableAt

lemma chart_linear {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0)
    (w : HChartSpace d) (z : ℂ) :
    fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • w)) =
      z • fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x w) := by
  have nz : g x ≠ 0 := fun e => hk (congrFun e k)
  have dc := chart_coord hg hk
  have dp := chart_proj hg nz
  have e := (coord_diff (diagonal hk)).hasFDerivAt.comp x dp.hasFDerivAt
  have h := e.fderiv
  rw [dc.fderiv_restrictScalars ℝ] at h
  change (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) (z • w) =
    z • (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) w
  rw [← h]
  exact map_smul (fderiv ℂ (coord k ∘ (projPt ∘ g)) x) z w

lemma local_lift {g : HChartSpace a → Fin (m+1) → ℂ} {x : HChartSpace a}
    {W : Set (HChartSpace a)} (hg : HolLiftInto X W g) (hx : x ∈ W)
    (alg : ProjAlg n Y) (into : MapsTo F X Y) (df : Differentiable ℝ F)
    {D : Set (HChartSpace b)} {p : HChartSpace b → Fin (n+1) → ℂ} {u : HChartSpace b}
    (hp : HolLiftInto Y D p) (hu : u ∈ D) (eq : F (projPt (g x)) = projPt (p u))
    (tan : ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
      fderiv ℝ F (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • v)) =
        fderiv ℝ (projPt ∘ p) u (z • w)) :
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)) := by
  obtain ⟨k,hk⟩ : ∃ k, p u k ≠ 0 := by
    by_contra! he
    exact (hp.2.2 u hu).1 (funext he)
  let A := F ∘ (projPt ∘ g)
  have he : A x = projPt (p u) := eq
  have nz : A x (k,k) ≠ 0 := he.symm ▸ diagonal hk
  have dg := chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1
  have dp := hp.2.1.differentiableAt (hp.1.mem_nhds hu)
  have da : DifferentiableAt ℝ A x := (df _).comp x dg
  refine ⟨coord k ∘ A,complex_deriv ((coord_diff nz).comp x da) ?_,?_⟩
  · intro v z
    obtain ⟨w,hw⟩ := tan v
    have h0 := hw 1
    simp only [one_smul] at h0
    rw [fderiv_comp x (coord_diff nz) da,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,he]
    dsimp only [A]
    rw [fderiv_comp x (df _) dg,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        Function.comp_apply,hw z,h0]
    exact chart_linear dp hk w z
  · obtain ⟨_,_,describe⟩ := alg
    have cont : ContinuousAt (fun y => A y (k,k)) x :=
      (continuous_apply (k,k)).continuousAt.comp da.continuousAt
    filter_upwards [cont.eventually_ne nz,hg.1.mem_nhds hx] with y hy hyW
    obtain ⟨z,hz,ez,_⟩ := (describe (A y)).mp (into (hg.2.2 y hyW).2)
    change coord k (A y) ≠ 0 ∧ projPt (coord k (A y)) = A y
    rw [← ez] at hy ⊢
    have h := nonzero_at hy
    exact ⟨by rw [normalize h];exact smul_ne_zero (inv_ne_zero h) hz,normalize_point h⟩

end ProjectiveLift
end

section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture SegreGraph Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s j n b : ℕ} {Z : Set (HSpace s)} {Y : Set (HSpace n)} {G : C(HSpace s,HSpace n)}

theorem regular_of_tangent (sy : SmoothProj n b Y) (sz : SmoothProj s j Z)
    (into : MapsTo G Z Y) (smooth : ∀ l : ℕ, ContDiff ℝ l G)
    (hol : ∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto Y (d := b) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace b, ∀ z : ℂ,
          fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) :
    ∀ z : V s, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = G (projPt w) := by
  apply holomorphic_maps_are_regular s n j Z G ⟨GraphAtlas.projective_compact sz.1,sz.2⟩
  intro W g hg x hx
  obtain ⟨D,p,u,hp,hu,eq,tan⟩ := hol W g hg x hx
  exact ProjectiveLift.local_lift hg hx sy.1 into ((smooth 1).differentiable (by simp))
    hp hu eq tan


end MarkedComplex
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2_H1_R1.H1 := by
  intro t K L ht ha n j Y sy s Z G sz into smooth hol
  exact MarkedComplex.regular_motion (G:=G) ht ha sz (contDiff_infty.mpr smooth)
    (MarkedComplex.regular_of_tangent sy sz into smooth hol)
