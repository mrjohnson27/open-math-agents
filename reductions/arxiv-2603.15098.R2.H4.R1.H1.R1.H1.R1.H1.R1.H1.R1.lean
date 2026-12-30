import OMAReductions.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1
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
section J
open al
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aEe (γ:ℝ->ℂ) (hc:Continuous γ) (hn: ∀ t,‖γ t‖ = 1) (rR:Function.Periodic γ 1) (hi:InjOn γ (Ico (0:ℝ) 1)) (bc: ∃ a,γ a=1) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 let lX (a:ℝ) (reverse:Bool) (t:ℝ):ℝ:=
  if reverse then a+(1 - t) else a+t
 ∃ (a:ℝ) (reverse:Bool) (q:ℝ->ℝ),Continuous q∧q 0=0∧q 1=1 ∧
   StrictMonoOn q (Icc (0:ℝ) 1) ∧
   ∀ t,γ (lX a reverse t)=b6 (q t:ℂ):=by
 intro eR b6 lX
 have pU: ∀ (z:ℂ),‖b6 z‖ = Real.exp (-z.im):=@pU
 obtain ⟨a,ha⟩:=bc
 let z:ℝ->ℂ:=fun t=>γ (a+t)
 have hz:Continuous z:=hc.comp (continuous_const.add continuous_id)
 have hz0:z 0=1:=by simpa only [z,add_zero] using ha
 obtain ⟨q,hq,hq0,bd,s7⟩:=aD9 z hz
  (fun t=>hn (a+t)) (XX rR a) (a8l rR hi a)
 have hp (t:ℝ):z t=b6 (q t:ℂ):=by
  apply XE (hn (a+t))
   (by rw [pU];simp)
  rw [qK,Complex.ofReal_re,bd t,hz0,div_one]
 rcases s7 with ⟨hm,hq1⟩ | ⟨hm,hq1⟩
 ·exact ⟨a,false,q,hq,hq0,hq1,hm,hp⟩
 ·let r:ℝ->ℝ:=fun t=>q (1 - t)+1
  have hr0:r 0=0:=by simp only [r,sub_zero,hq1,neg_add_cancel]
  have hr1:r 1=1:=by simp only [r,sub_self,hq0,zero_add]
  have hrm:StrictMonoOn r (Icc (0:ℝ) 1):=by
   intro s hs t ht hst
   dsimp only [r]
   have ht':1 - t∈Icc (0:ℝ) 1:=⟨by linarith [ht.2],by linarith [ht.1]⟩
   have hs':1 - s∈Icc (0:ℝ) 1:=⟨by linarith [hs.2],by linarith [hs.1]⟩
   have hh:q (1 - s)<q (1 - t):=hm ht' hs' (by linarith)
   exact add_lt_add_of_lt_of_le hh le_rfl
  refine ⟨a,true,r,(hq.comp (continuous_const.sub continuous_id)).add continuous_const,
   hr0,hr1,hrm,?_⟩
  intro t
  change z (1 - t)=b6 (r t:ℂ)
  rw [hp]
  apply XE
   (by rw [pU];simp)
   (by rw [pU];simp)
  rw [qK,qK,Complex.ofReal_re,Complex.ofReal_re]
  have bK:((1:ℝ):UnitAddCircle)=0:=
   (ll 1 1 0).mpr ⟨1,by norm_num⟩
  simp only [r,AddCircle.coe_add,bK,add_zero]
end J
section J
open scoped Classical
lemma aqO (f:ℝ->ℝ) (a:ℝ) (reverse:Bool) (t:ℝ) :
 let lX (a:ℝ) (reverse:Bool) (t:ℝ):ℝ:=
  if reverse then a+(1 - t) else a+t
 |deriv (f∘lX a reverse) t| = |deriv f (lX a reverse t)|:=by
 intro lX
 cases reverse
 ·exact congrArg abs (deriv_comp_const_add f a t)
 ·change |deriv (fun s=>(fun x=>f (a+x)) (1 - s)) t| = _
  rw [deriv_comp_const_sub (fun x=>f (a+x)) 1 t,abs_neg,deriv_comp_const_add]
  rfl
end J
lemma bcB {f:ℝ->ℝ} (hp:Function.Periodic f 1) :
  Function.Periodic (deriv f) 1:=by
 intro t
 rw [← deriv_comp_add_const]
 exact congrArg (fun g:ℝ->ℝ=>deriv g t) (funext hp)
lemma a1O (φ dφ v dv:ℝ->ℝ) (hφ: ∀ x∈uIcc (0:ℝ) 1,HasDerivAt φ (dφ x) x) (hv: ∀ x∈uIcc (0:ℝ) 1,HasDerivAt v (dv x) x) (lP:IntervalIntegrable dφ volume 0 1) (hdv:IntervalIntegrable dv volume 0 1) :
 let x9 (φ dφ v:ℝ->ℝ):ℝ:=
  φ 1*v 1 - φ 0*v 0 - ∫ x in (0:ℝ)..1,dφ x*v x
 x9 φ dφ v = ∫ x in (0:ℝ)..1,φ x*dv x:=by
 intro x9
 exact (intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ hv lP hdv).symm
set_option maxHeartbeats 480000 in
lemma a1Q (φ dφ u v:ℝ->ℝ) (hφ:φ 1=φ 0) (kN:u 1 - u 0=v 1 - v 0) (hu:ContinuousOn u (Icc (0:ℝ) 1)) (hv:ContinuousOn v (Icc (0:ℝ) 1)) (lP:IntervalIntegrable dφ volume 0 1) (δ:ℝ) (iW: ∀ x∈Icc (0:ℝ) 1,|u x - v x| ≤ δ) :
 let x9 (φ dφ v:ℝ->ℝ):ℝ:=
  φ 1*v 1 - φ 0*v 0 - ∫ x in (0:ℝ)..1,dφ x*v x
 |x9 φ dφ u - x9 φ dφ v| ≤
   δ * ∫ x in (0:ℝ)..1,|dφ x|:=by
 intro x9
 have hu':ContinuousOn u (uIcc (0:ℝ) 1):=by
  simpa only [uIcc_of_le zero_le_one] using hu
 have hv':ContinuousOn v (uIcc (0:ℝ) 1):=by
  simpa only [uIcc_of_le zero_le_one] using hv
 have hdu:=lP.mul_continuousOn hu'
 have hdv:=lP.mul_continuousOn hv'
 have hi:(∫ x in (0:ℝ)..1,dφ x*(u x - v x)) =
   (∫ x in (0:ℝ)..1,dφ x*u x) - ∫ x in (0:ℝ)..1,dφ x*v x:=by
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub hdu hdv
 have he:x9 φ dφ u - x9 φ dφ v =
   -(∫ x in (0:ℝ)..1,dφ x*(u x - v x)):=by
  unfold x9
  rw [hi,hφ]
  have hp:=congrArg (fun t:ℝ=>φ 0*t) kN
  nlinarith only [hp]
 have hw:IntervalIntegrable (fun x=>δ * |dφ x|) volume 0 1:=by
  simpa only [Real.norm_eq_abs] using lP.norm.const_mul δ
 have hb: ‖∫ x in (0:ℝ)..1,dφ x*(u x - v x)‖ ≤
   ∫ x in (0:ℝ)..1,δ * |dφ x|:=by
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hw
  apply Eventually.of_forall
  intro x hx
  simp only [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (iW x ⟨hx.1.le,hx.2⟩) (abs_nonneg _)).trans_eq
   (mul_comm _ _)
 rw [he,abs_neg]
 simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul] using hb
lemma aZq (q:ℝ ≃o ℝ) (hq0:q 0=0) (hq1:q 1=1) (φ dφ:ℝ->ℝ) (hφ: ∀ x,HasDerivAt φ (dφ x) x) (lP:Continuous dφ) (a:UnitAddCircle) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 (∫ x in (0:ℝ)..1,dφ x*(⌊q x - cP a⌋: ℝ)) =
   φ 0 - φ (q.symm (cP a)):=by
 intro cP
 let t:=q.symm (cP a)
 have ht:t∈Icc (0:ℝ) 1:=by
  constructor
  ·apply q.le_iff_le.mp
   simpa only [hq0,t,q.apply_symm_apply] using (js a).1
  ·apply q.le_iff_le.mp
   simpa only [hq1,t,q.apply_symm_apply] using (js a).2.le
 have he:(fun x=>dφ x*(⌊q x - cP a⌋: ℝ))=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
   (fun x => -((Iic t).indicator dφ x)):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
   (volume.restrict (Ioc (0:ℝ) 1)).ae_ne 1,
   (volume.restrict (Ioc (0:ℝ) 1)).ae_ne t] with x hx hx1 hxt
  have bku:0<q x:=by simpa only [hq0] using q.strictMono hx.1
  have bkv:q x<1:=by
   simpa only [hq1] using q.strictMono (lt_of_le_of_ne hx.2 hx1)
  by_cases hlt:x<t
  ·have hqt:q x<cP a:=by
    simpa only [t,q.apply_symm_apply] using q.strictMono hlt
   have q0: ⌊q x - cP a⌋ = (-1:ℤ):=by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num
    ·linarith [(js a).2]
    ·linarith
   simp only [q0,Int.cast_neg,Int.cast_one,mul_neg,mul_one,
    indicator_of_mem (show x∈Iic t from hlt.le)]
  ·have htx:t<x:=lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxt)
   have hqt:cP a<q x:=by
    simpa only [t,q.apply_symm_apply] using q.strictMono htx
   have q0: ⌊q x - cP a⌋ = (0:ℤ):=by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num
    ·linarith
    ·linarith [(js a).1]
   simp only [q0,Int.cast_zero,mul_zero,
    indicator_of_notMem (show x∉Iic t from not_le_of_gt htx),neg_zero]
 have hEq:(∫ x in (0:ℝ)..1,dφ x*(⌊q x - cP a⌋: ℝ)) =
   -(∫ x in (0:ℝ)..t,dφ x):=by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_congr_ae he,integral_neg,
   ← intervalIntegral.integral_of_le zero_le_one]
  exact congrArg Neg.neg (intervalIntegral.integral_indicator (f:=dφ) (μ:=volume) ht)
 rw [hEq,intervalIntegral.integral_eq_sub_of_hasDerivAt
  (fun x _=>hφ x) (lP.intervalIntegrable 0 t)]
 ring
set_option maxHeartbeats 480000 in
lemma aYT (β:ProbabilityMeasure UnitAddCircle) (q:ℝ ≃o ℝ) (hq0:q 0=0) (hq1:q 1=1) (dφ:ℝ->ℝ) (lP:Continuous dφ) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 Integrable (fun p:ℝ × UnitAddCircle=>dφ p.1*(⌊q p.1 - cP p.2⌋: ℝ))
   ((volume.restrict (Ioc (0:ℝ) 1)).prod (β:Measure UnitAddCircle)):=by
 intro cP
 have uo:Measurable (fun p:ℝ × UnitAddCircle=>(⌊q p.1 - cP p.2⌋: ℝ)):=
  (measurable_of_countable (fun n:ℤ=>(n:ℝ))).comp
   ((q.continuous.measurable.comp measurable_fst).sub
    (pA.comp measurable_snd)).floor
 obtain ⟨C,hC⟩:=(isCompact_Icc:IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn lP.continuousOn
 have hC0:0≤C:=(norm_nonneg (dφ 0)).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
 have fh: ∀ᵐ p:ℝ × UnitAddCircle
   ∂((volume.restrict (Ioc (0:ℝ) 1)).prod (β:Measure UnitAddCircle)),
   p.1∈Ioc (0:ℝ) 1:=by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
  exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx=>Eventually.of_forall fun _=>hx
 apply Integrable.of_bound ((lP.measurable.comp measurable_fst).mul uo).aestronglyMeasurable
  (C*3)
 filter_upwards [fh] with p hp
 have hq:q p.1∈Icc (0:ℝ) 1:=by
  constructor
  ·simpa only [hq0] using q.monotone hp.1.le
  ·simpa only [hq1] using q.monotone hp.2
 have en: |(⌊q p.1 - cP p.2⌋: ℝ)| ≤ 3:=by
  have hb:=PC (q p.1) p.2
  have ug: |q p.1| ≤ 1:=abs_le.mpr ⟨by linarith [hq.1],hq.2⟩
  linarith
 change ‖dφ p.1*(⌊q p.1 - cP p.2⌋: ℝ)‖ ≤ C*3
 rw [norm_mul,Real.norm_eq_abs (⌊q p.1 - cP p.2⌋: ℝ)]
 exact mul_le_mul (hC p.1 ⟨hp.1.le,hp.2⟩) en (abs_nonneg _) hC0
lemma a1P (β:ProbabilityMeasure UnitAddCircle) (q:ℝ ≃o ℝ) (hq0:q 0=0) (hq1:q 1=1) (φ dφ:ℝ->ℝ) (hφ: ∀ x,HasDerivAt φ (dφ x) x) (lP:Continuous dφ) (kN:φ 1=φ 0) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let l4 (β:ProbabilityMeasure UnitAddCircle) (x:ℝ):ℝ:=
  ∫ a,(⌊x - cP a⌋: ℝ) ∂(β:Measure UnitAddCircle)
 let x9 (φ dφ v:ℝ->ℝ):ℝ:=
  φ 1*v 1 - φ 0*v 0 - ∫ x in (0:ℝ)..1,dφ x*v x
 x9 φ dφ (l4 β∘q) =
   ∫ a,φ (q.symm (cP a)) ∂(β:Measure UnitAddCircle):=by
 intro cP l4 x9
 have hF:=aYT β q hq0 hq1 dφ lP
 have hc:Continuous φ:=continuous_iff_continuousAt.mpr fun x=>(hφ x).continuousAt
 obtain ⟨C,hC⟩:=(isCompact_Icc:IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
 have ht (a:UnitAddCircle):q.symm (cP a)∈Icc (0:ℝ) 1:=by
  constructor
  ·apply q.le_iff_le.mp
   simpa only [hq0,q.apply_symm_apply] using (js a).1
  ·apply q.le_iff_le.mp
   simpa only [hq1,q.apply_symm_apply] using (js a).2.le
 have hi:Integrable (fun a:UnitAddCircle=>φ (q.symm (cP a)))
   (β:Measure UnitAddCircle):=by
  apply Integrable.of_bound (hc.measurable.comp
   (q.symm.continuous.measurable.comp pA)).aestronglyMeasurable C
  exact Eventually.of_forall fun a=>hC _ (ht a)
 have kz:(∫ x in (0:ℝ)..1,dφ x*l4 β (q x)) =
   ∫ a,φ 0 - φ (q.symm (cP a)) ∂(β:Measure UnitAddCircle):=by
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
   _ = ∫ x,∫ a,dφ x*(⌊q x - cP a⌋: ℝ)
     ∂(β:Measure UnitAddCircle) ∂(volume.restrict (Ioc (0:ℝ) 1)):=by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change dφ x*(∫ a,(⌊q x - cP a⌋: ℝ) ∂(β:Measure UnitAddCircle))=_
    exact (integral_const_mul (dφ x) (fun a=>(⌊q x - cP a⌋: ℝ))).symm
   _ = ∫ a,∫ x,dφ x*(⌊q x - cP a⌋: ℝ)
     ∂(volume.restrict (Ioc (0:ℝ) 1)) ∂(β:Measure UnitAddCircle):=
    integral_integral_swap hF
   _=_:=by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
     aZq q hq0 hq1 φ dφ hφ lP a
 have hb:l4 β 1=l4 β 0+1:=by
  simpa only [zero_add] using aaI β 0
 unfold x9
 simp only [Function.comp_apply,hq0,hq1]
 rw [kN,kz,integral_sub (integrable_const (φ 0)) hi,integral_const]
 simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
 rw [hb]
 ring
section J
open al
lemma Iv :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (K:Set C(unitInterval,ℂ)),
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 Measurable (fun γ:K=>bS (γ.val 0)):=by
 intro gMpath gPath K
 intro bS
 exact Iz.comp ((continuous_eval_const 0).comp continuous_subtype_val).measurable
lemma ayW {γ:C(unitInterval,ℂ)} :
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 ∀ (hγ:γ∈bH) {w:ℂ} (hw: ‖w‖ = 1),w∈range γ ↔ γ 0=w:=by
 intro bH hγ w hw
 constructor
 ·rintro ⟨t,ht⟩
  by_cases h0:t=0
  ·simpa only [h0] using ht
  by_cases h1:t=1
  ·rw [h1,hγ.2.2.1] at ht
   have hh:=hw
   rw [← ht,norm_zero] at hh
   norm_num at hh
  ·have hlt:=hγ.2.2.2 t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
    lt_of_le_of_ne (unitInterval.le_one t) h1⟩
   rw [ht,hw] at hlt
   exact (lt_irrefl _ hlt).elim
 ·intro h
  exact ⟨0,h⟩
set_option maxHeartbeats 480000 in
lemma avk :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (K:Set C(unitInterval,ℂ)),
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 let j5 (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure K) :
   ProbabilityMeasure UnitAddCircle:=η.map (f:=fun γ:K=>bS (γ.val 0)) (Iz.comp ((continuous_eval_const 0).comp continuous_subtype_val).measurable).aemeasurable
 ∀ (hKS:K⊆bH) (η:ProbabilityMeasure K) [NullSingletonClass (j5 K η:Measure UnitAddCircle)] (x:ℝ),∀ᵐ γ:K ∂(η:Measure K),b6 (x:ℂ)∉range γ.val:=by
 intro gMpath gPath K
 intro bS eR bH b6 j5 hKS η _ x
 have pU: ∀ (z:ℂ),‖b6 z‖ = Real.exp (-z.im):=@pU
 have qK: ∀ (z:ℂ),bS (b6 z)=(z.re:UnitAddCircle):=@qK
 have Iv: ∀ (K:Set C(unitInterval,ℂ)),Measurable (fun γ:K=>bS (γ.val 0)):=@Iv
 have ayW: ∀ {γ:C(unitInterval,ℂ)} (hγ:γ∈bH) {w:ℂ} (hw: ‖w‖ = 1),w∈range γ ↔ γ 0=w:=@ayW
 have dK:(η:Measure K) ((fun γ:K=>bS (γ.val 0)) ⁻¹'
   {(x:UnitAddCircle)})=0:=by
  rw [← ProbabilityMeasure.map_apply' η (Iv K).aemeasurable
   (measurableSet_singleton (x:UnitAddCircle))]
  change (j5 K η:Measure UnitAddCircle) {(x:UnitAddCircle)}=0
  exact measure_singleton _
 have ha: ∀ᵐ γ:K ∂(η:Measure K),bS (γ.val 0)≠(x:UnitAddCircle):=
  by
   apply ae_iff.mpr
   have hs:{γ:K | ¬ bS (γ.val 0)≠(x:UnitAddCircle)} =
     ((fun γ:K=>bS (γ.val 0)) ⁻¹' {(x:UnitAddCircle)}):=by
    ext γ
    simp only [mem_ofPred_eq,not_not,mem_preimage,mem_singleton_iff]
   rw [hs]
   exact dK
 filter_upwards [ha] with γ hγ hh
 have hw: ‖b6 (x:ℂ)‖ = 1:=by
  simp only [pU,Complex.ofReal_im,neg_zero,Real.exp_zero]
 have he:=(ayW (hKS γ.property) hw).mp hh
 apply hγ
 rw [he,qK,Complex.ofReal_re]
end J
set_option maxHeartbeats 480000 in
lemma bfV (β:ProbabilityMeasure UnitAddCircle) [NullSingletonClass (β:Measure UnitAddCircle)] (q:ℝ ≃o ℝ) (hq0:q 0=0) (hq1:q 1=1) (φ dφ u du:ℝ->ℝ) (hφ: ∀ x,HasDerivAt φ (dφ x) x) (lP:Continuous dφ) (MP:φ 1=φ 0) (hu: ∀ x∈uIcc (0:ℝ) 1,HasDerivAt u (du x) x) (hdu:IntervalIntegrable du volume 0 1) (U1:u 1=u 0+1) (δ c:ℝ) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let l4 (β:ProbabilityMeasure UnitAddCircle) (x:ℝ):ℝ:=
  ∫ a,(⌊x - cP a⌋: ℝ) ∂(β:Measure UnitAddCircle)
 ∀ (iW: ∀ x∈Icc (0:ℝ) 1,|u x - l4 β (q x)| ≤ δ) (lT: ∀ᵐ a:UnitAddCircle ∂(β:Measure UnitAddCircle),
   c≤φ (q.symm (cP a))),c≤(∫ x in (0:ℝ)..1,φ x*du x)+δ * ∫ x in (0:ℝ)..1,|dφ x|:=by
 intro cP l4 iW lT
 have js: ∀ (θ:UnitAddCircle),cP θ∈Ico (0:ℝ) 1:=@js
 have pA:Measurable cP:=@pA
 have awW: ∀ (β:ProbabilityMeasure UnitAddCircle) [NullSingletonClass (β:Measure UnitAddCircle)],Continuous (l4 β):=@awW
 have aaI: ∀ (β:ProbabilityMeasure UnitAddCircle) (x:ℝ),l4 β (x+1)=l4 β x+1:=@aaI
 let x9 (φ dφ v:ℝ->ℝ):ℝ:=
  φ 1*v 1 - φ 0*v 0 - ∫ x in (0:ℝ)..1,dφ x*v x
 have a1O: ∀ (φ dφ v dv:ℝ->ℝ) (hφ: ∀ x∈uIcc (0:ℝ) 1,HasDerivAt φ (dφ x) x) (hv: ∀ x∈uIcc (0:ℝ) 1,HasDerivAt v (dv x) x) (lP:IntervalIntegrable dφ volume 0 1) (hdv:IntervalIntegrable dv volume 0 1),x9 φ dφ v = ∫ x in (0:ℝ)..1,φ x*dv x:=@a1O
 have a1Q: ∀ (φ dφ u v:ℝ->ℝ) (hφ:φ 1=φ 0) (kN:u 1 - u 0=v 1 - v 0) (hu:ContinuousOn u (Icc (0:ℝ) 1)) (hv:ContinuousOn v (Icc (0:ℝ) 1)) (lP:IntervalIntegrable dφ volume 0 1) (δ:ℝ) (iW: ∀ x∈Icc (0:ℝ) 1,|u x - v x| ≤ δ),|x9 φ dφ u - x9 φ dφ v| ≤ δ * ∫ x in (0:ℝ)..1,|dφ x|:=@a1Q
 have a1P: ∀ (β:ProbabilityMeasure UnitAddCircle) (q:ℝ ≃o ℝ) (hq0:q 0=0) (hq1:q 1=1) (φ dφ:ℝ->ℝ) (hφ: ∀ x,HasDerivAt φ (dφ x) x) (lP:Continuous dφ) (kN:φ 1=φ 0),x9 φ dφ (l4 β∘q) = ∫ a,φ (q.symm (cP a)) ∂(β:Measure UnitAddCircle):=@a1P
 have aiA:Continuous φ:=continuous_iff_continuousAt.mpr fun x=>(hφ x).continuousAt
 obtain ⟨C,hC⟩:=(isCompact_Icc:IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
  aiA.continuousOn
 have hi:Integrable (fun a:UnitAddCircle=>φ (q.symm (cP a)))
   (β:Measure UnitAddCircle):=by
  apply Integrable.of_bound (aiA.measurable.comp
   (q.symm.continuous.measurable.comp pA)).aestronglyMeasurable C
  apply Eventually.of_forall
  intro a
  apply hC
  constructor
  ·apply q.le_iff_le.mp
   simpa only [Function.comp_apply,hq0,q.apply_symm_apply] using (js a).1
  ·apply q.le_iff_le.mp
   simpa only [Function.comp_apply,hq1,q.apply_symm_apply] using (js a).2.le
 have hc:c ≤ ∫ a,φ (q.symm (cP a)) ∂(β:Measure UnitAddCircle):=by
  calc
   c = ∫ _a:UnitAddCircle,c ∂(β:Measure UnitAddCircle):=by simp
   _≤_:=integral_mono_ae (integrable_const c) hi lT
 have huc:ContinuousOn u (Icc (0:ℝ) 1):=by
  intro x hx
  exact (hu x (by simpa only [uIcc_of_le zero_le_one] using hx)).continuousAt.continuousWithinAt
 have U4:l4 β (q 1)=l4 β (q 0)+1:=by
  simpa only [hq0,hq1,zero_add] using aaI β 0
 have vQ:u 1 - u 0=(l4 β∘q) 1 - (l4 β∘q) 0:=by
  simp only [Function.comp_apply]
  rw [U1,U4]
  ring
 have hs:=a1Q φ dφ u (l4 β∘q) MP vQ
  huc ((awW β).comp q.continuous).continuousOn
  (lP.intervalIntegrable 0 1) δ iW
 rw [a1O φ dφ u du (fun x _=>hφ x) hu
  (lP.intervalIntegrable 0 1) hdu,
  a1P β q hq0 hq1 φ dφ hφ lP MP] at hs
 linarith [neg_abs_le ((∫ x in (0:ℝ)..1,φ x*du x) -
  ∫ a,φ (q.symm (cP a)) ∂(β:Measure UnitAddCircle))]
section J
open al
lemma afk (G:Set Sphere) (π:Sphere->Sphere) (hπ:Continuous π) (au:IsClosedMap π) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔ x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H J:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G) (il:π '' (((↑):ℂ->Sphere) '' ag H) =
   ((↑):ℂ->Sphere) '' ag J),frontier (((↑):ℂ->Sphere) '' ag J) =
   π '' (((↑):ℂ->Sphere) '' frontier (ag H)):=by
 intro ag aV il
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 rw [← il]
 rw [Lk π hπ
  (((↑):ℂ->Sphere) '' ag H)
  (OnePoint.isOpen_image_coe.mpr (b2 H))
  (AX G π hπ au ar hr H aV)
  (au _ isClosed_closure)
  (tB G π ar hr H aV),
  qQ]
end J
section J
open al
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma avL :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (A:Set C(unitInterval,Sphere)) (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure A) (F:C(Sphere,ℂ)) (f:A->K) (hf:Measurable f) (bn: ∀ γ:A,(f γ).val=F.comp γ.val),
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let EK (η:ProbabilityMeasure C(unitInterval,ℂ)):ProbabilityMeasure UnitAddCircle:=
  η.map (f:=fun γ:C(unitInterval,ℂ)=>bS (γ 0)) (Iz.comp (continuous_eval_const 0).measurable).aemeasurable
 let BS [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] (η:ProbabilityMeasure C(unitInterval,Sphere)) (F:C(Sphere,ℂ)) :
   ProbabilityMeasure C(unitInterval,ℂ):=η.map F.continuous_postcomp.measurable.aemeasurable
 let j5 (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure K) :
   ProbabilityMeasure UnitAddCircle:=η.map (f:=fun γ:K=>bS (γ.val 0)) (Iz.comp ((continuous_eval_const 0).comp continuous_subtype_val).measurable).aemeasurable
 j5 K (η.map hf.aemeasurable) =
   EK (BS (η.map measurable_subtype_coe.aemeasurable) F):=by
 intro gMpath gPath A K η F f hf bn
 intro bS EK BS j5
 apply ProbabilityMeasure.toMeasure_injective
 simp only [j5,EK,BS,
  ProbabilityMeasure.toMeasure_map]
 rw [Measure.map_map (Iv K) hf,
  Measure.map_map Xj F.continuous_postcomp.measurable,
  Measure.map_map (Xj.comp F.continuous_postcomp.measurable)
   measurable_subtype_coe]
 apply Measure.map_congr
 exact Eventually.of_forall (fun γ=>by simp only [Function.comp_apply,bn γ,ContinuousMap.comp_apply])
end J
section J
open al
open scoped ComplexConjugate ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma avK :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (J:ℂ ≃ₜ ℂ) {b:Sphere},
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 let j5 (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure K) :
   ProbabilityMeasure UnitAddCircle:=η.map (f:=fun γ:K=>bS (γ.val 0)) (Iz.comp ((continuous_eval_const 0).comp continuous_subtype_val).measurable).aemeasurable
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag J) (A:Set C(unitInterval,Sphere)) (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure A) (hAS:A⊆mU (((↑):ℂ->Sphere) '' ag J) b) (F:C(Sphere,ℂ)) (hF:EqOn F (kp J b)
   (closure (((↑):ℂ->Sphere) '' ag J))) (f:A->K) (hf:Measurable f) (bn: ∀ γ:A,(f γ).val=F.comp γ.val) (cv: ∀ x∈frontier (((↑):ℂ->Sphere) '' ag J),
   cp (η.map measurable_subtype_coe.aemeasurable) x=0),NullSingletonClass (j5 K (η.map hf.aemeasurable):Measure UnitAddCircle):=by
 intro gMet gMpath gPath J b
 intro bS ag cp mU m4 n2 kp j5 hb A K η hAS F hF f hf bn cv
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 refine (congrArg (fun ν:ProbabilityMeasure UnitAddCircle=>NullSingletonClass (ν:Measure UnitAddCircle)) (avL A K η F f hf bn)).mpr ?_
 apply atz J hb F hF (η.map measurable_subtype_coe.aemeasurable) _ cv
 rw [ProbabilityMeasure.toMeasure_map]
 apply (ae_map_iff measurable_subtype_coe.aemeasurable (Xh _ (OnePoint.isOpen_image_coe.mpr (b2 J)) b)).mpr
 exact Eventually.of_forall fun γ=>hAS γ.property
end J
section J
open al
open scoped ComplexConjugate
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
omit [BorelSpace C(unitInterval,Sphere)] in
set_option maxHeartbeats 480000 in
lemma avM :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (J:ℂ ≃ₜ ℂ) {b:Sphere},
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 let sD (K:ℂ ≃ₜ ℂ) (b:Sphere) (θ:UnitAddCircle):Sphere:=
  ((K (m4 (-n2 K b) (eR θ)):ℂ):Sphere)
 let j5 (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure K) :
   ProbabilityMeasure UnitAddCircle:=η.map (f:=fun γ:K=>bS (γ.val 0)) (Iz.comp ((continuous_eval_const 0).comp continuous_subtype_val).measurable).aemeasurable
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag J) (A:Set C(unitInterval,Sphere)) (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure A) (hAS:A⊆mU (((↑):ℂ->Sphere) '' ag J) b) (F:C(Sphere,ℂ)) (hF:EqOn F (kp J b)
   (closure (((↑):ℂ->Sphere) '' ag J))) (f:A->K) (hf:Measurable f) (bn: ∀ γ:A,(f γ).val=F.comp γ.val) (ψ:Sphere->ℝ) (hψ:Measurable ψ) (c:ℝ) (hgate: ∀ᵐ γ:A ∂(η:Measure A),c≤ψ (γ.val 0)),∀ᵐ θ:UnitAddCircle ∂(j5 K (η.map hf.aemeasurable):Measure UnitAddCircle),
   c≤ψ (sD J b θ):=by
 intro gBorel gBor gMpath gPath J b
 intro bS ag mU m4 eR n2 kp sD j5 hb A K η hAS F hF f hf bn ψ hψ c hgate
 have atB: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) {x:Sphere} (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),sD K b (bS (kp K b x))=x:=@atB
 have awZ: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K),Continuous (sD K b):=@awZ
 have Iv: ∀ (K:Set C(unitInterval,ℂ)),Measurable (fun γ:K=>bS (γ.val 0)):=@Iv
 have hm:Measurable (fun θ=>ψ (sD J b θ)):=
  hψ.comp (awZ J hb).measurable
 have hs:=measurableSet_le (measurable_const (a:=c)) hm
 unfold j5;rw [ProbabilityMeasure.toMeasure_map]
 apply (ae_map_iff (Iv K).aemeasurable hs).mpr
 rw [ProbabilityMeasure.toMeasure_map]
 apply (ae_map_iff hf.aemeasurable (hs.preimage (Iv K))).mpr
 filter_upwards [hgate] with γ hγ
 change c≤ψ (sD J b (bS ((f γ).val 0)))
 rw [bn γ,ContinuousMap.comp_apply]
 change c≤ψ (sD J b (bS (F (γ.val ⊥))))
 rw [hF (frontier_subset_closure (hAS γ.property).2.1),
  atB J hb (hAS γ.property).2.1]
 exact hγ
end J
section J
open al
open scoped Classical
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] in
lemma a9p :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {G U:Set Sphere} (e:G ≃ₜ U) (y₀:Sphere) (π:Sphere->Sphere) (he: ∀ x:G,(e x).val=π x.val) {x:Sphere} (hx:x∈G),
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 c1 e y₀ (π x)=x:=by
 intro gMet G U e y₀ π he x hx
 intro c1
 have hp:π x∈U:=(he ⟨x,hx⟩) ▸ (e ⟨x,hx⟩).property
 have hh:(⟨π x,hp⟩:U)=e ⟨x,hx⟩:=Subtype.ext (he ⟨x,hx⟩).symm
 simp only [c1,dif_pos hp,hh,e.symm_apply_apply]
end J
section J
open al
open scoped Classical
lemma a7k (a:ℝ) (reverse:Bool) :
 let lX (a:ℝ) (reverse:Bool) (t:ℝ):ℝ:=
  if reverse then a+(1 - t) else a+t
 Surjective (lX a reverse):=by
 intro lX
 intro t
 cases reverse
 ·exact ⟨t - a,by dsimp [lX];ring⟩
 ·exact ⟨1+a - t,by dsimp [lX];ring⟩
end J
section J
open al
open scoped NNReal
lemma a3k {G:Set Sphere} (hG:IsOpen G) :
 let kY (G:Set Sphere):={z:ℂ // (z:Sphere)∈G}
 let va (G:Set Sphere):=C(kY G,ℂ) × (ℂ × ℝ≥0)
 SecondCountableTopology (va G):=by
 intro kY va
 let:LocallyCompactSpace (kY G):=
  (hG.preimage OnePoint.continuous_coe).locallyCompactSpace
 infer_instance
lemma aw1 {G:Set Sphere} :
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let kY (G:Set Sphere):={z:ℂ // (z:Sphere)∈G}
 let va (G:Set Sphere):=C(kY G,ℂ) × (ℂ × ℝ≥0)
 let abp {G:Set Sphere} (γ:C(unitInterval,kY G))
  (p:va G):Pc:=(p.1.comp γ,p.2)
 ∀ (γ:C(unitInterval,kY G)),Continuous (abp γ):=by
 intro Pc kY va abp γ
 exact ((ContinuousMap.continuous_precomp γ).comp continuous_fst).prodMk continuous_snd
end J
section J
open al Metric
open scoped NNReal
lemma ajM {G:Set Sphere} :
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 let y8 (v:ℝ->ℝ) (iG:ℝ):Set Pc:=
  {p | iG < |ve v p|}
 let kY (G:Set Sphere):={z:ℂ // (z:Sphere)∈G}
 let va (G:Set Sphere):=C(kY G,ℂ) × (ℂ × ℝ≥0)
 let abp {G:Set Sphere} (γ:C(unitInterval,kY G))
    (p:va G):Pc:=(p.1.comp γ,p.2)
 let uK {G:Set Sphere} (γ:C(unitInterval,kY G))
    (v:ℝ->ℝ) (iG:ℝ):Set (va G):=
  abp γ ⁻¹' y8 v iG
 ∀ (γ:C(unitInterval,kY G)) (v:ℝ->ℝ) (hv:ContDiff ℝ (⊤: ℕ∞) v) (iG:ℝ),IsOpen (uK γ v iG):=by
 intro tI Pc ve y8 kY va abp uK γ v hv iG
 have ajK: ∀ (v:ℝ->ℝ) (hv:ContDiff ℝ (⊤: ℕ∞) v) (iG:ℝ),IsOpen (y8 v iG):=@ajK
 have aw1: ∀ {G:Set Sphere} (γ:C(unitInterval,kY G)),Continuous (abp γ):=@aw1
 exact (ajK v hv iG).preimage (aw1 γ)
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma at1 {O P:Set ℂ} (hO:IsOpen O) (hP:IsOpen P) {u v:ℂ->UnitAddCircle} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let fl (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ):ℝ:=
  d3 (φ*fun z=>bL u z 1)
   (φ*fun z=>bL u z Complex.I) γ
 ∀ (hu:bZ u O) (hv:bZ v P) (φ:ℂ->ℝ) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) (aWg: ∀ t,γ t∈P) (heq: ∀ t,u (γ t)=v (γ t)),fl φ u γ=fl φ v γ:=by
 intro bZ gu iH k0 bL d3 fl hu hv φ γ hγ gp aWg heq
 have zf: ∀ {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} (hu:bZ u O) (φ:ℂ->ℝ) (γ:ℝ->ℂ) (hγ:Differentiable ℝ γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),fl φ u γ = ∫ t in (0:ℝ)..1,φ (γ t)*deriv v t:=@zf
 obtain ⟨w,hw,bd⟩:=Rb hO hu hγ gp
 rw [zf hO hu φ γ (hγ.differentiable (by simp))
  gp w hw.continuous bd,
  zf hP hv φ γ (hγ.differentiable (by simp))
  aWg w hw.continuous (fun t=>(bd t).trans (heq t))]
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace Y] [BorelSpace Y] {G:Set Y} {U:Set X}
variable [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace X] [BorelSpace X] in
lemma a9o (e:G ≃ₜ U) (y₀:Y) (π:Y->X) (hπ: ∀ y:G,π y.val=(e y).val) {x:X} (hx:x∈U) :
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 π (c1 e y₀ x)=x:=by
 intro c1
 simp only [c1,dif_pos hx]
 rw [hπ]
 exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
end J
section J
open scoped ENNReal
variable {X:Type} [MeasurableSpace X]
lemma aB2 (σ ν:Measure X) [SigmaFinite σ] [SigmaFinite ν]
  (g:X->ℝ≥0∞) (h:ν≤σ.withDensity g) :
  ∃ f:X->ℝ≥0∞,Measurable f∧ν=σ.withDensity f∧f≤ᵐ[σ] g:=by
 have hac:ν ≪ σ:=(Measure.absolutelyContinuous_of_le h).trans (withDensity_absolutelyContinuous σ g)
 refine ⟨ν.rnDeriv σ,Measure.measurable_rnDeriv ν σ,
  (Measure.withDensity_rnDeriv_eq ν σ hac).symm,?_⟩
 apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν σ)
 intro S hS _
 rw [← withDensity_apply _ hS,← withDensity_apply _ hS]
 exact (Measure.withDensity_rnDeriv_le ν σ S).trans (h S)
lemma aC8 (σ ν:Measure X) [IsFiniteMeasure σ] (g:X->ℝ≥0∞) (hg:Measurable g) (he:(∫⁻ x,g x ^ 2 ∂σ) < ∞) (W:Set X) (hW:MeasurableSet W) (h:ν≤(2:ℝ≥0∞) • (σ.withDensity g).restrict W) :
 ∃ f:X->ℝ≥0∞,Measurable f∧ν=σ.withDensity f ∧
   f≤ᵐ[σ] (fun x=>2*W.indicator g x):=by
 have ik:(σ.withDensity g) univ < ∞:=
  (W4 σ hg le_rfl).trans_lt (KK σ he)
 let:IsFiniteMeasure (σ.withDensity g):=⟨ik⟩
 have bj:((2:ℝ≥0∞) • (σ.withDensity g).restrict W) univ < ∞:=by
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
 let:IsFiniteMeasure ν:=⟨(h univ).trans_lt bj⟩
 apply aB2 σ ν (fun x=>2*W.indicator g x)
 convert (postTransparency:=.instances) h using 1
 change σ.withDensity ((2:ℝ≥0∞) • W.indicator g)=_
 rw [withDensity_smul 2 (hg.indicator hW),withDensity_indicator hW,
  restrict_withDensity hW]
end J
section J
open scoped ENNReal
lemma apv {Y:Type} [MeasurableSpace Y]
  (σ:Measure Y) (g:Y->ℝ≥0∞) (hg:Measurable g)
  {A:Set Y} (hA:MeasurableSet A) (hz:(σ.withDensity g) A=0) :
  (σ.withDensity (fun x=>g x ^ 2)) A=0:=by
 rw [withDensity_apply _ hA] at hz ⊢
 have he:=(lintegral_eq_zero_iff hg).mp hz
 apply (lintegral_eq_zero_iff (hg.pow_const 2)).mpr
 filter_upwards [he] with x hx
 change g x ^ 2=0
 have hx':g x=0:=hx
 rw [hx',zero_pow (by decide:(2:ℕ)≠0)]
end J
section J
open scoped ENNReal Classical
lemma aAg {S:Type} (U:ℕ->Set S)
  (cV:Antitone U) (p:S) (q1:(⋂ n,U n)⊆{p}) :
  ∀ s≠p,∀ᶠ n in atTop,s∉U n:=by
 intro s hsp
 have hn: ∃ n,s∉U n:=by
  by_contra! h
  exact hsp (q1 (mem_iInter.mpr h))
 obtain ⟨n,hn⟩:=hn
 exact eventually_atTop.2 ⟨n,fun k hk hsk=>hn (cV hk hsk)⟩
set_option maxHeartbeats 480000 in
lemma bhH {S:Type}
  (m:S->ℝ≥0∞) (hm:(∑' s,m s ^ 2) ≠ ∞) (p:S) (U:ℕ->Set S)
  (cO: ∀ s≠p,∀ᶠ n in atTop,s∉U n) :
  Tendsto (fun n => ∑' s,if s∈U n∧s≠p then m s ^ 2 else 0) atTop (𝓝 0):=by
 let T:=support (fun s=> m s ^ 2)
 have hT:T.Countable:=Summable.countable_support_ennreal hm
 let:Countable T:=hT.to_subtype
 have hsum:(∑' t:T,m t.val ^ 2) ≠ ∞:=by
  simpa only [T,tsum_subtype_support] using hm
 have ay (t:T): ∀ᶠ n in atTop,t∈{t:T | t.val∉U n∨t.val=p}:=by
  by_cases ht:t.val=p
  ·exact Eventually.of_forall fun _=>Or.inr ht
  ·exact (cO t.val ht).mono fun _ h=>Or.inl h
 have ht:=apS (fun t:T=> m t.val ^ 2) hsum
  (fun n=>{t:T | t.val∉U n∨t.val=p}) ay
 have he (n:ℕ):(∑' t:T,if t.val∉U n∨t.val=p then 0 else m t.val ^ 2) =
   ∑' s,if s∈U n∧s≠p then m s ^ 2 else 0:=by
  have hc:(fun t:T=> if t.val∉U n∨t.val=p then 0 else m t.val ^ 2) =
    fun t=> if t.val∈U n∧t.val≠p then m t.val ^ 2 else 0:=by
   funext t
   by_cases hu:t.val∈U n <;> by_cases hp:t.val=p <;> simp [hu,hp]
  rw [hc]
  apply tsum_subtype_eq_of_support_subset
   (f:=fun s:S=> if s∈U n∧s≠p then m s ^ 2 else 0) (s:=T)
  intro s hs
  by_contra hn
  have hz:m s ^ 2=0:=notMem_support.mp hn
  simp only [mem_support,ne_eq] at hs
  split_ifs at hs <;> simp_all
 convert (postTransparency:=.instances) ht using 1
 funext n
 rw [← he n]
 apply tsum_congr
 intro t
 by_cases hu:t.val∈U n <;> by_cases hp:t.val=p <;> simp [hu,hp]
lemma bhI {S:Type} (m:S->ℝ≥0∞) (hm:(∑' s,m s ^ 2) ≠ ∞) (p:S) (U:ℕ->Set S) (cO: ∀ s≠p,∀ᶠ n in atTop,s∉U n) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 Tendsto (fun n=>a8
   (fun s=> if s∈U n∧s≠p then m s else 0)) atTop (𝓝 0):=by
 intro a8
 have ht:=(ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).tendsto 0 |>.comp
  (bhH m hm p U cO)
 have he (n:ℕ):(∑' s,if s∈U n∧s≠p then m s ^ 2 else 0) =
   ∑' s,(if s∈U n∧s≠p then m s else 0) ^ 2:=by
  apply tsum_congr
  intro s
  split_ifs <;> simp
 simpa only [he,a8,Function.comp_def,
  ENNReal.zero_rpow_of_pos (by norm_num:(0:ℝ)<1/2)] using ht
lemma axU {S:Type} (m:S->ℝ≥0∞) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (fun s=>2*m s)=2*a8 m:=by
 intro a8
 simp only [a8,mul_pow]
 rw [ENNReal.tsum_mul_left,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
 have UV:((2:ℝ≥0∞) ^ 2) ^ (1/2:ℝ)=2:=by
  simpa only [Nat.cast_ofNat,one_div] using ENNReal.pow_rpow_inv_natCast (by decide:(2:ℕ)≠0) (2:ℝ≥0∞)
 rw [UV]
lemma asi
  {X:Type} [MeasurableSpace X] (σ:Measure X)
  (g f:X->ℝ≥0∞) (hg:Measurable g) (W:Set X) (hW:MeasurableSet W)
  (hf:f≤ᵐ[σ] fun x=>2*W.indicator g x) :
  (∫⁻ x,f x ^ 2 ∂σ) ^ (1/2:ℝ) ≤
   2*(∫⁻ x in W,g x ^ 2 ∂σ) ^ (1/2:ℝ):=by
 have hbound:(∫⁻ x,f x ^ 2 ∂σ)≤(2:ℝ≥0∞) ^ 2 * ∫⁻ x in W,g x ^ 2 ∂σ:=by
  calc
   _ ≤ ∫⁻ x,(2*W.indicator g x) ^ 2 ∂σ:=
    lintegral_mono_ae (hf.mono fun x hx=>pow_le_pow_left' hx 2)
   _=_:=by
    have he:(fun x=>(2*W.indicator g x) ^ 2) =
      fun x=>(2:ℝ≥0∞) ^ 2*W.indicator (fun x=>g x ^ 2) x:=by
     funext x
     by_cases hx:x∈W <;> simp [hx,mul_pow]
    rw [he,lintegral_const_mul _ ((hg.pow_const 2).indicator hW),lintegral_indicator hW]
 calc
  _≤((2:ℝ≥0∞) ^ 2 * ∫⁻ x in W,g x ^ 2 ∂σ) ^ (1/2:ℝ):=
   ENNReal.rpow_le_rpow hbound (by norm_num)
  _=_:=by
   rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
   have UV:((2:ℝ≥0∞) ^ 2) ^ (1/2:ℝ)=2:=by
    simpa only [Nat.cast_ofNat,one_div] using ENNReal.pow_rpow_inv_natCast (by decide:(2:ℕ)≠0) (2:ℝ≥0∞)
   rw [UV]
lemma asj {S:Type} (m h:S->ℝ≥0∞) (p:S) (W:Set S) (hle: ∀ s,h s≤2*m s) (eL: ∀ s∉W,h s=0) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (fun s=> if s≠p then h s else 0) ≤
   2*a8 (fun s=> if s∈W∧s≠p then m s else 0):=by
 intro a8
 calc
  _≤a8 (fun s=>2*(if s∈W∧s≠p then m s else 0)):=by
   apply Ff
   intro s
   by_cases hp:s=p
   ·simp [hp]
   ·by_cases hs:s∈W
    ·simpa only [hp,ne_eq,not_false_eq_true,hs,and_self,ite_true] using hle s
    ·simp [hp,hs,eL s hs]
  _=_:=axU _
end J
section J
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
lemma n5.a60 {C K:Set X} {γ α:C(unitInterval,X)} :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 ∀ (hγ:n5 C K γ) (aq:range α⊆range γ),n5 C K α:=by
 intro n5 hγ aq
 intro t ht
 obtain ⟨u,hu⟩:=aq (mem_range_self t)
 rw [← hu] at ht ⊢
 exact hγ u ht
end J
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
set_option maxHeartbeats 480000 in
lemma mZ.FL {μ ν:ProbabilityMeasure C(unitInterval,X)} :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 let jG {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (C K:ℕ->Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ n,n5 (C n) (K n) γ
 let mZ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
   (μ η:ProbabilityMeasure C(unitInterval,X)):Prop:=
  ∃ f:C(unitInterval,X)->C(unitInterval,X),
   AEMeasurable f (μ:Measure C(unitInterval,X)) ∧
   (∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),range (f γ)⊆range γ) ∧
   (η:Measure C(unitInterval,X))≤(2:ℝ≥0∞) • ((μ:Measure C(unitInterval,X)).map f:Measure C(unitInterval,X))
 ∀ (ly:mZ μ ν) (C K:ℕ->Set X) (hC: ∀ n,IsClosed (C n)) (hK: ∀ n,IsClosed (K n)) (hμ: ∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),jG C K γ),∀ᵐ γ ∂(ν:Measure C(unitInterval,X)),jG C K γ:=by
 intro n5 jG mZ ly C K hC hK hμ
 obtain ⟨f,hf,hs,hν⟩:=ly
 have Aw: ∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),jG C K (f γ):=by
  filter_upwards [hμ,hs] with γ hγ aq
  exact fun n=>_root_.OMA.S_arxiv_2603_15098.n5.a60 (hγ n) aq
 have bn: ∀ᵐ γ ∂(μ.map hf:Measure C(unitInterval,X)),jG C K γ:=by
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hf (ak0 hC hK)).mpr Aw
 exact (Measure.absolutelyContinuous_of_le_smul hν).ae_le bn
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
set_option maxHeartbeats 480000 in
lemma amN (e:G ≃ₜ U) (y₁ y₂:Y) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 cB e y₁ γ=cB e y₂ γ:=by
 intro es dA cZ oU gg nY r7 cB
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 unfold cB r7
 congr 1
 funext n
 apply Finset.sum_congr rfl
 intro i _
 unfold nY gg oU
 split_ifs
 ·rfl
 ·have hz (y:Y):eVariationOn (ContinuousMap.const unitInterval y) univ=0:=by
   apply (eVariationOn.eq_zero_iff _).mpr
   intro _ _ _ _
   exact edist_self y
  rw [hz,hz]
end J
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
variable [MeasurableSpace Y] [BorelSpace Y]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma ac8 {G₁ G₂:Set Y} {U₁ U₂:Set X}
  (e₁:G₁ ≃ₜ U₁) (e₂:G₂ ≃ₜ U₂) (hG:G₁=G₂) (hU:U₁=U₂)
  (π:Y->X) (sY: ∀ x:G₁,(e₁ x).val=π x.val)
  (vF: ∀ x:G₂,(e₂ x).val=π x.val) :
  HEq e₁ e₂:=by
 subst G₂
 subst U₂
 apply heq_of_eq
 ext x
 exact (sY x).trans (vF x).symm
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
variable [MeasurableSpace Y] [BorelSpace Y]
omit [MeasurableSpace Y] [BorelSpace Y] in
set_option maxHeartbeats 480000 in
lemma a8z {G₁ G₂:Set Y} {U₁ U₂:Set X} (e₁:G₁ ≃ₜ U₁) (e₂:G₂ ≃ₜ U₂) (hG:G₁=G₂) (hU:U₁=U₂) (π:Y->X) (sY: ∀ x:G₁,(e₁ x).val=π x.val) (vF: ∀ x:G₂,(e₂ x).val=π x.val) (y₁ y₂:Y) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 cB e₁ y₁ γ=cB e₂ y₂ γ:=by
 intro es dA cZ oU gg nY r7 cB
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 have he:=ac8 e₁ e₂ hG hU π sY vF
 subst G₂
 subst U₂
 cases eq_of_heq he
 exact amN e₁ y₁ y₂ γ
end J
section J
open scoped ENNReal
lemma a0H (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsConnected ((((↑):ℂ->Sphere) '' ag H)ᶜ):=by
 intro ag
 have hi:(H.onePointCongr:Sphere->Sphere) ''
   (((↑):ℂ->Sphere) '' Metric.ball (0:ℂ) 1) =
   ((↑):ℂ->Sphere) '' ag H:=by
  rw [image_image];unfold ag;rw [image_image]
  rfl
 rw [← hi,← H.onePointCongr.image_compl]
 exact (WE 0 zero_lt_one).image _ H.onePointCongr.continuous.continuousOn
end J
section J
open scoped NNReal ENNReal
variable {X Y:Type} [MetricSpace X] [TopologicalSpace Y]
lemma ajs {U C:Set X} (hC:IsClosed C) (hCU:C⊆U)
  {f:U->Y} (hf:Continuous f) {W:Set Y} (hW:IsClosed W) :
  IsClosed (C∩(Subtype.val '' (f ⁻¹' W))):=by
 let g:C->Y:=fun x=>f ⟨x.val,hCU x.property⟩
 have hg:Continuous g:=hf.comp (continuous_subtype_val.subtype_mk _)
 have hs:IsClosed (Subtype.val '' (g ⁻¹' W)):=
  hC.isClosedMap_subtype_val _ (hW.preimage hg)
 convert (postTransparency:=.instances) hs using 1
 ext x
 constructor
 ·rintro ⟨hx,y,hy,hyx⟩
  subst x
  exact ⟨⟨y.val,hx⟩,hy,rfl⟩
 ·rintro ⟨x,hx,rfl⟩
  exact ⟨x.property,⟨x.val,hCU x.property⟩,hx,rfl⟩
lemma Rw {C K:Set X} (γ:C(unitInterval,X)) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 n5 C (C∩K) γ ↔ n5 C K γ:=by
 intro n5
 exact ⟨fun h t ht=>(h t ht).2,fun h t ht=>⟨ht,h t ht⟩⟩
end J
section J
open scoped NNReal ENNReal
variable {X Y:Type} [MetricSpace X] [TopologicalSpace Y]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma ak1 {C K:ℕ->Set X} (hC: ∀ n,IsClosed (C n)) (hCK: ∀ n,IsClosed (C n∩K n)) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 let jG {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (C K:ℕ->Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ n,n5 (C n) (K n) γ
 MeasurableSet {γ | jG C K γ}:=by
 intro n5 jG
 have heq:{γ | jG C K γ}={γ | jG C (fun n=>C n∩K n) γ}:=by
  ext γ
  exact forall_congr' fun n=>(Rw γ).symm
 rw [heq]
 exact ak0 hC hCK
end J
section J
open Metric
open scoped ComplexConjugate
lemma asz :
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 dV 1=Complex.I:=by
 intro Oc dV
 have qt (z:ℂ):Oc z=Complex.I*z:=rfl
 simp [dV,qt]
lemma asx :
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 dV Complex.I=1:=by
 intro Oc dV
 have qt (z:ℂ):Oc z=Complex.I*z:=rfl
 simp [dV,qt]
lemma asy (z:ℂ) :
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 dV (dV z)=z:=by
 intro Oc dV
 have qt (z:ℂ):Oc z=Complex.I*z:=rfl
 apply Complex.ext <;> simp [dV,qt]
lemma asA (z:ℂ) :
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 dV.symm z=dV z:=by
 intro Oc dV
 have asy: ∀ (z:ℂ),dV (dV z)=z:=@asy
 apply dV.injective
 rw [dV.apply_symm_apply,asy]
lemma BK (z:ℂ) (r:ℝ) :
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 dV ⁻¹' closedBall z r=closedBall (dV z) r:=by
 intro Oc dV
 have asA: ∀ (z:ℂ),dV.symm z=dV z:=@asA
 have h:=dV.toIsometryEquiv.preimage_closedBall z r
 change dV ⁻¹' closedBall z r=closedBall (dV.symm z) r at h
 simpa only [asA] using h
lemma azK {v:ℂ->ℝ} {z:ℂ} :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 ∀ (hv:DifferentiableAt ℝ v (dV z)),d8 (v∘dV) z=d8 v (dV z):=by
 intro d8 Oc dV hv
 have asz:dV 1=Complex.I:=@asz
 have asx:dV Complex.I=1:=@asx
 have hd:=(hv.hasFDerivAt.comp z dV.hasFDerivAt).fderiv
 unfold d8
 rw [hd]
 change (fderiv ℝ v (dV z) (dV 1)) ^ 2 +
  (fderiv ℝ v (dV z) (dV Complex.I)) ^ 2=_
 rw [asz,asx]
 exact add_comm _ _
lemma aY5 {U:Set ℂ} (hU:IsOpen U) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v U) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 ∀ (hi:IntegrableOn (d8 v) U),IntegrableOn (d8 (v∘dV)) (dV ⁻¹' U) ∧
   (∫ z in dV ⁻¹' U,d8 (v∘dV) z) =
    ∫ z in U,d8 v z:=by
 intro d8 Oc dV hi
 have hm:=dV.measurePreserving.restrict_preimage_emb
  dV.toMeasurableEquiv.measurableEmbedding U
 have hc:IntegrableOn (d8 v∘dV) (dV ⁻¹' U):=
  (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
 have he:d8 (v∘dV)=ᵐ[volume.restrict (dV ⁻¹' U)]
   d8 v∘dV:=by
  filter_upwards [ae_restrict_mem (hU.preimage dV.continuous).measurableSet] with z hz
  exact azK
   ((hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
 refine ⟨hc.congr he.symm,?_⟩
 rw [integral_congr_ae he]
 exact dV.measurePreserving.setIntegral_preimage_emb
  dV.toMeasurableEquiv.measurableEmbedding (d8 v) U
end J
section J
open Metric
lemma JV (x y:ℝ) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 dV (bX x y)=dH x y:=by
 intro bX Oc dV dH
 have qt (z:ℂ):Oc z=Complex.I*z:=rfl
 apply Complex.ext <;> simp [bX,dH,dV,qt]
set_option maxHeartbeats 480000 in
lemma bjd {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) {L:ℝ} (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (hL:0≤L) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) (aq: ∀ i,closedBall (c i) (r i)⊆closedBall 0 L) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v (⋃ i,closedBall (c i) (r i))ᶜ) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 ∀ (aF:IntegrableOn (d8 v) (⋃ i,closedBall (c i) (r i))ᶜ) (qT: ∀ i p q u w,p∈closedBall (c i) (r i)->q∈closedBall (c i) (r i) →
   MapClusterPt u (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] p) v →
   MapClusterPt w (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] q) v -> |w - u| ≤ A i) {J:Set ℝ} (hJ:MeasurableSet J) (dT: ∀ x∈J,∃ a b:ℝ,a<b ∧
   dH x a∈(⋃ i,closedBall (c i) (r i))ᶜ ∧
   dH x b∈(⋃ i,closedBall (c i) (r i))ᶜ ∧
   dH x a∈closedBall 0 L∧dH x b∈closedBall 0 L ∧
   v (dH x a)=0∧v (dH x b)=1),(volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt
   (∫ z in (⋃ i,closedBall (c i) (r i))ᶜ,d8 v z) +
   2*L*Real.sqrt (∑ i,A i ^ 2):=by
 intro d8 dH aF qT J hJ dT
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let Oc:ℂ ≃ₗᵢ[ℝ] ℂ:=rotation
  ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
 let dV:ℂ ≃ₗᵢ[ℝ] ℂ:=Complex.conjLIE.trans Oc
 let U:=(⋃ i,closedBall (c i) (r i))ᶜ
 let V:=(⋃ i,closedBall (dV (c i)) (r i))ᶜ
 have KV: ∀ (v:ℂ->ℝ) (z:ℂ),0≤d8 v z:=@KV
 have BK: ∀ (z:ℂ) (r:ℝ),dV ⁻¹' closedBall z r=closedBall (dV z) r:=@BK
 have aY5: ∀ {U:Set ℂ} (hU:IsOpen U) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v U) (hi:IntegrableOn (d8 v) U),IntegrableOn (d8 (v∘dV)) (dV ⁻¹' U)∧(∫ z in dV ⁻¹' U,d8 (v∘dV) z) = ∫ z in U,d8 v z:=@aY5
 have JV: ∀ (x y:ℝ),dV (bX x y)=dH x y:=@JV
 have hU:IsOpen U:=(isClosed_iUnion_of_finite fun _=> isClosed_closedBall).isOpen_compl
 have hVU:V=dV ⁻¹' U:=by
  simp only [V,U,preimage_compl,preimage_iUnion,BK]
 have hV:IsOpen V:=hVU ▸ hU.preimage dV.continuous
 have hvV:ContDiffOn ℝ 1 (v∘dV) V:=by
  rw [hVU]
  exact hv.comp dV.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx=>hx)
 obtain ⟨hiV,heV⟩:=aY5 hU hv aF
 rw [← hVU] at hiV heV
 have aOc:Pairwise (Disjoint on fun i=>closedBall (dV (c i)) (r i)):=by
  intro i j hij
  simpa only [BK] using (av hij).preimage dV
 have aTi (i:I):closedBall (dV (c i)) (r i)⊆closedBall 0 L:=by
  intro z hz
  have hz':dV z∈closedBall (c i) (r i):=by
   change z∈dV ⁻¹' closedBall (c i) (r i)
   rwa [BK]
  have hb:=aq i hz'
  simpa only [mem_closedBall,dist_zero_right,dV.norm_map] using hb
 have aNk: ∀ i p q u w,
   p∈closedBall (dV (c i)) (r i)->q∈closedBall (dV (c i)) (r i) →
   MapClusterPt u (𝓝[V] p) (v∘dV) →
   MapClusterPt w (𝓝[V] q) (v∘dV) -> |w - u| ≤ A i:=by
  intro i p q u w hp hq hu hw
  have hp':dV p∈closedBall (c i) (r i):=by
   change p∈dV ⁻¹' closedBall (c i) (r i)
   rwa [BK]
  have hq':dV q∈closedBall (c i) (r i):=by
   change q∈dV ⁻¹' closedBall (c i) (r i)
   rwa [BK]
  apply qT i _ _ u w hp' hq'
  ·apply MapClusterPt.of_comp _ hu
   rw [hVU]
   exact tendsto_nhdsWithin_iff.mpr
    ⟨dV.continuous.continuousAt.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  ·apply MapClusterPt.of_comp _ hw
   rw [hVU]
   exact tendsto_nhdsWithin_iff.mpr
    ⟨dV.continuous.continuousAt.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
 have aNJ: ∀ x∈J,∃ a b:ℝ,a<b ∧
   a∈i5 (fun i=>dV (c i)) r x ∧
   b∈i5 (fun i=>dV (c i)) r x ∧
   bX x a∈closedBall 0 L∧bX x b∈closedBall 0 L ∧
   (v∘dV) (bX x a)=0 ∧
   (v∘dV) (bX x b)=1:=by
  intro x hx
  obtain ⟨a,b,hab,ha,hb,haL,hbL,ha0,hb1⟩:=dT x hx
  have bw (y:ℝ):bX x y∈V ↔ dH x y∈U:=by
   rw [hVU]
   simp only [mem_preimage,JV]
  have bV (y:ℝ):bX x y∈closedBall (0:ℂ) L ↔
    dH x y∈closedBall (0:ℂ) L:=by
   have he:=BK (0:ℂ) L
   simpa only [map_zero,mem_preimage,JV] using
    (Set.ext_iff.mp he (bX x y)).symm
  exact ⟨a,b,hab,(bw a).mpr ha,(bw b).mpr hb,
   (bV a).mpr haL,(bV b).mpr hbL,
   by simpa only [comp_apply,JV] using ha0,
   by simpa only [comp_apply,JV] using hb1⟩
 have ee:=amj
  (fun i=>dV (c i)) r A hr hA hL aOc aTi hvV
  (hiV.mono_set inter_subset_left) aNk hJ aNJ
 have dc:(∫ z in V∩closedBall 0 L,d8 (v∘dV) z) ≤
   ∫ z in V,d8 (v∘dV) z:=
  setIntegral_mono_set hiV (ae_of_all _ (fun z=>KV _ z))
   (Eventually.of_forall fun _ hz=>hz.1)
 rw [heV] at dc
 exact ee.trans (add_le_add
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt dc)
   (mul_nonneg (Real.sqrt_nonneg _) hL)) le_rfl)
lemma axp (x:ℝ) :
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 Continuous (dH x):=by
 intro dH
 exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
lemma adD {U:Set ℂ} (hU:IsOpen U) (cH:IsCompact (closure U)) {y:ℝ} (hne: ∃ z∈closure U,z.re=y) :
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 ∃ x:ℝ,dH y x∈frontier U ∧
   ∀ z∈closure U,z.re=y->x≤z.im:=by
 intro dH
 let K:=closure U∩{z:ℂ | z.re=y}
 have hK:IsCompact K:=cH.inter_right (isClosed_eq Complex.continuous_re continuous_const)
 have xE:K.Nonempty:=by
  obtain ⟨z,hz,hy⟩:=hne
  exact ⟨z,hz,hy⟩
 obtain ⟨x,hx⟩:=(hK.image Complex.continuous_im).exists_isLeast (xE.image Complex.im)
 obtain ⟨p,hp,hpx⟩:=hx.1
 have Ub:p=dH y x:=by
  apply Complex.ext
  ·exact hp.2
  ·exact hpx
 have Va:dH y x∈closure U:=Ub ▸ hp.1
 have lv: ∀ z∈closure U,z.re=y->x≤z.im:=by
  intro z hz hy
  exact hx.2 (mem_image_of_mem _ ⟨hz,hy⟩)
 have Vd:dH y x∉U:=by
  intro hxU
  have f0:(dH y) ⁻¹' U∈𝓝 x:=
   (hU.preimage (axp y)).mem_nhds hxU
  obtain ⟨ε,hε,bV⟩:=Metric.mem_nhds_iff.mp f0
  have eb:x - ε/2∈ball x ε:=by
   rw [mem_ball,Real.dist_eq]
   rw [show x - ε/2 - x = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
   linarith
  have vw:dH y (x - ε/2)∈U:=bV eb
  have hbound:=lv (dH y (x - ε/2)) (subset_closure vw) rfl
  change x≤x - ε/2 at hbound
  linarith
 refine ⟨x,?_,lv⟩
 rw [frontier,hU.interior_eq]
 exact ⟨Va,Vd⟩
lemma aGG {W U:Set ℂ} (hW:IsOpen W) (hU:IsOpen U) (zZ:IsCompact (closure W)) (sR:IsCompact (closure U)) (hWU:closure W⊆U) {y:ℝ} (hne: ∃ z∈closure W,z.re=y) :
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 ∃ a b:ℝ,a<b∧dH y a∈frontier U ∧
   dH y b∈frontier W:=by
 intro dH
 obtain ⟨b,hb,TT⟩:=adD hW zZ hne
 have hbU:dH y b∈U:=hWU (frontier_subset_closure hb)
 obtain ⟨a,ha,GV⟩:=adD hU sR
  ⟨dH y b,subset_closure hbU,rfl⟩
 refine ⟨a,b,?_,ha,hb⟩
 have hab:a≤b:=GV _ (subset_closure hbU) rfl
 apply lt_of_le_of_ne hab
 intro he
 have haU:dH y a∈U:=he.symm ▸ hbU
 have hnot:dH y a∉U:=by
  simpa only [dH,hU.interior_eq] using ha.2
 exact hnot haU
lemma bja {W U D:Set ℂ} (hW:IsOpen W) (hU:IsOpen U) (zZ:IsCompact (closure W)) (sR:IsCompact (closure U)) (hWU:closure W⊆U) {L:ℝ} (hUL:closure U⊆closedBall 0 L) (hUD:frontier U⊆D) (hWD:frontier W⊆D) {v:ℂ->ℝ} (hzero: ∀ z∈frontier U,v z=0) (bK: ∀ z∈frontier W,v z=1) {J:Set ℝ} (hJ:J⊆Complex.re '' closure W) :
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 ∀ y∈J,∃ a b:ℝ,a<b∧dH y a∈D ∧
   dH y b∈D∧dH y a∈closedBall 0 L ∧
   dH y b∈closedBall 0 L∧v (dH y a)=0 ∧
   v (dH y b)=1:=by
 intro dH
 intro y hy
 obtain ⟨z,hz,hzy⟩:=hJ hy
 obtain ⟨a,b,hab,ha,hb⟩:=aGG hW hU zZ sR
  hWU ⟨z,hz,hzy⟩
 exact ⟨a,b,hab,hUD ha,hWD hb,hUL (frontier_subset_closure ha),
  hUL (subset_closure (hWU (frontier_subset_closure hb))),hzero _ ha,bK _ hb⟩
end J
section J
open Metric al
set_option maxHeartbeats 480000 in
lemma aAl (H K:ℂ ≃ₜ ℂ) (Hn Kn:ℕ->ℂ ≃ₜ ℂ) (γ δ:Circle->ℂ) (γn δn:ℕ->Circle->ℂ) (hγ:Continuous γ) (hδ:Continuous δ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let dH (x y:ℝ):ℂ:=⟨x,y⟩
 ∀ (tg:range γ=frontier (ag H)) (HG:range δ=frontier (ag K)) (AL: ∀ᶠ n in atTop,range (γn n)=frontier (ag (Hn n))) (HI: ∀ᶠ n in atTop,range (δn n)=frontier (ag (Kn n))) (md:TendstoUniformly γn γ atTop) (rb:TendstoUniformly δn δ atTop) (hHK:closure (ag H)⊆ag K) {z w:ℂ} {zn wn:ℕ->ℂ} (hz:z∈ag H) (hw:w∈ag K) (hzn:Tendsto zn atTop (𝓝 z)) (hwn:Tendsto wn atTop (𝓝 w)) (Vi: ∀ᶠ n in atTop,zn n∈ag (Hn n)) (U7: ∀ᶠ n in atTop,wn n∈ag (Kn n)) {C:Set ℂ} (hC:IsCompact C) (hCH:C⊆ag H) (D:ℕ->Set ℂ) (v:ℕ->ℂ->ℝ) {L:ℝ} (hbound: ∀ᶠ n in atTop,closure (ag (Kn n))⊆closedBall 0 L) (aV: ∀ᶠ n in atTop,frontier (ag (Hn n))⊆D n ∧
   frontier (ag (Kn n))⊆D n) (ra: ∀ᶠ n in atTop,
   (∀ p∈frontier (ag (Kn n)),v n p=0) ∧
   (∀ p∈frontier (ag (Hn n)),v n p=1)) {J:Set ℝ} (hJ:J⊆Complex.re '' C),∀ᶠ n in atTop,∀ y∈J,∃ a b:ℝ,a<b∧dH y a∈D n ∧
   dH y b∈D n∧dH y a∈closedBall 0 L ∧
   dH y b∈closedBall 0 L∧v n (dH y a)=0 ∧
   v n (dH y b)=1:=by
 intro ag dH tg HG AL HI md rb hHK z w zn wn hz hw hzn hwn Vi U7 C hC hCH D v L hbound aV ra J hJ
 have ip:=Ch H Hn γ γn
  hγ tg AL md hz hzn Vi hC hCH
 have s6:=adu H K Hn Kn γ δ γn δn
  hγ hδ tg HG AL HI md rb hHK hw hwn U7
 filter_upwards [ip,s6,hbound,aV,ra] with n hnC s6 hnB hnD hnv
 apply bja
  (b2 (Hn n)) (b2 (Kn n))
  (fM (Hn n)) (fM (Kn n))
  s6 hnB hnD.2 hnD.1 hnv.1 hnv.2
 exact hJ.trans (image_mono (hnC.trans subset_closure))
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma bgW {K:Set ℂ}
  (hK:IsCompact K) (a1:IsConnected K)
  (hre:volume (Complex.re '' K)=0) (him:volume (Complex.im '' K)=0) :
  K.Subsingleton:=by
 have hRe:Complex.re '' K=Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)):=
  eq_Icc_of_connected_compact
   (a1.image _ Complex.continuous_re.continuousOn) (hK.image Complex.continuous_re)
 have hIm:Complex.im '' K=Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)):=
  eq_Icc_of_connected_compact
   (a1.image _ Complex.continuous_im.continuousOn) (hK.image Complex.continuous_im)
 have bj4:sInf (Complex.re '' K)≤ sSup (Complex.re '' K):=
  nonempty_Icc.mp (hRe ▸ a1.nonempty.image Complex.re)
 have bj1:sInf (Complex.im '' K)≤ sSup (Complex.im '' K):=
  nonempty_Icc.mp (hIm ▸ a1.nonempty.image Complex.im)
 rw [hRe,Real.volume_Icc,ENNReal.ofReal_eq_zero] at hre
 rw [hIm,Real.volume_Icc,ENNReal.ofReal_eq_zero] at him
 intro z hz w hw
 have hzr:z.re∈Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)):=
  hRe ▸ mem_image_of_mem _ hz
 have hwr:w.re∈Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)):=
  hRe ▸ mem_image_of_mem _ hw
 have hzi:z.im∈Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)):=
  hIm ▸ mem_image_of_mem _ hz
 have hwi:w.im∈Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)):=
  hIm ▸ mem_image_of_mem _ hw
 apply Complex.ext <;> linarith [hzr.1,hzr.2,hwr.1,hwr.2,hzi.1,hzi.2,hwi.1,hwi.2]
lemma aCv
  {K:Set ℂ} (hK:IsCompact K) {c:ℂ} {r:ℝ} (hr:0≤r)
  (hnot: ¬ K⊆closedBall c r) :
  ∃ x∈frontier K,r<dist x c:=by
 obtain ⟨y,hy,hyn⟩:=Set.not_subset.mp hnot
 have hyr:r < ‖y - c‖:=by simpa only [mem_closedBall,dist_eq_norm,not_le] using hyn
 obtain ⟨x,hx,ot⟩:=hK.exists_isMaxOn ⟨y,hy⟩
  ((continuous_id.sub continuous_const).norm.continuousOn)
 have hxr:r < ‖x - c‖:=hyr.trans_le (ot hy)
 have hd:0 < ‖x - c‖:=hr.trans_lt hxr
 refine ⟨x,⟨subset_closure hx,?_⟩,?_⟩
 ·intro hi
  obtain ⟨δ,hδ,VD⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let t:=δ/(2 * ‖x - c‖)
  have ht:0<t:=div_pos hδ (mul_pos (by norm_num) hd)
  have aTM:t * ‖x - c‖ = δ/2:=by
   dsimp only [t]
   field_simp
  let z:ℂ:=x+t • (x - c)
  have hzx:z - x=t • (x - c):=by dsimp only [z];abel
  have hzc:z - c=(1+t) • (x - c):=by dsimp only [z];module
  have aVP:z∈ball x δ:=by
   rw [mem_ball,dist_eq_norm,hzx,norm_smul,Real.norm_eq_abs,abs_of_pos ht,aTM]
   linarith
  have hh: ‖z - c‖ ≤ ‖x - c‖:=ot (VD aVP)
  rw [hzc,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith:0<1+t)] at hh
  nlinarith [mul_pos ht hd]
 ·simpa only [dist_eq_norm] using hxr
lemma aID
  {U:Set ℂ} (hU:IsOpen U) {q:ℂ} (hq:q∈Uᶜ) :
  frontier (connectedComponentIn Uᶜ q)⊆closure U:=by
 have hK:IsClosed (connectedComponentIn Uᶜ q):=by
  rw [connectedComponentIn_eq_image hq]
  exact hU.isClosed_compl.isClosedMap_subtype_val _ isClosed_connectedComponent
 intro x hx
 have hxK:x∈connectedComponentIn Uᶜ q:=hK.closure_eq ▸ hx.1
 by_contra hxc
 obtain ⟨δ,hδ,bV⟩:=Metric.mem_nhds_iff.mp
  (isClosed_closure.isOpen_compl.mem_nhds hxc)
 have aML:ball x δ⊆Uᶜ:=by
  intro z hz hzu
  exact bV hz (subset_closure hzu)
 have agc:=(convex_ball x δ).isPreconnected.subset_connectedComponentIn
  (mem_ball_self hδ) aML
 rw [← connectedComponentIn_eq hxK] at agc
 exact hx.2 (interior_maximal agc isOpen_ball (mem_ball_self hδ))
lemma aB8
  {U:Set ℂ} (hU:IsOpen U) {q:ℂ} (hq:q∈Uᶜ)
  {x:ℂ} (hx:x∈frontier (connectedComponentIn Uᶜ q))
  {ρ:ℝ} (hρ:0<ρ) :
  ∃ (a:ℂ) (s:ℝ),0< s∧closedBall a s⊆U∩ball x ρ:=by
 have hxc:=aID hU hq hx
 obtain ⟨a,ha,hax⟩:=Metric.mem_closure_iff.mp hxc ρ hρ
 have haB:a∈ball x ρ:=by simpa only [mem_ball,dist_comm] using hax
 exact ⟨a,Metric.nhds_basis_closedBall.mem_iff.mp
  ((hU.inter isOpen_ball).mem_nhds ⟨ha,haB⟩)⟩
lemma aC6
  {K:Set ℂ} (hK:IsCompact K) (a1:IsConnected K)
  {c:ℂ} {r:ℝ} (hr:0≤r) (hDK:closedBall c r⊆K)
  (hne:K≠closedBall c r) :
  ∃ (x:ℂ) (ρ:ℝ) (Q:Set ℂ),
   0<ρ∧x∈frontier K ∧
   Disjoint (closedBall x (2*ρ)) (closedBall c r) ∧
   IsCompact Q∧IsConnected Q∧Q.Nontrivial∧x∈Q ∧
   Q⊆K∩ball x ρ:=by
 have hnot: ¬ K⊆closedBall c r:=fun h=>hne (Subset.antisymm h hDK)
 obtain ⟨x,hx,ff⟩:=aCv hK hr hnot
 have hxD:x∉closedBall c r:=by simpa only [mem_closedBall,not_le] using ff
 obtain ⟨δ,hδ,bV⟩:=Metric.mem_nhds_iff.mp (isClosed_closedBall.isOpen_compl.mem_nhds hxD)
 let ρ:=δ/4
 have hρ:0<ρ:=div_pos hδ (by norm_num)
 have hd:Disjoint (closedBall x (2*ρ)) (closedBall c r):=by
  apply Set.disjoint_left.mpr
  intro z hz hzD
  apply bV ?_ hzD
  have hz':dist z x≤2*ρ:=hz
  change dist z x<δ
  dsimp only [ρ] at hz'
  linarith
 have hnt:K.Nontrivial:=by
  refine ⟨x,hK.isClosed.closure_eq ▸ hx.1,c,hDK (mem_closedBall_self hr),?_⟩
  intro h
  subst x
  simp only [dist_self] at ff
  linarith
 obtain ⟨Q,hQc,F5,F6,hxQ,CE⟩:=aei
  hK a1 hnt (hK.isClosed.closure_eq ▸ hx.1) isOpen_ball (mem_ball_self hρ)
 exact ⟨x,ρ,Q,hρ,hx,hd,hQc,F5,F6,hxQ,CE⟩
end J
set_option maxHeartbeats 480000 in
lemma azW :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ai:aG) {G:Set ℂ} (hG:IsOpen G) {f:ℂ->ℂ} (hf:ContinuousOn f G) (hfo: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hfi:InjOn f G) (Gn:ℕ->Set ℂ) (hGn: ∀ n,IsOpen (Gn n)) (fn:ℕ->ℂ->ℂ) (hfn: ∀ n,ContinuousOn (fn n) (Gn n)) (aO0: ∀ n S,IsOpen S->S⊆Gn n->IsOpen (fn n '' S)) (aOZ: ∀ n,InjOn (fn n) (Gn n)) (br:TendstoLocallyUniformlyOn fn f atTop G) (H:ℂ ≃ₜ ℂ) (hHG:closure (ag H)⊆G) (ip: ∀ᶠ n in atTop,closure (ag H)⊆Gn n) {K:Set ℂ} (hK:IsCompact K) (hKf:K⊆f '' ag H),∀ᶠ n in atTop,K⊆fn n '' ag H:=by
 intro aG ag ai G hG f hf hfo hfi Gn hGn fn hfn aO0 aOZ br H hHG ip K hK hKf
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 have K1: ∀ (ai:aG) {f:ℂ->ℂ} {G:Set ℂ} (hG:IsOpen G) (hc:ContinuousOn f G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hi:InjOn f G) (H:ℂ ≃ₜ ℂ) (hHG:closure (ag H)⊆G),∃ K:ℂ ≃ₜ ℂ,f '' ag H=ag K∧f '' closure (ag H)=closure (ag K)∧frontier (ag K)=f '' frontier (ag H):=@K1
 have Ch: ∀ (H:ℂ ≃ₜ ℂ) (J:ℕ->ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (γn:ℕ->Circle->ℂ) (hγ:Continuous γ) (a5:range γ=frontier (ag H)) (uk: ∀ᶠ n in atTop,range (γn n)=frontier (ag (J n))) (br:TendstoUniformly γn γ atTop) {z:ℂ} {zn:ℕ->ℂ} (hz:z∈ag H) (hzn:Tendsto zn atTop (𝓝 z)) (iz: ∀ᶠ n in atTop,zn n∈ag (J n)) {K:Set ℂ} (hK:IsCompact K) (hKH:K⊆ag H),∀ᶠ n in atTop,K⊆ag (J n):=@Ch
 classical
 obtain ⟨J,hJ,_,F0⟩:=K1 ai hG hf hfo hfi H hHG
 have hex (n:ℕ): ∃ Jn:ℂ ≃ₜ ℂ,closure (ag H)⊆Gn n →
   fn n '' ag H=ag Jn ∧
   frontier (ag Jn)=fn n '' frontier (ag H):=by
  by_cases hn:closure (ag H)⊆Gn n
  ·obtain ⟨Jn,hJn,_,aKv⟩:=
    K1 ai (hGn n) (hfn n) (aO0 n) (aOZ n) H hn
   exact ⟨Jn,fun _=>⟨hJn,aKv⟩⟩
  ·exact ⟨J,fun h=>(hn h).elim⟩
 choose Jn hJn using hex
 let γ:Circle->ℂ:=fun t=>f (H t)
 let γn:ℕ->Circle->ℂ:=fun n t=>fn n (H t)
 have om (t:Circle):H (t:ℂ)∈G:=by
  apply hHG
  rw [qB]
  exact ⟨t,Metric.mem_closedBall.mpr (by rw [dist_zero_right,Circle.norm_coe]),rfl⟩
 have kK:Continuous (fun t:Circle=>H (t:ℂ)):=
  H.continuous.comp continuous_subtype_val
 have hγ:Continuous γ:=hf.comp_continuous kK om
 have eo:range (fun t:Circle=>H (t:ℂ))=frontier (ag H):=by
  rw [l8]
  ext z
  constructor
  ·rintro ⟨t,rfl⟩
   exact ⟨t,t.property,rfl⟩
  ·rintro ⟨w,hw,rfl⟩
   exact ⟨⟨w,hw⟩,rfl⟩
 have tg:range γ=frontier (ag J):=by
  rw [F0,← eo,← range_comp]
  rfl
 have aWl: ∀ᶠ n in atTop,range (γn n)=frontier (ag (Jn n)):=by
  filter_upwards [ip] with n hn
  rw [(hJn n hn).2,← eo,← range_comp]
  rfl
 have md:TendstoUniformly γn γ atTop:=by
  apply tendstoUniformlyOn_univ.mp
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
  exact br.comp (fun t:Circle=>H (t:ℂ)) (fun t _=>om t) kK.continuousOn
 have hxH:H 0∈ag H:=⟨0,by simp,rfl⟩
 have hxG:=hHG (subset_closure hxH)
 have hxJ:f (H 0)∈ag J:=hJ ▸ mem_image_of_mem f hxH
 have aUJ: ∀ᶠ n in atTop,fn n (H 0)∈ag (Jn n):=by
  filter_upwards [ip] with n hn
  rw [← (hJn n hn).1]
  exact mem_image_of_mem _ hxH
 have hp:=Ch J Jn γ γn
  hγ tg aWl md hxJ (br.tendsto_at hxG) aUJ hK (hJ ▸ hKf)
 filter_upwards [hp,ip] with n hn hr
 rwa [← (hJn n hr).1] at hn
section J
open scoped ContDiff
lemma oX.awL {f:Sphere->Sphere} {z:ℂ} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let oX (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧ContDiffAt ℝ (⊤: ℕ∞) (c3 f p) (chart p p)
 ∀ (hf:oX f (z:Sphere)) (aH:f (z:Sphere)≠OnePoint.infty),ContinuousAt (fun w:ℂ=>finiteCoord (f (w:Sphere))) z:=by
 intro c3 oX hf aH
 have he:c3 f (z:Sphere) =
   fun w:ℂ=>finiteCoord (f (w:Sphere)):=by
  funext w
  simp only [c3,chart,aH,ite_false,vf]
 have hd:=hf.2
 rw [he,sE] at hd
 exact hd.continuousAt
lemma aHT {f:Sphere->Sphere} {S:Set ℂ}
  (aH: ∀ z∈S,f (z:Sphere)≠OnePoint.infty) :
  (fun z:ℂ=>finiteCoord (f (z:Sphere))) '' S =
   ((↑):ℂ->Sphere) ⁻¹' (f '' (((↑):ℂ->Sphere) '' S)):=by
 ext z
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact ⟨x,⟨x,hx,rfl⟩,(ln (aH x hx)).symm⟩
 ·rintro ⟨p,⟨x,hx,rfl⟩,he⟩
  exact ⟨x,hx,by change finiteCoord (f (x:Sphere))=z;rw [he,fP]⟩
end J
lemma aoc (L:ℂ →L[ℝ] ℝ) (z:ℂ) :
  L z=z.re*L 1+z.im*L Complex.I:=by
 have hz:z=z.re • (1:ℂ)+z.im • Complex.I:=by
  apply Complex.ext <;> simp
 calc
  L z=L (z.re • (1:ℂ)+z.im • Complex.I):=congrArg L hz
  _=_:=by simp only [map_add,map_smul,smul_eq_mul]
lemma azM (a:Circle) {v:ℂ->ℝ} {z:ℂ} (hv:DifferentiableAt ℝ v (rotation a z)) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 d8 (v∘rotation a) z=d8 v (rotation a z):=by
 intro d8
 have hd:=(hv.hasFDerivAt.comp z (rotation a).hasFDerivAt).fderiv
 unfold d8
 rw [hd]
 change (fderiv ℝ v (rotation a z) (rotation a 1)) ^ 2 +
  (fderiv ℝ v (rotation a z) (rotation a Complex.I)) ^ 2=_
 rw [aoc _ (rotation a 1),
  aoc _ (rotation a Complex.I)]
 simp only [rotation_apply,mul_one,Complex.mul_re,Complex.mul_im,
  Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,add_zero]
 have ha:(a:ℂ).re ^ 2+(a:ℂ).im ^ 2=1:=by
  simpa only [Complex.normSq_apply,Circle.normSq_coe,pow_two] using
   (Complex.normSq_apply (a:ℂ)).symm.trans (Circle.normSq_coe a)
 linear_combination ((fderiv ℝ v ((a:ℂ)*z) 1) ^ 2 +
  (fderiv ℝ v ((a:ℂ)*z) Complex.I) ^ 2)*ha
lemma aY6 (a:Circle) {U:Set ℂ} (hU:IsOpen U) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v U) {s:Set ℂ} (hs:MeasurableSet s) (hsU:s⊆U) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 ∀ (hi:IntegrableOn (d8 v) s),IntegrableOn (d8 (v∘rotation a)) (rotation a ⁻¹' s) ∧
   (∫ z in rotation a ⁻¹' s,d8 (v∘rotation a) z) =
    ∫ z in s,d8 v z:=by
 intro d8 hi
 have hm:=(rotation a).measurePreserving.restrict_preimage_emb
  (rotation a).toMeasurableEquiv.measurableEmbedding s
 have hc:IntegrableOn (d8 v∘rotation a) (rotation a ⁻¹' s):=
  (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
 have he:d8 (v∘rotation a)=ᵐ[volume.restrict (rotation a ⁻¹' s)]
   d8 v∘rotation a:=by
  filter_upwards [ae_restrict_mem (hs.preimage (rotation a).continuous.measurable)] with z hz
  exact azM a
   ((hv.contDiffAt (hU.mem_nhds (hsU hz))).differentiableAt (by norm_num))
 refine ⟨hc.congr he.symm,?_⟩
 rw [integral_congr_ae he]
 exact (rotation a).measurePreserving.setIntegral_preimage_emb
  (rotation a).toMeasurableEquiv.measurableEmbedding (d8 v) s
section J
open Metric
set_option maxHeartbeats 480000 in
lemma a16 {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {y a b:ℝ} (hab:a<b) :
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 ∀ (ha:a∈i5 c r y) (hb:b∈i5 c r y) {f ρ:ℝ->ℝ} (hf:ContDiffOn ℝ 1 f (i5 c r y)) (bK:f a=1) (hzero:f b=0) (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x) (uq: ∀ x∈Icc a b∩i5 c r y,|deriv f x| ≤ ρ x) (qT: ∀ i p q u v,
   (⟨p,y⟩:ℂ)∈closedBall (c i) (r i) →
   (⟨q,y⟩:ℂ)∈closedBall (c i) (r i) →
   MapClusterPt u (𝓝[i5 c r y] p) f →
   MapClusterPt v (𝓝[i5 c r y] q) f -> |v - u| ≤ A i),1≤(∫ x,ρ x) +
   ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=by
 intro i5 ha hb f ρ hf bK hzero hρ a0 uq qT
 apply WO c r A hr hA av hab ha hb (f:=fun x=>1 - f x)
  (contDiffOn_const.sub hf) (by simp [bK]) (by simp [hzero]) hρ a0
 ·intro x hx
  simpa only [deriv_const_sub,abs_neg] using uq x hx
 ·intro i p q u v hp hq hu hv
  have hc:Continuous (fun t:ℝ=>1 - t):=continuous_const.sub continuous_id
  have hu':MapClusterPt (1 - u) (𝓝[i5 c r y] p) f:=by
   simpa only [Function.comp_def,sub_sub_cancel] using hu.continuousAt_comp hc.continuousAt
  have hv':MapClusterPt (1 - v) (𝓝[i5 c r y] q) f:=by
   simpa only [Function.comp_def,sub_sub_cancel] using hv.continuousAt_comp hc.continuousAt
  have h:=qT i p q (1 - u) (1 - v) hp hq hu' hv'
  rw [show (1 - v) - (1 - u)=u - v by ring,abs_sub_comm] at h
  exact h
lemma a7q {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) {L:ℝ} (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (hL:0≤L) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v (⋃ i,closedBall (c i) (r i))ᶜ) {W:Set ℂ} (hW:MeasurableSet W) (hWB:W⊆closedBall 0 L) :
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 ∀ (aF:IntegrableOn (d8 v) W) (qT: ∀ i p q u w,p∈closedBall (c i) (r i)->q∈closedBall (c i) (r i) →
   MapClusterPt u (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] p) v →
   MapClusterPt w (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] q) v -> |w - u| ≤ A i) {J:Set ℝ} (hJ:MeasurableSet J) (dT: ∀ y∈J,∃ a b:ℝ,a<b∧a∈i5 c r y ∧
   b∈i5 c r y∧bX y a∈closedBall 0 L ∧
   bX y b∈closedBall 0 L∧((v (bX y a)=0∧v (bX y b)=1) ∨
    (v (bX y a)=1∧v (bX y b)=0)) ∧
   ∀ x∈Icc a b∩i5 c r y,bX y x∈W),(volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt
   (∫ z in W,d8 v z) +
   ∑ i,2*r i*A i:=by
 intro i5 bX d8 aF qT J hJ dT
 let xx (v:ℂ->ℝ) (z:ℂ):ℝ:=
  Real.sqrt (d8 v z)
 let U:=(⋃ i,closedBall (c i) (r i))ᶜ
 let E:=W
 let ρ:=E.indicator (xx v)
 have WO: ∀ {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {y a b:ℝ} (hab:a<b) (ha:a∈i5 c r y) (hb:b∈i5 c r y) {f ρ:ℝ->ℝ} (hf:ContDiffOn ℝ 1 f (i5 c r y)) (hzero:f a=0) (bK:f b=1) (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x) (uq: ∀ x∈Icc a b∩i5 c r y,|deriv f x| ≤ ρ x) (qT: ∀ i p q u v,(⟨p,y⟩:ℂ)∈closedBall (c i) (r i)->(⟨q,y⟩:ℂ)∈closedBall (c i) (r i)->MapClusterPt u (𝓝[i5 c r y] p) f->MapClusterPt v (𝓝[i5 c r y] q) f -> |v - u| ≤ A i),1≤(∫ x,ρ x) + ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=@WO
 have ace: ∀ (y:ℝ),ContDiff ℝ 1 (bX y):=@ace
 have QT: ∀ (v:ℂ->ℝ) (z:ℂ),xx v z ^ 2=d8 v z:=@QT
 have alC: ∀ {v:ℂ->ℝ} {E:Set ℂ} (hE:MeasurableSet E) (aF:IntegrableOn (d8 v) E),MemLp (E.indicator (xx v)) 2 volume:=@alC
 have aha: ∀ {v:ℂ->ℝ} {x y:ℝ} (hv:DifferentiableAt ℝ v (bX y x)),|deriv (v∘bX y) x| ≤ xx v (bX y x):=@aha
 have Mc: ∀ {U:Set ℂ} {v:ℂ->ℝ} {x y t:ℝ} (h:MapClusterPt t (𝓝[bX y ⁻¹' U] x) (v∘bX y)),MapClusterPt t (𝓝[U] (bX y x)) v:=@Mc
 have a16: ∀ {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {y a b:ℝ} (hab:a<b) (ha:a∈i5 c r y) (hb:b∈i5 c r y) {f ρ:ℝ->ℝ} (hf:ContDiffOn ℝ 1 f (i5 c r y)) (bK:f a=1) (hzero:f b=0) (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x) (uq: ∀ x∈Icc a b∩i5 c r y,|deriv f x| ≤ ρ x) (qT: ∀ i p q u v,(⟨p,y⟩:ℂ)∈closedBall (c i) (r i)->(⟨q,y⟩:ℂ)∈closedBall (c i) (r i)->MapClusterPt u (𝓝[i5 c r y] p) f->MapClusterPt v (𝓝[i5 c r y] q) f -> |v - u| ≤ A i),1≤(∫ x,ρ x) + ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=@a16
 have hU:IsOpen U:=(isClosed_iUnion_of_finite (fun i=> isClosed_closedBall)).isOpen_compl
 have hE:MeasurableSet E:=hW
 have hρ:MemLp ρ 2 volume:=alC hE aF
 have uD: ∀ z,0≤ρ z:=fun _=> indicator_nonneg
  (fun z _=>Real.sqrt_nonneg (d8 v z)) _
 have HQ:support ρ⊆closedBall 0 L:=by
  intro z hz
  by_contra h
  exact hz (indicator_of_notMem (fun he:z∈E=>h (hWB he)) _)
 have HP:=(Wk hL hρ uD HQ).1
 have hp:Integrable (fun p:ℝ × ℝ=>ρ ⟨p.1,p.2⟩):=
  ((Complex.volume_preserving_equiv_real_prod.symm
   Complex.measurableEquivRealProd).integrable_comp HP.aestronglyMeasurable).mpr HP
 have F1:J⊆Icc (-L) L:=by
  intro y hy
  obtain ⟨a,_,_,_,_,ha,_⟩:=dT y hy
  simpa only [Complex.zero_im,zero_sub,zero_add] using
   (Md (0:ℂ)).mp ⟨a,ha⟩
 have FZ:volume J ≠ ⊤:=ne_of_lt ((measure_mono F1).trans_lt measure_Icc_lt_top)
 have ee: ∀ᵐ y ∂volume.restrict J,1≤(∫ x:ℝ,ρ ⟨x,y⟩) +
   ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=by
  filter_upwards [ae_restrict_of_ae hp.prod_left_ae,ae_restrict_mem hJ] with y hiy hy
  obtain ⟨a,b,hab,haD,hbD,haB,hbB,ra,tc⟩:=dT y hy
  have hf:ContDiffOn ℝ 1 (v∘bX y) (i5 c r y):=
   hv.comp (ace y).contDiffOn (fun _ hx=>hx)
  have uq: ∀ x∈Icc a b∩i5 c r y,
    |deriv (v∘bX y) x| ≤ ρ (bX y x):=by
   intro x hx
   have hxE:bX y x∈E:=tc x hx
   change |deriv (v∘bX y) x| ≤ E.indicator (xx v) (bX y x)
   rw [indicator_of_mem hxE]
   exact aha ((hv.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by norm_num))
  have hcl: ∀ i p q u w,
    (⟨p,y⟩:ℂ)∈closedBall (c i) (r i) →
    (⟨q,y⟩:ℂ)∈closedBall (c i) (r i) →
    MapClusterPt u (𝓝[i5 c r y] p) (v∘bX y) →
    MapClusterPt w (𝓝[i5 c r y] q) (v∘bX y) -> |w - u| ≤ A i:=by
   intro i p q u w hp hq hu hw
   exact qT i _ _ u w hp hq (Mc hu)
    (Mc hw)
  rcases ra with ⟨hzero,bK⟩ | ⟨bK,hzero⟩
  ·exact WO c r A hr hA av hab haD hbD hf hzero bK hiy
    (fun x=>uD _) uq hcl
  ·exact a16 c r A hr hA av hab haD hbD hf bK hzero hiy
    (fun x=>uD _) uq hcl
 have h:=ajd c r A FZ hr hA hL hρ uD HQ ee
 have hsq:(fun z=>ρ z ^ 2)=E.indicator (d8 v):=by
  funext z
  by_cases hz:z∈E
  ·simp only [ρ,indicator_of_mem hz,QT]
  ·simp only [ρ,indicator_of_notMem hz,zero_pow (by norm_num:2≠0)]
 rw [hsq,integral_indicator hE] at h
 exact h
set_option maxHeartbeats 480000 in
lemma YP (a:Circle) {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) {L:ℝ} (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (hL:0≤L) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) (aq: ∀ i,closedBall (c i) (r i)⊆closedBall 0 L) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v (⋃ i,closedBall (c i) (r i))ᶜ) {W:Set ℂ} (hW:MeasurableSet W) (hWU:W⊆(⋃ i,closedBall (c i) (r i))ᶜ) (hWB:W⊆closedBall 0 L) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let ey (a:Circle) (y x:ℝ):ℂ:=rotation a (bX y x)
 ∀ (aF:IntegrableOn (d8 v) W) (qT: ∀ i p q u w,p∈closedBall (c i) (r i)->q∈closedBall (c i) (r i) →
   MapClusterPt u (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] p) v →
   MapClusterPt w (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] q) v -> |w - u| ≤ A i) {J:Set ℝ} (hJ:MeasurableSet J) (dT: ∀ y∈J,∃ s t:ℝ,s≠t ∧
   ey a y s∈(⋃ i,closedBall (c i) (r i))ᶜ ∧
   ey a y t∈(⋃ i,closedBall (c i) (r i))ᶜ ∧
   ey a y s∈closedBall 0 L∧ey a y t∈closedBall 0 L ∧
   v (ey a y s)=0∧v (ey a y t)=1 ∧
   ∀ x∈uIcc s t,ey a y x∈(⋃ i,closedBall (c i) (r i))ᶜ →
    ey a y x∈W),(volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt
   (∫ z in W,d8 v z)+2*L*Real.sqrt (∑ i,A i ^ 2):=by
 intro bX d8 ey aF qT J hJ dT
 let R:=rotation a
 let U:=(⋃ i,closedBall (c i) (r i))ᶜ
 let V:=(⋃ i,closedBall (R.symm (c i)) (r i))ᶜ
 have hU:IsOpen U:=(isClosed_iUnion_of_finite fun _=> isClosed_closedBall).isOpen_compl
 have hVU:V=R ⁻¹' U:=by
  simp only [V,U,preimage_compl,preimage_iUnion,R.preimage_closedBall]
 have hvV:ContDiffOn ℝ 1 (v∘R) V:=by
  rw [hVU]
  exact hv.comp R.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx=>hx)
 obtain ⟨hiV,heV⟩:=aY6 a hU hv hW hWU aF
 have bV (z:ℂ):z∈R ⁻¹' closedBall (0:ℂ) L ↔ z∈closedBall 0 L:=by
  simp only [R.preimage_closedBall,map_zero]
 have hdV:Pairwise (Disjoint on fun i=>closedBall (R.symm (c i)) (r i)):=by
  intro i j hij
  simpa only [R.preimage_closedBall] using (av hij).preimage R
 have aNe: ∀ i p q u w,p∈closedBall (R.symm (c i)) (r i) →
   q∈closedBall (R.symm (c i)) (r i) →
   MapClusterPt u (𝓝[V] p) (v∘R)->MapClusterPt w (𝓝[V] q) (v∘R) →
   |w - u| ≤ A i:=by
  intro i p q u w hp hq hu hw
  apply qT i (R p) (R q) u w
  ·change p∈R ⁻¹' closedBall (c i) (r i)
   rwa [R.preimage_closedBall]
  ·change q∈R ⁻¹' closedBall (c i) (r i)
   rwa [R.preimage_closedBall]
  ·apply MapClusterPt.of_comp _ hu
   rw [hVU]
   exact tendsto_nhdsWithin_iff.mpr
    ⟨R.continuous.continuousAt.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  ·apply MapClusterPt.of_comp _ hw
   rw [hVU]
   exact tendsto_nhdsWithin_iff.mpr
    ⟨R.continuous.continuousAt.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
 have hp:(volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt
   (∫ z in R ⁻¹' W,d8 (v∘R) z) + ∑ i,2*r i*A i:=
  a7q
   (fun i=>R.symm (c i)) r A hr hA hL hdV hvV
   (hW.preimage R.continuous.measurable)
   (fun z hz=>(bV z).mp (hWB hz)) hiV aNe hJ ?_
 ·rw [heV] at hp
  have ht:=ami c r A hr hL av aq
  rw [MY c r A hr] at ht
  exact hp.trans (add_le_add le_rfl ht)
 intro y hy
 obtain ⟨s,t,hst,hs,ht,hsB,htB,hs0,ht1,nT⟩:=dT y hy
 have bw (x:ℝ):bX y x∈V ↔ ey a y x∈U:=by
  rw [hVU]
  rfl
 rcases lt_or_gt_of_ne hst with hlt | hgt
 ·refine ⟨s,t,hlt,(bw s).mpr hs,(bw t).mpr ht,
   (bV _).mp hsB,(bV _).mp htB,Or.inl ⟨hs0,ht1⟩,?_⟩
  intro x hx
  exact nT x (Icc_subset_uIcc hx.1) ((bw x).mp hx.2)
 ·refine ⟨t,s,hgt,(bw t).mpr ht,(bw s).mpr hs,
   (bV _).mp htB,(bV _).mp hsB,Or.inr ⟨ht1,hs0⟩,?_⟩
  intro x hx
  exact nT x (Icc_subset_uIcc' hx.1) ((bw x).mp hx.2)
end J
section J
open Metric
open scoped ComplexConjugate
lemma IM (t:ℝ):(1+(t:ℂ)*Complex.I:ℂ)≠0:=by
 intro h
 have:=congrArg Complex.re h
 simp at this
lemma axm :
 let JC (z:ℂ) (hz:z≠0):Circle:=
  ⟨z/(‖z‖: ℂ),mem_sphere_zero_iff_norm.mpr (by
   rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
   exact div_self (norm_ne_zero_iff.mpr hz))⟩
 let tM (t:ℝ):Circle:=
  JC (1+(t:ℂ)*Complex.I) (IM t)
 Continuous (fun t:ℝ=>(tM t:ℂ)):=by
 intro JC tM
 change Continuous (fun t:ℝ=>(1+(t:ℂ)*Complex.I) /
  ((‖1+(t:ℂ)*Complex.I‖: ℝ):ℂ))
 apply Continuous.div
 ·fun_prop
 ·fun_prop
 ·intro t
  exact_mod_cast norm_ne_zero_iff.mpr (IM t)
lemma bhX :
 let JC (z:ℂ) (hz:z≠0):Circle:=
  ⟨z/(‖z‖: ℂ),mem_sphere_zero_iff_norm.mpr (by
   rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
   exact div_self (norm_ne_zero_iff.mpr hz))⟩
 let tM (t:ℝ):Circle:=
  JC (1+(t:ℂ)*Complex.I) (IM t)
 (tM 0:ℂ)=1:=by
 intro JC tM
 simp [tM,JC]
set_option maxHeartbeats 480000 in
lemma aGu {v:ℂ} (hv:v≠0) (w:ℂ) {δ:ℝ} (hδ:0<δ) :
 ∃ a:Circle,(rotation a v).im≠0 ∧ |(rotation a w).im| < δ:=by
 let JC (z:ℂ) (hz:z≠0):Circle:=
  ⟨z/(‖z‖: ℂ),mem_sphere_zero_iff_norm.mpr (by
   rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
   exact div_self (norm_ne_zero_iff.mpr hz))⟩
 let tM (t:ℝ):Circle:=
  JC (1+(t:ℂ)*Complex.I) (IM t)
 have axm:Continuous (fun t:ℝ=>(tM t:ℂ)):=@axm
 have bhX:(tM 0:ℂ)=1:=@bhX
 have lM: ∃ b:Circle,((b:ℂ)*w).im=0:=by
  by_cases hw:w=0
  ·exact ⟨1,by simp [hw]⟩
  ·refine ⟨JC (conj w) (by
    intro h
    apply hw
    simpa only [map_zero,Complex.conj_conj] using congrArg conj h),?_⟩
   simp [JC,div_mul_eq_mul_div,Complex.div_im,Complex.mul_im]
   exact Or.inl (by ring)
 obtain ⟨b,hb⟩:=lM
 let v':=(b:ℂ)*v
 let w':=(b:ℂ)*w
 have hv':v'≠0:=mul_ne_zero (Circle.coe_ne_zero b) hv
 have hw':w'.im=0:=hb
 have dZ:Continuous (fun t:ℝ => |((tM t:ℂ)*w').im|):=by
  exact (Complex.continuous_im.comp (axm.mul continuous_const)).abs
 have bh: ∀ᶠ t in 𝓝 (0:ℝ),|((tM t:ℂ)*w').im| < δ:=by
  apply (isOpen_lt dZ continuous_const).mem_nhds
  change |((tM 0:ℂ)*w').im| < δ
  simpa only [bhX,one_mul,hw',abs_zero] using hδ
 by_cases him:v'.im=0
 ·have hre:v'.re≠0:=by
   intro h
   apply hv'
   exact Complex.ext (by simpa using h) (by simpa using him)
  obtain ⟨ε,hε,he⟩:=Metric.mem_nhds_iff.mp bh
  let t:=ε/2
  have ht:t≠0:=ne_of_gt (half_pos hε)
  have htm:t∈ball (0:ℝ) ε:=by
   simp only [mem_ball,dist_zero_right,Real.norm_eq_abs,t,
    abs_of_pos (half_pos hε)]
   linarith
  refine ⟨tM t*b,?_,?_⟩
  ·change (((tM t:ℂ)*(b:ℂ))*v).im≠0
   rw [mul_assoc]
   change ((tM t:ℂ)*v').im≠0
   simp only [tM,JC,div_mul_eq_mul_div,Complex.div_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.normSq_ofReal,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    zero_add,Complex.mul_re,Complex.I_re,Complex.I_im,mul_one,add_zero,him]
   simp only [zero_div,sub_zero]
   exact div_ne_zero (mul_ne_zero (mul_ne_zero ht hre)
    (norm_ne_zero_iff.mpr (IM t)))
    (mul_ne_zero (norm_ne_zero_iff.mpr (IM t))
     (norm_ne_zero_iff.mpr (IM t)))
  ·simpa only [rotation_apply,Circle.coe_mul,mul_assoc,w'] using (show |((tM t:ℂ)*w').im| < δ from he htm)
 ·refine ⟨b,?_,?_⟩
  ·exact him
  ·simpa only [rotation_apply,hb,abs_zero] using hδ
lemma aGt {Q:Set ℂ} (hQ:IsConnected Q) (hnt:Q.Nontrivial)
  {x:ℂ} (hx:x∈Q) (c:ℂ) {δ:ℝ} (hδ:0<δ) :
  ∃ (a:Circle) (s t:ℝ),s<t ∧
   Icc s t⊆(fun z=>(rotation a z).im) '' Q ∩
    Ioo ((rotation a c).im - δ) ((rotation a c).im+δ):=by
 obtain ⟨y,hy,hyx⟩:=hnt.exists_ne x
 obtain ⟨a,mH,iW⟩:=aGu (sub_ne_zero.mpr hyx) (x - c) hδ
 let p:ℂ->ℝ:=fun z=>(rotation a z).im
 have hp:Continuous p:=Complex.continuous_im.comp (rotation a).continuous
 have hpQ:=hQ.isPreconnected.image p hp.continuousOn
 have hpx:p x∈p '' Q:=mem_image_of_mem _ hx
 have hpy:p y∈p '' Q:=mem_image_of_mem _ hy
 have hne:p y≠p x:=by
  intro he
  apply mH
  simpa only [map_sub,Complex.sub_im,sub_eq_zero] using he
 have hxc:p c - δ<p x∧p x<p c+δ:=by
  change |(rotation a (x - c)).im| < δ at iW
  rw [map_sub,Complex.sub_im,abs_lt] at iW
  constructor <;> linarith [iW.1,iW.2]
 rcases lt_or_gt_of_ne hne with hlt | hgt
 ·obtain ⟨s,hs,hsx⟩:=exists_between (max_lt hlt hxc.1)
  refine ⟨a,s,p x,hsx,?_⟩
  intro z hz
  refine ⟨hpQ.Icc_subset hpy hpx ⟨(le_max_left _ _).trans (hs.le.trans hz.1),hz.2⟩,?_⟩
  exact ⟨lt_of_lt_of_le ((le_max_right _ _).trans_lt hs) hz.1,
   lt_of_le_of_lt hz.2 hxc.2⟩
 ·obtain ⟨t,hxt,ht⟩:=exists_between (lt_min hgt hxc.2)
  refine ⟨a,p x,t,hxt,?_⟩
  intro z hz
  refine ⟨hpQ.Icc_subset hpx hpy ⟨hz.1,hz.2.trans (ht.le.trans (min_le_left _ _))⟩,?_⟩
  exact ⟨lt_of_lt_of_le hxc.1 hz.1,
   lt_of_le_of_lt hz.2 (ht.trans_le (min_le_right _ _))⟩
end J
section J
open Metric
open scoped NNReal
lemma anN {G U:Set Sphere} (e:G ≃ₜ U) (F:ℂ->ℂ) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 let nt {G U:Set Sphere} (e:G ≃ₜ U) (F:ℂ->ℂ):U->Sphere:=
  fun x=>bB F (e.symm x).val
 ∀ (hF:IsConformalOn (bB F) G),Continuous (nt e F):=by
 intro bB nt hF
 have hc:Continuous (fun x:G=>bB F x.val):=
  continuousOn_iff_continuous_domRestrict.mp (fun x hx=>(hF x hx).1.continuousWithinAt)
 exact hc.comp e.symm.continuous
end J
section J
open Metric
open scoped NNReal Classical
lemma bbz :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {G U:Set Sphere} (e:G ≃ₜ U) (F:ℂ->ℂ) (y₀:Sphere) {W:Set Sphere} (hW:OnePoint.infty∉W),
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 let nt {G U:Set Sphere} (e:G ≃ₜ U) (F:ℂ->ℂ):U->Sphere:=
  fun x=>bB F (e.symm x).val
 ∀ x:U,nt e F x∈W →
   nt e F x =
    (F (finiteCoord (c1 e y₀ x.val)):Sphere):=by
 intro gMet G U e F y₀ W hW
 intro c1 bB nt
 intro x hx
 have Rh: ∀ (F:ℂ->ℂ),bB F OnePoint.infty=OnePoint.infty:=@Rh
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 have mb:c1 e y₀ x.val=(e.symm x).val:=by
  simp only [c1,dif_pos x.property]
 rw [mb]
 change bB F (e.symm x).val=_
 cases hy:(e.symm x).val using OnePoint.rec with
 | infty =>
  apply (hW ?_).elim
  simpa only [nt,hy,Rh] using hx
 | coe z=> simp only [g4,fP]
end J
section J
open Metric
open scoped NNReal
lemma bbA {G U:Set Sphere} (e:G ≃ₜ U) (π:Sphere->Sphere) (he: ∀ x:G,(e x).val=π x.val) (F:ℂ->ℂ) (z:ℂ) (hz:(z:Sphere)∈G) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 let nt {G U:Set Sphere} (e:G ≃ₜ U) (F:ℂ->ℂ):U->Sphere:=
  fun x=>bB F (e.symm x).val
 nt e F ⟨π (z:Sphere),(he ⟨_,hz⟩) ▸ (e ⟨_,hz⟩).property⟩ =
   (F z:Sphere):=by
 intro bB nt
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 have h:(⟨π (z:Sphere),(he ⟨_,hz⟩) ▸ (e ⟨_,hz⟩).property⟩:U)=e ⟨_,hz⟩:=
  Subtype.ext (he ⟨(z:Sphere),hz⟩).symm
 simp only [nt,h,e.symm_apply_apply,g4]
lemma aGC {K:Set ℂ} (hK:IsCompact K) (hKn:K.Nonempty)
  {D:Set ℂ} (hD:IsClosed D) (hDn:D.Nonempty) (hKD:Disjoint K D) :
  ∃ δ:ℝ,0<δ ∧ ∀ z∈K,δ≤ infDist z D:=by
 obtain ⟨z,hz,lv⟩:=hK.exists_isMinOn hKn (continuous_infDist_pt D).continuousOn
 exact ⟨infDist z D,(hD.notMem_iff_infDist_pos hDn).mp
  (fun hd=>disjoint_left.mp hKD hz hd),lv⟩
end J
lemma aDO {G:Set Sphere} (hG:IsOpen G) (F:ℂ->ℂ) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 ∀ (hF:IsConformalOn (bB F) G),∃ F₀:ℂ->ℂ,Measurable F₀ ∧
   ContDiffOn ℝ (⊤: ℕ∞) F₀ (((↑):ℂ->Sphere) ⁻¹' G) ∧
   EqOn F₀ F (((↑):ℂ->Sphere) ⁻¹' G):=by
 intro bB hF
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 classical
 let D:=((↑):ℂ->Sphere) ⁻¹' G
 have hs:ContDiffOn ℝ (⊤: ℕ∞) F D:=by
  intro z hz
  have ha:=EI hG hF hz
   (by simp only [g4];exact OnePoint.coe_ne_infty _)
  simp only [g4,fP] at ha
  exact (ha.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
 let F₀:ℂ->ℂ:=D.piecewise F (fun _=>0)
 have hEq:EqOn F₀ F D:=fun z hz=>piecewise_eq_of_mem D F (fun _=>0) hz
 exact ⟨F₀,hs.continuousOn.measurable_piecewise continuousOn_const
  (hG.preimage OnePoint.continuous_coe).measurableSet,
  hs.congr hEq,hEq⟩
lemma bby {G U:Set Sphere} (e:G ≃ₜ U) {F₀ F:ℂ->ℂ} (hEq:EqOn F₀ F (((↑):ℂ->Sphere) ⁻¹' G)) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 let nt {G U:Set Sphere} (e:G ≃ₜ U) (F:ℂ->ℂ):U->Sphere:=
  fun x=>bB F (e.symm x).val
 nt e F₀=nt e F:=by
 intro bB nt
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 funext x
 unfold nt
 have hy:(e.symm x).val∈G:=(e.symm x).property
 cases h:(e.symm x).val using OnePoint.rec with
 | infty=>rfl
 | coe z =>
  simp only [g4]
  have hz:z∈((↑):ℂ->Sphere) ⁻¹' G:=by
   change (z:Sphere)∈G
   simpa only [h] using hy
  have fL:F₀ z=F z:=hEq hz
  exact congrArg ((↑):ℂ->Sphere) fL
section J
open Metric
lemma aCg
  {π:Sphere->Sphere} (hπ:Continuous π) {E:Set Sphere}
  (hE:π OnePoint.infty∈interior E) :
  ∃ R:ℝ,0<R ∧ ∀ z:ℂ,R ≤ ‖z‖ -> π (z:Sphere)∈E:=by
 let V:=π ⁻¹' interior E
 have hV:IsOpen V:=isOpen_interior.preimage hπ
 have aL:OnePoint.infty∈V:=hE
 have hK:IsCompact (((↑):ℂ->Sphere) ⁻¹' V)ᶜ:=
  ((OnePoint.isOpen_iff_of_mem aL).mp hV).2
 obtain ⟨R,hR,hbound⟩:=hK.isBounded.exists_pos_norm_lt
 refine ⟨R,hR,?_⟩
 intro z hz
 apply interior_subset
 by_contra h
 exact (not_lt_of_ge hz) (hbound z h)
end J
section J
open scoped ENNReal
variable {X:Type} (R:X->X->ℝ≥0∞ -> Prop)
lemma a5K (a b:ℝ≥0∞):min 1 (a+b)≤ min 1 a+b:=by
 by_cases ha:1≤a
 ·rw [min_eq_left ha]
  exact (min_le_left _ _).trans le_self_add
 ·rw [min_eq_right (le_of_not_ge ha)]
  exact min_le_right _ _
end J
section J
variable {X:Type} [TopologicalSpace X]
lemma DA (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (s:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 kU γ δ h (bs ⊥ (cm 1) s)=γ s:=by
 intro bs cm kU
 have tR: ∀ (a b t:unitInterval),(bs a b t:ℝ)=((b:ℝ) - a)*t+a:=@tR
 change ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans
  (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))) _=_
 rw [Path.trans_apply]
 have nQ:(bs ⊥ (cm 1) s:ℝ)≤1/2:=by
  rw [tR]
  simp only [cm,pow_one]
  change ((1:ℝ)/2 - 0)*(s:ℝ)+0≤1/2
  nlinarith [s.property.2]
 rw [dif_pos nQ]
 apply congrArg γ
 apply Subtype.ext
 simp only [tR,cm,pow_one]
 change 2*((1/2 - 0)*(s:ℝ)+0)=(s:ℝ)
 ring
set_option maxHeartbeats 480000 in
lemma Ie (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (s:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 kU γ δ h (bs (cm 1) ⊤ s)=δ s:=by
 intro bs cm kU
 have tR: ∀ (a b t:unitInterval),(bs a b t:ℝ)=((b:ℝ) - a)*t+a:=@tR
 have l3: ∀ (a b:unitInterval),bs a b ⊥ = a:=@l3
 change ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans
  (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))) _=_
 rw [Path.trans_apply]
 split_ifs with ht
 ·have hs:(s:ℝ)=0:=by
   have hs0:=s.property.1
   have hh:(1 - 1/2)*(s:ℝ)+1/2≤(1:ℝ)/2:=by
    rw [tR] at ht
    simpa only [cm,pow_one,Set.Icc.coe_top] using ht
   linarith
  have hs':s = ⊥:=Subtype.ext hs
  subst s
  change γ _=δ ⊥
  rw [← h]
  apply congrArg γ
  apply Subtype.ext
  simp [l3,cm]
 ·apply congrArg δ
  apply Subtype.ext
  simp only [tR,cm,pow_one]
  change 2*((1 - 1/2)*(s:ℝ)+1/2) - 1=(s:ℝ)
  ring
lemma ajU (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (n:ℕ) (s:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 kU γ δ h (bs (cm (n+2)) (cm (n+1)) s) =
   γ (bs (cm (n+1)) (cm n) s):=by
 intro bs cm kU
 have tR: ∀ (a b t:unitInterval),(bs a b t:ℝ)=((b:ℝ) - a)*t+a:=@tR
 have DA (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (s:unitInterval):kU γ δ h (bs ⊥ (cm 1) s)=γ s:=DA (γ:=γ) (δ:=δ) (h:=h) (s:=s)
 have he:bs (cm (n+2)) (cm (n+1)) s =
   bs ⊥ (cm 1)
    (bs (cm (n+1)) (cm n) s):=by
  apply Subtype.ext
  simp only [tR,cm,pow_succ,pow_zero,one_mul]
  change ((1/2:ℝ)^n*(1/2) - (1/2)^n*(1/2)*(1/2))*(s:ℝ) +
   (1/2)^n*(1/2)*(1/2) =
   ((1/2)-0)*(((1/2)^n - (1/2)^n*(1/2))*(s:ℝ)+(1/2)^n*(1/2))+0
  ring
 rw [he,DA]
 all_goals assumption
lemma ajW (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) :
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 kU γ δ h ⊥ = γ ⊥:=by
 intro kU
 simpa only [l3] using DA γ δ h ⊥
lemma ajV (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) :
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 kU γ δ h ⊤ = δ ⊤:=by
 intro kU
 simpa only [kC] using Ie γ δ h ⊤
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma a1c (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (m:X->ℝ≥0∞) (hm:m (γ ⊤)=0) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 d5 (kU γ δ h) (Ioo (⊥: unitInterval) ⊤) m =
   d5 γ (Ioo (⊥: unitInterval) ⊤) m+d5 δ (Ioo (⊥: unitInterval) ⊤) m:=by
 intro d5 kU
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 have Ds: ∀ {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) {a b:unitInterval} (hab:a<b),d5 (fo a b γ) (Ioo (⊥: unitInterval) ⊤) m=d5 γ (Ioo a b) m:=@Ds
 let c:=cm 1
 have Jx: ∀ {T X:Type} (γ:T->X) (m:X->ℝ≥0∞) {A C:Set T} (eK:Disjoint A C),d5 γ (A∪C) m=d5 γ A m+d5 γ C m:=@Jx
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have BY: ∀ (n:ℕ),(⊥: unitInterval)<cm n:=@BY
 have BZ:cm 0 = ⊤:=@BZ
 have lJ:StrictAnti cm:=@lJ
 have Ey: ∀ {T X:Type} (m:X->ℝ≥0∞) {γ η:T->X} {A:Set T} (h:EqOn γ η A),d5 γ A m=d5 η A m:=@Ey
 have DA (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (s:unitInterval):kU γ δ h (bs ⊥ (cm 1) s)=γ s:=DA (γ:=γ) (δ:=δ) (h:=h) (s:=s)
 have gI:kU γ δ h c=γ ⊤:=by
  simpa only [kC] using DA γ δ h ⊤
 have kP:d5 (kU γ δ h) (Ioo (⊥: unitInterval) ⊤) m =
   d5 (kU γ δ h) (Ioo ⊥ c∪Ioo c ⊤) m:=by
  apply Jv
  ·rintro t (ht | ht)
   ·exact ⟨ht.1,ht.2.trans_le le_top⟩
   ·exact ⟨lt_of_le_of_lt bot_le ht.1,ht.2⟩
  ·intro t ht
   have he:t=c:=by
    rcases lt_trichotomy t c with hlt | he | hgt
    ·exact (ht.2 (Or.inl ⟨ht.1.1,hlt⟩)).elim
    ·exact he
    ·exact (ht.2 (Or.inr ⟨hgt,ht.1.2⟩)).elim
   rw [he,gI,hm]
 rw [kP,Jx _ _ (by
  apply disjoint_left.mpr
  intro t ht hs
  exact ht.2.not_gt hs.1)]
 congr 1
 ·rw [← Ds (kU γ δ h) m (BY 1)]
  apply Ey
  intro t _
  exact DA γ δ h t
 ·have hc:c<(⊤: unitInterval):=by
   exact (BZ ▸ lJ (by omega:0<1))
  rw [← Ds (kU γ δ h) m hc]
  apply Ey
  intro t _
  exact Ie γ δ h t
lemma as7 (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 fW (fH γ) m=fW γ m:=by
 intro fW fH
 exact unitInterval.symmHomeomorph.toEquiv.tsum_eq (fun t=> m (γ t))
lemma aZz (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 d5 (fH γ) (Ioo (⊥: unitInterval) ⊤) m =
   d5 γ (Ioo (⊥: unitInterval) ⊤) m:=by
 intro d5 fH
 have bn: ∀ s∈Ioo (⊥: unitInterval) ⊤,unitInterval.symm s∈Ioo (⊥: unitInterval) ⊤:=by
  intro s hs
  constructor
  ·change (0:ℝ)<1 - (s:ℝ)
   exact sub_pos.mpr hs.2
  ·change 1 - (s:ℝ)<(1:ℝ)
   have a0:(0:ℝ)< s:=hs.1
   linarith
 have he:unitInterval.symm '' Ioo (⊥: unitInterval) ⊤ = Ioo ⊥ ⊤:=by
  ext t
  constructor
  ·rintro ⟨s,hs,rfl⟩
   exact bn s hs
  ·intro ht
   refine ⟨unitInterval.symm t,?_,unitInterval.symm_symm t⟩
   exact bn t ht
 exact (Jw γ unitInterval.symm unitInterval.symm_bijective.injective
  (Ioo (⊥: unitInterval) ⊤) m).symm.trans (congrArg (fun A=>d5 γ A m) he)
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
 [MeasurableSpace C(unitInterval,X)]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] in
lemma Ye (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) (hzero:m (γ ⊥)=0) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let h8 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,if t = ⊤ then 0 else m (γ t)
 h8 γ m=d5 γ (Ioo (⊥: unitInterval) ⊤) m:=by
 intro d5 h8
 have Yf (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):h8 γ m=d5 γ (Iio (⊤: unitInterval)) m:=Yf (γ:=γ) (m:=m)
 rw [Yf]
 apply Jv
 ·exact fun _ h=>h.2
 ·intro t ht
  have he:t = ⊥:=by
   by_contra hn
   exact ht.2 ⟨bot_lt_iff_ne_bot.mpr hn,ht.1⟩
  exact he ▸ hzero
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma adV (γ:C(unitInterval,X)) {U A:Set X} (hU:IsOpen U) (a5:frontier A⊆U) (bc:γ ⊥ ∈ interior A) (bg:γ ⊤ ∉ interior A) :
 ∃t:unitInterval,t < ⊤ ∧ γ t∈interior A∩U:=by
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let s:=dB γ (interior A)
 have UG: ⊥ < s:=Lh γ isOpen_interior bc bg
 have hsU:γ s∈U:=
  a5 (frontier_interior_subset (sM γ isOpen_interior bc bg))
 have Ha:s∈closure (Iio s):=by
  rw [closure_Iio' ⟨⊥,UG⟩]
  exact (le_rfl:s≤ s)
 obtain ⟨t,htU,hts⟩:=mem_closure_iff.mp Ha (γ ⁻¹' U)
  (hU.preimage γ.continuous) hsU
 exact ⟨t,hts.trans_le le_top,DO γ (interior A) hts,htU⟩
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma a1d (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let kU {X:Type} [TopologicalSpace X] (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥):C(unitInterval,X):=
  ((⟨γ,rfl,rfl⟩:Path (γ ⊥) (γ ⊤)).trans (⟨δ,h.symm,rfl⟩:Path (γ ⊤) (δ ⊤))).toContinuousMap
 d5 (kU γ δ h) (Ioo (⊥: unitInterval) ⊤) m =
   d5 γ (Ioo (⊥: unitInterval) ⊤) m +
    d5 δ (Ioo (⊥: unitInterval) ⊤) m+m (γ ⊤):=by
 intro d5 kU
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 have Ds: ∀ {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) {a b:unitInterval} (hab:a<b),d5 (fo a b γ) (Ioo (⊥: unitInterval) ⊤) m=d5 γ (Ioo a b) m:=@Ds
 let c:=cm 1
 have Jx: ∀ {T X:Type} (γ:T->X) (m:X->ℝ≥0∞) {A C:Set T} (eK:Disjoint A C),d5 γ (A∪C) m=d5 γ A m+d5 γ C m:=@Jx
 have Bv: ∀ {T X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞),d5 γ A m = ∑' t,if t∈A then m (γ t) else 0:=@Bv
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have BY: ∀ (n:ℕ),(⊥: unitInterval)<cm n:=@BY
 have BZ:cm 0 = ⊤:=@BZ
 have lJ:StrictAnti cm:=@lJ
 have Ey: ∀ {T X:Type} (m:X->ℝ≥0∞) {γ η:T->X} {A:Set T} (h:EqOn γ η A),d5 γ A m=d5 η A m:=@Ey
 have DA (γ δ:C(unitInterval,X)) (h:γ ⊤ = δ ⊥) (s:unitInterval):kU γ δ h (bs ⊥ (cm 1) s)=γ s:=DA (γ:=γ) (δ:=δ) (h:=h) (s:=s)
 have hc0:(⊥: unitInterval)<c:=BY 1
 have hc1:c<(⊤: unitInterval):=
  BZ ▸ lJ (by omega:0<1)
 have gI:kU γ δ h c=γ ⊤:=by
  simpa only [kC] using DA γ δ h ⊤
 have iM:Ioo (⊥: unitInterval) ⊤ = (Ioo ⊥ c∪Ioo c ⊤)∪{c}:=by
  ext t
  constructor
  ·intro ht
   rcases lt_trichotomy t c with hlt | heq | hgt
   ·exact Or.inl (Or.inl ⟨ht.1,hlt⟩)
   ·exact Or.inr heq
   ·exact Or.inl (Or.inr ⟨hgt,ht.2⟩)
  ·rintro ((ht | ht) | ht)
   ·exact ⟨ht.1,ht.2.trans hc1⟩
   ·exact ⟨hc0.trans ht.1,ht.2⟩
   ·exact ht.symm ▸ ⟨hc0,hc1⟩
 have hd:Disjoint (Ioo (⊥: unitInterval) c) (Ioo c ⊤):=by
  apply disjoint_left.mpr
  intro t ht hs
  exact ht.2.not_gt hs.1
 have hdc:Disjoint (Ioo (⊥: unitInterval) c∪Ioo c ⊤) {c}:=by
  apply disjoint_singleton_right.mpr
  simp
 have gm:d5 (kU γ δ h) {c} m=m (γ ⊤):=by
  rw [Bv]
  simp [gI]
 conv_lhs=>rw [iM]
 rw [Jx _ _ hdc,Jx _ _ hd,gm]
 congr 1
 congr 1
 ·rw [← Ds (kU γ δ h) m hc0]
  exact Ey m (fun t _=>DA γ δ h t)
 ·rw [← Ds (kU γ δ h) m hc1]
  exact Ey m (fun t _=>Ie γ δ h t)
end J
section J
open scoped ENNReal
lemma bg6 :
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 (∑' k,jY (k+1))=1:=by
 intro jY
 have ZD: ∑' k,jY k=2:=@ZD
 have bfh: ∀ (N k:ℕ),jY (N+k)=jY N*jY k:=@bfh
 simp_rw [Nat.add_comm _ 1,bfh]
 rw [ENNReal.tsum_mul_left,ZD]
 simpa only [jY,pow_one] using
  (ENNReal.inv_mul_cancel (a:=2) (by norm_num) (by norm_num))
lemma K3 (D:Type) [Countable D] :
 ∃ c:D->ℝ≥0∞,(∀ s,0<c s)∧(∑' s,c s)≤1:=by
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 classical
 let:=Encodable.ofCountable D
 refine ⟨fun s=>jY (Encodable.encode s+1),fun s=>Y7 _,?_⟩
 exact (ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective
  (fun k=>jY (k+1))).trans_eq bg6
end J
section J
open scoped ENNReal Classical
lemma aAY {X:Type} [TopologicalSpace X]
  (p q:ℕ->ℕ->X) (c:ℕ->ℕ->ℝ≥0∞)
  (p₀ q₀:ℕ->X) (c₀ ε:ℕ->ℝ≥0∞)
  (hp: ∀ j,Tendsto (fun n=>p n j) atTop (𝓝 (p₀ j)))
  (hq: ∀ j,Tendsto (fun n=>q n j) atTop (𝓝 (q₀ j)))
  (hc: ∀ j,Tendsto (fun n=>c n j) atTop (𝓝 (c₀ j)))
  (aH: ∀ j,c₀ j ≠ ∞) (hε: ∀ j,ε j≠0)
  (U V:ℕ->Set X) (hU: ∀ j,U j∈𝓝 (p₀ j)) (hV: ∀ j,V j∈𝓝 (q₀ j)) :
  ∃ N:ℕ->ℕ,∀ j,j≤N j∧p (N j) j∈U j∧q (N j) j∈V j ∧
   c (N j) j≤c₀ j+ε j:=by
 have z7: ∀ j,∃ n,j≤n∧p n j∈U j∧q n j∈V j∧c n j≤c₀ j+ε j:=by
  intro j
  have bE: ∀ᶠ n in atTop,c n j<c₀ j+ε j:=
   (tendsto_order.mp (hc j)).2 _ (ENNReal.lt_add_right (aH j) (hε j))
  have oo: ∀ᶠ n in atTop,j≤n∧p n j∈U j∧q n j∈V j ∧
    c n j≤c₀ j+ε j:=by
   filter_upwards [eventually_ge_atTop j,(hp j).eventually (hU j),
    (hq j).eventually (hV j),bE] with n hn hp' hq' hc'
   exact ⟨hn,hp',hq',hc'.le⟩
  exact oo.exists
 choose N hN using z7
 exact ⟨N,hN⟩
lemma bew (c:ℕ->ℕ->ℝ≥0∞) (N:ℕ->ℕ)
  (c₀ ε:ℕ->ℝ≥0∞) (A η:ℝ≥0∞)
  (aS2: ∀ j,c (N j) j≤c₀ j+ε j)
  (hc:(∑' j,c₀ j)≤A) (hε:(∑' j,ε j)≤η) :
  (∑' j,c (N j) j)≤A+η:=
 (ENNReal.tsum_le_tsum aS2).trans
  ((ENNReal.tsum_add).le.trans (add_le_add hc hε))
end J
lemma a5U {α:Type} [LinearOrder α] (b:ℕ->α) (hb:Monotone b) :
  Pairwise (Disjoint on fun j=>Ioo (b j) (b (j+1))):=by
 intro i j hij
 apply disjoint_left.mpr
 intro t hi hj
 rcases lt_or_gt_of_ne hij with hlt | hgt
 ·exact (hi.2.trans_le (hb (Nat.add_one_le_iff.mpr hlt))).not_ge hj.1.le
 ·exact (hj.2.trans_le (hb (Nat.add_one_le_iff.mpr hgt))).not_ge hi.1.le
section J
variable {X:Type} [MetricSpace X]
lemma aj5 (γ:C(unitInterval,X)) (W:ℕ->Set X) (hW: ∀j,IsOpen (W j)) (cV:Antitone W) (bc:γ ⊥ ∉ W 0) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 Monotone (fun j=>ct γ (W j)):=by
 intro fH dB ct
 have h:=afc (fH γ) W hW cV
  ((sb γ).symm ▸ bc)
 intro i j hij
 exact unitInterval.symm_le_symm.mpr (h hij)
lemma WK (γ:C(unitInterval,X)) (W:ℕ->Set X) (hW: ∀j,IsOpen (W j)) (bY: ∀j,closure (W (j+1))⊆W j) {n:ℕ} (bc:γ ⊥ ∉ W 0) (bg:γ ⊤ ∈ W (n+1)) {j:ℕ} (hj:j≤n) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 ct γ (W j)<ct γ (W (j+1)):=by
 intro fH dB ct
 have cV:Antitone W:=antitone_nat_of_succ_le (fun j=> subset_closure.trans (bY j))
 exact a1u γ (hW (j+1)) (hW j) (bY j)
  (fun h=>bc (cV (Nat.zero_le j) h)) (cV (Nat.add_le_add_right hj 1) bg)
end J
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma aeL {X:Type} [MetricSpace X] [CompactSpace X]
  (x y:ℕ->ℕ->X) (c d:ℕ->ℕ->ℝ≥0∞) (m:ℕ->ℝ≥0∞) :
  ∃ (s:ℕ->ℕ) (x₀ y₀:ℕ->X) (c₀ d₀:ℕ->ℝ≥0∞) (m₀:ℝ≥0∞),
   StrictMono s ∧
   (∀j,Tendsto (fun n=>x (s n) j) atTop (𝓝 (x₀ j))) ∧
   (∀j,Tendsto (fun n=>y (s n) j) atTop (𝓝 (y₀ j))) ∧
   (∀j,Tendsto (fun n=>c (s n) j) atTop (𝓝 (c₀ j))) ∧
   (∀j,Tendsto (fun n=>d (s n) j) atTop (𝓝 (d₀ j))) ∧
   Tendsto (fun n=> m (s n)) atTop (𝓝 m₀):=by
 let v:ℕ->(ℕ->X × X × ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞:=
  fun n=>(fun j=>(x n j,y n j,c n j,d n j),m n)
 obtain ⟨v₀,_,s,hs,hv⟩:=isCompact_univ.tendsto_subseq (fun n=> mem_univ (v n))
 have fh:Tendsto (fun n=>(v (s n)).1) atTop (𝓝 v₀.1):=
  (continuous_fst.tendsto v₀).comp hv
 have hj (j:ℕ):=tendsto_pi_nhds.mp fh j
 have hlast (j:ℕ):=(continuous_snd.tendsto (v₀.1 j)).comp (hj j)
 have bE (j:ℕ):=(continuous_snd.tendsto (v₀.1 j).2).comp (hlast j)
 exact ⟨s,fun j=>(v₀.1 j).1,fun j=>(v₀.1 j).2.1,
  fun j=>(v₀.1 j).2.2.1,fun j=>(v₀.1 j).2.2.2,v₀.2,hs,
  fun j=>(continuous_fst.tendsto (v₀.1 j)).comp (hj j),
  fun j=>(continuous_fst.tendsto (v₀.1 j).2).comp (hlast j),
  fun j=>(continuous_fst.tendsto (v₀.1 j).2.2).comp (bE j),
  fun j=>(continuous_snd.tendsto (v₀.1 j).2.2).comp (bE j),
  (continuous_snd.tendsto v₀).comp hv⟩
lemma aqq
  (c d:ℕ->ℕ->ℝ≥0∞) (m A:ℕ->ℝ≥0∞)
  (c₀ d₀:ℕ->ℝ≥0∞) (m₀ A₀:ℝ≥0∞)
  (hc: ∀j,Tendsto (fun n=>c n j) atTop (𝓝 (c₀ j)))
  (hd: ∀j,Tendsto (fun n=>d n j) atTop (𝓝 (d₀ j)))
  (hm:Tendsto m atTop (𝓝 m₀)) (hA:Tendsto A atTop (𝓝 A₀))
  (dE: ∀F:Finset ℕ,∀ᶠn in atTop,m n + ∑j∈F,(c n j+d n j)≤A n) :
  m₀+(∑'j,c₀ j)+(∑'j,d₀ j)≤A₀:=by
 rw [add_assoc,← ENNReal.tsum_add,ENNReal.tsum_eq_iSup_sum,ENNReal.add_iSup]
 apply iSup_le
 intro F
 exact le_of_tendsto_of_tendsto
  (hm.add (tendsto_finsetSum F (fun j _=>(hc j).add (hd j)))) hA (dE F)
end J
lemma Rf
  {X:Type} [TopologicalSpace X] (x y:ℕ->X) {p q:X}
  (hx:Tendsto x atTop (𝓝 p)) (hy:Tendsto y atTop (𝓝 q))
  (V W:ℕ->Set X) (hV: ∀j,V j∈𝓝 p) (hW: ∀j,W j∈𝓝 q) :
  ∃s:ℕ->ℕ,StrictMono s ∧ ∀n,x (s n)∈V (n+1)∧y (s n)∈W (n+1):=by
 have z7: ∀n N:ℕ,∃k,N<k∧x k∈V (n+1)∧y k∈W (n+1):=by
  intro n N
  exact ((eventually_gt_atTop N).and
   ((hx.eventually (hV (n+1))).and (hy.eventually (hW (n+1))))).exists
 choose f hf using z7
 let s:ℕ->ℕ:=Nat.rec (f 0 0) (fun n k=>f (n+1) k)
 have aTn (n:ℕ):s (n+1)=f (n+1) (s n):=rfl
 refine ⟨s,strictMono_nat_of_lt_succ (fun n => ?_),?_⟩
 ·rw [aTn]
  exact (hf (n+1) (s n)).1
 ·intro n
  cases n with
  | zero=>exact (hf 0 0).2
  | succ n=>exact (hf (n+1) (s n)).2
section J
open scoped ENNReal Classical
variable {T X Y:Type}
lemma WM (S:Set X) (m:X->ℝ≥0∞) :
 let jm {X:Type} (S:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈S then ∞ else m x
 m≤jm S m:=by
 intro jm
 intro x
 by_cases hx:x∈S <;> simp [jm,hx]
lemma Ft (S:Set X) (m:X->ℝ≥0∞) {x:X} (hx:x∉S) :
 let jm {X:Type} (S:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈S then ∞ else m x
 jm S m x=m x:=by
 intro jm
 simp [jm,hx]
lemma bh3 (γ:T->X) (A:Set T) {m n:X->ℝ≥0∞} (h:m≤n) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ A m≤d5 γ A n:=by
 intro d5
 exact ENNReal.tsum_le_tsum (fun t=>h (γ t))
lemma Pv (γ:T->X) (A:Set T) (S:Set X) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let jm {X:Type} (S:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈S then ∞ else m x
 ∀ (h:d5 γ A (jm S m) < ∞),∀t∈A,γ t∉S:=by
 intro d5 jm h
 intro t ht hs
 have hb:jm S m (γ t)≤d5 γ A (jm S m):=
  ENNReal.le_tsum (f:=fun u:A=>jm S m (γ u)) ⟨t,ht⟩
 simpa [jm,hs] using hb.trans_lt h
end J
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] in
lemma Rd :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {p:Sphere} {U:Set Sphere} (hU:U∈𝓝 p),
 ∃V:Set Sphere,IsOpen V∧p∈V∧closure V⊆U:=by
 intro gMet p U hU
 obtain ⟨C,hC,hCc,hCU⟩:=exists_mem_nhds_isClosed_subset hU
 exact ⟨interior C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hC,
  (closure_minimal interior_subset hCc).trans hCU⟩
end J
section J
open Metric
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma beG {s:X} {V:ℕ->Set X} {r τ:ℕ->ℝ}
  (hV: ∀ j,V j⊆ball s (r j)) (hr:Tendsto r atTop (𝓝 0))
  (hτ:Tendsto τ atTop (𝓝 0)) :
  ∀ W∈𝓝 s,∀ᶠ j in atTop,thickening (τ j) (V j)⊆W:=by
 intro W hW
 obtain ⟨ε,hε,bV⟩:=Metric.mem_nhds_iff.mp hW
 have bh: ∀ᶠ j in atTop,r j+τ j<ε:=by
  have hsum:Tendsto (fun j=>r j+τ j) atTop (𝓝 0):=by simpa using hr.add hτ
  exact hsum.eventually (gt_mem_nhds hε)
 filter_upwards [bh] with j hj
 intro x hx
 obtain ⟨y,hy,hxy⟩:=mem_thickening_iff.mp hx
 apply bV
 have hy':dist y s<r j:=hV j hy
 change dist x s<ε
 exact (dist_triangle x y s).trans_lt ((add_lt_add hxy hy').trans_eq (add_comm _ _)) |>.trans hj
lemma beF {m:X->ℝ≥0∞} (hm:(∑' x,m x ^ 2) ≠ ∞) {s:X} {V:ℕ->Set X} {r τ:ℕ->ℝ} (hV: ∀ j,V j⊆ball s (r j)) (hr:Tendsto r atTop (𝓝 0)) (hτ:Tendsto τ atTop (𝓝 0)) {ρ:ℕ->ℝ≥0∞} (hρ:Tendsto ρ atTop (𝓝 0)) :
 let r5 {X:Type} [TopologicalSpace X] [T1Space X] (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 limsup (fun j=> max (ρ j) (r5 m (thickening (τ j) (V j)))) atTop≤ m s:=by
 intro r5
 exact beE hm (beG hV hr hτ) hρ
lemma aAe {x:ℕ->X} {p:X} {V:ℕ->Set X}
  (hx:Tendsto x atTop (𝓝 p)) (hxV: ∀n,x n∈V n) {τ:ℝ} (hτ:0<τ) :
  ∀ᶠn in atTop,p∈thickening τ (V n):=by
 have hd:Tendsto (fun n=>dist p (x n)) atTop (𝓝 0):=by
  simpa using (tendsto_const_nhds (x:=p)).dist hx
 filter_upwards [hd.eventually (gt_mem_nhds hτ)] with n hn
 exact mem_thickening_iff.mpr ⟨x n,hxV n,hn⟩
lemma a1U (B:Set X) (m:X->ℝ≥0∞) (ρ:ℝ≥0∞) {τ:ℝ} (hτ:0<τ) {V:ℕ->Set X} {x:ℕ->X} {p:X} (hx:Tendsto x atTop (𝓝 p)) (hxV: ∀n,x n∈V n) (hp:p∈B) {A:ℝ≥0∞} :
 let r5 {X:Type} [TopologicalSpace X] [T1Space X] (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 let gv {X:Type} [MetricSpace X] (B:Set X) (m:X->ℝ≥0∞) (ρ:ℝ≥0∞)
   (τ:ℝ) (V:Set X):ℝ≥0∞:=
  max ρ (r5 m (B∩thickening τ V))
 ∀ (hA:Tendsto (fun n=>gv B m ρ τ (V n)) atTop (𝓝 A)),m p≤A:=by
 intro r5 gv hA
 apply le_of_tendsto_of_tendsto tendsto_const_nhds hA
 filter_upwards [aAe hx hxV hτ] with n hn
 have UJ:m p≤r5 m (B∩thickening τ (V n)):=
  le_iSup_of_le p (le_iSup_of_le (show p∈B∩thickening τ (V n) from ⟨hp,hn⟩) le_rfl)
 exact UJ.trans (le_max_right _ _)
lemma aId (B:Set X) (m:X->ℝ≥0∞) (ρ:ℝ≥0∞) (τ:ℝ) (V:Set X) :
 let r5 {X:Type} [TopologicalSpace X] [T1Space X] (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 let gv {X:Type} [MetricSpace X] (B:Set X) (m:X->ℝ≥0∞) (ρ:ℝ≥0∞)
   (τ:ℝ) (V:Set X):ℝ≥0∞:=
  max ρ (r5 m (B∩thickening τ V))
 ρ≤gv B m ρ τ V:=by
 intro r5 gv
 exact le_max_left _ _
end J
section J
open Metric
open scoped ENNReal
variable {X I P:Type} [MetricSpace X] [CompactSpace X] [Fintype I] [Fintype P]
set_option maxHeartbeats 480000 in
lemma aCU (B:Set X) (hB:IsClosed B) (m:X->ℝ≥0∞) (r:ℝ≥0∞) {τ:ℝ} (hτ:0<τ) (V:I->ℕ->Set X) (x y:I->ℕ->X) (c:P->ℕ->ℝ≥0∞) (hx: ∀i k,x i k∈V i k) (hy: ∀i k,y i k∈V i k) (kx: ∀i k,(V i k∩B).Nonempty) (eT: ∀i,Tendsto (fun k=>diam (V i k)) atTop (𝓝 0)) (K M:ℝ≥0∞) :
 let r5 {X:Type} [TopologicalSpace X] [T1Space X] (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 let gv {X:Type} [MetricSpace X] (B:Set X) (m:X->ℝ≥0∞) (ρ:ℝ≥0∞)
   (τ:ℝ) (V:Set X):ℝ≥0∞:=
  max ρ (r5 m (B∩thickening τ V))
 ∀ (dE: ∀k,(∑i,c i k)+(∑i,gv B m r τ (V i k))+K≤M),∃ (s:ℕ->ℕ) (p:I->X) (A:P->ℝ≥0∞) (J:I->ℝ≥0∞),
   StrictMono s∧(∀i,p i∈B) ∧
   (∀i,Tendsto (x i∘s) atTop (𝓝 (p i))) ∧
   (∀i,Tendsto (y i∘s) atTop (𝓝 (p i))) ∧
   (∀i,Tendsto (c i∘s) atTop (𝓝 (A i))) ∧
   (∀i,Tendsto (fun k=>gv B m r τ (V i (s k))) atTop (𝓝 (J i))) ∧
   (∀i,m (p i)≤J i)∧(∑i,A i)+(∑i,J i)+K≤M:=by
 intro r5 gv dE
 let v:ℕ->(I->X) × (P->ℝ≥0∞) × (I->ℝ≥0∞):=
  fun k=>(fun i=>x i k,(fun i=>c i k),
   (fun i=>gv B m r τ (V i k)))
 obtain ⟨q,_,s,hs,hv⟩:=isCompact_univ.tendsto_subseq (fun k=> mem_univ (v k))
 have hxs (i:I):Tendsto (x i∘s) atTop (𝓝 (q.1 i)):=
  ((continuous_apply i).tendsto q.1).comp ((continuous_fst.tendsto q).comp hv)
 have hAs (i:P):Tendsto (c i∘s) atTop (𝓝 (q.2.1 i)):=
  ((continuous_apply i).tendsto q.2.1).comp
   ((continuous_fst.tendsto q.2).comp ((continuous_snd.tendsto q).comp hv))
 have hJs (i:I) :
   Tendsto (fun k=>gv B m r τ (V i (s k))) atTop (𝓝 (q.2.2 i)):=
  ((continuous_apply i).tendsto q.2.2).comp
   ((continuous_snd.tendsto q.2).comp ((continuous_snd.tendsto q).comp hv))
 have iW (i:I) (z:ℕ->X) (hz: ∀k,z k∈V i k) :
   Tendsto (fun k=>dist (x i (s k)) (z (s k))) atTop (𝓝 0):=by
  apply squeeze_zero (fun _=>dist_nonneg) _ ((eT i).comp hs.tendsto_atTop)
  intro k
  exact dist_le_diam_of_mem
   ((isCompact_univ:IsCompact (univ:Set X)).isBounded.subset (subset_univ (V i (s k))))
   (hx i (s k)) (hz (s k))
 have hpB (i:I):q.1 i∈B:=by
  choose b hb using kx i
  exact hB.mem_of_tendsto ((hxs i).congr_dist (iW i b (fun k=>(hb k).1)))
   (Eventually.of_forall (fun k=>(hb (s k)).2))
 have hys (i:I):Tendsto (y i∘s) atTop (𝓝 (q.1 i)):=
  (hxs i).congr_dist (iW i (y i) (hy i))
 have q3 (i:I):m (q.1 i)≤q.2.2 i:=
  a1U B m r hτ (hxs i) (fun k=>hx i (s k)) (hpB i) (hJs i)
 have nU:Tendsto (fun k=>(∑i,c i (s k)) +
   (∑i,gv B m r τ (V i (s k)))+K) atTop
   (𝓝 ((∑i,q.2.1 i)+(∑i,q.2.2 i)+K)):=
  ((tendsto_finsetSum _ (fun i _=>hAs i)).add
   (tendsto_finsetSum _ (fun i _=>hJs i))).add tendsto_const_nhds
 exact ⟨s,q.1,q.2.1,q.2.2,hs,hpB,hxs,hys,hAs,hJs,q3,
  le_of_tendsto nU (Eventually.of_forall (fun k=>dE (s k)))⟩
end J
section J
open scoped ENNReal
lemma aGD
  {δ:ℝ} (hδ:0<δ) {M:ℝ≥0∞} (hM:M < ∞) :
  ∃N:ℕ,∀n:ℕ,∀c:Fin n->ℝ≥0∞,
   (∀i,ENNReal.ofReal δ≤c i)->(∑i,c i)≤M->n≤N:=by
 obtain ⟨N,hN⟩:=exists_nat_gt (M.toReal/δ)
 refine ⟨N,fun n c hc hsum => ?_⟩
 have q0:(n:ℝ≥0∞)*ENNReal.ofReal δ≤M:=by
  calc
   (n:ℝ≥0∞)*ENNReal.ofReal δ = ∑_i:Fin n,ENNReal.ofReal δ:=by simp
   _ ≤ ∑i,c i:=Finset.sum_le_sum (fun i _=>hc i)
   _≤M:=hsum
 have gd:(n:ℝ)*δ≤M.toReal:=by
  have h:=ENNReal.toReal_mono hM.ne q0
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ.le] using h
 have hn:(n:ℝ)<N:=(le_div_iff₀ hδ).mpr gd |>.trans_lt hN
 exact (Nat.cast_lt.mp hn).le
end J
lemma aBJ
  {I:Type} [Finite I] (f:ℕ->I) :
  ∃p:I,∃s:ℕ->ℕ,StrictMono s ∧ ∀k,f (s k)=p:=by
 obtain ⟨p,hp⟩:=Finite.exists_infinite_fiber f
 have aL:(f ⁻¹' {p}).Infinite:=infinite_coe_iff.mp hp
 obtain ⟨s,hs,heq⟩:=Nat.exists_strictMono_subsequence (fun N=>by
  obtain ⟨k,hk,hNk⟩:=aL.exists_gt N
  exact ⟨k,hNk,hk⟩)
 exact ⟨p,s,hs,heq⟩
section J
open scoped ENNReal
lemma aaF {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X) :
 let fD (I:Type) (n:ℕ):=
  Σq:Fin (n+1),(Fin q.val->I) × (Fin (q.val+1)->Fin (n+1))
 let ju {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X)
   (P:fD I n):Fin (P.1.val+2)->Set X:=
  Fin.cons F (Fin.snoc (fun i=>O (P.2.1 i)) H)
 ∀ (P:fD I n),ju F H O P 0=F:=by
 intro fD ju P
 simp [ju]
lemma aaE {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X) :
 let fD (I:Type) (n:ℕ):=
  Σq:Fin (n+1),(Fin q.val->I) × (Fin (q.val+1)->Fin (n+1))
 let ju {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X)
   (P:fD I n):Fin (P.1.val+2)->Set X:=
  Fin.cons F (Fin.snoc (fun i=>O (P.2.1 i)) H)
 ∀ (P:fD I n),ju F H O P (Fin.last (P.1.val+1))=H:=by
 intro fD ju P
 simp [ju]
lemma vd {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X) :
 let fD (I:Type) (n:ℕ):=
  Σq:Fin (n+1),(Fin q.val->I) × (Fin (q.val+1)->Fin (n+1))
 let ju {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X)
   (P:fD I n):Fin (P.1.val+2)->Set X:=
  Fin.cons F (Fin.snoc (fun i=>O (P.2.1 i)) H)
 ∀ (P:fD I n) (i:Fin P.1.val),ju F H O P i.succ.castSucc=O (P.2.1 i):=by
 intro fD ju P i
 simp [ju,Fin.castSucc_succ]
lemma as1 {X I:Type} [TopologicalSpace X] {n:ℕ} (F H U:Set X) (O:I->Set X) :
 let fD (I:Type) (n:ℕ):=
  Σq:Fin (n+1),(Fin q.val->I) × (Fin (q.val+1)->Fin (n+1))
 let ju {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X)
   (P:fD I n):Fin (P.1.val+2)->Set X:=
  Fin.cons F (Fin.snoc (fun i=>O (P.2.1 i)) H)
 ∀ (P:fD I n) (hF:frontier F⊆U) (hH:frontier H⊆U) (hO: ∀i,frontier (O i)⊆U),∀i,frontier (ju F H O P i)⊆U:=by
 intro fD ju P hF hH hO
 intro i
 refine Fin.cases (by simpa [ju] using hF) (fun j => ?_) i
 refine Fin.lastCases (by simpa [ju] using hH) (fun j => ?_) j
 simpa [ju] using hO (P.2.1 j)
lemma aBc {I:Type} [Fintype I]
  (r:ℝ≥0∞) (hr:0<r) (T:I->ℝ≥0∞) (hT: ∀i,0<T i) :
  ∃δ:ℝ,0<δ∧ENNReal.ofReal δ≤r ∧ ∀i,ENNReal.ofReal δ≤T i:=by
 classical
 let c:Option I->ℝ≥0∞:=fun i=> i.elim r T
 have hne:(Finset.univ:Finset (Option I)).Nonempty:=⟨none,Finset.mem_univ _⟩
 have hc:0<Finset.univ.inf' hne c:=by
  apply (Finset.lt_inf'_iff hne).mpr
  intro i _
  cases i with
  | none=>exact hr
  | some i=>exact hT i
 obtain ⟨δ,hδ,hd⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp hc
 have hle (i:Option I):ENNReal.ofReal (δ:ℝ)≤c i:=by
  rw [ENNReal.ofReal_coe_nnreal]
  exact hd.le.trans (Finset.inf'_le c (Finset.mem_univ i))
 refine ⟨δ,?_,hle none,fun i=>hle (some i)⟩
 exact_mod_cast (ENNReal.coe_pos.mp hδ)
lemma PA {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X) :
 let fD (I:Type) (n:ℕ):=
  Σq:Fin (n+1),(Fin q.val->I) × (Fin (q.val+1)->Fin (n+1))
 let ju {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X)
   (P:fD I n):Fin (P.1.val+2)->Set X:=
  Fin.cons F (Fin.snoc (fun i=>O (P.2.1 i)) H)
 let tC {I:Type} {n:ℕ} (P:fD I n) (i:I) :
   fD I (n+1):=
  ⟨⟨P.1.val+1,by omega⟩,Fin.cons i P.2.1,
   Fin.cons ⟨0,by omega⟩ (fun b=>⟨(P.2.2 b).val,by omega⟩)⟩
 ∀ (P:fD I n) (i:I) (k:Fin (P.1.val+2)),ju F H O (tC P i) k.succ=ju (O i) H O P k:=by
 intro fD ju tC P i k
 have xO:(fun j=>O ((tC P i).2.1 j)) =
   Fin.cons (O i) (fun j=>O (P.2.1 j)):=by
  funext j
  exact Fin.cases rfl (fun _=>rfl) j
 simp only [ju,Fin.cons_succ,xO]
 rw [← Fin.cons_snoc_eq_snoc_cons]
lemma as0 {X I:Type} {n:ℕ} (F F' H:Set X) (O:I->Set X) :
 let fD (I:Type) (n:ℕ):=
  Σq:Fin (n+1),(Fin q.val->I) × (Fin (q.val+1)->Fin (n+1))
 let ju {X I:Type} {n:ℕ} (F H:Set X) (O:I->Set X)
   (P:fD I n):Fin (P.1.val+2)->Set X:=
  Fin.cons F (Fin.snoc (fun i=>O (P.2.1 i)) H)
 ∀ (P:fD I n) (k:Fin (P.1.val+1)),ju F H O P k.succ=ju F' H O P k.succ:=by
 intro fD ju P k
 exact rfl
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma aFj
  {X:Type} [MetricSpace X] [CompactSpace X]
  {B W:Set X} (hB:IsCompact B) (hTD:IsTotallyDisconnected B)
  (hW:IsOpen W) (hBW:B⊆W) {ε:ℝ} (hε:0<ε) :
  ∃n:ℕ,∃V:Fin n->Set X,
   (∀i,IsOpen (V i))∧B ⊆ ⋃i,V i ∧
   Pairwise (Disjoint on fun i=>closure (V i)) ∧
   (∀i,closure (V i)⊆W) ∧
   (∀i,diam (V i)<ε) ∧
   (∀i,(V i∩B).Nonempty) ∧
   (∀i,Disjoint (frontier (V i)) B):=by
 classical
 obtain ⟨A,hAo,hBA,hAW⟩:=hB.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hBW)
 obtain ⟨n,U,hUo,hBU,hUd,eT⟩:=
  aez hB hTD hε
 let V₀:Fin n->Set X:=fun i=>U i∩A
 let J:={i:Fin n // (V₀ i∩B).Nonempty}
 let e:J ≃ Fin (Fintype.card J):=Fintype.equivFin J
 let V:Fin (Fintype.card J)->Set X:=fun i=>V₀ (e.symm i).val
 have aq (i:Fin (Fintype.card J)):closure (V i)⊆closure (U (e.symm i).val):=
  closure_mono inter_subset_left
 have ay:B ⊆ ⋃i,V i:=by
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp (hBU hx)
  let j:J:=⟨i,⟨x,⟨hi,hBA hx⟩,hx⟩⟩
  exact mem_iUnion.mpr ⟨e j,by simpa only [V,e.symm_apply_apply] using (show x∈V₀ i from ⟨hi,hBA hx⟩)⟩
 have eC:Pairwise (Disjoint on fun i=>closure (V i)):=by
  intro i j hij
  apply (hUd (show (e.symm i).val≠(e.symm j).val from ?_)).mono (aq i) (aq j)
  intro h
  exact hij (e.symm.injective (Subtype.ext h))
 refine ⟨Fintype.card J,V,fun i=>(hUo _).inter hAo,ay,eC,?_,?_,?_,?_⟩
 ·intro i
  exact (closure_mono (show V i⊆A from inter_subset_right)).trans hAW
 ·intro i
  exact (diam_mono ((subset_closure:V i⊆closure (V i)).trans (aq i))
   (isClosed_closure.isCompact.isBounded)).trans_lt (eT _)
 ·intro i
  exact (e.symm i).property
 ·intro i
  apply Set.disjoint_left.mpr
  intro x hx hxB
  obtain ⟨j,hj⟩:=mem_iUnion.mp (ay hxB)
  by_cases hij:i=j
  ·subst j
   have hVo:IsOpen (V i):=(hUo _).inter hAo
   rw [hVo.frontier_eq] at hx
   exact hx.2 hj
  ·exact Set.disjoint_left.mp (eC hij) (frontier_subset_closure hx) (subset_closure hj)
end J
lemma asG :
 let tS (n:ℕ):ℝ:=7/16+1/16*(1/2)^n
 tS 0=1/2:=by
 intro tS
 norm_num [tS]
lemma asF (n:ℕ) :
 let tS (n:ℕ):ℝ:=7/16+1/16*(1/2)^n
 let BL (n:ℕ):ℝ:=1/32*(1/2)^n
 tS n - BL n=tS (n+1):=by
 intro tS BL
 simp only [tS,BL,pow_succ]
 ring
lemma asE (n:ℕ) :
 let BL (n:ℕ):ℝ:=1/32*(1/2)^n
 0<BL n:=by
 intro BL
 unfold BL
 positivity
lemma asD (n:ℕ) :
 let tS (n:ℕ):ℝ:=7/16+1/16*(1/2)^n
 let BL (n:ℕ):ℝ:=1/32*(1/2)^n
 BL n<tS n:=by
 intro tS BL
 have h:(0:ℝ)<(1/2)^n:=pow_pos (by norm_num) _
 unfold BL tS
 nlinarith
lemma bbv (n:ℕ) :
 let tS (n:ℕ):ℝ:=7/16+1/16*(1/2)^n
 (1:ℝ)/4<tS n:=by
 intro tS
 have h:(0:ℝ)<(1/2)^n:=pow_pos (by norm_num) _
 unfold tS
 nlinarith
section J
open scoped ENNReal
variable {X:Type}
lemma a56 (B V:Set X) (m:X->ℝ≥0∞) (hm: ∀x∉B,m x=0) :
 let r5 {X:Type} (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 r5 m (B∩V)=r5 m V:=by
 intro r5
 unfold r5
 apply le_antisymm
 ·exact iSup_le fun x=> iSup_le fun hx=>le_iSup_of_le x (le_iSup_of_le hx.2 le_rfl)
 ·refine iSup_le fun x=> iSup_le fun hx => ?_
  by_cases hxB:x∈B
  ·exact le_iSup_of_le x (le_iSup_of_le ⟨hxB,hx⟩ le_rfl)
  ·rw [hm x hxB]
   exact bot_le
end J
section J
open Metric
open scoped ENNReal
variable {X:Type}
variable [MetricSpace X]
lemma aIc (B:Set X) (V:Set X) (m:X->ℝ≥0∞) (hm: ∀x∉B,m x=0) (ρ:ℝ≥0∞) (τ:ℝ) :
 let r5 {X:Type} [TopologicalSpace X] [T1Space X] (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 let gv {X:Type} [MetricSpace X] (B:Set X) (m:X->ℝ≥0∞) (ρ:ℝ≥0∞)
   (τ:ℝ) (V:Set X):ℝ≥0∞:=
  max ρ (r5 m (B∩thickening τ V))
 gv B m ρ τ V=max ρ (r5 m (Metric.thickening τ V)):=by
 intro r5 gv
 have a56 (B V:Set X) (m:X->ℝ≥0∞) (hm: ∀x∉B,m x=0):r5 m (B∩V)=r5 m V:=a56 (B:=B) (V:=V) (m:=m) (hm:=hm)
 unfold gv;rw [a56 B _ m hm]
end J
section J
open scoped ENNReal
variable {X:Type}
variable [TopologicalSpace X] [FirstCountableTopology X]
lemma auF {G V:Set X} {f:X->ℝ} {s:X} {a b:ℝ} {c:ℝ≥0∞} (hV:V∈𝓝 s) (hbound: ∀ x∈G∩V,∀ y∈G∩V,ENNReal.ofReal |f x - f y| ≤ c) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 ∀ (ha:(s,a)∈cx G f) (hb:(s,b)∈cx G f),ENNReal.ofReal |a - b| ≤ c:=by
 intro cx ha hb
 obtain ⟨v,hfv,hv⟩:=(DP.mp ha).exists_seq_tendsto
 obtain ⟨w,hfw,hw⟩:=(DP.mp hb).exists_seq_tendsto
 have hvg:=(tendsto_nhdsWithin_iff.mp hv).2
 have hwg:=(tendsto_nhdsWithin_iff.mp hw).2
 have hvv:=(tendsto_nhdsWithin_iff.mp hv).1.eventually hV
 have hwv:=(tendsto_nhdsWithin_iff.mp hw).1.eventually hV
 apply le_of_tendsto (ENNReal.tendsto_ofReal ((hfv.sub hfw).abs))
 filter_upwards [hvg,hwg,hvv,hwv] with n hvg hwg hvv hwv
 exact hbound (v n) ⟨hvg,hvv⟩ (w n) ⟨hwg,hwv⟩
end J
section J
open scoped ENNReal NNReal
lemma azC (a b:ℝ≥0∞):(a+b)^2≤2*(a^2+b^2):=by
 by_cases ha:a = ∞
 ·simp [ha]
 by_cases hb:b = ∞
 ·simp [hb]
 lift a to ℝ≥0 using ha
 lift b to ℝ≥0 using hb
 exact_mod_cast (add_sq_le:(a+b)^2≤2*(a^2+b^2))
lemma a2c
  {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  (g h:X->ℝ≥0∞) (hg:Measurable g)
  (um:(∫⁻x,g x ^ 2 ∂μ) < ∞) (C:ℝ≥0∞) (hC:C ≠ ∞)
  (hh: ∀x,h x≤C):(∫⁻x,(g x+h x)^2 ∂μ) < ∞:=by
 have aO (x:X):(g x+h x)^2≤2*(g x ^ 2+C^2):=
  (azC _ _).trans (mul_le_mul' le_rfl (add_le_add le_rfl (pow_le_pow_left' (hh x) 2)))
 have hbound:(∫⁻x,(g x+h x)^2 ∂μ)≤2*((∫⁻x,g x ^ 2 ∂μ)+C^2*μ Set.univ):=by
  calc
   _ ≤ ∫⁻x,2*(g x ^ 2+C^2) ∂μ:=lintegral_mono aO
   _=_:=by
    have hm:Measurable (fun x=>g x ^ 2+C^2):=(hg.pow_const 2).add measurable_const
    rw [lintegral_const_mul 2 hm,lintegral_add_left (hg.pow_const 2),lintegral_const]
 exact hbound.trans_lt (ENNReal.mul_lt_top (by norm_num)
  (ENNReal.add_lt_top.mpr ⟨um,ENNReal.mul_lt_top (ENNReal.pow_lt_top hC.lt_top) (measure_lt_top μ _)⟩))
end J
section J
variable {X:Type} [MetricSpace X]
lemma afn (C K:ℕ->Set X) (γ:C(unitInterval,X)) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 let jG {X:Type} [MetricSpace X] (C K:ℕ->Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ n,n5 (C n) (K n) γ
 let Rv {X:Type} [MetricSpace X] (C K:ℕ->Set X):Set X:=⋃i,C i \ K i
 jG C K γ ↔ ∀t,γ t∉Rv C K:=by
 intro n5 jG Rv
 constructor
 ·intro h t ht
  obtain ⟨i,hi⟩:=mem_iUnion.mp ht
  exact hi.2 (h i t hi.1)
 ·intro h i t ht
  by_contra hn
  exact h t (mem_iUnion.mpr ⟨i,ht,hn⟩)
omit [MetricSpace X] in
lemma aav (C K:ℕ->Set X) {x:X} (h: ∀i,x∉C i) :
 let Rv {X:Type} (C K:ℕ->Set X):Set X:=⋃i,C i \ K i
 x∉Rv C K:=by
 intro Rv
 intro hx
 obtain ⟨i,hi⟩:=mem_iUnion.mp hx
 exact h i hi.1
lemma ajA (k:ℕ) (C K:ℕ->Set X) (hC: ∀j≤k,IsCompact (C j)) (hK: ∀j≤k,IsOpen (K j)) :
 let zF {X:Type} [MetricSpace X] (k:ℕ) (C K:ℕ->Set X):Set X:=
  ⋃i:Fin (k+1),C i.val \ K i.val
 IsCompact (zF k C K):=by
 intro zF
 apply isCompact_iUnion
 intro i
 exact (hC i.val (by omega)).inter_right (hK i.val (by omega)).isClosed_compl
lemma aHt (k:ℕ) (C K:ℕ->Set X) (γ:C(unitInterval,X)) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 let zF {X:Type} [MetricSpace X] (k:ℕ) (C K:ℕ->Set X):Set X:=
  ⋃i:Fin (k+1),C i.val \ K i.val
 (∀j≤k,n5 (C j) (K j) γ) ↔ ∀t,γ t∉zF k C K:=by
 intro n5 zF
 constructor
 ·intro h t ht
  obtain ⟨i,hi⟩:=mem_iUnion.mp ht
  exact hi.2 (h i.val (by omega) t hi.1)
 ·intro h j hj t ht
  by_contra hn
  exact h t (mem_iUnion.mpr ⟨⟨j,by omega⟩,ht,hn⟩)
lemma aCs (k:ℕ) (C K:ℕ->Set X) (γ:C(unitInterval,X)) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 let zF {X:Type} [MetricSpace X] (k:ℕ) (C K:ℕ->Set X):Set X:=
  ⋃i:Fin (k+1),C i.val \ K i.val
 ∀ (h: ¬ ∀j≤k,n5 (C j) (K j) γ),∃t,γ t∈zF k C K:=by
 intro n5 zF h
 have aHt (k:ℕ) (C K:ℕ->Set X) (γ:C(unitInterval,X)):(∀j≤k,n5 (C j) (K j) γ) ↔ ∀t,γ t∉zF k C K:=aHt (k:=k) (C:=C) (K:=K) (γ:=γ)
 classical
 rw [aHt] at h
 simpa only [not_forall,not_not] using h
end J
section J
variable {X Y:Type} [MetricSpace X] [TopologicalSpace Y]
lemma aFh
  (U E F:Set X) (hU:IsOpen U) (hE:IsClosed E) (hF:IsCompact F)
  (hFU:F⊆U) (hEF:Disjoint E F)
  (f:U->Y) (hf:Continuous f) (Q:Set Y) (hQ:IsClosed Q)
  (hFQ: ∀x:U,x.val∈F->f x∉Q) :
  ∃S:Set X,IsOpen S∧F⊆S∧closure S⊆U ∧
   Disjoint E (closure S) ∧ ∀x:U,x.val∈closure S->f x∉Q:=by
 let V:Set X:=Subtype.val '' ((f ⁻¹' Qᶜ)∩(Subtype.val ⁻¹' Eᶜ))
 have hVo:IsOpen V:=hU.isOpenMap_subtype_val _
  ((hQ.isOpen_compl.preimage hf).inter (hE.isOpen_compl.preimage continuous_subtype_val))
 have hFV:F⊆V:=by
  intro x hx
  refine ⟨⟨x,hFU hx⟩,?_,rfl⟩
  exact ⟨hFQ _ hx,fun hxE=>Set.disjoint_left.mp hEF hxE hx⟩
 obtain ⟨S,hSo,hFS,hSV⟩:=hF.exists_isOpen_closure_subset (hVo.mem_nhdsSet.mpr hFV)
 refine ⟨S,hSo,hFS,?_,?_,?_⟩
 ·intro x hx
  obtain ⟨y,_,rfl⟩:=hSV hx
  exact y.property
 ·apply Set.disjoint_left.mpr
  intro x hxE hxS
  obtain ⟨y,hy,heq⟩:=hSV hxS
  exact hy.2 (heq.symm ▸ hxE)
 ·intro x hx
  obtain ⟨y,hy,heq⟩:=hSV hx
  have hyx:y=x:=Subtype.ext heq
  exact hyx ▸ hy.1
end J
section J
open scoped Manifold ENNReal
lemma aZ5 {X:Type} [TopologicalSpace X]
  {A F:Set X} (hA:IsClosed A) (hF:IsClosed F) (hFA:Disjoint F (frontier A)) :
  IsClosed (F \ A):=by
 have heq:F \ A=F \ interior A:=by
  ext x
  constructor
  ·intro h
   exact ⟨h.1,fun hx=>h.2 (interior_subset hx)⟩
  ·rintro ⟨hxF,hxI⟩
   refine ⟨hxF,?_⟩
   intro hxA
   exact Set.disjoint_left.mp hFA hxF ⟨hA.closure_eq.symm ▸ hxA,hxI⟩
 rw [heq]
 exact hF.inter isOpen_interior.isClosed_compl
end J
section J
open scoped ENNReal Classical
variable {X:Type}
lemma aHl (V:Set X) (u:X->ℝ) (hu: ∀x,u x∈Icc 0 1) (x:X) :
 let oj {X:Type} (V:Set X) (u:X->ℝ) (x:X):ℝ:=by
  classical
  exact if x∈V then 1 else u x
 oj V u x∈Icc 0 1:=by
 intro oj
 by_cases hx:x∈V
 ·simp [oj,hx]
 ·simpa only [oj,if_neg hx] using hu x
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma aHk (G V:Set X) (hV:IsOpen V) (u:X->ℝ) {s:X} (hs:s∈closure G) (aS5:s∉frontier V) (a:ℝ≥0∞) (bO:ENNReal.ofReal (limsup u (𝓝[G] s) - liminf u (𝓝[G] s))≤a) :
 let oj {X:Type} (V:Set X) (u:X->ℝ) (x:X):ℝ:=by
  classical
  exact if x∈V then 1 else u x
 ENNReal.ofReal (limsup (oj V u) (𝓝[G] s) -
   liminf (oj V u) (𝓝[G] s))≤a:=by
 intro oj
 let:NeBot (𝓝[G] s):=mem_closure_iff_nhdsWithin_neBot.mp hs
 by_cases hsV:s∈V
 ·have hev: ∀ᶠx in 𝓝[G] s,x∈V:=nhdsWithin_le_nhds (hV.mem_nhds hsV)
  have heq:oj V u=ᶠ[𝓝[G] s] fun _=>(1:ℝ):=by
   filter_upwards [hev] with x hx
   exact if_pos hx
  rw [limsup_congr heq,liminf_congr heq,limsup_const,liminf_const,
   sub_self,ENNReal.ofReal_zero]
  exact bot_le
 ·have Ha:s∉closure V:=by
   intro h
   apply aS5
   rw [hV.frontier_eq]
   exact ⟨h,hsV⟩
  have hev: ∀ᶠx in 𝓝[G] s,x∉closure V:=
   nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds Ha)
  have heq:oj V u=ᶠ[𝓝[G] s] u:=by
   filter_upwards [hev] with x hx
   exact if_neg (fun h=>hx (subset_closure h))
  rwa [limsup_congr heq,liminf_congr heq]
end J
section J
open Metric
variable {X ι:Type} [MetricSpace X]
lemma bbJ
  (Ω:Set (EuclideanSpace ℝ (Fin 2))) (U B:Set X) (q:(EuclideanSpace ℝ (Fin 2))->X)
  (weight:ι->(EuclideanSpace ℝ (Fin 2))->ℝ) (W:ι->Set (EuclideanSpace ℝ (Fin 2)))
  (u v:X->ℝ) (w:(EuclideanSpace ℝ (Fin 2))->ℝ)
  (hq:MapsTo q Ω U) (ay:U⊆q '' Ω)
  (j8: ∀x∈Ω,v (q x)=w x)
  (hW: ∀j,W j⊆Ω)
  (iW: ∀x∈Ω,∀j,weight j x≠0 -> ∀y∈W j,
   dist (q y) (q x)≤ infDist (q x) B)
  (Uh: ∀x∈Ω,∀a b:ℝ,
   (∀j,weight j x≠0 -> ∀y∈W j,u (q y)∈Icc a b)->w x∈Icc a b)
  {s:X} (hs:s∈B) {a b:ℝ}
  (hu: ∀ᶠ y in 𝓝[U] s,u y∈Icc a b) :
  ∀ᶠ y in 𝓝[U] s,v y∈Icc a b:=by
 obtain ⟨V,hV,hVU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
 obtain ⟨ε,hε,bV⟩:=Metric.mem_nhds_iff.mp hV
 have eb: ∀ᶠ z in 𝓝[U] s,dist z s<ε/2:=
  nhdsWithin_le_nhds (ball_mem_nhds s (half_pos hε))
 filter_upwards [self_mem_nhdsWithin,eb] with z hz hzs
 obtain ⟨x,hx,rfl⟩:=ay hz
 rw [j8 x hx]
 apply Uh x hx a b
 intro j hj y hy
 apply hVU
 refine ⟨bV ?_,hq (hW j hy)⟩
 change dist (q y) s<ε
 have ff:=iW x hx j hj y hy
 have hi:infDist (q x) B≤dist (q x) s:=infDist_le_dist_of_mem hs
 linarith [dist_triangle (q y) (q x) s]
lemma bbI
  (Ω:Set (EuclideanSpace ℝ (Fin 2))) (U B:Set X) (q:(EuclideanSpace ℝ (Fin 2))->X)
  (weight:ι->(EuclideanSpace ℝ (Fin 2))->ℝ) (W:ι->Set (EuclideanSpace ℝ (Fin 2)))
  (u v:X->ℝ) (w:(EuclideanSpace ℝ (Fin 2))->ℝ)
  (hq:MapsTo q Ω U) (ay:U⊆q '' Ω)
  (j8: ∀x∈Ω,v (q x)=w x)
  (hW: ∀j,W j⊆Ω)
  (iW: ∀x∈Ω,∀j,weight j x≠0 -> ∀y∈W j,
   dist (q y) (q x)≤ infDist (q x) B)
  (Uh: ∀x∈Ω,∀a b:ℝ,
   (∀j,weight j x≠0 -> ∀y∈W j,u (q y)∈Icc a b)->w x∈Icc a b)
  (hu: ∀x,u x∈Icc 0 1) {s:X} (hs:s∈B) (hUs:s∈closure U) :
  liminf u (𝓝[U] s)≤liminf v (𝓝[U] s) ∧
   limsup v (𝓝[U] s)≤limsup u (𝓝[U] s):=by
 apply asC U u v hUs hu
 intro a b hab
 exact bbJ Ω U B q weight W u v w
  hq ay j8 hW iW Uh hs hab
end J
section J
open scoped Classical
lemma ajP {D A V:Set (EuclideanSpace ℝ (Fin 2))} (hA:IsOpen (D \ A)) (hV:IsOpen V) (x:(EuclideanSpace ℝ (Fin 2))) :
 let pD (D A V:Set (EuclideanSpace ℝ (Fin 2)))
   (x:(EuclideanSpace ℝ (Fin 2))):Set (EuclideanSpace ℝ (Fin 2)):=by
  classical
  exact if x∈A then V else D \ A
 IsOpen (pD D A V x):=by
 intro pD
 by_cases hx:x∈A
 ·simpa only [pD,if_pos hx] using hV
 ·simpa only [pD,if_neg hx] using hA
lemma aoS {D A V:Set (EuclideanSpace ℝ (Fin 2))} (hAV:A⊆V) {x:(EuclideanSpace ℝ (Fin 2))} (hxD:x∈D) :
 let pD (D A V:Set (EuclideanSpace ℝ (Fin 2)))
   (x:(EuclideanSpace ℝ (Fin 2))):Set (EuclideanSpace ℝ (Fin 2)):=by
  classical
  exact if x∈A then V else D \ A
 x∈pD D A V x:=by
 intro pD
 by_cases hx:x∈A
 ·simpa only [pD,if_pos hx] using hAV hx
 ·simpa only [pD,if_neg hx] using (show x∈D \ A from ⟨hxD,hx⟩)
lemma bdd {D A V:Set (EuclideanSpace ℝ (Fin 2))} {x y:(EuclideanSpace ℝ (Fin 2))} :
 let pD (D A V:Set (EuclideanSpace ℝ (Fin 2)))
   (x:(EuclideanSpace ℝ (Fin 2))):Set (EuclideanSpace ℝ (Fin 2)):=by
  classical
  exact if x∈A then V else D \ A
 ∀ (hy:y∈pD D A V x) (hyA:y∈A),pD D A V x⊆V:=by
 intro pD hy hyA
 by_cases hx:x∈A
 ·simp only [pD,if_pos hx,subset_refl]
 ·have hn:y∈D \ A:=by
   simpa only [pD,if_neg hx] using hy
  exact (hn.2 hyA).elim
end J
lemma aBs {V:Set Sphere} (hV:V∈𝓝 OnePoint.infty) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 ∃K:Set (EuclideanSpace ℝ (Fin 2)),IsCompact K ∧ ∀x∉K,cC x∈V:=by
 intro bk c4 cC
 obtain ⟨S,⟨_,hS⟩,hSV⟩:=OnePoint.hasBasis_nhds_infty.mem_iff.mp hV
 refine ⟨c4.symm '' S,hS.image c4.symm.continuous,?_⟩
 intro x hx
 apply hSV
 left
 refine ⟨c4 x,?_,rfl⟩
 intro hz
 exact hx ⟨c4 x,hz,c4.symm_apply_apply x⟩
lemma am5 {X:Type} [TopologicalSpace X] {G:Set Sphere} (hG:IsOpen G) {π:Sphere->X} (hπ:Continuous π) {A:Set X} (hA:IsClosed A) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 let fG (G:Set Sphere):Set (EuclideanSpace ℝ (Fin 2)):=cC ⁻¹' G
 IsOpen (fG G \
   (fG G∩(π∘cC) ⁻¹' A)):=by
 intro bk c4 cC fG
 have heq:fG G \
   (fG G∩(π∘cC) ⁻¹' A) =
   fG G∩(π∘cC) ⁻¹' Aᶜ:=by
  ext x
  simp only [Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_compl_iff]
  tauto
 rw [heq]
 exact (Ib hG).inter (hA.isOpen_compl.preimage
  (hπ.comp xm))
lemma aAZ
  {X:Type} [TopologicalSpace X] [RegularSpace X]
  {E F:Set X} (hF:IsCompact F) (hFE:F⊆interior E) :
  ∃A V:Set X,IsClosed A∧IsOpen V∧F⊆interior A∧A⊆V∧V⊆E:=by
 obtain ⟨U,hU,hFU,hUE⟩:=hF.exists_isOpen_closure_subset
  (isOpen_interior.mem_nhdsSet.mpr hFE)
 refine ⟨closure U,interior E,isClosed_closure,isOpen_interior,?_,hUE,interior_subset⟩
 exact hFU.trans (hU.subset_interior_closure)
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma aIZ :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),eLpNorm (fun z:ℂ=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)) 2 volume ≤
   (∫⁻x,g x ^ 2 ∂aR) ^ (1/2:ℝ):=by
 intro gBorel gBor g hg
 intro jF aR he
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have Zh: ∀ (z:ℂ),(1/(1 + ‖z‖ ^ 2)) ^ 2≤jF z:=@Zh
 have Ry: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g) (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),MemLp (fun z:ℂ=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)) 2 volume:=@Ry
 let F:ℂ->ℝ:=fun z=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)
 let k:ℂ->ℝ≥0∞:=fun z=>ENNReal.ofReal (1/(1 + ‖z‖ ^ 2))*g (z:Sphere)
 have hF:=Ry g hg he
 have bu (z:ℂ): ‖F z‖ₑ≤k z:=by
  calc
   _=ENNReal.ofReal (1/(1 + ‖z‖ ^ 2))*ENNReal.ofReal (g (z:Sphere)).toReal:=by
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (by dsimp [F];positivity),
     ← ENNReal.ofReal_mul (by positivity:0≤1/(1 + ‖z‖ ^ 2))]
    congr 1
    dsimp [F]
    ring
   _≤_:=mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
 simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
 apply ENNReal.rpow_le_rpow _ (by positivity)
 calc
  _ ≤ ∫⁻z:ℂ,k z ^ 2:=lintegral_mono fun z=>pow_le_pow_left' (bu z) 2
  _ ≤ ∫⁻x,g x ^ 2 ∂aR:=by
   rw [yb _ (hg.pow_const 2)]
   apply lintegral_mono
   intro z
   dsimp [k]
   rw [mul_pow,← ENNReal.ofReal_pow (by positivity:0≤1/(1 + ‖z‖ ^ 2))]
   exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Zh z)) le_rfl
lemma bgv :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 ∀ (he:(∫⁻y,g y ^ 2 ∂aR) < ∞),eLpNorm (fun x:(EuclideanSpace ℝ (Fin 2)) =>
   (g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2)) 2 volume ≤
   (∫⁻y,g y ^ 2 ∂aR) ^ (1/2:ℝ):=by
 intro gBorel gBor g hg
 intro jF aR bk c4 cC he
 have Ry: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g) (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),MemLp (fun z:ℂ=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)) 2 volume:=@Ry
 have zA:MeasurePreserving bk volume volume:=@zA
 have aIZ: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g) (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),eLpNorm (fun z:ℂ=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)) 2 volume≤(∫⁻x,g x ^ 2 ∂aR) ^ (1/2:ℝ):=@aIZ
 have hmp:MeasurePreserving c4 volume volume:=
  (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
   zA
 rw [show (fun x:(EuclideanSpace ℝ (Fin 2)) =>
   (g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2)) =
  (fun z:ℂ=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)) ∘
   c4 from rfl]
 rw [eLpNorm_comp_measurePreserving
  (Ry g hg he).aestronglyMeasurable hmp]
 exact aIZ g hg he
set_option maxHeartbeats 480000 in
lemma akq :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ {X:Type} (π:Sphere->X) (O:Set X) (S:Set (EuclideanSpace ℝ (Fin 2))) (hS:MeasurableSet S),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 ∀ (hSO: ∀x∈S,π (cC x)∉O) (g g₁:Sphere->ℝ≥0∞) (hg:Measurable g) (he:(∫⁻y,g y ^ 2 ∂aR) < ∞) (m9: ∀y,π y∉O->g₁ y=g y) (C:ℝ) (hC:0≤C),eLpNorm (fun x:(EuclideanSpace ℝ (Fin 2))=>C *
   ((g₁ (cC x)).toReal/(1 + ‖c4 x‖ ^ 2)))
    2 (volume.restrict S) ≤
   ENNReal.ofReal C*(∫⁻y,g y ^ 2 ∂aR) ^ (1/2:ℝ):=by
 intro gBorel gBor X π O S hS
 intro jF aR bk c4 cC hSO g g₁ hg he m9 C hC
 have heq:(fun x:(EuclideanSpace ℝ (Fin 2))=>C *
   ((g₁ (cC x)).toReal/(1 + ‖c4 x‖ ^ 2)))=ᵐ[volume.restrict S]
   (fun x=>C*((g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2))):=by
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [m9 _ (hSO x hx)]
 rw [eLpNorm_congr_ae heq]
 calc
  _≤eLpNorm (fun x:(EuclideanSpace ℝ (Fin 2))=>C *
    ((g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2))) 2 volume:=
   eLpNorm_mono_measure _ Measure.restrict_le_self
  _=ENNReal.ofReal C*eLpNorm (fun x:(EuclideanSpace ℝ (Fin 2)) =>
    (g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2)) 2 volume:=by
   rw [show (fun x:(EuclideanSpace ℝ (Fin 2))=>C *
     ((g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2))) =
    C • (fun x:(EuclideanSpace ℝ (Fin 2)) =>
     (g (cC x)).toReal/(1 + ‖c4 x‖ ^ 2)) from rfl,
    eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hC]
  _≤_:=mul_le_mul' le_rfl (bgv g hg he)
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma bcw {D S:Set (ℝ × ℝ)} (hD:IsOpen D) (hS:MeasurableSet S) (hSD:S⊆D) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 ∀ (hw:ContDiffOn ℝ (⊤: ℕ∞) w (bk ⁻¹' D)) (i:Fin 2) (hi:MemLp (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1))
   2 (volume.restrict (bk ⁻¹' S))),eLpNorm (fun p=>(fderiv ℝ (w∘bk.symm) p)
    (if i=0 then (1,0) else (0,1))) 2 (volume.restrict S) =
   eLpNorm (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1))
    2 (volume.restrict (bk ⁻¹' S)):=by
 intro bk hw i hi
 have hmp:MeasurePreserving bk.symm (volume.restrict S)
   (volume.restrict (bk ⁻¹' S)):=by
  have he:=Fq.restrict_preimage (hS.preimage bk.continuous.measurable)
  have hs':bk.symm ⁻¹' (bk ⁻¹' S)=S:=by
   ext x
   simp only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
  rw [hs'] at he
  exact he
 have heq:(fun p=>(fderiv ℝ (w∘bk.symm) p)
   (if i=0 then (1,0) else (0,1)))=ᵐ[volume.restrict S]
   (fun p=>(fderiv ℝ w (bk.symm p)) (EuclideanSpace.single i 1)):=by
  filter_upwards [ae_restrict_mem hS] with p hp
  exact Ys hD hw (hSD hp) i
 have he:=eLpNorm_comp_measurePreserving (p:=(2:ℝ≥0∞)) hi.aestronglyMeasurable hmp
 exact (eLpNorm_congr_ae (p:=(2:ℝ≥0∞)) heq).trans he
end J
section J
open scoped ENNReal
lemma aeM {D X:Type} {p:D->X} (hp:Injective p) (m:D->ℝ≥0∞) (s:D) :
 let pW {D X:Type} (p:D->X) (m:D->ℝ≥0∞):X->ℝ≥0∞:=
  Function.extend p m 0
 pW p m (p s)=m s:=by
 intro pW
 exact hp.extend_apply m 0 s
lemma Ri {D X:Type} (p:D->X) (m:D->ℝ≥0∞) {x:X} (hx:x∉range p) :
 let pW {D X:Type} (p:D->X) (m:D->ℝ≥0∞):X->ℝ≥0∞:=
  Function.extend p m 0
 pW p m x=0:=by
 intro pW
 exact Function.extend_apply' (f:=p) m (fun _:X=>0) x hx
lemma axS {D X:Type} {p:D->X} (hp:Injective p) (m:D->ℝ≥0∞) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 let pW {D X:Type} (p:D->X) (m:D->ℝ≥0∞):X->ℝ≥0∞:=
  Function.extend p m 0
 a8 (pW p m)=a8 m:=by
 intro a8 pW
 have aeM: ∀ {D X:Type} {p:D->X} (hp:Injective p) (m:D->ℝ≥0∞) (s:D),pW p m (p s)=m s:=@aeM
 have Ri: ∀ {D X:Type} (p:D->X) (m:D->ℝ≥0∞) {x:X} (hx:x∉range p),pW p m x=0:=@Ri
 unfold a8
 congr 1
 calc
  (∑'x,pW p m x ^ 2) = ∑'s,pW p m (p s) ^ 2:=by
   symm
   apply hp.tsum_eq (f:=fun x:X=>pW p m x ^ 2)
   intro x hx
   by_contra h
   exact hx (by
    change pW p m x ^ 2=0
    rw [Ri p m h,zero_pow (by decide)])
  _=_:=by simp only [aeM hp]
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma baS {D X:Type} [MetricSpace X] (γ:C(unitInterval,X)) {p:D->X} (hp:Injective p) (m:D->ℝ≥0∞) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 let h8 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,if t = ⊤ then 0 else m (γ t)
 let pW {D X:Type} (p:D->X) (m:D->ℝ≥0∞):X->ℝ≥0∞:=
  Function.extend p m 0
 h8 γ (pW p m) =
   ∑'s,m s*iO γ (p s):=by
 intro Bz mv u4 iO h8 pW
 have baR (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):h8 γ m = ∑' x,m x*iO γ x:=baR (γ:=γ) (m:=m)
 have aeM: ∀ {D X:Type} {p:D->X} (hp:Injective p) (m:D->ℝ≥0∞) (s:D),pW p m (p s)=m s:=@aeM
 have Ri: ∀ {D X:Type} (p:D->X) (m:D->ℝ≥0∞) {x:X} (hx:x∉range p),pW p m x=0:=@Ri
 rw [baR]
 calc
  (∑'x,pW p m x*iO γ x) =
    ∑'s,pW p m (p s)*iO γ (p s):=by
   symm
   apply hp.tsum_eq (f:=fun x:X=>pW p m x*iO γ x)
   intro x hx
   by_contra h
   exact hx (by
    change pW p m x*iO γ x=0
    rw [Ri p m h,zero_mul])
  _=_:=by simp only [aeM hp]
end J
section J
open scoped ENNReal
variable {A Z:Type} [MeasurableSpace Z]
lemma aj9 (σ:Measure Z) (K:A->FiniteMeasure Z) (c:ℝ≥0∞) :
 let c6 (A:Type) (Z:Type) [MeasurableSpace Z] (σ:Measure Z) (K:A->FiniteMeasure Z):ℝ≥0∞:=
  ⨅ (h:Z->ℝ≥0∞) (_:Measurable h)
   (_: ∀ a,1 ≤ ∫⁻ z,h z ∂(K a:Measure Z)),∫⁻ z,h z ^ 2 ∂σ
 let f4 {Y:Type} [MeasurableSpace Y]
   (μ:Measure Y) (f:Y->ℝ≥0∞):ℝ≥0∞:=(∫⁻ y,f y ^ 2 ∂μ) ^ (1/2:ℝ)
 ∀ (hbound: ∀h:Z->ℝ≥0∞,Measurable h →
   (∀a,1 ≤ ∫⁻z,h z ∂(K a:Measure Z))->c≤f4 σ h),c ^ 2≤c6 A Z σ K:=by
 intro c6 f4 hbound
 apply le_iInf
 intro h
 apply le_iInf
 intro hh
 apply le_iInf
 intro k5
 have hb:=pow_le_pow_left' (hbound h hh k5) 2
 have he:(f4 σ h) ^ 2 = ∫⁻z,h z ^ 2 ∂σ:=by
  unfold f4;rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num
 exact hb.trans_eq he
end J
section J
open scoped ENNReal
lemma Py (C:ℝ) :
 let pO (C:ℝ):ℝ≥0∞:=
  max (2*ENNReal.ofReal (4*(9*C))) 4
 pO C ≠ ∞:=by
 intro pO
 apply ne_of_lt
 exact max_lt_iff.mpr ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top,by norm_num⟩
end J
section J
open scoped ENNReal NNReal
lemma aeq (C:ℝ) {β:ℝ≥0∞} (hβ:0<β) :
 let pO (C:ℝ):ℝ≥0∞:=
  max (2*ENNReal.ofReal (4*(9*C))) 4
 ∃r:ℝ≥0,0<r∧(r:ℝ≥0∞)<(β/(2*pO C)) ^ 2:=by
 intro pO
 have iJ:2*pO C ≠ ∞:=
  ENNReal.mul_ne_top (by norm_num) (Py C)
 have a0:0<(β/(2*pO C)) ^ 2:=
  pos_iff_ne_zero.mpr (pow_ne_zero 2 (ENNReal.div_pos hβ.ne' iJ).ne')
 obtain ⟨r,hr,hrb⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp a0
 exact ⟨r,ENNReal.coe_pos.mp hr,hrb⟩
end J
section J
open scoped ENNReal unitInterval
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X]
omit [SecondCountableTopology X] in
lemma aVf {f:X->ℝ} (hf:UpperSemicontinuous f) (hf0: ∀ x,0≤f x) (hf1: ∀ x,f x≤1) (μ:ProbabilityMeasure X) :
 let JA:ProbabilityMeasure I:=⟨volume,inferInstance⟩
 ((μ.prod JA:ProbabilityMeasure (X × I)):Measure (X × I))
   {p | (p.2:ℝ)≤f p.1} = ∫⁻ x,ENNReal.ofReal (f x) ∂(μ:Measure X):=by
 intro JA
 have hH:IsClosed {p:X × I | (p.2:ℝ)≤f p.1}:=
  hf.IsClosed_hypograph.preimage
   (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
 change (μ:Measure X).prod (volume:Measure I) _=_
 rw [Measure.prod_apply hH.measurableSet]
 apply lintegral_congr
 intro x
 have he:(Prod.mk x ⁻¹' {p:X × I | (p.2:ℝ)≤f p.1}) =
   Iic (⟨f x,hf0 x,hf1 x⟩:I):=rfl
 rw [he,unitInterval.volume_Iic]
set_option maxHeartbeats 480000 in
lemma bi5 {f:X->ℝ} (hf:UpperSemicontinuous f) (hf0: ∀ x,0≤f x) (hf1: ∀ x,f x≤1) :
 UpperSemicontinuous (fun μ:ProbabilityMeasure X => ∫ x,f x ∂(μ:Measure X)):=by
 let JA:ProbabilityMeasure I:=⟨volume,inferInstance⟩
 let H:Set (X × I):={p | (p.2:ℝ)≤f p.1}
 have hH:IsClosed H:=hf.IsClosed_hypograph.preimage
  (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
 have pj:Continuous (fun μ:ProbabilityMeasure X=>μ.prod JA):=
  ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
 have oA:UpperSemicontinuous (fun μ:ProbabilityMeasure X =>
   ((μ.prod JA:ProbabilityMeasure (X × I)):Measure (X × I)) H):=by
  apply upperSemicontinuous_iff_limsup_le.mpr
  intro μ
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto pj.continuousAt hH
 have heq (μ:ProbabilityMeasure X) :
   ∫ x,f x ∂(μ:Measure X) =
    (((μ.prod JA:ProbabilityMeasure (X × I)):Measure (X × I)) H).toReal:=by
  rw [aVf hf hf0 hf1]
  have he:=integral_toReal (hf.measurable.ennreal_ofReal.aemeasurable (μ:=(μ:Measure X)))
   (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)
  simpa only [ENNReal.toReal_ofReal (hf0 _)] using he
 intro μ c hc
 change (∫ x,f x ∂(μ:Measure X))<c at hc
 change ∀ᶠ ν:ProbabilityMeasure X in 𝓝 μ,(∫ x,f x ∂(ν:Measure X))<c
 rw [heq] at hc
 have bj:((μ.prod JA:Measure (X × I)) H) ≠ ∞:=measure_ne_top _ _
 filter_upwards [oA μ (ENNReal.ofReal c)
  ((ENNReal.lt_ofReal_iff_toReal_lt bj).mpr hc)] with ν hν
 rw [heq]
 exact ENNReal.toReal_lt_of_lt_ofReal hν
lemma bi4
  {f:X->ℝ} (hf:UpperSemicontinuous f) (hf0: ∀ x,0≤f x)
  {M:ℝ} (hM:0<M) (hfM: ∀ x,f x≤M) :
  UpperSemicontinuous (fun μ:ProbabilityMeasure X => ∫ x,f x ∂(μ:Measure X)):=by
 let g:X->ℝ:=fun x=>f x/M
 have hg:UpperSemicontinuous g:=
  (continuous_id.div_const M).comp_upperSemicontinuous hf
   (fun _ _ h=>div_le_div_of_nonneg_right h hM.le)
 have hg0 (x:X):0≤g x:=div_nonneg (hf0 x) hM.le
 have hg1 (x:X):g x≤1:=(div_le_one hM).mpr (hfM x)
 have hu:=bi5 hg hg0 hg1
 have heq:(fun μ:ProbabilityMeasure X => ∫ x,f x ∂(μ:Measure X)) =
   fun μ:ProbabilityMeasure X=>M * ∫ x,g x ∂(μ:Measure X):=by
  funext μ
  rw [← integral_const_mul]
  congr 1
  funext x
  dsimp only [g]
  field_simp
 rw [heq]
 exact (continuous_const.mul continuous_id).comp_upperSemicontinuous hu
  (fun _ _ h=> mul_le_mul_of_nonneg_left h hM.le)
end J
set_option maxHeartbeats 480000 in
lemma aHQ {I:Type} [Fintype I] [Nonempty I]
  {V:Set (I->ℝ)} (hV:Convex ℝ V) (Gb:V.Nonempty) (b:ℝ)
  (bR: ∀ v∈V,∃ i,v i≤b) :
  ∃ w:I->ℝ,(∀ i,0≤w i) ∧ ∑ i,w i=1 ∧
   ∀ v∈V,∑ i,w i*v i≤b:=by
 classical
 let U:Set (I->ℝ):={v | ∀ i,b<v i}
 have ue:IsOpen U:=by
  rw [show U = ⋂ i,{v:I->ℝ | b<v i} by ext v;simp [U]]
  exact isOpen_iInter_of_finite fun i=> isOpen_lt continuous_const (continuous_apply i)
 have aLg:Convex ℝ U:=by
  rw [show U=Set.univ.pi (fun _:I=>Ioi b) by ext v;simp [U]]
  exact convex_pi fun _ _=>convex_Ioi b
 have eK:Disjoint U V:=by
  apply disjoint_left.mpr
  intro v hv hvV
  obtain ⟨i,hi⟩:=bR v hvV
  exact (hv i).not_ge hi
 obtain ⟨f,t,hUf,hVf⟩:=geometric_hahn_banach_open aLg ue hV eK
 let base:I->ℝ:=fun _=>b+1
 have lM:base∈U:=fun _=>by dsimp [base];linarith
 have aOX:f≠0:=by
  intro hz
  obtain ⟨v,hv⟩:=Gb
  have h1:=hUf base lM
  have h2:=hVf v hv
  simp only [hz,zero_apply] at h1 h2
  linarith
 have mG (v:I->ℝ):f v = ∑ i,v i*f (Pi.single i 1):=by
  have hv:(∑ i,Pi.single i (v i))=v:=by ext i;simp
  conv_lhs=>rw [← hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he:Pi.single i (v i)=v i • Pi.single i (1:ℝ):=by
   ext j
   by_cases hji:j=i <;> simp [hji]
  rw [he,map_smul]
  rfl
 have aS9 (i:I):f (Pi.single i 1)≤0:=by
  by_contra h
  have a0:0<f (Pi.single i 1):=lt_of_not_ge h
  obtain ⟨n,hn'⟩:=exists_nat_gt ((t - f base)/f (Pi.single i 1))
  have hn:t - f base<(n:ℝ)*f (Pi.single i 1):=
   (div_lt_iff₀ a0).mp hn'
  have bw:base+(n:ℝ) • Pi.single i 1∈U:=by
   intro j
   change b<b+1+(n:ℝ)*(Pi.single i (1:ℝ):I->ℝ) j
   have hn0:(0:ℝ)≤n:=Nat.cast_nonneg n
   by_cases hji:j=i <;> simp [hji]
   linarith
  have hlt:=hUf _ bw
  rw [map_add,map_smul] at hlt
  change f base+(n:ℝ)*f (Pi.single i 1)<t at hlt
  linarith
 let a:I->ℝ:=fun i => -f (Pi.single i 1)
 let S:ℝ:=∑ i,a i
 have ha (i:I):0≤a i:=neg_nonneg.mpr (aS9 i)
 have hS:0<S:=by
  have hS0:0≤S:=Finset.sum_nonneg fun i _=>ha i
  apply lt_of_le_of_ne hS0
  intro hzero
  have hai: ∀ i,a i=0:=by
   have hz: ∑ i,a i=0:=hzero.symm
   exact fun i=>(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>ha j)).mp hz i
    (Finset.mem_univ i)
  apply aOX
  ext v
  rw [mG]
  simp only [zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi:f (Pi.single i 1)=0:=neg_eq_zero.mp (hai i)
  simp [hi]
 have hbound (v:I->ℝ) (hv:v∈V): ∑ i,a i*v i≤b*S:=by
  by_contra h
  have mH:0<(∑ i,a i*v i) - b*S:=sub_pos.mpr (lt_of_not_ge h)
  let δ:=((∑ i,a i*v i) - b*S)/(2*S)
  have hδ:0<δ:=div_pos mH (by positivity)
  have hu:(fun _:I=>b+δ)∈U:=fun _=>by dsimp [U];linarith
  have hlt:=lt_of_lt_of_le (hUf _ hu) (hVf v hv)
  rw [mG,mG] at hlt
  have he1:(∑ i,(b+δ)*f (Pi.single i 1)) = -(b+δ)*S:=by
   dsimp only [S,a]
   rw [← Finset.mul_sum,Finset.sum_neg_distrib]
   ring
  have he2:(∑ i,v i*f (Pi.single i 1)) = -(∑ i,a i*v i):=by
   rw [← Finset.sum_neg_distrib]
   apply Finset.sum_congr rfl
   intro i _
   dsimp only [a]
   ring
  rw [he1,he2] at hlt
  have bkJ:δ*(2*S)=(∑ i,a i*v i) - b*S:=
   div_mul_cancel₀ _ (by positivity)
  nlinarith
 refine ⟨fun i=>a i/S,fun i=>div_nonneg (ha i) hS.le,?_,?_⟩
 ·rw [← Finset.sum_div]
  exact div_self hS.ne'
 ·intro v hv
  have he:(∑ i,a i/S*v i)=(∑ i,a i*v i)/S:=by
   rw [Finset.sum_div]
   apply Finset.sum_congr rfl
   intro i _
   ring
  rw [he]
  exact (div_le_iff₀ hS).mpr (hbound v hv)
section J
open scoped ENNReal
lemma aZn {T:Type} [MeasurableSpace T] (μ ν:ProbabilityMeasure T) (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1) {f:T->ℝ} (hμ:Integrable f (μ:Measure T)) (hν:Integrable f (ν:Measure T)) :
 let anH {T:Type} [MeasurableSpace T]
   (μ ν:ProbabilityMeasure T) (a b:ℝ) (ha:0≤a) (hb:0≤b)
   (hab:a+b=1):ProbabilityMeasure T:=
  ⟨ENNReal.ofReal a • (μ:Measure T)+ENNReal.ofReal b • (ν:Measure T),by
   constructor
   simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
   rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]⟩
 ∫ t,f t ∂(anH μ ν a b ha hb hab:Measure T) =
   a*(∫ t,f t ∂(μ:Measure T))+b * ∫ t,f t ∂(ν:Measure T):=by
 intro anH
 change ∫ t,f t ∂(ENNReal.ofReal a • (μ:Measure T) +
  ENNReal.ofReal b • (ν:Measure T))=_
 rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
  (hν.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure]
 simp only [ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul]
lemma axt {I T:Type} [MeasurableSpace T] (f:I->T->ℝ) (hf: ∀ i (μ:ProbabilityMeasure T),Integrable (f i) (μ:Measure T)) :
 Convex ℝ (Set.range (fun μ:ProbabilityMeasure T=>fun i => ∫ t,f i t ∂(μ:Measure T))):=by
 let anH {T:Type} [MeasurableSpace T]
   (μ ν:ProbabilityMeasure T) (a b:ℝ) (ha:0≤a) (hb:0≤b)
   (hab:a+b=1):ProbabilityMeasure T:=
  ⟨ENNReal.ofReal a • (μ:Measure T)+ENNReal.ofReal b • (ν:Measure T),by
   constructor
   simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
   rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]⟩
 rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb hab
 refine ⟨anH μ ν a b ha hb hab,?_⟩
 funext i
 exact aZn μ ν a b ha hb hab (hf i μ) (hf i ν)
set_option maxHeartbeats 480000 in
lemma aCj
  {T Z:Type} [MetricSpace T] [CompactSpace T] [Nonempty T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  (f:Z->T->ℝ) (A:Set Z)
  (hf: ∀ z∈A,UpperSemicontinuous (f z))
  (hf0: ∀ z∈A,∀ t,0≤f z t)
  {M:ℝ} (hM:0<M) (hfM: ∀ z∈A,∀ t,f z t≤M)
  {b ε:ℝ} (hε:0<ε)
  (iq: ∀ μ:ProbabilityMeasure T,∃ z∈A,∫ t,f z t ∂(μ:Measure T)≤b) :
  ∃ (n:ℕ) (z:Fin n->Z) (w:Fin n->ℝ),
   (∀ i,z i∈A)∧(∀ i,0≤w i)∧(∑ i,w i)=1 ∧
   ∀ t,∑ i,w i*f (z i) t≤b+ε:=by
 classical
 let U:A->Set (ProbabilityMeasure T):=fun z =>
  {μ | (∫ t,f z.val t ∂(μ:Measure T))<b+ε}
 have hU (z:A):IsOpen (U z):=
  (bi4 (hf z.val z.property)
   (hf0 z.val z.property) hM (hfM z.val z.property)).isOpen_preimage _
 have ay:(univ:Set (ProbabilityMeasure T)) ⊆ ⋃ z:A,U z:=by
  intro μ _
  obtain ⟨z,hz,hzt⟩:=iq μ
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,lt_of_le_of_lt hzt (by linarith)⟩
 obtain ⟨F,hF⟩:=isCompact_univ.elim_finite_subcover U hU ay
 have afK:F.Nonempty:=by
  by_contra h
  have hm:=hF (mem_univ (diracProba (Classical.arbitrary T)))
  simp [Finset.not_nonempty_iff_eq_empty.mp h] at hm
 let I:={z:A // z∈F}
 let:Fintype I:=inferInstanceAs (Fintype F)
 let:Nonempty I:=⟨⟨afK.choose,afK.choose_spec⟩⟩
 let g:I->T->ℝ:=fun i=>f i.val.val
 have hg (i:I) (μ:ProbabilityMeasure T):Integrable (g i) (μ:Measure T):=by
  apply Integrable.of_bound (hf i.val.val i.val.property).measurable.aestronglyMeasurable M
  exact Filter.Eventually.of_forall fun t=>by
   rw [Real.norm_eq_abs,abs_of_nonneg (hf0 _ i.val.property t)]
   exact hfM _ i.val.property t
 let V:Set (I->ℝ):=Set.range (fun μ:ProbabilityMeasure T =>
  fun i => ∫ t,g i t ∂(μ:Measure T))
 have hV:Convex ℝ V:=axt g hg
 have Gb:V.Nonempty:=⟨_,Set.mem_range_self (diracProba (Classical.arbitrary T))⟩
 have bR: ∀ v∈V,∃ i,v i≤b+ε:=by
  rintro v ⟨μ,rfl⟩
  obtain ⟨z,hz,aVR⟩:=mem_iUnion₂.mp (hF (mem_univ μ))
  exact ⟨⟨z,hz⟩,le_of_lt aVR⟩
 obtain ⟨w,hw,hw1,hwV⟩:=aHQ hV Gb (b+ε) bR
 have aRW (t:T): ∑ i,w i*f i.val.val t≤b+ε:=by
  have h:=hwV _ (Set.mem_range_self (diracProba t))
  convert (postTransparency:=.instances) h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact (integral_dirac' (g i) t (hf i.val.val i.val.property).measurable.stronglyMeasurable).symm
 let e:Fin (Fintype.card I) ≃ I:=(Fintype.equivFin I).symm
 refine ⟨Fintype.card I,fun i=>(e i).val.val,fun i=>w (e i),
  fun i=>(e i).val.property,fun i=>hw (e i),?_,?_⟩
 ·exact (e.sum_comp w).trans hw1
 ·intro t
  exact (e.sum_comp (fun i=>w i*f i.val.val t)).le.trans (aRW t)
end J
namespace MarkedHit
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace C(unitInterval,Y)]
 (ι:C(X,Y))
lemma oM (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X) :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 cp ι μ x≤1:=by
 intro cp
 exact S_arxiv_2603_15098.oM μ (ι x)
lemma mS (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X) :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 let cJ {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ:=
  (cp ι μ x).toReal
 0≤cJ ι μ x:=by
 intro cp cJ
 exact ENNReal.toReal_nonneg
lemma NX (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X) :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 let cJ {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ:=
  (cp ι μ x).toReal
 cJ ι μ x≤1:=by
 intro cp cJ
 exact S_arxiv_2603_15098.NX μ (ι x)
end J
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace C(unitInterval,Y)]
 (ι:C(X,Y))
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y]
 [MeasurableSpace Y] [BorelSpace Y] [BorelSpace C(unitInterval,Y)]
lemma r3 (μ:ProbabilityMeasure C(unitInterval,Y)) :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 Measurable (cp ι μ):=by
 intro cp
 exact (S_arxiv_2603_15098.r3 μ).comp ι.continuous.measurable
omit [MeasurableSpace X] [BorelSpace X] in
lemma NZ :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 let cJ {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ:=
  (cp ι μ x).toReal
 UpperSemicontinuous (fun p:ProbabilityMeasure C(unitInterval,Y) × X =>
   cJ ι p.1 p.2):=by
 intro cp cJ
 exact S_arxiv_2603_15098.NZ.comp
  (continuous_fst.prodMk (ι.continuous.comp continuous_snd))
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y]
 [MeasurableSpace Y] [BorelSpace Y] in
lemma MX {Z:Type} [MeasurableSpace Z] (P:ProbabilityMeasure Z) {law:Z->ProbabilityMeasure C(unitInterval,Y)} (cN:Measurable law) (x:X) :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 let cJ {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ:=
  (cp ι μ x).toReal
 Integrable (fun z=>cJ ι (law z) x) (P:Measure Z):=by
 intro cp cJ
 exact S_arxiv_2603_15098.MX P cN (ι x)
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y]
 [MeasurableSpace Y] [BorelSpace Y] in
lemma NY {Z:Type} [MeasurableSpace Z] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure C(unitInterval,Y)) (cN:Measurable law) (x:X) :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 let cJ {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ:=
  (cp ι μ x).toReal
 cJ ι (lg P law cN) x =
   ∫ z,cJ ι (law z) x ∂(P:Measure Z):=by
 intro cp lg cJ
 exact S_arxiv_2603_15098.NY P law cN (ι x)
end J
end MarkedHit
section J
open scoped ENNReal
lemma adZ {X:Type} [MeasurableSpace X]
  (μ:ℕ->Measure X) [∀ n,IsFiniteMeasure (μ n)]
  [∀ n,NullSingletonClass (μ n)] :
  ∃ ν:Measure X,IsFiniteMeasure ν∧NullSingletonClass ν ∧ ∀ n,μ n ≪ ν:=by
 obtain ⟨ν,hν,aTr,aXb⟩:=
  exists_isFiniteMeasure_absolutelyContinuous (Measure.sum μ)
 refine ⟨ν,hν,⟨fun x=>aXb ?_⟩,fun n =>
  (Measure.absolutelyContinuous_sum_right n (Measure.AbsolutelyContinuous.refl _)).trans aTr⟩
 simp [Measure.sum_apply_of_countable]
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [SecondCountableTopology X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma KF (ν:Measure X) [SFinite ν] :
 let nq {X:Type} [MeasurableSpace X] (ν:Measure X):Set X:={x | 0<ν {x}}
 (nq ν).Countable:=by
 intro nq
 simpa [nq] using
  (Measure.countable_meas_level_set_pos (μ:=ν) (g:=id) measurable_id)
omit [SecondCountableTopology X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma al1 (ν:Measure X) :
 let nq {X:Type} [MeasurableSpace X] (ν:Measure X):Set X:={x | 0<ν {x}}
 NullSingletonClass (ν.restrict (nq ν)ᶜ):=by
 intro nq
 constructor
 intro x
 by_cases hx:x∈nq ν
 ·rw [Measure.restrict_apply (measurableSet_singleton x)]
  simp [hx]
 ·have hzero:ν {x}=0:=le_antisymm (not_lt.mp hx) bot_le
  exact le_antisymm ((Measure.restrict_le_self {x}).trans hzero.le) bot_le
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 {n:ℕ} {r:ℝ}
lemma Iw :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 Measurable (m1 (X:=X) (n:=n) (r:=r)):=by
 intro Pf agR dP m1
 apply Measure.measurable_of_measurable_coe
 intro s hs
 simp only [m1,Measure.coe_finsetSum,Finset.sum_apply,
  Measure.smul_apply,smul_eq_mul]
 apply Finset.measurable_sum
 intro i _
 apply Measurable.mul
 ·exact (by dsimp only [dP,Pf];fun_prop:Continuous (fun p:dP X n r=>(p.val.2 i:ℝ))).measurable.ennreal_ofReal
 ·exact (Measure.measurable_coe hs).comp
   (Measure.measurable_dirac.comp (by dsimp only [dP,Pf];fun_prop:Continuous (fun p:dP X n r=>p.val.1 i)).measurable)
omit [SecondCountableTopology X] [BorelSpace X] in
lemma akd :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 ∀ (p:dP X n r) {f:X->ℝ≥0∞} (hf:Measurable f),∫⁻ x,f x ∂m1 p =
   ∑ i,ENNReal.ofReal (p.val.2 i:ℝ)*f (p.val.1 i):=by
 intro Pf agR dP m1 p f hf
 unfold m1;rw [lintegral_finsetSum_measure]
 apply Finset.sum_congr rfl
 intro i _
 simp only [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul]
omit [SecondCountableTopology X] [BorelSpace X] in
lemma Qd :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 ∀ (p:dP X n r),m1 p univ≤n:=by
 intro Pf agR dP m1 p
 have h:=akd p measurable_const
  (f:=fun _=>(1:ℝ≥0∞))
 simp only [lintegral_one,mul_one] at h
 rw [h]
 calc
  ∑ i:Fin n,ENNReal.ofReal (p.val.2 i:ℝ) ≤ ∑ _i:Fin n,(1:ℝ≥0∞):=
   Finset.sum_le_sum fun i _=>by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (p.val.2 i).property.2
  _=n:=by simp
lemma a2l :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 let tq {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (P:ProbabilityMeasure (dP X n r)):Measure X:=
  (P:Measure (dP X n r)).bind m1
 ∀ (P:ProbabilityMeasure (dP X n r)) {f:X->ℝ≥0∞} (hf:Measurable f),∫⁻ x,f x ∂tq P =
   ∫⁻ p:dP X n r,∑ i,ENNReal.ofReal (p.val.2 i:ℝ)*f (p.val.1 i)
    ∂(P:Measure (dP X n r)):=by
 intro Pf agR dP m1 tq P f hf
 unfold tq;rw [Measure.lintegral_bind
  Iw.aemeasurable hf.aemeasurable]
 exact lintegral_congr fun p=>akd p hf
end J
section J
open scoped ENNReal Classical
lemma bg7 {I X:Type} [Fintype I] [DecidableEq X]
  (p:I->X) (hp:Injective p) (w:I->ℝ) (F:Finset X) :
  ∑ x∈F,(∑ i,if p i=x then w i else 0) ^ 2 ≤ ∑ i,w i ^ 2:=by
 classical
 have he (x:X):(∑ i,if p i=x then w i else 0) ^ 2 =
   ∑ i,if p i=x then w i ^ 2 else 0:=by
  by_cases hx: ∃ i,p i=x
  ·obtain ⟨i,hi⟩:=hx
   have heq (j:I):p j=x ↔ j=i:=by
    constructor
    ·intro h;exact hp (h.trans hi.symm)
    ·rintro rfl;exact hi
   simp only [heq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ·have hn (i:I):p i≠x:=fun hi=>hx ⟨i,hi⟩
   simp [hn]
 simp_rw [he]
 rw [Finset.sum_comm]
 apply Finset.sum_le_sum
 intro i _
 simp only [Finset.sum_ite_eq]
 split
 ·exact le_rfl
 ·exact sq_nonneg _
end J
section J
open scoped ENNReal
lemma bg8 {I T:Type} [Fintype I] [MeasurableSpace T]
  (P:ProbabilityMeasure T) (h:I->T->ℝ)
  (hi: ∀ i,Integrable (h i) (P:Measure T))
  (hbound: ∀ t,∑ i,h i t ^ 2≤1) :
  ∑ i,(∫ t,h i t ∂(P:Measure T)) ^ 2≤1:=by
 let v:I->ℝ:=fun i => ∫ t,h i t ∂(P:Measure T)
 let S:=∑ i,v i ^ 2
 have hS0:0≤S:=Finset.sum_nonneg fun _ _=> sq_nonneg _
 have hb (t:T): ∑ i,v i*h i t≤Real.sqrt S:=by
  have hh:Real.sqrt (∑ i,h i t ^ 2)≤1:=
   Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hbound t⟩
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (fun i=>h i t)).trans
   (by simpa only [S,mul_one] using mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg S))
 have hsi:Integrable (fun t => ∑ i,v i*h i t) (P:Measure T):=
  integrable_finsetSum _ fun i _=>(hi i).const_mul (v i)
 have he: ∫ t,∑ i,v i*h i t ∂(P:Measure T)=S:=by
  rw [integral_finsetSum _ (fun i _=>(hi i).const_mul (v i))]
  simp only [integral_const_mul,S,v,sq]
 have hle:S≤Real.sqrt S:=by
  calc
   S = ∫ t,∑ i,v i*h i t ∂(P:Measure T):=he.symm
   _≤Real.sqrt S:=by
    simpa only [integral_const,probReal_univ,one_smul] using
     integral_mono_ae hsi (integrable_const (Real.sqrt S)) (Eventually.of_forall hb)
 have hsq:=Real.sq_sqrt hS0
 change S≤1
 nlinarith [Real.sqrt_nonneg S]
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X] {n:ℕ} {r:ℝ}
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma dP.baa (hr:0<r) :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 ∀ (p:dP X n r),Injective p.val.1:=by
 intro Pf agR dP p
 intro i j hij
 by_contra hne
 have h:=p.property.2 i j hne
 rw [hij,dist_self] at h
 exact (not_le.mpr hr) h
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X] {n:ℕ} {r:ℝ}
lemma awi [DecidableEq X] :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 ∀ (p:dP X n r) (x:X),(m1 p {x}).toReal =
   ∑ i,if p.val.1 i=x then (p.val.2 i:ℝ) else 0:=by
 intro Pf agR dP m1 p x
 classical
 simp only [m1,Measure.coe_finsetSum,Finset.sum_apply,
  Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,Set.indicator_apply,
  mem_singleton_iff,Pi.one_apply]
 rw [ENNReal.toReal_sum (fun i _=>by split_ifs <;> simp)]
 apply Finset.sum_congr rfl
 intro i _
 split_ifs <;> simp [ENNReal.toReal_ofReal (p.val.2 i).property.1]
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X] {n:ℕ} {r:ℝ}
lemma awj (hr:0<r) :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let BC {X:Type} [MetricSpace X] [MeasurableSpace X] (ν:Measure X):Prop:=
  ∀ F:Finset X,∑ x∈F,(ν {x}).toReal ^ 2≤1
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 ∀ (p:dP X n r),BC (m1 p):=by
 intro Pf agR dP BC m1 p
 classical
 intro F
 have awi [DecidableEq X] (p:dP X n r) (x:X):(m1 p {x}).toReal = ∑ i,if p.val.1 i=x then (p.val.2 i:ℝ) else 0:=awi (p:=p) (x:=x)
 simp_rw [awi]
 exact (bg7 p.val.1 (_root_.OMA.S_arxiv_2603_15098.dP.baa hr p) (fun i=>(p.val.2 i:ℝ)) F).trans
  p.property.1
lemma aYH :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 ∀ (P:ProbabilityMeasure (dP X n r)) (x:X),Integrable (fun p=>(m1 p {x}).toReal)
   (P:Measure (dP X n r)):=by
 intro Pf agR dP m1 P x
 apply Integrable.of_bound
  (((Measure.measurable_coe (measurableSet_singleton x)).comp
   Iw).ennreal_toReal.aestronglyMeasurable) n
 apply Eventually.of_forall
 intro p
 rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
 change (m1 p {x}).toReal≤(n:ℝ)
 have hle:m1 p {x}≤n:=
  (measure_mono (subset_univ _)).trans (Qd p)
 simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hle
end J
namespace MarkedHit
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [SecondCountableTopology X]
 [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
 [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,Y)] [BorelSpace C(unitInterval,Y)]
 {n:ℕ} {r:ℝ} (ι:C(X,Y))
set_option maxHeartbeats 480000 in
lemma aZi :
 let cp {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,Y)) {γ | ∃ t:unitInterval,γ t=ι x}
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 let dP (X:Type) [MetricSpace X] (n:ℕ) (r:ℝ):=
  agR (X:=X) n r
 let cJ {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace C(unitInterval,Y)] (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)) (x:X):ℝ:=
  (cp ι μ x).toReal
 let m1 {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (p:dP X n r):Measure X:=
  ∑ i,ENNReal.ofReal (p.val.2 i:ℝ) • Measure.dirac (p.val.1 i)
 let tq {X:Type} [MetricSpace X] [MeasurableSpace X] {n:ℕ} {r:ℝ} (P:ProbabilityMeasure (dP X n r)):Measure X:=
  (P:Measure (dP X n r)).bind m1
 ∀ (P:ProbabilityMeasure (dP X n r)) (μ:ProbabilityMeasure C(unitInterval,Y)),∫ x,cJ ι μ x ∂tq P =
   ∫ p,∑ i,(p.val.2 i:ℝ)*cJ ι μ (p.val.1 i)
    ∂(P:Measure (dP X n r)):=by
 intro cp Pf agR dP cJ m1 tq P μ
 let v:dP X n r->ℝ:=fun p =>
  ∑ i,(p.val.2 i:ℝ)*cJ ι μ (p.val.1 i)
 have r3 (ι:C(X,Y)) (μ:ProbabilityMeasure C(unitInterval,Y)):Measurable (cp ι μ):=r3 ι (μ:=μ)
 have a2l (P:ProbabilityMeasure (dP X n r)) {f:X->ℝ≥0∞} (hf:Measurable f): ∫⁻ x,f x ∂tq P = ∫⁻ p:dP X n r,∑ i,ENNReal.ofReal (p.val.2 i:ℝ)*f (p.val.1 i) ∂(P:Measure (dP X n r)):=a2l (P:=P) (f:=f) (hf:=hf)
 have hv0 (p:dP X n r):0≤v p:=
  Finset.sum_nonneg fun i _=> mul_nonneg (p.val.2 i).property.1 (mS ι _ _)
 have hvm:Measurable v:=by
  apply Finset.measurable_sum
  intro i _
  exact (by dsimp only [dP,Pf];fun_prop:Continuous (fun p:dP X n r=>(p.val.2 i:ℝ))).measurable.mul
   (((r3 ι μ).comp
    (by dsimp only [dP,Pf];fun_prop:Continuous (fun p:dP X n r=>p.val.1 i)).measurable).ennreal_toReal)
 have aO (p:dP X n r) :
   (∑ i,ENNReal.ofReal (p.val.2 i:ℝ)*cp ι μ (p.val.1 i)) =
    ENNReal.ofReal (v p):=by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
   mul_nonneg (p.val.2 i).property.1 (mS ι _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (p.val.2 i).property.1]
  change _=_*ENNReal.ofReal (cp ι μ (p.val.1 i)).toReal
  rw [ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (oM ι _ _) (by simp)))]
 calc
  ∫ x,cJ ι μ x ∂tq P =
    (∫⁻ x,cp ι μ x ∂tq P).toReal:=
   integral_toReal (r3 ι μ).aemeasurable
    (Eventually.of_forall fun x=>lt_of_le_of_lt (oM ι _ _) (by simp))
  _=(∫⁻ p,ENNReal.ofReal (v p) ∂(P:Measure (dP X n r))).toReal:=by
   rw [a2l P (r3 ι μ)]
   simp_rw [aO]
  _ = ∫ p,v p ∂(P:Measure (dP X n r)):=by
   have he:=integral_toReal (μ:=(P:Measure (dP X n r)))
    hvm.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)
   simpa only [ENNReal.toReal_ofReal (hv0 _)] using he.symm
end J
end MarkedHit
lemma aH2 {I Z:Type} [Fintype I]
  (D:I->Set Z) (f:I->Z->ℝ) (w:I->ℝ)
  (hne: ∀ i,(D i).Nonempty)
  (hw: ∀ i,0≤w i) (hw1:(∑ i,w i)=1) {b:ℝ}
  (hbound: ∀ z:I->Z,(∀ i,z i∈D i) -> ∑ i,w i*f i (z i)≤b) :
  ∑ i,w i*sSup (f i '' D i)≤b:=by
 classical
 by_contra h
 let δ:=((∑ i,w i*sSup (f i '' D i)) - b)/2
 have hδ:0<δ:=by dsimp [δ];linarith
 have eb (i:I): ∃ z∈D i,sSup (f i '' D i) - δ<f i z:=by
  obtain ⟨v,⟨z,hz,rfl⟩,hv⟩:=exists_lt_of_lt_csSup ((hne i).image (f i))
   (sub_lt_self _ hδ)
  exact ⟨z,hz,hv⟩
 choose z hzD hz using eb
 have hs:(∑ i,w i*sSup (f i '' D i)) - δ≤b:=calc
  (∑ i,w i*sSup (f i '' D i)) - δ =
    ∑ i,w i*(sSup (f i '' D i) - δ):=by
   simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw1,one_mul]
  _ ≤ ∑ i,w i*f i (z i):=
   Finset.sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (hz i).le (hw i)
  _≤b:=hbound z hzD
 dsimp [δ] at hs
 linarith
section J
open scoped ENNReal
lemma aZa (k:ℕ) (w:Fin k->ℝ) (hw: ∀ i,0≤w i) (hw1:(∑ i,w i)=1) (f:ℕ->ℝ) :
 let aeW (k:ℕ) (w:Fin k->ℝ) (hw: ∀ i,0≤w i)
   (hw1:(∑ i,w i)=1):ProbabilityMeasure ℕ:=
  ⟨∑ i,ENNReal.ofReal (w i) • Measure.dirac i.val,by
   constructor
   simp only [Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
   rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>hw i),hw1,ENNReal.ofReal_one]⟩
 ∫ a,f a ∂(aeW k w hw hw1:Measure ℕ) = ∑ i,w i*f i.val:=by
 intro aeW
 change ∫ a,f a ∂(∑ i:Fin k,ENNReal.ofReal (w i) • Measure.dirac i.val)=_
 rw [integral_finsetSum_measure]
 ·simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw _),
   smul_eq_mul]
 ·intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
end J
namespace FusionTrajectory
section J
open ProbabilityTheory Preorder
open scoped ENNReal
lemma agP (n:ℕ) (x:ℕ->ℕ) :
 let u9 (n:ℕ):=↥(Finset.Iic n)->ℕ
 let history (n:ℕ) (h:u9 n):List ℕ:=
  PiNat.res (fun i=>h ⟨min (i+1) n,Finset.mem_Iic.mpr (Nat.min_le_right (i+1) n)⟩) n
 let branch (x:ℕ->ℕ) (i:ℕ):ℕ:=x (i+1)
 history n (frestrictLe n x)=PiNat.res (branch x) n:=by
 intro u9 history branch
 apply PiNat.res_eq_res.mpr
 intro i hi
 simp only [frestrictLe_apply,branch]
 congr 1
 exact Nat.min_eq_left (by omega)
end J
end FusionTrajectory
section J
open TopologicalSpace
lemma yh
  {Z Ω:Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
  {law:Z->ProbabilityMeasure Ω} (cN:Continuous law):Measurable law:=by
 have hm:Measurable (fun z=>(law z:Measure Ω)):=by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
   BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  have h:LowerSemicontinuous (fun z=>(law z:Measure Ω) U):=by
   apply lowerSemicontinuous_iff_le_liminf.mpr
   intro z
   exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto cN.continuousAt hU
  exact h.measurable
 exact hm.subtype_mk
end J
lemma axC {X:Type} (D:Set X) (hD:D.Countable) :
  ∃ (I:Set ℕ) (p:I->X),IsClosed I∧Injective p∧range p=D:=by
 let:Countable D:=hD.to_subtype
 obtain ⟨f,hf⟩:=exists_injective_nat D
 let e:D ≃ range f:=Equiv.ofInjective f hf
 let p:range f->X:=fun i=>(e.symm i).val
 refine ⟨range f,p,isClosed_discrete _,Subtype.val_injective.comp e.symm.injective,?_⟩
 ext x
 constructor
 ·rintro ⟨i,rfl⟩
  exact (e.symm i).property
 ·intro hx
  exact ⟨e ⟨x,hx⟩,by simp [p]⟩
section J
open scoped ENNReal Classical
variable {X A:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
set_option maxHeartbeats 480000 in
lemma aHI (μ:ProbabilityMeasure C(unitInterval,X)) (a:A->X) {C:ℝ} (hC:0≤C) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let d2 {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  ∫⁻ γ,mv γ x ∂(μ:Measure C(unitInterval,X))
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 ∀ (hb:a8 (fun s=>d2 μ (a s))≤ENNReal.ofReal C) (F:Finset X) (hF:(↑F:Set X)⊆range a),∑ x∈F,cJ μ x ^ 2≤C ^ 2:=by
 intro cp cJ Bz mv d2 a8 hb F hF
 have mS (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):0≤cJ μ x:=mS (μ:=μ) (x:=x)
 classical
 have hs:(∑' s,d2 μ (a s) ^ 2)≤(ENNReal.ofReal C) ^ 2:=by
  have he:a8 (fun s=>d2 μ (a s)) ^ 2 =
    ∑' s,d2 μ (a s) ^ 2:=by
   unfold a8;rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
   norm_num
  rw [← he]
  exact pow_le_pow_left' hb 2
 let lift:F->A:=fun x=>Classical.choose (hF x.property)
 have hlift (x:F):a (lift x)=x.val:=Classical.choose_spec (hF x.property)
 have hinj:Injective lift:=by
  intro x y h
  apply Subtype.ext
  rw [← hlift x,← hlift y,h]
 have hsum:(∑ x:F,cp μ x.val ^ 2)≤(ENNReal.ofReal C) ^ 2:=by
  calc
   _ ≤ ∑ x:F,d2 μ (a (lift x)) ^ 2:=by
    apply Finset.sum_le_sum
    intro x _
    rw [hlift]
    exact pow_le_pow_left' (amq μ x.val) 2
   _ ≤ ∑' s,d2 μ (a s) ^ 2:=
    calc
     _ = ∑ x∈Finset.univ.image lift,d2 μ (a x) ^ 2:=by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h=>hinj h
     _≤_:=ENNReal.sum_le_tsum _
   _≤_:=hs
 have hof:ENNReal.ofReal (∑ x∈F,cJ μ x ^ 2) =
   ∑ x:F,cp μ x.val ^ 2:=by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _)]
  rw [← Finset.sum_coe_sort F]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.ofReal_pow (mS μ x.val)]
  unfold cJ;rw [ENNReal.ofReal_toReal (ne_of_lt ((oM μ x.val).trans_lt (by simp)))]
 rw [← hof] at hsum
 have aTq:=ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hsum
 simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=> sq_nonneg _)),
  ENNReal.toReal_pow,ENNReal.toReal_ofReal hC] using aTq
end J
section J
open scoped ENNReal
lemma aer (S:Type) [Countable S] :
  ∃ w:S->ℝ≥0∞,(∀ s,w s≠0)∧(∀ s,w s ≠ ∞) ∧
   (∑' s,w s) < ∞ ∧ (∑' s,w s ^ 2) < ∞:=by
 obtain ⟨w,hw,hsum⟩:=K3 S
 have hw1: ∀ s,w s≤1:=fun s=>(ENNReal.le_tsum s).trans hsum
 refine ⟨w,fun s=>(hw s).ne',fun s=>ne_of_lt ((hw1 s).trans_lt (by simp)),
  hsum.trans_lt (by simp),?_⟩
 apply lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (hsum.trans_lt (by simp))
 intro s
 simpa only [pow_two,mul_one] using mul_le_mul' le_rfl (hw1 s)
end J
section J
open Metric
lemma aAb
  {f:ℕ->ℂ->ℂ} {F:ℂ->ℂ} {K W:Set ℂ}
  (hK:IsCompact K) (hF:ContinuousOn F K) (hW:IsClosed W)
  (hd:Disjoint (F '' K) W) (br:TendstoUniformlyOn f F atTop K) :
  ∀ᶠ n in atTop,Disjoint (f n '' K) W:=by
 have aq:F '' K⊆Wᶜ:=fun _ hx hw=>Set.disjoint_left.mp hd hx hw
 obtain ⟨δ,hδ,bh⟩:=(hK.image_of_continuousOn hF).exists_thickening_subset_open
  hW.isOpen_compl aq
 filter_upwards [Metric.tendstoUniformlyOn_iff.mp br δ hδ] with n hn
 apply Set.disjoint_left.mpr
 rintro z ⟨x,hx,rfl⟩ hz
 apply bh ?_ hz
 exact mem_thickening_iff.mpr ⟨F x,mem_image_of_mem _ hx,by simpa only [dist_comm] using hn x hx⟩
lemma axj (a:Circle) (y:ℝ) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let ey (a:Circle) (y x:ℝ):ℂ:=rotation a (bX y x)
 Continuous (ey a y):=by
 intro bX ey
 exact (rotation a).continuous.comp (Qs y)
lemma axu (a:Circle) (y:ℝ) {W:Set ℂ} (hW:Convex ℝ W) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let ey (a:Circle) (y x:ℝ):ℂ:=rotation a (bX y x)
 Convex ℝ (ey a y ⁻¹' W):=by
 intro bX ey
 intro p hp q hq α β hα hβ hsum
 have he:bX y (α*p+β*q) =
   α • bX y p+β • bX y q:=by
  apply Complex.ext
  ·simp [bX]
  ·simp only [bX,Complex.add_im,Complex.real_smul,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
   calc
    y=(α+β)*y:=by rw [hsum,one_mul]
    _=α*y+β*y:=by ring
 change rotation a (bX y (α*p+β*q))∈W
 rw [he,map_add,map_smul,map_smul]
 exact hW hp hq hα hβ hsum
lemma a5I (a:Circle) (y:ℝ) (c:ℂ) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let ey (a:Circle) (y x:ℝ):ℂ:=rotation a (bX y x)
 dist (ey a y ((rotation a).symm c).re) c = |y - ((rotation a).symm c).im|:=by
 intro bX ey
 let d:=(rotation a).symm c
 have he:bX y d.re - d=((y - d.im:ℝ):ℂ)*Complex.I:=by
  apply Complex.ext <;> simp [bX]
 calc
  dist (ey a y d.re) c=dist (bX y d.re) d:=by
   conv_lhs=>rhs;rw [← (rotation a).apply_symm_apply c]
   exact (rotation a).dist_map _ _
  _ = |y - d.im|:=by
   rw [dist_eq_norm,he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_eq_abs]
lemma aFe (a:Circle) (y:ℝ) {U:Set ℂ} (hU:IsOpen U) {s t:ℝ} :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let ey (a:Circle) (y x:ℝ):ℂ:=rotation a (bX y x)
 ∀ (hs:ey a y s∉closure U) (ht:ey a y t∈U),∃ b∈uIcc s t,b≠s∧ey a y b∈frontier U:=by
 intro bX ey hs ht
 let C:=ey a y '' uIcc s t
 have hC:IsPreconnected C:=
  isPreconnected_uIcc.image _ (axj a y).continuousOn
 have hsC:ey a y s∈C:=mem_image_of_mem _ left_mem_uIcc
 have htC:ey a y t∈C:=mem_image_of_mem _ right_mem_uIcc
 have q1:(C∩frontier U).Nonempty:=by
  by_contra h
  have cv: ∀ z∈C,z∉frontier U:=by
   intro z hz hzF
   exact h ⟨z,hz,hzF⟩
  have ay:C⊆U∪(closure U)ᶜ:=by
   intro z hz
   by_cases hzU:z∈U
   ·exact Or.inl hzU
   ·right
    intro pl
    exact cv z hz ⟨pl,by simpa only [hU.interior_eq] using hzU⟩
  have hd:Disjoint U (closure U)ᶜ:=disjoint_left.mpr
   (fun z hz hzc=>hzc (subset_closure hz))
  rcases hC.subset_or_subset hU isClosed_closure.isOpen_compl hd ay with h | h
  ·exact hs (subset_closure (h hsC))
  ·exact h htC (subset_closure ht)
 obtain ⟨z,⟨b,hb,rfl⟩,hbf⟩:=q1
 refine ⟨b,hb,?_,hbf⟩
 intro he
 subst b
 exact hs hbf.1
set_option maxHeartbeats 480000 in
lemma a2X (a:Circle) {U Q W:Set ℂ} (hU:IsOpen U) (hQU:Q⊆U) (hQW:Q⊆W) (hW:Convex ℝ W) {c:ℂ} {δ:ℝ} (bV:ball c δ⊆(closure U)ᶜ∩W) {J:Set ℝ} (hJ:J⊆(fun z=>((rotation a).symm z).im) '' Q ∩
   Ioo (((rotation a).symm c).im - δ) (((rotation a).symm c).im+δ)) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let ey (a:Circle) (y x:ℝ):ℂ:=rotation a (bX y x)
 ∀ y∈J,∃ s t:ℝ,s≠t ∧
   ey a y s∈ball c δ∧ey a y t∈frontier U ∧
   ∀ x∈uIcc s t,ey a y x∈W:=by
 intro bX ey
 have a5I: ∀ (a:Circle) (y:ℝ) (c:ℂ),dist (ey a y ((rotation a).symm c).re) c = |y - ((rotation a).symm c).im|:=@a5I
 intro y hy
 obtain ⟨⟨q,hq,hqy⟩,hyl,hyr⟩:=hJ hy
 let s:=((rotation a).symm c).re
 let t:=((rotation a).symm q).re
 have G9:ey a y s∈ball c δ:=by
  rw [mem_ball,a5I]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
 have hqt:ey a y t=q:=by
  change rotation a (bX y ((rotation a).symm q).re)=q
  rw [show bX y ((rotation a).symm q).re=(rotation a).symm q by
   apply Complex.ext
   ·rfl
   ·exact hqy.symm]
  exact (rotation a).apply_symm_apply q
 obtain ⟨b,hb,hbs,hbf⟩:=aFe a y hU
  (bV G9).1 (hqt ▸ hQU hq)
 have tc:uIcc s t⊆ey a y ⁻¹' W:=
  (axu a y hW).ordConnected.uIcc_subset
   (bV G9).2 (by change ey a y t∈W;simpa only [hqt] using hQW hq)
 exact ⟨s,b,hbs.symm,G9,hbf,(uIcc_subset_uIcc_left hb).trans tc⟩
lemma aCV (H:ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (hγ:Continuous γ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:range γ=frontier (ag H)) {z:ℂ} (hz:z∈ag H) {K O:Set ℂ} (hK:IsCompact K) (hKH:K⊆ag H) (hO:IsOpen O) (hHO:closure (ag H)⊆O),∃ δ:ℝ,0<δ ∧ ∀ (γ':Circle->ℂ) (z':ℂ) (J:ℂ ≃ₜ ℂ),
   (∀ t,dist (γ' t) (γ t)<δ)->dist z' z<δ →
   range γ'=frontier (ag J)->z'∈ag J →
   K⊆ag J∧closure (ag J)⊆O:=by
 intro ag a5 z hz K O hK hKH hO hHO
 by_contra! h
 let δ:ℕ->ℝ:=fun n=>1/((n:ℝ)+1)
 have hδ (n:ℕ):0<δ n:=by dsimp [δ];positivity
 have ahO:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 choose γn zn Jn iW aVs uk hzn qY using fun n=>h (δ n) (hδ n)
 have br:TendstoUniformly γn γ atTop:=by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ahO.eventually (gt_mem_nhds hε)] with n hn t
  simpa only [dist_comm] using (iW n t).trans hn
 have aVC:Tendsto zn atTop (𝓝 z):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ahO.eventually (gt_mem_nhds hε)] with n hn
  exact (aVs n).trans hn
 have Al:=Ch H Jn γ γn hγ a5
  (Eventually.of_forall uk) br hz aVC (Eventually.of_forall hzn) hK hKH
 have ph:=Ck H Jn γ γn hγ a5
  (Eventually.of_forall uk) br hO hHO
 obtain ⟨n,hn,hn'⟩:=(Al.and ph).exists
 exact qY n hn hn'
lemma aen {X:Type} [TopologicalSpace X] (f₀:C(X,ℂ)) (γ:C(Circle,X)) (a:X) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:range (f₀.comp γ)=frontier (ag H)) (ha:f₀ a∈ag H) {K O:Set ℂ} (hK:IsCompact K) (hKH:K⊆ag H) (hO:IsOpen O) (hHO:closure (ag H)⊆O),∃ V:Set C(X,ℂ),IsOpen V∧f₀∈V ∧
   ∀ f∈V,∀ J:ℂ ≃ₜ ℂ,
    range (f.comp γ)=frontier (ag J) →
    f a∈ag J →
    K⊆ag J∧closure (ag J)⊆O:=by
 intro ag a5 ha K O hK hKH hO hHO
 obtain ⟨δ,hδ,ui⟩:=aCV H (f₀.comp γ)
  (f₀.comp γ).continuous a5 ha hK hKH hO hHO
 let V:Set C(X,ℂ):=
  {f | dist (f.comp γ) (f₀.comp γ)<δ}∩{f | dist (f a) (f₀ a)<δ}
 have hV:IsOpen V:=
  (isOpen_lt ((ContinuousMap.continuous_precomp γ).dist continuous_const)
   continuous_const).inter
   (isOpen_lt ((continuous_eval_const a).dist continuous_const)
    continuous_const)
 refine ⟨V,hV,⟨by simpa using hδ,by simpa using hδ⟩,?_⟩
 intro f hf J hJ haJ
 exact ui (f.comp γ) (f a) J
  (fun t=>(ContinuousMap.dist_apply_le_dist t).trans_lt hf.1) hf.2 hJ haJ
lemma WH (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 range (fun t:Circle=>H (t:ℂ))=frontier (ag H):=by
 intro ag
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 rw [l8]
 ext z
 constructor
 ·rintro ⟨t,rfl⟩
  exact ⟨t,t.property,rfl⟩
 ·rintro ⟨t,ht,rfl⟩
  exact ⟨⟨t,ht⟩,rfl⟩
set_option maxHeartbeats 480000 in
lemma aD8 :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let kY (G:Set Sphere):={z:ℂ // (z:Sphere)∈G}
 let fE {G:Set Sphere} (F:ℂ->ℂ)
   (hF:ContinuousOn F (((↑):ℂ->Sphere) ⁻¹' G)):C(kY G,ℂ):=
  ⟨fun z=>F z,hF.domRestrict⟩
 ∀ (ai:aG) {G:Set Sphere} (hG:IsOpen G) (F₀:ℂ->ℂ) (e6:ContinuousOn F₀ (((↑):ℂ->Sphere) ⁻¹' G)) (T7: ∀ U,IsOpen U->U⊆((↑):ℂ->Sphere) ⁻¹' G->IsOpen (F₀ '' U)) (TP:InjOn F₀ (((↑):ℂ->Sphere) ⁻¹' G)) (H:ℂ ≃ₜ ℂ) (hHG:closure (ag H)⊆((↑):ℂ->Sphere) ⁻¹' G) {K:Set ℂ} (hK:IsCompact K) (hKF:K⊆F₀ '' ag H),∃ V:Set C(kY G,ℂ),IsOpen V∧fE F₀ e6∈V ∧
   ∀ (F:ℂ->ℂ) (hF:ContinuousOn F (((↑):ℂ->Sphere) ⁻¹' G)),
    fE F hF∈V →
    (∀ U,IsOpen U->U⊆((↑):ℂ->Sphere) ⁻¹' G->IsOpen (F '' U)) →
    InjOn F (((↑):ℂ->Sphere) ⁻¹' G)->K⊆F '' ag H:=by
 intro aG ag kY fE ai G hG F₀ e6 T7 TP H hHG K hK hKF
 let bf2 {G:Set Sphere} (H:ℂ ≃ₜ ℂ)
   (hH:frontier (ag H)⊆((↑):ℂ->Sphere) ⁻¹' G) :
   C(Circle,kY G):=
  ⟨fun t=>⟨H t,hH ((WH H).symm ▸ mem_range_self t)⟩,
   (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
 have K1: ∀ (ai:aG) {f:ℂ->ℂ} {G:Set ℂ} (hG:IsOpen G) (hc:ContinuousOn f G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hi:InjOn f G) (H:ℂ ≃ₜ ℂ) (hHG:closure (ag H)⊆G),∃ K:ℂ ≃ₜ ℂ,f '' ag H=ag K∧f '' closure (ag H)=closure (ag K)∧frontier (ag K)=f '' frontier (ag H):=@K1
 have aen: ∀ {X:Type} [TopologicalSpace X] (f₀:C(X,ℂ)) (γ:C(Circle,X)) (a:X) (H:ℂ ≃ₜ ℂ) (a5:range (f₀.comp γ)=frontier (ag H)) (ha:f₀ a∈ag H) {K O:Set ℂ} (hK:IsCompact K) (hKH:K⊆ag H) (hO:IsOpen O) (hHO:closure (ag H)⊆O),∃ V:Set C(X,ℂ),IsOpen V∧f₀∈V ∧ ∀ f∈V,∀ J:ℂ ≃ₜ ℂ,range (f.comp γ)=frontier (ag J)->f a∈ag J->K⊆ag J∧closure (ag J)⊆O:=@aen
 have WH: ∀ (H:ℂ ≃ₜ ℂ),range (fun t:Circle=>H (t:ℂ))=frontier (ag H):=@WH
 obtain ⟨J₀,afM,_,aKw⟩:=K1 ai
  (hG.preimage OnePoint.continuous_coe) e6 T7 TP H hHG
 let γ:=bf2 H (frontier_subset_closure.trans hHG)
 have h0H:H 0∈ag H:=⟨0,by simp,rfl⟩
 let a:kY G:=⟨H 0,hHG (subset_closure h0H)⟩
 have a5:range ((fE F₀ e6).comp γ) =
   frontier (ag J₀):=by
  change range (F₀∘(fun t:Circle=>H (t:ℂ)))=_
  rw [range_comp,WH,aKw]
 have ha:(fE F₀ e6) a∈ag J₀:=
  afM ▸ mem_image_of_mem F₀ h0H
 obtain ⟨V,hV,hfV,ui⟩:=aen
  (fE F₀ e6) γ a J₀ a5 ha hK (afM ▸ hKF)
  isOpen_univ (subset_univ _)
 refine ⟨V,hV,hfV,?_⟩
 intro F hF hFV ho hi
 obtain ⟨J,hJ,_,F0⟩:=K1 ai
  (hG.preimage OnePoint.continuous_coe) hF ho hi H hHG
 have Tt:range ((fE F hF).comp γ)=frontier (ag J):=by
  change range (F∘(fun t:Circle=>H (t:ℂ)))=_
  rw [range_comp,WH,F0]
 have ha':(fE F hF) a∈ag J:=
  hJ ▸ mem_image_of_mem F h0H
 exact hJ.symm ▸ (ui _ hFV J Tt ha').1
lemma a0V {G:Set Sphere} {P W:Set ℂ} (hP:IsCompact P) (hPG:P⊆((↑):ℂ->Sphere) ⁻¹' G) (hW:IsClosed W) :
 let kY (G:Set Sphere):={z:ℂ // (z:Sphere)∈G}
 IsOpen {f:C(kY G,ℂ) | Disjoint (f '' {x | x.val∈P}) W}:=by
 intro kY
 have hPC:IsCompact {x:kY G | x.val∈P}:=by
  apply Subtype.isCompact_iff.mpr
  have he:Subtype.val '' {x:kY G | x.val∈P}=P:=by
   ext z
   constructor
   ·rintro ⟨x,hx,rfl⟩;exact hx
   ·intro hz;exact ⟨⟨z,hPG hz⟩,hz,rfl⟩
  rw [he]
  exact hP
 convert (postTransparency:=.instances) ContinuousMap.isOpen_setOfPred_mapsTo hPC hW.isOpen_compl using 1
 ext f
 simp only [Set.mem_ofPred_eq,Set.disjoint_left,Set.MapsTo,Set.mem_compl_iff,
  Set.forall_mem_image]
end J
section J
open Metric al
open scoped Manifold ContDiff
lemma aoO (R:ℝ) (hR:0<R) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 let Eh (R:ℝ) (hR:0<R):ℂ ≃ₜ ℂ:=
  Ca (Homeomorph.refl ℂ) R hR
 ag (Eh R hR)=ball 0 R:=by
 intro ag Ca Eh
 simpa only [Eh,Homeomorph.refl_apply,id_eq,image_id'] using
  If (Homeomorph.refl ℂ) hR
end J
lemma aEB {I A:Type} [LinearOrder I] [WellFoundedLT I]
  (P: ∀ i:I,(Iio i->A)->A->Prop)
  (hP: ∀ (i:I) (g:Iio i->A),∃ a,P i g a) :
  ∃ f:I->A,∀ i,P i (fun j=>f j.val) (f i):=by
 let F (i:I) (g: ∀ j:I,j< i->A):A:=
  Classical.choose (hP i (fun j=>g j.val j.property))
 let f:I->A:=WellFounded.fix wellFounded_lt F
 refine ⟨f,?_⟩
 intro i
 have he:f i=F i (fun j _=>f j):=WellFounded.fix_eq wellFounded_lt F i
 rw [he]
 exact Classical.choose_spec (hP i (fun j=>f j.val))
section J
open Cardinal Ordinal
open scoped Cardinal Ordinal
lemma aIb :
 let BB:=(ω₁:Ordinal.{0}).ToType
 ¬Countable BB:=by
 intro BB
 rw [← Cardinal.mk_le_aleph0_iff,Cardinal.mk_toType]
 simp
lemma aCO {X:Type} (S:Set X) (hS: ¬S.Countable) :
 let BB:=(ω₁:Ordinal.{0}).ToType
 ∃ f:BB->X,
   Injective f∧range f⊆S:=by
 intro BB
 have hc:ℵ₁≤Cardinal.mk S:=by
  rw [Cardinal.aleph_one_le_iff,Cardinal.aleph0_lt_mk_iff]
  exact not_countable_iff.mp (Set.countable_coe_iff.not.mpr hS)
 have k6:Cardinal.mk BB≤Cardinal.mk S:=by
  simpa only [BB,Cardinal.mk_toType,Ordinal.card_omega] using hc
 obtain ⟨f⟩:=(Cardinal.le_def _ _).mp k6
 exact ⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective,
  by rintro x ⟨i,rfl⟩;exact (f i).property⟩
end J
section J
open scoped ENNReal
lemma apQ {X:Type} [TopologicalSpace X] (B:Set X) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 ∀ (Γ:b5 X) (t:unitInterval) (ht:Γ.1 t∈B) (mc:t∉ej B Γ),∃ k,c7 (Γ.2 k)<t∧t<dO (Γ.2 k):=by
 intro y1 g2 bC c7 dO b5 Oq ej Γ t ht mc
 by_contra h
 apply mc
 refine ⟨ht,?_⟩
 intro k
 by_cases hl:t≤c7 (Γ.2 k)
 ·exact Or.inl hl
 ·right
  by_contra hr
  exact h ⟨k,lt_of_not_ge hl,lt_of_not_ge hr⟩
end J
section J
open Metric
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma ar8 :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let pN:Prop:=
  ∀ (A B:Set ℂ),IsCompact A->IsConnected A →
   IsCompact B->IsConnected B →
   A⊆closedBall 0 1->B⊆closedBall 0 1 →
   ∀ θ:Fin 4->UnitAddCircle,StrictMono (cP∘θ) →
    eR (θ 0)∈A->eR (θ 2)∈A →
    eR (θ 1)∈B->eR (θ 3)∈B →
    (A∩B).Nonempty
 ∀ (dT:pN) (V:Set X) (hV:IsOpen V) (f:X->ℂ) (hf:ContinuousOn f (closure V)) (GD:InjOn f (closure V)) (CO:MapsTo f (closure V) (closedBall 0 1)) (γ:Fin 4->C(unitInterval,X)) (bc: ∀ i,γ i ⊥ ∉ V) (bg: ∀ i,γ i ⊤ ∈ V) (h02:γ 0 ⊤ = γ 2 ⊤) (h13:γ 1 ⊤ = γ 3 ⊤) (θ:Fin 4->UnitAddCircle) (hθ:StrictMono (cP∘θ)) (Te: ∀ i,f (γ i (ct (γ i) V))=eR (θ i)),∃ x∈V,(x∈ld (γ 0) V∨x∈ld (γ 2) V) ∧
   (x∈ld (γ 1) V∨x∈ld (γ 3) V):=by
 intro fH dB ct ld cP eR pN dT V hV f hf GD CO γ bc bg h02 h13 θ hθ Te
 let A:=ld (γ 0) V∪ld (γ 2) V
 let B:=ld (γ 1) V∪ld (γ 3) V
 have aq (i:Fin 4):ld (γ i) V⊆closure V:=
  aj4 (γ i) hV (bc i) (bg i)
 have hA:A⊆closure V:=union_subset (aq 0) (aq 2)
 have hB:B⊆closure V:=union_subset (aq 1) (aq 3)
 have hAc:IsCompact A:=(M7 (γ 0) V).union
  (M7 (γ 2) V)
 have hBc:IsCompact B:=(M7 (γ 1) V).union
  (M7 (γ 3) V)
 have hAn:IsConnected A:=ajI (γ 0) (γ 2) V h02
 have hBn:IsConnected B:=ajI (γ 1) (γ 3) V h13
 have bw (i:Fin 4):eR (θ i)∈f '' ld (γ i) V:=
  ⟨_,a1t (γ i) V,Te i⟩
 obtain ⟨z,⟨x,hx,hfx⟩,y,hy,hfy⟩:=dT (f '' A) (f '' B)
  (hAc.image_of_continuousOn (hf.mono hA)) (hAn.image f (hf.mono hA))
  (hBc.image_of_continuousOn (hf.mono hB)) (hBn.image f (hf.mono hB))
  (by rintro _ ⟨x,hx,rfl⟩;exact CO (hA hx))
  (by rintro _ ⟨y,hy,rfl⟩;exact CO (hB hy)) θ hθ
  (image_mono subset_union_left (bw 0)) (image_mono subset_union_right (bw 2))
  (image_mono subset_union_left (bw 1)) (image_mono subset_union_right (bw 3))
 have hxy:x=y:=GD (hA hx) (hB hy) (hfx.trans hfy.symm)
 subst y
 have hne (i j:Fin 4) (hij:i≠j) :
   γ i (ct (γ i) V)≠γ j (ct (γ j) V):=by
  intro he
  have hh:=congrArg f he
  rw [Te i,Te j] at hh
  exact hij (hθ.injective (congrArg cP (Jp hh)))
 have eL (i j:Fin 4) (hij:i≠j)
   (hxi:x∈ld (γ i) V) (hxj:x∈ld (γ j) V):x∈V:=by
  by_contra hv
  exact hne i j hij ((Ni (γ i) V hxi hv).symm.trans
   (Ni (γ j) V hxj hv))
 refine ⟨x,?_,hx,hy⟩
 rcases hx with hx | hx <;> rcases hy with hy | hy
 ·exact eL 0 1 (by decide) hx hy
 ·exact eL 0 3 (by decide) hx hy
 ·exact eL 2 1 (by decide) hx hy
 ·exact eL 2 3 (by decide) hx hy
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
lemma NA (μ:Measure X) [IsProbabilityMeasure μ] (i:Fin 2) :
 let qc {X:Type} [MeasurableSpace X] (i:Fin 2) (p:X × X):X:=if i=0 then p.1 else p.2
 MeasurePreserving (qc i) (μ.prod μ) μ:=by
 intro qc
 fin_cases i
 ·have he:qc (0:Fin 2)=(Prod.fst:X × X->X):=by
   funext p
   simp [qc]
  change MeasurePreserving (qc (0:Fin 2)) (μ.prod μ) μ
  rw [he]
  exact measurePreserving_fst
 ·have he:qc (1:Fin 2)=(Prod.snd:X × X->X):=by
   funext p
   simp [qc]
  change MeasurePreserving (qc (1:Fin 2)) (μ.prod μ) μ
  rw [he]
  exact measurePreserving_snd
lemma a5j (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i j:Fin 2) :
 let qc {X:Type} [MeasurableSpace X] (i:Fin 2) (p:X × X):X:=if i=0 then p.1 else p.2
 let xr {X:Type} {Y:Type} [MeasurableSpace X] [MeasurableSpace Y] (i j:Fin 2) (p:(X × X) × (Y × Y)):X × Y:=
  (qc i p.1,qc j p.2)
 MeasurePreserving (xr i j) ((μ.prod μ).prod (ν.prod ν)) (μ.prod ν):=by
 intro qc xr
 exact (NA μ i).prod (NA ν j)
lemma aIk (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R:Set (X × Y)) :
 let qc {X:Type} [MeasurableSpace X] (i:Fin 2) (p:X × X):X:=if i=0 then p.1 else p.2
 let xr {X:Type} {Y:Type} [MeasurableSpace X] [MeasurableSpace Y] (i j:Fin 2) (p:(X × X) × (Y × Y)):X × Y:=
  (qc i p.1,qc j p.2)
 ((μ.prod μ).prod (ν.prod ν)) {p | ∃ i j:Fin 2,xr i j p∈R} ≤
   4*(μ.prod ν) R:=by
 intro qc xr
 let M:=(μ.prod μ).prod (ν.prod ν)
 have he:{p | ∃ i j:Fin 2,xr i j p∈R} =
   ⋃ i:Fin 2,⋃ j:Fin 2,xr i j ⁻¹' R:=by ext p;simp
 rw [he]
 calc
  M (⋃ i:Fin 2,⋃ j:Fin 2,xr i j ⁻¹' R) ≤
    ∑' i:Fin 2,M (⋃ j:Fin 2,xr i j ⁻¹' R):=measure_iUnion_le _
  _ ≤ ∑' i:Fin 2,∑' j:Fin 2,M (xr i j ⁻¹' R):=
   ENNReal.tsum_le_tsum fun i=> measure_iUnion_le _
  _ ≤ ∑' _i:Fin 2,∑' _j:Fin 2,(μ.prod ν) R:=
   ENNReal.tsum_le_tsum fun i=>ENNReal.tsum_le_tsum fun j =>
    (a5j μ ν i j).measure_preimage_le R
  _=4*(μ.prod ν) R:=by simp [tsum_fintype];ring
end J
section J
open scoped ENNReal
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
lemma aIm (μ:Measure X) (ν:Measure Y)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (A₀ A₁:Set X) (B₀ B₁:Set Y) (r:ℝ≥0∞)
  (zN:r≤μ A₀) (zO:r≤μ A₁) (rG:r≤ν B₀) (RF:r≤ν B₁) :
  r ^ 4≤((μ.prod μ).prod (ν.prod ν)) ((A₀ ×ˢ A₁) ×ˢ (B₀ ×ˢ B₁)):=by
 rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
 calc
  r ^ 4=(r*r)*(r*r):=by ring
  _≤(μ A₀*μ A₁)*(ν B₀*ν B₁):=
   mul_le_mul' (mul_le_mul' zN zO) (mul_le_mul' rG RF)
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
lemma aIl (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A₀ A₁:Set X) (B₀ B₁:Set Y) (R:Set (X × Y)) (r b:ℝ≥0∞) (zN:r≤μ A₀) (zO:r≤μ A₁) (rG:r≤ν B₀) (RF:r≤ν B₁) :
 let qc {X:Type} [MeasurableSpace X] (i:Fin 2) (p:X × X):X:=if i=0 then p.1 else p.2
 let xr {X:Type} {Y:Type} [MeasurableSpace X] [MeasurableSpace Y] (i j:Fin 2) (p:(X × X) × (Y × Y)):X × Y:=
  (qc i p.1,qc j p.2)
 ∀ (dT: ∀ᵐ p ∂((μ.prod μ).prod (ν.prod ν)),
   p∈(A₀ ×ˢ A₁) ×ˢ (B₀ ×ˢ B₁) -> ∃ i j:Fin 2,xr i j p∈R) (hR:(μ.prod ν) R≤b),r ^ 4≤4*b:=by
 intro qc xr dT hR
 exact (aIm μ ν A₀ A₁ B₀ B₁ r zN zO rG RF).trans
  ((measure_mono_ae dT).trans ((aIk μ ν R).trans
   (mul_le_mul' (le_refl 4) hR)))
end J
section J
open scoped ENNReal
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
lemma aFB (C:ℝ≥0∞) (hC:C ≠ ∞) :
  ∃ δ:ℝ≥0∞,0<δ ∧
   4*(2*δ+(1+C)*δ ^ 2)<(1/10:ℝ≥0∞) ^ 4:=by
 have hsum:(1:ℝ≥0∞)+C ≠ ∞:=ENNReal.add_ne_top.mpr ⟨by norm_num,hC⟩
 have hc:Continuous (fun δ:ℝ≥0∞ => 4*(2*δ+(1+C)*δ ^ 2)):=
  (ENNReal.continuous_const_mul (by norm_num)).comp
   ((ENNReal.continuous_const_mul (by norm_num)).add
    ((ENNReal.continuous_const_mul hsum).comp (ENNReal.continuous_pow 2)))
 have ht:Filter.Tendsto (fun δ:ℝ≥0∞ => 4*(2*δ+(1+C)*δ ^ 2))
   (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
 have he:=ht.eventually_lt_const (ENNReal.pow_pos (ENNReal.div_pos (by norm_num) ENNReal.ofNat_ne_top) 4 :
  (0:ℝ≥0∞)<(1/10:ℝ≥0∞) ^ 4)
 have hp: ∀ᶠ δ:ℝ≥0∞ in nhdsWithin 0 (Ioi 0),0<δ:=self_mem_nhdsWithin
 exact (hp.and he).exists
end J
section J
open Metric
open scoped ENNReal Classical
variable {X A B:Type} [MetricSpace X] [MeasurableSpace A] [MeasurableSpace B]
set_option maxHeartbeats 480000 in
lemma ave :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let pC (l u:ℚ):Set UnitAddCircle:=
  cP ⁻¹' Ioo (l:ℝ) (u:ℝ)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let pN:Prop:=
  ∀ (A B:Set ℂ),IsCompact A->IsConnected A →
   IsCompact B->IsConnected B →
   A⊆closedBall 0 1->B⊆closedBall 0 1 →
   ∀ θ:Fin 4->UnitAddCircle,StrictMono (cP∘θ) →
    eR (θ 0)∈A->eR (θ 2)∈A →
    eR (θ 1)∈B->eR (θ 3)∈B →
    (A∩B).Nonempty
 ∀ (dT:pN) (V:Set X) (hV:IsOpen V) (f:X->ℂ) (hf:ContinuousOn f (closure V)) (GD:InjOn f (closure V)) (CO:MapsTo f (closure V) (Metric.closedBall 0 1)) (χ:X->UnitAddCircle) (hχ: ∀ x∈frontier V,f x=eR (χ x)) (P:ProbabilityMeasure A) (Q:ProbabilityMeasure B) (a:A->C(unitInterval,X)) (b:B->C(unitInterval,X)) (p q:X) (hp:p∈V) (hq:q∈V) (ha: ∀ᵐ z ∂(P:Measure A),a z ⊥ ∉ V∧a z ⊤ = p) (hb: ∀ᵐ z ∂(Q:Measure B),b z ⊥ ∉ V∧b z ⊤ = q) (l u:Fin 4->ℚ) (rP: ∀ i j,i<j->u i<l j) (ha0:(1/10:ℝ≥0∞)≤(P:Measure A)
   {z | χ (a z (ct (a z) V))∈pC (l 0) (u 0)}) (ha2:(1/10:ℝ≥0∞)≤(P:Measure A)
   {z | χ (a z (ct (a z) V))∈pC (l 2) (u 2)}) (hb1:(1/10:ℝ≥0∞)≤(Q:Measure B)
   {z | χ (b z (ct (b z) V))∈pC (l 1) (u 1)}) (hb3:(1/10:ℝ≥0∞)≤(Q:Measure B)
   {z | χ (b z (ct (b z) V))∈pC (l 3) (u 3)}),(1/10:ℝ≥0∞) ^ 4≤4*((P:Measure A).prod (Q:Measure B))
   {z | ∃ x∈V,x∈range (a z.1)∧x∈range (b z.2)}:=by
 intro fH dB ct cP pC eR pN dT V hV f hf GD CO χ hχ P Q a b p q hp hq ha hb l u rP ha0 ha2 hb1 hb3
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 let qc {X:Type} [MeasurableSpace X] (i:Fin 2) (p:X × X):X:=if i=0 then p.1 else p.2
 let E (i:Fin 4) (γ:C(unitInterval,X)):=
  χ (γ (ct γ V))∈pC (l i) (u i)
 let R:Set (A × B):={z | ∃ x∈V,x∈range (a z.1)∧x∈range (b z.2)}
 let M:=((P:Measure A).prod (P:Measure A)).prod ((Q:Measure B).prod (Q:Measure B))
 have hA (i:Fin 2): ∀ᵐ z ∂M,
   a (qc i z.1) ⊥ ∉ V∧a (qc i z.1) ⊤ = p:=
  ((NA (P:Measure A) i).comp
   measurePreserving_fst).quasiMeasurePreserving.ae ha
 have hB (i:Fin 2): ∀ᵐ z ∂M,
   b (qc i z.2) ⊥ ∉ V∧b (qc i z.2) ⊤ = q:=
  ((NA (Q:Measure B) i).comp
   measurePreserving_snd).quasiMeasurePreserving.ae hb
 apply aIl (P:Measure A) (Q:Measure B)
  {z | E 0 (a z)} {z | E 2 (a z)} {z | E 1 (b z)} {z | E 3 (b z)} R
  (1/10) (((P:Measure A).prod (Q:Measure B)) R) ha0 ha2 hb1 hb3 _ le_rfl
 filter_upwards [hA 0,hA 1,hB 0,hB 1] with z hA0 hA1 hB0 hB1 hz
 simp only [qc,Fin.isValue,ite_true,one_ne_zero,ite_false] at hA0 hA1 hB0 hB1
 let γ:Fin 4->C(unitInterval,X):=![a z.1.1,b z.2.1,a z.1.2,b z.2.2]
 have aif: ∀ i,γ i ⊥ ∉ V:=by
  intro i
  fin_cases i
  ·exact hA0.1
  ·exact hB0.1
  ·exact hA1.1
  ·exact hB1.1
 have aie: ∀ i,γ i ⊤ ∈ V:=by
  intro i
  fin_cases i
  ·exact hA0.2 ▸ hp
  ·exact hB0.2 ▸ hq
  ·exact hA1.2 ▸ hp
  ·exact hB1.2 ▸ hq
 let θ:Fin 4->UnitAddCircle:=fun i=>χ (γ i (ct (γ i) V))
 have aio: ∀ i,θ i∈pC (l i) (u i):=by
  intro i
  fin_cases i
  ·exact hz.1.1
  ·exact hz.2.1
  ·exact hz.1.2
  ·exact hz.2.2
 have aWU:StrictMono (cP∘θ):=by
  intro i j hij
  have hi:=(aio i).2
  have hj:=(aio j).1
  have gI:(u i:ℝ)<(l j:ℝ):=by exact_mod_cast rP i j hij
  exact hi.trans (gI.trans hj)
 obtain ⟨x,hxV,hxA,hxB⟩:=ar8 dT V hV f
  hf GD CO γ aif aie (hA0.2.trans hA1.2.symm)
  (hB0.2.trans hB1.2.symm) θ aWU
  (fun i=>hχ _ (tl (γ i) hV (aif i) (aie i)))
 have cI (γ:C(unitInterval,X)):ld γ V⊆range γ:=image_subset_range _ _
 rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
 ·exact ⟨0,0,x,hxV,cI _ hxA,cI _ hxB⟩
 ·exact ⟨0,1,x,hxV,cI _ hxA,cI _ hxB⟩
 ·exact ⟨1,0,x,hxV,cI _ hxA,cI _ hxB⟩
 ·exact ⟨1,1,x,hxV,cI _ hxA,cI _ hxB⟩
end J
section J
open scoped ENNReal
variable {X:Type} [MeasurableSpace X]
lemma aun (μ:ProbabilityMeasure X)
  [NullSingletonClass (μ:Measure X)] (c:UnitAddCircle->X)
  (hc:MeasurableEmbedding c) (hs:(μ:Measure X) (range c)ᶜ=0) :
  NullSingletonClass (μ.map hc.measurable_invFun.aemeasurable:Measure UnitAddCircle):=by
 constructor
 intro θ
 rw [ProbabilityMeasure.map_apply' μ hc.measurable_invFun.aemeasurable (measurableSet_singleton θ)]
 apply measure_mono_null (t:={c θ}∪(range c)ᶜ)
 ·intro x hx
  by_cases hr:x∈range c
  ·left
   obtain ⟨t,rfl⟩:=hr
   have ht:t=θ:=(hc.leftInverse_invFun t).symm.trans hx
   exact congrArg c ht
  ·exact Or.inr hr
 ·exact measure_union_null (measure_singleton (c θ)) hs
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
 [SecondCountableTopology X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [SecondCountableTopology X] in
set_option maxHeartbeats 480000 in
lemma a1m (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V) (χ:X->UnitAddCircle) (hχ:Measurable χ) (l u:ℚ) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let pC (l u:ℚ):Set UnitAddCircle:=
  cP ⁻¹' Ioo (l:ℝ) (u:ℝ)
 let DB {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X))
   (V:Set X) (hV:IsOpen V) (χ:X->UnitAddCircle) (hχ:Measurable χ):ProbabilityMeasure UnitAddCircle:=
  (rZ μ V hV).map hχ.aemeasurable
 (DB μ V hV χ hχ:Measure UnitAddCircle) (pC l u) =
   (μ:Measure C(unitInterval,X))
    {γ | χ (γ (ct γ V))∈pC l u}:=by
 intro fH dB ct rZ cP pC DB
 have Xd: ∀ (l u:ℚ),MeasurableSet (pC l u):=@Xd
 unfold DB;rw [ProbabilityMeasure.map_apply' _ hχ.aemeasurable
  (Xd l u)]
 unfold rZ;rw [ProbabilityMeasure.map_apply' _
  (Iy V hV).aemeasurable
  (hχ (Xd l u))]
 rfl
lemma a1n (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V) (c:UnitAddCircle->X) (hc:MeasurableEmbedding c) :
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 let DB {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X))
   (V:Set X) (hV:IsOpen V) (χ:X->UnitAddCircle) (hχ:Measurable χ):ProbabilityMeasure UnitAddCircle:=
  (rZ μ V hV).map hχ.aemeasurable
 ∀ (hs:(rZ μ V hV:Measure X) (range c)ᶜ=0) [NullSingletonClass (rZ μ V hV:Measure X)],NullSingletonClass (DB μ V hV hc.invFun hc.measurable_invFun:Measure UnitAddCircle):=by
 intro rZ DB hs _
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 exact aun (rZ μ V hV) c hc hs
end J
section J
open scoped ENNReal
lemma aGy {I K:Type} [Countable K]
  (S:Set I) (hS: ¬ S.Countable) (P:I->K->Prop)
  (hP: ∀ i∈S,∃ k,P i k) :
  ∃ k,¬ {i | i∈S∧P i k}.Countable:=by
 by_contra h
 push Not at h
 apply hS
 apply (countable_iUnion h).mono
 intro i hi
 obtain ⟨k,hk⟩:=hP i hi
 exact mem_iUnion.mpr ⟨k,hi,hk⟩
lemma aDf {I:Type} [LinearOrder I]
  {S:Set I} (hS: ¬ S.Countable): ∃ i∈S,∃ j∈S,i<j:=by
 by_contra h
 push Not at h
 apply hS
 apply Set.Subsingleton.countable
 intro i hi j hj
 exact le_antisymm (h j hj i hi) (h i hi j hj)
lemma aA8 {I:Type} (S:Set I) (hS: ¬ S.Countable) (μ:I->ProbabilityMeasure UnitAddCircle) (hμ: ∀ i∈S,NullSingletonClass (μ i:Measure UnitAddCircle)) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let pC (l u:ℚ):Set UnitAddCircle:=
  cP ⁻¹' Ioo (l:ℝ) (u:ℝ)
 ∃ l u:Fin 4->ℚ,
   (∀ k,0<l k∧l k<u k∧u k<1) ∧
   (∀ k j,k<j->u k<l j) ∧
   ¬ {i | i∈S ∧ ∀ k,(1/10:ℝ≥0∞) <
    (μ i:Measure UnitAddCircle) (pC (l k) (u k))}.Countable:=by
 intro cP pC
 let P (i:I) (a:(Fin 4->ℚ) × (Fin 4->ℚ)):Prop:=
  (∀ k,0<a.1 k∧a.1 k<a.2 k∧a.2 k<1 ∧
   (1/10:ℝ≥0∞)<(μ i:Measure UnitAddCircle) (pC (a.1 k) (a.2 k))) ∧
  ∀ k j,k<j->a.2 k<a.1 j
 have hex: ∀ i∈S,∃ a,P i a:=by
  intro i hi
  have:=hμ i hi
  obtain ⟨l,u,ik,s7⟩:=aCt (μ i)
  exact ⟨(l,u),ik,s7⟩
 obtain ⟨⟨l,u⟩,h⟩:=aGy S hS P hex
 have hne:{i | i∈S∧P i (l,u)}.Nonempty:=by
  by_contra hn
  exact h (Set.not_nonempty_iff_eq_empty.mp hn ▸ countable_empty)
 obtain ⟨i,hi,hp⟩:=hne
 refine ⟨l,u,fun k=>⟨(hp.1 k).1,(hp.1 k).2.1,(hp.1 k).2.2.1⟩,hp.2,?_⟩
 intro hc
 apply h
 apply hc.mono
 intro i hi
 exact ⟨hi.1,fun k=>(hi.2.1 k).2.2.2⟩
end J
section J
open Metric
open scoped ENNReal
variable {X I:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
 [LinearOrder I] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
set_option maxHeartbeats 480000 in
lemma axM :
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let pN:Prop:=
  ∀ (A B:Set ℂ),IsCompact A->IsConnected A →
   IsCompact B->IsConnected B →
   A⊆closedBall 0 1->B⊆closedBall 0 1 →
   ∀ θ:Fin 4->UnitAddCircle,StrictMono (cP∘θ) →
    eR (θ 0)∈A->eR (θ 2)∈A →
    eR (θ 1)∈B->eR (θ 3)∈B →
    (A∩B).Nonempty
 let DB {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X))
   (V:Set X) (hV:IsOpen V) (χ:X->UnitAddCircle) (hχ:Measurable χ):ProbabilityMeasure UnitAddCircle:=
  (rZ μ V hV).map hχ.aemeasurable
 ∀ (dT:pN) (S:Set I) (V:Set X) (hV:IsOpen V) (f:X->ℂ) (hf:ContinuousOn f (closure V)) (GD:InjOn f (closure V)) (CO:MapsTo f (closure V) (Metric.closedBall 0 1)) (χ:X->UnitAddCircle) (HU:Measurable χ) (hχ: ∀ x∈frontier V,f x=eR (χ x)) (Ω:I->Type) [∀ i,MeasurableSpace (Ω i)] (μ: ∀ i,ProbabilityMeasure (Ω i)) (a: ∀ i,Ω i->C(unitInterval,X)) (ha: ∀ i,Measurable (a i)) (p:I->X) (hp: ∀ i∈S,p i∈V) (k7: ∀ i∈S,∀ᵐ z ∂(μ i:Measure (Ω i)),a i z ⊥ ∉ V∧a i z ⊤ = p i) (vv: ∀ i∈S,
   NullSingletonClass (DB ((μ i).map (ha i).aemeasurable) V hV χ HU:Measure UnitAddCircle)) (bh: ∀ i∈S,∀ j∈S,i<j →
   4*((μ i:Measure (Ω i)).prod (μ j:Measure (Ω j)))
    {z | ∃ x∈V,x∈range (a i z.1)∧x∈range (a j z.2)} <
     (1/10:ℝ≥0∞) ^ 4),S.Countable:=by
 intro rZ cP eR pN DB dT S V hV f hf GD CO χ HU hχ Ω _ μ a ha p hp k7 vv bh
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let pC (l u:ℚ):Set UnitAddCircle:=
  cP ⁻¹' Ioo (l:ℝ) (u:ℝ)
 have Xd: ∀ (l u:ℚ),MeasurableSet (pC l u):=@Xd
 have aA8: ∀ {I:Type} (S:Set I) (hS: ¬ S.Countable) (μ:I->ProbabilityMeasure UnitAddCircle) (hμ: ∀ i∈S,NullSingletonClass (μ i:Measure UnitAddCircle)),∃ l u:Fin 4->ℚ,(∀ k,0<l k∧l k<u k∧u k<1)∧(∀ k j,k<j->u k<l j) ∧ ¬ {i | i∈S ∧ ∀ k,(1/10:ℝ≥0∞)<(μ i:Measure UnitAddCircle) (pC (l k) (u k))}.Countable:=@aA8
 have a1m (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V) (χ:X->UnitAddCircle) (hχ:Measurable χ) (l u:ℚ):(DB μ V hV χ hχ:Measure UnitAddCircle) (pC l u)=(μ:Measure C(unitInterval,X)) {γ | χ (γ (ct γ V))∈pC l u}:=a1m (μ:=μ) (V:=V) (hV:=hV) (χ:=χ) (hχ:=hχ) (l:=l) (u:=u)
 by_contra hS
 obtain ⟨l,u,_,rP,UZ⟩:=aA8 S hS
  (fun i=>DB ((μ i).map (ha i).aemeasurable) V hV χ HU) vv
 obtain ⟨i,hi,j,hj,hij⟩:=aDf UZ
 have hm (i:I) (hi:i∈S ∧ ∀ k,(1/10:ℝ≥0∞) <
   (DB ((μ i).map (ha i).aemeasurable) V hV χ HU:Measure UnitAddCircle)
    (pC (l k) (u k))) (k:Fin 4) :
   (1/10:ℝ≥0∞)≤(μ i:Measure (Ω i))
    {z | χ (a i z (ct (a i z) V))∈pC (l k) (u k)}:=by
  have h:=(hi.2 k).le
  rw [a1m _ V hV χ HU] at h
  have hs:MeasurableSet {γ:C(unitInterval,X) |
    χ (γ (ct γ V))∈pC (l k) (u k)}:=by
   exact (HU.comp (Iy V hV))
    (Xd _ _)
  rw [ProbabilityMeasure.map_apply' (μ i) (ha i).aemeasurable hs] at h
  exact h
 have nR:=ave dT V hV f hf GD CO χ hχ
  (μ i) (μ j) (a i) (a j) (p i) (p j) (hp i hi.1) (hp j hj.1)
  (k7 i hi.1) (k7 j hj.1) l u rP (hm i hi 0) (hm i hi 2)
  (hm j hj 1) (hm j hj 3)
 exact (not_lt_of_ge nR) (bh i hi.1 j hj.1 hij)
end J
section J
open Metric
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma axL :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ {I:Type} [LinearOrder I],
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let pN:Prop:=
  ∀ (A B:Set ℂ),IsCompact A->IsConnected A →
   IsCompact B->IsConnected B →
   A⊆closedBall 0 1->B⊆closedBall 0 1 →
   ∀ θ:Fin 4->UnitAddCircle,StrictMono (cP∘θ) →
    eR (θ 0)∈A->eR (θ 2)∈A →
    eR (θ 1)∈B->eR (θ 3)∈B →
    (A∩B).Nonempty
 ∀ (dT:pN) (S:Set I) (K:ℂ ≃ₜ ℂ) (Ω:I->Type) [∀ i,MeasurableSpace (Ω i)] (μ: ∀ i,ProbabilityMeasure (Ω i)) (a: ∀ i,Ω i->C(unitInterval,Sphere)) (ha: ∀ i,Measurable (a i)) (p:I->Sphere) (hp: ∀ i∈S,p i∈((↑):ℂ->Sphere) '' ag K) (k7: ∀ i∈S,∀ᵐ z ∂(μ i:Measure (Ω i)),
   a i z ⊥ ∉ ((↑):ℂ->Sphere) '' ag K∧a i z ⊤ = p i) (vv: ∀ i∈S,NullSingletonClass
   (rZ ((μ i).map (ha i).aemeasurable) (((↑):ℂ->Sphere) '' ag K) (OnePoint.isOpen_image_coe.mpr (b2 K)):Measure Sphere)) (bh: ∀ i∈S,∀ j∈S,i<j →
   4*((μ i:Measure (Ω i)).prod (μ j:Measure (Ω j)))
    {z | ∃ x∈((↑):ℂ->Sphere) '' ag K,
     x∈range (a i z.1)∧x∈range (a j z.2)}<(1/10:ℝ≥0∞) ^ 4),S.Countable:=by
 intro gMet gBorel gBor I _
 intro ag rZ cP eR pN dT S K Ω _ μ a ha p hp k7 vv bh
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let Jl (K:ℂ ≃ₜ ℂ) (θ:UnitAddCircle):Sphere:=
  ((K (eR θ):ℂ):Sphere)
 let V:=((↑):ℂ->Sphere) '' ag K
 have Oe: ∀ (K:ℂ ≃ₜ ℂ),range (Jl K)=frontier (((↑):ℂ->Sphere) '' ag K):=@Oe
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have hV:IsOpen V:=OnePoint.isOpen_image_coe.mpr (b2 K)
 let c:=Jl K
 let hc:=Xb K
 apply axM dT S V hV
  (n2 K) (apm K)
  (apn K) (Jm K)
  hc.invFun hc.measurable_invFun (bgd K)
  Ω μ a ha p hp k7 _ bh
 intro i hi
 have:=vv i hi
 apply a1n ((μ i).map (ha i).aemeasurable) V hV c hc
 rw [Oe]
 apply aj3 _ V hV
 change ∀ᵐ γ ∂((μ i:Measure (Ω i)).map (a i)),γ ⊥ ∉ V∧γ ⊤ ∈ V
 apply (ae_map_iff (ha i).aemeasurable
  (((continuous_eval_const ⊥).measurable hV.measurableSet).compl.inter
   ((continuous_eval_const ⊤).measurable hV.measurableSet))).mpr
 filter_upwards [k7 i hi] with z hz
 refine ⟨hz.1,?_⟩
 change (a i z) ⊤ ∈ V
 rw [hz.2]
 exact hp i hi
end J
section J
open scoped ENNReal Classical
lemma biL {A:Type} [Countable A] (a b:A->ℝ≥0∞) (p q:A) (ha:a p≤1) (hb:b q≤1) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 let o0 {A:Type} (p q:A) (a:A->ℝ≥0∞):A->ℝ≥0∞:=
  fun x=> if x=p∨x=q then 0 else a x
 (∑' x,a x*b x)≤b p+a q +
   a8 (o0 p q a)*a8 (o0 p q b):=by
 intro a8 o0
 have aO (x:A):a x*b x ≤
   (if x=p then b p else 0)+(if x=q then a q else 0) +
    o0 p q a x*o0 p q b x:=by
  by_cases hxp:x=p
  ·subst x
   have h:a p*b p≤b p:=by simpa using mul_le_mul' ha (le_refl (b p))
   simpa only [o0,true_or,ite_true,zero_mul,add_zero] using
    h.trans (le_add_right le_rfl)
  ·by_cases hxq:x=q
   ·subst x
    have h:a q*b q≤a q:=by simpa using mul_le_mul' (le_refl (a q)) hb
    simpa [o0,hxp] using h
   ·simp [o0,hxp,hxq]
 calc
  (∑' x,a x*b x) ≤ ∑' x,((if x=p then b p else 0)+(if x=q then a q else 0) +
    o0 p q a x*o0 p q b x):=ENNReal.tsum_le_tsum aO
  _=b p+a q + ∑' x,o0 p q a x*o0 p q b x:=by
   rw [ENNReal.tsum_add,ENNReal.tsum_add]
   simp
  _≤_:=add_le_add le_rfl (ZC _ _)
lemma biM {A:Type} [Countable A] (a b:A->ℝ≥0∞) (p q:A) (ha:a p≤1) (hb:b q≤1) {δ:ℝ≥0∞} (hab:b p≤δ) (hba:a q≤δ) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 let o0 {A:Type} (p q:A) (a:A->ℝ≥0∞):A->ℝ≥0∞:=
  fun x=> if x=p∨x=q then 0 else a x
 ∀ (rI:a8 (o0 p q a)≤δ) (rJ:a8 (o0 p q b)≤δ),(∑' x,a x*b x)≤2*δ+δ ^ 2:=by
 intro a8 o0 rI rJ
 apply (biL a b p q ha hb).trans
 calc
  _≤δ+δ+δ*δ:=add_le_add (add_le_add hab hba) (mul_le_mul' rI rJ)
  _=2*δ+δ ^ 2:=by rw [← two_mul,pow_two]
lemma acJ {S:Type} (m:S->ℝ≥0∞) (x:S) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 m x≤a8 m:=by
 intro a8
 have h:=B8 m (fun _:Unit=>x)
  (fun _ _ _=>Subsingleton.elim _ _)
 simpa [a8,Function.comp_def,tsum_fintype,
  ← ENNReal.rpow_natCast_mul] using h
lemma bbs {S:Type} [Countable S] (a b:S->ℝ≥0∞) (U:Set S) (p q:S) (hp:p∈U) (hq:q∈U) (hpq:p≠q) (ha:a p≤1) (hb:b q≤1) {δ:ℝ≥0∞} :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 let ql {S:Type} (m:S->ℝ≥0∞) (U:Set S) (p:S):S->ℝ≥0∞:=
  fun s=> if s∈U∧s≠p then m s else 0
 ∀ (rI:a8 (ql a U p)≤δ) (rJ:a8 (ql b U q)≤δ),(∑' x,(if x∈U then a x else 0)*(if x∈U then b x else 0)) ≤
   2*δ+δ ^ 2:=by
 intro a8 ql rI rJ
 let o0 {A:Type} (p q:A) (a:A->ℝ≥0∞):A->ℝ≥0∞:=
  fun x=> if x=p∨x=q then 0 else a x
 apply biM
  (fun x=> if x∈U then a x else 0) (fun x=> if x∈U then b x else 0) p q
 ·simpa [hp] using ha
 ·simpa [hq] using hb
 ·have h:=(acJ (ql b U q) p).trans rJ
  simpa [ql,hp,hpq] using h
 ·have h:=(acJ (ql a U p) q).trans rI
  simpa [ql,hq,hpq.symm] using h
 ·apply (Ff (b:=ql a U p) ?_).trans rI
  intro x
  by_cases hx:x∈U <;> by_cases hxp:x=p <;> by_cases hxq:x=q <;>
   simp [o0,ql,hx,hxp,hxq]
 ·apply (Ff (b:=ql b U q) ?_).trans rJ
  intro x
  by_cases hx:x∈U <;> by_cases hxp:x=p <;> by_cases hxq:x=q <;>
   simp [o0,ql,hx,hxp,hxq]
end J
section J
open scoped ENNReal
lemma Xn
  {A B X Y:Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y]
  (μ:A->Measure X) (ν:B->Measure Y)
  [∀ a,IsFiniteMeasure (μ a)] [∀ b,IsFiniteMeasure (ν b)]
  (hμ:Measurable μ) (hν:Measurable ν) :
  Measurable (fun p:A × B=>(μ p.1).prod (ν p.2)):=by
 let mf:A->FiniteMeasure X:=fun a=>⟨μ a,inferInstance⟩
 let nf:B->FiniteMeasure Y:=fun b=>⟨ν b,inferInstance⟩
 have hm:Measurable mf:=hμ.subtype_mk
 have hn:Measurable nf:=hν.subtype_mk
 exact FiniteMeasure.measurable_fun_prod.comp
  ((hm.comp measurable_fst).prodMk (hn.comp measurable_snd))
lemma bbi
  {A B X Y:Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y]
  (P:Measure A) (Q:Measure B) [SFinite P] [SFinite Q]
  (μ:A->Measure X) (ν:B->Measure Y)
  [∀ a,IsFiniteMeasure (μ a)] [∀ b,IsFiniteMeasure (ν b)]
  [SigmaFinite (P.bind μ)] [SigmaFinite (Q.bind ν)]
  (hμ:Measurable μ) (hν:Measurable ν) :
  (P.bind μ).prod (Q.bind ν) =
   (P.prod Q).bind (fun p=>(μ p.1).prod (ν p.2)):=by
 apply Measure.prod_eq
 intro s t hs ht
 rw [Measure.bind_apply (hs.prod ht)
  (Xn μ ν hμ hν).aemeasurable]
 simp_rw [Measure.prod_prod]
 rw [lintegral_prod_mul
  (show Measurable (fun a=>μ a s) from (Measure.measurable_coe hs).comp hμ).aemeasurable
  (show Measurable (fun b=>ν b t) from (Measure.measurable_coe ht).comp hν).aemeasurable,
  Measure.bind_apply hs hμ.aemeasurable,Measure.bind_apply ht hν.aemeasurable]
end J
section J
open scoped ENNReal
variable {X:Type} [MeasurableSpace X]
set_option maxHeartbeats 480000 in
lemma a7m (σ:Measure X) [SFinite σ]
  (K:X × X->ℝ≥0∞) (hK:Measurable K)
  (g h:X->ℝ≥0∞) (hg:Measurable g) (hh:Measurable h)
  {C E:ℝ≥0∞}
  (aSK: ∀ x,(∫⁻ y,K (x,y) ∂σ)≤C)
  (aNm: ∀ y,(∫⁻ x,K (x,y) ∂σ)≤C)
  (hgE:(∫⁻ x,g x ^ 2 ∂σ)≤E)
  (hhE:(∫⁻ x,h x ^ 2 ∂σ)≤E) :
  (∫⁻ p,K p*(g p.1*h p.2) ∂σ.prod σ)≤C*E:=by
 let ν:=(σ.prod σ).withDensity K
 have hgg:Measurable (fun p:X × X=>g p.1 ^ 2):=
  (hg.comp measurable_fst).pow_const 2
 have hhh:Measurable (fun p:X × X=>h p.2 ^ 2):=
  (hh.comp measurable_snd).pow_const 2
 have hG:(∫⁻ p,g p.1 ^ 2 ∂ν)≤C*E:=by
  rw [show ν=(σ.prod σ).withDensity K from rfl,
   lintegral_withDensity_eq_lintegral_mul _ hK hgg,
   lintegral_prod _ (hK.mul hgg).aemeasurable]
  calc
   _ = ∫⁻ x,(∫⁻ y,K (x,y) ∂σ)*g x ^ 2 ∂σ:=by
    apply lintegral_congr
    intro x
    simpa only [Pi.mul_apply,Function.comp_def,id_eq] using
     (lintegral_mul_const (μ:=σ) (g x ^ 2)
      (hK.comp (measurable_const.prodMk measurable_id)))
   _ ≤ ∫⁻ x,C*g x ^ 2 ∂σ:=
    lintegral_mono fun x=> mul_le_mul' (aSK x) le_rfl
   _=C * ∫⁻ x,g x ^ 2 ∂σ:=lintegral_const_mul _ (hg.pow_const 2)
   _≤C*E:=mul_le_mul' le_rfl hgE
 have hH:(∫⁻ p,h p.2 ^ 2 ∂ν)≤C*E:=by
  rw [show ν=(σ.prod σ).withDensity K from rfl,
   lintegral_withDensity_eq_lintegral_mul _ hK hhh,
   lintegral_prod_symm _ (hK.mul hhh).aemeasurable]
  calc
   _ = ∫⁻ y,(∫⁻ x,K (x,y) ∂σ)*h y ^ 2 ∂σ:=by
    apply lintegral_congr
    intro y
    simpa only [Pi.mul_apply,Function.comp_def,id_eq] using
     (lintegral_mul_const (μ:=σ) (h y ^ 2)
      (hK.comp (measurable_id.prodMk measurable_const)))
   _ ≤ ∫⁻ y,C*h y ^ 2 ∂σ:=
    lintegral_mono fun y=> mul_le_mul' (aNm y) le_rfl
   _=C * ∫⁻ y,h y ^ 2 ∂σ:=lintegral_const_mul _ (hh.pow_const 2)
   _≤C*E:=mul_le_mul' le_rfl hhE
 have vA:(2:ℝ).HolderConjugate 2:=
  Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
 have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν vA
  (hg.comp measurable_fst).aemeasurable (hh.comp measurable_snd).aemeasurable
 have aJz:(∫⁻ p,g p.1*h p.2 ∂ν) ≤
   (∫⁻ p,g p.1 ^ 2 ∂ν) ^ (1/2:ℝ) *
   (∫⁻ p,h p.2 ^ 2 ∂ν) ^ (1/2:ℝ):=by
  simpa only [Pi.mul_apply,Function.comp_def,ENNReal.rpow_two] using hCS
 have hid:(∫⁻ p,g p.1*h p.2 ∂ν) =
   ∫⁻ p,K p*(g p.1*h p.2) ∂σ.prod σ:=
  lintegral_withDensity_eq_lintegral_mul _ hK
   (show Measurable (fun p:X × X=>g p.1*h p.2) from
    (hg.comp measurable_fst).mul (hh.comp measurable_snd))
 rw [← hid]
 apply aJz.trans
 calc
  _≤(C*E) ^ (1/2:ℝ)*(C*E) ^ (1/2:ℝ):=
   mul_le_mul' (ENNReal.rpow_le_rpow hG (by norm_num))
    (ENNReal.rpow_le_rpow hH (by norm_num))
  _=C*E:=by rw [← sq,← ENNReal.rpow_two,← ENNReal.rpow_mul];norm_num
end J
section J
open Metric
open scoped ENNReal NNReal
variable {X:Type} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
 [SecondCountableTopology X]
lemma Nr (A:Set X) (hA:MeasurableSet A) (a:ℝ≥0) :
 let ob {X:Type} [PseudoMetricSpace X] [MeasurableSpace X] (A:Set X) (a:ℝ≥0):X × X->ℝ≥0∞:=
  {p | p.1∈A∧p.2∈A∧dist p.1 p.2<2*a}.indicator
   (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2)
 Measurable (ob A a):=by
 intro ob
 apply measurable_const.indicator
 exact (hA.preimage measurable_fst).inter
  ((hA.preimage measurable_snd).inter (measurableSet_lt measurable_dist measurable_const))
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma asB (A:Set X) (a:ℝ≥0) (x y:X) :
 let ob {X:Type} [PseudoMetricSpace X] (A:Set X) (a:ℝ≥0):X × X->ℝ≥0∞:=
  {p | p.1∈A∧p.2∈A∧dist p.1 p.2<2*a}.indicator
   (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2)
 ob A a (x,y)=ob A a (y,x):=by
 intro ob
 classical
 simp only [ob,Set.indicator,mem_ofPred_eq,dist_comm y x]
 congr 1
 exact propext and_left_comm
omit [SecondCountableTopology X] in
lemma aax (σ:Measure X) (A:Set X) (hA:MeasurableSet A) {a:ℝ≥0} (ha:a≠0) {C:ℝ≥0∞} (bV: ∀ x∈A,σ (ball x (2*a))≤C*(a:ℝ≥0∞) ^ 2) (x:X) :
 let ob {X:Type} [PseudoMetricSpace X] [MeasurableSpace X] (A:Set X) (a:ℝ≥0):X × X->ℝ≥0∞:=
  {p | p.1∈A∧p.2∈A∧dist p.1 p.2<2*a}.indicator
   (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2)
 (∫⁻ y,ob A a (x,y) ∂σ)≤C:=by
 intro ob
 classical
 by_cases hx:x∈A
 ·have hid:(fun y=>ob A a (x,y)) =
    (A∩ball x (2*a)).indicator (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2):=by
   funext y
   simp only [ob,Set.indicator_apply,mem_ofPred_eq,
    mem_inter_iff,mem_ball,hx,true_and,dist_comm]
  rw [hid,lintegral_indicator_const (hA.inter measurableSet_ball)]
  calc
   _≤(a:ℝ≥0∞)⁻¹ ^ 2*(C*(a:ℝ≥0∞) ^ 2):=
    mul_le_mul' le_rfl ((measure_mono inter_subset_right).trans (bV x hx))
   _=C:=by
    have ha0:(a:ℝ≥0∞)≠0:=by exact_mod_cast ha
    rw [mul_left_comm,← mul_pow,ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top]
    simp
 ·have hz:(fun y=>ob A a (x,y))=0:=by
   funext y
   simp [ob,hx]
  rw [hz]
  change (∫⁻ _:X,(0:ℝ≥0∞) ∂σ)≤C
  simp
lemma a2U (σ:Measure X) [SFinite σ] (A:Set X) (hA:MeasurableSet A) {a:ℝ≥0} (ha:a≠0) (g h:X->ℝ≥0∞) (hg:Measurable g) (hh:Measurable h) {C E:ℝ≥0∞} (bV: ∀ x∈A,σ (ball x (2*a))≤C*(a:ℝ≥0∞) ^ 2) (hgE:(∫⁻ x in A,g x ^ 2 ∂σ)≤E) (hhE:(∫⁻ x in A,h x ^ 2 ∂σ)≤E) :
 let ob {X:Type} [PseudoMetricSpace X] [MeasurableSpace X] (A:Set X) (a:ℝ≥0):X × X->ℝ≥0∞:=
  {p | p.1∈A∧p.2∈A∧dist p.1 p.2<2*a}.indicator
   (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2)
 (∫⁻ p,ob A a p*(g p.1*h p.2) ∂σ.prod σ)≤C*E:=by
 intro ob
 have asB (A:Set X) (a:ℝ≥0) (x y:X):ob A a (x,y)=ob A a (y,x):=asB (A:=A) (a:=a) (x:=x) (y:=y)
 have vI (f:X->ℝ≥0∞) :
   (fun x=>(A.indicator f x) ^ 2)=A.indicator (fun x=>f x ^ 2):=by
  funext x
  by_cases hx:x∈A <;> simp [hx]
 have hb:=a7m σ (ob A a)
  (Nr A hA a) (A.indicator g) (A.indicator h)
  (hg.indicator hA) (hh.indicator hA) (C:=C) (E:=E)
  (aax σ A hA ha bV)
  (fun y=>by simpa only [asB A a] using aax σ A hA ha bV y)
  (by rw [vI,lintegral_indicator hA];exact hgE)
  (by rw [vI,lintegral_indicator hA];exact hhE)
 convert (postTransparency:=.instances) hb using 1
 apply lintegral_congr
 intro p
 by_cases hpa:p.1∈A <;> by_cases hpb:p.2∈A <;>
  simp [ob,Set.indicator,hpa,hpb]
end J
section J
open Metric
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma a66 {Y:Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (μ ν:Measure Y) [SFinite ν] (A:Set Y) (p:Y) {a:ℝ≥0} (ha:a≠0) (bV:ball p a⊆A) (hμ:(a:ℝ≥0∞)≤μ (ball p a)) (hν:(a:ℝ≥0∞)≤ν (ball p a)) :
 let ob {X:Type} [PseudoMetricSpace X] [MeasurableSpace X] (A:Set X) (a:ℝ≥0):X × X->ℝ≥0∞:=
  {p | p.1∈A∧p.2∈A∧dist p.1 p.2<2*a}.indicator
   (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2)
 1 ≤ ∫⁻ z,ob A a z ∂μ.prod ν:=by
 intro ob
 let B:Set Y:=ball p a
 have aq:B ×ˢ B⊆{z:Y × Y | z.1∈A∧z.2∈A∧dist z.1 z.2<2*a}:=by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨bV hx,bV hy,?_⟩
  exact (dist_triangle x p y).trans_lt (by
   have hx':dist x p<a:=hx
   have hy':dist p y<a:=by
    rw [dist_comm]
    exact hy
   linarith)
 have nR:(B ×ˢ B).indicator (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2)≤ob A a:=
  indicator_le_indicator_of_subset aq (fun _=>bot_le)
 have ha0:(a:ℝ≥0∞)≠0:=by exact_mod_cast ha
 calc
  1=(a:ℝ≥0∞)⁻¹ ^ 2*((a:ℝ≥0∞)*(a:ℝ≥0∞)):=by
   rw [← pow_two,← mul_pow,ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top,one_pow]
  _≤(a:ℝ≥0∞)⁻¹ ^ 2*(μ B*ν B):=
   mul_le_mul' le_rfl (mul_le_mul' hμ hν)
  _ = ∫⁻ z,(B ×ˢ B).indicator (fun _=>(a:ℝ≥0∞)⁻¹ ^ 2) z ∂μ.prod ν:=by
   rw [lintegral_indicator_const (measurableSet_ball.prod measurableSet_ball),
    Measure.prod_prod]
  _≤_:=lintegral_mono nR
end J
section J
open scoped ENNReal
lemma a5m
  {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) (E:Set Ω)
  (I:ℕ->Ω->ℝ≥0∞) (hI: ∀ n,Measurable (I n)) {B:ℝ≥0∞}
  (gH: ∀ p∈E,∀ᶠ n in atTop,1≤I n p)
  (oA: ∀ᶠ n in atTop,(∫⁻ p,I n p ∂μ)≤B):μ E≤B:=by
 apply (meas_le_lintegral₀ (Measurable.liminf hI).aemeasurable
  (fun p hp=>le_liminf_of_le (by isBoundedDefault) (gH p hp))).trans
 apply (lintegral_liminf_le hI).trans
 exact le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) oA)
end J
section J
open TopologicalSpace
set_option maxHeartbeats 480000 in
lemma aBW {X C:Type} [TopologicalSpace X]
  [SecondCountableTopology X] (S:Set X) (U:C->Set X)
  (hU: ∀ c,IsOpen (U c))
  (cd: ∀ x∈S,∀ V:Set X,IsOpen V->x∈V →
   ∃ c,x∈U c∧U c⊆V) :
  ∃ D:Set C,D.Countable ∧ ∀ x∈S,∀ V:Set X,
   IsOpen V->x∈V -> ∃ c∈D,x∈U c∧U c⊆V:=by
 classical
 obtain ⟨B,hB⟩:=exists_seq_basis X
 have ay (n:ℕ): ∃ D:Set C,D.Countable ∧
   (∀ c∈D,U c⊆B n)∧S∩B n ⊆ ⋃ c∈D,U c:=by
  let T:={c:C | U c⊆B n}
  have hc:S∩B n ⊆ ⋃ c:T,U c.val:=by
   rintro x ⟨hxS,hxB⟩
   obtain ⟨c,hxc,hc⟩:=cd x hxS (B n)
    (hB.isOpen (mem_range_self n)) hxB
   exact mem_iUnion.mpr ⟨⟨c,hc⟩,hxc⟩
  obtain ⟨D,hD,eE⟩:=(HereditarilyLindelofSpace.isLindelof (S∩B n)).elim_countable_subcover
   (fun c:T=>U c.val) (fun c=>hU c.val) hc
  refine ⟨Subtype.val '' D,hD.image _,?_,?_⟩
  ·rintro c ⟨d,hd,rfl⟩
   exact d.property
  ·intro x hx
   obtain ⟨c,hcD,hxc⟩:=mem_iUnion₂.mp (eE hx)
   exact mem_iUnion₂.mpr ⟨c.val,mem_image_of_mem _ hcD,hxc⟩
 choose D hD hDB eE using ay
 refine ⟨⋃ n,D n,countable_iUnion hD,?_⟩
 intro x hxS V hV hxV
 obtain ⟨W,hWB,hxW,hWV⟩:=hB.exists_subset_of_mem_open hxV hV
 obtain ⟨n,rfl⟩:=hWB
 obtain ⟨c,hcD,hxc⟩:=mem_iUnion₂.mp (eE n ⟨hxS,hxW⟩)
 exact ⟨c,mem_iUnion.mpr ⟨n,hcD⟩,hxc,(hDB n c hcD).trans hWV⟩
end J
section J
open scoped ENNReal Classical
lemma bbt {X:Type} (m:X->ℝ≥0∞) (D U B:Set X) (p:X) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (fun x: ↥(D∩(U∩B))=> if x.val≠p then m x.val else 0) ≤
   a8 (fun x:B=> if x.val∈U∧x.val≠p then m x.val else 0):=by
 intro a8
 let f: ↥(D∩(U∩B))->B:=fun x=>⟨x.val,x.property.2.2⟩
 have hf:Injective f:=fun _ _ h =>
  Subtype.ext (congrArg (fun z:B=>z.val) h)
 have he:(fun x: ↥(D∩(U∩B))=> if x.val≠p then m x.val else 0) =
   (fun x:B=> if x.val∈U∧x.val≠p then m x.val else 0)∘f:=by
  funext x
  simp only [Function.comp_def,f,x.property.2.1,true_and]
 rw [he]
 exact B8 _ f hf
set_option maxHeartbeats 480000 in
lemma aD5 {X A:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (x:A->X) (m:A->ℝ≥0∞) (hm:(∑' a,m a ^ 2) < ∞) (p:X) {δ:ℝ≥0∞} (hδ:0<δ) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 ∃ O:Set X,IsOpen O∧p∈O ∧
   a8 (fun a=> if x a∈O∧x a≠p then m a else 0)<δ:=by
 intro a8
 let w:A->ℝ≥0∞:=fun a=> if x a≠p then m a ^ 2 else 0
 let ν:Measure X:=Measure.sum fun a=>w a • Measure.dirac (x a)
 have bj:ν univ < ∞:=by
  dsimp only [ν]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
   mem_univ,indicator_of_mem,Pi.one_apply,smul_eq_mul,mul_one]
  exact (ENNReal.tsum_le_tsum (fun a=>by dsimp only [w];split_ifs <;> simp)).trans_lt hm
 let:IsFiniteMeasure ν:=⟨bj⟩
 have hzero:ν {p}=0:=by
  dsimp only [ν]
  rw [Measure.sum_apply _ (measurableSet_singleton p)]
  have hz (a:A):(w a • Measure.dirac (x a)) {p}=0:=by
   by_cases h:x a=p <;> simp [w,h]
  simp only [hz,tsum_zero]
 obtain ⟨O,hpO,hO,ik⟩:=({p}:Set X).exists_isOpen_lt_of_lt (μ:=ν)
  (δ ^ 2) (hzero ▸ ENNReal.pow_pos hδ 2)
 have he:ν O = ∑' a,(if x a∈O∧x a≠p then m a else 0) ^ 2:=by
  dsimp only [ν]
  rw [Measure.sum_apply _ hO.measurableSet]
  apply tsum_congr
  intro a
  by_cases ho:x a∈O <;> by_cases hp:x a=p <;> simp [w,ho,hp]
 refine ⟨O,hO,hpO (mem_singleton p),?_⟩
 have nS:=ENNReal.rpow_lt_rpow ik (by norm_num:(0:ℝ)<1/2)
 rw [he] at nS
 have hpow:(δ ^ 2) ^ (1/2:ℝ)=δ:=by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num
 simpa only [a8,Function.comp_def,hpow] using nS
end J
section J
open Metric
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma bgp :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (z:ℂ),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∃ V:Set Sphere,IsOpen V∧(z:Sphere)∈V ∧
   ∃ R:ℝ,0<R ∧ ∃ K:ℝ≥0∞,K ≠ ∞ ∧
    ∀ w:ℂ,(w:Sphere)∈V -> ∀ r:ℝ≥0,(r:ℝ)<R →
     aR (ball (w:Sphere) r)≤K*(r:ℝ≥0∞) ^ 2:=by
 intro gMet gBorel gBor z
 intro jF aR
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 have OI: ∀ (z:ℂ),jF z≤4:=@OI
 obtain ⟨L,W,hW,hL⟩:=ae7 z
 have hc:Continuous (fun p:Sphere=>(ez p:cM)):=
  continuous_subtype_val.comp ez.continuous
 obtain ⟨R,hR,hRW⟩:=Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hW)
 let K:ℝ≥0∞:=4*(↑(L+1):ℝ≥0∞) ^ 2*NNReal.pi
 refine ⟨ball (z:Sphere) (R/2),isOpen_ball,mem_ball_self (by positivity),
  R/2,by positivity,K,by dsimp [K];finiteness,?_⟩
 intro w hw r hr
 have hwW:(ez (w:Sphere):cM)∈W:=
  hRW (ball_subset_ball (by linarith:R/2≤R) hw)
 let A:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' ball (w:Sphere) r
 have hAB:A⊆closedBall w ((L+1:ℝ≥0)*r):=by
  intro u hu
  have huR:(u:Sphere)∈ball (z:Sphere) R:=by
   exact (dist_triangle (u:Sphere) (w:Sphere) (z:Sphere)).trans_lt
    (by
      have h1:dist (u:Sphere) (w:Sphere)<r:=hu
      have h2:dist (w:Sphere) (z:Sphere)<R/2:=hw
      linarith)
  have hb:=hL u w (hRW huR) hwW
  have hd:dist (u:Sphere) (w:Sphere)<r:=hu
  change dist u w≤(L+1:ℝ≥0)*r
  calc
   dist u w≤L*dist (u:Sphere) (w:Sphere):=hb
   _≤L*r:=mul_le_mul_of_nonneg_left hd.le L.coe_nonneg
   _≤(L+1:ℝ≥0)*r:=
    mul_le_mul_of_nonneg_right (by simp) r.coe_nonneg
 unfold aR;rw [Measure.map_apply OnePoint.continuous_coe.measurable measurableSet_ball,
  withDensity_apply _ (OnePoint.continuous_coe.measurable measurableSet_ball)]
 calc
  _ ≤ ∫⁻ _ in A,(4:ℝ≥0∞):=by
   apply lintegral_mono
   intro u
   exact (ENNReal.ofReal_le_ofReal (OI u)).trans_eq (by norm_num)
  _=4*volume A:=by simp
  _≤4*volume (closedBall w ((L+1:ℝ≥0)*r)):=
   mul_le_mul' le_rfl (measure_mono hAB)
  _=K*(r:ℝ≥0∞) ^ 2:=by
   rw [Complex.volume_closedBall]
   rw [show ENNReal.ofReal ((L+1:ℝ≥0)*r) =
    (↑(L+1):ℝ≥0∞) * ↑r from by
     rw [← NNReal.coe_mul,ENNReal.ofReal_coe_nnreal,ENNReal.coe_mul],mul_pow]
   dsimp [K]
   ring
lemma bgq :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ {T:Set ℂ} (hT:IsCompact T),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∃ R:ℝ,0<R ∧ ∃ K:ℝ≥0∞,K ≠ ∞ ∧
   ∀ z∈T,∀ r:ℝ≥0,(r:ℝ)<R →
    aR (ball (z:Sphere) r)≤K*(r:ℝ≥0∞) ^ 2:=by
 intro gMet gBorel gBor T hT
 intro jF aR
 classical
 choose V hVo hVm R hRp K hK hbound using bgp
 obtain ⟨s,hs⟩:=hT.elim_finite_subcover
  (fun z:ℂ=>((↑):ℂ->Sphere) ⁻¹' V z)
  (fun z=>(hVo z).preimage OnePoint.continuous_coe)
  (fun z _=> mem_iUnion.mpr ⟨z,hVm z⟩)
 have lv: ∃ r:ℝ,0<r ∧ ∀ z∈s,r≤R z:=by
  clear hs
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,zero_lt_one,by simp⟩
  | @insert z s hz ih =>
   obtain ⟨r,hr,hrR⟩:=ih
   refine ⟨min r (R z),lt_min hr (hRp z),?_⟩
   intro w hw
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·exact min_le_right _ _
   ·exact (min_le_left _ _).trans (hrR w hw)
 obtain ⟨r,hr,hrR⟩:=lv
 refine ⟨r,hr,∑ z∈s,K z,ENNReal.sum_ne_top.mpr (fun z _=>hK z),?_⟩
 intro z hz a ha
 obtain ⟨w,hw,hzw⟩:=mem_iUnion₂.mp (hs hz)
 exact (hbound w z hzw a (ha.trans_le (hrR w hw))).trans
  (mul_le_mul' (Finset.single_le_sum (fun _ _=>zero_le) hw) le_rfl)
lemma bgo :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (A:Set Sphere) (aL:OnePoint.infty∉closure A),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∃ R:ℝ,0<R ∧ ∃ K:ℝ≥0∞,K ≠ ∞ ∧
   ∀ p∈A,∀ r:ℝ≥0,(r:ℝ)<R →
    aR (ball p r)≤K*(r:ℝ≥0∞) ^ 2:=by
 intro gMet gBorel gBor A aL
 intro jF aR
 have hT:IsCompact (((↑):ℂ->Sphere) ⁻¹' closure A):=
  oG isClosed_closure aL
 obtain ⟨R,hR,K,hK,hb⟩:=bgq hT
 refine ⟨R,hR,K,hK,?_⟩
 intro p hp
 cases p using OnePoint.rec with
 | infty=>exact (aL (subset_closure hp)).elim
 | coe z=>exact hb z (subset_closure hp)
lemma bgr :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (A:Set Sphere) (aL:OnePoint.infty∉closure A) (a:ℕ->ℝ≥0) (hat:Tendsto (fun n=>(a n:ℝ)) atTop (𝓝 0)),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∃ C:ℝ≥0∞,C ≠ ∞ ∧ ∀ᶠ n in atTop,∀ p∈A,
   aR (ball p (2*a n))≤C*(a n:ℝ≥0∞) ^ 2:=by
 intro gMet gBorel gBor A aL a hat
 intro jF aR
 obtain ⟨R,hR,K,hK,hb⟩:=bgo A aL
 refine ⟨4*K,by finiteness,?_⟩
 filter_upwards [hat.eventually (gt_mem_nhds (half_pos hR))] with n hn
 intro p hp
 have h2:((2*a n:ℝ≥0):ℝ)<R:=by
  simp only [NNReal.coe_mul,NNReal.coe_ofNat]
  linarith
 calc
  aR (ball p (2*a n))≤K*((2*a n:ℝ≥0):ℝ≥0∞) ^ 2:=
   hb p hp (2*a n) h2
  _=(4*K)*(a n:ℝ≥0∞) ^ 2:=by
   rw [ENNReal.coe_mul,ENNReal.coe_ofNat,mul_pow]
   ring
end J
lemma ayn {D:Set Sphere}
  (hD:IsTotallyDisconnected D):Dense Dᶜ:=by
 apply dense_iff_inter_open.mpr
 intro W hW hne
 by_contra h
 have hWD:W⊆D:=by
  intro x hx
  by_contra hxD
  exact h ⟨x,hx,hxD⟩
 have hd:Dense (range ((↑):ℂ->Sphere)):=OnePoint.denseRange_coe
 obtain ⟨p,⟨z,rfl⟩,hp⟩:=hd.exists_mem_open hW hne
 obtain ⟨r,hr,bV⟩:=Metric.isOpen_iff.mp (hW.preimage OnePoint.continuous_coe) z hp
 have aq:=hD (((↑):ℂ->Sphere) '' Metric.ball z r)
  (by rintro _ ⟨w,hw,rfl⟩;exact hWD (bV hw))
  (((convex_ball z r).isPreconnected).image _ OnePoint.continuous_coe.continuousOn)
 have hs:(Metric.ball z r).Subsingleton:=by
  intro x hx y hy
  exact OnePoint.coe_injective (aq ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)
 have heq:Metric.ball z r={z}:=
  Set.Subset.antisymm (fun w hw=>hs hw (Metric.mem_ball_self hr))
   (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
 exact not_isOpen_singleton z (heq ▸ Metric.isOpen_ball)
section J
open Metric
set_option maxHeartbeats 480000 in
lemma a6q
  {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} {c:ℂ} {r:ℝ} (hr:0<r)
  (dZ:ContinuousOn f (sphere c r))
  (hF: ∀ᶠ n in atTop,DiffContOnCl ℂ (F n) (ball c r) ∧
   ∀ z∈closedBall c r,F n z≠0)
  (br:TendstoUniformlyOn F f atTop (sphere c r))
  (o8:Tendsto (fun n=>F n c) atTop (𝓝 (f c)))
  (aV: ∀ z∈sphere c r,f z≠0):f c≠0:=by
 intro hz
 obtain ⟨a,ha,hbound⟩:=(isCompact_sphere c r).exists_forall_le' dZ.norm
  (fun z hz=>norm_pos_iff.mpr (aV z hz))
 have hu:=Metric.tendstoUniformlyOn_iff.mp br (a/2) (half_pos ha)
 have hs: ∀ᶠ n in atTop,‖F n c‖ < a/2:=by
  have ht:=o8.norm
  rw [hz,norm_zero] at ht
  exact ht.eventually (gt_mem_nhds (half_pos ha))
 obtain ⟨n,hn,hu,hs⟩:=(hF.and (hu.and hs)).exists
 have hnz:=hn.2 c (mem_closedBall_self hr.le)
 have hd:DiffContOnCl ℂ (fun z=>(F n z)⁻¹) (ball c r):=
  hn.1.inv (fun z hz=>hn.2 z (closure_ball_subset_closedBall hz))
 have ot: ‖(F n c)⁻¹‖ ≤ (a/2)⁻¹:=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (by
   intro z hz
   rw [frontier_ball c hr.ne'] at hz
   have he:=hu z hz
   have hb:=hbound z hz
   have hlo:a/2 ≤ ‖F n z‖:=by
    have hd:=norm_le_norm_add_norm_sub (F n z) (f z)
    rw [← dist_eq_norm,dist_comm (F n z)] at hd
    linarith
   rw [norm_inv]
   exact (inv_le_inv₀ (norm_pos_iff.mpr (hn.2 z (sphere_subset_closedBall hz)))
    (half_pos ha)).mpr hlo)
   (subset_closure (mem_ball_self hr))
 rw [norm_inv] at ot
 have hlo:=(inv_le_inv₀ (norm_pos_iff.mpr hnz) (half_pos ha)).mp ot
 exact (not_lt_of_ge hlo) hs
lemma ahT :
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 oW:=by
 intro oW
 intro D F f hD a1 hF br
 have hd:DifferentiableOn ℂ f D:=br.differentiableOn (hF.mono (fun _ h=>h.1)) hD
 have ha:=hd.analyticOnNhd hD
 by_cases ah3: ∀ z∈D,f z=0
 ·exact Or.inl ah3
 right
 intro c hc hz
 have hn: ∀ᶠ z in 𝓝[≠] c,f z≠0:=by
  rcases (ha c hc).eventually_eq_zero_or_eventually_ne_zero with he | hn
  ·exact (ah3 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero a1.isPreconnected hc he)).elim
  ·exact hn
 obtain ⟨ε,hε,aWD⟩:=Metric.mem_nhdsWithin_iff.mp hn
 obtain ⟨δ,hδ,aWu⟩:=Metric.isOpen_iff.mp hD c hc
 let r:=min ε δ/2
 have hr:0<r:=half_pos (lt_min hε hδ)
 have aSP:r<ε:=by dsimp [r];have:=min_le_left ε δ;linarith
 have q7:r<δ:=by dsimp [r];have:=min_le_right ε δ;linarith
 have hbD:closedBall c r⊆D:=fun z hz=>aWu (closedBall_subset_ball q7 hz)
 have hnz: ∀ z∈sphere c r,f z≠0:=by
  intro z hz
  apply aWD
  refine ⟨closedBall_subset_ball aSP (sphere_subset_closedBall hz),?_⟩
  change z≠c
  intro he
  have hh:=mem_sphere.mp hz
  rw [he,dist_self] at hh
  exact hr.ne' hh.symm
 have aO7: ∀ᶠ n in atTop,DiffContOnCl ℂ (F n) (ball c r) ∧
   ∀ z∈closedBall c r,F n z≠0:=hF.mono (fun n hn =>
  ⟨DiffContOnCl.mk_ball (hn.1.mono (ball_subset_closedBall.trans hbD))
   (hn.1.continuousOn.mono hbD),fun z hz=>hn.2 z (hbD hz)⟩)
 have hU:TendstoUniformlyOn F f atTop (sphere c r):=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere c r)).mp
   (br.mono (sphere_subset_closedBall.trans hbD))
 exact a6q hr
  (hd.continuousOn.mono (sphere_subset_closedBall.trans hbD)) aO7 hU (br.tendsto_at hc) hnz hz
set_option maxHeartbeats 480000 in
lemma aTY :
 let rr:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D∧InjOn (F n) D) →
   TendstoLocallyUniformlyOn F f atTop D →
   (¬ ∃ c:ℂ,∀ z∈D,f z=c)->InjOn f D
 rr:=by
 intro rr
 intro D F f hD a1 hF br Ap
 have hd:DifferentiableOn ℂ f D:=br.differentiableOn (hF.mono (fun _ h=>h.1)) hD
 have ha:=hd.analyticOnNhd hD
 intro x hx y hy heq
 by_contra hxy
 have hop:IsOpen (D∩{y}ᶜ):=hD.inter isClosed_singleton.isOpen_compl
 have hx':x∈D∩{y}ᶜ:=⟨hx,hxy⟩
 obtain ⟨r,hr,hrD⟩:=Metric.isOpen_iff.mp hop x hx'
 have hbD:ball x r⊆D:=fun z hz=>(hrD hz).1
 have aS3: ∀ᶠ n in atTop,
   DifferentiableOn ℂ (fun z=>F n z-F n y) (ball x r) ∧
    ∀ z∈ball x r,F n z-F n y≠0:=by
  filter_upwards [hF] with n hn
  refine ⟨(hn.1.mono hbD).sub_const (F n y),?_⟩
  intro z hz he
  have hh:z=y:=hn.2 (hbD hz) hy (sub_eq_zero.mp he)
  exact (hrD hz).2 hh
 have hconst:TendstoLocallyUniformlyOn (fun n (_:ℂ)=>F n y)
   (fun _=>f y) atTop (ball x r):=
  ((br.tendsto_at hy).tendstoUniformlyOn_const (ball x r)).tendstoLocallyUniformlyOn
 have aq:TendstoLocallyUniformlyOn (fun n z=>F n z-F n y)
   (fun z=>f z-f y) atTop (ball x r):=(br.mono hbD).sub hconst
 rcases ahT (ball x r) (fun n z=>F n z-F n y)
  (fun z=>f z-f y) isOpen_ball (Metric.isConnected_ball hr) aS3 aq with hz | hn
 ·have hzero:(fun z=>f z-f y)=ᶠ[𝓝 x] 0:=by
   filter_upwards [ball_mem_nhds x hr] with z hzr
   exact hz z hzr
  have g5:=(ha.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
   a1.isPreconnected hx hzero
  exact Ap ⟨f y,fun z hz=> sub_eq_zero.mp (g5 hz)⟩
 ·exact hn x (mem_ball_self hr) (sub_eq_zero.mpr heq)
end J
section J
open Topology
set_option maxHeartbeats 480000 in
lemma aDF (D:ℕ->Set ℂ)
  (hD: ∀ n,IsOpen (D n)) (dc:Monotone D) :
  ∃ s:ℕ->ℕ,StrictMono s ∧ ∃ φ:ℕ->C(ℂ,ℝ),
   (∀ n x,φ n x∈Icc (0:ℝ) 1) ∧
   (∀ n,tsupport (φ n)⊆D (s n)) ∧
   (∀ K:Set ℂ,IsCompact K->K ⊆ ⋃ n,D n →
    ∀ᶠ n in atTop,∀ x∈K,φ n x=1):=by
 let U:=⋃ n,D n
 have hU:IsOpen U:=isOpen_iUnion hD
 let:LocallyCompactSpace U:=hU.locallyCompactSpace
 let K:CompactExhaustion U:=CompactExhaustion.choice U
 have hK (n:ℕ):IsCompact (((↑):U->ℂ) '' K n):=
  (K.isCompact n).image continuous_subtype_val
 have hKU (n:ℕ):((↑):U->ℂ) '' K n ⊆ ⋃ n,D n:=by
  rintro z ⟨x,_,rfl⟩
  exact x.property
 choose m hm using (fun n=>(hK n).elim_directed_cover D hD (hKU n) dc.directed_le)
 let s:ℕ->ℕ:=Nat.rec (m 0) (fun n k=> max (k+1) (m (n+1)))
 have hs:StrictMono s:=strictMono_nat_of_lt_succ (fun n=>by
  change s n< max (s n+1) (m (n+1))
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
 have hms (n:ℕ):m n≤ s n:=by
  cases n with
  | zero=>exact le_rfl
  | succ n=>exact le_max_right _ _
 have hKn (n:ℕ):((↑):U->ℂ) '' K n⊆D (s n):=
  (hm n).trans (dc (hms n))
 choose φ bK _ gJ eo using (fun n =>
  exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) (hD (s n)) (hKn n))
 refine ⟨s,hs,φ,eo,gJ,?_⟩
 intro L hL hLU
 have hLc:IsCompact (((↑):U->ℂ) ⁻¹' L):=
  Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hL
   (by simpa only [Subtype.range_coe] using hLU)
 obtain ⟨N,hN⟩:=K.exists_superset_of_isCompact hLc
 filter_upwards [eventually_ge_atTop N] with n hn
 intro x hx
 apply bK n
 exact ⟨⟨x,hLU hx⟩,K.subset hn (hN hx),rfl⟩
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma azG
  {U:Set ℂ} (F:ℕ->ℂ->ℂ) (G:ℕ->C(ℂ,ℂ))
  (cd: ∀ x∈U,∃ r>0,∃ M>0,∀ᶠ n in atTop,
   DifferentiableOn ℂ (F n) (ball x r) ∧
   (∀ z∈ball x r,‖F n z‖ ≤ M)∧EqOn (G n) (F n) (ball x r)) :
  Equicontinuous (fun n (x:U)=>G n x):=by
 intro x
 rw [Metric.equicontinuousAt_iff_right]
 intro ε hε
 obtain ⟨r,hr,M,hM,cd⟩:=cd x x.property
 obtain ⟨N,hN⟩:=eventually_atTop.mp cd
 have hL:0<2*M/r:=div_pos (mul_pos (by norm_num) hM) hr
 have Ak: ∀ᶠ y:U in 𝓝 x,∀ i:Fin N,dist (G i x) (G i y)<ε:=by
  apply eventually_all.mpr
  intro i
  have hg:Tendsto (fun y:U=>G i y) (𝓝 x) (𝓝 (G i x)):=
   ((G i).continuous.comp continuous_subtype_val).tendsto x
  have hc:Tendsto (fun _:U=>G i x) (𝓝 x) (𝓝 (G i x)):=tendsto_const_nhds
  have ht:=hc.dist hg
  have ht':Tendsto (fun y:U=>dist (G i x) (G i y)) (𝓝 x) (𝓝 0):=by
   simpa only [dist_self] using ht
  exact ht'.eventually (gt_mem_nhds hε)
 have hδ:0< min r (ε/(2*M/r)):=lt_min hr (div_pos hε hL)
 filter_upwards [Ak,ball_mem_nhds x hδ] with y aVc hy
 intro n
 by_cases hn:n<N
 ·exact aVc ⟨n,hn⟩
 obtain ⟨hd,hb,he⟩:=hN n (Nat.le_of_not_gt hn)
 have hyc:dist (y:ℂ) (x:ℂ)< min r (ε/(2*M/r)):=hy
 have hyr:(y:ℂ)∈ball (x:ℂ) r:=lt_of_lt_of_le hyc (min_le_left _ _)
 have hxr:(x:ℂ)∈ball (x:ℂ) r:=mem_ball_self hr
 have hm:MapsTo (F n) (ball (x:ℂ) r) (closedBall (F n x) (2*M)):=by
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb z hz,hb x hxr])
 rw [he hxr,he hyr,dist_comm]
 calc
  dist (F n y) (F n x)≤(2*M/r)*dist (y:ℂ) x:=
   Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hyr
  _<(2*M/r)*(ε/(2*M/r)):=
   mul_lt_mul_of_pos_left (lt_of_lt_of_le hyc (min_le_right _ _)) hL
  _=ε:=mul_div_cancel₀ ε hL.ne'
lemma aDE (D:ℕ->Set ℂ) (F:ℕ->ℂ->ℂ)
  (hD: ∀ n,IsOpen (D n)) (dc:Monotone D)
  (hF: ∀ n,DifferentiableOn ℂ (F n) (D n))
  (hbound: ∀ K:Set ℂ,IsCompact K->K ⊆ ⋃ n,D n →
   ∃ M:ℝ,∀ n z,z∈K->z∈D n -> ‖F n z‖ ≤ M) :
  ∃ s:ℕ->ℕ,StrictMono s ∧ ∃ G:ℕ->C(ℂ,ℂ),
   (∀ K:Set ℂ,IsCompact K->K ⊆ ⋃ n,D n →
    ∀ᶠ n in atTop,EqOn (G n) (F (s n)) K) ∧
   Equicontinuous (fun n (x: ⋃ n,D n)=>G n x) ∧
   (∀ x: ⋃ n,D n,∃ B:ℝ,∀ n,‖G n x‖ ≤ B):=by
 obtain ⟨s,hs,φ,hφ,VV,aiC⟩:=aDF D hD dc
 have dZ (n:ℕ):Continuous (fun z=>φ n z • F (s n) z):=by
  apply ((φ n).continuous.continuousOn.smul (hF (s n)).continuousOn).continuous_of_tsupport_subset
   (hD (s n))
  exact (tsupport_smul_subset_left (f:=(φ n:ℂ->ℝ)) (g:=F (s n))).trans (VV n)
 let G:ℕ->C(ℂ,ℂ):=fun n=>⟨fun z=>φ n z • F (s n) z,dZ n⟩
 have heq (K:Set ℂ) (hK:IsCompact K) (hKU:K ⊆ ⋃ n,D n) :
   ∀ᶠ n in atTop,EqOn (G n) (F (s n)) K:=by
  filter_upwards [aiC K hK hKU] with n hn
  intro z hz
  change φ n z • F (s n) z=F (s n) z
  rw [hn z hz,one_smul]
 refine ⟨s,hs,G,heq,?_,?_⟩
 ·apply azG (fun n=>F (s n)) G
  intro x hx
  obtain ⟨δ,hδ,VF⟩:=Metric.isOpen_iff.mp (isOpen_iUnion hD) x hx
  let r:=δ/2
  have hr:0<r:=half_pos hδ
  have q7:r<δ:=by dsimp [r];linarith
  have hbU:closedBall x r ⊆ ⋃ n,D n:=
   (closedBall_subset_ball q7).trans VF
  obtain ⟨M,hM⟩:=hbound (closedBall x r) (isCompact_closedBall x r) hbU
  refine ⟨r,hr,|M|+1,by positivity,?_⟩
  filter_upwards [aiC (closedBall x r) (isCompact_closedBall x r) hbU] with n hn
  have hbD:closedBall x r⊆D (s n):=by
   intro z hz
   apply VV n
   apply subset_closure
   change φ n z≠0
   rw [hn z hz]
   exact one_ne_zero
  refine ⟨(hF (s n)).mono (ball_subset_closedBall.trans hbD),?_,?_⟩
  ·intro z hz
   have hm:=hM (s n) z (ball_subset_closedBall hz) (hbD (ball_subset_closedBall hz))
   linarith [le_abs_self M]
  ·intro z hz
   change φ n z • F (s n) z=F (s n) z
   rw [hn z (ball_subset_closedBall hz),one_smul]
 ·intro x
  obtain ⟨M,hM⟩:=hbound {x.val} isCompact_singleton (singleton_subset_iff.mpr x.property)
  refine ⟨max 0 M,?_⟩
  intro n
  by_cases hx:x.val∈D (s n)
  ·change ‖φ n x.val • F (s n) x.val‖ ≤ max 0 M
   rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ n x).1]
   exact (mul_le_of_le_one_left (norm_nonneg _) (hφ n x).2).trans
    ((hM (s n) x (mem_singleton _) hx).trans (le_max_right _ _))
  ·have hz:φ n x.val=0:=by
    by_contra hn
    exact hx (VV n (subset_closure hn))
   change ‖φ n x.val • F (s n) x.val‖ ≤ max 0 M
   rw [hz,zero_smul,norm_zero]
   exact le_max_left _ _
end J
section J
open Topology
open scoped UniformConvergence
set_option maxHeartbeats 480000 in
lemma a29 {U:Set ℂ} (hU:IsOpen U)
  (f:ℕ->C(U,ℂ)) (he:Equicontinuous (fun n z=>f n z))
  (hb: ∀ z:U,∃ B:ℝ,∀ n,‖f n z‖ ≤ B) :
  ∃ (v:C(U,ℂ)) (s:ℕ->ℕ),StrictMono s ∧
   TendstoLocallyUniformly (fun n z=>f (s n) z) v atTop:=by
 let:LocallyCompactSpace U:=hU.locallyCompactSpace
 let S:Set C(U,ℂ):=range f
 let chooseIndex:S->ℕ:=fun g=>Classical.choose g.property
 have z7 (g:S):f (chooseIndex g)=g:=Classical.choose_spec g.property
 have hse:Equicontinuous (fun g:S=>((g:C(U,ℂ)):U->ℂ)):=by
  have hh:=he.comp chooseIndex
  convert (postTransparency:=.instances) hh using 1
  funext g z
  exact congrArg (fun a:C(U,ℂ)=>a z) (z7 g).symm
 have ay: ⋃₀ {K:Set U | IsCompact K}=univ:=by
  apply eq_univ_of_forall
  intro z
  exact mem_sUnion.mpr ⟨{z},isCompact_singleton,mem_singleton z⟩
 let:T2Space (U →ᵤ[{K:Set U | IsCompact K}] ℂ):=
  UniformOnFun.t2Space_of_covering ay
 have au:IsClosedEmbedding
   (UniformOnFun.ofFun {K:Set U | IsCompact K} ∘
    (fun g:C(U,ℂ)=>(g:U->ℂ))):=
  ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
 have hc:IsCompact (closure S):=
  ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK=>hK) au
   (fun K _=>hse.equicontinuousOn K) (fun _ _ z _=>by
    obtain ⟨B,hB⟩:=hb z
    refine ⟨Metric.closedBall 0 B,isCompact_closedBall _ _,?_⟩
    rintro g ⟨n,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hB n)
 obtain ⟨v,_,s,hs,hv⟩:=hc.tendsto_subseq (fun n=> subset_closure (mem_range_self n))
 exact ⟨v,s,hs,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hv⟩
end J
section J
open Metric
open scoped Classical
lemma a5Z :
 let sy:Prop:=
  ∀ (D:ℕ->Set ℂ) (F:ℕ->ℂ->ℂ),
   (∀ n,IsOpen (D n))->Monotone D →
   (∀ n,DifferentiableOn ℂ (F n) (D n)) →
   (∀ K:Set ℂ,IsCompact K->K ⊆ ⋃ n,D n →
    ∃ M:ℝ,∀ n z,z∈K->z∈D n -> ‖F n z‖ ≤ M) →
   ∃ (s:ℕ->ℕ) (f:ℂ->ℂ),StrictMono s ∧
    TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop (⋃ n,D n)
 sy:=by
 intro sy
 classical
 intro D F hD dc hF hbound
 obtain ⟨s,hs,G,heq,he,hb⟩:=aDE D F hD dc hF hbound
 let U:=⋃ n,D n
 have hU:IsOpen U:=isOpen_iUnion hD
 let H:ℕ->C(U,ℂ):=fun n=>(G n).comp ⟨Subtype.val,continuous_subtype_val⟩
 obtain ⟨v,t,ht,hv⟩:=a29 hU H he hb
 let f:ℂ->ℂ:=fun z=> if hz:z∈U then v ⟨z,hz⟩ else 0
 have hf:(f∘((↑):U->ℂ))=v:=by
  funext z
  simp only [Function.comp_apply,f,dif_pos z.property]
 have br:TendstoLocallyUniformlyOn (fun n=>G (t n)) f atTop U:=by
  apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
  rw [hf]
  exact hv
 refine ⟨s∘t,f,hs.comp ht,?_⟩
 apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
 intro K hKU hK
 have aKE:=(tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp br K hKU hK
 exact aKE.congr (ht.tendsto_atTop.eventually (heq K hK hKU))
end J
lemma JY :
 let lH (s:List ℕ):Set (ℕ->ℕ):=
  {b | PiNat.res b s.length=s}
 lH []=univ:=by
 intro lH
 ext b
 simp [lH]
lemma Pw (s:List ℕ) :
 let lH (s:List ℕ):Set (ℕ->ℕ):=
   {b | PiNat.res b s.length=s}
 (⋃ k,lH (k::s))=lH s:=by
 intro lH
 ext b
 simp only [mem_iUnion,lH,mem_ofPred_eq,List.length_cons,PiNat.res_succ]
 constructor
 ·rintro ⟨k,hk⟩
  exact (List.cons.inj hk).2
 ·intro hb
  exact ⟨b s.length,by rw [hb]⟩
lemma ajJ (s:List ℕ) :
 let lH (s:List ℕ):Set (ℕ->ℕ):=
   {b | PiNat.res b s.length=s}
 IsOpen (lH s):=by
 intro lH
 have JY:lH []=univ:=@JY
 induction s with
 | nil=>rw [JY];exact isOpen_univ
 | cons k s ih =>
  have he:lH (k::s) =
    (fun b:ℕ->ℕ=>b s.length) ⁻¹' {k}∩lH s:=by
   ext b
   simp only [lH,mem_ofPred_eq,List.length_cons,PiNat.res_succ,
    List.cons.injEq,mem_inter_iff,mem_preimage,mem_singleton_iff]
  rw [he]
  exact ((isOpen_discrete {k}).preimage (continuous_apply s.length)).inter ih
lemma QR {X:Type} [MetricSpace X]
  {f:(ℕ->ℕ)->X} (hf:Continuous f) {b:ℕ->ℕ} {x:X}
  (hx: ∀ n,x∈closure (f '' PiNat.cylinder b n)):x=f b:=by
 by_contra hne
 have hd:0<dist x (f b):=dist_pos.mpr hne
 obtain ⟨V,⟨c,n,rfl⟩,hb,hV⟩:=
  (PiNat.isTopologicalBasis_cylinders (fun _=>ℕ)).exists_subset_of_mem_open
   (show b∈f ⁻¹' Metric.ball (f b) (dist x (f b)/2) from Metric.mem_ball_self (half_pos hd))
   (Metric.isOpen_ball.preimage hf)
 have he:PiNat.cylinder b n=PiNat.cylinder c n:=PiNat.mem_cylinder_iff_eq.mp hb
 have aq:f '' PiNat.cylinder b n⊆Metric.closedBall (f b) (dist x (f b)/2):=by
  rintro z ⟨a,ha,rfl⟩
  exact Metric.ball_subset_closedBall (hV (he ▸ ha))
 have au:=(closure_minimal aq Metric.isClosed_closedBall) (hx n)
 exact (not_lt_of_ge (Metric.mem_closedBall.mp au)) (half_lt_self hd)
lemma a5y {X:Type} [MetricSpace X]
  {f:(ℕ->ℕ)->X} (hf:Continuous f) {b:ℕ->ℕ} {x:X}
  (hx: ∀ n,x∈closure (f '' PiNat.cylinder b n)):x∈range f:=
 ⟨b,(QR hf hx).symm⟩
lemma a5z {X:Type} [MetricSpace X] {f:(ℕ->ℕ)->X} (hf:Continuous f) (B:List ℕ->Set X) {x:X} (nS:x∈B []) (nh: ∀ s,x∈B s -> ∃ k,x∈B (k::s)) :
 let lH (s:List ℕ):Set (ℕ->ℕ):=
   {b | PiNat.res b s.length=s}
 ∀ (hB: ∀ s,B s⊆closure (f '' lH s)),x∈range f:=by
 intro lH hB
 classical
 let pick (s:List ℕ) (hs:x∈B s):=Classical.choose (nh s hs)
 have aRT (s:List ℕ) (hs:x∈B s):x∈B (pick s hs :: s):=
  Classical.choose_spec (nh s hs)
 let p:ℕ->{s:List ℕ // x∈B s}:=
  Nat.rec ⟨[],nS⟩ (fun _ s=>⟨pick s.val s.property :: s.val,aRT s.val s.property⟩)
 let b:ℕ->ℕ:=fun n=>pick (p n).val (p n).property
 have mc (n:ℕ):PiNat.res b n=(p n).val:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
   change b n :: PiNat.res b n=b n :: (p n).val
   rw [ih]
 apply a5y hf (b:=b)
 intro n
 have hh:=hB (p n).val (p n).property
 have he:lH (p n).val=PiNat.cylinder b n:=by
  rw [← mc n,PiNat.cylinder_eq_res]
  ext c
  simp only [lH,PiNat.res_length,mem_ofPred_eq]
 rwa [he] at hh
set_option maxHeartbeats 480000 in
lemma XI {X:Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ] (f:(ℕ->ℕ)->X) (hf:Continuous f) :
 NullMeasurableSet (range f) μ:=by
 let lH (s:List ℕ):Set (ℕ->ℕ):=
   {b | PiNat.res b s.length=s}
 have JY:lH []=univ:=@JY
 have Pw: ∀ (s:List ℕ),(⋃ k,lH (k::s))=lH s:=@Pw
 have a5z: ∀ {X:Type} [MetricSpace X] {f:(ℕ->ℕ)->X} (hf:Continuous f) (B:List ℕ->Set X) {x:X} (nS:x∈B []) (nh: ∀ s,x∈B s -> ∃ k,x∈B (k::s)) (hB: ∀ s,B s⊆closure (f '' lH s)),x∈range f:=@a5z
 classical
 let A:List ℕ->Set X:=fun s=>f '' lH s
 let B:List ℕ->Set X:=fun s=>toMeasurable μ (A s)∩closure (A s)
 have hB (s:List ℕ):MeasurableSet (B s):=
  (measurableSet_toMeasurable μ (A s)).inter isClosed_closure.measurableSet
 have hAB (s:List ℕ):A s⊆B s:=
  fun _ hx=>⟨subset_toMeasurable μ _ hx,subset_closure hx⟩
 have s5 (s:List ℕ):μ (B s)=μ (A s):=
  le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable (A s)))
   (measure_mono (hAB s))
 have aNb (s:List ℕ):(⋃ k,A (k::s))=A s:=by
  dsimp only [A]
  rw [← image_iUnion,Pw]
 let N:List ℕ->Set X:=fun s=>B s \ ⋃ k,B (k::s)
 have hN (s:List ℕ):μ (N s)=0:=by
  have hc:A s⊆B s ∩ ⋃ k,B (k::s):=by
   intro x hx
   refine ⟨hAB s hx,?_⟩
   obtain ⟨k,hk⟩:=mem_iUnion.mp ((aNb s).symm ▸ hx)
   exact mem_iUnion.mpr ⟨k,hAB (k::s) hk⟩
  have he:μ (B s ∩ ⋃ k,B (k::s))=μ (B s):=
   le_antisymm (measure_mono inter_subset_left)
    ((s5 s).le.trans (measure_mono hc))
  have hh:=measure_sdiff inter_subset_left
   ((hB s).inter (MeasurableSet.iUnion (fun k=>hB (k::s)))).nullMeasurableSet
   (measure_ne_top μ (B s ∩ ⋃ k,B (k::s)))
  rw [he,tsub_self] at hh
  simpa only [N,sdiff_inter,sdiff_self,empty_union] using hh
 have dK:μ (⋃ s,N s)=0:=measure_iUnion_null hN
 have heq:B []=ᵐ[μ] range f:=by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp dK] with x hx
  apply propext
  constructor
  ·intro nS
   apply a5z hf B nS
   ·intro s hs
    by_contra hn
    apply hx
    exact mem_iUnion.mpr ⟨s,hs,by simpa only [mem_iUnion,not_exists] using hn⟩
   ·exact fun s=> inter_subset_right
  ·intro hx
   apply hAB []
   change x∈range f at hx
   simpa only [A,JY,image_univ] using hx
 exact (hB []).nullMeasurableSet.congr heq
lemma XH {X:Type} [MetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  {A:Set X} (hA:AnalyticSet A):NullMeasurableSet A μ:=by
 rw [AnalyticSet] at hA
 rcases hA with rfl | ⟨f,hf,rfl⟩
 ·exact nullMeasurableSet_empty
 ·exact XI μ f hf
lemma aHv :
 let gr:Prop:=
  ∀ (d:ℕ) (E:Set (UnitAddCircle × (Fin d->UnitAddCircle))),
   AnalyticSet E →
    NullMeasurableSet E (volume.prod (Measure.pi (fun _:Fin d=>volume)))
 gr:=by
 intro gr
 intro d E hE
 rw [AnalyticSet] at hE
 rcases hE with rfl | ⟨f,hf,rfl⟩
 ·exact nullMeasurableSet_empty
 ·exact XI _ f hf
set_option maxHeartbeats 480000 in
lemma aek {X:Type} [MeasurableSpace X]
  (μ:Measure X) (A:List ℕ->Set X)
  (hA: ∀ s,NullMeasurableSet (A s) μ)
  (nS:A []=univ) (Go: ∀ s,A s ⊆ ⋃ k,A (k::s)) :
  ∃ b:X->(ℕ->ℕ),NullMeasurable b μ ∧
   ∀ x n,x∈A (PiNat.res (b x) n):=by
 classical
 let:MeasurableSpace (List ℕ):=⊤
 have hAm (s:List ℕ): @MeasurableSet (NullMeasurableSpace X μ) _ (A s):=hA s
 let p (s:List ℕ) (x:NullMeasurableSpace X μ) (k:ℕ):Prop:=
  (x∈A s∧x∈A (k::s))∨(x∉A s∧k=0)
 have hp (s:List ℕ) (x:NullMeasurableSpace X μ): ∃ k,p s x k:=by
  by_cases hx:x∈A s
  ·obtain ⟨k,hk⟩:=mem_iUnion.mp (Go s hx)
   exact ⟨k,Or.inl ⟨hx,hk⟩⟩
  ·exact ⟨0,Or.inr ⟨hx,rfl⟩⟩
 let next (s:List ℕ) (x:NullMeasurableSpace X μ):ℕ:=Nat.find (hp s x)
 have nh (s:List ℕ):Measurable (next s):=by
  apply measurable_find (hp s)
  intro k
  by_cases hk:k=0
  ·convert (postTransparency:=.instances) ((hAm s).inter (hAm (k::s))).union (hAm s).compl using 1
   ext x
   simp only [p,hk,and_true,mem_union,mem_ofPred_eq]
   rfl
  ·convert (postTransparency:=.instances) (hAm s).inter (hAm (k::s)) using 1
   ext x
   simp only [p,hk,and_false,or_false,mem_ofPred_eq]
   rfl
 have CK (s:List ℕ) (x:NullMeasurableSpace X μ) (hx:x∈A s) :
   x∈A (next s x :: s):=by
  rcases Nat.find_spec (hp s x) with h | h
  ·exact h.2
  ·exact (h.1 hx).elim
 have ag2:Measurable (fun q:List ℕ × NullMeasurableSpace X μ=>next q.1 q.2):=
  measurable_from_prod_countable_right nh
 let state:ℕ->NullMeasurableSpace X μ->List ℕ:=
  Nat.rec (fun _ => []) (fun _ q x=>next (q x) x :: q x)
 have aTe (n:ℕ):Measurable (state n):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih =>
   exact (measurable_of_countable (fun q:ℕ × List ℕ=>q.1::q.2)).comp
    ((ag2.comp (ih.prodMk measurable_id)).prodMk ih)
 have ds (n:ℕ) (x:NullMeasurableSpace X μ):x∈A (state n x):=by
  induction n with
  | zero=>change x∈A [];rw [nS];trivial
  | succ n ih=>exact CK (state n x) x ih
 let b (x:NullMeasurableSpace X μ) (n:ℕ):ℕ:=next (state n x) x
 have hb:Measurable b:=measurable_pi_iff.mpr (fun n =>
  ag2.comp ((aTe n).prodMk measurable_id))
 have mc (x:NullMeasurableSpace X μ) (n:ℕ):PiNat.res (b x) n=state n x:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
   change b x n :: PiNat.res (b x) n=b x n :: state n x
   rw [ih]
 refine ⟨b,hb,?_⟩
 intro x n
 exact (congrArg (fun s:List ℕ=>x∈A s)
  (mc (show NullMeasurableSpace X μ from x) n)).mpr
  (ds n (show NullMeasurableSpace X μ from x))
lemma aDR {X:Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ] (g:(ℕ->ℕ)->X) (hg:Continuous g) (ar:Surjective g) :
 ∃ b:X->(ℕ->ℕ),NullMeasurable b μ ∧ ∀ x,g (b x)=x:=by
 let lH (s:List ℕ):Set (ℕ->ℕ):=
   {b | PiNat.res b s.length=s}
 let A:List ℕ->Set X:=fun s=>g '' lH s
 have JY:lH []=univ:=@JY
 have Pw: ∀ (s:List ℕ),(⋃ k,lH (k::s))=lH s:=@Pw
 have ajJ: ∀ (s:List ℕ),IsOpen (lH s):=@ajJ
 have hA (s:List ℕ):NullMeasurableSet (A s) μ:=
  XH μ ((ajJ s).analyticSet_image hg)
 have nS:A []=univ:=by
  simp only [A,JY,image_univ,ar.range_eq]
 have Go (s:List ℕ):A s ⊆ ⋃ k,A (k::s):=by
  dsimp only [A]
  rw [← image_iUnion,Pw]
 obtain ⟨b,hb,ed⟩:=aek μ A hA nS Go
 refine ⟨b,hb,?_⟩
 intro x
 symm
 apply QR hg
 intro n
 have hx:=ed x n
 have he:lH (PiNat.res (b x) n)=PiNat.cylinder (b x) n:=by
  rw [PiNat.cylinder_eq_res]
  ext c
  simp only [lH,PiNat.res_length,mem_ofPred_eq]
 change x∈g '' lH (PiNat.res (b x) n) at hx
 exact subset_closure (he ▸ hx)
section J
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma as2 :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let n4 [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]:Prop:=
  ∀ (μ:ProbabilityMeasure C(unitInterval,Sphere))
   (R:Set (C(unitInterval,Sphere) × C(unitInterval,Sphere))),
   MeasurableSet R->(∀ γ,∃ α,(γ,α)∈R) →
   ∃ f:C(unitInterval,Sphere)->C(unitInterval,Sphere),
    NullMeasurable f (μ:Measure C(unitInterval,Sphere)) ∧ ∀ γ,(γ,f γ)∈R
 n4:=by
 intro gMet
 intro n4
 intro μ R hR jn
 have ha:AnalyticSet R:=hR.analyticSet
 rw [AnalyticSet] at ha
 rcases ha with pa | ⟨q,hq,hqR⟩
 ·obtain ⟨α,hα⟩:=jn (ContinuousMap.const unitInterval OnePoint.infty)
  rw [pa] at hα
  exact hα.elim
 ·let g:(ℕ->ℕ)->C(unitInterval,Sphere):=fun b=>(q b).1
  have ar:Surjective g:=by
   intro γ
   obtain ⟨α,hα⟩:=jn γ
   rw [← hqR] at hα
   obtain ⟨b,hb⟩:=hα
   exact ⟨b,congrArg Prod.fst hb⟩
  obtain ⟨b,hb,hinv⟩:=aDR
   (μ:Measure C(unitInterval,Sphere)) g hq.fst ar
  refine ⟨fun γ=>(q (b γ)).2,hq.snd.measurable.comp_nullMeasurable hb,?_⟩
  intro γ
  have bw:q (b γ)∈R:=hqR ▸ mem_range_self (b γ)
  have he:q (b γ)=(γ,(q (b γ)).2):=Prod.ext (hinv γ) rfl
  rwa [he] at bw
end J
lemma aDQ {X:Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ] (g:(ℕ->ℕ)->X) (hg:Continuous g) :
 ∃ b:X->(ℕ->ℕ),NullMeasurable b μ ∧ ∀ x∈range g,g (b x)=x:=by
 let lH (s:List ℕ):Set (ℕ->ℕ):=
   {b | PiNat.res b s.length=s}
 let A:List ℕ->Set X:=fun s=>g '' lH s∪(range g)ᶜ
 have JY:lH []=univ:=@JY
 have Pw: ∀ (s:List ℕ),(⋃ k,lH (k::s))=lH s:=@Pw
 have ajJ: ∀ (s:List ℕ),IsOpen (lH s):=@ajJ
 have hr:NullMeasurableSet (range g) μ:=XI μ g hg
 have hA (s:List ℕ):NullMeasurableSet (A s) μ:=
  (XH μ
   ((ajJ s).analyticSet_image hg)).union hr.compl
 have nS:A []=univ:=by
  simp only [A,JY,image_univ,union_compl_self]
 have Go (s:List ℕ):A s ⊆ ⋃ k,A (k::s):=by
  rintro x (hx | hx)
  ·have:x ∈ ⋃ k,g '' lH (k::s):=by
    rw [← image_iUnion,Pw]
    exact hx
   obtain ⟨k,hk⟩:=mem_iUnion.mp this
   exact mem_iUnion.mpr ⟨k,Or.inl hk⟩
  ·exact mem_iUnion.mpr ⟨0,Or.inr hx⟩
 obtain ⟨b,hb,ed⟩:=aek μ A hA nS Go
 refine ⟨b,hb,?_⟩
 intro x hx
 symm
 apply QR hg
 intro n
 have hh:=(ed x n).resolve_right (not_not.mpr hx)
 have he:lH (PiNat.res (b x) n)=PiNat.cylinder (b x) n:=by
  rw [PiNat.cylinder_eq_res]
  ext c
  simp only [lH,PiNat.res_length,mem_ofPred_eq]
 exact subset_closure (he ▸ hh)
lemma aDS
  {A Y:Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  (K:A->Y) (hK:Measurable K) (μ:Measure Y) [IsFiniteMeasure μ] :
  ∃ s:Y->A,NullMeasurable s μ ∧ ∀ y∈range K,K (s y)=y:=by
 let:=upgradeStandardBorel A
 let graphMap:A->A × Y:=fun a=>(a,K a)
 have hg:AnalyticSet (range graphMap):=by
  simpa only [image_univ,graphMap,id_eq] using
   (MeasurableSet.univ.analyticSet_image (measurable_id.prodMk hK))
 rw [AnalyticSet] at hg
 obtain ⟨q,hq,hqr⟩:=hg.resolve_left (range_nonempty graphMap).ne_empty
 obtain ⟨b,hb,hbs⟩:=aDQ μ
  (fun z=>(q z).2) hq.snd
 refine ⟨fun y=>(q (b y)).1,hq.fst.measurable.comp_nullMeasurable hb,?_⟩
 intro y hy
 have hyr:y∈range (fun z=>(q z).2):=by
  obtain ⟨a,rfl⟩:=hy
  have ha:graphMap a∈range q:=hqr ▸ mem_range_self a
  obtain ⟨z,hz⟩:=ha
  exact ⟨z,congrArg Prod.snd hz⟩
 have bw:q (b y)∈range graphMap:=hqr.symm ▸ mem_range_self (b y)
 obtain ⟨a,ha⟩:=bw
 have fh:=congrArg Prod.fst ha
 have uu:=congrArg Prod.snd ha
 change a=(q (b y)).1 at fh
 change K a=(q (b y)).2 at uu
 change K (q (b y)).1=y
 rw [← fh,uu,hbs y hyr]
section J
open MeasurableSpace
open scoped ENNReal
variable (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z]
lemma ak3 (s:Finset ℕ) :
 let uP (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (s:Finset ℕ):Set Z:=
  ⋂ n∈s,natGeneratingSequence Z n
 MeasurableSet (uP Z s):=by
 intro uP
 exact MeasurableSet.biInter s.finite_toSet.countable (fun n _=> measurableSet_natGeneratingSequence n)
lemma a44 (s t:Finset ℕ) :
 let uP (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (s:Finset ℕ):Set Z:=
  ⋂ n∈s,natGeneratingSequence Z n
 uP Z (s∪t)=uP Z s∩uP Z t:=by
 intro uP
 ext x
 simp only [uP,mem_iInter,Finset.mem_union,mem_inter_iff]
 aesop
lemma a43 :
 let uP (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (s:Finset ℕ):Set Z:=
  ⋂ n∈s,natGeneratingSequence Z n
 generateFrom (range (uP Z))=(inferInstance:MeasurableSpace Z):=by
 intro uP
 apply le_antisymm
 ·apply generateFrom_le
  rintro _ ⟨s,rfl⟩
  exact ak3 Z s
 ·apply (generateFrom_natGeneratingSequence Z).symm.le.trans
  apply generateFrom_mono
  rintro _ ⟨n,rfl⟩
  refine ⟨{n},?_⟩
  simp only [uP,Finset.mem_singleton,iInter_iInter_eq_left]
lemma a4K :
 let uP (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (s:Finset ℕ):Set Z:=
  ⋂ n∈s,natGeneratingSequence Z n
 let Lb (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (μ:FiniteMeasure Z) (s:Finset ℕ):ℝ≥0∞:=
  (μ:Measure Z) (uP Z s)
 Measurable (Lb Z):=by
 intro uP Lb
 apply measurable_pi_iff.mpr
 intro s
 exact (Measure.measurable_coe (ak3 Z s)).comp
  measurable_subtype_coe
lemma aYw :
 let uP (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (s:Finset ℕ):Set Z:=
  ⋂ n∈s,natGeneratingSequence Z n
 let Lb (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (μ:FiniteMeasure Z) (s:Finset ℕ):ℝ≥0∞:=
  (μ:Measure Z) (uP Z s)
 Injective (Lb Z):=by
 intro uP Lb
 intro μ ν h
 apply FiniteMeasure.toMeasure_injective
 apply ext_of_generate_finite (range (uP Z))
  (a43 Z).symm
 ·rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  exact ⟨s∪t,a44 Z s t⟩
 ·rintro _ ⟨s,rfl⟩
  exact congrFun h s
 ·have hh:=congrFun h ∅
  simpa only [Lb,uP,Finset.notMem_empty,
   iInter_of_empty,iInter_univ] using hh
end J
lemma aEC
  {A B Y:Type} [MeasurableSpace A] [StandardBorelSpace A]
  [MeasurableSpace B] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]
  (K:A->B) (hK:Measurable K) (e:B->Y) (he:Measurable e)
  (hinj:Injective e) (η:ProbabilityMeasure B)
  (eo: ∀ᵐ v ∂(η:Measure B),v∈range K) :
  ∃ P:ProbabilityMeasure A,P.map hK.aemeasurable=η:=by
 have:Nonempty A:=by
  obtain ⟨v,a,ha⟩:=eo.exists
  exact ⟨a⟩
 obtain ⟨s,hs,vS⟩:=aDS
  (e∘K) (he.comp hK) ((η:Measure B).map e)
 have ht:AEMeasurable (s∘e) (η:Measure B):=hs.aemeasurable.comp_measurable he
 refine ⟨η.map ht,?_⟩
 apply ProbabilityMeasure.toMeasure_injective
 change ((η:Measure B).map (s∘e)).map K=(η:Measure B)
 rw [AEMeasurable.map_map_of_aemeasurable hK.aemeasurable ht]
 have hh:(K∘(s∘e))=ᵐ[(η:Measure B)] id:=by
  filter_upwards [eo] with v hv
  apply hinj
  exact vS (e v) (by obtain ⟨a,rfl⟩:=hv;exact mem_range_self a)
 rw [Measure.map_congr hh,Measure.map_id]
section J
open MeasurableSpace
open scoped ENNReal
lemma a5i (A Z:Type) [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
 let mx [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (A Z:Type) [MeasurableSpace A] [StandardBorelSpace A]
   [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]:Prop:=
  ∀ (K:A->FiniteMeasure Z) (hK:Measurable K),
  ∀ (η:ProbabilityMeasure (FiniteMeasure Z)),
   (∀ᵐ v ∂(η:Measure (FiniteMeasure Z)),v∈range K) →
   ∃ P:ProbabilityMeasure A,P.map hK.aemeasurable=η
 mx A Z:=by
 intro mx
 let uP (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (s:Finset ℕ):Set Z:=
  ⋂ n∈s,natGeneratingSequence Z n
 let Lb (Z:Type) [MeasurableSpace Z] [CountablyGenerated Z] (μ:FiniteMeasure Z) (s:Finset ℕ):ℝ≥0∞:=
  (μ:Measure Z) (uP Z s)
 intro K hK η eo
 let:MetricSpace (Finset ℕ->ENNReal):=TopologicalSpace.metrizableSpaceMetric _
 exact aEC K hK (Lb Z)
  (a4K Z) (aYw Z) η eo
end J
lemma Xq {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  {f:A->B} (hf:Measurable f) :
  Measurable (fun μ:ProbabilityMeasure A=>μ.map hf.aemeasurable):=by
 exact ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk
lemma bbg {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  {f:A->B} {g:B->A} (hf:Measurable f) (hg:Measurable g) (h:LeftInverse g f) :
  LeftInverse (fun ν:ProbabilityMeasure B=>ν.map hg.aemeasurable) (fun μ:ProbabilityMeasure A=>μ.map hf.aemeasurable):=by
 intro μ
 apply ProbabilityMeasure.toMeasure_injective
 change ((μ:Measure A).map f).map g=(μ:Measure A)
 rw [Measure.map_map hg hf]
 have he:g∘f=id:=funext h
 rw [he,Measure.map_id]
lemma anU {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  [Nonempty A] {f:A->B} (hf:MeasurableEmbedding f) :
  range (fun μ:ProbabilityMeasure A=>μ.map hf.measurable.aemeasurable) =
   {ν:ProbabilityMeasure B | (ν:Measure B) (range f)ᶜ=0}:=by
 ext ν
 constructor
 ·rintro ⟨μ,rfl⟩
  change (μ:Measure A).map f (range f)ᶜ=0
  rw [Measure.map_apply hf.measurable hf.measurableSet_range.compl]
  simp only [preimage_compl,preimage_range,compl_univ,measure_empty]
 ·intro hν
  refine ⟨ν.map hf.measurable_invFun.aemeasurable,?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν:Measure B).map hf.invFun).map f=(ν:Measure B)
  rw [Measure.map_map hf.measurable hf.measurable_invFun]
  have ha: ∀ᵐ b ∂(ν:Measure B),b∈range f:=by
   simpa only [mem_compl_iff,not_not] using measure_eq_zero_iff_ae_notMem.mp hν
  have he:(f∘hf.invFun)=ᵐ[(ν:Measure B)] id:=by
   filter_upwards [ha] with b hb
   obtain ⟨a,rfl⟩:=hb
   change f (hf.invFun (f a))=f a
   rw [hf.leftInverse_invFun a]
  rw [Measure.map_congr he,Measure.map_id]
lemma a4i {A B:Type}
  [MeasurableSpace A] [MeasurableSpace B] [Nonempty A]
  {f:A->B} (hf:MeasurableEmbedding f) :
  MeasurableEmbedding (fun μ:ProbabilityMeasure A=>μ.map hf.measurable.aemeasurable):=by
 apply MeasurableEmbedding.of_measurable_inverse (Xq hf.measurable)
 ·rw [anU hf]
  exact ((Measure.measurable_coe hf.measurableSet_range.compl).comp measurable_subtype_coe)
   (measurableSet_singleton 0)
 ·exact Xq hf.measurable_invFun
 ·exact bbg hf.measurable hf.measurable_invFun hf.leftInverse_invFun
section J
open Topology
lemma bgK
  {A B:Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
  {f:A->B} (hf:MeasurableEmbedding f):StandardBorelSpace A:=by
 obtain ⟨t,htB,htP,au,_⟩:=hf.measurableSet_range.isClopenable'
 let:TopologicalSpace B:=t
 let:BorelSpace B:=htB
 let:PolishSpace B:=htP
 let ta:TopologicalSpace A:=TopologicalSpace.induced f t
 let:TopologicalSpace A:=ta
 have oy:IsClosedEmbedding f:=⟨⟨⟨rfl⟩,hf.injective⟩,au⟩
 refine ⟨⟨ta,?_,oy.polishSpace⟩⟩
 constructor
 change (inferInstance:MeasurableSpace A) = @borel A ta
 rw [borel_comap,← BorelSpace.measurable_eq,hf.comap_eq]
end J
lemma bgH (A:Type) [MeasurableSpace A] [StandardBorelSpace A] :
 let nH (Ω:Type) [MeasurableSpace Ω]:Prop:=
  StandardBorelSpace (ProbabilityMeasure Ω)
 nH A:=by
 intro nH
 classical
 cases isEmpty_or_nonempty A with
 | inl hA =>
  have:IsEmpty (ProbabilityMeasure A):=⟨fun μ=>by
   have hm:(μ:Measure A) univ=1:=measure_univ
   have hu:(univ:Set A) = ∅:=Set.eq_empty_of_isEmpty _
   rw [hu,measure_empty] at hm
   exact zero_ne_one hm⟩
  change StandardBorelSpace (ProbabilityMeasure A)
  infer_instance
 | inr hA =>
  obtain ⟨f,hfm,hfi⟩:=MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated A
  have hf:MeasurableEmbedding f:=hfm.measurableEmbedding hfi
  let:BorelSpace (ProbabilityMeasure (ℕ->Bool)):=P5 _
  let:PolishSpace (ProbabilityMeasure (ℕ->Bool)):=Ks _
  exact bgK (a4i hf)
section J
open Topology
lemma bac {X:Type} [TopologicalSpace X] [PolishSpace X]
  {s:Set X} (hs:IsGδ s):PolishSpace s:=by
 obtain ⟨U,hU,rfl⟩:=hs.eq_iInter_nat
 let: ∀ n,PolishSpace (U n):=fun n=>(hU n).polishSpace
 let e:(⋂ n,U n)->X × (∀ n,U n):=
  fun x=>(x.val,fun n=>⟨x.val,mem_iInter.mp x.property n⟩)
 have hec:Continuous e:=by fun_prop
 have he:IsEmbedding e:=
  .of_comp hec continuous_fst (show IsEmbedding (Prod.fst∘e) from .subtypeVal)
 have hr:range e={p:X × (∀ n,U n) | ∀ n,p.1=(p.2 n).val}:=by
  ext p
  constructor
  ·rintro ⟨x,rfl⟩
   exact fun _=>rfl
  ·intro hp
   refine ⟨⟨p.1,mem_iInter.mpr (fun n => ?_)⟩,?_⟩
   ·rw [hp n]
    exact (p.2 n).property
   ·apply Prod.ext
    ·rfl
    ·funext n
     exact Subtype.ext (hp n)
 have hc:IsClosed (range e):=by
  rw [hr,ofPred_forall]
  exact isClosed_iInter (fun n=> isClosed_eq continuous_fst
   ((continuous_apply n).comp continuous_snd |>.subtype_val))
 exact (show IsClosedEmbedding e from ⟨he,hc⟩).polishSpace
end J
section J
open TopologicalSpace Topology
lemma a0J
  {A B:Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [MetrizableSpace B] [FirstCountableTopology (ProbabilityMeasure B)]
  {f:A->B} (hf:IsEmbedding f) (hfm:MeasurableEmbedding f) :
  IsEmbedding (fun μ:ProbabilityMeasure A=>μ.map hfm.measurable.aemeasurable):=by
 let F:ProbabilityMeasure A->ProbabilityMeasure B:=fun μ=>μ.map hfm.measurable.aemeasurable
 have hFc:Continuous F:=ProbabilityMeasure.continuous_map hf.continuous
 apply IsEmbedding.mk' F
 ·intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  exact hfm.map_injective (congrArg ProbabilityMeasure.toMeasure h)
 ·intro μ
  apply le_antisymm
  ·change Tendsto id (comap F (𝓝 (F μ))) (𝓝 μ)
   apply tendsto_of_forall_isOpen_le_liminf'
   intro U hU
   obtain ⟨V,hV,hVU⟩:=hf.isInducing.isOpen_iff.mp hU
   have h:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (show Tendsto F (comap F (𝓝 (F μ))) (𝓝 (F μ)) from tendsto_comap) hV
   simpa only [id_eq,F,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf.continuous.measurable hV.measurableSet,hVU] using h
  ·exact hFc.continuousAt.le_comap
end J
section J
open Topology
open scoped ENNReal
lemma a0K
  {X:Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] {C:Set X} (hC:IsClosed C) :
  IsGδ {μ:ProbabilityMeasure X | (μ:Measure X) C=0}:=by
 have hsc:UpperSemicontinuous (fun μ:ProbabilityMeasure X=>(μ:Measure X) C):=
  upperSemicontinuous_iff_limsup_le.mpr (fun μ =>
   ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hC)
 have heq:{μ:ProbabilityMeasure X | (μ:Measure X) C=0} =
   ⋂ n:ℕ,{μ:ProbabilityMeasure X |
    (μ:Measure X) C<ENNReal.ofReal (1/(n+1:ℝ))}:=by
  ext μ
  simp only [mem_ofPred_eq,mem_iInter]
  constructor
  ·intro h n
   rw [h]
   exact ENNReal.ofReal_pos.mpr (by positivity)
  ·intro h
   apply le_antisymm _ zero_le
   have ht:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/(n+1:ℝ))) atTop (𝓝 0):=by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
     ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
   exact ge_of_tendsto' ht (fun n=>(h n).le)
 rw [heq]
 exact IsGδ.iInter_of_isOpen (fun n=>hsc.isOpen_preimage _)
lemma a0M
  {X:Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] {S:Set X} (hS:IsGδ S) :
  IsGδ {μ:ProbabilityMeasure X | (μ:Measure X) Sᶜ=0}:=by
 obtain ⟨U,hU,rfl⟩:=hS.eq_iInter_nat
 have heq:{μ:ProbabilityMeasure X | (μ:Measure X) (⋂ n,U n)ᶜ=0} =
   ⋂ n,{μ:ProbabilityMeasure X | (μ:Measure X) (U n)ᶜ=0}:=by
  ext μ
  simp only [mem_ofPred_eq,mem_iInter,compl_iInter,measure_iUnion_null_iff]
 rw [heq]
 exact IsGδ.iInter (fun n=>a0K (hU n).isClosed_compl)
end J
section J
open TopologicalSpace Topology
set_option maxHeartbeats 480000 in
lemma bab (X:Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
 let nE (Ω:Type) [TopologicalSpace Ω] [MeasurableSpace Ω]
   [OpensMeasurableSpace Ω]:Prop:=
  PolishSpace (ProbabilityMeasure Ω)∧BorelSpace (ProbabilityMeasure Ω)
 nE X:=by
 intro nE
 classical
 cases isEmpty_or_nonempty X with
 | inl hX=>exact ⟨Ks X,P5 X⟩
 | inr hX =>
  let:MetricSpace X:=metrizableSpaceMetric X
  obtain ⟨f,hf⟩:=Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=X)
  have hfm:MeasurableEmbedding f:=hf.continuous.measurableEmbedding hf.injective
  let:BorelSpace (ProbabilityMeasure (ℕ->unitInterval)):=P5 _
  let:PolishSpace (ProbabilityMeasure (ℕ->unitInterval)):=Ks _
  have hF:IsEmbedding (fun μ:ProbabilityMeasure X=>μ.map hfm.measurable.aemeasurable):=
   a0J hf hfm
  have hr:IsGδ (range (fun μ:ProbabilityMeasure X=>μ.map hfm.measurable.aemeasurable)):=by
   rw [anU hfm]
   exact a0M (a0L hf)
  let:PolishSpace (range (fun μ:ProbabilityMeasure X=>μ.map hfm.measurable.aemeasurable)):=
   bac hr
  have hp:PolishSpace (ProbabilityMeasure X):=hF.toHomeomorph.isClosedEmbedding.polishSpace
  refine ⟨hp,?_⟩
  have hlo:(inferInstance:MeasurableSpace (ProbabilityMeasure X)) ≤
    borel (ProbabilityMeasure X):=by
   have h: @Measurable (ProbabilityMeasure X) (Measure X)
     (borel (ProbabilityMeasure X)) inferInstance (fun μ=>(μ:Measure X)):=by
    let:MeasurableSpace (ProbabilityMeasure X):=borel (ProbabilityMeasure X)
    let:BorelSpace (ProbabilityMeasure X):=⟨rfl⟩
    exact alm continuous_id
   exact h.comap_le
  have hup:borel (ProbabilityMeasure X) ≤
    (inferInstance:MeasurableSpace (ProbabilityMeasure X)):=by
   rw [hF.eq_induced,borel_comap,← BorelSpace.measurable_eq]
   exact (Xq hfm.measurable).comap_le
  exact ⟨le_antisymm hlo hup⟩
end J
section J
open Metric
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma aMB
  {X Y:Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
  (A:Set X) (f:X->Y) (r:ℕ->ℝ≥0∞) (hr:Tendsto r atTop (𝓝 0))
  (T:ℕ->ℕ->Set X) (hT: ∀ n k,ediam (T n k)≤r n)
  (ay: ∀ n,A ⊆ ⋃ k,T n k) (y:Y) :
  (μH[0]:Measure X) (A∩f ⁻¹' {y}) ≤
   liminf (fun n => ∑' k,if y∈closure (f '' T n k) then (1:ℝ≥0∞) else 0) atTop:=by
 classical
 let I (n:ℕ):={k:ℕ | (A∩f ⁻¹' {y}∩T n k).Nonempty}
 let S (n:ℕ) (k:I n):=A∩f ⁻¹' {y}∩T n k.val
 have hS: ∀ n k,ediam (S n k)≤r n:=fun n k =>
  (ediam_mono inter_subset_right).trans (hT n k.val)
 have eE: ∀ n,A∩f ⁻¹' {y} ⊆ ⋃ k:I n,S n k:=by
  intro n x hx
  obtain ⟨k,hk⟩:=mem_iUnion.mp (ay n hx.1)
  exact mem_iUnion.mpr ⟨⟨k,⟨x,hx,hk⟩⟩,hx,hk⟩
 have h:=Measure.hausdorffMeasure_le_liminf_tsum 0 (A∩f ⁻¹' {y}) r hr S
  (.of_forall hS) (.of_forall eE)
 simp only [ENNReal.rpow_zero] at h
 apply h.trans
 apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
 apply Eventually.of_forall
 intro n
 rw [show (∑' _:I n,(1:ℝ≥0∞)) = ∑' k,(I n).indicator (fun _=>(1:ℝ≥0∞)) k from
  tsum_subtype (I n) (fun _=>(1:ℝ≥0∞))]
 apply ENNReal.tsum_le_tsum
 intro k
 simp only [indicator_apply]
 split_ifs with hk hy
 ·exact le_rfl
 ·obtain ⟨x,hx,hxT⟩:=hk
  have aPa:f x=y:=hx.2
  exact False.elim (hy (subset_closure ⟨x,hxT,aPa⟩))
 ·exact zero_le
 ·exact zero_le
lemma aX9 {X:Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (S:Set X) :
  (⨆ _:S.Nonempty,ediam S)=ediam S:=by
 rcases S.eq_empty_or_nonempty with rfl | hS
 ·simp
 ·simp only [iSup_pos hS]
lemma aFE {X:Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (A:Set X) (hA:(μH[1]:Measure X) A < ∞)
  (r ε:ℝ≥0∞) (hr:0<r) (hε:0<ε) :
  ∃ T:ℕ->Set X,A ⊆ ⋃ k,T k∧(∀ k,ediam (T k)≤r) ∧
   (∑' k,ediam (T k))<(μH[1]:Measure X) A+ε:=by
 have hle:(⨅ (T:ℕ->Set X) (_:A ⊆ ⋃ k,T k) (_: ∀ k,ediam (T k)≤r),
   ∑' k,⨆ _:(T k).Nonempty,ediam (T k) ^ (1:ℝ))≤(μH[1]:Measure X) A:=by
  rw [Measure.hausdorffMeasure_apply]
  exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
 have hlt:=hle.trans_lt (ENNReal.lt_add_right hA.ne hε.ne')
 simp only [iInf_lt_iff] at hlt
 obtain ⟨T,hc,hd,bE⟩:=hlt
 refine ⟨T,hc,hd,?_⟩
 simpa only [ENNReal.rpow_one,aX9] using bE
end J
section J
open Metric
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 480000 in
lemma a2C
  {X:Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (A:Set X) (hA:(μH[1]:Measure X) A < ∞)
  (L:ℝ≥0) (f:X->ℝ) (hf:LipschitzWith L f) :
  (∫⁻ y,(μH[0]:Measure X) (A∩f ⁻¹' {y})) ≤
   (L:ℝ≥0∞)*(μH[1]:Measure X) A:=by
 let ε:ℕ->ℝ≥0∞:=fun n=>ENNReal.ofReal (1/(n+1:ℝ))
 have hε: ∀ n,0<ε n:=fun n=>ENNReal.ofReal_pos.mpr (by positivity)
 have uA:Tendsto ε atTop (𝓝 0):=by
  simpa only [ε,ENNReal.ofReal_zero,Function.comp_def] using
   ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
 choose T ay eT bE using fun n =>
  aFE A hA (ε n) (ε n) (hε n) (hε n)
 let g:ℕ->ℝ->ℝ≥0∞:=fun n y =>
  ∑' k,if y∈closure (f '' T n k) then 1 else 0
 have hgm: ∀ n,Measurable (g n):=by
  intro n
  apply Measurable.tsum
  intro k
  exact Measurable.ite isClosed_closure.measurableSet measurable_const measurable_const
 have GJ: ∀ n,(∫⁻ y,g n y) ≤
   (L:ℝ≥0∞)*((μH[1]:Measure X) A+ε n):=by
  intro n
  calc
   (∫⁻ y,g n y) = ∑' k,volume (closure (f '' T n k)):=by
    rw [show g n=fun y => ∑' k,(closure (f '' T n k)).indicator
     (fun _=>(1:ℝ≥0∞)) y by rfl]
    rw [lintegral_tsum (fun k=> measurable_const.indicator
     isClosed_closure.measurableSet |>.aemeasurable)]
    simp only [lintegral_indicator isClosed_closure.measurableSet,lintegral_one,
     Measure.restrict_apply_univ]
   _ ≤ ∑' k,(L:ℝ≥0∞)*ediam (T n k):=by
    apply ENNReal.tsum_le_tsum
    intro k
    exact (Real.volume_le_diam _).trans ((ediam_closure _).le.trans (hf.ediam_image_le _))
   _=(L:ℝ≥0∞) * ∑' k,ediam (T n k):=ENNReal.tsum_mul_left
   _≤(L:ℝ≥0∞)*((μH[1]:Measure X) A+ε n):=by
    gcongr
    exact (bE n).le
 have hb:(∫⁻ y,(μH[0]:Measure X) (A∩f ⁻¹' {y})) ≤
   liminf (fun n => ∫⁻ y,g n y) atTop:=
  (lintegral_mono (aMB A f ε uA T eT ay)).trans
   (lintegral_liminf_le hgm)
 apply hb.trans
 have ht:Tendsto (fun n=>(L:ℝ≥0∞)*((μH[1]:Measure X) A+ε n)) atTop
   (𝓝 ((L:ℝ≥0∞)*(μH[1]:Measure X) A)):=by
  simpa only [add_zero] using
   ENNReal.Tendsto.const_mul (tendsto_const_nhds.add uA) (Or.inr ENNReal.coe_ne_top)
 rw [← ht.liminf_eq]
 exact liminf_le_liminf (.of_forall GJ)
end J
section J
open scoped ENNReal
lemma aga {X:Type} [EMetricSpace X]
  [MeasurableSpace X] [BorelSpace X] (F:Finset X) :
  (μH[0]:Measure X) (F:Set X)=F.card:=by
 rw [← sum_measure_singleton]
 simp only [Measure.hausdorffMeasure_zero_singleton,Finset.sum_const,nsmul_eq_mul,mul_one]
lemma aMA {X:Type} [EMetricSpace X]
  [MeasurableSpace X] [BorelSpace X] (A:Set X) :
  (μH[0]:Measure X) A=Measure.count A:=by
 classical
 by_cases hA:A.Finite
 ·rw [← hA.coe_toFinset,aga,Measure.count_apply_finset]
 ·have hA:A.Infinite:=hA
  rw [Measure.count_apply_infinite hA]
  apply top_unique
  apply le_of_tendsto' ENNReal.tendsto_nat_nhds_top
  intro n
  obtain ⟨F,hFA,hF⟩:=hA.exists_subset_card_eq n
  rw [← hF,← aga F]
  exact measure_mono hFA
end J
section J
open scoped ENNReal Classical
lemma a97 {X:Type} (S:Set X) :
 let pointCount {X:Type} (S:Set X):ℝ≥0∞:=
  ∑' x,if x∈S then 1 else 0
 let zG {X:Type} (S:Set X) (n:ℕ):Prop:=
  ∃ g:Fin n->X,Injective g ∧ ∀ i,g i∈S
 pointCount S = ⨆ n:ℕ,if zG S n then (n:ℝ≥0∞) else 0:=by
 intro pointCount zG
 classical
 apply le_antisymm
 ·unfold pointCount;rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let E:=F.filter (· ∈ S)
  let e:Fin (Fintype.card E) ≃ E:=(Fintype.equivFin E).symm
  have hw:zG S (Fintype.card E):=
   ⟨fun i=>(e i).val,Subtype.val_injective.comp e.injective,
    fun i=>(Finset.mem_filter.mp (e i).property).2⟩
  have hn:(Fintype.card E:ℝ≥0∞) ≤ ⨆ n:ℕ,
    if zG S n then (n:ℝ≥0∞) else 0:=
   (if_pos hw).symm.le.trans (le_iSup
    (fun n:ℕ=> if zG S n then (n:ℝ≥0∞) else 0) _)
  simpa only [Finset.sum_boole,Fintype.card_coe] using hn
 ·apply iSup_le
  intro n
  split_ifs with hn
  ·obtain ⟨g,hg,hS⟩:=hn
   calc
    (n:ℝ≥0∞) = ∑' i:Fin n,if g i∈S then (1:ℝ≥0∞) else 0:=by
     simp only [hS,ite_true,tsum_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    _≤pointCount S:=ENNReal.tsum_comp_le_tsum_of_injective hg
     (fun x=> if x∈S then (1:ℝ≥0∞) else 0)
  ·exact zero_le
lemma a96 {X:Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {S:Set X} (hS:MeasurableSet S) :
 let pointCount {X:Type} (S:Set X):ℝ≥0∞:=
  ∑' x,if x∈S then 1 else 0
 pointCount S=(μH[0]:Measure X) S:=by
 intro pointCount
 rw [aMA,Measure.count_apply hS]
 exact (tsum_subtype S (fun _=>(1:ℝ≥0∞))).symm.trans (ENNReal.tsum_set_one S)
lemma a6U {X:Type} [MetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ:Measure X) [SFinite μ]
  {A:Set X} (hA:AnalyticSet A):NullMeasurableSet A μ:=by
 have h:=XH μ.toFinite hA
 change EventuallyMeasurableSet _ (ae μ) A
 change EventuallyMeasurableSet _ (ae μ.toFinite) A at h
 rcases h with ⟨B,hB,hBA⟩
 refine ⟨B,hB,?_⟩
 simpa only [ae_toFinite] using hBA
set_option maxHeartbeats 480000 in
lemma asd {X Y:Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] {A:Set X} (hA:MeasurableSet A) {f:X->Y} (hf:Continuous f) (n:ℕ) :
 let zG {X:Type} (S:Set X) (n:ℕ):Prop:=
  ∃ g:Fin n->X,Injective g ∧ ∀ i,g i∈S
 AnalyticSet {y | zG (A∩f ⁻¹' {y}) n}:=by
 intro zG
 let C:Set ((Fin n->X) × Y):={p | Injective p.1 ∧
  (∀ i,p.1 i∈A) ∧ ∀ i,f (p.1 i)=p.2}
 have hci:MeasurableSet {p:(Fin n->X) × Y | Injective p.1}:=by
  simp only [Injective,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij:i=j
  ·simp only [hij,implies_true,ofPred_true,MeasurableSet.univ]
  ·simpa only [hij,imp_false,compl_ofPred] using
    (isClosed_eq (by fun_prop:Continuous (fun p:(Fin n->X) × Y=>p.1 i))
     (by fun_prop:Continuous (fun p:(Fin n->X) × Y=>p.1 j))).measurableSet.compl
 have hca:MeasurableSet {p:(Fin n->X) × Y | ∀ i,p.1 i∈A}:=by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i=>hA.preimage (by fun_prop))
 have hcf:MeasurableSet {p:(Fin n->X) × Y | ∀ i,f (p.1 i)=p.2}:=by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i=>(isClosed_eq
   (hf.comp (by fun_prop)) continuous_snd).measurableSet)
 have hc:MeasurableSet C:=hci.inter (hca.inter hcf)
 have heq:Prod.snd '' C={y | zG (A∩f ⁻¹' {y}) n}:=by
  ext y
  constructor
  ·rintro ⟨⟨g,y⟩,hg,rfl⟩
   exact ⟨g,hg.1,fun i=>⟨hg.2.1 i,hg.2.2 i⟩⟩
  ·rintro ⟨g,hg,bw⟩
   exact ⟨(g,y),⟨hg,(fun i=>(bw i).1),fun i=>(bw i).2⟩,rfl⟩
 rw [← heq]
 exact hc.analyticSet.image_of_continuous continuous_snd
lemma arL {X Y:Type} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] {A:Set X} (hA:MeasurableSet A) {f:X->Y} (hf:Continuous f) (μ:Measure Y) [SFinite μ] :
 AEMeasurable (fun y=>(μH[0]:Measure X) (A∩f ⁻¹' {y})) μ:=by
 let zG {X:Type} (S:Set X) (n:ℕ):Prop:=
  ∃ g:Fin n->X,Injective g ∧ ∀ i,g i∈S
 have heq:(fun y=>(μH[0]:Measure X) (A∩f ⁻¹' {y})) =
   fun y => ⨆ n:ℕ,if zG (A∩f ⁻¹' {y}) n then (n:ℝ≥0∞) else 0:=by
  funext y
  rw [← a96 (hA.inter (hf.measurable (measurableSet_singleton y))),
   a97]
 rw [heq]
 apply NullMeasurable.aemeasurable
 change @Measurable (NullMeasurableSpace Y μ) ℝ≥0∞ _ _ _
 apply Measurable.iSup
 intro n
 exact Measurable.ite (a6U μ
  (asd hA hf n)) measurable_const measurable_const
end J
section J
open scoped ENNReal NNReal
lemma a9P :
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 eM:=by
 intro eM
 intro A hA bj L f hf
 exact ⟨arL hA hf.continuous volume,
  a2C A bj L f hf⟩
end J
section J
open scoped unitInterval
lemma Ox (k:C(unitInterval,ℝ)) (t:unitInterval) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 0≤rm k t:=by
 intro rm
 dsimp only [rm,ContinuousMap.coe_mk]
 exact norm_nonneg _
lemma Nk (k:C(unitInterval,ℝ)) {s t:unitInterval} (hst:s≤t) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 k s≤rm k t:=by
 intro rm
 let F:C(unitInterval × unitInterval,ℝ):=
  ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
 have hh:=(F.curry t).norm_coe_le_norm s
 change ‖k (min t s)‖ ≤ rm k t at hh
 rw [min_eq_right hst,Real.norm_eq_abs] at hh
 exact (le_abs_self _).trans hh
lemma Ow (k:C(unitInterval,ℝ)) (hk: ∀ u,0≤k u) {t:unitInterval} {c:ℝ} (hc:0≤c) (h: ∀ u≤t,k u≤c) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 rm k t≤c:=by
 intro rm
 apply (ContinuousMap.norm_le _ hc).mpr
 intro u
 change ‖k (min t u)‖ ≤ c
 rw [Real.norm_eq_abs,abs_of_nonneg (hk _)]
 exact h _ (min_le_left _ _)
lemma YS (k:C(unitInterval,ℝ)) (hk: ∀ u,0≤k u) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 Monotone (rm k):=by
 intro rm
 intro s t hst
 exact Ow k hk (Ox k t)
  (fun u hu=>Nk k (hu.trans hst))
lemma bd4 (k:C(unitInterval,ℝ)) (hk: ∀ u,0≤k u) {s t:unitInterval} (hst:s≤t) (heq: ∀ u∈Icc s t,k u=k s) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 rm k s=rm k t:=by
 intro rm
 apply le_antisymm (YS k hk hst)
 apply Ow k hk (Ox k s)
 intro u hut
 by_cases hus:u≤ s
 ·exact Nk k hus
 ·rw [heq u ⟨le_of_not_ge hus,hut⟩]
  exact Nk k le_rfl
end J
section J
open Metric
open scoped unitInterval
variable {X:Type} [MetricSpace X]
variable {a b:unitInterval}
lemma QS (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {t:unitInterval} (ht:t≤a) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 oh g a b hab heq t=g t:=by
 intro oh
 simp [oh,ht.trans hab,min_eq_left ht]
lemma Cf (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {t:unitInterval} (ht:t∈Icc a b) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 oh g a b hab heq t=g a:=by
 intro oh
 simp [oh,ht.2,min_eq_right ht.1]
lemma Fp (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {t:unitInterval} (ht:b≤t) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 oh g a b hab heq t=g t:=by
 intro oh
 have Cf (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {t:unitInterval} (ht:t∈Icc a b):oh g a b hab heq t=g a:=Cf (g:=g) (hab:=hab) (heq:=heq) (t:=t) (ht:=ht)
 rcases ht.eq_or_lt with rfl | ht
 ·simpa only [Cf g hab heq ⟨hab,le_rfl⟩] using heq
 ·simp [oh,ht.not_ge]
set_option maxHeartbeats 480000 in
lemma ado (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {s t:unitInterval} (hst:s≤t) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 oh g a b hab heq s=oh g a b hab heq t ∨
  ∃ u∈Icc s t,∃ v∈Icc s t,
   oh g a b hab heq s=g u∧oh g a b hab heq t=g v:=by
 intro oh
 by_cases hsa:s≤a
 ·have hs:=QS g hab heq hsa
  by_cases hta:t≤a
  ·exact Or.inr ⟨s,⟨le_rfl,hst⟩,t,⟨hst,le_rfl⟩,hs,
    QS g hab heq hta⟩
  by_cases htb:t≤b
  ·exact Or.inr ⟨s,⟨le_rfl,hst⟩,a,⟨hsa,le_of_not_ge hta⟩,hs,
    Cf g hab heq ⟨le_of_not_ge hta,htb⟩⟩
  ·exact Or.inr ⟨s,⟨le_rfl,hst⟩,t,⟨hst,le_rfl⟩,hs,
    Fp g hab heq (le_of_not_ge htb)⟩
 by_cases hsb:s≤b
 ·have hs:=Cf g hab heq ⟨le_of_not_ge hsa,hsb⟩
  by_cases htb:t≤b
  ·exact Or.inl (hs.trans (Cf g hab heq
    ⟨(le_of_not_ge hsa).trans hst,htb⟩).symm)
  ·exact Or.inr ⟨b,⟨hsb,le_of_not_ge htb⟩,t,⟨hst,le_rfl⟩,
    hs.trans heq,Fp g hab heq (le_of_not_ge htb)⟩
 ·exact Or.inr ⟨s,⟨le_rfl,hst⟩,t,⟨hst,le_rfl⟩,
   Fp g hab heq (le_of_not_ge hsb),
   Fp g hab heq ((le_of_not_ge hsb).trans hst)⟩
lemma bi1 {s t u v:unitInterval}
  (hu:u∈Icc s t) (hv:v∈Icc s t):dist u v≤dist s t:=by
 change |(u:ℝ) - v| ≤ |(s:ℝ) - t|
 have ahU:(s:ℝ)≤u:=hu.1
 have bkB:(u:ℝ)≤t:=hu.2
 have ahV:(s:ℝ)≤v:=hv.1
 have U5:(v:ℝ)≤t:=hv.2
 rw [abs_of_nonpos (show (s:ℝ) - t≤0 by linarith)]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
end J
section J
open Topology Metric
open scoped UniformConvergence unitInterval
variable {X:Type} [MetricSpace X]
lemma a5x (f:C(unitInterval,X)) :
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 f∈wx f:=by
 intro wx
 exact ⟨rfl,rfl,Subset.rfl,fun _ _ h=>h⟩
lemma aZ9 (f:C(unitInterval,X)) :
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 IsClosed (wx f):=by
 intro wx
 have hc:IsClosed {g:C(unitInterval,X) | range g⊆range f}:=by
  simp only [range_subset_iff]
  simp only [ofPred_forall]
  exact isClosed_iInter fun t=>(isCompact_range f.continuous).isClosed.preimage
   (continuous_eval_const t)
 have hm:IsClosed {g:C(unitInterval,X) |
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}:=by
  simp only [ofPred_forall]
  exact isClosed_iInter fun ε=> isClosed_iInter fun δ=> isClosed_iInter fun _ =>
   isClosed_iInter fun s=> isClosed_iInter fun t=> isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
 exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
  ((isClosed_eq (continuous_eval_const 1) continuous_const).inter (hc.inter hm))
lemma azH (f:C(unitInterval,X)) :
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 Equicontinuous (fun g:wx f=>((g:C(unitInterval,X)):unitInterval->X)):=by
 intro wx
 intro x
 rw [Metric.equicontinuousAt_iff]
 intro ε hε
 obtain ⟨δ,hδ,eY⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by linarith)
 refine ⟨δ/2,by linarith,?_⟩
 intro y hy g
 have hh:=g.property.2.2.2 (ε/2) (δ/2)
  (fun s t hst=>(eY (lt_of_le_of_lt hst (by linarith))).le) x y
  (by simpa only [dist_comm] using hy.le)
 exact hh.trans_lt (by linarith)
lemma a0t [CompleteSpace X] (f:C(unitInterval,X)) :
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 IsCompact (wx f):=by
 intro wx
 have ay: ⋃₀ {K:Set unitInterval | IsCompact K}=univ:=by
  exact eq_univ_of_forall fun z=> mem_sUnion.mpr ⟨{z},isCompact_singleton,mem_singleton z⟩
 let:T2Space (unitInterval →ᵤ[{K:Set unitInterval | IsCompact K}] X):=
  UniformOnFun.t2Space_of_covering ay
 have he:IsClosedEmbedding
   (UniformOnFun.ofFun {K:Set unitInterval | IsCompact K} ∘
    (fun g:C(unitInterval,X)=>(g:unitInterval->X))):=
  ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
 have hc:=ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
  (fun K hK=>hK) he (fun K _=>(azH f).equicontinuousOn K)
  (fun _ _ z _=>⟨range f,isCompact_range f.continuous,fun g hg =>
   hg.2.2.1 (mem_range_self z)⟩)
 rwa [(aZ9 f).closure_eq] at hc
set_option maxHeartbeats 480000 in
lemma azI (f g:C(unitInterval,X)) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 ∀ (hg:g∈wx f) {a b:unitInterval} (hab:a≤b) (heq:g a=g b),oh g a b hab heq∈wx f:=by
 intro oh wx hg a b hab heq
 have ado (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {s t:unitInterval} (hst:s≤t):oh g a b hab heq s=oh g a b hab heq t ∨ ∃ u∈Icc s t,∃ v∈Icc s t,oh g a b hab heq s=g u∧oh g a b hab heq t=g v:=ado (g:=g) (hab:=hab) (heq:=heq) (s:=s) (t:=t) (hst:=hst)
 refine ⟨(QS g hab heq bot_le).trans hg.1,
  (Fp g hab heq le_top).trans hg.2.1,?_,?_⟩
 ·rintro z ⟨t,rfl⟩
  by_cases ht:t≤b
  ·change (Iic b).piecewise (fun t=>g (min t a)) g t∈range f
   simpa only [Set.piecewise,mem_Iic,ht,↓reduceIte] using hg.2.2.1 (mem_range_self (min t a))
  ·change (Iic b).piecewise (fun t=>g (min t a)) g t∈range f
   simpa only [Set.piecewise,mem_Iic,ht,↓reduceIte] using hg.2.2.1 (mem_range_self t)
 ·intro ε δ eY s t hst
  have hε:0≤ε:=by
   have hh:=eY s s
   by_cases hδ:0≤δ
   ·simpa using hh (by simpa using hδ)
   ·exact False.elim (hδ (dist_nonneg.trans hst))
  wlog rP:s≤t generalizing s t
  ·simpa only [dist_comm] using this t s (by simpa only [dist_comm] using hst) (le_of_not_ge rP)
  rcases ado g hab heq rP with vQ | ⟨u,hu,v,hv,hsu,htv⟩
  ·simpa only [vQ,dist_self] using hε
  ·rw [hsu,htv]
   exact hg.2.2.2 ε δ eY u v ((bi1 hu hv).trans hst)
end J
section J
open Metric Bornology
open scoped unitInterval NNReal
variable {X:Type} [MetricSpace X]
lemma XW (S:Set unitInterval) (g:C(unitInterval,X)) :
  IsBounded (g '' S):=
 (isCompact_range g.continuous).isBounded.subset (image_subset_range g S)
lemma amE (S:Set unitInterval) (g h:C(unitInterval,X)) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 qg S g≤qg S h+2*dist g h:=by
 intro qg
 apply diam_le_of_forall_dist_le (by unfold qg;positivity)
 rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
 have h₁:=ContinuousMap.dist_apply_le_dist (f:=g) (g:=h) s
 have h₂:=ContinuousMap.dist_apply_le_dist (f:=g) (g:=h) t
 have h₃:=dist_le_diam_of_mem (XW S h)
  (mem_image_of_mem h hs) (mem_image_of_mem h ht)
 have bkP:=dist_triangle (g s) (h s) (g t)
 have aX7:=dist_triangle (h s) (h t) (g t)
 rw [dist_comm (h t) (g t)] at aX7
 dsimp [qg] at *
 linarith
lemma a2A (S:Set unitInterval) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 LipschitzWith 2 (qg (X:=X) S):=by
 intro qg
 apply LipschitzWith.of_dist_le_mul
 intro g h
 rw [Real.dist_eq]
 have h₁:=amE S g h
 have h₂:=amE S h g
 rw [dist_comm h g] at h₂
 change |qg S g - qg S h| ≤ 2*dist g h
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma axd (S:Set unitInterval) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 Continuous (qg (X:=X) S):=by
 intro qg
 exact (a2A S).continuous
set_option maxHeartbeats 480000 in
lemma a7Z (g:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) (heq:g a=g b) (s t:unitInterval) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 qg (Icc s t) (oh g a b hab heq)≤qg (Icc s t) g:=by
 intro oh qg
 have ado (g:C(unitInterval,X)) (hab:a≤b) (heq:g a=g b) {s t:unitInterval} (hst:s≤t):oh g a b hab heq s=oh g a b hab heq t ∨ ∃ u∈Icc s t,∃ v∈Icc s t,oh g a b hab heq s=g u∧oh g a b hab heq t=g v:=ado (g:=g) (hab:=hab) (heq:=heq) (s:=s) (t:=t) (hst:=hst)
 apply diam_le_of_forall_dist_le Metric.diam_nonneg
 rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
 wlog huv:u≤v generalizing u v
 ·simpa only [dist_comm] using this v hv u hu (le_of_not_ge huv)
 rcases ado g hab heq huv with vQ | ⟨p,hp,q,hq,hup,hvq⟩
 ·simpa only [vQ,dist_self] using (Metric.diam_nonneg (s:=g '' Icc s t))
 ·rw [hup,hvq]
  exact dist_le_diam_of_mem (XW (Icc s t) g)
   (mem_image_of_mem g ⟨hu.1.trans hp.1,hp.2.trans hv.2⟩)
   (mem_image_of_mem g ⟨hu.1.trans hq.1,hq.2.trans hv.2⟩)
end J
section J
open Metric TopologicalSpace
open scoped unitInterval
variable {X:Type} [MetricSpace X]
lemma akt (n:ℕ) (g:C(unitInterval,X)) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 0≤uH n g:=by
 intro qg tz uH
 exact mul_nonneg (by positivity) (le_min zero_le_one Metric.diam_nonneg)
lemma aks (n:ℕ) (g:C(unitInterval,X)) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 uH n g≤(1/2:ℝ)^n:=by
 intro qg tz uH
 exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)
lemma apL (g:C(unitInterval,X)) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 Summable (fun n=>uH n g):=by
 intro qg tz uH
 exact Summable.of_nonneg_of_le (fun n=>akt n g)
  (fun n=>aks n g) summable_geometric_two
lemma axb :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 let Il {X:Type} [MetricSpace X] (g:C(unitInterval,X)):ℝ:=
  ∑' n,uH n g
 Continuous (Il (X:=X)):=by
 intro qg tz uH Il
 apply continuous_tsum (fun n=>continuous_const.mul
  (continuous_const.min (axd (tz n)))) summable_geometric_two
 intro n g
 change ‖uH n g‖ ≤ (1/2:ℝ)^n
 rw [Real.norm_eq_abs,abs_of_nonneg (akt n g)]
 exact aks n g
set_option maxHeartbeats 480000 in
lemma a3c (g:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) (heq:g a=g b) :
 let oh {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a b:unitInterval)
   (hab:a≤b) (heq:g a=g b):C(unitInterval,X):={
  toFun:=(Iic b).piecewise (fun t=>g (min t a)) g
  continuous_toFun:=by
   apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
    g.continuous
   intro t ht
   have ht':t=b:=by
    have h:=frontier_Iic_subset b ht
    simpa only [mem_singleton_iff] using h
   subst t
   change g (min b a)=g b
   simpa only [min_eq_right hab] using heq}
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 let Il {X:Type} [MetricSpace X] (g:C(unitInterval,X)):ℝ:=
  ∑' n,uH n g
 ∀ (gf: ∃ n,tz n⊆Icc a b ∧
   0<qg (tz n) g),Il (oh g a b hab heq)<Il g:=by
 intro oh qg tz uH Il gf
 obtain ⟨n,aq,hn⟩:=gf
 have hle: ∀ k,uH k (oh g a b hab heq) ≤
   uH k g:=by
  intro k
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact min_le_min_left 1 (a7Z g hab heq _ _)
 have hz:qg (tz n) (oh g a b hab heq)=0:=by
  apply le_antisymm _ Metric.diam_nonneg
  apply diam_le_of_forall_dist_le le_rfl
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [Cf g hab heq (aq hu),
   Cf g hab heq (aq hv),dist_self]
 have hlt:uH n (oh g a b hab heq)<uH n g:=by
  unfold uH
  rw [hz,min_eq_right zero_le_one,mul_zero]
  exact mul_pos (by positivity) (lt_min zero_lt_one hn)
 exact Summable.tsum_lt_tsum hle hlt (apL _) (apL _)
lemma aDd [CompleteSpace X] (f:C(unitInterval,X)) :
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 let Il {X:Type} [MetricSpace X] (g:C(unitInterval,X)):ℝ:=
  ∑' n,uH n g
 ∃ g∈wx f,∀ h∈wx f,Il g≤Il h:=by
 intro wx qg tz uH Il
 exact (a0t f).exists_isMinOn ⟨f,a5x f⟩
  axb.continuousOn
lemma acQ {a b:unitInterval} (hab:a<b) :
  Icc a b⊆closure (Ioo a b∩range (denseSeq unitInterval)):=by
 have aq:Ioo a b⊆closure (Ioo a b∩range (denseSeq unitInterval)):=by
  intro t ht
  apply isOpen_Ioo.inter_closure
  exact ⟨ht,(denseRange_denseSeq unitInterval) t⟩
 simpa only [closure_Ioo hab.ne,closure_closure] using closure_mono aq
set_option maxHeartbeats 480000 in
lemma a6g (g:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) (hnc: ∃ u∈Icc a b,g u≠g a) :
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 ∃ n,tz n⊆Icc a b∧0<qg (tz n) g:=by
 intro qg tz
 have hlt:a<b:=hab.lt_of_ne (by
  intro he
  subst b
  obtain ⟨u,hu,hne⟩:=hnc
  exact hne (congrArg g (le_antisymm hu.2 hu.1)))
 let D:=Ioo a b∩range (denseSeq unitInterval)
 have na:Icc a b⊆closure D:=acQ hlt
 have hD:D.Nonempty:=by
  obtain ⟨t,ht,htr⟩:=(denseRange_denseSeq unitInterval).inter_open_nonempty
   (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hlt)
  exact ⟨t,ht,htr⟩
 obtain ⟨c,hc⟩:=hD
 have hne: ∃ s∈D,∃ t∈D,g s≠g t:=by
  by_contra! g5
  have heq:closure D⊆{t | g t=g c}:=by
   apply closure_minimal _ (isClosed_eq g.continuous continuous_const)
   exact fun t ht=>g5 t ht c hc
  obtain ⟨u,hu,hnu⟩:=hnc
  exact hnu ((heq (na hu)).trans (heq (na ⟨le_rfl,hab⟩)).symm)
 obtain ⟨s,hs,t,ht,hst⟩:=hne
 wlog s7:s≤t generalizing s t
 ·exact this t ht s hs hst.symm (le_of_not_ge s7)
 obtain ⟨i,rfl⟩:=hs.2
 obtain ⟨j,rfl⟩:=ht.2
 refine ⟨Nat.pair i j,?_,?_⟩
 ·simp only [tz,Nat.unpair_pair]
  exact Icc_subset_Icc hs.1.1.le ht.1.2.le
 ·change 0<Metric.diam (g '' tz (Nat.pair i j))
  apply Metric.diam_pos _ (XW _ _)
  refine ⟨g (denseSeq unitInterval i),?_,g (denseSeq unitInterval j),?_,hst⟩
  ·exact mem_image_of_mem g (by simpa only [tz,Nat.unpair_pair,mem_Icc] using And.intro le_rfl s7)
  ·exact mem_image_of_mem g (by simpa only [tz,Nat.unpair_pair,mem_Icc] using And.intro s7 le_rfl)
lemma aDe [CompleteSpace X] (f:C(unitInterval,X)) :
 let wx {X:Type} [MetricSpace X] (f:C(unitInterval,X)):Set C(unitInterval,X):=
  {g | g 0=f 0∧g 1=f 1∧range g⊆range f ∧
   ∀ ε δ:ℝ,(∀ s t:unitInterval,dist s t≤δ->dist (f s) (f t)≤ε) →
    ∀ s t:unitInterval,dist s t≤δ->dist (g s) (g t)≤ε}
 ∃ g∈wx f,∀ a b:unitInterval,a≤b->g a=g b →
   ∀ u∈Icc a b,g u=g a:=by
 intro wx
 let qg {X:Type} [MetricSpace X] (S:Set unitInterval) (g:C(unitInterval,X)):ℝ:=
  Metric.diam (g '' S)
 let tz (n:ℕ):Set unitInterval:=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
 let uH {X:Type} [MetricSpace X] (n:ℕ) (g:C(unitInterval,X)):ℝ:=
  (1/2:ℝ)^n*min 1 (qg (tz n) g)
 obtain ⟨g,hg,lv⟩:=aDd f
 refine ⟨g,hg,?_⟩
 intro a b hab heq
 by_contra! aI
 have gf:=a3c g hab heq (a6g g hab aI)
 exact gf.not_ge (lv _ (azI f g hg hab heq))
lemma I3 (g:C(unitInterval,X)) (a t:unitInterval) :
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 0≤yq g a t:=by
 intro yq
 exact le_min zero_le_one infDist_nonneg
lemma bav (g:C(unitInterval,X)) (a t:unitInterval) :
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 yq g a t≤1:=by
 intro yq
 exact min_le_left _ _
lemma bau (g:C(unitInterval,X)) {a t:unitInterval} (ht:t≤a) :
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 yq g a t=0:=by
 intro yq
 change min 1 (infDist (g t) (g '' Iic a))=0
 rw [infDist_zero_of_mem (mem_image_of_mem g ht),min_eq_right zero_le_one]
lemma baw (g:C(unitInterval,X)) (jx: ∀ s t:unitInterval,s≤t->g s=g t -> ∀ u∈Icc s t,g u=g s) {a t:unitInterval} (hat:a≤t) (hne:g a≠g t) :
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 0<yq g a t:=by
 intro yq
 apply lt_min zero_lt_one
 have hc:IsClosed (g '' Iic a):=(isClosed_Iic.isCompact.image g.continuous).isClosed
 rw [← infDist_pos_iff_notMem_closure (s:=g '' Iic a) ⟨g 0,mem_image_of_mem g (show (0:unitInterval)≤a from bot_le)⟩,hc.closure_eq]
 rintro ⟨u,hu,heq⟩
 exact hne ((jx u t (hu.trans hat) heq a ⟨hu,hat⟩).trans heq)
lemma bay (g:C(unitInterval,X)) {a t:unitInterval} (ht:t≤a) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 rm (yq g a) t=0:=by
 intro rm yq
 apply le_antisymm _ (Ox _ _)
 exact Ow _ (I3 g a) le_rfl
  (fun u hu=>(bau g (hu.trans ht)).le)
lemma bax (g:C(unitInterval,X)) (jx: ∀ s t:unitInterval,s≤t->g s=g t -> ∀ u∈Icc s t,g u=g s) (a:unitInterval) {s t:unitInterval} (hst:s≤t) (heq:g s=g t) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 rm (yq g a) s=rm (yq g a) t:=by
 intro rm yq
 apply bd4 _ (I3 g a) hst
 intro u hu
 change min 1 (infDist (g u) _)=min 1 (infDist (g s) _)
 rw [jx s t hst heq u hu]
lemma ayo (g:C(unitInterval,X)) {s t:unitInterval}
  (hst:s<t) (hne:g s≠g t) :
  ∃ n,s<denseSeq unitInterval n∧denseSeq unitInterval n<t ∧
   g (denseSeq unitInterval n)≠g t:=by
 by_contra! g5
 have hd:Ioo s t∩range (denseSeq unitInterval)⊆{u | g u=g t}:=by
  rintro u ⟨hu,n,rfl⟩
  exact g5 n hu.1 hu.2
 have au:IsClosed {u | g u=g t}:=isClosed_eq g.continuous continuous_const
 exact hne (closure_minimal hd au (acQ hst ⟨le_rfl,hst.le⟩))
lemma akv (g:C(unitInterval,X)) (n:ℕ) (t:unitInterval) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 0≤wy g n t:=by
 intro rm yq wy
 exact mul_nonneg (by positivity) (Ox _ _)
lemma aku (g:C(unitInterval,X)) (n:ℕ) (t:unitInterval) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 wy g n t≤(1/2:ℝ)^n:=by
 intro rm yq wy
 apply (mul_le_mul_of_nonneg_left _ (by positivity)).trans_eq (mul_one _)
 exact Ow _ (I3 _ _) zero_le_one
  (fun u _=>bav _ _ u)
lemma OP (g:C(unitInterval,X)) (t:unitInterval) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 Summable (fun n=>wy g n t):=by
 intro rm yq wy
 exact Summable.of_nonneg_of_le (fun n=>akv g n t)
  (fun n=>aku g n t) summable_geometric_two
lemma a3f (g:C(unitInterval,X)) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 let ye {X:Type} [MetricSpace X] (g:C(unitInterval,X)):C(unitInterval,ℝ):={
  toFun t:=∑' n,wy g n t
  continuous_toFun:=by
   apply continuous_tsum (fun n=>(wy g n).continuous) summable_geometric_two
   intro n t
   rw [Real.norm_eq_abs,abs_of_nonneg (akv g n t)]
   exact aku g n t}
 Monotone (ye g):=by
 intro rm yq wy ye
 intro s t hst
 exact Summable.tsum_le_tsum
  (fun n=> mul_le_mul_of_nonneg_left
   (YS _ (I3 _ _) hst) (by positivity))
  (OP g s) (OP g t)
lemma a3d (g:C(unitInterval,X)) (jx: ∀ s t:unitInterval,s≤t->g s=g t -> ∀ u∈Icc s t,g u=g s) {s t:unitInterval} (heq:g s=g t) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 let ye {X:Type} [MetricSpace X] (g:C(unitInterval,X)):C(unitInterval,ℝ):={
  toFun t:=∑' n,wy g n t
  continuous_toFun:=by
   apply continuous_tsum (fun n=>(wy g n).continuous) summable_geometric_two
   intro n t
   rw [Real.norm_eq_abs,abs_of_nonneg (akv g n t)]
   exact aku g n t}
 ye g s=ye g t:=by
 intro rm yq wy ye
 wlog hst:s≤t generalizing s t
 ·exact (this heq.symm (le_of_not_ge hst)).symm
 apply tsum_congr
 intro n
 change (1/2:ℝ)^n*_=(1/2:ℝ)^n*_
 rw [bax g jx _ hst heq]
set_option maxHeartbeats 480000 in
lemma akw (g:C(unitInterval,X)) (jx: ∀ s t:unitInterval,s≤t->g s=g t -> ∀ u∈Icc s t,g u=g s) {s t:unitInterval} (hst:s≤t) (hne:g s≠g t) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 let ye {X:Type} [MetricSpace X] (g:C(unitInterval,X)):C(unitInterval,ℝ):={
  toFun t:=∑' n,wy g n t
  continuous_toFun:=by
   apply continuous_tsum (fun n=>(wy g n).continuous) summable_geometric_two
   intro n t
   rw [Real.norm_eq_abs,abs_of_nonneg (akv g n t)]
   exact aku g n t}
 ye g s<ye g t:=by
 intro rm yq wy ye
 have hlt:s<t:=lt_of_le_of_ne hst (fun h=>hne (congrArg g h))
 obtain ⟨n,hsn,hnt,Ao⟩:=ayo g hlt hne
 have hle: ∀ k,wy g k s≤wy g k t:=
  fun k=> mul_le_mul_of_nonneg_left
   (YS _ (I3 _ _) hst) (by positivity)
 have pZ:wy g n s<wy g n t:=by
  change (1/2:ℝ)^n*_<(1/2:ℝ)^n*_
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [bay g hsn.le]
  exact (baw g jx hnt.le Ao).trans_le (Nk _ le_rfl)
 exact Summable.tsum_lt_tsum hle pZ
  (OP g s) (OP g t)
lemma a3e (g:C(unitInterval,X)) (jx: ∀ s t:unitInterval,s≤t->g s=g t -> ∀ u∈Icc s t,g u=g s) (s t:unitInterval) :
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 let ye {X:Type} [MetricSpace X] (g:C(unitInterval,X)):C(unitInterval,ℝ):={
  toFun t:=∑' n,wy g n t
  continuous_toFun:=by
   apply continuous_tsum (fun n=>(wy g n).continuous) summable_geometric_two
   intro n t
   rw [Real.norm_eq_abs,abs_of_nonneg (akv g n t)]
   exact aku g n t}
 ye g s=ye g t ↔ g s=g t:=by
 intro rm yq wy ye
 constructor
 ·intro h
  by_contra hne
  rcases le_total s t with hst | hts
  ·exact (akw g jx hst hne).ne h
  ·exact (akw g jx hts (Ne.symm hne)).ne h.symm
 ·exact a3d g jx
end J
section J
open scoped unitInterval
set_option maxHeartbeats 480000 in
lemma beL {X:Type} [TopologicalSpace X]
  (g:C(unitInterval,X)) (q:C(unitInterval,ℝ)) (aSh:Monotone q)
  (qZ: ∀ s t,q s=q t ↔ g s=g t) (hne:g 0≠g 1) :
  ∃ β:Path (g 0) (g 1),Injective β∧range β⊆range g:=by
 let e:unitInterval->range q:=fun t=>⟨q t,mem_range_self t⟩
 have he:Continuous e:=q.continuous.subtype_mk _
 have hes:Surjective e:=by
  rintro ⟨x,t,rfl⟩
  exact ⟨t,rfl⟩
 let r:range q->unitInterval:=fun z=>Classical.choose z.property
 have hr (z:range q):q (r z)=z:=Classical.choose_spec z.property
 let α:range q->X:=fun z=>g (r z)
 have aV3:α∘e=g:=by
  funext t
  apply (qZ _ _).mp
  exact hr (e t)
 have hα:Continuous α:=
  (Topology.IsQuotientMap.of_surjective_continuous hes he).continuous_iff.mpr
   (aV3 ▸ g.continuous)
 have aV4:Injective α:=by
  intro z w h
  apply Subtype.ext
  exact (hr z).symm.trans (((qZ _ _).mpr h).trans (hr w))
 have hq:q 0<q 1:=lt_of_le_of_ne (aSh bot_le)
  (fun h=>hne ((qZ 0 1).mp h))
 have hqr:Icc (q 0) (q 1)⊆range q:=
  (intermediate_value_Icc (show (0:unitInterval)≤1 from bot_le)
   q.continuous.continuousOn).trans (image_subset_range _ _)
 let p:unitInterval->range q:=fun t =>
  ⟨q 0+(q 1 - q 0)*(t:ℝ),hqr (by
   have UW:=t.property.1
   have UX:=t.property.2
   constructor <;> nlinarith)⟩
 have hp:Continuous p:=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
 have hp0:(p 0:ℝ)=q 0:=by simp [p]
 have hp1:(p 1:ℝ)=q 1:=by simp [p]
 have aRV:Injective p:=by
  intro s t h
  have hv:=congrArg Subtype.val h
  change q 0+(q 1 - q 0)*(s:ℝ)=q 0+(q 1 - q 0)*(t:ℝ) at hv
  apply Subtype.ext
  nlinarith
 let β:Path (g 0) (g 1):=
  {toFun:=fun t=>α (p t)
   continuous_toFun:=hα.comp hp
   source':=(qZ _ _).mp ((hr (p 0)).trans hp0)
   target':=(qZ _ _).mp ((hr (p 1)).trans hp1)}
 refine ⟨β,aV4.comp aRV,?_⟩
 rintro z ⟨t,rfl⟩
 exact ⟨r (p t),rfl⟩
end J
section J
open Metric TopologicalSpace
open scoped unitInterval
set_option maxHeartbeats 480000 in
lemma ad6 {X:Type} [MetricSpace X] [CompleteSpace X] {x y:X} (γ:Path x y) (hne:x≠y) :
 ∃ β:Path x y,Injective β∧range β⊆range γ:=by
 let rm (k:C(unitInterval,ℝ)):C(unitInterval,ℝ):=
  let F:C(unitInterval × unitInterval,ℝ):=
   ⟨fun p=>k (min p.1 p.2),k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖,continuous_norm.comp F.curry.continuous⟩
 let yq {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (a:unitInterval):C(unitInterval,ℝ):=
  ⟨fun t=> min 1 (infDist (g t) (g '' Iic a)),
   continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
 let wy {X:Type} [MetricSpace X] (g:C(unitInterval,X)) (n:ℕ):C(unitInterval,ℝ):=
  ⟨fun t=>(1/2:ℝ)^n*rm (yq g (denseSeq unitInterval n)) t,
   continuous_const.mul (rm _).continuous⟩
 let ye {X:Type} [MetricSpace X] (g:C(unitInterval,X)):C(unitInterval,ℝ):={
  toFun t:=∑' n,wy g n t
  continuous_toFun:=by
   apply continuous_tsum (fun n=>(wy g n).continuous) summable_geometric_two
   intro n t
   rw [Real.norm_eq_abs,abs_of_nonneg (akv g n t)]
   exact aku g n t}
 obtain ⟨g,hg,jx⟩:=aDe γ.toContinuousMap
 have hg0:g 0=x:=hg.1.trans γ.source
 have hg1:g 1=y:=hg.2.1.trans γ.target
 have aPw:g 0≠g 1:=fun h=>hne (hg0.symm.trans (h.trans hg1))
 obtain ⟨β,AI,Vt⟩:=beL g (ye g)
  (a3f g) (a3e g jx) aPw
 refine ⟨β.cast hg0.symm hg1.symm,AI,?_⟩
 exact Vt.trans hg.2.2.1
end J
section J
open Metric Asymptotics Bornology Real
lemma atR {E:Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (f:ℂ->E) (r:ℝ) :
  circleAverage (fun z=>f z⁻¹) 0 r=circleAverage f 0 r⁻¹:=by
 rw [circleAverage_eq_circleAverage_zero_one,
  circleAverage_eq_circleAverage_zero_one (f:=f)]
 simp only [add_zero,mul_inv_rev,Complex.ofReal_inv]
 have he:(fun z:ℂ=>f (z⁻¹*(r:ℂ)⁻¹)) =
   (fun z:ℂ=>f ((r:ℂ)⁻¹*z))∘(fun z=>z⁻¹):=by
  funext z
  simp only [comp_apply,mul_comm]
 rw [he]
 simpa only [Function.comp_def] using
  (circleAverage_zero_one_congr_inv (f:=fun z:ℂ=>f ((r:ℂ)⁻¹*z)))
lemma Wv {F:ℂ->ℂ} {R:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (ht:Tendsto (fun z=>F z-z) (cobounded ℂ) (𝓝 0)) :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 AnalyticOnNhd ℂ (mP F) (ball 0 R⁻¹):=by
 intro mP
 have dM: ∀ᶠ z in cobounded ℂ,DifferentiableAt ℂ F z:=by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
  exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
 intro w hw
 by_cases hw0:w=0
 ·subst w
  exact Wu dM ht
 ·have hwR:R < ‖w⁻¹‖:=by
   rw [norm_inv]
   have aUF:0 < ‖w‖:=norm_pos_iff.mpr hw0
   have aUC: ‖w‖ < R⁻¹:=by simpa only [mem_ball,dist_zero_right] using hw
   exact (lt_inv_comm₀ hR aUF).mpr aUC
  have ha:=hF.analyticAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwR)
  have hi:AnalyticAt ℂ (fun z:ℂ=>z⁻¹) w:=analyticAt_inv hw0
  apply ((ha.comp hi).sub hi).congr
  filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
  exact (Function.update_of_ne hz _ _).symm
lemma aZY {F:ℂ->ℂ} {w:ℂ} (hw:w≠0) (hF:DifferentiableAt ℂ F w⁻¹) :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let wq (F:ℂ->ℂ) (w:ℂ):ℂ:=
  1 - w^2*deriv (mP F) w
 wq F w=deriv F w⁻¹:=by
 intro mP wq
 have hi:HasDerivAt (fun z:ℂ=>z⁻¹) (-w⁻¹^2) w:=by
  simpa only [inv_pow] using (hasDerivAt_inv hw)
 have hu:=(hF.hasDerivAt.comp w hi).sub hi
 have hue:HasDerivAt (mP F)
   (deriv F w⁻¹*(-w⁻¹^2) - (-w⁻¹^2)) w:=by
  apply hu.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  exact Function.update_of_ne hz _ _
 unfold wq;rw [hue.deriv]
 field_simp
 ring
end J
section J
open Metric Real
lemma atS {f:ℂ->ℂ} {r:ℝ} (hr:0<r) (hf:DifferentiableOn ℂ f (closedBall 0 r)) (n:ℕ) :
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 circleAverage (fun z=>(z^n)⁻¹*f z) 0 r=k3 f n:=by
 intro k3
 rw [circleAverage_eq_circleIntegral hr.ne']
 have he:(fun z:ℂ=>(z-0)⁻¹ • ((z^n)⁻¹*f z)) =
   (fun z:ℂ=>(1/(z-0)^(n+1)) • f z):=by
  funext z
  simp only [sub_zero,smul_eq_mul,one_div,pow_succ,mul_inv_rev]
  ring
 rw [he,hf.circleIntegral_one_div_sub_center_pow_smul hr n]
 dsimp only [k3]
 rw [smul_eq_mul,smul_eq_mul,div_eq_mul_inv]
 rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ Complex.two_pi_I_ne_zero,one_mul]
lemma aIs {r T:ℝ} (hT:T=2*Real.pi)
  (hr:0<r) (n:ℕ) (θ:ℝ) :
  fourier (-(n:ℤ)) (θ:AddCircle T) =
   (r:ℂ)^n*(circleMap 0 r θ ^ n)⁻¹:=by
 rw [fourier_coe_apply,hT]
 have i8:(2*(Real.pi:ℂ)*Complex.I*(-(n:ℤ):ℤ)*θ/(2*Real.pi:ℝ)) =
   -((n:ℂ)*((θ:ℂ)*Complex.I)):=by
  push_cast
  field_simp
 rw [i8,Complex.exp_neg,Complex.exp_nat_mul]
 rw [circleMap_zero,mul_pow,mul_inv_rev]
 have hn:(r:ℂ)^n≠0:=pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
 field_simp
lemma aRr {f:ℂ->ℂ} {r:ℝ} (hr:0<r) (hf:DifferentiableOn ℂ f (closedBall 0 r)) (n:ℕ) :
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 fourierCoeffOn (show (0:ℝ)<2*Real.pi by positivity)
   (fun θ=>f (circleMap 0 r θ)) (n:ℤ) =
   (r:ℂ)^n*k3 f n:=by
 intro k3
 have atS: ∀ {f:ℂ->ℂ} {r:ℝ} (hr:0<r) (hf:DifferentiableOn ℂ f (closedBall 0 r)) (n:ℕ),circleAverage (fun z=>(z^n)⁻¹*f z) 0 r=k3 f n:=@atS
 rw [fourierCoeffOn_eq_integral]
 simp_rw [aIs (sub_zero (2*Real.pi)) hr n]
 simp only [smul_eq_mul,mul_assoc]
 rw [intervalIntegral.integral_const_mul,← atS hr hf n]
 simp only [sub_zero,one_div,circleAverage,Complex.real_smul]
 ring
lemma ayV {f:ℂ->ℂ} (hf:AnalyticAt ℂ f 0) (n k:ℕ) :
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 k3 (fun z=>z^k*f z) (n+k) =
   k3 f n:=by
 intro k3
 have hp:ContDiffAt ℂ (n+k) (fun z:ℂ=>z^k) 0:=
  (contDiff_id.pow k).contDiffAt
 have hd:ContDiffAt ℂ (n+k) f 0:=hf.contDiffAt
 unfold k3
 rw [iteratedDeriv_fun_mul hp hd]
 simp only [iteratedDeriv_fun_pow_zero]
 rw [Finset.sum_eq_single k]
 ·simp only [ite_true,Nat.add_sub_cancel_right]
  rw [Nat.cast_choose ℂ (by omega:k≤n+k),Nat.add_sub_cancel_right]
  have hn:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk:(k.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk:((n+k).factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
 ·intro i _ hik
  simp [hik]
 ·intro hk
  exact (hk (Finset.mem_range.mpr (by omega))).elim
lemma ayU {f:ℂ->ℂ} (n:ℕ) :
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 k3 (deriv f) n=(n+1:ℂ)*k3 f (n+1):=by
 intro k3
 unfold k3
 rw [← iteratedDeriv_succ',Nat.factorial_succ]
 push_cast
 have hn:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have hs:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
 field_simp
lemma aZX {F:ℂ->ℂ} :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let wq (F:ℂ->ℂ) (w:ℂ):ℂ:=
  1 - w^2*deriv (mP F) w
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 ∀ (hF:AnalyticAt ℂ (mP F) 0) (n:ℕ),k3 (wq F) (n+2) =
   -(n+1:ℂ)*k3 (mP F) (n+1):=by
 intro mP wq k3 hF n
 have ayV: ∀ {f:ℂ->ℂ} (hf:AnalyticAt ℂ f 0) (n k:ℕ),k3 (fun z=>z^k*f z) (n+k)=k3 f n:=@ayV
 have ayU: ∀ {f:ℂ->ℂ} (n:ℕ),k3 (deriv f) n=(n+1:ℂ)*k3 f (n+1):=@ayU
 have he:k3 (wq F) (n+2) =
   -k3 (fun z=>z^2*deriv (mP F) z) (n+2):=by
  unfold k3 wq
  rw [iteratedDeriv_const_sub (by omega) 1,iteratedDeriv_neg]
  ring
 rw [he,ayV hF.deriv n 2,ayU]
 ring
lemma ba7 {F:ℂ->ℂ} :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 ∀ (hF:AnalyticOnNhd ℂ (mP F) (ball 0 1)) {z:ℂ} (hz:1 < ‖z‖),HasSum (fun n=>k3 (mP F) (n+1) *
   (z⁻¹)^(n+1)) (F z-z):=by
 intro mP k3 hF z hz
 have hz0:z≠0:=norm_ne_zero_iff.mp (by linarith [norm_nonneg z])
 have hw:z⁻¹∈ball (0:ℂ) 1:=by
  rw [mem_ball,dist_zero_right,norm_inv]
  exact (inv_lt_one₀ (by linarith:0 < ‖z‖)).mpr hz
 have hs:=Complex.hasSum_taylorSeries_on_ball hF.differentiableOn hw
 have hsum:HasSum (fun n=>k3 (mP F) n *
   (z⁻¹)^n) (mP F z⁻¹):=by
  convert (postTransparency:=.instances) hs using 1
  funext n
  simp only [k3,sub_zero,smul_eq_mul]
  ring
 have he:=(hasSum_nat_add_iff' 1).mpr hsum
 simpa [k3,mP,hz0] using he
lemma aRs {f:ℂ->ℂ} {r:ℝ} (hr:0<r)
  (hf:ContinuousOn f (sphere 0 r)) :
  MemLp (fun θ=>f (circleMap 0 r θ)) 2 (volume.restrict (Ioc 0 (2*Real.pi))):=by
 have hc:Continuous (fun θ=>f (circleMap 0 r θ)):=by
  apply hf.comp_continuous (continuous_circleMap 0 r)
  intro θ
  simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0:ℂ) r θ
 obtain ⟨C,hC⟩:=(isCompact_Icc.image hc).isBounded.exists_norm_le
 apply MemLp.of_bound hc.aestronglyMeasurable.restrict C
 filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
 exact hC _ (mem_image_of_mem _ ⟨hθ.1.le,hθ.2⟩)
lemma aRq {f:ℂ->ℂ} {r:ℝ} (hr:0<r) (hf:DifferentiableOn ℂ f (closedBall 0 r)) (S:Finset ℕ) :
 let k3 (f:ℂ->ℂ) (n:ℕ):ℂ:=
  (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
 ∑ n∈S,‖k3 f n‖^2*r^(2*n) ≤
   circleAverage (fun z => ‖f z‖^2) 0 r:=by
 intro k3
 have aRr: ∀ {f:ℂ->ℂ} {r:ℝ} (hr:0<r) (hf:DifferentiableOn ℂ f (closedBall 0 r)) (n:ℕ),fourierCoeffOn (show (0:ℝ)<2*Real.pi by positivity) (fun θ=>f (circleMap 0 r θ)) (n:ℤ)=(r:ℂ)^n*k3 f n:=@aRr
 have hc:ContinuousOn f (sphere 0 r):=hf.continuousOn.mono sphere_subset_closedBall
 have hs:=hasSum_sq_fourierCoeffOn (show (0:ℝ)<2*Real.pi by positivity)
  (aRs hr hc)
 have hle:=hs.summable.sum_le_tsum (s:=S.image (fun n:ℕ=>(n:ℤ)))
  (fun n _=> sq_nonneg ‖fourierCoeffOn (show (0:ℝ)<2*Real.pi by positivity)
   (fun θ=>f (circleMap 0 r θ)) n‖)
 rw [hs.tsum_eq,Finset.sum_image (by intro a _ b _ hab;exact Int.ofNat_inj.mp hab)] at hle
 have he (n:ℕ) :
   ‖fourierCoeffOn (show (0:ℝ)<2*Real.pi by positivity)
    (fun θ=>f (circleMap 0 r θ)) (n:ℤ)‖^2 =
    ‖k3 f n‖^2*r^(2*n):=by
  rw [aRr hr hf n,norm_mul,norm_pow,
   Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  ring
 simp_rw [he] at hle
 simpa only [sub_zero,smul_eq_mul,circleAverage] using hle
end J
section J
open Metric Real Asymptotics Bornology
lemma aZW {F:ℂ->ℂ} {R:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (ht:Tendsto (fun z=>F z-z) (cobounded ℂ) (𝓝 0)) :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let wq (F:ℂ->ℂ) (w:ℂ):ℂ:=
  1 - w^2*deriv (mP F) w
 AnalyticOnNhd ℂ (wq F) (ball 0 R⁻¹):=by
 intro mP wq
 have hu:=Wv hR hF ht
 intro w hw
 exact analyticAt_const.sub ((analyticAt_id.pow 2).mul (hu w hw).deriv)
lemma aHc {F:ℂ->ℂ} {R r:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (hr:R<r) :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let wq (F:ℂ->ℂ) (w:ℂ):ℂ:=
  1 - w^2*deriv (mP F) w
 circleAverage (fun z => ‖deriv F z‖^2) 0 r =
   circleAverage (fun w => ‖wq F w‖^2) 0 r⁻¹:=by
 intro mP wq
 have aZY: ∀ {F:ℂ->ℂ} {w:ℂ} (hw:w≠0) (hF:DifferentiableAt ℂ F w⁻¹),wq F w=deriv F w⁻¹:=@aZY
 rw [← atR]
 apply circleAverage_congr_sphere
 intro z hz
 have hzn: ‖z‖ = r:=by
  simpa only [mem_sphere,dist_zero_right,abs_of_pos (hR.trans hr)] using hz
 have hz0:z≠0:=norm_ne_zero_iff.mp (by rw [hzn];exact (hR.trans hr).ne')
 have hdz:DifferentiableAt ℂ F z⁻¹⁻¹:=by
  simpa only [inv_inv] using (hF z (by simpa only [mem_ofPred_eq,hzn] using hr)).differentiableAt
   ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa only [mem_ofPred_eq,hzn] using hr))
 dsimp only
 rw [aZY (inv_ne_zero hz0) hdz,inv_inv]
end J
section J
open Metric Asymptotics Bornology Real
lemma aHa {F:ℂ->ℂ} {R r:ℝ}
  (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (hr:R<r) :
  ContinuousOn (deriv F) (sphere 0 r):=by
 apply (hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.mono
 intro z hz
 simpa only [mem_ofPred_eq,(mem_sphere_zero_iff_norm.mp hz)] using hr
end J
section J
open Metric Real
lemma aZo {a b:ℝ} (ha:0<a) (hab:a<b) (n:ℕ) :
  (∫ r in Ioo a b,r*(r⁻¹)^(2*(n+2))) =
   ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1)))/(2*((n:ℝ)+1)):=by
 have hn:(2*(n+2))=(2*(n+1)+1)+1:=by omega
 have he (r:ℝ) (hr:r≠0):r*(r⁻¹)^(2*(n+2)) =
   r^(-((2*(n+1)+1:ℕ):ℤ)):=by
  rw [zpow_neg,zpow_natCast,inv_pow,hn,pow_succ]
  field_simp
 have hzero:(0:ℝ)∉Set.uIcc a b:=by
  rw [uIcc_of_le hab.le]
  intro h
  exact ha.not_ge h.1
 have h:=integral_zpow (a:=a) (b:=b)
  (n:=-((2*(n+1)+1:ℕ):ℤ)) (Or.inr ⟨by omega,hzero⟩)
 have mG: -((2*(n+1)+1:ℕ):ℤ)+1 = -((2*(n+1):ℕ):ℤ):=by omega
 rw [mG,zpow_neg,zpow_natCast,zpow_neg,zpow_natCast] at h
 push_cast at h
 rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le]
 calc
  _ = ∫ r in a..b,r^(-((2*(n+1)+1:ℕ):ℤ)):=by
   apply intervalIntegral.integral_congr
   intro r hr
   exact he r (ne_of_gt (ha.trans_le ((uIcc_of_le hab.le ▸ hr).1)))
  _=_:=by
   push_cast
   rw [h,inv_pow,inv_pow]
   have hn0:(n:ℝ)+1≠0:=by positivity
   field_simp
   ring
lemma aHr {d:ℕ->ℝ} (hd: ∀ n,0≤d n) (N:ℕ) {r:ℝ} (hr:0≤r) :
 let sL (d:ℕ->ℝ) (N:ℕ) (r:ℝ):ℝ:=
  2*Real.pi*r*(1+∑ n∈Finset.range N,
   ((n:ℝ)+1)^2*d n*(r⁻¹)^(2*(n+2)))
 0≤ sL d N r:=by
 intro sL
 unfold sL
 apply mul_nonneg (by positivity)
 apply add_nonneg zero_le_one
 exact Finset.sum_nonneg (fun n _=> mul_nonneg (mul_nonneg (sq_nonneg _) (hd n)) (by positivity))
lemma aHp {a b:ℝ} (ha:0<a) (d:ℕ->ℝ) (N:ℕ) :
 let sL (d:ℕ->ℝ) (N:ℕ) (r:ℝ):ℝ:=
  2*Real.pi*r*(1+∑ n∈Finset.range N,
   ((n:ℝ)+1)^2*d n*(r⁻¹)^(2*(n+2)))
 IntegrableOn (sL d N) (Ioo a b):=by
 intro sL
 have hi:ContinuousOn (fun r:ℝ=>r⁻¹) (Icc a b):=
  continuousOn_id.inv₀ (fun r hr=>ne_of_gt (ha.trans_le hr.1))
 have hc:ContinuousOn (sL d N) (Icc a b):=by
  unfold sL
  exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.add
   (continuousOn_finsetSum _ (fun n _=>continuousOn_const.mul (hi.pow _))))
 exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
set_option maxHeartbeats 480000 in
lemma aHq {a b:ℝ} (ha:0<a) (hab:a<b) (d:ℕ->ℝ) (N:ℕ) :
 let sL (d:ℕ->ℝ) (N:ℕ) (r:ℝ):ℝ:=
  2*Real.pi*r*(1+∑ n∈Finset.range N,
   ((n:ℝ)+1)^2*d n*(r⁻¹)^(2*(n+2)))
 (∫ r in Ioo a b,sL d N r) =
   Real.pi*(b^2-a^2)+Real.pi*∑ n∈Finset.range N,((n:ℝ)+1)*d n*
    ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))):=by
 intro sL
 have hi:ContinuousOn (fun r:ℝ=>r⁻¹) (Icc a b):=
  continuousOn_id.inv₀ (fun r hr=>ne_of_gt (ha.trans_le hr.1))
 have ht (n:ℕ):IntegrableOn
   (fun r:ℝ=>(2*Real.pi*((n:ℝ)+1)^2*d n)*(r*(r⁻¹)^(2*(n+2)))) (Ioo a b):=
  ((continuousOn_const.mul (continuousOn_id.mul (hi.pow _))).integrableOn_compact
   isCompact_Icc).mono_set Ioo_subset_Icc_self
 have hl:IntegrableOn (fun r:ℝ=>2*Real.pi*r) (Ioo a b):=
  ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
   isCompact_Icc).mono_set Ioo_subset_Icc_self
 have he:sL d N=fun r=>2*Real.pi*r+
   ∑ n∈Finset.range N,(2*Real.pi*((n:ℝ)+1)^2*d n)*(r*(r⁻¹)^(2*(n+2))):=by
  funext r
  unfold sL
  rw [mul_add,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring
 rw [he,integral_add hl (integrable_finsetSum _ (fun n _=>ht n)),
  integral_finsetSum _ (fun n _=>ht n)]
 have kM:(∫ r in Ioo a b,2*Real.pi*r)=Real.pi*(b^2-a^2):=by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le,
   intervalIntegral.integral_const_mul,integral_id]
  ring
 rw [kM,Finset.mul_sum]
 congr 1
 apply Finset.sum_congr rfl
 intro n _
 rw [integral_const_mul,aZo ha hab n]
 have hn:(n:ℝ)+1≠0:=by positivity
 field_simp
end J
section J
open Metric Real
open scoped ENNReal
lemma atQ {q:ℂ->ℝ} {r:ℝ} (hr:0<r)
  (hq:ContinuousOn q (sphere 0 r)) (hn: ∀ z∈sphere 0 r,0≤q z) :
  ENNReal.ofReal (2*Real.pi*circleAverage q 0 r) =
   ∫⁻ θ in Ioo (-Real.pi) Real.pi,ENNReal.ofReal (q (circleMap 0 r θ)):=by
 let g:ℝ->ℝ:=fun θ=>q (circleMap 0 r θ)
 have bw (θ:ℝ):circleMap 0 r θ∈sphere (0:ℂ) r:=by
  simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0:ℂ) r θ
 have hc:Continuous g:=hq.comp_continuous (continuous_circleMap 0 r) bw
 have hi:IntegrableOn g (Ioo (-Real.pi) Real.pi):=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
   (hc.intervalIntegrable _ _)
 rw [← ofReal_integral_eq_lintegral_ofReal hi
  (Eventually.of_forall (fun θ=>hn _ (bw θ)))]
 congr 1
 have hp:Periodic g (2*Real.pi):=by
  intro θ
  dsimp only [g]
  rw [periodic_circleMap 0 r θ]
 have he:=hp.intervalIntegral_add_eq (-Real.pi) 0
 have ha: -Real.pi+2*Real.pi=Real.pi:=by ring
 rw [ha,zero_add,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
  integral_Ioc_eq_integral_Ioo] at he
 rw [he]
 change 2*Real.pi*((2*Real.pi)⁻¹*(∫ θ in (0:ℝ)..2*Real.pi,g θ))=_
 rw [← mul_assoc,mul_inv_cancel₀ (by positivity:2*Real.pi≠0),one_mul]
end J
section J
open Metric
lemma anR (R:ℝ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 d3 (fun z => -z.im) (fun z=>z.re) (aW 0 R) =
   2*Real.pi*R^2:=by
 intro d3 aW
 have yM: ∀ (R t:ℝ),HasDerivAt (aW 0 R) (circleMap 0 R (2*Real.pi*t)*Complex.I*(2*Real.pi)) t:=@yM
 have hi (t:ℝ) :
   -(aW 0 R t).im*(deriv (aW 0 R) t).re +
   (aW 0 R t).re*(deriv (aW 0 R) t).im=2*Real.pi*R^2:=by
  rw [(yM R t).deriv]
  simp only [aW,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
   Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,
   mul_zero,mul_one,sub_zero,add_zero,
   zero_add,circleMap_zero_re,circleMap_zero_im]
  calc
   _=2*Real.pi*R^2*(Real.cos (2*Real.pi*t)^2+Real.sin (2*Real.pi*t)^2):=by ring
   _=_:=by rw [Real.cos_sq_add_sin_sq];ring
 simp only [d3,hi,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul]
end J
lemma bfJ {v:ℂ->ℝ} {z:ℂ}
  (hv:ContDiffAt ℝ (⊤: ℕ∞) v z) (p q:ℂ) :
  fderiv ℝ (fun w=>fderiv ℝ v w q) z p =
   fderiv ℝ (fun w=>fderiv ℝ v w p) z q:=by
 have hd:DifferentiableAt ℝ (fderiv ℝ v) z:=
  ((hv.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by norm_num))
 rw [fderiv_clm_apply hd (differentiableAt_const _),
  fderiv_clm_apply hd (differentiableAt_const _)]
 simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
 exact hv.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) _ _
lemma Za {v:ℂ->ℝ} {O:Set ℂ}
  (hO:IsOpen O) (hv:ContDiffOn ℝ (⊤: ℕ∞) v O) (p:ℂ) :
  ContDiffOn ℝ (⊤: ℕ∞) (fun z=>fderiv ℝ v z p) O:=by
 intro z hz
 exact (((hv.contDiffAt (hO.mem_nhds hz)).fderiv_right (m:=(⊤: ℕ∞)) (by simp)).clm_apply
  contDiffAt_const).contDiffWithinAt
lemma bfI {a b:ℂ->ℝ} {O:Set ℂ}
  (hO:IsOpen O) (ha:ContDiffOn ℝ (⊤: ℕ∞) a O)
  (hb:ContDiffOn ℝ (⊤: ℕ∞) b O) {z:ℂ} (hz:z∈O) :
  fderiv ℝ (fun z=>a z*fderiv ℝ b z Complex.I) z 1 -
    fderiv ℝ (fun z=>a z*fderiv ℝ b z 1) z Complex.I =
   fderiv ℝ a z 1*fderiv ℝ b z Complex.I -
    fderiv ℝ a z Complex.I*fderiv ℝ b z 1:=by
 have had:=(ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
 have hbd (p:ℂ):=((Za hO hb p).contDiffAt
  (hO.mem_nhds hz)).differentiableAt (by simp)
 rw [fderiv_fun_mul had (hbd Complex.I),fderiv_fun_mul had (hbd 1)]
 simp only [add_apply,smul_apply,smul_eq_mul]
 rw [bfJ (hb.contDiffAt (hO.mem_nhds hz)) 1 Complex.I]
 ring
lemma aRu {F:ℂ->ℂ} {z:ℂ}
  (hF:DifferentiableAt ℂ F z) :
  fderiv ℝ (fun w=>(F w).re) z 1*fderiv ℝ (fun w=>(F w).im) z Complex.I -
    fderiv ℝ (fun w=>(F w).re) z Complex.I*fderiv ℝ (fun w=>(F w).im) z 1 =
   ‖deriv F z‖^2:=by
 have hd:=hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
 have hre:=(Complex.reCLM.hasFDerivAt.comp z hd).fderiv
 have him:=(Complex.imCLM.hasFDerivAt.comp z hd).fderiv
 change fderiv ℝ (Complex.reCLM∘F) z 1*fderiv ℝ (Complex.imCLM∘F) z Complex.I -
  fderiv ℝ (Complex.reCLM∘F) z Complex.I*fderiv ℝ (Complex.imCLM∘F) z 1=_
 rw [hre,him]
 change (1*deriv F z).re*(Complex.I*deriv F z).im -
  (Complex.I*deriv F z).re*(1*deriv F z).im=_
 simp only [one_mul,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
  zero_mul,one_mul,zero_add,zero_sub,Complex.sq_norm,Complex.normSq_apply]
 ring
lemma av2 (L:ℂ →L[ℝ] ℝ) (z:ℂ) :
  L z=L 1*z.re+L Complex.I*z.im:=by
 have hz:z=z.re • (1:ℂ)+z.im • Complex.I:=by
  apply Complex.ext <;> simp
 conv_lhs=>rw [hz,map_add,map_smul,map_smul]
 simp only [smul_eq_mul]
 ring
lemma aoV {F:ℂ->ℂ} {γ:ℝ->ℂ} (hF: ∀ t,DifferentiableAt ℝ F (γ t)) (hγ:Differentiable ℝ γ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 jW (F∘γ) =
   d3 (fun z=>(F z).re*fderiv ℝ (fun w=>(F w).im) z 1)
    (fun z=>(F z).re*fderiv ℝ (fun w=>(F w).im) z Complex.I) γ:=by
 intro d3 jW
 unfold jW d3
 apply intervalIntegral.integral_congr
 intro t _
 dsimp only [Function.comp_def]
 have hd:=(hF t).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
 have hi:=Complex.imCLM.hasFDerivAt.comp (γ t) (hF t).hasFDerivAt
 have hie (v:ℂ):fderiv ℝ (fun w=>(F w).im) (γ t) v =
   (fderiv ℝ F (γ t) v).im:=by
  change fderiv ℝ (Complex.imCLM∘F) (γ t) v=_
  rw [hi.fderiv]
  rfl
 have hde:deriv (fun x=>F (γ x)) t=fderiv ℝ F (γ t) (deriv γ t):=by
  simpa only [Function.comp_def] using hd.deriv
 rw [hde,← hie,av2]
 ring
section J
open Metric Asymptotics Bornology
open scoped ENNReal
lemma aG0 {F:ℂ->ℂ} {R a b:ℝ}
  (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (ha:R<a) :
  IntegrableOn (fun z => ‖deriv F z‖^2) {z:ℂ | a < ‖z‖ ∧ ‖z‖ < b}:=by
 let C:Set ℂ:=closedBall 0 b \ ball 0 a
 have hC:IsCompact C:=(isCompact_closedBall (0:ℂ) b).diff isOpen_ball
 have hCO:C⊆{z:ℂ | R < ‖z‖}:=by
  intro z hz
  exact ha.trans_le (by simpa only [mem_ball,dist_zero_right,not_lt] using hz.2)
 have hc:IntegrableOn (fun z => ‖deriv F z‖^2) C volume:=(((hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.norm.pow 2).mono hCO).integrableOn_compact hC
 apply hc.mono_set
 intro z hz
 exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hz.2.le,
  by simpa only [mem_ball,dist_zero_right,not_lt] using hz.1.le⟩
end J
section J
open Metric
lemma aiV {U:Set ℂ} {F:ℂ->ℂ}
  (hU:IsOpen U) (hi:InjOn F U) {z:ℂ} (hz:z∈U) :
  ¬ ∀ᶠ w in 𝓝 z,F w=F z:=by
 intro hc
 have hUz: ∀ᶠ w in 𝓝 z,w∈U:=hU.mem_nhds hz
 have hf: ∀ᶠ w in 𝓝[≠] z,False:=by
  filter_upwards [hUz.filter_mono nhdsWithin_le_nhds,
   hc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw he hne
  exact hne (hi hw hz he)
 obtain ⟨w,hw⟩:=Filter.Eventually.exists hf
 exact hw
lemma ag8 {U:Set ℂ} {F:ℂ->ℂ}
  (hU:IsOpen U) (hF:DifferentiableOn ℂ F U) (hi:InjOn F U)
  {z:ℂ} (hz:z∈U):map F (𝓝 z)=𝓝 (F z):=by
 apply le_antisymm
 ·exact ((hF z hz).differentiableAt (hU.mem_nhds hz)).continuousAt
 ·exact (hF.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds.resolve_left
   (aiV hU hi hz)
lemma awN {U:Set ℂ} {F:ℂ->ℂ}
  (hU:IsOpen U) (hF:DifferentiableOn ℂ F U) (hi:InjOn F U)
  {z:ℂ} (hz:z∈U):ContinuousAt (invFunOn F U) (F z):=by
 have he:(invFunOn F U∘F)=ᶠ[𝓝 z] id:=by
  filter_upwards [hU.mem_nhds hz] with w hw
  exact hi.leftInvOn_invFunOn hw
 change map (invFunOn F U) (𝓝 (F z))≤𝓝 (invFunOn F U (F z))
 rw [hi.leftInvOn_invFunOn hz,← ag8 hU hF hi hz,
  map_map,map_congr he,map_id]
lemma aRo {U:Set ℂ} {F:ℂ->ℂ}
  (hU:IsOpen U) (hF:DifferentiableOn ℂ F U) (hi:InjOn F U)
  {z:ℂ} (hz:z∈U): ¬ ∀ᶠ w in 𝓝 z,deriv F w=0:=by
 intro hzero
 have hUz: ∀ᶠ w in 𝓝 z,w∈U:=hU.mem_nhds hz
 obtain ⟨r,hr,hb⟩:=Metric.eventually_nhds_iff.mp (hUz.and hzero)
 have aq:ball z r⊆U:=fun w hw=>(hb (by simpa only [mem_ball] using hw)).1
 obtain ⟨c,hc⟩:=isOpen_ball.exists_is_const_of_deriv_eq_zero
  (convex_ball z r).isPreconnected (hF.mono aq)
  (fun w hw=>(hb (by simpa only [mem_ball] using hw)).2)
 apply aiV hU hi hz
 filter_upwards [ball_mem_nhds z hr] with w hw
 exact (hc w hw).trans (hc z (mem_ball_self hr)).symm
set_option maxHeartbeats 480000 in
lemma aRp {U:Set ℂ} {F:ℂ->ℂ}
  (hU:IsOpen U) (hF:DifferentiableOn ℂ F U) (hi:InjOn F U)
  {z:ℂ} (hz:z∈U):DifferentiableAt ℂ (invFunOn F U) (F z):=by
 let g:=invFunOn F U
 have hgc:ContinuousAt g (F z):=awN hU hF hi hz
 have hgz:g (F z)=z:=hi.leftInvOn_invFunOn hz
 have ha:=hF.analyticAt (hU.mem_nhds hz)
 have hn: ∀ᶠ w in 𝓝[≠] z,deriv F w≠0:=
  ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
   (aRo hU hF hi hz)
 have aPj:Tendsto g (𝓝 (F z)) (𝓝 z):=by
  change Tendsto g (𝓝 (F z)) (𝓝 (g (F z))) at hgc
  simpa only [hgz] using hgc
 have dm: ∀ᶠ y in 𝓝 (F z),y∈F '' U:=by
  rw [← ag8 hU hF hi hz]
  exact image_mem_map (hU.mem_nhds hz)
 have aPG: ∀ᶠ y in 𝓝 (F z),g y∈U:=by
  filter_upwards [dm] with y hy
  obtain ⟨x,hx,rfl⟩:=hy
  change invFunOn F U (F x)∈U
  rw [hi.leftInvOn_invFunOn hx]
  exact hx
 have ht:Tendsto g (𝓝[≠] (F z)) (𝓝[≠] z):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨aPj.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [dm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hne
  intro hgy
  have cS:F (g y)=y:=invFunOn_eq hy
  rw [hgy] at cS
  exact hne cS.symm
 apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  ?_ hgc).differentiableAt
 filter_upwards [ht.eventually hn,aPG.filter_mono nhdsWithin_le_nhds,
  dm.filter_mono nhdsWithin_le_nhds] with y hy hyU aVb
 have dZ:ContDiffAt ℂ 1 F (g y):=(hF.analyticAt (hU.mem_nhds hyU)).contDiffAt
 have hs:=dZ.hasStrictDerivAt'
  ((hF _ hyU).differentiableAt (hU.mem_nhds hyU)).hasDerivAt (by norm_num)
 have cr:(g∘F)=ᶠ[𝓝 (g y)] id:=by
  filter_upwards [hU.mem_nhds hyU] with w hw
  exact hi.leftInvOn_invFunOn hw
 have hd:=(hs.to_local_left_inverse hy cr).hasDerivAt.differentiableAt
 rw [show F (g y)=y from invFunOn_eq aVb] at hd
 exact hd
lemma ag7 {U:Set ℂ} {F:ℂ->ℂ}
  (hU:IsOpen U) (hF:DifferentiableOn ℂ F U) (hi:InjOn F U)
  {z:ℂ} (hz:z∈U):deriv F z≠0:=by
 have hf:=((hF z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
 have hg:=(aRp hU hF hi hz).hasDerivAt
 have cr:(invFunOn F U∘F)=ᶠ[𝓝 z] id:=by
  filter_upwards [hU.mem_nhds hz] with w hw
  exact hi.leftInvOn_invFunOn hw
 have hd:=(hg.comp z hf).congr_of_eventuallyEq cr.symm
 have he:=hd.deriv
 rw [deriv_id] at he
 intro hzero
 rw [hzero,mul_zero] at he
 exact one_ne_zero he
lemma aHd {F:ℂ->ℂ} {R a:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (ha:R<a) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 deriv (fun t=>F (aW 0 a t)) t =
   deriv F (aW 0 a t) *
    (aW 0 a t*Complex.I*(2*Real.pi)):=by
 intro aW
 have hap:0<a:=hR.trans ha
 have hz:aW 0 a t∈{z:ℂ | R < ‖z‖}:=by
  simpa only [mem_ofPred_eq,aW,norm_circleMap_zero,abs_of_pos hap] using ha
 have hf:=((hF _ hz).differentiableAt
  ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).hasDerivAt
 have hd:=(hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
  (yM a t)
 change deriv (F∘aW 0 a) t=_
 rw [hd.deriv]
 change (aW 0 a t*Complex.I*(2*Real.pi)) *
   deriv F (aW 0 a t)=_
 exact mul_comm _ _
set_option maxHeartbeats 480000 in
lemma aG3 {F:ℂ->ℂ} {R:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 ContinuousOn (fun a=>jW (fun t=>F (aW 0 a t))) (Ioi R):=by
 intro aW jW
 have aHd: ∀ {F:ℂ->ℂ} {R a:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (ha:R<a) (t:ℝ),deriv (fun t=>F (aW 0 a t)) t=deriv F (aW 0 a t)*(aW 0 a t*Complex.I*(2*Real.pi)):=@aHd
 let:LocallyCompactSpace (Ioi R):=isOpen_Ioi.locallyCompactSpace
 let p:(Ioi R) × ℝ->ℂ:=fun x=>aW 0 x.1.val x.2
 have hp:Continuous p:=by
  dsimp only [p,aW]
  exact (Real.circleMap.continuous (c:=0)).comp
   ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.mul continuous_snd))
 have mJ (x:(Ioi R) × ℝ):p x∈{z:ℂ | R < ‖z‖}:=by
  simpa only [p,aW,mem_ofPred_eq,norm_circleMap_zero,
   abs_of_pos (hR.trans x.1.property),mem_Ioi] using x.1.property
 have hf:Continuous (fun x=>F (p x)):=hF.continuousOn.comp_continuous hp mJ
 have hd:Continuous (fun x=>deriv F (p x)):=
  (hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.comp_continuous hp mJ
 let v:(Ioi R)->ℝ->ℝ:=fun a t=>(F (p (a,t))).re *
  (deriv F (p (a,t))*(p (a,t)*Complex.I*(2*Real.pi))).im
 have hv:Continuous v.uncurry:=by
  exact (Complex.continuous_re.comp hf).mul
   (Complex.continuous_im.comp (hd.mul ((hp.mul_const Complex.I).mul_const (2*Real.pi))))
 have hc:=continuous_parametric_integral_of_continuous (μ:=volume) hv (isCompact_Icc (a:=(0:ℝ)) (b:=1))
 apply continuousOn_iff_continuous_domRestrict.mpr
 convert (postTransparency:=.instances) hc using 1
 funext a
 change jW (fun t=>F (aW 0 a.val t))=_
 unfold jW;rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),
  ← integral_Icc_eq_integral_Ioc]
 apply setIntegral_congr_fun measurableSet_Icc
 intro t _
 change (F (aW 0 a.val t)).re *
  (deriv (fun s=>F (aW 0 a.val s)) t).im=_
 rw [aHd hR hF a.property]
end J
lemma aZu :
  (∫ t in (0:ℝ)..1,Real.sin (2*Real.pi*t)^2)=1/2:=by
 rw [intervalIntegral.integral_comp_mul_left (fun x=>Real.sin x^2)
  (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
 simp only [mul_zero,mul_one,integral_sin_sq,Real.sin_zero,zero_mul,
  Real.sin_two_pi,sub_zero,mul_zero,zero_add,smul_eq_mul]
 field_simp
lemma aZt :
  (∫ t in (0:ℝ)..1,Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t))=0:=by
 rw [intervalIntegral.integral_comp_mul_left (fun x=>Real.sin x*Real.cos x)
  (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
 simp [integral_sin_mul_cos₁,Real.sin_two_pi]
lemma anA (R:ℝ) (hR:0<R) (c:ℂ) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 HasDerivAt (rj R c)
   ((aW 0 R t-c/aW 0 R t)*Complex.I*(2*Real.pi)) t:=by
 intro aW rj
 have yM: ∀ (R t:ℝ),HasDerivAt (aW 0 R) (circleMap 0 R (2*Real.pi*t)*Complex.I*(2*Real.pi)) t:=@yM
 have hn:aW 0 R t≠0:=by
  have hh: ‖aW 0 R t‖ = R:=by
   simp only [aW,norm_circleMap_zero,abs_of_pos hR]
  intro he
  rw [he,norm_zero] at hh
  linarith
 have hd:=yM R t
 have he:=hd.add ((hd.inv hn).const_mul c)
 convert (postTransparency:=.instances) he using 1
 ·funext s
  simp only [rj,div_eq_mul_inv,Pi.add_apply,Pi.inv_apply]
 ·simp only [aW]
  field_simp
  ring
lemma aZs :
  (∫ t in (0:ℝ)..1,Real.cos (2*Real.pi*t)^2)=1/2:=by
 rw [intervalIntegral.integral_comp_mul_left (fun x=>Real.cos x^2)
  (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
 simp only [mul_zero,mul_one,integral_cos_sq,Real.sin_zero,mul_zero,
  Real.sin_two_pi,sub_zero,zero_add,smul_eq_mul]
 field_simp
set_option maxHeartbeats 480000 in
lemma Yg (R:ℝ) (hR:0<R) (c:ℂ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 jW (rj R c)=Real.pi*R^2-Real.pi*‖c‖^2/R^2:=by
 intro aW jW rj
 have anA: ∀ (R:ℝ) (hR:0<R) (c:ℂ) (t:ℝ),HasDerivAt (rj R c) ((aW 0 R t-c/aW 0 R t)*Complex.I*(2*Real.pi)) t:=@anA
 have hn (t:ℝ):Complex.normSq (circleMap 0 R t)=R^2:=by
  rw [Complex.normSq_eq_norm_sq,norm_circleMap_zero,abs_of_pos hR]
 have hi (t:ℝ) :
   (rj R c t).re*(deriv (rj R c) t).im =
   (2*Real.pi*(R^2-c.re^2/R^2))*Real.cos (2*Real.pi*t)^2 -
    (4*Real.pi*c.re*c.im/R^2)*(Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) -
    (2*Real.pi*c.im^2/R^2)*Real.sin (2*Real.pi*t)^2:=by
  rw [(anA R hR c t).deriv]
  simp only [rj,aW,Complex.add_re,Complex.sub_re,
   Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
   Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,Complex.div_re,hn,
   mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add,
   circleMap_zero_re,circleMap_zero_im]
  field_simp [hR.ne']
  ring
 have hs:IntervalIntegrable (fun t:ℝ=>Real.sin (2*Real.pi*t)^2) volume 0 1:=
  ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
 have hc:IntervalIntegrable (fun t:ℝ=>Real.cos (2*Real.pi*t)^2) volume 0 1:=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
 have hsc:IntervalIntegrable (fun t:ℝ=>Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) volume 0 1:=
  ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
   (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
 simp only [jW,hi]
 rw [intervalIntegral.integral_sub ((hc.const_mul _).sub (hsc.const_mul _)) (hs.const_mul _),
  intervalIntegral.integral_sub (hc.const_mul _) (hsc.const_mul _)]
 simp only [intervalIntegral.integral_const_mul,aZs,
  aZu,aZt,mul_zero,sub_zero]
 rw [Complex.sq_norm,Complex.normSq_apply]
 ring
lemma baZ {R:ℝ} (hR:1≤R) (c:ℂ) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 ‖rj R c t‖ ≤ (1+‖c‖)*R:=by
 intro aW rj
 have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
 have hn: ‖aW 0 R t‖ = R:=by
  simp only [aW,norm_circleMap_zero,abs_of_pos hRp]
 have hq: ‖c/aW 0 R t‖ ≤ ‖c‖*R:=by
  rw [norm_div,hn,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hR).trans hR) (norm_nonneg c)
 calc
  _ ≤ ‖aW 0 R t‖+‖c/aW 0 R t‖:=norm_add_le _ _
  _≤R+‖c‖*R:=add_le_add (le_of_eq hn) hq
  _=_:=by ring
lemma baY {R:ℝ} (hR:1≤R) (c:ℂ) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 ‖deriv (rj R c) t‖ ≤ 2*Real.pi*(1+‖c‖)*R:=by
 intro aW rj
 have anA: ∀ (R:ℝ) (hR:0<R) (c:ℂ) (t:ℝ),HasDerivAt (rj R c) ((aW 0 R t-c/aW 0 R t)*Complex.I*(2*Real.pi)) t:=@anA
 have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
 have hn: ‖aW 0 R t‖ = R:=by
  simp only [aW,norm_circleMap_zero,abs_of_pos hRp]
 have hq: ‖c/aW 0 R t‖ ≤ ‖c‖*R:=by
  rw [norm_div,hn,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hR).trans hR) (norm_nonneg c)
 rw [(anA R hRp c t).deriv,norm_mul,norm_mul,
  Complex.norm_I,mul_one]
 have hc: ‖(2*Real.pi:ℂ)‖ = 2*Real.pi:=by
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
   abs_of_pos Real.pi_pos]
 rw [hc]
 calc
  _≤(‖aW 0 R t‖+‖c/aW 0 R t‖)*(2*Real.pi):=
   mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  _≤(R+‖c‖*R)*(2*Real.pi):=
   mul_le_mul_of_nonneg_right (add_le_add (le_of_eq hn) hq) (by positivity)
  _=_:=by ring
lemma ba0 {R:ℝ} (hR:0<R) (c:ℂ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 ContDiff ℝ (⊤: ℕ∞) (rj R c):=by
 intro aW rj
 have hγ:ContDiff ℝ (⊤: ℕ∞) (aW 0 R):=
  (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
 have hn (t:ℝ):aW 0 R t≠0:=by
  have hh: ‖aW 0 R t‖ = R:=by
   simp only [aW,norm_circleMap_zero,abs_of_pos hR]
  intro he
  rw [he,norm_zero] at hh
  linarith
 change ContDiff ℝ (⊤: ℕ∞) (fun t=>aW 0 R t+c*(aW 0 R t)⁻¹)
 exact hγ.add (contDiff_const.mul (hγ.inv hn))
lemma biX {R:ℝ} (hR:0≤R) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ‖deriv (aW 0 R) t‖ = 2*Real.pi*R:=by
 intro aW
 have yM: ∀ (R t:ℝ),HasDerivAt (aW 0 R) (circleMap 0 R (2*Real.pi*t)*Complex.I*(2*Real.pi)) t:=@yM
 rw [(yM R t).deriv]
 simp only [norm_mul,norm_circleMap_zero,abs_of_nonneg hR,Complex.norm_I,
  mul_one,Complex.norm_ofNat,Complex.norm_real,
  Real.norm_eq_abs,abs_of_pos Real.pi_pos]
 ring
lemma baU {R:ℝ} (hR:0<R) {T:ℂ->ℂ} (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let I4 (R:ℝ) (T:ℂ->ℂ) (t:ℝ):ℂ:=
   (aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹
 ∀ (hT:DifferentiableAt ℂ T (aW 0 R t)⁻¹),HasDerivAt (I4 R T)
   (2*(aW 0 R t)⁻¹ *
     (-(deriv (aW 0 R) t)/(aW 0 R t)^2) *
     T (aW 0 R t)⁻¹ +
    (aW 0 R t)⁻¹^2*(deriv T (aW 0 R t)⁻¹ *
     (-(deriv (aW 0 R) t)/(aW 0 R t)^2))) t:=by
 intro aW I4 hT
 have hn:aW 0 R t≠0:=by
  have hh: ‖aW 0 R t‖ = R:=by
   simp only [aW,norm_circleMap_zero,abs_of_pos hR]
  intro he
  rw [he,norm_zero] at hh
  linarith
 have hd:HasDerivAt (aW 0 R) (deriv (aW 0 R) t) t:=
  (yM R t).differentiableAt.hasDerivAt
 have hi:=hd.inv hn
 have ht:=hT.hasDerivAt.comp t hi
 convert (postTransparency:=.instances) (hi.pow 2).mul ht using 1
 ·funext s
  rfl
 ·norm_num
set_option maxHeartbeats 480000 in
lemma baT {R B C:ℝ} (hR:1≤R) (_hB:0≤B) (hC:0≤C) {T:ℂ->ℂ} (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let I4 (R:ℝ) (T:ℂ->ℂ) (t:ℝ):ℂ:=
   (aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹
 ∀ (hT:DifferentiableAt ℂ T (aW 0 R t)⁻¹) (hb: ‖T (aW 0 R t)⁻¹‖ ≤ B) (hc: ‖deriv T (aW 0 R t)⁻¹‖ ≤ C),‖deriv (I4 R T) t‖ ≤ 2*Real.pi*(2*B+C)/R^2:=by
 intro aW I4 hT hb hc
 have biX: ∀ {R:ℝ} (hR:0≤R) (t:ℝ),‖deriv (aW 0 R) t‖ = 2*Real.pi*R:=@biX
 have baU: ∀ {R:ℝ} (hR:0<R) {T:ℂ->ℂ} (t:ℝ) (hT:DifferentiableAt ℂ T (aW 0 R t)⁻¹),HasDerivAt (I4 R T) (2*(aW 0 R t)⁻¹*(-(deriv (aW 0 R) t)/(aW 0 R t)^2)*T (aW 0 R t)⁻¹+(aW 0 R t)⁻¹^2*(deriv T (aW 0 R t)⁻¹*(-(deriv (aW 0 R) t)/(aW 0 R t)^2))) t:=@baU
 have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
 have hn: ‖aW 0 R t‖ = R:=by
  simp only [aW,norm_circleMap_zero,abs_of_pos hRp]
 have hi: ‖(aW 0 R t)⁻¹‖ = R⁻¹:=by rw [norm_inv,hn]
 have hd: ‖-(deriv (aW 0 R) t)/(aW 0 R t)^2‖ = 2*Real.pi/R:=by
  rw [norm_div,norm_neg,biX hRp.le,norm_pow,hn]
  field_simp
 rw [(baU hRp t hT).deriv]
 calc
  _ ≤ ‖2*(aW 0 R t)⁻¹ *
     (-(deriv (aW 0 R) t)/(aW 0 R t)^2) *
     T (aW 0 R t)⁻¹‖ +
    ‖(aW 0 R t)⁻¹^2*(deriv T (aW 0 R t)⁻¹ *
     (-(deriv (aW 0 R) t)/(aW 0 R t)^2))‖:=norm_add_le _ _
  _=2*R⁻¹*(2*Real.pi/R)*‖T (aW 0 R t)⁻¹‖ +
    R⁻¹^2*(‖deriv T (aW 0 R t)⁻¹‖*(2*Real.pi/R)):=by
   simp only [norm_mul,Complex.norm_ofNat,hi,hd,norm_pow]
  _≤2*R⁻¹*(2*Real.pi/R)*B+R⁻¹^2*(C*(2*Real.pi/R)):=by gcongr
  _=2*Real.pi*(2*B*R⁻¹^2+C*R⁻¹^3):=by field_simp
  _≤2*Real.pi*(2*B*R⁻¹^2+C*R⁻¹^2):=by
   have hri:R⁻¹≤1:=inv_le_one_of_one_le₀ hR
   have hh:R⁻¹^3≤R⁻¹^2:=by
    calc
     _=R⁻¹^2*R⁻¹:=by ring
     _≤R⁻¹^2*1:=mul_le_mul_of_nonneg_left hri (sq_nonneg _)
     _=_:=mul_one _
   gcongr
  _=_:=by field_simp
lemma ajp {T:ℂ->ℂ} (hT:ContinuousAt T 0) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ∃ B R₀:ℝ,0≤B ∧ ∀ R≥R₀,0<R ∧
   ∀ t:ℝ,‖T (aW 0 R t)⁻¹‖ ≤ B:=by
 intro aW
 obtain ⟨δ,hδ,hd⟩:=Metric.continuousAt_iff.mp hT 1 zero_lt_one
 refine ⟨‖T 0‖+1,max 1 (δ⁻¹+1),by positivity,?_⟩
 intro R hR
 have hR1:1≤R:=(le_max_left _ _).trans hR
 have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR1
 refine ⟨hRp,?_⟩
 intro t
 have hn: ‖(aW 0 R t)⁻¹‖ < δ:=by
  rw [norm_inv]
  simp only [aW,norm_circleMap_zero,abs_of_pos hRp]
  apply (inv_lt_comm₀ hRp hδ).mpr
  have hh:=(le_max_right 1 (δ⁻¹+1)).trans hR
  linarith
 have he:=hd (show dist ((aW 0 R t)⁻¹) 0<δ by
  simpa only [dist_zero_right] using hn)
 have hl: ‖T (aW 0 R t)⁻¹-T 0‖ < 1:=by
  simpa only [dist_eq_norm] using he
 have ht:=norm_add_le (T (aW 0 R t)⁻¹-T 0) (T 0)
 rw [sub_add_cancel] at ht
 linarith
lemma asb {T:ℂ->ℂ} (hT:AnalyticAt ℂ T 0) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ∀ᶠ R:ℝ in atTop,1≤R ∧ ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹:=by
 intro aW
 obtain ⟨r,hr,bV⟩:=hT.exists_ball_analyticOnNhd
 filter_upwards [eventually_gt_atTop (max 1 r⁻¹)] with R hR
 have hRp:0<R:=lt_trans zero_lt_one ((le_max_left _ _).trans_lt hR)
 refine ⟨((le_max_left _ _).trans hR.le),?_⟩
 intro t
 apply bV
 change dist (aW 0 R t)⁻¹ 0<r
 rw [dist_zero_right,norm_inv]
 simp only [aW,norm_circleMap_zero,abs_of_pos hRp]
 exact (inv_lt_comm₀ hRp hr).mpr ((le_max_right _ _).trans_lt hR)
lemma ase {T:ℂ->ℂ} (hT:AnalyticAt ℂ T 0) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ∃ B C:ℝ,0≤B∧0≤C ∧ ∀ᶠ R:ℝ in atTop,
   1≤R ∧ ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹ ∧
    ‖T (aW 0 R t)⁻¹‖ ≤ B ∧
    ‖deriv T (aW 0 R t)⁻¹‖ ≤ C:=by
 intro aW
 obtain ⟨B,RB,hB,hb⟩:=ajp hT.continuousAt
 obtain ⟨C,RC,hC,hc⟩:=ajp hT.deriv.continuousAt
 refine ⟨B,C,hB,hC,?_⟩
 filter_upwards [asb hT,eventually_ge_atTop RB,
  eventually_ge_atTop RC] with R hA hRB hRC
 refine ⟨hA.1,?_⟩
 intro t
 exact ⟨hA.2 t,(hb R hRB).2 t,(hc R hRC).2 t⟩
lemma baV {R:ℝ} (hR:0<R) {T:ℂ->ℂ} :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let I4 (R:ℝ) (T:ℂ->ℂ) (t:ℝ):ℂ:=
   (aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹
 ∀ (hT: ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹),ContDiff ℝ (⊤: ℕ∞) (I4 R T):=by
 intro aW I4 hT
 have hγ:ContDiff ℝ (⊤: ℕ∞) (aW 0 R):=
  (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
 have hn (t:ℝ):aW 0 R t≠0:=by
  have hh: ‖aW 0 R t‖ = R:=by
   simp only [aW,norm_circleMap_zero,abs_of_pos hR]
  intro he
  rw [he,norm_zero] at hh
  linarith
 have hi:ContDiff ℝ (⊤: ℕ∞) (fun t=>(aW 0 R t)⁻¹):=hγ.inv hn
 apply contDiff_iff_contDiffAt.mpr
 intro t
 exact (hi.contDiffAt.pow 2).mul
  (((hT t).contDiffAt.restrict_scalars ℝ).comp t hi.contDiffAt)
set_option maxHeartbeats 480000 in
lemma beK {F G:ℝ->ℂ} (hF:ContDiff ℝ 1 F) (hG:ContDiff ℝ 1 G) {A B ε η:ℝ} (hA:0≤A) (_hB:0≤B) (hε:0≤ε) (_hη:0≤η) (aKk: ∀ t,‖G t‖ ≤ A) (aKh: ∀ t,‖deriv G t‖ ≤ B) (fL: ∀ t,‖F t-G t‖ ≤ ε) (jN: ∀ t,‖deriv F t-deriv G t‖ ≤ η) :
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 |jW F-jW G| ≤ ε*B+(A+ε)*η:=by
 intro jW
 have hFi:IntervalIntegrable (fun t=>(F t).re*(deriv F t).im) volume 0 1:=
  ((Complex.continuous_re.comp hF.continuous).mul
   (Complex.continuous_im.comp hF.continuous_deriv_one)).intervalIntegrable _ _
 have hGi:IntervalIntegrable (fun t=>(G t).re*(deriv G t).im) volume 0 1:=
  ((Complex.continuous_re.comp hG.continuous).mul
   (Complex.continuous_im.comp hG.continuous_deriv_one)).intervalIntegrable _ _
 unfold jW
 rw [← intervalIntegral.integral_sub hFi hGi]
 have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
  (a:=(0:ℝ)) (b:=1) (C:=ε*B+(A+ε)*η) (fun t _ht=> show
   ‖(F t).re*(deriv F t).im-(G t).re*(deriv G t).im‖ ≤ _ from by
   have hFn: ‖F t‖ ≤ A+ε:=by
    calc
     _ = ‖(F t-G t)+G t‖:=by rw [sub_add_cancel]
     _ ≤ ‖F t-G t‖+‖G t‖:=norm_add_le _ _
     _≤ε+A:=add_le_add (fL t) (aKk t)
     _=_:=add_comm _ _
   have heq:(F t).re*(deriv F t).im-(G t).re*(deriv G t).im =
     (F t-G t).re*(deriv G t).im+(F t).re*(deriv F t-deriv G t).im:=by
    simp only [Complex.sub_re,Complex.sub_im]
    ring
   rw [heq]
   calc
    _ ≤ ‖(F t-G t).re*(deriv G t).im‖+‖(F t).re*(deriv F t-deriv G t).im‖:=norm_add_le _ _
    _ ≤ ‖F t-G t‖*‖deriv G t‖+‖F t‖*‖deriv F t-deriv G t‖:=by
     simp only [norm_mul,Real.norm_eq_abs]
     exact add_le_add
      (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
       (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
       (abs_nonneg _) (norm_nonneg _))
    _≤_:=add_le_add
     (mul_le_mul (fL t) (aKh t) (norm_nonneg _) hε)
     (mul_le_mul hFn (jN t) (norm_nonneg _) (add_nonneg hA hε)))
 simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hh
lemma ba3 {R K B C:ℝ} (hR:1≤R) (_hK:0≤K) (hB:0≤B) (hC:0≤C) :
 let N9 (K B C:ℝ):ℝ:=
   2*Real.pi*K*(3*B+C)+2*Real.pi*B*(2*B+C)
 (B/R^2)*(2*Real.pi*K*R)+(K*R+B/R^2)*(2*Real.pi*(2*B+C)/R^2) ≤
   N9 K B C/R:=by
 intro N9
 have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
 have hri:R⁻¹≤1:=inv_le_one_of_one_le₀ hR
 have ahv:0≤R⁻¹:=inv_nonneg.mpr hRp.le
 have hp:R⁻¹^4≤R⁻¹:=by
  calc
   _=R⁻¹*R⁻¹^3:=by ring
   _≤R⁻¹*1^3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ahv hri 3) ahv
   _=_:=by ring
 calc
  _=2*Real.pi*K*(3*B+C)*R⁻¹+2*Real.pi*B*(2*B+C)*R⁻¹^4:=by
   field_simp
   ring
  _≤2*Real.pi*K*(3*B+C)*R⁻¹+2*Real.pi*B*(2*B+C)*R⁻¹:=
   add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hp
    (show 0≤2*Real.pi*B*(2*B+C) by positivity))
  _=_:=by unfold N9;rw [div_eq_mul_inv];ring
lemma ba5 {F:ℂ->ℂ} {c:ℂ} {T:ℂ->ℂ} (mG: ∀ z:ℂ,z≠0->F z-z=c*z⁻¹+z⁻¹^2*T z⁻¹) {R:ℝ} (hR:0<R) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 let I4 (R:ℝ) (T:ℂ->ℂ) (t:ℝ):ℂ:=
   (aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹
 (fun t=>F (aW 0 R t)) =
   rj R c+I4 R T:=by
 intro aW rj I4
 funext t
 have hn:aW 0 R t≠0:=by
  have hh: ‖aW 0 R t‖ = R:=by
   simp only [aW,norm_circleMap_zero,abs_of_pos hR]
  intro he
  rw [he,norm_zero] at hh
  linarith
 have hh:=mG _ hn
 change F (aW 0 R t)=aW 0 R t+c/aW 0 R t +
  (aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹
 rw [div_eq_mul_inv]
 linear_combination hh
set_option maxHeartbeats 480000 in
lemma ba4 {F:ℂ->ℂ} {c:ℂ} {T:ℂ->ℂ} (mG: ∀ z:ℂ,z≠0->F z-z=c*z⁻¹+z⁻¹^2*T z⁻¹) {R B C:ℝ} (hR:1≤R) (hB:0≤B) (hC:0≤C) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 let N9 (K B C:ℝ):ℝ:=
   2*Real.pi*K*(3*B+C)+2*Real.pi*B*(2*B+C)
 ∀ (hT: ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹) (hb: ∀ t:ℝ,‖T (aW 0 R t)⁻¹‖ ≤ B) (hc: ∀ t:ℝ,‖deriv T (aW 0 R t)⁻¹‖ ≤ C),|jW (fun t=>F (aW 0 R t)) -
   (Real.pi*R^2-Real.pi*‖c‖^2/R^2)| ≤ N9 (1+‖c‖) B C/R:=by
 intro aW jW N9 hT hb hc
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 let I4 (R:ℝ) (T:ℂ->ℂ) (t:ℝ):ℂ:=
   (aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹
 have Yg: ∀ (R:ℝ) (hR:0<R) (c:ℂ),jW (rj R c)=Real.pi*R^2-Real.pi*‖c‖^2/R^2:=@Yg
 have baZ: ∀ {R:ℝ} (hR:1≤R) (c:ℂ) (t:ℝ),‖rj R c t‖ ≤ (1+‖c‖)*R:=@baZ
 have baY: ∀ {R:ℝ} (hR:1≤R) (c:ℂ) (t:ℝ),‖deriv (rj R c) t‖ ≤ 2*Real.pi*(1+‖c‖)*R:=@baY
 have ba0: ∀ {R:ℝ} (hR:0<R) (c:ℂ),ContDiff ℝ (⊤: ℕ∞) (rj R c):=@ba0
 have baT: ∀ {R B C:ℝ} (hR:1≤R) (_hB:0≤B) (hC:0≤C) {T:ℂ->ℂ} (t:ℝ) (hT:DifferentiableAt ℂ T (aW 0 R t)⁻¹) (hb: ‖T (aW 0 R t)⁻¹‖ ≤ B) (hc: ‖deriv T (aW 0 R t)⁻¹‖ ≤ C),‖deriv (I4 R T) t‖ ≤ 2*Real.pi*(2*B+C)/R^2:=@baT
 have baV: ∀ {R:ℝ} (hR:0<R) {T:ℂ->ℂ} (hT: ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹),ContDiff ℝ (⊤: ℕ∞) (I4 R T):=@baV
 have beK: ∀ {F G:ℝ->ℂ} (hF:ContDiff ℝ 1 F) (hG:ContDiff ℝ 1 G) {A B ε η:ℝ} (hA:0≤A) (_hB:0≤B) (hε:0≤ε) (_hη:0≤η) (aKk: ∀ t,‖G t‖ ≤ A) (aKh: ∀ t,‖deriv G t‖ ≤ B) (fL: ∀ t,‖F t-G t‖ ≤ ε) (jN: ∀ t,‖deriv F t-deriv G t‖ ≤ η),|jW F-jW G| ≤ ε*B+(A+ε)*η:=@beK
 have ba3: ∀ {R K B C:ℝ} (hR:1≤R) (_hK:0≤K) (hB:0≤B) (hC:0≤C),(B/R^2)*(2*Real.pi*K*R)+(K*R+B/R^2)*(2*Real.pi*(2*B+C)/R^2)≤N9 K B C/R:=@ba3
 have ba5: ∀ {F:ℂ->ℂ} {c:ℂ} {T:ℂ->ℂ} (mG: ∀ z:ℂ,z≠0->F z-z=c*z⁻¹+z⁻¹^2*T z⁻¹) {R:ℝ} (hR:0<R),(fun t=>F (aW 0 R t))=rj R c+I4 R T:=@ba5
 have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
 let γ:ℝ->ℂ:=fun t=>F (aW 0 R t)
 let G:=rj R c
 let E:=I4 R T
 have heq:γ=G+E:=ba5 mG hRp
 have hG:ContDiff ℝ (⊤: ℕ∞) G:=ba0 hRp c
 have hE:ContDiff ℝ (⊤: ℕ∞) E:=baV hRp hT
 have hγ:ContDiff ℝ (⊤: ℕ∞) γ:=by rw [heq];exact hG.add hE
 have fL (t:ℝ): ‖γ t-G t‖ ≤ B/R^2:=by
  rw [heq]
  simp only [Pi.add_apply,add_sub_cancel_left]
  change ‖(aW 0 R t)⁻¹^2*T (aW 0 R t)⁻¹‖ ≤ _
  rw [norm_mul,norm_pow,norm_inv]
  simp only [aW,norm_circleMap_zero,abs_of_pos hRp]
  calc
   _≤R⁻¹^2*B:=mul_le_mul_of_nonneg_left (hb t) (sq_nonneg _)
   _=_:=by field_simp
 have jN (t:ℝ): ‖deriv γ t-deriv G t‖ ≤ 2*Real.pi*(2*B+C)/R^2:=by
  rw [heq,deriv_add (hG.differentiable (by simp)).differentiableAt
   (hE.differentiable (by simp)).differentiableAt,add_sub_cancel_left]
  exact baT hR hB hC t (hT t).differentiableAt (hb t) (hc t)
 have hs:=beK (hγ.of_le (by simp)) (hG.of_le (by simp))
  (show 0≤(1+‖c‖)*R by positivity)
  (show 0≤2*Real.pi*(1+‖c‖)*R by positivity)
  (show 0≤B/R^2 by positivity) (show 0≤2*Real.pi*(2*B+C)/R^2 by positivity)
  (baZ hR c) (baY hR c) fL jN
 dsimp only [γ,G] at hs
 rw [Yg R hRp c] at hs
 exact hs.trans (ba3 hR (by positivity) hB hC)
lemma anB {F:ℂ->ℂ} {c:ℂ} {T:ℂ->ℂ} (hT:AnalyticAt ℂ T 0) (mG: ∀ z:ℂ,z≠0->F z-z=c*z⁻¹+z⁻¹^2*T z⁻¹) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 Tendsto (fun R:ℝ=>jW (fun t=>F (aW 0 R t)) -
   Real.pi*R^2) atTop (𝓝 0):=by
 intro aW jW
 let rj (R:ℝ) (c:ℂ) (t:ℝ):ℂ:=
   aW 0 R t+c/aW 0 R t
 let N9 (K B C:ℝ):ℝ:=
   2*Real.pi*K*(3*B+C)+2*Real.pi*B*(2*B+C)
 have Yg: ∀ (R:ℝ) (hR:0<R) (c:ℂ),jW (rj R c)=Real.pi*R^2-Real.pi*‖c‖^2/R^2:=@Yg
 have ase: ∀ {T:ℂ->ℂ} (hT:AnalyticAt ℂ T 0),∃ B C:ℝ,0≤B∧0≤C ∧ ∀ᶠ R:ℝ in atTop,1≤R ∧ ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹ ∧ ‖T (aW 0 R t)⁻¹‖ ≤ B ∧ ‖deriv T (aW 0 R t)⁻¹‖ ≤ C:=@ase
 have ba4: ∀ {F:ℂ->ℂ} {c:ℂ} {T:ℂ->ℂ} (mG: ∀ z:ℂ,z≠0->F z-z=c*z⁻¹+z⁻¹^2*T z⁻¹) {R B C:ℝ} (hR:1≤R) (hB:0≤B) (hC:0≤C) (hT: ∀ t:ℝ,AnalyticAt ℂ T (aW 0 R t)⁻¹) (hb: ∀ t:ℝ,‖T (aW 0 R t)⁻¹‖ ≤ B) (hc: ∀ t:ℝ,‖deriv T (aW 0 R t)⁻¹‖ ≤ C),|jW (fun t=>F (aW 0 R t)) - (Real.pi*R^2-Real.pi*‖c‖^2/R^2)| ≤ N9 (1+‖c‖) B C/R:=@ba4
 obtain ⟨B,C,hB,hC,vz⟩:=ase hT
 let M:=N9 (1+‖c‖) B C
 have br:Tendsto (fun R:ℝ=>M/R) atTop (𝓝 0):=by
  simpa only [div_eq_mul_inv,mul_zero] using
   (tendsto_const_nhds.mul (tendsto_inv_atTop_zero:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0)))
 have f9:Tendsto (fun R:ℝ=>jW (fun t=>F (aW 0 R t)) -
   jW (rj R c)) atTop (𝓝 0):=by
  apply squeeze_zero_norm' _ br
  filter_upwards [vz] with R hR
  rw [Real.norm_eq_abs,Yg R
   (lt_of_lt_of_le zero_lt_one hR.1) c]
  exact ba4 mG hR.1 hB hC
   (fun t=>(hR.2 t).1) (fun t=>(hR.2 t).2.1) (fun t=>(hR.2 t).2.2)
 have lM:Tendsto (fun R:ℝ=>jW (rj R c) -
   Real.pi*R^2) atTop (𝓝 0):=by
  have hh:Tendsto (fun R:ℝ=>(-Real.pi*‖c‖^2)*(R⁻¹)^2) atTop (𝓝 0):=by
   simpa only [zero_pow (by norm_num:(2:ℕ)≠0),mul_zero] using
    ((tendsto_inv_atTop_zero:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0)).pow 2).const_mul
     (-Real.pi*‖c‖^2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [Yg R hR c]
  simp only [div_eq_mul_inv,inv_pow]
  ring
 have hh:=f9.add lM
 convert (postTransparency:=.instances) hh using 1
 ·funext R
  ring
 ·simp
section J
open Metric Bornology Asymptotics
lemma aG4 {F:ℂ->ℂ} {R:ℝ} (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (hn:(fun z=>F z-z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let jW (γ:ℝ->ℂ):ℝ:=
   ∫ t in (0:ℝ)..1,(γ t).re*(deriv γ t).im
 ∀ᶠ a:ℝ in atTop,0<jW (fun t=>F (aW 0 a t)):=by
 intro aW jW
 have hd: ∀ᶠ z in cobounded ℂ,DifferentiableAt ℂ F z:=by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
  exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
 obtain ⟨c,T,hT,he⟩:=anC hd (Eb hn)
 have hl:=anB hT he
 have bh:=hl.eventually (lt_mem_nhds (show (-1:ℝ)<0 by norm_num))
 filter_upwards [bh,eventually_ge_atTop (1:ℝ)] with a ha ha1
 have hs:(1:ℝ)≤a^2:=one_le_pow₀ ha1
 have hp:=Real.pi_gt_three
 nlinarith
end J
lemma bcE {f:ℝ->ℝ} {a b x:ℝ}
  (hx:x∈Ioo a b) (hf:ContinuousOn f (Ioo a b)) (hi:InjOn f (Ioo a b)) :
  f '' Ioo a b∈𝓝 (f x):=by
 obtain ⟨u,hau,hux⟩:=exists_between hx.1
 obtain ⟨v,hxv,hvb⟩:=exists_between hx.2
 have hu:u∈Ioo a b:=⟨hau,hux.trans hx.2⟩
 have hv:v∈Ioo a b:=⟨hx.1.trans hxv,hvb⟩
 rcases hf.strictMonoOn_of_injOn_Ioo (hx.1.trans hx.2) hi with hm | hm
 ·have aTZ:=hm hu hx hux
  have aUU:=hm hx hv hxv
  apply mem_of_superset (Ioo_mem_nhds aTZ aUU)
  exact fun y hy=> isPreconnected_Ioo.intermediate_value hu hv hf ⟨hy.1.le,hy.2.le⟩
 ·have aUn:=hm hx hv hxv
  have aUT:=hm hu hx hux
  apply mem_of_superset (Ioo_mem_nhds aUn aUT)
  exact fun y hy=> isPreconnected_Ioo.intermediate_value hv hu hf ⟨hy.1.le,hy.2.le⟩
lemma bcH {f:ℝ->ℝ} {U:Set ℝ}
  (hU:IsOpen U) (hf:ContinuousOn f U) (hi:InjOn f U):IsOpen (f '' U):=by
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨x,hx,rfl⟩
 obtain ⟨a,b,⟨hax,hxb⟩,hab⟩:=mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
 exact mem_of_superset (bcE ⟨hax,hxb⟩
  (hf.mono hab) (hi.mono hab)) (image_mono hab)
set_option maxHeartbeats 480000 in
lemma aw7
  {M N:Type} [TopologicalSpace M] [TopologicalSpace N]
  {f:M->N} (hf:Continuous f) (hi:Injective f)
  (c:OpenPartialHomeomorph ℝ M) (d:OpenPartialHomeomorph N ℝ)
  {x:M} (hx:x∈c.target) (hfx:f x∈d.source)
  {U:Set M} (hU:IsOpen U) (hxU:x∈U):f '' U∈𝓝 (f x):=by
 let V:Set ℝ:=c.source∩c ⁻¹' (U∩f ⁻¹' d.source)
 let g:ℝ->ℝ:=fun r=>d (f (c r))
 have hV:IsOpen V:=c.isOpen_inter_preimage (hU.inter (d.open_source.preimage hf))
 have hcd (r:ℝ) (hr:r∈V):f (c r)∈d.source:=hr.2.2
 have hg:ContinuousOn g V:=d.continuousOn.comp
  (hf.comp_continuousOn (c.continuousOn.mono inter_subset_left)) hcd
 have hgi:InjOn g V:=by
  intro r hr s hs he
  exact c.injOn hr.1 hs.1 (hi (d.injOn (hcd r hr) (hcd s hs) he))
 have hG:=bcH hV hg hgi
 have hGt:g '' V⊆d.target:=by
  rintro y ⟨r,hr,rfl⟩
  exact d.map_source (hcd r hr)
 have hW:IsOpen (d.symm '' (g '' V)):=
  d.symm.isOpen_image_of_subset_source hG hGt
 have hcx:c.symm x∈V:=by
  refine ⟨c.map_target hx,?_⟩
  change c (c.symm x)∈U∧f (c (c.symm x))∈d.source
  simpa only [c.right_inv hx] using And.intro hxU hfx
 have hxg:g (c.symm x)=d (f x):=by
  dsimp only [g]
  rw [c.right_inv hx]
 have hxW:f x∈d.symm '' (g '' V):=
  ⟨d (f x),⟨c.symm x,hcx,hxg⟩,d.left_inv hfx⟩
 apply mem_of_superset (hW.mem_nhds hxW)
 rintro y ⟨s,⟨r,hr,rfl⟩,rfl⟩
 exact ⟨c r,hr.2.1,(d.left_inv (hcd r hr)).symm⟩
lemma aER (z:Circle) :
  ∃ c:OpenPartialHomeomorph ℝ Circle,z∈c.target:=by
 let:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
 let e:=AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
 have nQ:((1/2:ℝ):AddCircle (1:ℝ))≠0:=by
  intro h
  have hh:=(AddCircle.coe_eq_coe_iff_of_mem_Ico
   (show (1/2:ℝ)∈Ico 0 (0+1) by norm_num)
   (show (0:ℝ)∈Ico 0 (0+1) by norm_num)).mp h
  norm_num at hh
 obtain ⟨a,ha⟩: ∃ a:ℝ,e.symm z≠(a:AddCircle (1:ℝ)):=by
  by_cases hz:e.symm z=0
  ·exact ⟨1/2,by simpa only [hz] using nQ.symm⟩
  ·exact ⟨0,hz⟩
 refine ⟨(AddCircle.openPartialHomeomorphCoe (1:ℝ) a).trans e.toOpenPartialHomeomorph,?_⟩
 rw [OpenPartialHomeomorph.trans_target]
 exact ⟨mem_univ _,ha⟩
lemma a0Q {M:Type} [TopologicalSpace M] [ChartedSpace ℝ M]
  {f:Circle->M} (hf:Continuous f) (hi:Injective f):IsOpenMap f:=by
 intro U hU
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨z,hz,rfl⟩
 obtain ⟨c,hc⟩:=aER z
 exact aw7 hf hi c (chartAt ℝ (f z))
  hc (mem_chart_source ℝ (f z)) hU hz
section J
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 480000 in
lemma bc0 (H:ℂ ≃ₜ ℂ) {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ ∞ f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ht:fb f t) (a9:frontier (ag H)⊆{z | f z=t}),IsOpen {z:{w:ℂ // f w=t} | z.val∈frontier (ag H)}:=by
 intro fb ag ht a9
 let Ig {f:ℂ->ℝ} {t:ℝ}
   (e:OpenPartialHomeomorph ℂ (ℝ × ℝ))
   (he: ∀ w,(e w).1=f w) (z:{w // f w=t}) (y:ℝ):{w // f w=t}:=by
  classical
  exact if h:(t,y)∈e.target then
   ⟨e.symm (t,y),by
    rw [← he,e.right_inv h]⟩
  else z
 let am9 {f:ℂ->ℝ} {t:ℝ}
   (e:OpenPartialHomeomorph ℂ (ℝ × ℝ))
   (he: ∀ w,(e w).1=f w) (z:{w // f w=t}) :
   OpenPartialHomeomorph {w // f w=t} ℝ:={
  toFun w:=(e w).2
  invFun:=Ig e he z
  source:=Subtype.val ⁻¹' e.source
  target:=(fun y:ℝ=>(t,y)) ⁻¹' e.target
  map_source':=by
   intro w hw
   change (t,(e w).2)∈e.target
   have hp:(t,(e w).2)=e w:=
    Prod.ext ((he w).trans w.property).symm rfl
   rw [hp]
   exact e.map_source hw
  map_target':=by
   intro y hy
   change (Ig e he z y:ℂ)∈e.source
   rw [Nl e he z hy]
   exact e.map_target hy
  left_inv':=by
   intro w hw
   apply Subtype.ext
   have hw':(t,(e w).2)∈e.target:=by
    have hp:(t,(e w).2)=e w:=
     Prod.ext ((he w).trans w.property).symm rfl
    rw [hp]
    exact e.map_source hw
   rw [Nl e he z hw']
   have hp:(t,(e w).2)=e w:=
    Prod.ext ((he w).trans w.property).symm rfl
   rw [hp,e.left_inv hw]
  right_inv':=by
   intro y hy
   rw [Nl e he z hy,e.right_inv hy]
  open_source:=e.open_source.preimage continuous_subtype_val
  open_target:=e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun:=
   (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hw=>hw)).snd
  continuousOn_invFun:=by
   apply continuousOn_iff_continuous_domRestrict.mpr
   apply continuous_induced_rng.mpr
   have hc:ContinuousOn (fun y:ℝ=>(Ig e he z y:ℂ))
     {y | (t,y)∈e.target}:=by
    apply (e.continuousOn_symm.comp
     (continuous_const.prodMk continuous_id).continuousOn (fun _ hy=>hy)).congr
    intro y hy
    exact Nl e he z hy
   exact continuousOn_iff_continuous_domRestrict.mp hc}
 let Bj {f:ℂ->ℝ} {t:ℝ}
   (hf:ContDiff ℝ (⊤: ℕ∞) f) (ht:fb f t) (z:{w // f w=t}) :
   OpenPartialHomeomorph ℂ (ℝ × ℝ):=
  Classical.choose (zE hf (ht z z.property))
 let aoh {f:ℂ->ℝ} {t:ℝ}
   (hf:ContDiff ℝ (⊤: ℕ∞) f) (ht:fb f t) :
   ChartedSpace ℝ {w // f w=t}:={
  atlas:=Set.range (fun z=>am9 (Bj hf ht z)
   (YD hf ht z).2.1 z)
  chartAt z:=am9 (Bj hf ht z)
   (YD hf ht z).2.1 z
  mem_chart_source z:=(YD hf ht z).1
  chart_mem_atlas z:=Set.mem_range_self z}
 let:=aoh hf ht
 let g:Circle->{w:ℂ // f w=t}:=fun z =>
  ⟨H z,a9 (by rw [l8];exact mem_image_of_mem H z.property)⟩
 have hg:Continuous g:=(H.continuous.comp continuous_subtype_val).subtype_mk _
 have hgi:Injective g:=by
  intro z w he
  exact Subtype.val_injective (H.injective (congrArg Subtype.val he))
 have ho:=(a0Q hg hgi).isOpen_range
 have he:range g={z:{w:ℂ // f w=t} | z.val∈frontier (ag H)}:=by
  ext z
  constructor
  ·rintro ⟨w,rfl⟩
   rw [mem_ofPred_eq,l8]
   exact mem_image_of_mem H w.property
  ·intro hz
   rw [mem_ofPred_eq,l8] at hz
   obtain ⟨w,hw,he⟩:=hz
   exact ⟨⟨w,hw⟩,Subtype.ext he⟩
 rwa [he] at ho
end J
namespace al
section J
open scoped ContDiff
lemma a2G {a:ℂ} (ha:a≠0) (v:ℂ) :
 let wv (a w:ℂ):ℝ:=
  (Complex.log (w/a)).im/(2*Real.pi)+Complex.arg a/(2*Real.pi)
 fderiv ℝ (wv a) a v=(v/a).im/(2*Real.pi):=by
 intro wv
 have hsl:a/a∈Complex.slitPlane:=by simpa only [div_self ha] using Complex.one_mem_slitPlane
 have hd:HasDerivAt (fun w:ℂ=>Complex.log (w/a)) a⁻¹ a:=by
  simpa only [id_eq,div_self ha,div_one,one_div] using ((hasDerivAt_id a).div_const a).clog hsl
 have hi:=Complex.imCLM.hasFDerivAt.comp a (hd.hasFDerivAt.restrictScalars ℝ)
 have hh:=(hi.mul_const (2*Real.pi)⁻¹).add_const (Complex.arg a/(2*Real.pi))
 have he:wv a =
   (fun w=>(Complex.imCLM (Complex.log (w/a)))*(2*Real.pi)⁻¹ +
    Complex.arg a/(2*Real.pi)):=by
  funext w
  simp only [wv,Complex.imCLM_apply,div_eq_mul_inv]
 dsimp only [Function.comp_def] at hh
 rw [he,hh.fderiv]
 change (2*Real.pi)⁻¹*(v*a⁻¹).im=_
 simp only [div_eq_mul_inv]
 ring
lemma ao5 :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 bZ bS {z:ℂ | z≠0}:=by
 intro bS bZ
 let wv (a w:ℂ):ℝ:=
  (Complex.log (w/a)).im/(2*Real.pi)+Complex.arg a/(2*Real.pi)
 apply sh.mpr
 intro a ha
 refine ⟨wv a,WV ha,?_⟩
 filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ha] with w hw
 exact WU ha hw
set_option maxHeartbeats 480000 in
lemma atX {a:ℂ} (ha:a≠0) (v:ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 bL bS a v=(v/a).im/(2*Real.pi):=by
 intro bS gu iH k0 bL
 let wv (a w:ℂ):ℝ:=
  (Complex.log (w/a)).im/(2*Real.pi)+Complex.arg a/(2*Real.pi)
 have tX: ∀ {z:ℂ} (hz:z≠0),ContinuousAt bS z:=@tX
 have WU: ∀ {a w:ℂ} (ha:a≠0) (hw:w≠0),(wv a w:UnitAddCircle)=bS w:=@WU
 have vg: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),bL f x=fderiv ℝ u x:=@vg
 have a2G: ∀ {a:ℂ} (ha:a≠0) (v:ℂ),fderiv ℝ (wv a) a v=(v/a).im/(2*Real.pi):=@a2G
 have he:(fun w=>(wv a w:UnitAddCircle))=ᶠ[𝓝 a] bS:=by
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ha] with w hw
  exact WU ha hw
 rw [vg (tX ha)
  (WV ha).continuousAt he]
 exact a2G ha v
end J
end al
section J
open al
open scoped ContDiff
lemma bfq (c:ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let qA (c z:ℂ):UnitAddCircle:=bS (z-c)
 bZ (qA c) {z | z≠c}:=by
 intro bS bZ qA
 intro z hz a ha
 exact (ao5 (z-c) (sub_ne_zero.mpr hz) a ha).comp (f:=fun w:ℂ=>w-c) z
  (contDiffAt_id.sub contDiffAt_const)
set_option maxHeartbeats 480000 in
lemma atV (c:ℂ) {z:ℂ} (hz:z≠c) (v:ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let qA (c z:ℂ):UnitAddCircle:=bS (z-c)
 bL (qA c) z v=(v/(z-c)).im/(2*Real.pi):=by
 intro bS gu iH k0 bL qA
 have atX: ∀ {a:ℂ} (ha:a≠0) (v:ℂ),bL bS a v=(v/a).im/(2*Real.pi):=@atX
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 have BV: ∀ {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=@BV
 have ao5:bZ bS {z:ℂ | z≠0}:=@ao5
 have hh:=BV (f:=fun w:ℂ=>w-c) (isOpen_ne_fun continuous_id continuous_const)
  ao5
  (differentiableAt_id.sub (differentiableAt_const c)) (sub_ne_zero.mpr hz)
 change bL (bS∘(fun w:ℂ=>w-c)) z v=_
 rw [hh]
 simp only [ContinuousLinearMap.comp_apply,fderiv_sub_const,fderiv_fun_id,
  ContinuousLinearMap.id_apply]
 exact atX (sub_ne_zero.mpr hz) v
lemma at0 (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let fl (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ):ℝ:=
  d3 (φ*fun z=>bL u z 1)
   (φ*fun z=>bL u z Complex.I) γ
 fl φ u γ =
   ∫ t in (0:ℝ)..1,φ (γ t)*bL u (γ t) (deriv γ t):=by
 intro gu iH k0 bL d3 fl
 unfold fl d3
 apply intervalIntegral.integral_congr
 intro t _
 dsimp only [Pi.mul_apply]
 conv_rhs=>rw [qH]
 ring
lemma biY (c:ℂ) (r t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 HasDerivAt (aW c r)
   ((aW c r t-c)*Complex.I*(2*Real.pi)) t:=by
 intro aW
 have he:aW c r=fun s=>c+aW 0 r s:=by
  funext s
  simp [aW,circleMap]
 rw [he]
 simpa only [aW,circleMap,zero_add,add_sub_cancel_left] using
  (yM r t).const_add c
lemma aqx (c:ℂ) {r:ℝ} (hr:0<r) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 aW c r t≠c:=by
 intro aW
 exact circleMap_ne_center hr.ne'
set_option maxHeartbeats 480000 in
lemma atA (c:ℂ) {r:ℝ} (hr:0<r) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let fl (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ):ℝ:=
  d3 (φ*fun z=>bL u z 1)
   (φ*fun z=>bL u z Complex.I) γ
 let qA (c z:ℂ):UnitAddCircle:=bS (z-c)
 fl (fun _=>1) (qA c) (aW c r)=1:=by
 intro bS gu iH k0 bL d3 aW fl qA
 have atV: ∀ (c:ℂ) {z:ℂ} (hz:z≠c) (v:ℂ),bL (qA c) z v=(v/(z-c)).im/(2*Real.pi):=@atV
 have at0: ∀ (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ),fl φ u γ = ∫ t in (0:ℝ)..1,φ (γ t)*bL u (γ t) (deriv γ t):=@at0
 have biY: ∀ (c:ℂ) (r t:ℝ),HasDerivAt (aW c r) ((aW c r t-c)*Complex.I*(2*Real.pi)) t:=@biY
 have aqx: ∀ (c:ℂ) {r:ℝ} (hr:0<r) (t:ℝ),aW c r t≠c:=@aqx
 rw [at0]
 have he (t:ℝ):(1:ℝ)*bL (qA c)
   (aW c r t) (deriv (aW c r) t)=1:=by
  rw [one_mul,atV c (aqx c hr t),
   (biY c r t).deriv]
  have hn:aW c r t-c≠0:=sub_ne_zero.mpr (aqx c hr t)
  rw [mul_assoc,mul_div_cancel_left₀ _ hn]
  simp [Complex.mul_im]
 simp only [he,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
end J
set_option maxHeartbeats 480000 in
lemma bc7 (H:ℂ ≃ₜ ℂ) {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ (⊤: ℕ∞) f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ht:fb f t) (a9:frontier (ag H)⊆{z | f z=t}) {x:ℂ} (hx:x∈frontier (ag H)) {U V:Set ℂ} (hU:IsOpen U) (hV:IsOpen V) (hxU:x∈U) (hxV:x∈V) (hp: ∀ y∈U,t<f y->y∈ag H) (hm: ∀ y∈V,f y<t->y∈ag H),False:=by
 intro fb ag ht a9 x hx U V hU hV hxU hxV hp hm
 obtain ⟨e,hxe,he,_,_⟩:=zE hf (ht x (a9 hx))
 obtain ⟨r,hr,hb⟩:=Q6 e hxe (hU.inter hV) ⟨hxU,hxV⟩
 have hx1:(e x).1=t:=(he x).trans (a9 hx)
 rw [hx1] at hb
 have hBt:Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)⊆e.target:=
  fun _ h=>(hb h).1
 have hfq (q:ℝ × ℝ) (hq:q∈e.target):f (e.symm q)=q.1:=by
  rw [← he,e.right_inv hq]
 rcases aka H f t e he a9 hx hxe hr hBt with h | h
 ·let q:ℝ × ℝ:=(t-r/2,(e x).2)
  have hq:q∈Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r):=by
   constructor <;> constructor <;> dsimp [q] <;> linarith
  have hqb:q∈Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r):=
   ⟨⟨hq.1.1,by dsimp [q];linarith⟩,hq.2⟩
  have hj:e.symm q∈ag H:=hm _ (hb hqb).2.2 (by
   rw [hfq q (hBt hqb)];exact hq.1.2)
  exact h.2 ⟨q,hq,rfl⟩ (subset_closure hj)
 ·let q:ℝ × ℝ:=(t+r/2,(e x).2)
  have hq:q∈Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r):=by
   constructor <;> constructor <;> dsimp [q] <;> linarith
  have hqb:q∈Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r):=
   ⟨⟨by dsimp [q];linarith,hq.1.2⟩,hq.2⟩
  have hj:e.symm q∈ag H:=hp _ (hb hqb).2.1 (by
   rw [hfq q (hBt hqb)];exact hq.1.1)
  exact h.2 ⟨q,hq,rfl⟩ (subset_closure hj)
lemma bc3 (H:ℂ ≃ₜ ℂ) {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ (⊤: ℕ∞) f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ht:fb f t) (a9:frontier (ag H)⊆{z | f z=t}),∃ U:Set ℂ,IsOpen U∧frontier (ag H)⊆U ∧
   ((∀ y∈U,t<f y->y∈ag H) ∨
    (∀ y∈U,f y<t->y∈ag H)):=by
 intro fb ag ht a9
 let P:Set ℂ:={x | ∃ U:Set ℂ,IsOpen U∧x∈U ∧
  ∀ y∈U,t<f y->y∈ag H}
 let M:Set ℂ:={x | ∃ U:Set ℂ,IsOpen U∧x∈U ∧
  ∀ y∈U,f y<t->y∈ag H}
 have hP:IsOpen P:=by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U,hU,hxU,hp⟩
  exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy=>⟨U,hU,hy,hp⟩)
 have hM:IsOpen M:=by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U,hU,hxU,hp⟩
  exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy=>⟨U,hU,hy,hp⟩)
 have ay:frontier (ag H)⊆P∪M:=by
  intro x hx
  obtain ⟨U,hU,hxU,hp | hm⟩:=bc6 H hf ht a9 hx
  ·exact Or.inl ⟨U,hU,hxU,hp⟩
  ·exact Or.inr ⟨U,hU,hxU,hm⟩
 have av (x:ℂ) (hx:x∈frontier (ag H)) (hp:x∈P) (hm:x∈M):False:=by
  obtain ⟨U,hU,hxU,hp⟩:=hp
  obtain ⟨V,hV,hxV,hm⟩:=hm
  exact bc7 H hf ht a9 hx hU hV hxU hxV hp hm
 have halts:frontier (ag H)⊆P∨frontier (ag H)⊆M:=by
  by_contra! hh
  obtain ⟨x,hx,hxP⟩:=Set.not_subset.mp hh.1
  obtain ⟨y,hy,hyM⟩:=Set.not_subset.mp hh.2
  have hxM:x∈M:=(ay hx).resolve_left hxP
  have hyP:y∈P:=(ay hy).resolve_right hyM
  obtain ⟨z,hz,hzP,hzM⟩:=(pw H).isPreconnected
   P M hP hM ay ⟨y,hy,hyP⟩ ⟨x,hx,hxM⟩
  exact av z hz hzP hzM
 rcases halts with hp | hm
 ·refine ⟨P,hP,hp,Or.inl ?_⟩
  rintro y ⟨U,_,hy,h⟩ hf
  exact h y hy hf
 ·refine ⟨M,hM,hm,Or.inr ?_⟩
  rintro y ⟨U,_,hy,h⟩ hf
  exact h y hy hf
section J
open Metric
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma biT
  {f:ℂ->ℝ} {V:ℂ->ℂ} (hf:ContDiff ℝ ∞ f) (hV:ContDiff ℝ ∞ V)
  {K U:Set ℂ} (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
  (a0: ∀ x∈K,0<fderiv ℝ f x (V x)) :
  ∃ δ>0,∀ x∈K,∀ r∈Ioc (0:ℝ) δ,
   f (x-r • V x)<f x∧f x<f (x+r • V x) ∧
    x-r • V x∈U∧x+r • V x∈U:=by
 let D:ℝ × ℂ->ℝ:=fun p=>fderiv ℝ f (p.2+p.1 • V p.2) (V p.2)
 let W:Set (ℝ × ℂ):={p | 0<D p∧p.2+p.1 • V p.2∈U}
 have Mp:Continuous (fun p:ℝ × ℂ=>p.2+p.1 • V p.2):=
  continuous_snd.add (continuous_fst.smul (hV.continuous.comp continuous_snd))
 have hD:Continuous D:=
  ((hf.continuous_fderiv (by simp)).comp Mp).clm_apply (hV.continuous.comp continuous_snd)
 have hW:IsOpen W:=(isOpen_lt continuous_const hD).inter (hU.preimage Mp)
 have hCW:({0}:Set ℝ) ×ˢ K⊆W:=by
  rintro ⟨r,x⟩ ⟨hr,hx⟩
  simp only [mem_singleton_iff] at hr
  subst r
  simpa only [W,D,zero_smul,add_zero,mem_ofPred_eq] using And.intro (a0 x hx) (hKU hx)
 obtain ⟨δ,hδ,AB⟩:=(isCompact_singleton.prod hK).exists_cthickening_subset_open hW hCW
 have hbound (x:ℂ) (hx:x∈K) (r:ℝ) (hr:r∈Icc (-δ) δ) :
   0<D (r,x)∧x+r • V x∈U:=by
  apply AB
  apply mem_cthickening_of_dist_le (r,x) (0,x) δ ({0} ×ˢ K) ⟨rfl,hx⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,sub_zero]
  exact abs_le.mpr hr
 have dc (x:ℂ) (hx:x∈K):StrictMonoOn (fun r:ℝ=>f (x+r • V x)) (Icc (-δ) δ):=by
  apply strictMonoOn_of_deriv_pos (f:=fun r:ℝ=>f (x+r • V x)) (convex_Icc _ _) (hf.continuous.comp
   (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  intro r hr
  have hd:HasDerivAt (fun s:ℝ=>f (x+s • V x)) (D (r,x)) r:=by
   have hi:=((hasDerivAt_id r).smul_const (V x)).const_add x
   have hh:=(hf.differentiable (by simp) (x+r • V x)).hasFDerivAt.comp_hasDerivAt r hi
   convert! hh using 1
   simp only [D,one_smul]
  rw [hd.deriv]
  exact (hbound x hx r (interior_subset hr)).1
 refine ⟨δ,hδ,?_⟩
 intro x hx r hr
 have ng: -r∈Icc (-δ) δ:=⟨by linarith [hr.2],by linarith [hr.1]⟩
 have hzero:(0:ℝ)∈Icc (-δ) δ:=⟨by linarith,hδ.le⟩
 have ahi:r∈Icc (-δ) δ:=⟨by linarith [hr.1],hr.2⟩
 have hlo:=dc x hx ng hzero (by linarith [hr.1])
 have hhi:=dc x hx hzero ahi hr.1
 simpa only [zero_smul,add_zero,neg_smul,sub_eq_add_neg] using
  And.intro hlo (And.intro hhi (And.intro (hbound x hx (-r) ng).2 (hbound x hx r ahi).2))
end J
section J
open scoped ContDiff NNReal
lemma ash {V:ℂ->ℂ} {L:ℝ≥0}
  (hV:LipschitzWith L V) :
  ApproximatesLinearOn (fun z=>z+V z) ((ContinuousLinearEquiv.refl ℝ ℂ):ℂ →L[ℝ] ℂ)
   univ L:=by
 apply LipschitzOnWith.approximatesLinearOn
 rw [lipschitzOnWith_univ]
 convert (postTransparency:=.instances) hV using 1
 ext z
 simp
lemma bfk {V:ℂ->ℂ} {L:ℝ≥0} (hV:LipschitzWith L V) (hL:L<1) (hs:ContDiff ℝ ∞ V) :
 let El (V:ℂ->ℂ) {L:ℝ≥0}
   (hV:LipschitzWith L V) (hL:L<1):ℂ ≃ₜ ℂ:=
  (ash hV).toHomeomorph (fun z=>z+V z)
   (Or.inr (by simpa using hL))
 ContDiff ℝ ∞ (El V hV hL):=by
 intro El
 exact contDiff_id.add hs
lemma aYe {V:ℂ->ℂ} {L:ℝ≥0}
  (hV:LipschitzWith L V) (hL:L<1) {z:ℂ}
  (hd:DifferentiableAt ℝ V z) :
  Injective (fderiv ℝ (fun w=>w+V w) z):=by
 have hb:=norm_fderiv_le_of_lipschitz ℝ hV (x₀:=z)
 change Injective (fderiv ℝ (id+V) z)
 rw [fderiv_add differentiableAt_id hd,fderiv_id]
 apply (injective_iff_map_eq_zero _).mpr
 intro v hv
 have he:(fderiv ℝ V z) v = -v:=by
  change v+(fderiv ℝ V z) v=0 at hv
  exact eq_neg_of_add_eq_zero_right hv
 have hh: ‖v‖ ≤ (L:ℝ) * ‖v‖:=by
  calc
   ‖v‖ = ‖(fderiv ℝ V z) v‖:=by rw [he,norm_neg]
   _ ≤ ‖fderiv ℝ V z‖ * ‖v‖:=ContinuousLinearMap.le_opNorm _ _
   _≤(L:ℝ) * ‖v‖:=mul_le_mul_of_nonneg_right hb (norm_nonneg _)
 have hL':(L:ℝ)<1:=hL
 exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
end J
section J
open al
open scoped ContDiff
lemma Nd (H T:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ag (H.trans T)=T '' ag H:=by
 intro ag
 change (T∘H) '' Metric.ball 0 1=T '' (H '' Metric.ball 0 1)
 rw [image_image]
 rfl
end J
section J
open scoped ContDiff NNReal
lemma aoQ (V:ℂ->ℂ) {L:ℝ≥0} (hV:LipschitzWith L V) (hL:L<1) :
 let El (V:ℂ->ℂ) {L:ℝ≥0}
   (hV:LipschitzWith L V) (hL:L<1):ℂ ≃ₜ ℂ:=
  (ash hV).toHomeomorph (fun z=>z+V z)
   (Or.inr (by simpa using hL))
 let u1 (V:ℂ->ℂ) {L:ℝ≥0}
   (hV:LipschitzWith L V) (hL:L<1) (ρ:Icc (0:ℝ) 1):ℂ ≃ₜ ℂ:=
  El (fun z=>(ρ:ℝ) • V z) ((lipschitzWith_smul (ρ:ℝ)).comp hV) (by
   have hr: ‖(ρ:ℝ)‖₊ ≤ 1:=by
    change ‖(ρ:ℝ)‖ ≤ (1:ℝ)
    simpa only [Real.norm_eq_abs,abs_of_nonneg ρ.property.1] using ρ.property.2
   exact (mul_le_of_le_one_left (by positivity) hr).trans_lt hL)
 u1 V hV hL ⟨0,by norm_num⟩=Homeomorph.refl ℂ:=by
 intro El u1
 ext z
 change z+(0:ℝ) • V z=z
 simp
end J
section J
open scoped ContDiff
lemma a8n {V:ℂ->ℂ} {γ:ℝ->ℂ}
  (hV:ContDiff ℝ ∞ V) (hγ:ContDiff ℝ ∞ γ) (ρ t:ℝ) :
  deriv (fun s=>γ s+ρ • V (γ s)) t =
   deriv γ t+ρ • deriv (V∘γ) t:=by
 exact (((hγ.differentiable (by simp) t).hasDerivAt).add
  (((hV.comp hγ).differentiable (by simp) t).hasDerivAt.const_smul ρ)).deriv
lemma a8o {V:ℂ->ℂ} {γ:ℝ->ℂ}
  (hV:ContDiff ℝ ∞ V) (hγ:ContDiff ℝ ∞ γ) :
  Continuous (fun p:ℝ × ℝ=>deriv (fun t=>γ t+p.1 • V (γ t)) p.2):=by
 have he:(fun p:ℝ × ℝ=>deriv (fun t=>γ t+p.1 • V (γ t)) p.2) =
   (fun p=>deriv γ p.2+p.1 • deriv (V∘γ) p.2):=by
  funext p
  exact a8n hV hγ _ _
 rw [he]
 exact ((hγ.continuous_deriv (by simp)).comp continuous_snd).add
  (continuous_fst.smul (((hV.comp hγ).continuous_deriv (by simp)).comp continuous_snd))
end J
section J
open scoped ContDiff NNReal
set_option maxHeartbeats 480000 in
lemma aFF (H:ℂ ≃ₜ ℂ) {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ ∞ f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ht:fb f t) (a9:frontier (ag H)⊆{z | f z=t}),∃ (W:ℂ->ℂ) (L:ℝ≥0),ContDiff ℝ ∞ W∧HasCompactSupport W ∧
   LipschitzWith L W∧L<1 ∧
   ∀ ρ∈Ioc (0:ℝ) 1,∀ z∈frontier (ag H),
    z+ρ • W z∈ag H:=by
 intro fb ag ht a9
 let K:=frontier (ag H)
 have hK:IsCompact K:=(fM H).of_isClosed_subset
  isClosed_frontier frontier_subset_closure
 obtain ⟨V,L,hs,hc,hV,oz⟩:=aBz hf hK
  (fun z hz=>ht z (a9 hz))
 obtain ⟨U,hU,hKU,dR⟩:=bc3 H hf ht a9
 obtain ⟨δ,hδ,agr⟩:=biT hf hs hK hU hKU oz
 let ε:ℝ:=min δ (1/(2*((L:ℝ)+1)))
 have hL0:0≤(L:ℝ):=L.coe_nonneg
 have hε:0<ε:=lt_min hδ (by positivity)
 have aWE:ε≤δ:=min_le_left _ _
 have aWA:ε*(L:ℝ)<1:=by
  have hh:=(le_div_iff₀ (show 0<2*((L:ℝ)+1) by positivity)).mp
   (show ε≤1/(2*((L:ℝ)+1)) from min_le_right _ _)
  nlinarith
 have bh: ‖ε‖₊*L<1:=by
  change ‖ε‖*(L:ℝ)<1
  simpa only [Real.norm_eq_abs,abs_of_pos hε] using aWA
 have aTb: ‖-ε‖₊*L<1:=by simpa only [nnnorm_neg] using bh
 have hr (ρ:ℝ) (hρ:ρ∈Ioc (0:ℝ) 1):ρ*ε∈Ioc (0:ℝ) δ:=
  ⟨mul_pos hρ.1 hε,(mul_le_of_le_one_left hε.le hρ.2).trans aWE⟩
 rcases dR with hp | hm
 ·refine ⟨(fun z=>ε • V z),‖ε‖₊*L,
   (contDiff_const (c:=ε)).smul hs,hc.smul_left (f:=fun _:ℂ=>ε),
   (lipschitzWith_smul ε).comp hV,bh,?_⟩
  intro ρ hρ z hz
  have hh:=agr z hz (ρ*ε) (hr ρ hρ)
  rw [smul_smul]
  exact hp _ hh.2.2.2 (by rw [← show f z=t from a9 hz];exact hh.2.1)
 ·refine ⟨(fun z=>(-ε) • V z),‖-ε‖₊*L,
   (contDiff_const (c:=-ε)).smul hs,hc.smul_left (f:=fun _:ℂ => -ε),
   (lipschitzWith_smul (-ε)).comp hV,aTb,?_⟩
  intro ρ hρ z hz
  have hh:=agr z hz (ρ*ε) (hr ρ hρ)
  have hin:=hm _ hh.2.2.1 (by rw [← show f z=t from a9 hz];exact hh.1)
  simpa only [smul_smul,mul_neg,neg_smul,smul_neg,sub_eq_add_neg] using hin
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma aaG {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 (fun s:ℝ=>eR (s:UnitAddCircle)) ''
    Ioo (cP (bS a)) 1 =
   Metric.sphere (0:ℂ) 1 \ range (ib a ha):=by
 intro bS cP eR ib
 let α:=cP (bS a)
 have js: ∀ (θ:UnitAddCircle),cP θ∈Ico (0:ℝ) 1:=@js
 have Jp:Injective eR:=@Jp
 have yH: ∀ {z:ℂ} (hz: ‖z‖ = 1),eR (bS z)=z:=@yH
 have J1: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),0<cP (bS a):=@J1
 have J2: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) (t:unitInterval),cP (bS a)*(t:ℝ)∈Ico (0:ℝ) 1:=@J2
 have hα:0<α:=J1 ha ha1
 have lb:α<1:=(js _).2
 ext z
 constructor
 ·rintro ⟨s,hs,rfl⟩
  refine ⟨mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _),?_⟩
  rintro ⟨t,ht⟩
  have he:=Jp ht
  change ((α*(t:ℝ):ℝ):UnitAddCircle)=(s:UnitAddCircle) at he
  have ht':α*(t:ℝ)∈Ico (0:ℝ) (0+1):=by
   simpa only [zero_add] using J2 ha ha1 t
  have hs':s∈Ico (0:ℝ) (0+1):=by
   exact ⟨(hα.trans hs.1).le,by simpa using hs.2⟩
  have he':=(AddCircle.coe_eq_coe_iff_of_mem_Ico ht' hs').mp he
  have aTI:α*(t:ℝ)≤α:=mul_le_of_le_one_right hα.le t.property.2
  exact (not_lt_of_ge (he' ▸ aTI)) hs.1
 ·rintro ⟨hz,tf⟩
  let s:=cP (bS z)
  have hs:s∈Ico (0:ℝ) 1:=js _
  have he:eR (s:UnitAddCircle)=z:=by
   rw [show (s:UnitAddCircle)=bS z from AddCircle.coe_equivIco]
   exact yH (mem_sphere_zero_iff_norm.mp hz)
  have aTu:α< s:=by
   by_contra! hh
   let t:unitInterval:=⟨s/α,⟨div_nonneg hs.1 hα.le,(div_le_one hα).mpr hh⟩⟩
   apply tf
   refine ⟨t,?_⟩
   change eR ((α*(s/α):ℝ):UnitAddCircle)=z
   rw [mul_div_cancel₀ s hα.ne']
   exact he
  exact ⟨s,⟨aTu,hs.2⟩,he⟩
lemma a0A {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 IsConnected (Metric.sphere (0:ℂ) 1 \ range (ib a ha)):=by
 intro bS cP eR ib
 have js: ∀ (θ:UnitAddCircle),cP θ∈Ico (0:ℝ) 1:=@js
 have aaG: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),(fun s:ℝ=>eR (s:UnitAddCircle)) '' Ioo (cP (bS a)) 1=Metric.sphere (0:ℂ) 1 \ range (ib a ha):=@aaG
 rw [← aaG ha ha1]
 apply (isConnected_Ioo ((js (bS a)).2)).image
 exact ((continuous_subtype_val.comp
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
   (AddCircle.continuous_mk' (1:ℝ))).continuousOn
end J
section J
open Metric
lemma auA {V:Set ℂ} {x:ℂ} (hx:x∈V) :
  closure (connectedComponentIn V x)∩V⊆connectedComponentIn V x:=by
 have hc:IsPreconnected (closure (connectedComponentIn V x)∩V):=
  isPreconnected_connectedComponentIn.subset_closure
   (fun z hz=>⟨subset_closure hz,connectedComponentIn_subset V x hz⟩) inter_subset_left
 exact hc.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx),hx⟩
  inter_subset_right
lemma ac4 {E:Set ℂ} (hE:IsOpen E)
  {x z:ℂ} (hzE:z∈E)
  (hz:z∈closure (connectedComponentIn (E∩ball 0 1) x)) :
  ∃ r>0,ball z r∩ball 0 1⊆connectedComponentIn (E∩ball 0 1) x ∧
   ball z r∩sphere 0 1⊆closure (connectedComponentIn (E∩ball 0 1) x):=by
 obtain ⟨r,hr,bV⟩:=Metric.isOpen_iff.mp hE z hzE
 have hS:IsPreconnected (ball z r∩ball (0:ℂ) 1):=
  ((convex_ball z r).inter (convex_ball 0 1)).isPreconnected
 obtain ⟨a,ha,haC⟩:=mem_closure_iff.1 hz (ball z r) isOpen_ball (mem_ball_self hr)
 have haV:=connectedComponentIn_subset (E∩ball 0 1) x haC
 have aq:ball z r∩ball 0 1⊆E∩ball 0 1:=fun _ hy=>⟨bV hy.1,hy.2⟩
 have afR:ball z r∩ball 0 1⊆connectedComponentIn (E∩ball 0 1) x:=by
  have hh:=hS.subset_connectedComponentIn ⟨ha,haV.2⟩ aq
  rwa [← connectedComponentIn_eq haC] at hh
 refine ⟨r,hr,afR,?_⟩
 intro y hy
 apply closure_mono afR
 apply isOpen_ball.inter_closure
 rw [closure_ball _ one_ne_zero]
 exact ⟨hy.1,sphere_subset_closedBall hy.2⟩
lemma ayZ {E:Set ℂ} (hE:IsOpen E)
  (hEc:IsPreconnected E) (hC:(E∩sphere (0:ℂ) 1).Nonempty)
  {x:ℂ} (hx:x∈E∩ball 0 1) :
  (closure (connectedComponentIn (E∩ball 0 1) x)∩(E∩sphere 0 1)).Nonempty:=by
 let V:=E∩ball (0:ℂ) 1
 let A:=connectedComponentIn V x
 have hxA:x∈A:=mem_connectedComponentIn hx
 have hAo:IsOpen A:=(hE.inter isOpen_ball).connectedComponentIn
 have hAc:closure A⊆closedBall (0:ℂ) 1:=by
  apply closure_minimal ((connectedComponentIn_subset V x).trans (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
 by_contra pa
 have au:closure A∩E⊆A:=by
  intro y hy
  have hyn: ‖y‖ ≤ 1:=mem_closedBall_zero_iff.mp (hAc hy.1)
  by_cases ah2: ‖y‖ < 1
  ·exact auA hx ⟨hy.1,hy.2,mem_ball_zero_iff.mpr ah2⟩
  ·exact (pa ⟨y,hy.1,hy.2,mem_sphere_zero_iff_norm.mpr (le_antisymm hyn (not_lt.mp ah2))⟩).elim
 have hEA:E⊆A:=hEc.subset_of_closure_inter_subset hAo ⟨x,hx.1,hxA⟩ au
 obtain ⟨z,hzE,hzC⟩:=hC
 have hzV:=connectedComponentIn_subset V x (hEA hzE)
 have Hq: ‖z‖ < 1:=mem_ball_zero_iff.mp hzV.2
 exact (ne_of_lt Hq) (mem_sphere_zero_iff_norm.mp hzC)
lemma ac5 {E:Set ℂ} (hE:IsOpen E)
  (hEc:IsPreconnected E) (hC:IsPreconnected (E∩sphere (0:ℂ) 1))
  (hCn:(E∩sphere (0:ℂ) 1).Nonempty)
  {x:ℂ} (hx:x∈E∩ball 0 1) :
  E∩sphere 0 1⊆closure (connectedComponentIn (E∩ball 0 1) x):=by
 let C:=E∩sphere (0:ℂ) 1
 let A:=connectedComponentIn (E∩ball (0:ℂ) 1) x
 let:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hC
 let T:Set C:={z | z.val∈closure A}
 have hTc:IsClosed T:=isClosed_closure.preimage continuous_subtype_val
 have hTo:IsOpen T:=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨r,hr,_,iW⟩:=ac4 hE z.property.1 hz
  have hn: ∀ᶠ w:C in 𝓝 z,w.val∈ball z.val r:=
   continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  filter_upwards [hn] with w hw
  exact iW ⟨hw,w.property.2⟩
 have hTn:T.Nonempty:=by
  obtain ⟨z,hzA,hzC⟩:=ayZ hE hEc hCn hx
  exact ⟨⟨z,hzC⟩,hzA⟩
 have hTu:=(show IsClopen T from ⟨hTc,hTo⟩).eq_univ hTn
 intro z hz
 have hh:(⟨z,hz⟩:C)∈T:=hTu.symm ▸ mem_univ _
 exact hh
lemma a00 {E:Set ℂ} (hE:IsOpen E)
  (hEc:IsPreconnected E) (hC:IsPreconnected (E∩sphere (0:ℂ) 1)) :
  IsPreconnected (E∩ball 0 1):=by
 apply isPreconnected_of_forall_pair
 intro x hx y hy
 by_cases hCn:(E∩sphere (0:ℂ) 1).Nonempty
 ·let V:=E∩ball (0:ℂ) 1
  let A:=connectedComponentIn V x
  have hCA:=ac5 hE hEc hC hCn hx
  have hCB:=ac5 hE hEc hC hCn hy
  obtain ⟨z,hz⟩:=hCn
  obtain ⟨r,hr,aq,_⟩:=ac4 hE hz.1 (hCA hz)
  obtain ⟨b,hb,hbB⟩:=mem_closure_iff.1 (hCB hz) (ball z r) isOpen_ball (mem_ball_self hr)
  have hbV:=connectedComponentIn_subset V y hbB
  have hbA:b∈A:=aq ⟨hb,hbV.2⟩
  have heq:connectedComponentIn V y=A:=
   (connectedComponentIn_eq hbB).trans (connectedComponentIn_eq hbA).symm
  refine ⟨A,connectedComponentIn_subset V x,mem_connectedComponentIn hx,?_,
   isPreconnected_connectedComponentIn⟩
  rw [← heq]
  exact mem_connectedComponentIn hy
 ·have bV:E⊆ball (0:ℂ) 1:=by
   apply hEc.subset_of_closure_inter_subset isOpen_ball ⟨x,hx.1,hx.2⟩
   intro z hz
   rw [closure_ball _ one_ne_zero] at hz
   have hzn: ‖z‖ ≤ 1:=mem_closedBall_zero_iff.mp hz.1
   have hne: ‖z‖ ≠ 1:=fun he=>hCn ⟨z,hz.2,mem_sphere_zero_iff_norm.mpr he⟩
   exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hzn hne)
  exact ⟨E,fun z hz=>⟨hz,bV hz⟩,hx.1,hy.1,hEc⟩
lemma ay1 {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1)
  (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (t:unitInterval): ‖p t‖ ≤ 1:=by
 by_cases ht0:t=0
 ·simp only [ht0,p.source,ha,le_refl]
 by_cases ht1:t=1
 ·simp only [ht1,p.target,norm_one,le_refl]
 exact (hp t ⟨lt_of_le_of_ne bot_le (Ne.symm ht0),lt_of_le_of_ne le_top ht1⟩).le
set_option maxHeartbeats 480000 in
lemma ay0 {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 range p∩sphere (0:ℂ) 1⊆range (ib a ha):=by
 intro bS cP eR ib
 rintro z ⟨⟨t,rfl⟩,hz⟩
 by_cases ht0:t=0
 ·exact ⟨1,by simp only [ht0,p.source,(ib a ha).target]⟩
 by_cases ht1:t=1
 ·exact ⟨0,by simp only [ht1,p.target,(ib a ha).source]⟩
 have hh:=hp t ⟨lt_of_le_of_ne bot_le (Ne.symm ht0),lt_of_le_of_ne le_top ht1⟩
 exact (ne_of_lt hh (mem_sphere_zero_iff_norm.mp hz)).elim
lemma adT :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ (ai:aG) {a:ℂ} (p:Path a 1) (hi:Injective p) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1),∃ H:ℂ ≃ₜ ℂ,
   frontier (ag H)=range p∪range (ib a ha) ∧
   closure (ag H)⊆closedBall (0:ℂ) 1 ∧
   ag H⊆ball (0:ℂ) 1:=by
 intro bS aG ag cP eR ib ai a p hi hp ha ha1
 let rz {a:ℂ} (p:Path a a):C(UnitAddCircle,ℂ):=
  ⟨AddCircle.liftIco 1 0 p.extend,
   AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
 have uF: ∀ (H:ℂ ≃ₜ ℂ),interior (closure (ag H))=ag H:=@uF
 have sN: ∀ (H:ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (hH: ∀ z:Circle,H (z:ℂ)=γ z),frontier (ag H)=range γ:=@sN
 have abi: ∀ {a:ℂ} (p:Path a a),range (rz p)=range p:=@abi
 have xb: ∀ (a:ℂ) (ha: ‖a‖ = 1) (t:unitInterval),‖ib a ha t‖ = 1:=@xb
 have aew: ∀ (ai:aG) {a:ℂ} (p:Path a 1) (hi:Injective p) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1),∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H z=rz (p.trans (ib a ha)) ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm z):=@aew
 have ajZ: ∀ (H:ℂ ≃ₜ ℂ) (hf: ∀ z∈frontier (ag H),‖z‖ ≤ 1),closure (ag H)⊆Metric.closedBall (0:ℂ) 1:=@ajZ
 obtain ⟨H,hH⟩:=aew ai p hi hp ha ha1
 have hf:frontier (ag H)=range p∪range (ib a ha):=by
  rw [sN H _ hH]
  have hr:range (fun z:Circle=>rz (p.trans (ib a ha))
    ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm z)) =
    range (rz (p.trans (ib a ha))):=by
   ext z
   constructor
   ·rintro ⟨w,rfl⟩;exact mem_range_self _
   ·rintro ⟨w,rfl⟩
    exact ⟨(AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero) w,by simp⟩
  rw [hr,abi]
  exact Path.trans_range _ _
 have hc:closure (ag H)⊆closedBall (0:ℂ) 1:=by
  apply ajZ
  intro z hz
  rw [hf] at hz
  rcases hz with ⟨t,rfl⟩ | ⟨t,rfl⟩
  ·exact ay1 p ha hp t
  ·exact (xb a ha t).le
 refine ⟨H,hf,hc,?_⟩
 have hh:=interior_mono hc
 rwa [uF,interior_closedBall _ one_ne_zero] at hh
set_option maxHeartbeats 480000 in
lemma ac6 {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (H:ℂ ≃ₜ ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ (hf:frontier (ag H)=range p∪range (ib a ha)) (ds:ag H⊆ball (0:ℂ) 1),(closure (ag H))ᶜ∩sphere (0:ℂ) 1 =
   sphere (0:ℂ) 1 \ range (ib a ha):=by
 intro bS ag cP eR ib hf ds
 have ay0: ∀ {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1),range p∩sphere (0:ℂ) 1⊆range (ib a ha):=@ay0
 ext z
 constructor
 ·rintro ⟨hz,hzs⟩
  exact ⟨hzs,fun h=>hz (frontier_subset_closure (hf ▸ Or.inr h))⟩
 ·rintro ⟨hzs,hza⟩
  refine ⟨?_,hzs⟩
  rw [closure_eq_self_union_frontier,hf]
  rintro (hzJ | hzp | aVm)
  ·have hn: ‖z‖ < 1:=mem_ball_zero_iff.mp (ds hzJ)
   exact ne_of_lt hn (mem_sphere_zero_iff_norm.mp hzs)
  ·exact hza (ay0 p ha hp ⟨hzp,hzs⟩)
  ·exact hza aVm
lemma ay2 :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 ∀ (ai:aG) {a:ℂ} (p:Path a 1) (hi:Injective p) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1),∃ U V:Set ℂ,IsOpen U∧IsOpen V∧IsConnected U∧IsConnected V ∧
   Disjoint U V∧U∪V=ball 0 1 \ range p ∧
   frontier U∩ball 0 1=range p∩ball 0 1 ∧
   frontier V∩ball 0 1=range p∩ball 0 1:=by
 intro aG ai a p hi hp ha ha1
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have uF: ∀ (H:ℂ ≃ₜ ℂ),interior (closure (ag H))=ag H:=@uF
 have rY: ∀ (H:ℂ ≃ₜ ℂ),IsConnected (ag H):=@rY
 have Na: ∀ (H:ℂ ≃ₜ ℂ),IsConnected (closure (ag H))ᶜ:=@Na
 have xb: ∀ (a:ℂ) (ha: ‖a‖ = 1) (t:unitInterval),‖ib a ha t‖ = 1:=@xb
 have a0A: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),IsConnected (Metric.sphere (0:ℂ) 1 \ range (ib a ha)):=@a0A
 have adT: ∀ (ai:aG) {a:ℂ} (p:Path a 1) (hi:Injective p) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1),∃ H:ℂ ≃ₜ ℂ,frontier (ag H)=range p∪range (ib a ha)∧closure (ag H)⊆closedBall (0:ℂ) 1∧ag H⊆ball (0:ℂ) 1:=@adT
 have ac6: ∀ {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (H:ℂ ≃ₜ ℂ) (hf:frontier (ag H)=range p∪range (ib a ha)) (ds:ag H⊆ball (0:ℂ) 1),(closure (ag H))ᶜ∩sphere (0:ℂ) 1=sphere (0:ℂ) 1 \ range (ib a ha):=@ac6
 obtain ⟨H,hf,_,ds⟩:=adT ai p hi hp ha ha1
 let E:=(closure (ag H))ᶜ
 have hE:IsOpen E:=isClosed_closure.isOpen_compl
 have hec:E∩sphere (0:ℂ) 1=sphere (0:ℂ) 1 \ range (ib a ha):=
  ac6 p ha hp H hf ds
 have hC:IsConnected (E∩sphere (0:ℂ) 1):=by
  rw [hec]
  exact a0A ha ha1
 have hV:IsConnected (E∩ball (0:ℂ) 1):=by
  refine ⟨?_,a00 hE
   (Na H).isPreconnected hC.isPreconnected⟩
  obtain ⟨z,hzE,hzs⟩:=hC.nonempty
  apply closure_nonempty_iff.mp
  refine ⟨z,hE.inter_closure ?_⟩
  rw [closure_ball _ one_ne_zero]
  exact ⟨hzE,sphere_subset_closedBall hzs⟩
 have aMm:Disjoint (range (ib a ha)) (ball (0:ℂ) 1):=by
  apply Set.disjoint_left.mpr
  rintro z ⟨t,rfl⟩ hz
  have hn:=mem_ball_zero_iff.mp hz
  rw [xb a ha] at hn
  exact lt_irrefl _ hn
 have a5:frontier (ag H)∩ball (0:ℂ) 1=range p∩ball 0 1:=by
  rw [hf,union_inter_distrib_right,aMm.inter_eq,union_empty]
 have hEf:frontier E=frontier (ag H):=by
  change frontier (closure (ag H))ᶜ=_
  rw [frontier_compl,frontier,closure_closure,uF,
   frontier,(b2 H).interior_eq]
 refine ⟨ag H,E∩ball 0 1,b2 H,hE.inter isOpen_ball,
  rY H,hV,?_,?_,a5,?_⟩
 ·exact Set.disjoint_left.mpr (fun z hz hzE=>hzE.1 (subset_closure hz))
 ·ext z
  constructor
  ·rintro (hz | ⟨hzE,hzb⟩)
   ·refine ⟨ds hz,?_⟩
    intro hzp
    have i1:z∈frontier (ag H):=hf ▸ Or.inl hzp
    rw [frontier,(b2 H).interior_eq] at i1
    exact i1.2 hz
   ·refine ⟨hzb,fun hzp=>hzE (frontier_subset_closure (hf ▸ Or.inl hzp))⟩
  ·rintro ⟨hzb,hzp⟩
   by_cases hzJ:z∈ag H
   ·exact Or.inl hzJ
   ·right
    refine ⟨?_,hzb⟩
    change z∉closure (ag H)
    rw [closure_eq_self_union_frontier]
    rintro (hz | hz)
    ·exact hzJ hz
    ·have h:=a5 ▸ (show z∈frontier (ag H)∩ball 0 1 from ⟨hz,hzb⟩)
     exact hzp h.1
 ·rw [frontier_inter_open_inter isOpen_ball,hEf,a5]
 all_goals assumption
set_option maxHeartbeats 480000 in
lemma bi0 :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let cu:Prop:=
  ∀ p:C(unitInterval,ℂ),Injective p -> ‖p 0‖ = 1 -> ‖p 1‖ = 1 →
   (∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) →
   ∃ U V:Set ℂ,IsOpen U∧IsOpen V∧IsConnected U∧IsConnected V ∧
    Disjoint U V∧U∪V=Metric.ball 0 1 \ range p ∧
    frontier U∩Metric.ball 0 1=range p∩Metric.ball 0 1 ∧
    frontier V∩Metric.ball 0 1=range p∩Metric.ball 0 1
 ∀ (ai:aG),cu:=by
 intro aG cu ai
 intro p hi ha hb hp
 have hb0:p 1≠0:=by
  intro h
  rw [h,norm_zero] at hb
  exact zero_ne_one hb
 let R:=Homeomorph.mulLeft₀ (p 1) hb0
 let q:Path ((p 1)⁻¹*p 0) 1:={
  toFun:=fun t=>(p 1)⁻¹*p t
  continuous_toFun:=continuous_const.mul p.continuous
  source':=rfl
  target':=inv_mul_cancel₀ hb0}
 have hqp (t:unitInterval):R (q t)=p t:=by
  change p 1*((p 1)⁻¹*p t)=p t
  rw [← mul_assoc,mul_inv_cancel₀ hb0,one_mul]
 have ahq (t:unitInterval): ‖q t‖ = ‖p t‖:=by
  change ‖(p 1)⁻¹*p t‖ = ‖p t‖
  rw [norm_mul,norm_inv,hb,inv_one,one_mul]
 have hqa: ‖(p 1)⁻¹*p 0‖ = 1:=(ahq 0).trans ha
 have aSb:(p 1)⁻¹*p 0≠1:=by
  intro h
  have he:p 0=p 1:=by
   rw [← hqp 0]
   change p 1*((p 1)⁻¹*p 0)=p 1
   rw [h,mul_one]
  have hh:(0:unitInterval)=1:=hi he
  exact zero_ne_one (congrArg (fun t:unitInterval=>(t:ℝ)) hh)
 have hqi:Injective q:=fun s t he=>hi (by rw [← hqp s,← hqp t,he])
 have aSm: ∀ t∈Ioo (0:unitInterval) 1,‖q t‖ < 1:=by
  intro t ht
  rw [ahq]
  exact hp t ht
 obtain ⟨U,V,hU,hV,hUc,hVc,hd,hu,hfu,hfv⟩:=
  ay2 ai q hqi aSm hqa aSb
 have F7 (z:ℂ): ‖R z‖ = ‖z‖:=by
  change ‖p 1*z‖ = ‖z‖
  rw [norm_mul,hb,one_mul]
 have hRb:R '' ball (0:ℂ) 1=ball (0:ℂ) 1:=by
  ext z
  constructor
  ·rintro ⟨w,hw,rfl⟩
   simpa only [mem_ball_zero_iff,F7] using hw
  ·intro hz
   refine ⟨R.symm z,?_,R.apply_symm_apply z⟩
   rw [mem_ball_zero_iff,← F7,R.apply_symm_apply]
   exact mem_ball_zero_iff.mp hz
 have Sj:R '' range q=range p:=by
  rw [← range_comp]
  exact congrArg range (funext hqp)
 refine ⟨R '' U,R '' V,R.isOpenMap U hU,R.isOpenMap V hV,
  hUc.image R R.continuous.continuousOn,hVc.image R R.continuous.continuousOn,
  ?_,?_,?_,?_⟩
 ·rw [disjoint_iff_inter_eq_empty,← image_inter R.injective,hd.inter_eq,image_empty]
 ·rw [← image_union,hu,image_sdiff R.injective,hRb,Sj]
 ·rw [← R.image_frontier,← hRb,← image_inter R.injective,hfu,
   image_inter R.injective,Sj,hRb]
 ·rw [← R.image_frontier,← hRb,← image_inter R.injective,hfv,
   image_inter R.injective,Sj,hRb]
lemma ad7 {δ:ℝ} (hδ:0<δ) :
  ∃ r:ℝ,0<r∧r<1∧1-r<δ:=by
 obtain ⟨r,hr,hr1⟩:=exists_between (max_lt (by norm_num:(0:ℝ)<1)
  (by linarith:1-δ<1))
 exact ⟨r,(le_max_left _ _).trans_lt hr,hr1,by linarith [le_max_right (0:ℝ) (1-δ)]⟩
lemma Wh {r:ℝ} (_hr:0<r) (hr1:r<1)
  {z:ℂ} (hz: ‖z‖ ≤ 1):dist (r • z) z≤1-r:=by
 calc
  dist (r • z) z = ‖(r-1) • z‖:=by rw [dist_eq_norm,sub_smul,one_smul]
  _=(1-r) * ‖z‖:=by
   rw [norm_smul,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr1)];ring
  _≤(1-r)*1:=mul_le_mul_of_nonneg_left hz (by linarith)
  _=1-r:=mul_one _
set_option maxHeartbeats 480000 in
lemma a0I {A:Set ℂ} (hA:IsConnected A)
  (hAd:A⊆closedBall (0:ℂ) 1) {δ:ℝ} (hδ:0<δ) :
  IsConnected (thickening δ A∩ball (0:ℂ) 1):=by
 obtain ⟨r,hr,hr1,q7⟩:=ad7 hδ
 let C:=(fun z:ℂ=>r • z) '' A
 have hC:IsConnected C:=hA.image _ (continuous_const_smul (T:=ℂ) r).continuousOn
 have Av (a:ℂ) (ha:a∈A) :
   r • a∈ball a δ∩ball (0:ℂ) 1:=by
  have han: ‖a‖ ≤ 1:=mem_closedBall_zero_iff.mp (hAd ha)
  refine ⟨(Wh hr hr1 han).trans_lt q7,?_⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le han).trans_lt hr1
 have hCU:C⊆thickening δ A∩ball (0:ℂ) 1:=by
  rintro z ⟨a,ha,rfl⟩
  exact ⟨mem_thickening_iff.mpr ⟨a,ha,(Av a ha).1⟩,(Av a ha).2⟩
 have hp:IsPreconnected (⋃ a:A,C∪(ball (a:ℂ) δ∩ball 0 1)):=by
  obtain ⟨c,hc⟩:=hC.nonempty
  apply isPreconnected_iUnion
  ·exact ⟨c,mem_iInter.mpr (fun _=>Or.inl hc)⟩
  ·intro a
   exact hC.isPreconnected.union (r • (a:ℂ)) ⟨a,a.property,rfl⟩ (Av a a.property)
    ((convex_ball (a:ℂ) δ).inter (convex_ball 0 1)).isPreconnected
 have he:(⋃ a:A,C∪(ball (a:ℂ) δ∩ball 0 1)) =
   thickening δ A∩ball (0:ℂ) 1:=by
  ext z
  constructor
  ·intro hz
   obtain ⟨a,ha⟩:=mem_iUnion.mp hz
   rcases ha with h | h
   ·exact hCU h
   ·exact ⟨mem_thickening_iff.mpr ⟨a,a.property,h.1⟩,h.2⟩
  ·rintro ⟨hz,hzb⟩
   obtain ⟨a,ha,hza⟩:=mem_thickening_iff.mp hz
   exact mem_iUnion.mpr ⟨⟨a,ha⟩,Or.inr ⟨hza,hzb⟩⟩
 obtain ⟨c,hc⟩:=hC.nonempty
 exact ⟨⟨c,hCU hc⟩,he ▸ hp⟩
lemma anS {A:Set ℂ} {a:ℂ} (ha:a∈A)
  (han: ‖a‖ = 1) {r δ:ℝ} (hr:0<r) (hr1:r<1) (q7:1-r<δ) :
  range (Path.segment a (r • a))⊆insert a (thickening δ A∩ball (0:ℂ) 1):=by
 rintro z ⟨t,rfl⟩
 by_cases ht0:t=0
 ·exact Or.inl (by rw [ht0,(Path.segment a (r • a)).source])
 have ht:0<(t:ℝ):=lt_of_le_of_ne t.property.1
  (fun h=>ht0 (Subtype.ext h.symm))
 let s:ℝ:=1-(t:ℝ)+(t:ℝ)*r
 have hsr:r≤ s:=by dsimp [s];nlinarith [t.property.2]
 have hs:0< s:=hr.trans_le hsr
 have hs1:s<1:=by dsimp [s];nlinarith
 have he:Path.segment a (r • a) t=s • a:=by
  simp only [Path.segment_apply,AffineMap.lineMap_apply_module,smul_smul,← add_smul]
  rfl
 rw [he]
 right
 refine ⟨mem_thickening_iff.mpr ⟨a,ha,?_⟩,?_⟩
 ·exact (Wh hs hs1 han.le).trans_lt (by linarith)
 ·rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hs,han,mul_one]
  exact hs1
set_option maxHeartbeats 480000 in
lemma aB7 {A B:Set ℂ}
  (hAc:IsCompact A) (hA:IsConnected A) (hAd:A⊆closedBall (0:ℂ) 1)
  (hBc:IsClosed B) (hAB:Disjoint A B)
  {a b:ℂ} (ha:a∈A) (hb:b∈A) (han: ‖a‖ = 1) (hbn: ‖b‖ = 1)
  (hab:a≠b) :
  ∃ p:Path a b,Injective p ∧
   (∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1)∧Disjoint (range p) B:=by
 obtain ⟨δ,hδ,aWt⟩:=hAc.exists_thickening_subset_open hBc.isOpen_compl
  (Set.disjoint_left.mp hAB)
 obtain ⟨r,hr,hr1,q7⟩:=ad7 hδ
 let U:=thickening δ A∩ball (0:ℂ) 1
 have hU:IsOpen U:=isOpen_thickening.inter isOpen_ball
 have hUc:IsConnected U:=a0I hA hAd hδ
 have bw (x:ℂ) (hx:x∈A):r • x∈U:=by
  have hxn:=mem_closedBall_zero_iff.mp (hAd hx)
  refine ⟨mem_thickening_iff.mpr ⟨x,hx,(Wh hr hr1 hxn).trans_lt q7⟩,?_⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le hxn).trans_lt hr1
 obtain ⟨η,hη⟩:=(hU.isConnected_iff_isPathConnected.mp hUc).joinedIn _ (bw a ha) _ (bw b hb)
 let γ:=((Path.segment a (r • a)).trans η).trans (Path.segment b (r • b)).symm
 have hγ:range γ⊆insert a (insert b U):=by
  rw [Path.trans_range,Path.trans_range,Path.symm_range]
  apply union_subset
  ·apply union_subset
   ·exact (anS ha han hr hr1 q7).trans (insert_subset_insert (subset_insert b U))
   ·exact (range_subset_iff.mpr hη).trans ((subset_insert b U).trans (subset_insert a _))
  ·intro z hz
   rcases anS hb hbn hr hr1 q7 hz with h | h
   ·exact Or.inr (Or.inl h)
   ·exact Or.inr (Or.inr h)
 obtain ⟨p,hpi,aR6⟩:=ad6 γ hab
 have hp:=aR6.trans hγ
 refine ⟨p,hpi,?_,?_⟩
 ·intro t ht
  rcases hp (mem_range_self t) with he | he | hu
  ·have he':p t=p 0:=he.trans p.source.symm
   exact (ne_of_gt ht.1 (hpi he')).elim
  ·have he':p t=p 1:=he.trans p.target.symm
   exact (ne_of_lt ht.2 (hpi he')).elim
  ·exact mem_ball_zero_iff.mp hu.2
 ·apply Set.disjoint_left.mpr
  intro z hz hzB
  rcases hp hz with rfl | rfl | hu
  ·exact Set.disjoint_left.mp hAB ha hzB
  ·exact Set.disjoint_left.mp hAB hb hzB
  ·exact aWt hu.1 hzB
lemma ax3 {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (H:ℂ ≃ₜ ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ (hf:frontier (ag H)=range p∪range (ib a ha)) (ds:ag H⊆ball (0:ℂ) 1) {z:ℂ} (hz:z∈closure (ag H)) (hzp:z∉range p),∃ ε>0,ball z ε∩closedBall (0:ℂ) 1⊆closure (ag H):=by
 intro bS ag cP eR ib hf ds z hz hzp
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have xb: ∀ (a:ℂ) (ha: ‖a‖ = 1) (t:unitInterval),‖ib a ha t‖ = 1:=@xb
 have abr: ∀ (H:ℂ ≃ₜ ℂ) (hU:ag H⊆Metric.ball 0 1) {x:ℂ} (hx:x∈frontier (ag H)) {ε:ℝ} (hε:0<ε) (a5:Metric.ball x ε∩frontier (ag H)⊆Metric.sphere 0 1),Metric.ball x ε∩Metric.closedBall 0 1⊆closure (ag H):=@abr
 by_cases hzJ:z∈ag H
 ·obtain ⟨ε,hε,bV⟩:=Metric.isOpen_iff.mp (b2 H) z hzJ
  exact ⟨ε,hε,fun _ h=> subset_closure (bV h.1)⟩
 ·have hzf:z∈frontier (ag H):=by
   rw [(b2 H).frontier_eq]
   exact ⟨hz,hzJ⟩
  have hc:IsClosed (range p):=(isCompact_range p.continuous).isClosed
  obtain ⟨ε,hε,bV⟩:=Metric.isOpen_iff.mp hc.isOpen_compl z hzp
  refine ⟨ε,hε,abr H ds hzf hε ?_⟩
  rintro w ⟨hw,hwf⟩
  rw [hf] at hwf
  rcases hwf with hwp | ⟨t,rfl⟩
  ·exact (bV hw hwp).elim
  ·exact mem_sphere_zero_iff_norm.mpr (xb a ha t)
set_option maxHeartbeats 480000 in
lemma awm {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (H:ℂ ≃ₜ ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ (hf:frontier (ag H)=range p∪range (ib a ha)) (ds:ag H⊆ball (0:ℂ) 1) {B:Set ℂ} (hB:IsPreconnected B) (hBd:B⊆closedBall (0:ℂ) 1) (hBp:Disjoint B (range p)),B⊆closure (ag H)∨B⊆(closure (ag H))ᶜ:=by
 intro bS ag cP eR ib hf ds B hB hBd hBp
 let T:Set B:={z | (z:ℂ)∈closure (ag H)}
 have ax3: ∀ {a:ℂ} (p:Path a 1) (ha: ‖a‖ = 1) (H:ℂ ≃ₜ ℂ) (hf:frontier (ag H)=range p∪range (ib a ha)) (ds:ag H⊆ball (0:ℂ) 1) {z:ℂ} (hz:z∈closure (ag H)) (hzp:z∉range p),∃ ε>0,ball z ε∩closedBall (0:ℂ) 1⊆closure (ag H):=@ax3
 let:PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp hB
 have hc:IsClosed T:=isClosed_closure.preimage continuous_subtype_val
 have ho:IsOpen T:=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨ε,hε,bV⟩:=ax3 p ha H hf ds hz
   (fun h=>Set.disjoint_left.mp hBp z.property h)
  have hn: ∀ᶠ w:B in 𝓝 z,(w:ℂ)∈ball z.val ε:=
   continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
  filter_upwards [hn] with w hw
  exact bV ⟨hw,hBd w.property⟩
 by_cases hn:T.Nonempty
 ·left
  have h:=(show IsClopen T from ⟨hc,ho⟩).eq_univ hn
  intro z hz
  have hzT:(⟨z,hz⟩:B)∈T:=h.symm ▸ mem_univ _
  exact hzT
 ·right
  intro z hz hzc
  exact hn ⟨⟨z,hz⟩,hzc⟩
end J
section J
open al
lemma bgL (θ φ:UnitAddCircle) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 eR (θ-φ)=(eR φ)⁻¹*eR θ:=by
 intro eR
 simp only [eR,AddCircle.homeomorphCircle_apply,sub_eq_add_neg,
  AddCircle.toCircle_add,AddCircle.toCircle_neg,Circle.coe_mul,Circle.coe_inv]
 exact mul_comm _ _
lemma ZH {s:ℝ} (hs:s∈Ico (0:ℝ) 1) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 cP (s:UnitAddCircle)=s:=by
 intro cP
 exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p:=(1:ℝ)) (a:=0)
  (by simpa only [zero_add] using hs))
set_option maxHeartbeats 480000 in
lemma ar7 (θ:Fin 4->UnitAddCircle) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ (hθ:StrictMono (cP∘θ)),let a:=(eR (θ 0))⁻¹*eR (θ 2)
  let x:=(eR (θ 0))⁻¹*eR (θ 1)
  let y:=(eR (θ 0))⁻¹*eR (θ 3)
  ∃ ha: ‖a‖ = 1,a≠1∧x∈range (ib a ha) ∧
   y∈Metric.sphere (0:ℂ) 1 \ range (ib a ha):=by
 intro bS cP eR ib hθ
 let t:Fin 4->ℝ:=cP∘θ
 have js: ∀ (θ:UnitAddCircle),cP θ∈Ico (0:ℝ) 1:=@js
 have IK: ∀ (θ:UnitAddCircle),bS (eR θ)=θ:=@IK
 have Es:eR 0=1:=@Es
 have aaG: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),(fun s:ℝ=>eR (s:UnitAddCircle)) '' Ioo (cP (bS a)) 1=Metric.sphere (0:ℂ) 1 \ range (ib a ha):=@aaG
 have bgL: ∀ (θ φ:UnitAddCircle),eR (θ-φ)=(eR φ)⁻¹*eR θ:=@bgL
 have ZH: ∀ {s:ℝ} (hs:s∈Ico (0:ℝ) 1),cP (s:UnitAddCircle)=s:=@ZH
 have h01:t 0<t 1:=hθ (by decide)
 have h12:t 1<t 2:=hθ (by decide)
 have h23:t 2<t 3:=hθ (by decide)
 have h0:0≤t 0:=(js (θ 0)).1
 have h3:t 3<1:=(js (θ 3)).2
 have hd (i:Fin 4):(((t i-t 0:ℝ):UnitAddCircle))=θ i-θ 0:=by
  rw [AddCircle.coe_sub]
  exact congrArg₂ (·-·) AddCircle.coe_equivIco AddCircle.coe_equivIco
 have he (i:Fin 4):(eR (θ 0))⁻¹*eR (θ i) =
   eR ((t i-t 0:ℝ):UnitAddCircle):=by
  rw [hd,bgL]
 have aJa:t 2-t 0∈Ico (0:ℝ) 1:=⟨by linarith,by linarith⟩
 have bQ:cP (bS
   ((eR (θ 0))⁻¹*eR (θ 2)))=t 2-t 0:=by
  rw [he,IK,ZH aJa]
 have ha: ‖(eR (θ 0))⁻¹*eR (θ 2)‖ = 1:=by
  rw [he];exact Circle.norm_coe _
 refine ⟨ha,?_,?_,?_⟩
 ·intro h
  have i8:bS (1:ℂ)=(0:UnitAddCircle):=by
   rw [← Es,IK]
  have hz:=ZH (show (0:ℝ)∈Ico 0 1 by norm_num)
  rw [AddCircle.coe_zero] at hz
  rw [h,i8,hz] at bQ
  linarith
 ·let u:unitInterval:=⟨(t 1-t 0)/(t 2-t 0),⟨div_nonneg (by linarith) (by linarith),
   (div_le_one (by linarith)).mpr (by linarith)⟩⟩
  refine ⟨u,?_⟩
  change eR ((cP (bS _)*(u:ℝ):ℝ):UnitAddCircle)=_
  rw [bQ,he]
  congr 2
  exact mul_div_cancel₀ _ (by linarith)
 ·rw [← aaG ha (by
   intro h
   have i8:bS (1:ℂ)=(0:UnitAddCircle):=by
    rw [← Es,IK]
   have hz:=ZH (show (0:ℝ)∈Ico 0 1 by norm_num)
   rw [AddCircle.coe_zero] at hz
   rw [h,i8,hz] at bQ
   linarith)]
  exact ⟨t 3-t 0,⟨by rw [bQ];linarith,by linarith⟩,(he 3).symm⟩
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma biZ :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let pN:Prop:=
  ∀ (A B:Set ℂ),IsCompact A->IsConnected A →
   IsCompact B->IsConnected B →
   A⊆closedBall 0 1->B⊆closedBall 0 1 →
   ∀ θ:Fin 4->UnitAddCircle,StrictMono (cP∘θ) →
    eR (θ 0)∈A->eR (θ 2)∈A →
    eR (θ 1)∈B->eR (θ 3)∈B →
    (A∩B).Nonempty
 ∀ (ai:aG),pN:=by
 intro aG cP eR pN ai
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 intro A B hAc hA hBc hB hAd hBd θ hθ h0 h2 h1 h3
 by_contra hn
 have hAB:Disjoint A B:=Set.disjoint_left.mpr (fun z hzA hzB=>hn ⟨z,hzA,hzB⟩)
 let z:Fin 4->ℂ:=fun i=>eR (θ i)
 have hz0:z 0≠0:=by
  intro h
  have he:=Circle.norm_coe ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero) (θ 0))
  change ‖z 0‖ = 1 at he
  rw [h,norm_zero] at he
  exact zero_ne_one he
 have h20:z 2≠z 0:=by
  intro h
  have he:=congrArg cP (Jp h)
  exact (ne_of_gt (hθ (by decide:(0:Fin 4)<2))) he
 obtain ⟨p,hpi,Ue,hpB⟩:=aB7 hAc hA hAd hBc.isClosed hAB
  h2 h0 (Circle.norm_coe _) (Circle.norm_coe _) h20
 let R:=Homeomorph.mulLeft₀ (z 0) hz0
 let q:Path ((z 0)⁻¹*z 2) 1:={
  toFun:=fun t=>(z 0)⁻¹*p t
  continuous_toFun:=continuous_const.mul p.continuous
  source':=by rw [p.source]
  target':=by rw [p.target,inv_mul_cancel₀ hz0]}
 have hqp (t:unitInterval):R (q t)=p t:=by
  change z 0*((z 0)⁻¹*p t)=p t
  rw [← mul_assoc,mul_inv_cancel₀ hz0,one_mul]
 have F7 (w:ℂ): ‖R.symm w‖ = ‖w‖:=by
  change ‖(z 0)⁻¹*w‖ = ‖w‖
  rw [norm_mul,norm_inv,show ‖z 0‖ = 1 from Circle.norm_coe _,inv_one,one_mul]
 have hqi:Injective q:=fun s t he=>hpi (by rw [← hqp s,← hqp t,he])
 have CZ: ∀ t∈Ioo (0:unitInterval) 1,‖q t‖ < 1:=by
  intro t ht
  change ‖R.symm (p t)‖ < 1
  rw [F7]
  exact Ue t ht
 obtain ⟨ha,ha1,hx,hy⟩:=ar7 θ hθ
 obtain ⟨H,hf,_,ds⟩:=adT ai q hqi CZ ha ha1
 let C:=R.symm '' B
 have hC:IsPreconnected C:=hB.isPreconnected.image R.symm R.symm.continuous.continuousOn
 have hCd:C⊆closedBall (0:ℂ) 1:=by
  rintro _ ⟨w,hw,rfl⟩
  rw [mem_closedBall_zero_iff,F7]
  exact mem_closedBall_zero_iff.mp (hBd hw)
 have hCq:Disjoint C (range q):=by
  apply Set.disjoint_left.mpr
  rintro w ⟨b,hb,he⟩ ⟨t,ht⟩
  have hpt:p t=b:=by
   rw [← hqp t,ht,← he,R.apply_symm_apply]
  exact Set.disjoint_left.mp hpB ⟨t,hpt⟩ hb
 have hxC:(z 0)⁻¹*z 1∈C:=⟨z 1,h1,rfl⟩
 have hyC:(z 0)⁻¹*z 3∈C:=⟨z 3,h3,rfl⟩
 have xT:(z 0)⁻¹*z 1∈closure (ag H):=
  frontier_subset_closure (hf ▸ Or.inr hx)
 have aVd:(z 0)⁻¹*z 3∉closure (ag H):=by
  have he:=ac6 q ha CZ H hf ds
  have hh:=he.symm ▸ hy
  exact hh.1
 rcases awm q ha H hf ds hC hCd hCq with h | h
 ·exact aVd (h hyC)
 ·exact h hxC xT
end J
end OMA.S_arxiv_2603_15098
end Work

namespace OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Set Function MeasureTheory OMA.S_arxiv_2603_15098
open scoped ENNReal NNReal
open Metric
set_option maxHeartbeats 480000 in
def H1 : Prop :=
  let w : Sphere := OnePoint.infty
  (∀D:Set ℂ,IsOpen D→∀f:ℂ→ℝ,ContDiffOn ℝ 1 f D→∀q:ℂ→ℝ≥0∞,Measurable q→
 let L :=fun t=> ∫⁻ z in D ∩ {z | f z=t},q z ∂(μH[1]:Measure ℂ)
 AEMeasurable L volume∧(∫⁻ t,L t)=∫⁻ z in D,q z * ENNReal.ofReal ‖fderiv ℝ f z‖)→
  (∀C:Set Sphere,IsCompact C→LocallyConnectedSpace C→∀U:Set C,IsOpen U→IsConnected U→
 ∀x∈U,∀y∈U,x≠y→∃γ:Path x y,Injective γ∧range γ⊆U)→
  (∀f:ℂ→ℝ,ContDiff ℝ (⊤:ℕ∞) f→HasCompactSupport f→volume (f '' {z | fderiv ℝ f z=0})=0)→
  (∀(A Z:Type) [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z]
 [MeasurableSpace Z] [BorelSpace Z] (K:A→FiniteMeasure Z),Measurable K→
 ∀σ:Measure Z,IsFiniteMeasure σ→∀c:ℝ≥0,0<c→
 (c:ℝ≥0∞)<(⨅ (h:Z→ℝ≥0∞) (_:Measurable h) (_:∀a,1≤∫⁻ z,h z ∂(K a:Measure Z)),∫⁻ z,h z ^ 2 ∂σ)→
 ∃(η:ProbabilityMeasure (FiniteMeasure Z)) (q:Z→ℝ≥0∞),Measurable q∧
 (∀ᵐ v ∂(η:Measure (FiniteMeasure Z)),v∈range K)∧
 (∀E,MeasurableSet E→(∫⁻ v,(v:Measure Z) E ∂(η:Measure (FiniteMeasure Z)))=σ.withDensity q E)∧
 (∫⁻ z,q z ^ 2 ∂σ)≤(c:ℝ≥0∞)⁻¹) →
  (∀γ:Circle→ℂ,Continuous γ→Injective γ→
 ∃H:ℂ≃ₜℂ,∀z:Circle,H (z:ℂ)=γ z)→
 (∀(n:ℕ) (H:Fin n→ℂ≃ₜℂ),
 let K :=fun i=> closure (H i '' Metric.ball (0:ℂ) 1)
 Pairwise (Disjoint on K)→∀e:Sphere≃ₜSphere,
 ∃V f,IsCircleDomain V∧IsConformalEquivalence f
 (e '' (⋃ i,((↑):ℂ→Sphere) '' K i)ᶜ) V)→
 ∀G:Set Sphere,IsOpen G→IsConnected G→w∈G→
 (∃p∈Gᶜ,connectedComponentIn Gᶜ p≠{p})→
 ∀π:Sphere→Sphere,Continuous π→IsClosedMap π→Surjective π→
 (∀x y,π x=π y↔x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x))→
 π w=w→w∈π '' G→IsOpen (π '' G)→
 (∃e:G≃ₜ(π '' G),∀x,(e x).val=π x.val)→IsTotallyDisconnected (π '' G)ᶜ→
 ∃f:Sphere→Sphere,IsConformalOn f G∧InjOn f G∧f w=w∧
 ∀p∈(f '' G)ᶜ,(∃q,connectedComponentIn (f '' G)ᶜ p={q})∨
 ∃(c:ℂ) (r:ℝ),0≤r∧((↑):ℂ→Sphere) '' Metric.closedBall c r=
 connectedComponentIn (f '' G)ᶜ p
def H2 : Prop :=
  ∀ D : Set ℂ, IsOpen D → ∀ f : ℂ → ℝ, ContDiffOn ℝ 1 f D → ∀ q : ℂ → ℝ≥0∞, Measurable q →
    let L := fun t => ∫⁻ z in D ∩ {z | f z = t}, q z ∂(μH[1] : Measure ℂ)
    AEMeasurable L volume ∧ (∫⁻ t, L t) = ∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖
theorem main : H1 → H2 → OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h a
  exact h a
end OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
