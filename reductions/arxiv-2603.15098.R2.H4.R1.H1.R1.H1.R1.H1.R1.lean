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
namespace OMA.S_arxiv_2603_15098.al
section J
open scoped ContDiff
lemma at8 (x:ℝ × ℝ) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 a7 (fun _=>0) x=0:=by
 intro gu iH k0 bL a7
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 have a9N: ∀ (c:ℝ) (x:ℝ × ℝ),cK (fun _=>c) x=0:=@a9N
 have Kh: ∀ {f:(ℝ × ℝ)->UnitAddCircle} {u:(ℝ × ℝ)->ℝ} {x:ℝ × ℝ} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),a7 f x=cK u x:=@Kh
 have heq:(fun _:ℝ × ℝ=>((0:ℝ):UnitAddCircle))=ᶠ[𝓝 x] fun _=>0:=by simp
 simpa only [a9N] using
  Kh continuousAt_const continuousAt_const heq
end J
section J
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma abf {M:Set (ℝ × ℝ)} (hM:IsClosed M) (f:(ℝ × ℝ)->UnitAddCircle) {x:ℝ × ℝ} (hx:x∉frontier M) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let wA {X:Type} (M:Set X) (f:X->UnitAddCircle) (x:X):UnitAddCircle:=by
  classical
  exact if x∈M then f x else 0
 a7 (wA M f) x=M.indicator (a7 f) x:=by
 intro gu iH k0 bL a7 wA
 have tW: ∀ {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g),a7 f x=a7 g x:=@tW
 have akC: ∀ {X:Type} [TopologicalSpace X] (M:Set X) (f:X->UnitAddCircle) {x:X} (hx:x∈interior M),wA M f=ᶠ[𝓝 x] f:=@akC
 have akD: ∀ {X:Type} [TopologicalSpace X] {M:Set X} (hM:IsClosed M) (f:X->UnitAddCircle) {x:X} (hx:x∉M),wA M f=ᶠ[𝓝 x] fun _=>0:=@akD
 have at8: ∀ (x:ℝ × ℝ),a7 (fun _=>0) x=0:=@at8
 by_cases hxM:x∈M
 ·have hxi:x∈interior M:=(mem_interior_iff_notMem_frontier hxM).mpr hx
  rw [tW (akC M f hxi),
   indicator_of_mem hxM]
 ·rw [tW (akD hM f hxM),
   at8,indicator_of_notMem hxM]
lemma bfs {M G:Set (ℝ × ℝ)} (hM:IsClosed M) {f:(ℝ × ℝ)->UnitAddCircle} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let wA {X:Type} (M:Set X) (f:X->UnitAddCircle) (x:X):UnitAddCircle:=by
  classical
  exact if x∈M then f x else 0
 ∀ (hf:bZ f (G∩interior M)),bZ (wA M f) (G \ frontier M):=by
 intro bZ wA hf
 apply sh.mpr
 intro x hx
 by_cases hxM:x∈M
 ·have hxi:x∈interior M:=(mem_interior_iff_notMem_frontier hxM).mpr hx.2
  obtain ⟨u,hu,bd⟩:=sh.mp hf x ⟨hx.1,hxi⟩
  exact ⟨u,hu,bd.trans (akC M f hxi).symm⟩
 ·refine ⟨fun _=>0,contDiffAt_const,?_⟩
  simpa only [AddCircle.coe_zero] using (akD hM f hxM).symm
lemma bft {n:ℕ} {G:Set (ℝ × ℝ)} (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,IsClosed (M i)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let wA {X:Type} (M:Set X) (f:X->UnitAddCircle) (x:X):UnitAddCircle:=by
  classical
  exact if x∈M then f x else 0
 ∀ (hf: ∀ i,bZ (f i) (G∩interior (M i))),∀ i,bZ (wA (M i) (f i)) (G \ ⋃ j,frontier (M j)):=by
 intro bZ wA hf
 intro i x hx a ha
 exact bfs (hM i) (hf i) x
  ⟨hx.1,fun h=>hx.2 (mem_iUnion.mpr ⟨i,h⟩)⟩ a ha
end J
section J
open scoped ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 480000 in
lemma aYE {Ω Q K M:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (hKc:IsCompact (closure Kᶜ)) (cI:Q∩closure Kᶜ⊆Ω) (hM:IsClosed M) (aV:frontier M⊆interior K) {f:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hf:bZ f (Ω∩interior M)) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef),IntegrableOn (cq (a7 f) g) ((Q \ K)∩M):=by
 intro gF bZ gu iH k0 bL a7 cq hf g hg hPD
 have hC:IsCompact ((Q∩closure Kᶜ)∩M):=
  (hKc.of_isClosed_subset (hQ.inter isClosed_closure) inter_subset_right).inter_right hM
 have RJ:(Q∩closure Kᶜ)∩M⊆Ω∩interior M:=by
  intro z hz
  refine ⟨cI hz.1,(mem_interior_iff_notMem_frontier hz.2).mpr ?_⟩
  intro hb
  have hn:z∉interior K:=by
   simpa only [closure_compl,mem_compl_iff] using hz.1.2
  exact hn (aV hb)
 have hc:=acq
  (Qm (hΩ.inter isOpen_interior) hf).continuousOn hg hPD
 exact ((hc.mono RJ).integrableOn_compact hC).mono_set
  (fun z hz=>⟨⟨hz.1.1,subset_closure hz.1.2⟩,hz.2⟩)
lemma aiY {Ω Q G K M:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (hK:IsClosed K) (hKc:IsCompact (closure Kᶜ)) (cI:Q∩closure Kᶜ⊆Ω) (hKG:K⊆G) (hM:IsClosed M) (aV:frontier M⊆interior K) {f u:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hf:bZ f (Ω∩interior M)) (hu:MemLp (a7 u) 2 (volume.restrict (G∩M))) (ip:f=ᶠ[𝓝ˢ K] u) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) (eO: ∀ᶠ z in 𝓝ˢ K,g z=bT z • 1),IntegrableOn (cq (a7 f) g) (Q∩M):=by
 intro gF bT bZ gu iH k0 bL a7 cq hf hu ip g hg hPD eO
 have tW: ∀ {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g),a7 f x=a7 g x:=@tW
 have ai0: ∀ {μ:Measure (ℝ × ℝ)} {v:(ℝ × ℝ)->ℝ × ℝ} (hv:MemLp v 2 μ),Integrable (cq v (fun z=>bT z • 1)) μ:=@ai0
 have aYE: ∀ {Ω Q K M:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (hKc:IsCompact (closure Kᶜ)) (cI:Q∩closure Kᶜ⊆Ω) (hM:IsClosed M) (aV:frontier M⊆interior K) {f:(ℝ × ℝ)->UnitAddCircle} (hf:bZ f (Ω∩interior M)) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef),IntegrableOn (cq (a7 f) g) ((Q \ K)∩M):=@aYE
 have ht:IntegrableOn (cq (a7 f) g) ((Q∩M) \ K):=by
  have heq:(Q∩M) \ K=(Q \ K)∩M:=by ext z;simp only [Set.mem_sdiff,mem_inter_iff];tauto
  rw [heq]
  exact aYE hΩ hQ hKc cI hM aV hf hg hPD
 have eu:IntegrableOn (cq (a7 u)
   (fun z=>bT z • 1)) (G∩M):=
  ai0 hu
 have hc:IntegrableOn (cq (a7 f) g) ((Q∩M)∩K):=by
  apply (eu.mono_set
   (fun z hz=>⟨hKG hz.2,hz.1.2⟩)).congr
  filter_upwards [ae_restrict_mem ((hQ.measurableSet.inter hM.measurableSet).inter hK.measurableSet)] with z hz
  have i9:=tW
   (ip.filter_mono (nhds_le_nhdsSet hz.2))
  simp only [cq,i9,eO.self_of_nhdsSet z hz.2]
 simpa only [inter_union_sdiff] using hc.union ht
set_option maxHeartbeats 480000 in
lemma a2Y {Ω Q G K M:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (hG:MeasurableSet G) (hK:IsClosed K) (hKc:IsCompact (closure Kᶜ)) (cI:Q∩closure Kᶜ⊆Ω) (hKG:K⊆G) (hM:IsClosed M) (aV:frontier M⊆interior K) {f u:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hf:bZ f (Ω∩interior M)) (hu:MemLp (a7 u) 2 (volume.restrict (G∩M))) (ip:f=ᶠ[𝓝ˢ K] u) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) (eO: ∀ᶠ z in 𝓝ˢ K,g z=bT z • 1) {ε:ℝ} (aF:(∫ z in (Q \ K)∩M,cq (a7 f) g z)<ε) {E:Set (ℝ × ℝ)} (hE:MeasurableSet E) (hEK:E⊆K),(∫ z in (Q \ E)∩M,cq (a7 f) g z) <
   (∫ z in (G \ E)∩M,cq (a7 u)
    (fun z=>bT z • 1) z)+ε:=by
 intro gF bT bZ gu iH k0 bL a7 cq hf hu ip g hg hPD eO ε aF E hE hEK
 have KH: ∀ (v:Fin 2->ℝ) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef),0≤gF v g:=@KH
 have wV: ∀ (z:ℝ × ℝ),0<bT z:=@wV
 have tW: ∀ {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g),a7 f x=a7 g x:=@tW
 have ai0: ∀ {μ:Measure (ℝ × ℝ)} {v:(ℝ × ℝ)->ℝ × ℝ} (hv:MemLp v 2 μ),Integrable (cq v (fun z=>bT z • 1)) μ:=@ai0
 have aiY: ∀ {Ω Q G K M:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (hK:IsClosed K) (hKc:IsCompact (closure Kᶜ)) (cI:Q∩closure Kᶜ⊆Ω) (hKG:K⊆G) (hM:IsClosed M) (aV:frontier M⊆interior K) {f u:(ℝ × ℝ)->UnitAddCircle} (hf:bZ f (Ω∩interior M)) (hu:MemLp (a7 u) 2 (volume.restrict (G∩M))) (ip:f=ᶠ[𝓝ˢ K] u) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) (eO: ∀ᶠ z in 𝓝ˢ K,g z=bT z • 1),IntegrableOn (cq (a7 f) g) (Q∩M):=@aiY
 have kz (S A:Set (ℝ × ℝ)):(S∩M) \ A=(S \ A)∩M:=by
  ext z
  simp only [Set.mem_sdiff,mem_inter_iff]
  tauto
 have hi:=aiY hΩ hQ hK hKc cI hKG hM aV
  hf hu ip hg hPD eO
 have hu':=ai0 hu
 have ht:=hi.mono_set (s:=(Q∩M) \ K) Set.sdiff_subset
 have he:(∫ z in (Q∩M) \ K,cq (a7 f) g z)<ε:=by
  simpa only [kz] using aF
 have Mo:=a2W
  (hQ.measurableSet.inter hM.measurableSet) (hG.inter hM.measurableSet) hK.measurableSet hE hEK
  (fun z hz=>⟨hKG hz.2,hz.1.2⟩) hi hu' ht
  (fun z _=>KH _ (Matrix.PosDef.one.smul (wV z)))
  (T:=cq (a7 f) g) ?_ (fun _ _=>le_rfl) he
 ·simpa only [kz] using Mo
 ·intro z hz
  have i9:=tW
   (ip.filter_mono (nhds_le_nhdsSet hz.2))
  simp only [cq,i9,eO.self_of_nhdsSet z hz.2]
end J
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma lj.akG {I:Type} {n:ℕ} {D:I->Set (ℝ × ℝ)} {Ω:Set (ℝ × ℝ)} {M:Fin n->Set (ℝ × ℝ)} {v F:Fin n->(ℝ × ℝ)->UnitAddCircle} :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 let lj {I:Type} {n:ℕ}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ))
   (v F:Fin n->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) (Ω∩interior (M l))) ∧
   qu D ∅ v F
 ∀ (hF:lj D Ω M v F) {i:I} {z:ℝ × ℝ} (hz:z∈D i),eQ M F z=0:=by
 intro cG n8 c8 bZ gu iH k0 bL a7 eQ qu lj hF i z hz
 have ZK: ∀ {n:ℕ} (p:n8 n),(c8 p).1≠(c8 p).2:=@ZK
 have y2: ∀ {X:Type} (A B:Set X) (u v:X->ℝ × ℝ) (z:X),|cG (A.indicator u z) (B.indicator v z)| = (A∩B).indicator (fun z => |cG (u z) (v z)|) z:=@y2
 unfold eQ
 apply Finset.sum_eq_zero
 intro p _
 rw [y2]
 by_cases hm:z∈M (c8 p).1∩M (c8 p).2
 ·rw [indicator_of_mem hm,hF.2.2.2.2 i _ _ (ZK p) z hz,abs_zero]
 ·rw [indicator_of_notMem hm]
end J
end al
section J
open al
open scoped ContDiff Matrix.Norms.Elementwise Classical
set_option maxHeartbeats 480000 in
lemma awk {f:Sphere->Sphere} {U:Set Sphere} (hU:IsOpen U) (aL:OnePoint.infty∈U) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} :
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 ∀ (hf: ∀ p∈U,fO g f p) {R:ℝ} (dM: ∀ z∉Metric.closedBall 0 R,g z=bT z • 1),∃ W:Set Sphere,IsOpen W∧OnePoint.infty∈W∧W⊆U∧IsConformalOn f W:=by
 intro bT c3 lD fO hf R dM
 let C:Set ℂ:=Complex.equivRealProdCLM.symm '' Metric.closedBall 0 R
 have hC:IsCompact C:=(isCompact_closedBall (0:ℝ × ℝ) R).image Complex.equivRealProdCLM.symm.continuous
 let W:Set Sphere:=U \ ((↑):ℂ->Sphere) '' C
 have hW:IsOpen W:=hU.sdiff (hC.image OnePoint.continuous_coe).isClosed
 have hi:OnePoint.infty∈W:=by
  refine ⟨aL,?_⟩
  rintro ⟨z,_,hz⟩
  exact OnePoint.coe_ne_infty z hz
 refine ⟨W,hW,hi,sdiff_subset,?_⟩
 apply alG (fun p hp=>hf p hp.1)
 intro z hz
 apply dM
 intro aVo
 exact hz.2 ⟨z,⟨Complex.equivRealProdCLM z,aVo,
  Complex.equivRealProdCLM.symm_apply_apply z⟩,rfl⟩
end J
section J
open Matrix al
lemma acR (A:ℂ →L[ℝ] ℂ) :
 let rB (A:ℂ →L[ℝ] ℂ):(Matrix (Fin 2) (Fin 2) ℝ):=
  !![(A 1).re,(A Complex.I).re;(A 1).im,(A Complex.I).im]
 (rB A).det =
   (A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im:=by
 intro rB
 simp [rB,Matrix.det_fin_two]
end J
section J
open Matrix al
open scoped Classical
set_option maxHeartbeats 480000 in
lemma alI {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {p:Sphere} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 let rB (A:ℂ →L[ℝ] ℂ):(Matrix (Fin 2) (Fin 2) ℝ):=
  !![(A 1).re,(A Complex.I).re;(A 1).im,(A Complex.I).im]
 ∀ (hf:fO g f p) (hg:(lD g p).IsSymm),∃ c:ℝ,0<c∧lD g p=c •
   ((rB (fderiv ℝ (c3 f p) (chart p p)))ᵀ *
    rB (fderiv ℝ (c3 f p) (chart p p))):=by
 intro c3 lD fO rB hf hg
 obtain ⟨_,_,scale,C3,hxx,hyy,hxy,_⟩:=hf
 refine ⟨scale⁻¹,inv_pos.mpr C3,?_⟩
 have vX:lD g p 1 0=lD g p 0 1:=by
  exact congrFun (congrFun hg 0) 1
 have aPB :
   (rB (fderiv ℝ (c3 f p) (chart p p)))ᵀ *
    rB (fderiv ℝ (c3 f p) (chart p p)) =
   scale • lD g p:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
   simp [rB,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;>
   nlinarith [hxx,hyy,hxy,vX]
 rw [aPB,smul_smul,inv_mul_cancel₀ C3.ne',one_smul]
end J
section J
open Matrix al
lemma a94 (A:ℂ →L[ℝ] ℂ) :
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 let rB (A:ℂ →L[ℝ] ℂ):(Matrix (Fin 2) (Fin 2) ℝ):=
  !![(A 1).re,(A Complex.I).re;(A 1).im,(A Complex.I).im]
 let Qa (A:ℂ →L[ℝ] ℂ):(ℝ × ℝ) →L[ℝ] (ℝ × ℝ):=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
   (A.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap)
 mi (Qa A)=rB A:=by
 intro mi rB Qa
 have ank: ∀ (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),mi A = !![(A (1,0)).1,(A (0,1)).1;(A (1,0)).2,(A (0,1)).2]:=@ank
 rw [ank]
 rfl
end J
section J
open Matrix al
open scoped Classical
set_option maxHeartbeats 480000 in
lemma bgf {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {x:ℝ × ℝ} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 let Qa (A:ℂ →L[ℝ] ℂ):(ℝ × ℝ) →L[ℝ] (ℝ × ℝ):=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
   (A.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap)
 ∀ (hf:fO g f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),HasFDerivAt (bo f)
   (Qa (fderiv ℝ
    (c3 f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere))
    (Complex.equivRealProdCLM.symm x))) x:=by
 intro c3 lD fO bo Qa hf aH
 let p:Sphere:=((Complex.equivRealProdCLM.symm x:ℂ):Sphere)
 have hd:HasFDerivAt (c3 f p)
   (fderiv ℝ (c3 f p) (Complex.equivRealProdCLM.symm x))
   (Complex.equivRealProdCLM.symm x):=by
  simpa only [p,chart,OnePoint.coe_ne_infty,ite_false,finiteCoord,
   OnePoint.elim_some,id_eq] using hf.2.1.hasFDerivAt
 have hc:=Complex.equivRealProdCLM.hasFDerivAt.comp x
  (hd.comp x Complex.equivRealProdCLM.symm.hasFDerivAt)
 have heq:bo f =
   Complex.equivRealProdCLM∘c3 f p∘Complex.equivRealProdCLM.symm:=by
  funext y
  simp only [bo,c3,p,chart,chartSymm,
   OnePoint.coe_ne_infty,ite_false,aH,Function.comp_apply]
 simpa only [heq,Qa] using hc
lemma alH {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {x:ℝ × ℝ} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hf:fO g f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)) (hg:(g x).PosDef) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),DifferentiableAt ℝ (bo f) x ∧
   0<(fderiv ℝ (bo f) x).det ∧
   ∃ c:ℝ,0<c∧g x=c •
    ((mi (fderiv ℝ (bo f) x))ᵀ *
     mi (fderiv ℝ (bo f) x)):=by
 intro c3 lD fO mi bo hf hg aH
 let rB (A:ℂ →L[ℝ] ℂ):(Matrix (Fin 2) (Fin 2) ℝ):=
  !![(A 1).re,(A Complex.I).re;(A 1).im,(A Complex.I).im]
 let p:Sphere:=((Complex.equivRealProdCLM.symm x:ℂ):Sphere)
 have Fg: ∀ (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),(mi A).det=A.det:=@Fg
 have acR: ∀ (A:ℂ →L[ℝ] ℂ),(rB A).det=(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im:=@acR
 have alI: ∀ {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {p:Sphere} (hf:fO g f p) (hg:(lD g p).IsSymm),∃ c:ℝ,0<c∧lD g p=c • ((rB (fderiv ℝ (c3 f p) (chart p p)))ᵀ*rB (fderiv ℝ (c3 f p) (chart p p))):=@alI
 let Qa (A:ℂ →L[ℝ] ℂ):(ℝ × ℝ) →L[ℝ] (ℝ × ℝ):=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
   (A.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap)
 have a94: ∀ (A:ℂ →L[ℝ] ℂ),mi (Qa A)=rB A:=@a94
 have bgf: ∀ {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {x:ℝ × ℝ} (hf:fO g f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),HasFDerivAt (bo f) (Qa (fderiv ℝ (c3 f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)) (Complex.equivRealProdCLM.symm x))) x:=@bgf
 have eO:lD g p=g x:=by
  simp only [p,lD,OnePoint.coe_ne_infty,ite_false,finiteCoord,
   OnePoint.elim_some,id_eq,ContinuousLinearEquiv.apply_symm_apply]
 have o8:chart p p=Complex.equivRealProdCLM.symm x:=by
  simp only [p,chart,OnePoint.coe_ne_infty,ite_false,finiteCoord,OnePoint.elim_some,id_eq]
 have hd:=bgf hf aH
 have agZ:mi (fderiv ℝ (bo f) x) =
   rB (fderiv ℝ (c3 f p) (chart p p)):=by
  rw [hd.fderiv,a94,o8]
 refine ⟨hd.differentiableAt,?_,?_⟩
 ·rw [← Fg,agZ,acR]
  exact hf.2.2.choose_spec.2.2.2.2
 ·have vX:(lD g p).IsSymm:=by
   rw [eO]
   exact Matrix.isHermitian_iff_isSymm.mp hg.isHermitian
  obtain ⟨c,hc,heq⟩:=alI hf vX
  change lD g p=_ at heq
  rw [eO] at heq
  refine ⟨c,hc,?_⟩
  rw [agZ]
  exact heq
end J
section J
open Matrix al
lemma Ze {f:Sphere->Sphere} {U:Set Sphere} (hf:InjOn f U) {s:Set (ℝ × ℝ)} (hs: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) (aH: ∀ x∈s,f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty) :
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 InjOn (bo f) s:=by
 intro bo
 intro x hx y hy hxy
 have SW:=Complex.equivRealProdCLM.injective hxy
 have ra:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere) =
   f ((Complex.equivRealProdCLM.symm y:ℂ):Sphere):=by
  have hc:=congrArg ((↑):ℂ->Sphere) SW
  exact (CannonMobius.od (aH x hx)).symm.trans
   (hc.trans (CannonMobius.od (aH y hy)))
 exact Complex.equivRealProdCLM.symm.injective
  (OnePoint.coe_injective (hf (hs x hx) (hs y hy) ra))
end J
namespace al
section J
open Matrix
set_option maxHeartbeats 480000 in
lemma aYW {s U:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hU:IsOpen U) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivAt f (A x) x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (bn:MapsTo f s U) (u:(ℝ × ℝ)->UnitAddCircle) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hu:bZ u U) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x) (hg: ∀ x∈s,g x=c x • ((mi (A x))ᵀ*mi (A x))),(∫ y in f '' s,cq (a7 u) (fun _=>1) y) =
   ∫ x in s,cq (a7 (u∘f)) g x:=by
 intro gF bZ gu iH k0 bL a7 mi cq hu g c hc hg
 have aY1: ∀ {s:Set (ℝ × ℝ)} (hs:MeasurableSet s) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivWithinAt f (A x) s x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (v:(ℝ × ℝ)->Fin 2->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (hPD: ∀ x∈s,(g (f x)).PosDef) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x),(∫ y in f '' s,gF (v y) (g y)) = ∫ x in s,gF ((mi (A x))ᵀ*ᵥ v (f x)) (c x • ((mi (A x))ᵀ*g (f x)*mi (A x))):=@aY1
 have abe: ∀ {u:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (hu:bZ u U) {f:(ℝ × ℝ)->(ℝ × ℝ)} {x:ℝ × ℝ} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),![(a7 (u∘f) x).1,(a7 (u∘f) x).2]=(mi (fderiv ℝ f x))ᵀ*ᵥ ![(a7 u (f x)).1,(a7 u (f x)).2]:=@abe
 have heq:=aY1 hs f A
  (fun x hx=>(hf x hx).hasFDerivWithinAt) hinj iA
  (fun y => ![(a7 u y).1,(a7 u y).2]) (fun _=>1)
  (fun _ _=>Matrix.PosDef.one) c hc
 refine heq.trans ?_
 apply setIntegral_congr_fun hs
 intro x hx
 have Hh:=abe hU hu (hf x hx).differentiableAt (bn hx)
 rw [(hf x hx).fderiv] at Hh
 simp only [mul_one]
 rw [← hg x hx,← Hh]
end J
end al
section J
open Matrix al
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aYX {s W:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hW:IsOpen W) {U:Set Sphere} {f:Sphere->Sphere} (hinj:InjOn f U) (hsU: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hf: ∀ p∈U,fO g f p) (hg: ∀ x∈s,(g x).PosDef) (aH: ∀ x∈s,f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty) (bn:MapsTo (bo f) s W) (u:(ℝ × ℝ)->UnitAddCircle) (hu:bZ u W),(∫ y in bo f '' s,cq (a7 u) (fun _=>1) y) =
   ∫ x in s,cq (a7 (u∘bo f)) g x:=by
 intro gF c3 lD fO bZ gu iH k0 bL a7 cq bo hf hg aH bn u hu
 classical
 have kL (x:ℝ × ℝ) (hx:x∈s):=
  alH (hf _ (hsU x hx)) (hg x hx) (aH x hx)
 let c (x:ℝ × ℝ):ℝ:=if hx:x∈s then (kL x hx).2.2.choose else 1
 apply aYW hs hW (bo f)
  (fun x=>fderiv ℝ (bo f) x)
  (fun x hx=>(kL x hx).1.hasFDerivAt)
  (Ze hinj hsU aH)
  (fun x hx=>(kL x hx).2.1.ne') bn u hu g c
 ·intro x hx
  simpa only [c,dif_pos hx] using (kL x hx).2.2.choose_spec.1
 ·intro x hx
  simpa only [c,dif_pos hx] using (kL x hx).2.2.choose_spec.2
lemma aY8 {s W:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hW:IsOpen W) {U:Set Sphere} {f:Sphere->Sphere} (hinj:InjOn f U) (hsU: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hf: ∀ p∈U,fO g f p) (hg: ∀ x∈s,(g x).PosDef) (aH: ∀ x∈s,f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty) (bn:MapsTo (bo f) s W) (u F:(ℝ × ℝ)->UnitAddCircle) (hu:bZ u W) (sV: ∀ x∈s,(u∘bo f)=ᶠ[𝓝 x] F),(∫ y in bo f '' s,cq (a7 u) (fun _=>1) y) =
   ∫ x in s,cq (a7 F) g x:=by
 intro gF c3 lD fO bZ gu iH k0 bL a7 cq bo hf hg aH bn u F hu sV
 have tW: ∀ {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g),a7 f x=a7 g x:=@tW
 have aYX: ∀ {s W:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hW:IsOpen W) {U:Set Sphere} {f:Sphere->Sphere} (hinj:InjOn f U) (hsU: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hf: ∀ p∈U,fO g f p) (hg: ∀ x∈s,(g x).PosDef) (aH: ∀ x∈s,f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty) (bn:MapsTo (bo f) s W) (u:(ℝ × ℝ)->UnitAddCircle) (hu:bZ u W),(∫ y in bo f '' s,cq (a7 u) (fun _=>1) y) = ∫ x in s,cq (a7 (u∘bo f)) g x:=@aYX
 refine (aYX hs hW hinj hsU hf hg aH bn u hu).trans ?_
 apply setIntegral_congr_fun hs
 intro x hx
 simp only [cq,tW (sV x hx)]
end J
section J
open al
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aY9 {s W:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hW:IsOpen W) {U:Set Sphere} {f:Sphere->Sphere} (hinj:InjOn f U) (hU:OnePoint.infty∈U) (bq:f OnePoint.infty=OnePoint.infty) (hsU: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hf: ∀ p∈U,fO g f p) (hg: ∀ x∈s,(g x).PosDef) (bn:MapsTo (bo f) s W) (u F:(ℝ × ℝ)->UnitAddCircle) (hu:bZ u W) (sV: ∀ x∈s,(u∘bo f)=ᶠ[𝓝 x] F),(∫ y in bo f '' s,cq (a7 u) (fun _=>1) y) =
   ∫ x in s,cq (a7 F) g x:=by
 intro gF c3 lD fO bZ gu iH k0 bL a7 cq bo hf hg bn u F hu sV
 exact aY8 hs hW hinj hsU hf hg
  (fun x hx=>rF hinj hU bq (hsU x hx)) bn u F hu sV
end J
namespace al
lemma ajv {Q:Set Sphere} (hQ:IsClosed Q) :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 IsClosed (aC Q):=by
 intro aC
 exact hQ.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
lemma bcf (G H:Set Sphere) :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 aC (G∪H)=aC G∪aC H:=by
 intro aC
 exact rfl
lemma bcd {I:Type} (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 aC (gj H) = ⋃ i,de (H i):=by
 intro ag gj de aC
 have PX: ∀ {I:Type} (H:I->ℂ ≃ₜ ℂ) (z:ℂ),(z:Sphere)∈gj H ↔ ∃ i,z∈ag (H i):=@PX
 ext x
 change ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈gj H ↔ _
 rw [PX]
 constructor
 ·rintro ⟨i,hi⟩
  exact mem_iUnion.mpr ⟨i,Complex.equivRealProdCLM.symm x,hi,
   Complex.equivRealProdCLM.apply_symm_apply x⟩
 ·intro hx
  obtain ⟨i,z,hz,hzx⟩:=mem_iUnion.mp hx
  refine ⟨i,?_⟩
  simpa only [← hzx,ContinuousLinearEquiv.symm_apply_apply] using hz
lemma M5 {I:Type} (T:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 let jh {I:Type} (T:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (gj T)ᶜ
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 IsClosed (aC (jh T)):=by
 intro ag gj jh aC
 exact ajv (a0W T).isClosed_compl
lemma Yt {I J:Type} (T:I->ℂ ≃ₜ ℂ) (H:J->ℂ ≃ₜ ℂ) (G B:Set Sphere) (π:Sphere->Sphere) (aI: ∀ x∈Gᶜ,π x∈B) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 let jh {I:Type} (T:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (gj T)ᶜ
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 ∀ (ay:π ⁻¹' B⊆gj T∪gj H),aC (jh T)⊆aC G ∪ ⋃ j,de (H j):=by
 intro ag gj jh de aC ay
 have avQ: ∀ {I J:Type} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ) (G B:Set Sphere) (π:Sphere->Sphere) (aI: ∀ x∈Gᶜ,π x∈B) (ay:π ⁻¹' B⊆gj T∪gj F),jh T⊆G∪gj F:=@avQ
 have bcf: ∀ (G H:Set Sphere),aC (G∪H)=aC G∪aC H:=@bcf
 have bcd: ∀ {I:Type} (H:I->ℂ ≃ₜ ℂ),aC (gj H) = ⋃ i,de (H i):=@bcd
 have aq:aC (jh T)⊆aC (G∪gj H):=
  preimage_mono (avQ T H G B π aI ay)
 simpa only [bcf,bcd] using aq
lemma bcz {J:Type} {K:Set (ℝ × ℝ)} {C:Set Sphere} (H:J->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 ∀ (hKC:g0 K⊆C) (hHC: ∀ j,Disjoint (((↑):ℂ->Sphere) '' closure (ag (H j))) C),∀ x∈K,∀ j,x∉de (H j):=by
 intro ag de g0 hKC hHC
 intro x hx j hj
 obtain ⟨z,hz,rfl⟩:=hj
 exact Set.disjoint_left.mp (hHC j) ⟨z,subset_closure hz,rfl⟩
  (hKC ((qD K z).mpr hx))
lemma bcs {J:Type} {G:Set Sphere} (H:J->ℂ ≃ₜ ℂ) (χ:(ℝ × ℝ)->ℝ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 let o1 (χ:(ℝ × ℝ)->ℝ):Set Sphere:=
  g0 (interior {z | χ z=1})ᶜ
 ∀ (hG: ∀ j z,z∈frontier (ag (H j))->(z:Sphere)∈G) (hHC: ∀ j,Disjoint (((↑):ℂ->Sphere) '' closure (ag (H j))) (o1 χ)),∀ j z,z∈frontier (ag (H j)) →
   Complex.equivRealProdCLM z∈aC G∩interior {x | χ x=1}:=by
 intro ag g0 aC o1 hG hHC
 intro j z hz
 refine ⟨?_,PG (H j) χ (hHC j) z hz⟩
 simpa only [aC,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hG j z hz
end al
section J
open al
open scoped ContDiff
lemma oX.Ql {f:Sphere->Sphere} {x:ℝ × ℝ} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let oX (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧ContDiffAt ℝ (⊤: ℕ∞) (c3 f p) (chart p p)
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hf:oX f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),ContDiffAt ℝ ∞ (bo f) x:=by
 intro c3 oX bo hf aH
 let p:Sphere:=((Complex.equivRealProdCLM.symm x:ℂ):Sphere)
 have hd:ContDiffAt ℝ ∞ (c3 f p) (Complex.equivRealProdCLM.symm x):=by
  simpa only [p,sE] using hf.2
 have hc:=Complex.equivRealProdCLM.contDiff.contDiffAt.comp x
  (hd.comp x Complex.equivRealProdCLM.symm.contDiff.contDiffAt)
 have heq:bo f =
   Complex.equivRealProdCLM∘c3 f p∘Complex.equivRealProdCLM.symm:=by
  funext y
  simp only [bo,c3,p,chart,chartSymm,
   OnePoint.coe_ne_infty,ite_false,aH,Function.comp_apply]
 simpa only [heq] using hc
lemma ln {p:Sphere} (hp:p≠OnePoint.infty) :
 ((finiteCoord p:ℂ):Sphere)=p:=CannonMobius.od hp
lemma apq {f:Sphere->Sphere} {U V:Set Sphere} (hf:MapsTo f U V) {x:ℝ × ℝ} :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hx:x∈aC U) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),bo f x∈aC V:=by
 intro aC bo hx aH
 change ((Complex.equivRealProdCLM.symm (bo f x):ℂ):Sphere)∈V
 simpa only [bo,ContinuousLinearEquiv.symm_apply_apply,
  ln aH] using hf hx
lemma Zf {f fi:Sphere->Sphere} {U:Set Sphere} (hl: ∀ p∈U,fi (f p)=p) {x:ℝ × ℝ} :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hx:x∈aC U) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),bo fi (bo f x)=x:=by
 intro aC bo hx aH
 simp only [bo,ContinuousLinearEquiv.symm_apply_apply,
  ln aH,hl _ hx,fP,
  ContinuousLinearEquiv.apply_symm_apply]
lemma jQ {U:Set Sphere} (hU:IsOpen U) :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 IsOpen (aC U):=by
 intro aC
 exact hU.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
lemma bfr {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 ∀ (hu:bZ u U) {f:E->H} {V:Set E} (hf: ∀ x∈V,ContDiffAt ℝ ∞ f x) (bn:MapsTo f V U),bZ (u∘f) V:=by
 intro bZ hu f V hf bn
 intro x hx a bQ
 exact (hu (f x) (bn hx) a bQ).comp x (hf x hx)
end J
namespace al
section J
open scoped ContDiff Matrix.Norms.Elementwise
lemma Ba {I:Type} (T:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 let jh {I:Type} (T:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (gj T)ᶜ
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 let a2 {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,ba (H i))ᶜ
 a2 T⊆jh T:=by
 intro ag gj jh ba a2
 intro p hp aI
 obtain ⟨i,z,hz,rfl⟩:=mem_iUnion.mp aI
 exact hp (mem_iUnion.mpr ⟨i,z,subset_closure hz,rfl⟩)
end J
section J
open Classical
open scoped ContDiff
lemma Fy {W A:Set (ℝ × ℝ)} (hW:IsClosed W) (hWA:Disjoint W A) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle) :
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 t6 W c f=ᶠ[𝓝ˢ A] f:=by
 intro t6
 apply eventually_nhdsSet_iff_forall.mpr
 intro x hx
 have hxW:x∉W:=fun h=>Set.disjoint_left.mp hWA h hx
 filter_upwards [hW.isOpen_compl.mem_nhds hxW] with y hy
 exact piecewise_eq_of_notMem W _ _ hy
lemma aGY {W M G:Set (ℝ × ℝ)} (hW:IsClosed W) (hWM:Disjoint W M) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 ∀ (hf:bZ f (G∩interior M)),bZ (t6 W c f) (G∩interior M):=by
 intro bZ t6 hf
 apply sh.mpr
 intro x hx
 obtain ⟨u,hu,huf⟩:=sh.mp hf x hx
 exact ⟨u,hu,huf.trans ((Fy hW hWM c f).filter_mono
  (nhds_le_nhdsSet (interior_subset hx.2))).symm⟩
lemma aeP {W M:Set (ℝ × ℝ)} (hW:IsClosed W) (hWM:Disjoint W M) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle) {x:ℝ × ℝ} (hx:x∈M) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 a7 (t6 W c f) x=a7 f x:=by
 intro gu iH k0 bL a7 t6
 exact tW
  ((Fy hW hWM c f).filter_mono (nhds_le_nhdsSet hx))
lemma aGX {W M G:Set (ℝ × ℝ)} (hW:IsClosed W) (hWM:Disjoint W M) (hG:MeasurableSet G) (hM:MeasurableSet M) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 ∀ (hf:MeasureTheory.MemLp (a7 f) 2 (MeasureTheory.volume.restrict (G∩M))),MeasureTheory.MemLp (a7 (t6 W c f)) 2
   (MeasureTheory.volume.restrict (G∩M)):=by
 intro gu iH k0 bL a7 t6 hf
 apply MemLp.ae_eq (hf_Lp:=hf)
 filter_upwards [MeasureTheory.ae_restrict_mem₀
  ((hG.inter hM).nullMeasurableSet)] with x hx
 ·exact (aeP hW hWM c f hx.2).symm
set_option maxHeartbeats 480000 in
lemma aeO {W M:Set (ℝ × ℝ)} (hW:IsClosed W) (hWM:Disjoint W M) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) (P:ℝ->ℝ) {x:ℝ × ℝ} (hx:x∈M) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 a7 (pR (t6 W c f) χ P) x =
   a7 (pR f χ P) x:=by
 intro kH gu iH k0 bL a7 pR t6
 have tW: ∀ {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g),a7 f x=a7 g x:=@tW
 have Fy: ∀ {W A:Set (ℝ × ℝ)} (hW:IsClosed W) (hWA:Disjoint W A) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle),t6 W c f=ᶠ[𝓝ˢ A] f:=@Fy
 apply tW
 filter_upwards [(Fy hW hWM c f).filter_mono
  (nhds_le_nhdsSet hx)] with y hy
 simp only [pR,kH,hy]
lemma aGW {n:ℕ} (W M:Fin n->Set (ℝ × ℝ)) (hW: ∀ l,IsClosed (W l)) (hWM: ∀ l,Disjoint (W l) (M l)) (c:Fin n->UnitAddCircle) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 eQ M (g3
   (fun l=>t6 (W l) (c l) (f l)) χ N δ θ) =
   eQ M (g3 f χ N δ θ):=by
 intro kH kg b9 cG aY n8 c8 gu iH k0 bL a7 pR eQ g3 t6
 have aeO: ∀ {W M:Set (ℝ × ℝ)} (hW:IsClosed W) (hWM:Disjoint W M) (c:UnitAddCircle) (f:(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) (P:ℝ->ℝ) {x:ℝ × ℝ} (hx:x∈M),a7 (pR (t6 W c f) χ P) x=a7 (pR f χ P) x:=@aeO
 funext x
 unfold eQ
 apply Finset.sum_congr rfl
 intro p _
 rw [y2,y2]
 by_cases hx:x∈M (c8 p).1∩M (c8 p).2
 ·simp only [indicator_of_mem hx,g3]
  rw [aeO (hW _) (hWM _) _ _ _ _ hx.1,
   aeO (hW _) (hWM _) _ _ _ _ hx.2]
 ·simp only [indicator_of_notMem hx]
lemma aB4
  {I:Type} [Finite I] (B:I->Set (ℝ × ℝ))
  (hB: ∀ i,IsCompact (B i)) (av:Pairwise (Disjoint on B))
  (V:I->Set (ℝ × ℝ)) (hV: ∀ i,IsOpen (V i)) (hBV: ∀ i,B i⊆V i) :
  ∃ O C:I->Set (ℝ × ℝ),
   (∀ i,IsOpen (O i)∧B i⊆O i∧IsClosed (C i)∧O i⊆C i∧C i⊆V i) ∧
   Pairwise (Disjoint on C):=by
 have hn:Pairwise (Disjoint on fun i=>𝓝ˢ (B i)):=fun i j hij =>
  disjoint_nhdsSet_nhdsSet (hB i).isClosed (hB j).isClosed (av hij)
 obtain ⟨W,hW,hWd⟩:=hn.exists_mem_filter_basis_of_disjoint (fun i=>hasBasis_nhdsSet (B i))
 have hc (i:I): ∃ O,IsOpen O∧B i⊆O∧closure O⊆W i∩V i:=
  (hB i).exists_isOpen_closure_subset
   (((hW i).1.inter (hV i)).mem_nhdsSet.mpr (subset_inter (hW i).2 (hBV i)))
 choose O hOo hBO Sd using hc
 refine ⟨O,fun i=>closure (O i),fun i =>
  ⟨hOo i,hBO i,isClosed_closure,subset_closure,(Sd i).trans inter_subset_right⟩,?_⟩
 exact fun i j hij=>(hWd hij).mono
  ((Sd i).trans inter_subset_left) ((Sd j).trans inter_subset_left)
lemma a5J {h θ:ℝ} (hh:0<h) :
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 θ+h/2∉lC h θ:=by
 intro lC
 rintro ⟨k,hk⟩
 have heq:(k:ℝ)=1/2:=by nlinarith
 have hk0:(0:ℤ)<k:=by exact_mod_cast (show (0:ℝ)<(k:ℝ) by rw [heq];norm_num)
 have hk1:k<(1:ℤ):=by exact_mod_cast (show (k:ℝ)<1 by rw [heq];norm_num)
 omega
end J
section J
open Classical
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma aDp {I:Type} [Fintype I] {n:ℕ} (B:I->Set (ℝ × ℝ)) (hB: ∀ i,IsCompact (B i)) (av:Pairwise (Disjoint on B)) (V:I->Set (ℝ × ℝ)) (hV: ∀ i,IsOpen (V i)) (hBV: ∀ i,B i⊆V i) {K:Set (ℝ × ℝ)} (hVK: ∀ i,Disjoint (V i) K) (M:Fin n->Set (ℝ × ℝ)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (present:I->Fin n->Prop) (xF: ∀ i l,¬present i l->Disjoint (V i) (M l)) (v:I->Fin n->(ℝ × ℝ)->ℝ) (hv: ∀ i l,present i l->ContDiffOn ℝ ∞ (v i l) (V i)) (bd: ∀ i l,present i l -> ∀ x∈V i,(v i l x:UnitAddCircle)=f l x) {h:ℝ} (hh:0<h) (θ:Fin n->ℝ) (active:I->Fin n) :
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 let t6 (W:Set (ℝ × ℝ)) (c:UnitAddCircle)
   (f:(ℝ × ℝ)->UnitAddCircle):(ℝ × ℝ)->UnitAddCircle:=
  W.piecewise (fun _=>c) f
 ∀ (cv: ∀ i l,present i l->l≠active i →
   Disjoint (v i l '' B i) (lC h (θ l))),∃ (O:I->Set (ℝ × ℝ)) (W:Fin n->Set (ℝ × ℝ))
   (u:I->Fin n->(ℝ × ℝ)->ℝ),
   (∀ i,IsOpen (O i)∧B i⊆O i∧O i⊆V i) ∧
   (∀ l,IsClosed (W l)∧Disjoint (W l) (M l)∧Disjoint (W l) K) ∧
   (∀ i l,ContDiffOn ℝ ∞ (u i l) (O i)) ∧
   (∀ i l x,x∈O i->(u i l x:UnitAddCircle) =
    t6 (W l) ((θ l+h/2:ℝ):UnitAddCircle) (f l) x) ∧
   (∀ i l,l≠active i->Disjoint (u i l '' B i) (lC h (θ l))) ∧
   (∀ i l,present i l->EqOn (u i l) (v i l) (O i)):=by
 intro lC t6 cv
 obtain ⟨O,C,hC,hCd⟩:=aB4 B hB av V hV hBV
 let W:Fin n->Set (ℝ × ℝ):=fun l => ⋃ i:{i // ¬present i l},C i
 let u:I->Fin n->(ℝ × ℝ)->ℝ:=fun i l =>
  if present i l then v i l else fun _=>θ l+h/2
 have hWM (l:Fin n):Disjoint (W l) (M l):=by
  apply Set.disjoint_left.mpr
  rintro x hx hm
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  exact Set.disjoint_left.mp (xF i l i.property) ((hC i).2.2.2.2 hi) hm
 have hWK (l:Fin n):Disjoint (W l) K:=by
  apply Set.disjoint_left.mpr
  rintro x hx hk
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  exact Set.disjoint_left.mp (hVK i) ((hC i).2.2.2.2 hi) hk
 have hpW (i:I) (l:Fin n) (hi:present i l) {x} (hx:x∈O i):x∉W l:=by
  intro hw
  obtain ⟨j,hj⟩:=mem_iUnion.mp hw
  have hne:i≠j.val:=fun heq=>j.property (heq ▸ hi)
  exact Set.disjoint_left.mp (hCd hne) ((hC i).2.2.2.1 hx) hj
 refine ⟨O,W,u,fun i=>⟨(hC i).1,(hC i).2.1,
  ((hC i).2.2.2.1).trans (hC i).2.2.2.2⟩,
  fun l=>⟨isClosed_iUnion_of_finite fun i=>(hC i).2.2.1,hWM l,hWK l⟩,?_,?_,?_,?_⟩
 ·intro i l
  by_cases hi:present i l
  ·simpa only [u,if_pos hi] using (hv i l hi).mono
    (((hC i).2.2.2.1).trans (hC i).2.2.2.2)
  ·simp only [u,if_neg hi]
   exact contDiffOn_const
 ·intro i l x hx
  by_cases hi:present i l
  ·rw [show u i l x=v i l x by simp only [u,if_pos hi]]
   unfold t6;rw [piecewise_eq_of_notMem _ _ _ (hpW i l hi hx)]
   exact bd i l hi x (((hC i).2.2.2.1).trans (hC i).2.2.2.2 hx)
  ·have hxW:x∈W l:=mem_iUnion.mpr ⟨⟨i,hi⟩,(hC i).2.2.2.1 hx⟩
   simp only [u,if_neg hi,t6,piecewise_eq_of_mem _ _ _ hxW]
 ·intro i l hla
  by_cases hi:present i l
  ·simpa only [u,if_pos hi] using cv i l hi hla
  ·apply Set.disjoint_left.mpr
   rintro r ⟨x,_,rfl⟩ hr
   exact a5J hh (by simpa only [u,if_neg hi] using hr)
 ·intro i l hi x _
  simp only [u,if_pos hi]
lemma aGo
  {I:Type} {n:ℕ} (L:Fin n->Type)
  (G K:Set (ℝ × ℝ)) (hG:IsOpen G) (hK:IsClosed K)
  (M:Fin n->Set (ℝ × ℝ)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
  (P: ∀ l,L l->Set (ℝ × ℝ))
  (v: ∀ l,L l->(ℝ × ℝ)->ℝ)
  (hv: ∀ l a,ContDiffOn ℝ ∞ (v l a) (G∩P l a))
  (bd: ∀ l a x,x∈G∩P l a->(v l a x:UnitAddCircle)=f l x)
  (B Nbh:I->Set (ℝ × ℝ)) (m8: ∀ i,IsOpen (Nbh i))
  (hBN: ∀ i,B i⊆Nbh i)
  (ed: ∀ i l,Disjoint (Nbh i) (M l) ∨ ∃ a,Nbh i⊆interior (M l)∩P l a)
  (χ:(ℝ × ℝ)->ℝ)
  (hBG: ∀ i,B i⊆G) (hBK: ∀ i,Disjoint (B i) K)
  (xD: ∀ i,B i⊆interior {x | χ x=1}) :
  ∃ (O:I->Set (ℝ × ℝ)) (present:I->Fin n->Prop)
   (u:I->Fin n->(ℝ × ℝ)->ℝ),
   (∀ i,IsOpen (O i)∧B i⊆O i∧O i⊆G∧Disjoint (O i) K ∧
    ∀ x∈O i,χ x=1) ∧
   (∀ i l,¬present i l->Disjoint (O i) (M l)) ∧
   (∀ i l,present i l->ContDiffOn ℝ ∞ (u i l) (O i)) ∧
   (∀ i l,present i l -> ∀ x∈O i,(u i l x:UnitAddCircle)=f l x) ∧
   ∀ i l,present i l->O i⊆interior (M l):=by
 let present (i:I) (l:Fin n):Prop:=¬Disjoint (Nbh i) (M l)
 have ha (i:I) (l:Fin n) (h:present i l): ∃ a,Nbh i⊆interior (M l)∩P l a:=
  (ed i l).resolve_left h
 let u (i:I) (l:Fin n):(ℝ × ℝ)->ℝ:=
  if h:present i l then v l (Classical.choose (ha i l h)) else fun _=>0
 let O (i:I):=((G∩Nbh i)∩interior {x | χ x=1})∩Kᶜ
 have hON (i:I):O i⊆Nbh i:=fun _ hx=>hx.1.1.2
 refine ⟨O,present,u,?_,?_,?_,?_,?_⟩
 ·intro i
  refine ⟨((hG.inter (m8 i)).inter isOpen_interior).inter hK.isOpen_compl,
   ?_,fun _ hx=>hx.1.1.1,?_,fun x hx=>(show x∈{y | χ y=1} from interior_subset hx.1.2)⟩
  ·intro x hx
   exact ⟨⟨⟨hBG i hx,hBN i hx⟩,xD i hx⟩,
    fun hk=>Set.disjoint_left.mp (hBK i) hx hk⟩
  ·exact disjoint_compl_left.mono_left inter_subset_right
 ·intro i l h
  exact (not_not.mp h).mono_left (hON i)
 ·intro i l h
  simp only [u,dif_pos h]
  apply (hv l (Classical.choose (ha i l h))).mono
  intro x hx
  exact ⟨hx.1.1.1,(Classical.choose_spec (ha i l h) (hON i hx)).2⟩
 ·intro i l h x hx
  simp only [u,dif_pos h]
  exact bd l (Classical.choose (ha i l h)) x
   ⟨hx.1.1.1,(Classical.choose_spec (ha i l h) (hON i hx)).2⟩
 ·intro i l h x hx
  exact (Classical.choose_spec (ha i l h) (hON i hx)).1
end J
end al
section J
open al
open scoped ENNReal ComplexConjugate
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma atz :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere},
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
 let EK (η:ProbabilityMeasure C(unitInterval,ℂ)):ProbabilityMeasure UnitAddCircle:=
  η.map (f:=fun γ:C(unitInterval,ℂ)=>bS (γ 0)) (Iz.comp (continuous_eval_const 0).measurable).aemeasurable
 let BS [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] (η:ProbabilityMeasure C(unitInterval,Sphere)) (F:C(Sphere,ℂ)) :
   ProbabilityMeasure C(unitInterval,ℂ):=η.map F.continuous_postcomp.measurable.aemeasurable
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) (F:C(Sphere,ℂ)) (hF:EqOn F (kp K b)
   (closure (((↑):ℂ->Sphere) '' ag K))) (η:ProbabilityMeasure C(unitInterval,Sphere)) (hη: ∀ᵐ γ ∂(η:Measure C(unitInterval,Sphere)),
   γ∈mU (((↑):ℂ->Sphere) '' ag K) b) (cv: ∀ x∈frontier (((↑):ℂ->Sphere) '' ag K),
   cp η x=0),NullSingletonClass (EK (BS η F):Measure UnitAddCircle):=by
 intro gMet gMpath gPath K b
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 intro bS ag cp mU m4 n2 kp EK BS hb F hF η hη cv
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let sD (K:ℂ ≃ₜ ℂ) (b:Sphere) (θ:UnitAddCircle):Sphere:=
  ((K (m4 (-n2 K b) (eR θ)):ℂ):Sphere)
 have yH: ∀ {z:ℂ} (hz: ‖z‖ = 1),eR (bS z)=z:=@yH
 have Ka: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) (θ:UnitAddCircle),kp K b (sD K b θ)=eR θ:=@Ka
 have ayT: ∀ (η:ProbabilityMeasure C(unitInterval,ℂ)) (hη: ∀ᵐ γ ∂(η:Measure C(unitInterval,ℂ)),‖γ 0‖ = 1) (cv: ∀ z:ℂ,‖z‖ = 1->cp η z=0),NullSingletonClass (EK η:Measure UnitAddCircle):=@ayT
 have aaX: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) (F:C(Sphere,ℂ)) (hF:EqOn F (kp K b) (closure (((↑):ℂ->Sphere) '' ag K))) {γ:C(unitInterval,Sphere)} (hγ:γ∈mU (((↑):ℂ->Sphere) '' ag K) b),F.comp γ∈bH:=@aaX
 have aty (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) (F:C(Sphere,ℂ)) (hF:EqOn F (kp K b) (closure (((↑):ℂ->Sphere) '' ag K))) (η:ProbabilityMeasure C(unitInterval,Sphere)) (hη: ∀ᵐ γ ∂(η:Measure C(unitInterval,Sphere)),γ∈mU (((↑):ℂ->Sphere) '' ag K) b) {x:Sphere} (hx:x∈closure (((↑):ℂ->Sphere) '' ag K)):cp (BS η F) (kp K b x)=cp η x:=aty (K:=K) (b:=b) (hb:=hb) (F:=F) (hF:=hF) (η:=η) (hη:=hη) (x:=x) (hx:=hx)
 apply ayT
 ·unfold BS;rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff F.continuous_postcomp.measurable.aemeasurable
   (measurableSet_eq_fun ((continuous_eval_const 0).norm.measurable) measurable_const)).mpr
  exact hη.mono fun _ h=>(aaX K hb F hF h).2.1
 ·intro z hz
  let x:=sD K b (bS z)
  have hx:x∈frontier (((↑):ℂ->Sphere) '' ag K):=
   J9 K hb _
  have he:kp K b x=z:=by
   rw [Ka K hb,yH hz]
  rw [← he,aty K hb F hF η hη (frontier_subset_closure hx)]
  exact cv x hx
end J
section J
open Classical
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aDk
  {n:ℕ} {S:Type} (L:Fin n->Type)
  (U:Set Sphere) (M:Fin n->Set Sphere) (hM: ∀ l,IsClosed (M l))
  (aV: ∀ l,frontier (M l)⊆U)
  (σ:S->Sphere) (hσ: ∀ s,σ s∉U) (singular:Fin n->Sphere)
  (P: ∀ l,L l->Set Sphere) (hP: ∀ l i,IsOpen (P l i))
  (v: ∀ l,L l->Sphere->ℝ) (B: ∀ l,L l->ℝ)
  (hbound: ∀ l i x,|v l i x| ≤ B l i)
  (a b:Fin n->S->ℝ)
  (bO: ∀ s l,σ s∈M l->σ s≠singular l -> ∃ i:L l,
   σ s∈P l i∧a l s=liminf (v l i) (𝓝[U] (σ s)) ∧
    b l s=limsup (v l i) (𝓝[U] (σ s))) :
  ∃ (N:S->Set Sphere) (u:S->Fin n->Sphere->ℝ) (C:S->Fin n->ℝ),
   (∀ s,IsOpen (N s)∧σ s∈N s) ∧
   (∀ s l,σ s∈M l->N s⊆interior (M l)) ∧
   (∀ s l,σ s∉M l->Disjoint (N s) (M l)) ∧
   (∀ s l x,|u s l x| ≤ C s l) ∧
   (∀ s l,σ s∈M l->σ s≠singular l -> ∃ i:L l,
    N s⊆P l i∧u s l=v l i) ∧
   ∀ s l,σ s∈M l->σ s≠singular l →
    limsup (u s l) (𝓝[U∩N s] (σ s)) -
     liminf (u s l) (𝓝[U∩N s] (σ s))=b l s - a l s:=by
 let A (s:S) (l:Fin n):Prop:=σ s∈M l∧σ s≠singular l
 let idx (s:S) (l:Fin n) (h:A s l):L l:=Classical.choose (bO s l h.1 h.2)
 have hi (s:S) (l:Fin n) (h:A s l) :
   σ s∈P l (idx s l h)∧a l s=liminf (v l (idx s l h)) (𝓝[U] (σ s)) ∧
    b l s=limsup (v l (idx s l h)) (𝓝[U] (σ s)):=Classical.choose_spec (bO s l h.1 h.2)
 let V (s:S) (l:Fin n):Set Sphere:=
  if h:A s l then interior (M l)∩P l (idx s l h)
  else if σ s∈M l then interior (M l) else (M l)ᶜ
 let N (s:S):Set Sphere:=⋂ l,V s l
 let u (s:S) (l:Fin n):Sphere->ℝ:=
  if h:A s l then v l (idx s l h) else fun _=>0
 let C (s:S) (l:Fin n):ℝ:=if h:A s l then B l (idx s l h) else 0
 have hint (s:S) (l:Fin n) (hs:σ s∈M l):σ s∈interior (M l):=
  (mem_interior_iff_notMem_frontier hs).mpr (fun hb=>hσ s (aV l hb))
 have hV (s:S) (l:Fin n):IsOpen (V s l)∧σ s∈V s l:=by
  by_cases h:A s l
  ·simp only [V,dif_pos h]
   exact ⟨isOpen_interior.inter (hP l _),hint s l h.1,(hi s l h).1⟩
  ·simp only [V,dif_neg h]
   by_cases hm:σ s∈M l
   ·simp only [if_pos hm]
    exact ⟨isOpen_interior,hint s l hm⟩
   ·simp only [if_neg hm]
    exact ⟨(hM l).isOpen_compl,hm⟩
 have hN (s:S):IsOpen (N s)∧σ s∈N s:=
  ⟨isOpen_iInter_of_finite (fun l=>(hV s l).1),mem_iInter.mpr (fun l=>(hV s l).2)⟩
 have aq (s:S) (l:Fin n):N s⊆V s l:=iInter_subset (V s) l
 refine ⟨N,u,C,hN,?_,?_,?_,?_,?_⟩
 ·intro s l hm x hx
  have hxV:=aq s l hx
  by_cases h:A s l
  ·have hx':x∈interior (M l)∩P l (idx s l h):=by
    simpa only [V,dif_pos h] using hxV
   exact hx'.1
  ·simpa only [V,dif_neg h,if_pos hm] using hxV
 ·intro s l hm
  have ha: ¬A s l:=fun h=>hm h.1
  have hs:N s⊆(M l)ᶜ:=by
   simpa only [V,dif_neg ha,if_neg hm] using aq s l
  exact Set.disjoint_left.mpr (fun _ hx hxm=>hs hx hxm)
 ·intro s l x
  by_cases h:A s l
  ·simpa only [u,C,dif_pos h] using hbound l (idx s l h) x
  ·simp only [u,C,dif_neg h,abs_zero,le_refl]
 ·intro s l hm hb
  let h:A s l:=⟨hm,hb⟩
  refine ⟨idx s l h,?_,by simp only [u,dif_pos h]⟩
  intro x hx
  have hxV:x∈interior (M l)∩P l (idx s l h):=by
   simpa only [V,dif_pos h] using aq s l hx
  exact hxV.2
 ·intro s l hm hb
  let h:A s l:=⟨hm,hb⟩
  have hn:𝓝[U∩N s] (σ s)=𝓝[U] (σ s):=
   nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds ((hN s).1.mem_nhds (hN s).2))
  rw [hn]
  simp only [u,dif_pos h]
  rw [← (hi s l h).2.1,← (hi s l h).2.2]
end J
section J
open Classical al
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma aDm {n:ℕ} {S:Type} (L:Fin n->Type) (U G:Set Sphere) (π:Sphere->Sphere) (M:Fin n->Set Sphere) (hM: ∀ l,IsClosed (M l)) (aV: ∀ l,frontier (M l)⊆U) (σ:S->Sphere) (hσ: ∀ s,σ s∉U) (singular:Fin n->Sphere) (P: ∀ l,L l->Set Sphere) (hP: ∀ l i,IsOpen (P l i)) (v: ∀ l,L l->Sphere->ℝ) (B: ∀ l,L l->ℝ) (hbound: ∀ l i x,|v l i x| ≤ B l i) (a b:Fin n->S->ℝ) (bO: ∀ s l,σ s∈M l->σ s≠singular l -> ∃ i:L l,
   σ s∈P l i∧a l s=liminf (v l i) (𝓝[U] (σ s)) ∧
    b l s=limsup (v l i) (𝓝[U] (σ s))) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 ∀ (hv: ∀ l i,ContDiffOn ℝ ∞
   (fun x:ℝ × ℝ=>v l i (π (Complex.equivRealProdCLM.symm x:Sphere)))
   (aC G∩aC (π ⁻¹' P l i))) (bd: ∀ l i x,x∈aC G∩aC (π ⁻¹' P l i) →
   (v l i (π (Complex.equivRealProdCLM.symm x:Sphere)):UnitAddCircle)=f l x),∃ (N:S->Set Sphere) (u:S->Fin n->Sphere->ℝ) (C:S->Fin n->ℝ),
   (∀ s,IsOpen (N s)∧σ s∈N s) ∧
   (∀ s l,σ s∈M l->N s⊆interior (M l)) ∧
   (∀ s l,σ s∉M l->Disjoint (N s) (M l)) ∧
   (∀ s l x,|u s l x| ≤ C s l) ∧
   (∀ s l,σ s∈M l->σ s≠singular l →
    limsup (u s l) (𝓝[U∩N s] (σ s)) -
     liminf (u s l) (𝓝[U∩N s] (σ s))=b l s - a l s) ∧
   (∀ s l,σ s∈M l->σ s≠singular l->ContDiffOn ℝ ∞
    (fun x:ℝ × ℝ=>u s l (π (Complex.equivRealProdCLM.symm x:Sphere)))
    (aC G∩aC (π ⁻¹' N s))) ∧
   (∀ s l,σ s∈M l->σ s≠singular l -> ∀ x,
    x∈aC G∩aC (π ⁻¹' N s) →
    (u s l (π (Complex.equivRealProdCLM.symm x:Sphere)):UnitAddCircle)=f l x):=by
 intro aC hv bd
 obtain ⟨N,u,C,hN,hNM,av,hb,CK,ec⟩:=
  aDk L U M hM aV σ hσ singular P hP v B hbound a b bO
 refine ⟨N,u,C,hN,hNM,av,hb,ec,?_,?_⟩
 ·intro s l hs hne
  obtain ⟨i,hNP,hu⟩:=CK s l hs hne
  rw [hu]
  apply (hv l i).mono
  intro x hx
  exact ⟨hx.1,hNP hx.2⟩
 ·intro s l hs hne x hx
  obtain ⟨i,hNP,hu⟩:=CK s l hs hne
  rw [hu]
  exact bd l i x ⟨hx.1,hNP hx.2⟩
end J
namespace al
lemma bgA {I:Type} (S:Finset I)
  (A a:I->ℝ) {h:ℝ} (hh:0≤h)
  (hA: ∀ s∈S,A s≤a s+4*h) :
  Real.sqrt (∑ s∈S,max (A s - a s) 0 ^ 2) ≤
   4*h*Real.sqrt (S.card:ℝ):=by
 have hsum:(∑ s∈S,max (A s - a s) 0 ^ 2)≤(S.card:ℝ)*(4*h) ^ 2:=by
  calc
   _ ≤ ∑ _s∈S,(4*h) ^ 2:=by
    apply Finset.sum_le_sum
    intro s hs
    have hb:max (A s - a s) 0≤4*h:=
     max_le (by linarith [hA s hs]) (by positivity)
    exact pow_le_pow_left₀ (le_max_right _ _) hb 2
   _=_:=by simp [nsmul_eq_mul]
 apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
 rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _=> sq_nonneg _))]
 calc
  _≤(S.card:ℝ)*(4*h) ^ 2:=hsum
  _=(4*h*Real.sqrt (S.card:ℝ)) ^ 2:=by
   simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg S.card)]
   ring
lemma apu {I:Type} (S T:Finset I)
  (hST:S⊆T) (A a:I->ℝ) {h η:ℝ} (hh:0≤h)
  (hA: ∀ s∈S,A s≤a s+4*h)
  (bh:h*Real.sqrt (T.card:ℝ)<η) :
  Real.sqrt (∑ s∈S,max (A s - a s) 0 ^ 2)<4*η:=by
 have k6:(S.card:ℝ)≤T.card:=by exact_mod_cast Finset.card_le_card hST
 have hle:=(bgA S A a hh hA).trans
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt k6) (by positivity))
 have hlt:4*h*Real.sqrt (T.card:ℝ)<4*η:=by nlinarith [bh]
 exact hle.trans_lt hlt
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma qu.ads {I L:Type} [Fintype I] [Fintype L] {D:I->Set (ℝ × ℝ)} {Ω A:Set (ℝ × ℝ)} {v F:L->(ℝ × ℝ)->UnitAddCircle} :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 ∀ (hF:qu D Ω v F) (hD: ∀ i,IsOpen (D i)) (hA: ∀ x∈A,∀ i,x∉D i),∀ᶠ x in 𝓝ˢ A,∀ l,F l x=v l x:=by
 intro cG bZ gu iH k0 bL a7 qu hF hD hA
 apply eventually_nhdsSet_iff_forall.mpr
 intro x hx
 exact eventually_all.mpr (fun l=>_root_.OMA.S_arxiv_2603_15098.al.qu.xy hF hD (hA x hx) l)
lemma bgG
  {A:Set (ℝ × ℝ)} (u:(ℝ × ℝ)->ℝ) (P:ℝ->ℝ) {a h:ℝ}
  (hbound:0≤a+4*h)
  (g9: ∀ x∈A,∀ y∈A,|P (u x) - P (u y)| ≤ a+4*h) :
  Metric.diam ((fun x=>P (u x)) '' A)≤a+4*h:=by
 apply Metric.diam_le_of_forall_dist_le hbound
 rintro x ⟨p,hp,rfl⟩ y ⟨q,hq,rfl⟩
 simpa only [Real.dist_eq] using g9 p hp q hq
set_option maxHeartbeats 480000 in
lemma bhU {J:Type} [Fintype J] {n:ℕ} {D:J->Set (ℝ × ℝ)} (hD: ∀ j,IsOpen (D j)) {Ω A O:Set (ℝ × ℝ)} (hO:IsOpen O) (hAO:A⊆O) (hA: ∀ x∈A,∀ j,x∉D j) (M:Fin n->Set (ℝ × ℝ)) (f F:Fin n->(ℝ × ℝ)->UnitAddCircle) (χ u:(ℝ × ℝ)->ℝ) (l:Fin n) (hu:ContDiffOn ℝ ∞ u O) (bd: ∀ x∈O,(u x:UnitAddCircle)=f l x) (jP: ∀ x∈O,χ x=1) (N:ℕ) {δ:ℝ} (hδ:0<δ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 let lj {I:Type} {n:ℕ}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ))
   (v F:Fin n->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) (Ω∩interior (M l))) ∧
   qu D ∅ v F
 ∀ (c5:δ<aY N/4) (θ:Fin n->ℝ) (hF:lj D Ω M (g3 f χ N δ θ) F),ContDiffOn ℝ ∞ (fun x=>b9 (aY N) δ (θ l) (u x)) O ∧
   ∀ᶠ x in 𝓝ˢ A,(b9 (aY N) δ (θ l) (u x):UnitAddCircle)=F l x:=by
 intro kH kg b9 cG aY bZ gu iH k0 bL a7 pR g3 qu lj c5 θ hF
 have KJ: ∀ {X:Type} {u χ:X->ℝ} {P:ℝ->ℝ} {x:X} (hχ:χ x=1),kH u χ P x=P (u x):=@KJ
 have xk: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ),ContDiff ℝ ∞ (b9 h δ θ):=@xk
 have Ei: ∀ {N:ℕ} (hN:0<N) (δ θ x:ℝ),b9 (1/(N:ℝ)) δ θ (x+1)=b9 (1/(N:ℝ)) δ θ x+1:=@Ei
 have ir: ∀ (N:ℕ),0<aY N:=@ir
 have BU: ∀ {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) {P:ℝ->ℝ} (hP: ∀ r,P (r+1)=P r+1) {u:X->ℝ} {x:X} (hu:(u x:UnitAddCircle)=f x),pR f χ P x=(kH u χ P x:UnitAddCircle):=@BU
 have hP (r:ℝ):b9 (aY N) δ (θ l) (r+1) =
   b9 (aY N) δ (θ l) r+1:=by
  simpa only [aY,Nat.cast_succ] using
   Ei (Nat.succ_pos N) δ (θ l) r
 refine ⟨(xk (ir N) hδ c5 (θ l)).comp_contDiffOn hu,?_⟩
 filter_upwards [_root_.OMA.S_arxiv_2603_15098.al.qu.ads hF.2 hD hA,hO.mem_nhdsSet.mpr hAO] with x hx hxO
 have heq:=BU (f l) χ hP (bd x hxO)
 have hc:=KJ (u:=u)
  (P:=b9 (aY N) δ (θ l)) (jP x hxO)
 exact (congrArg ((↑):ℝ->UnitAddCircle) hc).symm.trans (heq.symm.trans (hx l).symm)
lemma aq0 {I J:Type} [Fintype I] [Fintype J] {n:ℕ} {D:J->Set (ℝ × ℝ)} (hD: ∀ j,IsOpen (D j)) {Ω:Set (ℝ × ℝ)} (A O:I->Set (ℝ × ℝ)) (hO: ∀ i,IsOpen (O i)) (hAO: ∀ i,A i⊆O i) (hAD: ∀ i x,x∈A i -> ∀ j,x∉D j) (M:Fin n->Set (ℝ × ℝ)) (f F:Fin n->(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) (u:I->Fin n->(ℝ × ℝ)->ℝ) (S:Fin n->Finset I) (a:I->Fin n->ℝ) (hu: ∀ l i,i∈S l->ContDiffOn ℝ ∞ (u i l) (O i)) (bd: ∀ l i,i∈S l -> ∀ x∈O i,(u i l x:UnitAddCircle)=f l x) (jP: ∀ i x,x∈O i->χ x=1) (N:ℕ) {δ η:ℝ} (hδ:0<δ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 let lj {I:Type} {n:ℕ}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ))
   (v F:Fin n->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) (Ω∩interior (M l))) ∧
   qu D ∅ v F
 ∀ (c5:δ<aY N/4) (θ:Fin n->ℝ) (hF:lj D Ω M (g3 f χ N δ θ) F) (ha: ∀ l i,i∈S l->0≤a i l) (hbound: ∀ l i,i∈S l -> ∀ x∈A i,∀ y∈A i,
   |b9 (aY N) δ (θ l) (u i l x) -
    b9 (aY N) δ (θ l) (u i l y)| ≤
     a i l+4*aY N) (bh:aY N*Real.sqrt (Fintype.card I:ℝ)<η),∃ w:I->Fin n->(ℝ × ℝ)->ℝ,
   (∀ l i,i∈S l->ContDiffOn ℝ ∞ (w i l) (O i) ∧
    ∀ᶠ x in 𝓝ˢ (A i),(w i l x:UnitAddCircle)=F l x) ∧
   ∀ l,Real.sqrt (∑ i∈S l,max (Metric.diam (w i l '' A i) - a i l) 0 ^ 2)<4*η:=by
 intro kH kg b9 cG aY bZ gu iH k0 bL a7 pR g3 qu lj c5 θ hF ha hbound bh
 classical
 let w:I->Fin n->(ℝ × ℝ)->ℝ:=fun i l x =>
  b9 (aY N) δ (θ l) (u i l x)
 refine ⟨w,?_,?_⟩
 ·intro l i hi
  exact bhU hD (hO i) (hAO i) (hAD i)
   M f F χ (u i l) l (hu l i hi) (bd l i hi) (jP i) N hδ c5 θ hF
 ·intro l
  have hd (i:I) (hi:i∈S l):Metric.diam (w i l '' A i)≤a i l+4*aY N:=
   bgG (u i l) (b9 (aY N) δ (θ l))
    (by positivity [ha l i hi,ir N]) (hbound l i hi)
  exact apu (S l) Finset.univ (Finset.subset_univ _)
   (fun i=>Metric.diam (w i l '' A i)) (fun i=>a i l)
   (le_of_lt (ir N)) hd
   (by simpa only [Finset.card_univ] using bh)
end J
section J
open Finset
open scoped ContDiff Matrix.Norms.Elementwise
lemma aI1 {K:Set (ℝ × ℝ)} {f u:(ℝ × ℝ)->ℝ} (ip:f=ᶠ[𝓝ˢ K] u) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 ∀ (eO: ∀ᶠ z in 𝓝ˢ K,g z=bT z • 1) {z:ℝ × ℝ} (hz:z∈K),cU f g z=cU u (fun z=>bT z • 1) z:=by
 intro cK gF bT cU eO z hz
 have heq:=(ip.filter_mono (nhds_le_nhdsSet hz)).fderiv_eq (𝕜:=ℝ)
 simp only [cU,cK,heq,eO.self_of_nhdsSet z hz]
lemma aYD {Ω Q G K:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (j7:Q⊆Ω) (hK:IsClosed K) (hKc:IsCompact (closure Kᶜ)) (hKG:K⊆G) {f u:(ℝ × ℝ)->ℝ} (hf:ContDiffOn ℝ ∞ f Ω) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 ∀ (hu:IntegrableOn (cU u (fun z=>bT z • 1)) G) (ip:f=ᶠ[𝓝ˢ K] u) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) (eO: ∀ᶠ z in 𝓝ˢ K,g z=bT z • 1),IntegrableOn (cU f g) Q:=by
 intro cK gF bT cU hu ip g hg hPD eO
 obtain ⟨R,_,hQc,cI⟩:=aBy hQ hKc
 have ht:IntegrableOn (cU f g) (Q \ K):=by
  rw [cI]
  exact (aYC hΩ hQc (fun z hz=>j7 hz.1) hf hg hPD).mono_set sdiff_subset
 have hc:IntegrableOn (cU f g) (Q∩K):=by
  apply (hu.mono_set (fun z hz=>hKG hz.2)).congr
  filter_upwards [ae_restrict_mem (hQ.measurableSet.inter hK.measurableSet)] with z hz
  exact (aI1 ip eO hz.2).symm
 simpa only [inter_union_sdiff] using hc.union ht
end J
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma a9u {I J:Type} [Fintype I] [Fintype J] {n:ℕ} (T:I->ℂ ≃ₜ ℂ) (H:J->ℂ ≃ₜ ℂ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 let lj {I:Type} {n:ℕ}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ))
   (v F:Fin n->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) (Ω∩interior (M l))) ∧
   qu D ∅ v F
 ∀ (hTH: ∀ i j,Disjoint (closure (ag (T i))) (closure (ag (H j)))) {Ω:Set (ℝ × ℝ)} (O:I->Set (ℝ × ℝ)) (hO: ∀ i,IsOpen (O i)) (hTO: ∀ i,frontier (de (T i))⊆O i) (M:Fin n->Set (ℝ × ℝ)) (f F:Fin n->(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) (u:I->Fin n->(ℝ × ℝ)->ℝ) (S:Fin n->Finset I) (a:I->Fin n->ℝ) (hu: ∀ l i,i∈S l->ContDiffOn ℝ ∞ (u i l) (O i)) (bd: ∀ l i,i∈S l -> ∀ x∈O i,(u i l x:UnitAddCircle)=f l x) (jP: ∀ i x,x∈O i->χ x=1) (N:ℕ) {δ η:ℝ} (hδ:0<δ) (c5:δ<aY N/4) (θ:Fin n->ℝ) (hF:lj (fun j=>de (H j)) Ω M
   (g3 f χ N δ θ) F) (ha: ∀ l i,i∈S l->0≤a i l) (hbound: ∀ l i,i∈S l -> ∀ x∈frontier (ag (T i)),
   ∀ y∈frontier (ag (T i)),
   |b9 (aY N) δ (θ l) (u i l (Complex.equivRealProdCLM x)) -
    b9 (aY N) δ (θ l) (u i l (Complex.equivRealProdCLM y))| ≤
     a i l+4*aY N) (bh:aY N*Real.sqrt (Fintype.card I:ℝ)<η),∃ w:I->Fin n->(ℝ × ℝ)->ℝ,
   (∀ l i,i∈S l->ContDiffOn ℝ ∞ (w i l) (O i) ∧
    ∀ᶠ x in 𝓝ˢ (frontier (de (T i))),(w i l x:UnitAddCircle)=F l x) ∧
   ∀ l,Real.sqrt (∑ i∈S l,
    max (Metric.diam (w i l '' frontier (de (T i))) - a i l) 0 ^ 2)<4*η:=by
 intro kH ag kg b9 cG aY de bZ gu iH k0 bL a7 pR g3 qu lj hTH Ω O hO hTO M f F χ u S a hu bd jP N δ η hδ c5 θ hF ha hbound bh
 have qP: ∀ (H:ℂ ≃ₜ ℂ),frontier (de H)=Complex.equivRealProdCLM '' frontier (ag H):=@qP
 apply aq0
  (fun j=>(uY (H j)).1)
  (fun i=>frontier (de (T i))) O hO hTO ?_
  M f F χ u S a hu bd jP N hδ c5 θ hF ha ?_ bh
 ·intro i x hx j hj
  rw [qP] at hx
  obtain ⟨z,hz,rfl⟩:=hx
  obtain ⟨y,hy,hyz⟩:=hj
  have heq:y=z:=Complex.equivRealProdCLM.injective hyz
  exact Set.disjoint_left.mp (hTH i j) (frontier_subset_closure hz)
   (heq ▸ subset_closure hy)
 ·intro l i hi x hx y hy
  rw [qP] at hx hy
  obtain ⟨z,hz,rfl⟩:=hx
  obtain ⟨w,hw,rfl⟩:=hy
  exact hbound l i hi z hz w hw
end J
end al
section J
open al
open scoped ContDiff
lemma zg {O:Set (ℝ × ℝ)} (hO:IsOpen O) {F:(ℝ × ℝ)->ℝ} (hF:ContDiffOn ℝ ∞ F O) {x:ℝ × ℝ} (hx:x∈O) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 a7 (fun y=>(F y:UnitAddCircle)) x=cK F x:=by
 intro cK gu iH k0 bL a7
 exact (at6 hO
  ((AddCircle.continuous_mk' (1:ℝ)).comp_continuousOn hF.continuousOn) hF
  (fun _ _=>rfl) hx).self_of_nhds
end J
lemma bgz {I:Type} [Fintype I] (a b:I->ℝ) :
  Real.sqrt (∑ i,(a i+b i) ^ 2) ≤
   Real.sqrt (∑ i,a i ^ 2)+Real.sqrt (∑ i,b i ^ 2):=by
 apply Real.sqrt_le_iff.mpr
 refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
 have ha:=Real.sq_sqrt (Finset.sum_nonneg (fun i (_:i∈Finset.univ)=> sq_nonneg (a i)))
 have hb:=Real.sq_sqrt (Finset.sum_nonneg (fun i (_:i∈Finset.univ)=> sq_nonneg (b i)))
 have hab:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
 have hsum:(∑ i,(a i+b i) ^ 2) =
   (∑ i,a i ^ 2)+2*(∑ i,a i*b i) + ∑ i,b i ^ 2:=by
  simp_rw [add_sq]
  simp only [Finset.sum_add_distrib]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
 rw [hsum]
 nlinarith
lemma apt {I:Type} [Fintype I]
  (a b:I->ℝ) (ha: ∀ i,0≤a i) (hb: ∀ i,0≤b i) :
  Real.sqrt (∑ i,a i ^ 2)≤Real.sqrt (∑ i,b i ^ 2) +
   Real.sqrt (∑ i,max (a i - b i) 0 ^ 2):=by
 calc
  _≤Real.sqrt (∑ i,(b i+max (a i - b i) 0) ^ 2):=by
   apply Real.sqrt_le_sqrt
   apply Finset.sum_le_sum
   intro i _
   apply (sq_le_sq₀ (ha i) (add_nonneg (hb i) (le_max_right _ _))).mpr
   linarith [le_max_left (a i - b i) 0]
  _≤_:=bgz b (fun i=> max (a i - b i) 0)
lemma Zi {I:Type} [Fintype I]
  (a b:I->ℝ) {B ε:ℝ} (ha: ∀ i,0≤a i) (hb: ∀ i,0≤b i)
  (bO:Real.sqrt (∑ i,b i ^ 2)≤B)
  (nP:Real.sqrt (∑ i,max (a i - b i) 0 ^ 2)≤ε) :
  Real.sqrt (∑ i,a i ^ 2)≤B+ε:=
 (apt a b ha hb).trans (add_le_add bO nP)
lemma FB {I S:Type} [Fintype I]
  (label:I->S) (hinj:Injective label) (b:S->ℝ)
  (hb:Summable (fun s=>b s ^ 2)) :
  Real.sqrt (∑ i,b (label i) ^ 2)≤Real.sqrt (∑' s,b s ^ 2):=by
 classical
 apply Real.sqrt_le_sqrt
 have heq:(∑ s∈Finset.univ.image label,b s ^ 2) = ∑ i,b (label i) ^ 2:=
  Finset.sum_image (fun i _ j _ hij=>hinj hij)
 rw [← heq]
 exact hb.sum_le_tsum _ (fun s _=> sq_nonneg (b s))
namespace al
section J
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma az4 {I:Type} [Fintype I] {n:ℕ} (D:I->Set (ℝ × ℝ)) (hD: ∀ i,IsOpen (D i)) (av:Pairwise (Disjoint on fun i=>closure (D i))) (pX: ∀ i,IsCompact (frontier (D i))) (pd: ∀ i,IsConnected (frontier (D i))) (O:I->Set (ℝ × ℝ)) (hO: ∀ i,IsOpen (O i)) (hDO: ∀ i,frontier (D i)⊆O i) (u:I->Fin n->(ℝ × ℝ)->ℝ) (hu: ∀ i l,ContDiffOn ℝ ∞ (u i l) (O i)) (active:I->Fin n) {h:ℝ} (hh:0<h) (θ:Fin n->ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 let lh {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->ℝ):Prop:=
  (∀ l,ContDiffOn ℝ ∞ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (cK (F l) x) (cK (F m) x)=0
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 let lj {I:Type} {n:ℕ}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ))
   (v F:Fin n->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) (Ω∩interior (M l))) ∧
   qu D ∅ v F
 ∀ (cv: ∀ i l,l≠active i →
   Disjoint (u i l '' frontier (D i)) (lC h (θ l))) (v:ℝ->Fin n->(ℝ × ℝ)->UnitAddCircle) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ)) (hv: ∀ δ,0<δ->δ<h/4 -> ∀ l,
   bZ (v δ l) ((Ω∩interior (M l)) \ ⋃ i,D i)) (ed: ∀ δ i l x,x∈O i →
   (b9 h δ (θ l) (u i l x):UnitAddCircle)=v δ l x) {J:Type} [Fintype J] (ι:J->Fin n) (hι:Injective ι) (w:ℝ->J->(ℝ × ℝ)->ℝ) (hw: ∀ δ,0<δ->δ<h/4 -> ∀ j x,x∈Ω →
   (∀ i,x∉D i)->ContDiffAt ℝ ∞ (w δ j) x) (aUq: ∀ δ i j,EqOn (w δ j)
   (fun x=>b9 h δ (θ (ι j)) (u i (ι j) x)) (O i)) (aUG: ∀ δ j x,(w δ j x:UnitAddCircle)=v δ (ι j) x),∀ᶠ δ:ℝ in 𝓝[>] 0,∃ F:Fin n->(ℝ × ℝ)->UnitAddCircle,
   lj D Ω M (v δ) F ∧
   ∃ W:J->(ℝ × ℝ)->ℝ,lh D Ω (w δ) W ∧
    ∀ j x,(W j x:UnitAddCircle)=F (ι j) x:=by
 intro kg b9 cG cK lC lh bZ gu iH k0 bL a7 qu lj cv v Ω M hv ed J _ ι hι w hw aUq aUG
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 classical
 have cd:=az5 D pX pd
  O hO hDO u hu active hh θ cv
 have bh: ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ∧δ<h/4:=
  (show ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
   ((eventually_lt_nhds (by positivity:(0:ℝ)<h/4)).filter_mono nhdsWithin_le_nhds)
 filter_upwards [cd,bh] with δ hδ wd
 obtain ⟨g,hg,m9,hzero⟩:=hδ
 have eC:Pairwise (Disjoint on D):=fun i j hij =>
  (av hij).mono subset_closure subset_closure
 have bd (i:I): ∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,
   (g i l x:UnitAddCircle)=v δ l x:=by
  filter_upwards [m9 i,(hO i).mem_nhdsSet.mpr (hDO i)] with x hx hxO l
  exact (congrArg ((↑):ℝ->UnitAddCircle) (hx l)).trans (ed δ i l x hxO)
 have af1 (i:I) (x:ℝ × ℝ) (hx:x∈frontier (D i)) (l:Fin n) :
   (fun y=>(g i l y:UnitAddCircle))=ᶠ[𝓝 x] v δ l:=
  ((bd i).filter_mono (nhds_le_nhdsSet hx)).mono (fun _ hy=>hy l)
 let F:Fin n->(ℝ × ℝ)->UnitAddCircle:=fun l =>
  lY D (fun i x=>(g i l x:UnitAddCircle)) (v δ l)
 have hF:lj D Ω M (v δ) F:=by
  refine ⟨?_,?_,?_,?_,?_⟩
  ·intro l
   exact bfu D hD eC (v δ l) (hv δ wd.1 wd.2 l)
    (fun i=>g i l) (fun i=>hg i l) (fun i x hx=>af1 i x hx.2 l)
  ·intro l x hx
   exact False.elim hx
  ·intro l x hx
   exact IP D (fun i x=>(g i l x:UnitAddCircle)) (v δ l) hx
  ·intro i
   apply eventually_nhdsSet_iff_forall.mpr
   intro x hx
   have lS: ∀ j,x∉D j:=by
    intro j hxj
    by_cases hji:j=i
    ·subst j
     rw [(hD i).frontier_eq] at hx
     exact hx.2 hxj
    ·exact Set.disjoint_left.mp (av hji) (subset_closure hxj) (frontier_subset_closure hx)
   apply eventually_all.mpr
   intro l
   exact NW D (fun i x=>(g i l x:UnitAddCircle))
    (v δ l) hD lS (fun j hj=>af1 j x hj l)
  ·intro i l m hlm x hx
   exact auk D hD eC (v δ) g hg
    (fun i l m hlm x _=>hzero i l m hlm x) hx l m hlm
 let W:J->(ℝ × ℝ)->ℝ:=fun j =>
  lY D (fun i=>g i (ι j)) (w δ j)
 have aht (i:I) (x:ℝ × ℝ) (hx:x∈frontier (D i)) (j:J) :
   g i (ι j)=ᶠ[𝓝 x] w δ j:=by
  have he: ∀ᶠ y in 𝓝ˢ (frontier (D i)),g i (ι j) y=w δ j y:=by
   filter_upwards [m9 i,(hO i).mem_nhdsSet.mpr (hDO i)] with y hy hyO
   exact (hy (ι j)).trans (aUq δ i j hyO).symm
  exact he.filter_mono (nhds_le_nhdsSet hx)
 refine ⟨F,hF,W,⟨?_,?_,?_,?_⟩,?_⟩
 ·intro j
  exact awB D (fun i=>g i (ι j)) (w δ j) hD eC
   (hw δ wd.1 wd.2 j)
   (fun i _ _=>(hg i (ι j)).contDiffAt)
   (fun i x hx=>aht i x hx.2 j)
 ·intro j x hx
  exact IP D (fun i=>g i (ι j)) (w δ j) hx
 ·intro i
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have lS: ∀ k,x∉D k:=by
   intro k hxk
   by_cases hki:k=i
   ·subst k
    rw [(hD i).frontier_eq] at hx
    exact hx.2 hxk
   ·exact Set.disjoint_left.mp (av hki) (subset_closure hxk) (frontier_subset_closure hx)
  change ∀ᶠ y in 𝓝 x,∀ j,W j y=w δ j y
  apply eventually_all.mpr
  intro j
  exact NW D (fun k=>g k (ι j)) (w δ j) hD lS
   (fun k hk=>aht k x hk j)
 ·intro i j k hjk x hx
  exact a7D D (fun i j=>g i (ι j)) (w δ) hD eC
   (fun i j k hjk x _=>hzero i (ι j) (ι k) (fun h=>hjk (hι h)) x) hx j k hjk
 ·intro j x
  by_cases hm: ∃ i,x∈D i
  ·obtain ⟨i,hi⟩:=hm
   change ((lY D (fun i=>g i (ι j)) (w δ j) x:ℝ):UnitAddCircle) =
    lY D (fun i x=>(g i (ι j) x:UnitAddCircle)) (v δ (ι j)) x
   exact (congrArg ((↑):ℝ->UnitAddCircle)
    (XQ D (fun i=>g i (ι j)) (w δ j) eC hi)).trans
    (XQ D (fun i x=>(g i (ι j) x:UnitAddCircle))
     (v δ (ι j)) eC hi).symm
  ·change ((lY D (fun i=>g i (ι j)) (w δ j) x:ℝ):UnitAddCircle) =
    lY D (fun i x=>(g i (ι j) x:UnitAddCircle)) (v δ (ι j)) x
   exact (congrArg ((↑):ℝ->UnitAddCircle)
    (IP D (fun i=>g i (ι j)) (w δ j) (not_exists.mp hm))).trans
    ((aUG δ j x).trans
     (IP D (fun i x=>(g i (ι j) x:UnitAddCircle))
      (v δ (ι j)) (not_exists.mp hm)).symm)
end J
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma az7 {I:Type} [Fintype I] {n:ℕ} (D:I->Set (ℝ × ℝ)) (hD: ∀ i,IsOpen (D i)) (av:Pairwise (Disjoint on fun i=>closure (D i))) (pX: ∀ i,IsCompact (frontier (D i))) (pd: ∀ i,IsConnected (frontier (D i))) {G:Set (ℝ × ℝ)} (hG:IsOpen G) (M:Fin n->Set (ℝ × ℝ)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 let lh {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->ℝ):Prop:=
  (∀ l,ContDiffOn ℝ ∞ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (cK (F l) x) (cK (F m) x)=0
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 let lj {I:Type} {n:ℕ}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ)) (M:Fin n->Set (ℝ × ℝ))
   (v F:Fin n->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) (Ω∩interior (M l))) ∧
   qu D ∅ v F
 ∀ (hf: ∀ l,bZ (f l) (G∩interior (M l))) (χ:(ℝ × ℝ)->ℝ) (hχ:ContDiff ℝ ∞ χ) (O:I->Set (ℝ × ℝ)) (hO: ∀ i,IsOpen (O i)) (hDO: ∀ i,frontier (D i)⊆O i) (jP: ∀ i x,x∈O i->χ x=1) (u:I->Fin n->(ℝ × ℝ)->ℝ) (hu: ∀ i l,ContDiffOn ℝ ∞ (u i l) (O i)) (bd: ∀ i l x,x∈O i->(u i l x:UnitAddCircle)=f l x) (N:ℕ) (active:I->Fin n) (θ:Fin n->ℝ) (cv: ∀ i l,l≠active i →
   Disjoint (u i l '' frontier (D i)) (lC (aY N) (θ l))) {J:Type} [Fintype J] (ι:J->Fin n) (hι:Injective ι) (r:J->(ℝ × ℝ)->ℝ) (hr: ∀ j,ContDiffOn ℝ ∞ (r j) G) (ov: ∀ j x,(r j x:UnitAddCircle)=f (ι j) x) (gd: ∀ i j,EqOn (u i (ι j)) (r j) (O i)),∀ᶠ δ:ℝ in 𝓝[>] 0,∃ F:Fin n->(ℝ × ℝ)->UnitAddCircle,
   lj D (G ∪ ⋃ i,D i) M
    (fun l=>pR (f l) χ (b9 (aY N) δ (θ l))) F ∧
   ∃ W:J->(ℝ × ℝ)->ℝ,
    lh D (G ∪ ⋃ i,D i)
     (fun j=>kH (r j) χ
      (b9 (aY N) δ (θ (ι j)))) W ∧
    ∀ j x,(W j x:UnitAddCircle)=F (ι j) x:=by
 intro kH kg b9 cG cK aY lC lh bZ gu iH k0 bL a7 pR qu lj hf χ hχ O hO hDO jP u hu bd N active θ cv J _ ι hι r hr ov gd
 have KJ: ∀ {X:Type} {u χ:X->ℝ} {P:ℝ->ℝ} {x:X} (hχ:χ x=1),kH u χ P x=P (u x):=@KJ
 have xk: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ),ContDiff ℝ ∞ (b9 h δ θ):=@xk
 have Ei: ∀ {N:ℕ} (hN:0<N) (δ θ x:ℝ),b9 (1/(N:ℝ)) δ θ (x+1)=b9 (1/(N:ℝ)) δ θ x+1:=@Ei
 have ir: ∀ (N:ℕ),0<aY N:=@ir
 have BU: ∀ {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) {P:ℝ->ℝ} (hP: ∀ r,P (r+1)=P r+1) {u:X->ℝ} {x:X} (hu:(u x:UnitAddCircle)=f x),pR f χ P x=(kH u χ P x:UnitAddCircle):=@BU
 have bfv: ∀ {f:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} (hf:bZ f U) (χ:(ℝ × ℝ)->ℝ) (hχ:ContDiff ℝ ∞ χ) (N:ℕ) {δ:ℝ} (hδ:0<δ) (c5:δ<aY N/4) (θ:ℝ),bZ (pR f χ (b9 (aY N) δ θ)) U:=@bfv
 refine az4 D hD av pX pd
  O hO hDO u hu active (ir N) θ cv
  (fun δ l=>pR (f l) χ (b9 (aY N) δ (θ l)))
  (G ∪ ⋃ i,D i) M ?_ ?_ ι hι (fun δ j=>kH (r j) χ
   (b9 (aY N) δ (θ (ι j)))) ?_ ?_ ?_
 ·intro δ hδ c5 l z hz a ha
  have hzG:z∈G:=hz.1.1.resolve_right hz.2
  exact bfv (hf l) χ hχ N hδ c5 (θ l) z ⟨hzG,hz.1.2⟩ a ha
 ·intro δ i l x hx
  have hP (r:ℝ):b9 (aY N) δ (θ l) (r+1) =
    b9 (aY N) δ (θ l) r+1:=by
   simpa only [aY,Nat.cast_succ] using
    Ei (Nat.succ_pos N) δ (θ l) r
  have heq:=BU (f l) χ hP (bd i l x hx)
  exact (congrArg ((↑):ℝ->UnitAddCircle)
   (KJ (u:=u i l)
    (P:=b9 (aY N) δ (θ l)) (jP i x hx))).symm.trans heq.symm
 ·intro δ hδ c5 j x hx lS
  have hxG:x∈G:=hx.resolve_right (fun hi=>let ⟨i,hi⟩:=mem_iUnion.mp hi;lS i hi)
  have hrc:=(hr j x hxG).contDiffAt (hG.mem_nhds hxG)
  exact hrc.add (hχ.contDiffAt.mul
   (((xk (ir N) hδ c5 (θ (ι j))).contDiffAt.comp x hrc).sub hrc))
 ·intro δ i j x hx
  rw [KJ (jP i x hx)]
  exact congrArg (b9 (aY N) δ (θ (ι j))) (gd i j hx).symm
 ·intro δ j x
  have hP (t:ℝ):b9 (aY N) δ (θ (ι j)) (t+1) =
    b9 (aY N) δ (θ (ι j)) t+1:=by
   simpa only [aY,Nat.cast_succ] using
    Ei (Nat.succ_pos N) δ (θ (ι j)) t
  exact (BU (f (ι j)) χ hP (ov j x)).symm
end J
section J
open Classical
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma aEU
  {I:Type} {n:ℕ} (L:Fin n->Type)
  (G K:Set (ℝ × ℝ)) (hG:IsOpen G) (hK:IsClosed K)
  (M:Fin n->Set (ℝ × ℝ)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
  (P: ∀ l,L l->Set (ℝ × ℝ)) (v: ∀ l,L l->(ℝ × ℝ)->ℝ)
  (hv: ∀ l a,ContDiffOn ℝ ∞ (v l a) (G∩P l a))
  (bd: ∀ l a x,x∈G∩P l a->(v l a x:UnitAddCircle)=f l x)
  (B Nbh:I->Set (ℝ × ℝ)) (m8: ∀ i,IsOpen (Nbh i))
  (hBN: ∀ i,B i⊆Nbh i)
  (ed: ∀ i l,Disjoint (Nbh i) (M l) ∨ ∃ a,Nbh i⊆interior (M l)∩P l a)
  (χ:(ℝ × ℝ)->ℝ) (hBG: ∀ i,B i⊆G) (hBK: ∀ i,Disjoint (B i) K)
  (xD: ∀ i,B i⊆interior {x | χ x=1})
  {J:Type} (ι:J->Fin n) (hι:Injective ι)
  (r:J->(ℝ × ℝ)->ℝ) (hr: ∀ j,ContDiffOn ℝ ∞ (r j) G)
  (ov: ∀ j x,(r j x:UnitAddCircle)=f (ι j) x) :
  ∃ (O:I->Set (ℝ × ℝ)) (present:I->Fin n->Prop)
   (u:I->Fin n->(ℝ × ℝ)->ℝ),
   (∀ i,IsOpen (O i)∧B i⊆O i∧O i⊆G∧Disjoint (O i) K ∧
    ∀ x∈O i,χ x=1) ∧
   (∀ i l,¬present i l->Disjoint (O i) (M l)) ∧
   (∀ i l,present i l->ContDiffOn ℝ ∞ (u i l) (O i)) ∧
   (∀ i l,present i l -> ∀ x∈O i,(u i l x:UnitAddCircle)=f l x) ∧
   (∀ i l,present i l->O i⊆interior (M l)) ∧
   ∀ i j,u i (ι j)=r j:=by
 obtain ⟨O,present,u,hO,xF,hu,Mh,hOM⟩:=
  aGo L G K hG hK M f P v hv bd
   B Nbh m8 hBN ed χ hBG hBK xD
 let u' (i:I) (l:Fin n):(ℝ × ℝ)->ℝ:=
  if h: ∃ j,ι j=l then r (Classical.choose h) else u i l
 refine ⟨O,present,u',hO,xF,?_,?_,hOM,?_⟩
 ·intro i l hl
  by_cases h: ∃ j,ι j=l
  ·simpa only [u',dif_pos h] using (hr (Classical.choose h)).mono (hO i).2.2.1
  ·simpa only [u',dif_neg h] using hu i l hl
 ·intro i l hl x hx
  by_cases h: ∃ j,ι j=l
  ·simpa only [u',dif_pos h,Classical.choose_spec h] using ov (Classical.choose h) x
  ·simpa only [u',dif_neg h] using Mh i l hl x hx
 ·intro i j
  have h: ∃ j',ι j'=ι j:=⟨j,rfl⟩
  have hj:Classical.choose h=j:=hι (Classical.choose_spec h)
  simp only [u',dif_pos h,hj]
end J
section J
open Classical
open scoped Classical
lemma apC {A L Y:Type} (ι:A->L) (hι:Injective ι) (r:A->Y) (u:L->Y) (j:A) :
 let Et {A L Y:Type} (ι:A->L) (r:A->Y) (u:L->Y) (l:L):Y:=
  if h: ∃ j,ι j=l then r (Classical.choose h) else u l
 Et ι r u (ι j)=r j:=by
 intro Et
 have h: ∃ k,ι k=ι j:=⟨j,rfl⟩
 have he:Classical.choose h=j:=hι (Classical.choose_spec h)
 simp only [Et,dif_pos h,he]
lemma apD {A L Y:Type} (ι:A->L) (r:A->Y) (u:L->Y) {l:L} (hl:l∉Set.range ι) :
 let Et {A L Y:Type} (ι:A->L) (r:A->Y) (u:L->Y) (l:L):Y:=
  if h: ∃ j,ι j=l then r (Classical.choose h) else u l
 Et ι r u l=u l:=by
 intro Et
 simp only [Et,dif_neg (show ¬∃ j,ι j=l from hl)]
end J
end al
lemma ad5 (S:Type) [Countable S] :
  ∃ F:ℕ->Set S,(∀ n,(F n).Finite)∧Monotone F ∧
   ∀ s,∀ᶠ n in atTop,s∈F n:=by
 obtain ⟨e,he⟩:=exists_injective_nat S
 refine ⟨fun n=>{s | e s<n+1},?_,?_,?_⟩
 ·intro n
  exact (Set.finite_lt_nat (n+1)).preimage he.injOn
 ·intro n m hnm s hs
  dsimp only [mem_ofPred_eq] at hs ⊢
  omega
 ·intro s
  filter_upwards [eventually_ge_atTop (e s)] with n hn
  omega
namespace al
set_option maxHeartbeats 480000 in
lemma aEc
  {C:Type} [LinearOrder C] [Countable C] (real:ℕ->C) (hinj:Injective real) :
  ∃ (size:ℕ->ℕ) (label: ∀ n,Fin (size n) ↪o C)
   (jX: ∀ n,Fin (n+1)->Fin (size n)),
   (∀ n,0< size n) ∧
   (∀ n,Injective (jX n)) ∧
   (∀ n j,label n (jX n j)=real j) ∧
   Monotone (fun n=>range (label n)) ∧
   ∀ c,∀ᶠ n in atTop,c∈range (label n):=by
 classical
 obtain ⟨F,hF,dc,ay⟩:=ad5 C
 let L (n:ℕ):Finset C:=(hF n).toFinset∪(Finset.range (n+1)).image real
 let label (n:ℕ):Fin (L n).card ↪o C:=(L n).orderEmbOfFin rfl
 have bw (n:ℕ) (j:Fin (n+1)):real j∈L n:=by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr j.isLt,rfl⟩)
 let jX (n:ℕ) (j:Fin (n+1)):Fin (L n).card:=
  ((L n).orderIsoOfFin rfl).symm ⟨real j,bw n j⟩
 have kO (n:ℕ) (j:Fin (n+1)):label n (jX n j)=real j:=
  congrArg Subtype.val (((L n).orderIsoOfFin rfl).apply_symm_apply ⟨real j,bw n j⟩)
 have eo (n:ℕ):range (label n)=(L n:Set C):=(L n).range_orderEmbOfFin rfl
 refine ⟨fun n=>(L n).card,label,jX,?_,?_,kO,?_,?_⟩
 ·intro n
  exact Finset.card_pos.mpr ⟨real 0,bw n ⟨0,Nat.succ_pos n⟩⟩
 ·intro n i j hij
  apply Fin.ext
  apply hinj
  exact (kO n i).symm.trans ((congrArg (label n) hij).trans (kO n j))
 ·intro n m hnm
  change range (label n)⊆range (label m)
  rw [eo,eo]
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  ·exact Finset.mem_union_left _ ((hF m).mem_toFinset.mpr
    (dc hnm ((hF n).mem_toFinset.mp hc)))
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hc
   exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨j,Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hnm 1)),rfl⟩)
 ·intro c
  filter_upwards [ay c] with n hn
  rw [eo]
  exact Finset.mem_union_left _ ((hF n).mem_toFinset.mpr hn)
section J
open Matrix al
open scoped ContDiff
lemma aYI {s:Set (ℝ × ℝ)} (hs:MeasurableSet s) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivWithinAt f (A x) s x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (v:(ℝ × ℝ)->Fin 2->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (hPD: ∀ x∈s,(g (f x)).PosDef) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 IntegrableOn (fun y=>gF (v y) (g y)) (f '' s) ↔
   IntegrableOn (fun x=>gF ((mi (A x))ᵀ*ᵥ v (f x))
    (c x • ((mi (A x))ᵀ*g (f x)*mi (A x)))) s:=by
 intro gF mi
 have Fg: ∀ (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),(mi A).det=A.det:=@Fg
 rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf hinj]
 apply integrableOn_congr_fun _ hs
 intro x hx
 simp only [smul_eq_mul]
 have hB:(mi (A x)).det≠0:=by
  simpa only [Fg] using iA x hx
 simpa only [Fg] using
  (QG (v (f x)) (hPD x hx) hB (hc x hx)).symm
set_option maxHeartbeats 480000 in
lemma aYG {s U:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hU:IsOpen U) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivAt f (A x) x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (bn:MapsTo f s U) (u:(ℝ × ℝ)->UnitAddCircle) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hu:bZ u U) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x) (hg: ∀ x∈s,g x=c x • ((mi (A x))ᵀ*mi (A x))),IntegrableOn (cq (a7 u) (fun _=>1)) (f '' s) ↔
   IntegrableOn (cq (a7 (u∘f)) g) s:=by
 intro gF bZ gu iH k0 bL a7 mi cq hu g c hc hg
 have abe: ∀ {u:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (hu:bZ u U) {f:(ℝ × ℝ)->(ℝ × ℝ)} {x:ℝ × ℝ} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),![(a7 (u∘f) x).1,(a7 (u∘f) x).2]=(mi (fderiv ℝ f x))ᵀ*ᵥ ![(a7 u (f x)).1,(a7 u (f x)).2]:=@abe
 have aYI: ∀ {s:Set (ℝ × ℝ)} (hs:MeasurableSet s) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivWithinAt f (A x) s x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (v:(ℝ × ℝ)->Fin 2->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (hPD: ∀ x∈s,(g (f x)).PosDef) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x),IntegrableOn (fun y=>gF (v y) (g y)) (f '' s) ↔ IntegrableOn (fun x=>gF ((mi (A x))ᵀ*ᵥ v (f x)) (c x • ((mi (A x))ᵀ*g (f x)*mi (A x)))) s:=@aYI
 have heq:=aYI hs f A
  (fun x hx=>(hf x hx).hasFDerivWithinAt) hinj iA
  (fun y => ![(a7 u y).1,(a7 u y).2]) (fun _=>1)
  (fun _ _=>Matrix.PosDef.one) c hc
 refine heq.trans (integrableOn_congr_fun ?_ hs)
 intro x hx
 have Hh:=abe hU hu (hf x hx).differentiableAt (bn hx)
 rw [(hf x hx).fderiv] at Hh
 simp only [mul_one]
 rw [← hg x hx,← Hh]
end J
end al
section J
open Matrix al
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma ai1 {s W:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hW:IsOpen W) {U:Set Sphere} {f:Sphere->Sphere} (hinj:InjOn f U) (hsU: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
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
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 ∀ (hf: ∀ p∈U,fO g f p) (hg: ∀ x∈s,(g x).PosDef) (aH: ∀ x∈s,f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty) (bn:MapsTo (bo f) s W) (u F:(ℝ × ℝ)->UnitAddCircle) (hu:bZ u W) (sV: ∀ x∈s,(u∘bo f)=ᶠ[𝓝 x] F),IntegrableOn (cq (a7 u) (fun _=>1)) (bo f '' s) ↔
   IntegrableOn (cq (a7 F) g) s:=by
 intro gF c3 lD fO bZ gu iH k0 bL a7 cq bo hf hg aH bn u F hu sV
 have tW: ∀ {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g),a7 f x=a7 g x:=@tW
 have Ze: ∀ {f:Sphere->Sphere} {U:Set Sphere} (hf:InjOn f U) {s:Set (ℝ × ℝ)} (hs: ∀ x∈s,((Complex.equivRealProdCLM.symm x:ℂ):Sphere)∈U) (aH: ∀ x∈s,f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),InjOn (bo f) s:=@Ze
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 have alH: ∀ {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {x:ℝ × ℝ} (hf:fO g f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)) (hg:(g x).PosDef) (aH:f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)≠OnePoint.infty),DifferentiableAt ℝ (bo f) x∧0<(fderiv ℝ (bo f) x).det ∧ ∃ c:ℝ,0<c∧g x=c • ((mi (fderiv ℝ (bo f) x))ᵀ*mi (fderiv ℝ (bo f) x)):=@alH
 have aYG: ∀ {s U:Set (ℝ × ℝ)} (hs:MeasurableSet s) (hU:IsOpen U) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivAt f (A x) x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (bn:MapsTo f s U) (u:(ℝ × ℝ)->UnitAddCircle) (hu:bZ u U) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x) (hg: ∀ x∈s,g x=c x • ((mi (A x))ᵀ*mi (A x))),IntegrableOn (cq (a7 u) (fun _=>1)) (f '' s) ↔ IntegrableOn (cq (a7 (u∘f)) g) s:=@aYG
 classical
 have kL (x:ℝ × ℝ) (hx:x∈s):=
  alH (hf _ (hsU x hx)) (hg x hx) (aH x hx)
 let c (x:ℝ × ℝ):ℝ:=if hx:x∈s then (kL x hx).2.2.choose else 1
 have heq:=aYG hs hW (bo f)
  (fun x=>fderiv ℝ (bo f) x)
  (fun x hx=>(kL x hx).1.hasFDerivAt)
  (Ze hinj hsU aH)
  (fun x hx=>(kL x hx).2.1.ne') bn u hu g c
  (fun x hx=>by simpa only [c,dif_pos hx] using (kL x hx).2.2.choose_spec.1)
  (fun x hx=>by simpa only [c,dif_pos hx] using (kL x hx).2.2.choose_spec.2)
 refine heq.trans (integrableOn_congr_fun ?_ hs)
 intro x hx
 simp only [cq,tW (sV x hx)]
end J
set_option maxHeartbeats 480000 in
lemma aAw
  {f d:ℝ->ℝ} {a b:ℝ} (hab:a<b)
  (hd: ∀ x∈Ioo a b,HasDerivAt f (d x) x)
  (hi:IntervalIntegrable d volume a b) :
  ∃ g:ℝ->ℝ,AbsolutelyContinuousOnInterval g a b∧EqOn g f (Ioo a b) ∧
   Tendsto f (𝓝[Ioo a b] a) (𝓝 (g a)) ∧
   Tendsto f (𝓝[Ioo a b] b) (𝓝 (g b)):=by
 let c:=(a+b)/2
 have hc:c∈Ioo a b:=by dsimp [c];constructor <;> linarith
 have hcu:c∈uIcc a b:=by rw [uIcc_of_le hab.le];exact Ioo_subset_Icc_self hc
 let g:ℝ->ℝ:=fun x=>f c + ∫ t in c..x,d t
 have hg:AbsolutelyContinuousOnInterval g a b:=by
  have hconst:AbsolutelyContinuousOnInterval (fun _:ℝ=>f c) a b:=
   (LipschitzWith.const (f c)).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral hcu)
 have heq:EqOn g f (Ioo a b):=by
  intro x hx
  have hcx:uIcc c x⊆Ioo a b:=by
   intro y hy
   rcases le_total c x with h | h
   ·rw [uIcc_of_le h] at hy
    exact ⟨hc.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
   ·rw [uIcc_of_ge h] at hy
    exact ⟨hx.1.trans_le hy.1,hy.2.trans_lt hc.2⟩
  have hint:IntervalIntegrable d volume c x:=
   hi.mono_set (uIcc_subset_uIcc hcu (by rw [uIcc_of_le hab.le];exact Ioo_subset_Icc_self hx))
  have aJ6:=intervalIntegral.integral_eq_sub_of_hasDerivAt
   (fun y hy=>hd y (hcx hy)) hint
  dsimp only [g]
  rw [aJ6]
  ring
 have hgc:ContinuousOn g (Icc a b):=by
  simpa only [uIcc_of_le hab.le] using hg.continuousOn
 refine ⟨g,hg,heq,?_,?_⟩
 ·apply ((hgc a ⟨le_rfl,hab.le⟩).mono
   Ioo_subset_Icc_self).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact heq hx
 ·apply ((hgc b ⟨hab.le,le_rfl⟩).mono
   Ioo_subset_Icc_self).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact heq hx
lemma a13
  (n:ℕ) (a b:Fin (n+1)->ℝ) (f:ℝ->ℝ) (d ρ:ℝ->ℝ)
  (A:Fin n->ℝ) (hab: ∀ i,a i<b i)
  (hd: ∀ i x,x∈Ioo (a i) (b i)->HasDerivAt f (d x) x)
  (hi: ∀ i,IntervalIntegrable d volume (a i) (b i))
  (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x)
  (ea: ∀ i x,x∈Ioo (a i) (b i) -> |d x| ≤ ρ x)
  (av:Pairwise (Disjoint on fun i=>Ioo (a i) (b i)))
  (hzero:Tendsto f (𝓝[Ioo (a 0) (b 0)] (a 0)) (𝓝 0))
  (bK:Tendsto f (𝓝[Ioo (a (Fin.last n)) (b (Fin.last n))]
   (b (Fin.last n))) (𝓝 1))
  (xN: ∀ (i:Fin n) u v,
   Tendsto f (𝓝[Ioo (a i.castSucc) (b i.castSucc)] (b i.castSucc)) (𝓝 u) →
   Tendsto f (𝓝[Ioo (a i.succ) (b i.succ)] (a i.succ)) (𝓝 v) -> |v - u| ≤ A i) :
  1≤(∫ x,ρ x) + ∑ i,A i:=by
 choose g hg heq cr cS using fun i =>
  aAw (hab i) (hd i) (hi i)
 have aPn (i:Fin (n+1)) (x:ℝ) (hx:x∈Ioo (a i) (b i)) :
   deriv (g i) x=d x:=by
  have oo:g i=ᶠ[𝓝 x] f:=by
   filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
   exact heq i hz
  exact ((hd i x hx).congr_of_eventuallyEq oo).deriv
 have fh:g 0 (a 0)=0:=by
  have:NeBot (𝓝[Ioo (a 0) (b 0)] (a 0)):=
   mem_closure_iff_nhdsWithin_neBot.mp (by simpa [closure_Ioo (hab 0).ne] using (hab 0).le)
  exact tendsto_nhds_unique (cr 0) hzero
 have hlast:g (Fin.last n) (b (Fin.last n))=1:=by
  have:NeBot (𝓝[Ioo (a (Fin.last n)) (b (Fin.last n))] (b (Fin.last n))):=
   mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (hab (Fin.last n)).ne]
    exact right_mem_Icc.mpr (hab (Fin.last n)).le)
  exact tendsto_nhds_unique (cS (Fin.last n)) bK
 have vJ:=a12 n a b g A (fun i=>(hab i).le)
  hg fh hlast (fun i=>xN i _ _ (cS i.castSucc) (cr i.succ))
 have hbound (i:Fin (n+1)) :
   (∫ x in a i..b i,|deriv (g i) x|) ≤ ∫ x in Ioo (a i) (b i),ρ x:=by
  rw [intervalIntegral.integral_of_le (hab i).le,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on ?_ hρ.integrableOn measurableSet_Ioo ?_
  ·exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab i).le).mp
    (hg i).intervalIntegrable_deriv.abs
  ·intro x hx
   rw [aPn i x hx]
   exact ea i x hx
 have hsum:(∑ i,∫ x in a i..b i,|deriv (g i) x|) ≤ ∫ x,ρ x:=by
  calc
   _ ≤ ∑ i,∫ x in Ioo (a i) (b i),ρ x:=Finset.sum_le_sum (fun i _=>hbound i)
   _ = ∫ x in ⋃ i,Ioo (a i) (b i),ρ x:=
    (integral_iUnion_fintype (fun _=> measurableSet_Ioo) av
     (fun _=>hρ.integrableOn)).symm
   _≤_:=setIntegral_le_integral hρ (Eventually.of_forall a0)
 exact vJ.trans (add_le_add hsum le_rfl)
lemma aIP {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 (mC a b H 0).1=a:=by
 intro mC
 simp [mC]
lemma Ru {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 (mC a b H (Fin.last n)).2=b:=by
 intro mC
 simp [mC]
lemma FK {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n) :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 (mC a b H i.succ).1=(H i).2:=by
 intro mC
 simp [mC]
lemma FJ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n) :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 (mC a b H i.castSucc).2=(H i).1:=by
 intro mC
 simp [mC]
lemma aIO {n:ℕ} {a b:ℝ} (hab:a<b) (H:Fin n->ℝ × ℝ) (ds: ∀ i,a<(H i).1∧(H i).1≤(H i).2∧(H i).2<b) (aK: ∀ i j,i<j->(H i).2<(H j).1) (i:Fin (n+1)) :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 (mC a b H i).1<(mC a b H i).2:=by
 intro mC
 have Ru: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ),(mC a b H (Fin.last n)).2=b:=@Ru
 have FK: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.succ).1=(H i).2:=@FK
 have FJ: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.castSucc).2=(H i).1:=@FJ
 cases n with
 | zero=>fin_cases i;simpa [mC,Fin.snoc] using hab
 | succ n =>
  refine Fin.cases ?_ (fun j => ?_) i
  ·change a<Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b (0:Fin (n+2))
   simpa only [← Fin.castSucc_zero,Fin.snoc_castSucc] using (ds 0).1
  ·refine Fin.lastCases ?_ (fun j => ?_) j
   ·rw [FK,Fin.succ_last,Ru]
    exact (ds (Fin.last n)).2.2
   ·rw [FK,← Fin.castSucc_succ,FJ]
    exact aK j.castSucc j.succ (by simp)
lemma aIM {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (fh:Monotone (fun i=>(H i).1)) (hlast:Monotone (fun i=>(H i).2)) (i:Fin (n+1)) {x:ℝ} :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 ∀ (hx:x∈Ioo
   (mC a b H i).1 (mC a b H i).2),∀ j,x∉Icc (H j).1 (H j).2:=by
 intro mC hx
 have FK: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.succ).1=(H i).2:=@FK
 have FJ: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.castSucc).2=(H i).1:=@FJ
 intro j hj
 by_cases hji:j.val< i.val
 ·obtain ⟨k,rfl⟩:=Fin.eq_succ_of_ne_zero (show i≠0 by intro he;simp [he] at hji)
  rw [FK] at hx
  have hjk:j≤k:=by
   simpa only [Fin.le_iff_val_le_val] using Nat.le_of_lt_succ hji
  exact (not_lt_of_ge (hj.2.trans (hlast hjk))) hx.1
 ·obtain ⟨k,rfl⟩:=Fin.eq_castSucc_of_ne_last
   (show i≠Fin.last n by intro he;subst i;exact hji j.isLt)
  rw [FJ] at hx
  have hkj:k≤j:=by
   exact Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hji)
  exact (not_lt_of_ge ((fh hkj).trans hj.1)) hx.2
lemma aIN {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (hvalid: ∀ i,(H i).1≤(H i).2) (fh:Monotone (fun i=>(H i).1)) :
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 Pairwise (Disjoint on fun i=>Ioo
   (mC a b H i).1 (mC a b H i).2):=by
 intro mC
 have FK: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.succ).1=(H i).2:=@FK
 have FJ: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.castSucc).2=(H i).1:=@FJ
 intro i j hij
 wlog hlt:i<j generalizing i j
 ·exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
 obtain ⟨k,rfl⟩:=Fin.eq_castSucc_of_ne_last
  (show i≠Fin.last n by
   intro he
   subst i
   exact (not_lt_of_ge (Fin.le_last j)) hlt)
 obtain ⟨l,rfl⟩:=Fin.eq_succ_of_ne_zero
  (show j≠0 by intro he;simp [he] at hlt)
 have hkl:k≤l:=by
  exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
 apply disjoint_left.mpr
 intro x hx hy
 dsimp only at hx hy
 rw [FJ] at hx
 rw [FK] at hy
 exact (not_lt_of_ge (((fh hkl).trans (hvalid l)).trans hy.1.le)) hx.2
lemma aZI {z w:ℝ × ℝ}
  (hw:w.1≤w.2)
  (fh:z.1≤w.1) (av:Disjoint (Icc z.1 z.2) (Icc w.1 w.2)) :
  z.2<w.1:=by
 by_contra h
 exact (disjoint_left.mp av ⟨fh,le_of_not_gt h⟩ ⟨le_rfl,hw⟩)
lemma bf1 (F:Finset (ℝ × ℝ))
  (hvalid: ∀ z∈F,z.1≤z.2)
  (av:(↑F:Set (ℝ × ℝ)).PairwiseDisjoint (fun z=>Icc z.1 z.2)) :
  ∀ i j:Fin F.card,i<j →
   (F.orderEmbOfFin (α:=ℝ ×ₗ ℝ) rfl i).2 <
    (F.orderEmbOfFin (α:=ℝ ×ₗ ℝ) rfl j).1:=by
 intro i j hij
 let H:=F.orderEmbOfFin (α:=ℝ ×ₗ ℝ) rfl
 have hi:=F.orderEmbOfFin_mem (α:=ℝ ×ₗ ℝ) rfl i
 have hj:=F.orderEmbOfFin_mem (α:=ℝ ×ₗ ℝ) rfl j
 exact aZI (hvalid _ hj)
  (Prod.Lex.le_iff'.mp (H.monotone hij.le)).1
  (av hi hj (H.injective.ne hij.ne))
set_option maxHeartbeats 480000 in
lemma a15 {n:ℕ} {a b:ℝ} (hab:a<b) (H:Fin n->ℝ × ℝ) (ds: ∀ i,a<(H i).1∧(H i).1≤(H i).2∧(H i).2<b) (aK: ∀ i j,i<j->(H i).2<(H j).1) {f d ρ:ℝ->ℝ} (A:Fin n->ℝ) (hd: ∀ x∈Icc a b∩(⋃ i,Icc (H i).1 (H i).2)ᶜ,HasDerivAt f (d x) x) (hcd:ContinuousOn d (Icc a b∩(⋃ i,Icc (H i).1 (H i).2)ᶜ)) (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x) (ea: ∀ x∈Icc a b∩(⋃ i,Icc (H i).1 (H i).2)ᶜ,|d x| ≤ ρ x) (ha:ContinuousAt f a) (hb:ContinuousAt f b) (hzero:f a=0) (bK:f b=1) (xN: ∀ i u v,
   MapClusterPt u (𝓝[Icc a b∩(⋃ j,Icc (H j).1 (H j).2)ᶜ] (H i).1) f →
   MapClusterPt v (𝓝[Icc a b∩(⋃ j,Icc (H j).1 (H j).2)ᶜ] (H i).2) f -> |v - u| ≤ A i) :
 1≤(∫ x,ρ x) + ∑ i,A i:=by
 let mC {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ)
   (i:Fin (n+1)):ℝ × ℝ:=
  (Fin.cons (α:=fun _=>ℝ) a (fun j=>(H j).2) i,Fin.snoc (α:=fun _=>ℝ) (fun j=>(H j).1) b i)
 let gap:=mC a b H
 let D:=Icc a b∩(⋃ i,Icc (H i).1 (H i).2)ᶜ
 have aIP: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ),(mC a b H 0).1=a:=@aIP
 have Ru: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ),(mC a b H (Fin.last n)).2=b:=@Ru
 have FK: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.succ).1=(H i).2:=@FK
 have FJ: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (i:Fin n),(mC a b H i.castSucc).2=(H i).1:=@FJ
 have aIO: ∀ {n:ℕ} {a b:ℝ} (hab:a<b) (H:Fin n->ℝ × ℝ) (ds: ∀ i,a<(H i).1∧(H i).1≤(H i).2∧(H i).2<b) (aK: ∀ i j,i<j->(H i).2<(H j).1) (i:Fin (n+1)),(mC a b H i).1<(mC a b H i).2:=@aIO
 have aIM: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (fh:Monotone (fun i=>(H i).1)) (hlast:Monotone (fun i=>(H i).2)) (i:Fin (n+1)) {x:ℝ} (hx:x∈Ioo (mC a b H i).1 (mC a b H i).2),∀ j,x∉Icc (H j).1 (H j).2:=@aIM
 have aIN: ∀ {n:ℕ} (a b:ℝ) (H:Fin n->ℝ × ℝ) (hvalid: ∀ i,(H i).1≤(H i).2) (fh:Monotone (fun i=>(H i).1)),Pairwise (Disjoint on fun i=>Ioo (mC a b H i).1 (mC a b H i).2):=@aIN
 have fh:Monotone (fun i=>(H i).1):=by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  ·rfl
  ·exact (ds i).2.1.trans (aK i j hij).le
 have hlast:Monotone (fun i=>(H i).2):=by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  ·rfl
  ·exact (aK i j hij).le.trans (ds j).2.1
 have mH (i:Fin (n+1)):(gap i).1<(gap i).2:=
  aIO hab H ds aK i
 have aPh (i:Fin (n+1)):Ioo (gap i).1 (gap i).2⊆Icc a b:=by
  have cr:a≤(gap i).1:=by
   change a≤(mC a b H i).1
   refine Fin.cases ?_ (fun j => ?_) i
   ·exact le_rfl
   ·exact (ds j).1.le.trans (ds j).2.1
  have cS:(gap i).2≤b:=by
   change (mC a b H i).2≤b
   refine Fin.lastCases (motive:=fun j:Fin (n+1) =>
    (mC a b H j).2≤b) ?_ (fun j => ?_) i
   ·simp only [Ru,le_refl]
   ·simpa only [FJ] using (ds j).2.1.trans (ds j).2.2.le
  exact fun _ hx=>⟨cr.trans hx.1.le,hx.2.le.trans cS⟩
 have CP (i:Fin (n+1)):Ioo (gap i).1 (gap i).2⊆D:=by
  intro x hx
  refine ⟨aPh i hx,?_⟩
  exact fun h=>by
   obtain ⟨j,hj⟩:=mem_iUnion.mp h
   exact aIM a b H fh hlast i hx j hj
 have hgi (i:Fin (n+1)):IntervalIntegrable d volume (gap i).1 (gap i).2:=by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (mH i).le).mpr
  apply hρ.integrableOn.mono' ((hcd.mono (CP i)).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs] using ea x (CP i hx)
 apply a13 n (fun i=>(gap i).1) (fun i=>(gap i).2)
  f d ρ A mH (fun i x hx=>hd x (CP i hx)) hgi hρ a0
  (fun i x hx=>ea x (CP i hx))
  (aIN a b H (fun i=>(ds i).2.1) fh)
 ·simpa only [gap,aIP,← hzero] using
   ha.mono_left nhdsWithin_le_nhds
 ·simpa only [gap,Ru,← bK] using
   hb.mono_left nhdsWithin_le_nhds
 ·intro i u v hu hv
  have bko:NeBot (𝓝[Ioo (gap i.castSucc).1 (gap i.castSucc).2] (gap i.castSucc).2):=
   mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (mH i.castSucc).ne]
    exact right_mem_Icc.mpr (mH i.castSucc).le)
  have bkq:NeBot (𝓝[Ioo (gap i.succ).1 (gap i.succ).2] (gap i.succ).1):=
   mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (mH i.succ).ne]
    exact left_mem_Icc.mpr (mH i.succ).le)
  have hlu:=hu.mapClusterPt.mono (nhdsWithin_mono _ (CP i.castSucc))
  have hlv:=hv.mapClusterPt.mono (nhdsWithin_mono _ (CP i.succ))
  apply xN i u v
  ·simpa only [gap,FJ] using hlu
  ·simpa only [gap,FK] using hlv
lemma a14
  {a b:ℝ} (hab:a<b) (F:Finset (ℝ × ℝ))
  (ds: ∀ z∈F,a<z.1∧z.1≤z.2∧z.2<b)
  (av:(↑F:Set (ℝ × ℝ)).PairwiseDisjoint (fun z=>Icc z.1 z.2))
  {f d ρ:ℝ->ℝ} (A:ℝ × ℝ->ℝ)
  (hd: ∀ x∈Icc a b∩(⋃ z∈F,Icc z.1 z.2)ᶜ,HasDerivAt f (d x) x)
  (hcd:ContinuousOn d (Icc a b∩(⋃ z∈F,Icc z.1 z.2)ᶜ))
  (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x)
  (ea: ∀ x∈Icc a b∩(⋃ z∈F,Icc z.1 z.2)ᶜ,|d x| ≤ ρ x)
  (ha:ContinuousAt f a) (hb:ContinuousAt f b) (hzero:f a=0) (bK:f b=1)
  (xN: ∀ z∈F,∀ u v,
   MapClusterPt u (𝓝[Icc a b∩(⋃ w∈F,Icc w.1 w.2)ᶜ] z.1) f →
   MapClusterPt v (𝓝[Icc a b∩(⋃ w∈F,Icc w.1 w.2)ᶜ] z.2) f -> |v - u| ≤ A z) :
  1≤(∫ x,ρ x) + ∑ z∈F,A z:=by
 classical
 let H:=F.orderEmbOfFin (α:=ℝ ×ₗ ℝ) rfl
 have bw (i:Fin F.card):H i∈F:=F.orderEmbOfFin_mem (α:=ℝ ×ₗ ℝ) rfl i
 have Mb (z:ℝ × ℝ) (hz:z∈F): ∃ i:Fin F.card,H i=z:=by
  let z':(F:Finset (ℝ ×ₗ ℝ)):=⟨z,hz⟩
  refine ⟨(F.orderIsoOfFin (α:=ℝ ×ₗ ℝ) rfl).symm z',?_⟩
  exact congrArg Subtype.val ((F.orderIsoOfFin (α:=ℝ ×ₗ ℝ) rfl).apply_symm_apply z')
 have ay:(⋃ i,Icc (H i).1 (H i).2) = ⋃ z∈F,Icc z.1 z.2:=by
  ext x
  constructor
  ·intro hx
   obtain ⟨i,hi⟩:=mem_iUnion.mp hx
   exact mem_iUnion.mpr ⟨H i,mem_iUnion.mpr ⟨bw i,hi⟩⟩
  ·intro hx
   obtain ⟨z,hz,hx⟩:=mem_iUnion₂.mp hx
   obtain ⟨i,rfl⟩:=Mb z hz
   exact mem_iUnion.mpr ⟨i,hx⟩
 have h:=a15 hab H (fun i=>ds _ (bw i))
  (bf1 F (fun z hz=>(ds z hz).2.1) av)
  (fun i=>A (H i))
  (by simpa only [ay] using hd) (by simpa only [ay] using hcd) hρ a0
  (by simpa only [ay] using ea) ha hb hzero bK
  (by
   intro i u v hu hv
   apply xN (H i) (bw i) u v
   ·simpa only [ay] using hu
   ·simpa only [ay] using hv)
 have hsum:(∑ i:Fin F.card,A (H i)) = ∑ z∈F,A z:=by
  apply Finset.sum_bij (fun i _=>H i)
  ·exact fun i _=>bw i
  ·exact fun i _ j _ hij=>H.injective hij
  ·intro z hz
   obtain ⟨i,hi⟩:=Mb z hz
   exact ⟨i,Finset.mem_univ _,hi⟩
  ·exact fun _ _=>rfl
 exact h.trans_eq (congrArg (fun t=>(∫ x,ρ x)+t) hsum)
section J
open Metric
lemma aRB (c:ℂ) {r y:ℝ} (hr:0≤r)
  (hy:y∈Icc (c.im - r) (c.im+r)) :
  0≤r ^ 2 - (y - c.im) ^ 2:=by
 have h: |y - c.im| ≤ r:=abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
 have hs:=(sq_le_sq₀ (abs_nonneg (y - c.im)) hr).mpr h
 nlinarith [sq_abs (y - c.im)]
lemma T4 (c:ℂ) (r y:ℝ) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 (lR c r y).1≤(lR c r y).2:=by
 intro lR
 dsimp [lR]
 linarith [Real.sqrt_nonneg (r ^ 2 - (y - c.im) ^ 2)]
lemma tu (c:ℂ) {r y x:ℝ} (hr:0≤r) (hy:y∈Icc (c.im - r) (c.im+r)) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 (⟨x,y⟩:ℂ)∈closedBall c r ↔
    x∈Icc (lR c r y).1 (lR c r y).2:=by
 intro lR
 have hsq:=Real.sq_sqrt (aRB c hr hy)
 have rU:=Real.sqrt_nonneg (r ^ 2 - (y - c.im) ^ 2)
 have hn:=Complex.sq_norm ((⟨x,y⟩:ℂ) - c)
 simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hn
 dsimp only [lR,Prod.fst,Prod.snd]
 rw [mem_closedBall,dist_eq_norm]
 constructor
 ·intro h
  have bu:=norm_nonneg ((⟨x,y⟩:ℂ) - c)
  have hbound:(x - c.re) ^ 2≤r ^ 2 - (y - c.im) ^ 2:=by nlinarith
  constructor <;> nlinarith [sq_nonneg (x - c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2)),
    sq_nonneg (x - c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))]
 ·rintro ⟨hx1,hx2⟩
  have hbound:(x - c.re) ^ 2≤r ^ 2 - (y - c.im) ^ 2:=by nlinarith
  nlinarith [norm_nonneg ((⟨x,y⟩:ℂ) - c)]
lemma aRz {c d:ℂ} {r s y:ℝ} (hr:0≤r) (hs:0≤ s) (hyc:y∈Icc (c.im - r) (c.im+r)) (hyd:y∈Icc (d.im - s) (d.im+s)) (av:Disjoint (closedBall c r) (closedBall d s)) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 Disjoint (Icc (lR c r y).1 (lR c r y).2)
    (Icc (lR d s y).1 (lR d s y).2):=by
 intro lR
 apply disjoint_left.mpr
 intro x hxc hxd
 exact disjoint_left.mp av
  ((tu c hr hyc).mpr hxc)
  ((tu d hs hyd).mpr hxd)
lemma aRA {c:ℂ} {r y a b:ℝ} (hr:0≤r) (hy:y∈Icc (c.im - r) (c.im+r)) (ha:(⟨a,y⟩:ℂ)∉closedBall c r) (hb:(⟨b,y⟩:ℂ)∉closedBall c r) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 ∀ (q1:(Icc a b∩Icc (lR c r y).1
    (lR c r y).2).Nonempty),a<(lR c r y).1∧(lR c r y).2<b:=by
 intro lR q1
 have tu: ∀ (c:ℂ) {r y x:ℝ} (hr:0≤r) (hy:y∈Icc (c.im - r) (c.im+r)),(⟨x,y⟩:ℂ)∈closedBall c r ↔ x∈Icc (lR c r y).1 (lR c r y).2:=@tu
 rw [tu c hr hy] at ha hb
 obtain ⟨x,hx,hx'⟩:=q1
 constructor
 ·by_contra h
  exact ha ⟨le_of_not_gt h,hx.1.trans hx'.2⟩
 ·by_contra h
  exact hb ⟨hx'.1.trans hx.2,le_of_not_gt h⟩
lemma Xx {I:Type} [Fintype I] {c:I->ℂ} {r:I->ℝ} {y a b:ℝ} {i:I} :
 let sH {I:Type} [Fintype I]
   (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 i∈sH c r y a b ↔
   ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i):=by
 intro sH
 classical
 simp [sH]
lemma zs {I:Type} [Fintype I] {c:I->ℂ} {r:I->ℝ} {y a b:ℝ} {i:I} :
 let sH {I:Type} [Fintype I]
   (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 ∀ (hi:i∈sH c r y a b),y∈Icc ((c i).im - r i) ((c i).im+r i):=by
 intro sH hi
 obtain ⟨x,_,hx⟩:=Xx.mp hi
 exact (Md (c i)).mp ⟨x,hx⟩
lemma ax8 {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) {y a b:ℝ} (hr: ∀ i,0≤r i) (ha: ∀ i,(⟨a,y⟩:ℂ)∉closedBall (c i) (r i)) (hb: ∀ i,(⟨b,y⟩:ℂ)∉closedBall (c i) (r i)) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let zr {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset (ℝ × ℝ):=by
  classical
  exact (sH c r y a b).image (fun i=>lR (c i) (r i) y)
 ∀ z∈zr c r y a b,a<z.1∧z.1≤z.2∧z.2<b:=by
 intro lR sH zr
 classical
 intro z hz
 obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
 have hy:=zs hi
 obtain ⟨x,hx,hxi⟩:=Xx.mp hi
 have k7:=aRA (hr i) hy (ha i) (hb i)
  ⟨x,hx,(tu _ (hr i) hy).mp hxi⟩
 exact ⟨k7.1,T4 _ _ _,k7.2⟩
lemma ax6 {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) {y a b:ℝ} (hr: ∀ i,0≤r i) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let zr {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset (ℝ × ℝ):=by
  classical
  exact (sH c r y a b).image (fun i=>lR (c i) (r i) y)
 (↑(zr c r y a b):Set (ℝ × ℝ)).PairwiseDisjoint (fun z=>Icc z.1 z.2):=by
 intro lR sH zr
 classical
 intro z hz w hw hzw
 obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
 obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hw
 have hij:i≠j:=by intro he;exact hzw (he ▸ rfl)
 exact aRz (hr i) (hr j)
  (zs hi) (zs hj) (av hij)
lemma ax7 {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) {y a b x:ℝ} (hr: ∀ i,0≤r i) (hx:x∈Icc a b) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let zr {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset (ℝ × ℝ):=by
  classical
  exact (sH c r y a b).image (fun i=>lR (c i) (r i) y)
 x∈(⋃ z∈zr c r y a b,Icc z.1 z.2)ᶜ ↔
    (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ:=by
 intro lR sH zr
 classical
 constructor
 ·intro h bV
  obtain ⟨i,hi⟩:=mem_iUnion.mp bV
  have hit:i∈sH c r y a b:=Xx.mpr ⟨x,hx,hi⟩
  apply h
  refine mem_iUnion₂.mpr ⟨lR (c i) (r i) y,Finset.mem_image.mpr ⟨i,hit,rfl⟩,?_⟩
  exact (tu _ (hr i) (zs hit)).mp hi
 ·intro h aNd
  obtain ⟨z,hz,hxz⟩:=mem_iUnion₂.mp aNd
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
  apply h
  exact mem_iUnion.mpr ⟨i,
    (tu _ (hr i) (zs hi)).mpr hxz⟩
end J
section J
open Metric
open scoped Classical
lemma a1y {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) (hA: ∀ i,0≤A i) {i:I} :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let BT {I:Type} [Fintype I]
    (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) (z:ℝ × ℝ):ℝ:=by
  classical
  exact ∑ i∈sH c r y a b,
    if lR (c i) (r i) y=z then A i else 0
 ∀ (hi:i∈sH c r y a b),A i≤BT c r A y a b (lR (c i) (r i) y):=by
 intro lR sH BT hi
 classical
 have h:=Finset.single_le_sum
  (s:=sH c r y a b)
  (f:=fun j=> if lR (c j) (r j) y=lR (c i) (r i) y
    then A j else 0) (fun j _=>by split <;> simp_all) hi
 simpa [BT] using h
lemma bgZ {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let zr {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset (ℝ × ℝ):=by
  classical
  exact (sH c r y a b).image (fun i=>lR (c i) (r i) y)
 let BT {I:Type} [Fintype I]
    (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) (z:ℝ × ℝ):ℝ:=by
  classical
  exact ∑ i∈sH c r y a b,
    if lR (c i) (r i) y=z then A i else 0
 (∑ z∈zr c r y a b,BT c r A y a b z) =
    ∑ i∈sH c r y a b,A i:=by
 intro lR sH zr BT
 classical
 unfold BT
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i hi
 have bw:lR (c i) (r i) y∈zr c r y a b:=
  Finset.mem_image.mpr ⟨i,hi,rfl⟩
 simp [eq_comm,bw]
set_option maxHeartbeats 480000 in
lemma bg0 {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) (hA: ∀ i,0≤A i) :
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let zr {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset (ℝ × ℝ):=by
  classical
  exact (sH c r y a b).image (fun i=>lR (c i) (r i) y)
 let BT {I:Type} [Fintype I]
    (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) (z:ℝ × ℝ):ℝ:=by
  classical
  exact ∑ i∈sH c r y a b,
    if lR (c i) (r i) y=z then A i else 0
 (∑ z∈zr c r y a b,BT c r A y a b z) ≤
    ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=by
 intro lR sH zr BT
 have zs: ∀ {I:Type} [Fintype I] {c:I->ℂ} {r:I->ℝ} {y a b:ℝ} {i:I} (hi:i∈sH c r y a b),y∈Icc ((c i).im - r i) ((c i).im+r i):=@zs
 have bgZ: ∀ {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ),(∑ z∈zr c r y a b,BT c r A y a b z) = ∑ i∈sH c r y a b,A i:=@bgZ
 classical
 rw [bgZ]
 calc
  _ = ∑ i,if i∈sH c r y a b then A i else 0:=by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  _≤_:=by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi:i∈sH c r y a b
    ·simp only [hi,↓reduceIte,indicator_of_mem (zs hi),le_refl]
    ·simp only [hi,↓reduceIte]
     exact indicator_nonneg (fun _ _=>hA i) y
end J
section J
open Metric
lemma a0R {I:Type} [Finite I] (c:I->ℂ) (r:I->ℝ) (y:ℝ) :
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 IsOpen (i5 c r y):=by
 intro i5
 have hc:Continuous (fun x:ℝ=>(⟨x,y⟩:ℂ)):=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
 exact (isClosed_iUnion_of_finite (fun i=> isClosed_closedBall)).isOpen_compl.preimage hc
end J
section J
open Metric
open scoped Classical
set_option maxHeartbeats 480000 in
lemma WO {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {y a b:ℝ} (hab:a<b) :
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 ∀ (ha:a∈i5 c r y) (hb:b∈i5 c r y) {f ρ:ℝ->ℝ} (hf:ContDiffOn ℝ 1 f (i5 c r y)) (hzero:f a=0) (bK:f b=1) (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x) (uq: ∀ x∈Icc a b∩i5 c r y,|deriv f x| ≤ ρ x) (qT: ∀ i p q u v,
    (⟨p,y⟩:ℂ)∈closedBall (c i) (r i) →
    (⟨q,y⟩:ℂ)∈closedBall (c i) (r i) →
    MapClusterPt u (𝓝[i5 c r y] p) f →
    MapClusterPt v (𝓝[i5 c r y] q) f -> |v - u| ≤ A i),1≤(∫ x,ρ x) +
    ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=by
 intro i5 ha hb f ρ hf hzero bK hρ a0 uq qT
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 let sH {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset I:=by
  classical
  exact Finset.univ.filter (fun i => ∃ x∈Icc a b,(⟨x,y⟩:ℂ)∈closedBall (c i) (r i))
 let zr {I:Type} [Fintype I]
    (c:I->ℂ) (r:I->ℝ) (y a b:ℝ):Finset (ℝ × ℝ):=by
  classical
  exact (sH c r y a b).image (fun i=>lR (c i) (r i) y)
 let BT {I:Type} [Fintype I]
    (c:I->ℂ) (r A:I->ℝ) (y a b:ℝ) (z:ℝ × ℝ):ℝ:=by
  classical
  exact ∑ i∈sH c r y a b,
    if lR (c i) (r i) y=z then A i else 0
 classical
 let F:=zr c r y a b
 let E:=Icc a b∩(⋃ z∈F,Icc z.1 z.2)ᶜ
 have hED:E⊆i5 c r y:=by
  intro x hx
  exact (ax7 c r hr hx.1).mp hx.2
 have hD:=a0R c r y
 have hfa:=hf.contDiffAt (hD.mem_nhds ha)
 have hfb:=hf.contDiffAt (hD.mem_nhds hb)
 have hp:=a14 hab F
  (ax8 c r hr
    (fun i hi=>ha (mem_iUnion.mpr ⟨i,hi⟩))
    (fun i hi=>hb (mem_iUnion.mpr ⟨i,hi⟩)))
  (ax6 c r hr av) (BT c r A y a b)
  (fun x hx=>(hf.contDiffAt (hD.mem_nhds (hED hx))).differentiableAt (by norm_num) |>.hasDerivAt)
  ((hf.continuousOn_deriv_of_isOpen hD le_rfl).mono hED)
  hρ a0 (fun x hx=>uq x ⟨hx.1,hED hx⟩)
  hfa.continuousAt hfb.continuousAt hzero bK (by
    intro z hz u v hu hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    have hy:=zs hi
    have hp:=(tu (c i) (hr i) hy).mpr
     (left_mem_Icc.mpr (T4 _ _ _))
    have hq:=(tu (c i) (hr i) hy).mpr
     (right_mem_Icc.mpr (T4 _ _ _))
    exact (qT i _ _ u v hp hq
     (hu.mono (nhdsWithin_mono _ hED))
     (hv.mono (nhdsWithin_mono _ hED))).trans (a1y c r A y a b hA hi))
 exact hp.trans (add_le_add le_rfl (bg0 c r A y a b hA))
end J
lemma Qs (y:ℝ) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 Continuous (bX y):=by
 intro bX
 exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
lemma ace (y:ℝ) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 ContDiff ℝ 1 (bX y):=by
 intro bX
 exact Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
lemma aMp (x y:ℝ) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 HasDerivAt (bX y) 1 x:=by
 intro bX
 exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
  ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
lemma KV (v:ℂ->ℝ) (z:ℂ) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 0≤d8 v z:=by
 intro d8
 exact add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma QT (v:ℂ->ℝ) (z:ℂ) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let xx (v:ℂ->ℝ) (z:ℂ):ℝ:=
  Real.sqrt (d8 v z)
 xx v z ^ 2=d8 v z:=by
 intro d8 xx
 exact Real.sq_sqrt (KV v z)
lemma a4I (v:ℂ->ℝ) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let xx (v:ℂ->ℝ) (z:ℂ):ℝ:=
  Real.sqrt (d8 v z)
 Measurable (xx v):=by
 intro d8 xx
 exact (((measurable_fderiv_apply_const ℝ v 1).pow_const 2).add
  ((measurable_fderiv_apply_const ℝ v Complex.I).pow_const 2)).sqrt
lemma alC {v:ℂ->ℝ} {E:Set ℂ} (hE:MeasurableSet E) :
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let xx (v:ℂ->ℝ) (z:ℂ):ℝ:=
  Real.sqrt (d8 v z)
 ∀ (aF:IntegrableOn (d8 v) E),MemLp (E.indicator (xx v)) 2 volume:=by
 intro d8 xx aF
 have QT: ∀ (v:ℂ->ℝ) (z:ℂ),xx v z ^ 2=d8 v z:=@QT
 have a4I: ∀ (v:ℂ->ℝ),Measurable (xx v):=@a4I
 apply (memLp_two_iff_integrable_sq
  ((a4I v).indicator hE).aestronglyMeasurable).mpr
 convert (postTransparency:=.instances) aF.integrable_indicator hE using 1
 funext z
 by_cases hz:z∈E
 ·simp only [indicator_of_mem hz,QT]
 ·simp only [indicator_of_notMem hz,zero_pow (by norm_num:2≠0)]
lemma aha {v:ℂ->ℝ} {x y:ℝ} :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 let xx (v:ℂ->ℝ) (z:ℂ):ℝ:=
  Real.sqrt (d8 v z)
 ∀ (hv:DifferentiableAt ℝ v (bX y x)),|deriv (v∘bX y) x| ≤ xx v (bX y x):=by
 intro bX d8 xx hv
 have aMp: ∀ (x y:ℝ),HasDerivAt (bX y) 1 x:=@aMp
 rw [(hv.hasFDerivAt.comp_hasDerivAt x (aMp x y)).deriv]
 apply Real.le_sqrt_of_sq_le
 simp only [sq_abs,d8]
 exact le_add_of_nonneg_right (sq_nonneg _)
lemma Mc {U:Set ℂ} {v:ℂ->ℝ} {x y t:ℝ} :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 ∀ (h:MapClusterPt t (𝓝[bX y ⁻¹' U] x) (v∘bX y)),MapClusterPt t (𝓝[U] (bX y x)) v:=by
 intro bX h
 apply MapClusterPt.of_comp _ h
 exact tendsto_nhdsWithin_iff.mpr
  ⟨(Qs y).continuousAt.mono_left nhdsWithin_le_nhds,
   self_mem_nhdsWithin⟩
section J
open al
lemma azL {F:(ℝ × ℝ)->ℝ} {z:ℂ} (hF:DifferentiableAt ℝ F (Complex.equivRealProdCLM z)) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 d8 (F∘Complex.equivRealProdCLM) z =
   cU F (fun _=>1) (Complex.equivRealProdCLM z):=by
 intro cK gF cU d8
 have KG: ∀ (a b:ℝ),gF ![a,b] 1=a ^ 2+b ^ 2:=@KG
 have hd:=(hF.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv
 unfold d8 cU
 rw [hd,KG]
 rfl
set_option maxHeartbeats 480000 in
lemma aob {O S:Set (ℝ × ℝ)} (hO:IsOpen O) (hS:MeasurableSet S) (hSO:S⊆O) {F:(ℝ × ℝ)->ℝ} (hF:ContDiffOn ℝ 1 F O) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 ∀ (hi:IntegrableOn (cU F (fun _=>1)) S),IntegrableOn (d8 (F∘Complex.equivRealProdCLM))
   (Complex.equivRealProdCLM ⁻¹' S) ∧
   (∫ z in Complex.equivRealProdCLM ⁻¹' S,
    d8 (F∘Complex.equivRealProdCLM) z) =
    ∫ x in S,cU F (fun _=>1) x:=by
 intro cK gF cU d8 hi
 have hmp:=Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
  Complex.measurableEquivRealProd.measurableEmbedding S
 have hcomp:IntegrableOn (fun z:ℂ=>cU F (fun _=>1)
   (Complex.equivRealProdCLM z)) (Complex.equivRealProdCLM ⁻¹' S):=
  (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
 have heq:d8 (F∘Complex.equivRealProdCLM)=ᵐ[
   volume.restrict (Complex.equivRealProdCLM ⁻¹' S)]
   (fun z=>cU F (fun _=>1) (Complex.equivRealProdCLM z)):=by
  filter_upwards [ae_restrict_mem (hS.preimage Complex.equivRealProdCLM.continuous.measurable)] with z hz
  exact azL
   ((hF.contDiffAt (hO.mem_nhds (hSO hz))).differentiableAt (by norm_num))
 refine ⟨hcomp.congr heq.symm,?_⟩
 calc
  _ = ∫ z in Complex.equivRealProdCLM ⁻¹' S,
    cU F (fun _=>1) (Complex.equivRealProdCLM z):=integral_congr_ae heq
  _=_:=Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
   Complex.measurableEquivRealProd.measurableEmbedding _ S
lemma aZA
  {I:Type} [Finite I] (C:I->Set Sphere)
  (hC: ∀ i,IsClosed (C i)) (hd:Pairwise (Disjoint on C)) :
  interior (⋃ i,C i) = ⋃ i,interior (C i):=by
 classical
 apply Subset.antisymm
 ·intro p hp
  obtain ⟨i,hi⟩:=mem_iUnion.mp (interior_subset hp)
  let B:Set Sphere:=⋃ j:{j:I // j≠i},C j
  have hB:IsClosed B:=isClosed_iUnion_of_finite fun j=>hC j
  have hpB:p∉B:=by
   intro h
   obtain ⟨j,hj⟩:=mem_iUnion.mp h
   exact Set.disjoint_left.mp (hd j.property.symm) hi hj
  have aq:interior (⋃ j,C j)∩Bᶜ⊆C i:=by
   rintro q ⟨hq,hqB⟩
   obtain ⟨j,hj⟩:=mem_iUnion.mp (interior_subset hq)
   by_cases hji:j=i
   ·exact hji ▸ hj
   ·exact (hqB (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)).elim
  exact mem_iUnion.mpr ⟨i,interior_maximal aq (isOpen_interior.inter hB.isOpen_compl) ⟨hp,hpB⟩⟩
 ·exact iUnion_subset fun i=> interior_mono (subset_iUnion C i)
lemma ajf (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 interior (ba H)=((↑):ℂ->Sphere) '' ag H:=by
 intro ag ba
 have uF: ∀ (H:ℂ ≃ₜ ℂ),interior (closure (ag H))=ag H:=@uF
 ext p
 cases p using OnePoint.rec with
 | infty =>
  have hnot:OnePoint.infty∉ba H:=by
   rintro ⟨z,_,hz⟩
   exact OnePoint.coe_ne_infty z hz
  simp only [OnePoint.infty_notMem_image_coe,iff_false]
  exact fun h=>hnot (interior_subset h)
 | coe z =>
  change z∈((↑):ℂ->Sphere) ⁻¹' interior (ba H) ↔ _
  rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
   OnePoint.continuous_coe]
  simp only [ba,OnePoint.coe_injective.preimage_image,
   uF,OnePoint.coe_injective.mem_set_image]
lemma uE {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 let a2 {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,ba (H i))ᶜ
 let iU {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,((↑):ℂ->Sphere) '' ag (H i))ᶜ
 interior (iU H)=a2 H:=by
 intro ag ba a2 iU
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 unfold iU;rw [interior_compl,closure_iUnion_of_finite]
 simp only [qC]
 rfl
lemma PU {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let iU {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,((↑):ℂ->Sphere) '' ag (H i))ᶜ
 ∀ (hd:Pairwise (Disjoint on fun i=>closure (ag (H i)))),closure (interior (iU H))=iU H:=by
 intro ag iU hd
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 let a2 {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,ba (H i))ᶜ
 have p5: ∀ (H:ℂ ≃ₜ ℂ),IsCompact (ba H):=@p5
 have rC: ∀ {I:Type} (H:I->ℂ ≃ₜ ℂ) (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))),Pairwise (Disjoint on fun i=>ba (H i)):=@rC
 have ajf: ∀ (H:ℂ ≃ₜ ℂ),interior (ba H)=((↑):ℂ->Sphere) '' ag H:=@ajf
 have uE: ∀ {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ),interior (iU H)=a2 H:=@uE
 rw [uE];unfold a2;rw [closure_compl,
  aZA (fun i=>ba (H i))
   (fun i=>(p5 (H i)).isClosed) (rC H hd)]
 simp only [ajf,iU]
set_option maxHeartbeats 480000 in
lemma zJ {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let iU {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,((↑):ℂ->Sphere) '' ag (H i))ᶜ
 ∀ (hd:Pairwise (Disjoint on fun i=>closure (ag (H i)))),frontier (iU H) =
   ⋃ i,((↑):ℂ->Sphere) '' frontier (ag (H i)):=by
 intro ag iU hd
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 unfold iU;rw [frontier_compl]
 have hUo:IsOpen (⋃ i,((↑):ℂ->Sphere) '' ag (H i)):=
  isOpen_iUnion fun i=>OnePoint.isOpen_image_coe.mpr (b2 (H i))
 rw [hUo.frontier_eq,closure_iUnion_of_finite]
 simp only [qC]
 apply Subset.antisymm
 ·rintro p ⟨hp,hnot⟩
  obtain ⟨i,z,hz,rfl⟩:=mem_iUnion.mp hp
  refine mem_iUnion.mpr ⟨i,z,?_,rfl⟩
  rw [(b2 (H i)).frontier_eq]
  exact ⟨hz,fun hi=>hnot (mem_iUnion.mpr ⟨i,z,hi,rfl⟩)⟩
 ·intro p hp
  obtain ⟨i,z,hz,rfl⟩:=mem_iUnion.mp hp
  refine ⟨mem_iUnion.mpr ⟨i,z,frontier_subset_closure hz,rfl⟩,?_⟩
  intro hi
  obtain ⟨j,w,hw,he⟩:=mem_iUnion.mp hi
  have hwz:w=z:=OnePoint.coe_injective he
  subst w
  by_cases hij:i=j
  ·subst j
   exact hz.2 ((b2 (H i)).interior_eq.symm ▸ hw)
  ·exact Set.disjoint_left.mp (hd hij) (frontier_subset_closure hz) (subset_closure hw)
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma aBI
  {G:Set ℂ} (hG:IsOpen G) (a1:IsConnected G)
  {z₀:ℂ} (AF:z₀∈G) :
  ∃ U:ℕ->Set ℂ,
   (∀ n,IsOpen (U n))∧(∀ n,IsConnected (U n))∧Monotone U ∧
   (∀ n,IsCompact (closure (U n))∧closure (U n)⊆G) ∧
   (⋃ n,U n)=G∧z₀∈U 0:=by
 let:LocallyCompactSpace G:=hG.locallyCompactSpace
 let:LocallyPathConnectedSpace G:=hG.locallyPathConnectedSpace
 let C:=CompactExhaustion.choice G
 let x₀:G:=⟨z₀,AF⟩
 obtain ⟨k₀,aQh⟩:=C.exists_mem x₀
 let A:ℕ->Set G:=fun n=>connectedComponentIn (interior (C (n+k₀+1))) x₀
 have hxA (n:ℕ):x₀∈A n:=by
  apply mem_connectedComponentIn
  apply C.subset_interior (by omega:k₀<n+k₀+1)
  exact aQh
 have hAo (n:ℕ):IsOpen (A n):=isOpen_interior.connectedComponentIn
 have hAc (n:ℕ):IsConnected (A n):=
  ⟨⟨x₀,hxA n⟩,isPreconnected_connectedComponentIn⟩
 have hAm:Monotone A:=by
  intro m n hmn
  exact connectedComponentIn_mono _ (interior_mono (C.subset (by omega)))
 let U:ℕ->Set ℂ:=fun n=>Subtype.val '' A n
 have afT (n:ℕ):closure (U n)⊆Subtype.val '' C (n+k₀+1):=by
  apply closure_minimal _ ((C.isCompact _).image continuous_subtype_val).isClosed
  exact image_mono ((connectedComponentIn_subset _ _).trans interior_subset)
 refine ⟨U,fun n=>hG.isOpenMap_subtype_val _ (hAo n),
  fun n=>(hAc n).image _ continuous_subtype_val.continuousOn,
  fun m n hmn=> image_mono (hAm hmn),?_,?_,⟨x₀,hxA 0,rfl⟩⟩
 ·intro n
  exact ⟨((C.isCompact _).image continuous_subtype_val).of_isClosed_subset
   isClosed_closure (afT n),(afT n).trans (by rintro _ ⟨x,_,rfl⟩;exact x.property)⟩
 ·apply Subset.antisymm
  ·exact iUnion_subset fun n=>by rintro _ ⟨x,_,rfl⟩;exact x.property
  ·intro z hz
   let x:G:=⟨z,hz⟩
   have hj:Joined x₀ x:=(hG.isConnected_iff_isPathConnected.mp a1).joinedIn
    z₀ AF z hz |>.joined_subtype
   let γ:=hj.somePath
   obtain ⟨k,hk⟩:=C.exists_superset_of_isCompact (isCompact_range γ.continuous)
   have eo:range γ⊆interior (C (k+k₀+1)):=
    hk.trans (C.subset_interior (by omega:k<k+k₀+1))
   have hx:x∈A k:=
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
     (by exact ⟨0,γ.source⟩) eo (by exact ⟨1,γ.target⟩)
   exact mem_iUnion.mpr ⟨k,x,hx,rfl⟩
lemma aA4
  {G:Set ℂ} (hG:IsOpen G) (a1:IsConnected G)
  {R:ℝ} (hR:0<R) (hext:{z:ℂ | R ≤ ‖z‖}⊆G) :
  ∃ D:ℕ->Set ℂ,
   (∀ n,IsOpen (D n))∧(∀ n,IsConnected (D n))∧Monotone D ∧
   (∀ n,closure (D n)⊆G)∧(⋃ n,D n)=G ∧
   {z:ℂ | 2*R ≤ ‖z‖}⊆D 0:=by
 let z₀:ℂ:=(2*R:ℝ)
 have bu: ‖z₀‖ = 2*R:=by
  simp only [z₀,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤2*R)]
 have AF:z₀∈G:=hext (by change R ≤ ‖z₀‖;rw [bu];linarith)
 obtain ⟨U,hUo,hUc,hUm,CF,aLm,lM⟩:=
  aBI hG a1 AF
 let E:Set ℂ:=(closedBall (0:ℂ) R)ᶜ
 have hEo:IsOpen E:=isClosed_closedBall.isOpen_compl
 have hEc:IsConnected E:=M9 hR.le
 have hzE:z₀∈E:=by
  simpa only [E,mem_compl_iff,mem_closedBall,dist_zero_right,not_le,bu] using
   (by linarith:R<2*R)
 have afG:closure E⊆G:=by
  rw [closure_compl,interior_closedBall (0:ℂ) hR.ne']
  intro z hz
  apply hext
  change R ≤ ‖z‖
  simpa only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] using hz
 refine ⟨fun n=>U n∪E,fun n=>(hUo n).union hEo,
  fun n=>(hUc n).union ⟨z₀,hUm (Nat.zero_le n) lM,hzE⟩ hEc,
  fun m n hmn=>union_subset_union_left E (hUm hmn),?_,?_,?_⟩
 ·intro n
  rw [closure_union]
  exact union_subset (CF n).2 afG
 ·ext z
  simp only [mem_iUnion,mem_union]
  constructor
  ·rintro ⟨n,hz | hz⟩
   ·exact (CF n).2 (subset_closure hz)
   ·exact afG (subset_closure hz)
  ·intro hz
   obtain ⟨n,hn⟩:=mem_iUnion.mp (aLm.symm ▸ hz)
   exact ⟨n,Or.inl hn⟩
 ·intro z hz
  right
  have hz':2*R ≤ ‖z‖:=hz
  change z∉closedBall (0:ℂ) R
  rw [mem_closedBall,dist_zero_right,not_le]
  linarith
end J
section J
open Asymptotics Bornology
lemma alS {c:ℕ->ℂ}
  (hc:Summable (fun n:ℕ=>((n:ℝ)+1) * ‖c n‖ ^ 2))
  (hbound:(∑' n:ℕ,((n:ℝ)+1) * ‖c n‖ ^ 2)≤1) (n:ℕ): ‖c n‖ ≤ 1:=by
 have pZ:((n:ℝ)+1) * ‖c n‖ ^ 2≤1:=
  (hc.le_tsum n (fun i _=> mul_nonneg (by positivity) (sq_nonneg _))).trans hbound
 have hn:0≤(n:ℝ):=Nat.cast_nonneg n
 have dT:0≤(n:ℝ) * ‖c n‖ ^ 2:=mul_nonneg hn (sq_nonneg _)
 nlinarith [norm_nonneg (c n)]
lemma a6s {c:ℕ->ℂ} {z w:ℂ}
  (hc: ∀ n,‖c n‖ ≤ 1) (hz:2 ≤ ‖z‖)
  (hw:HasSum (fun n=>c n*(z⁻¹) ^ (n+1)) w): ‖w‖ ≤ 1:=by
 let r:ℝ:=‖z‖⁻¹
 have hr0:0≤r:=inv_nonneg.mpr (norm_nonneg z)
 have aSD:r≤1/2:=by
  dsimp only [r]
  simpa only [one_div] using
   (inv_le_inv₀ (by linarith:0 < ‖z‖) (by norm_num:(0:ℝ)<2)).mpr hz
 have hr1:r<1:=by linarith
 have hg:HasSum (fun n:ℕ=>r ^ (n+1)) (r/(1 - r)):=by
  simpa only [pow_succ',div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
 have hle:=hw.norm_le_of_bounded hg (fun n=> show ‖c n*(z⁻¹) ^ (n+1)‖ ≤ r ^ (n+1) from by
  rw [norm_mul,norm_pow,norm_inv]
  exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hc n))
 refine hle.trans ?_
 apply (div_le_one (by linarith:0<1 - r)).mpr
 linarith
lemma e5.aG2 :
 let e5:Prop:=
  ∀ F:ℂ->ℂ,DifferentiableOn ℂ F {z | 1 < ‖z‖}->InjOn F {z | 1 < ‖z‖} →
   (fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹) →
   ∃ c:ℕ->ℂ,Summable (fun n:ℕ=>((n:ℝ)+1) * ‖c n‖ ^ 2) ∧
    (∑' n:ℕ,((n:ℝ)+1) * ‖c n‖ ^ 2)≤1 ∧
    ∀ z:ℂ,1 < ‖z‖ -> HasSum (fun n=>c n*(z⁻¹) ^ (n+1)) (F z - z)
 ∀ (ch:e5) {F:ℂ->ℂ} (hF:DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hinj:InjOn F {z | 1 < ‖z‖}) (bu:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)),∀ z:ℂ,2 ≤ ‖z‖ -> ‖F z - z‖ ≤ 1:=by
 intro e5 ch F hF hinj bu
 obtain ⟨c,hc,hbound,Uz⟩:=ch F hF hinj bu
 intro z hz
 exact a6s (alS hc hbound) hz
  (Uz z (by linarith))
lemma anD {F:ℂ->ℂ} {a:ℂ} (ha:a≠0)
  (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
  (fun z=>F (a*z)/a - z)=O[cobounded ℂ] (fun z=>z⁻¹):=by
 have hs:=hF.comp_tendsto (tendsto_mul_left_cobounded ha)
 have hi:(fun z:ℂ=>(a*z)⁻¹)=O[cobounded ℂ] (fun z=>z⁻¹):=by
  simpa only [smul_eq_mul,mul_inv_rev,mul_comm] using
   (IsBigO.const_smul_self (f':=fun z:ℂ=>z⁻¹) (l:=cobounded ℂ) a⁻¹)
 have hm:=(hs.trans hi).const_smul_left a⁻¹
 apply hm.congr_left
 intro z
 change a⁻¹*(F (a*z) - a*z)=F (a*z)/a - z
 field_simp
set_option maxHeartbeats 480000 in
lemma e5.beb :
 let e5:Prop:=
  ∀ F:ℂ->ℂ,DifferentiableOn ℂ F {z | 1 < ‖z‖}->InjOn F {z | 1 < ‖z‖} →
   (fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹) →
   ∃ c:ℕ->ℂ,Summable (fun n:ℕ=>((n:ℝ)+1) * ‖c n‖ ^ 2) ∧
    (∑' n:ℕ,((n:ℝ)+1) * ‖c n‖ ^ 2)≤1 ∧
    ∀ z:ℂ,1 < ‖z‖ -> HasSum (fun n=>c n*(z⁻¹) ^ (n+1)) (F z - z)
 ∀ (ch:e5) {F:ℂ->ℂ} {R:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj:InjOn F {z | R < ‖z‖}) (bu:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)),∀ z:ℂ,2*R ≤ ‖z‖ -> ‖F z - z‖ ≤ R:=by
 intro e5 ch F R hR hF hinj bu
 have hRc:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
 have Aq: ‖(R:ℂ)‖ = R:=by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
 let H:ℂ->ℂ:=fun z=>F ((R:ℂ)*z)/(R:ℂ)
 have i8 {z:ℂ} (hz:1 < ‖z‖):R < ‖(R:ℂ)*z‖:=by
  rw [norm_mul,Aq]
  nlinarith
 have hH:DifferentiableOn ℂ H {z | 1 < ‖z‖}:=by
  intro z hz
  have hfd:=(hF _ (i8 hz)).differentiableAt
   ((isOpen_lt continuous_const continuous_norm).mem_nhds (i8 hz))
  exact ((hfd.comp z ((differentiableAt_id.const_mul (R:ℂ)))).div_const _).differentiableWithinAt
 have hHi:InjOn H {z | 1 < ‖z‖}:=by
  intro z hz w hw heq
  have GA:F ((R:ℂ)*z)=F ((R:ℂ)*w):=(div_left_inj' hRc).mp heq
  exact mul_left_cancel₀ hRc (hinj (i8 hz) (i8 hw) GA)
 have hnH:=anD hRc bu
 intro z hz
 have Ma: ‖z/(R:ℂ)‖ = ‖z‖ / R:=by rw [norm_div,Aq]
 have xP:2 ≤ ‖z/(R:ℂ)‖:=by
  rw [Ma]
  exact (le_div_iff₀ hR).mpr (by linarith)
 have hb:=_root_.OMA.S_arxiv_2603_15098.e5.aG2 ch hH hHi hnH (z/(R:ℂ)) xP
 have heq:H (z/(R:ℂ)) - z/(R:ℂ)=(F z - z)/(R:ℂ):=by
  dsimp only [H]
  rw [mul_div_cancel₀ z hRc]
  ring
 rw [heq,norm_div,Aq] at hb
 exact (div_le_one hR).mp hb
lemma a6t {c:ℕ->ℂ} {z w:ℂ}
  (hc: ∀ n,‖c n‖ ≤ 1) (hz:2 ≤ ‖z‖)
  (hw:HasSum (fun n=>c n*(z⁻¹) ^ (n+1)) w): ‖w‖ ≤ 2 * ‖z‖⁻¹:=by
 let r:ℝ:=‖z‖⁻¹
 have hr0:0≤r:=inv_nonneg.mpr (norm_nonneg z)
 have aSD:r≤1/2:=by
  dsimp only [r]
  simpa only [one_div] using
   (inv_le_inv₀ (by linarith:0 < ‖z‖) (by norm_num:(0:ℝ)<2)).mpr hz
 have hr1:r<1:=by linarith
 have hg:HasSum (fun n:ℕ=>r ^ (n+1)) (r/(1 - r)):=by
  simpa only [pow_succ',div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
 have hle:=hw.norm_le_of_bounded hg (fun n=> show ‖c n*(z⁻¹) ^ (n+1)‖ ≤ r ^ (n+1) from by
  rw [norm_mul,norm_pow,norm_inv]
  exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hc n))
 refine hle.trans ?_
 change r/(1 - r)≤2*r
 apply (div_le_iff₀ (by linarith:0<1 - r)).mpr
 nlinarith [mul_nonneg hr0 (show 0≤1 - 2*r by linarith)]
lemma e5.aG8 :
 let e5:Prop:=
  ∀ F:ℂ->ℂ,DifferentiableOn ℂ F {z | 1 < ‖z‖}->InjOn F {z | 1 < ‖z‖} →
   (fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹) →
   ∃ c:ℕ->ℂ,Summable (fun n:ℕ=>((n:ℝ)+1) * ‖c n‖ ^ 2) ∧
    (∑' n:ℕ,((n:ℝ)+1) * ‖c n‖ ^ 2)≤1 ∧
    ∀ z:ℂ,1 < ‖z‖ -> HasSum (fun n=>c n*(z⁻¹) ^ (n+1)) (F z - z)
 ∀ (ch:e5) {F:ℂ->ℂ} (hF:DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hinj:InjOn F {z | 1 < ‖z‖}) (bu:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)),∀ z:ℂ,2 ≤ ‖z‖ -> ‖F z - z‖ ≤ 2 * ‖z‖⁻¹:=by
 intro e5 ch F hF hinj bu
 obtain ⟨c,hc,hbound,Uz⟩:=ch F hF hinj bu
 intro z hz
 exact a6t (alS hc hbound) hz
  (Uz z (by linarith))
set_option maxHeartbeats 480000 in
lemma e5.bec :
 let e5:Prop:=
  ∀ F:ℂ->ℂ,DifferentiableOn ℂ F {z | 1 < ‖z‖}->InjOn F {z | 1 < ‖z‖} →
   (fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹) →
   ∃ c:ℕ->ℂ,Summable (fun n:ℕ=>((n:ℝ)+1) * ‖c n‖ ^ 2) ∧
    (∑' n:ℕ,((n:ℝ)+1) * ‖c n‖ ^ 2)≤1 ∧
    ∀ z:ℂ,1 < ‖z‖ -> HasSum (fun n=>c n*(z⁻¹) ^ (n+1)) (F z - z)
 ∀ (ch:e5) {F:ℂ->ℂ} {R:ℝ} (hR:0<R) (hF:DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj:InjOn F {z | R < ‖z‖}) (bu:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)),∀ z:ℂ,2*R ≤ ‖z‖ -> ‖F z - z‖ ≤ 2*R ^ 2 / ‖z‖:=by
 intro e5 ch F R hR hF hinj bu
 have hRc:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
 have Aq: ‖(R:ℂ)‖ = R:=by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
 let H:ℂ->ℂ:=fun z=>F ((R:ℂ)*z)/(R:ℂ)
 have i8 {z:ℂ} (hz:1 < ‖z‖):R < ‖(R:ℂ)*z‖:=by
  rw [norm_mul,Aq]
  nlinarith
 have hH:DifferentiableOn ℂ H {z | 1 < ‖z‖}:=by
  intro z hz
  have hfd:=(hF _ (i8 hz)).differentiableAt
   ((isOpen_lt continuous_const continuous_norm).mem_nhds (i8 hz))
  exact ((hfd.comp z ((differentiableAt_id.const_mul (R:ℂ)))).div_const _).differentiableWithinAt
 have hHi:InjOn H {z | 1 < ‖z‖}:=by
  intro z hz w hw heq
  have GA:F ((R:ℂ)*z)=F ((R:ℂ)*w):=(div_left_inj' hRc).mp heq
  exact mul_left_cancel₀ hRc (hinj (i8 hz) (i8 hw) GA)
 have hnH:=anD hRc bu
 intro z hz
 have Ma: ‖z/(R:ℂ)‖ = ‖z‖ / R:=by rw [norm_div,Aq]
 have xP:2 ≤ ‖z/(R:ℂ)‖:=by
  rw [Ma]
  exact (le_div_iff₀ hR).mpr (by linarith)
 have hb:=_root_.OMA.S_arxiv_2603_15098.e5.aG8 ch hH hHi hnH (z/(R:ℂ)) xP
 have heq:H (z/(R:ℂ)) - z/(R:ℂ)=(F z - z)/(R:ℂ):=by
  dsimp only [H]
  rw [mul_div_cancel₀ z hRc]
  ring
 rw [heq,norm_div,Aq,Ma] at hb
 have hzn:0 < ‖z‖:=by linarith
 have hb':=(div_le_iff₀ hR).mp hb
 calc
  ‖F z - z‖ ≤ 2*(‖z‖ / R)⁻¹*R:=hb'
  _=2*R ^ 2 / ‖z‖:=by field_simp
lemma aRt
  {D:ℕ->Set ℂ} {F:ℕ->ℂ->ℂ} {s:ℕ->ℕ} {f:ℂ->ℂ}
  (hD: ∀ n,IsOpen (D n)) (dc:Monotone D)
  (hF: ∀ n,DifferentiableOn ℂ (F n) (D n)) (hs:StrictMono s)
  (br:TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop (⋃ n,D n)) :
  DifferentiableOn ℂ f (⋃ n,D n):=by
 intro z hz
 obtain ⟨m,hm⟩:=mem_iUnion.mp hz
 have hFm: ∀ᶠ n in atTop,DifferentiableOn ℂ (F (s n)) (D m):=by
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with n hn
  exact (hF (s n)).mono (dc hn)
 have hf:=(br.mono (subset_iUnion D m)).differentiableOn hFm (hD m)
 exact (hf.differentiableAt ((hD m).mem_nhds hm)).differentiableWithinAt
lemma bi2 :
 let rr:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D∧InjOn (F n) D) →
   TendstoLocallyUniformlyOn F f atTop D →
   (¬ ∃ c:ℂ,∀ z∈D,f z=c)->InjOn f D
 ∀ (iB:rr) {D:ℕ->Set ℂ} {F:ℕ->ℂ->ℂ} {s:ℕ->ℕ} {f:ℂ->ℂ} (hD: ∀ n,IsOpen (D n)) (a1: ∀ n,IsConnected (D n)) (dc:Monotone D) (hF: ∀ n,DifferentiableOn ℂ (F n) (D n)) (hFi: ∀ n,InjOn (F n) (D n)) (hs:StrictMono s) (br:TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop (⋃ n,D n)) (mL: ∀ n,¬ ∃ c:ℂ,∀ z∈D n,f z=c),InjOn f (⋃ n,D n):=by
 intro rr iB D F s f hD a1 dc hF hFi hs br mL
 have hfm (m:ℕ):InjOn f (D m):=by
  apply iB (D m) (fun n=>F (s n)) f (hD m) (a1 m)
  ·filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with n hn
   exact ⟨(hF (s n)).mono (dc hn),(hFi (s n)).mono (dc hn)⟩
  ·exact br.mono (subset_iUnion D m)
  ·exact mL m
 intro z hz w hw heq
 obtain ⟨m,hm⟩:=mem_iUnion.mp hz
 obtain ⟨n,hn⟩:=mem_iUnion.mp hw
 exact hfm (max m n) (dc (le_max_left _ _) hm) (dc (le_max_right _ _) hn) heq
end J
section J
open Metric
lemma aDl
  {B:Type} [Countable B] {L:ℝ}
  (c:ℕ->B->ℂ) (r:ℕ->B->ℝ)
  (hc: ∀ n b,‖c n b‖ ≤ L) (hr: ∀ n b,r n b∈Icc 0 L) :
  ∃ (s:ℕ->ℕ) (c₀:B->ℂ) (r₀:B->ℝ),
   StrictMono s∧(∀ b,‖c₀ b‖ ≤ L∧r₀ b∈Icc 0 L) ∧
   (∀ b,Tendsto (fun n=>c (s n) b) atTop (𝓝 (c₀ b))) ∧
   (∀ b,Tendsto (fun n=>r (s n) b) atTop (𝓝 (r₀ b))):=by
 let P:Set (B->ℂ × ℝ):=pi univ (fun _=>closedBall (0:ℂ) L ×ˢ Icc 0 L)
 have hP:IsCompact P:=isCompact_univ_pi fun _=>(isCompact_closedBall 0 L).prod isCompact_Icc
 let v:ℕ->B->ℂ × ℝ:=fun n b=>(c n b,r n b)
 have hv: ∀ n,v n∈P:=by
  intro n b _
  exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hc n b,hr n b⟩
 obtain ⟨v₀,xR,s,hs,br⟩:=hP.tendsto_subseq hv
 refine ⟨s,fun b=>(v₀ b).1,fun b=>(v₀ b).2,hs,?_,?_,?_⟩
 ·intro b
  have hb:=xR b (mem_univ b)
  exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hb.1,hb.2⟩
 ·intro b
  exact (continuous_fst.tendsto (v₀ b)).comp (tendsto_pi_nhds.mp br b)
 ·intro b
  exact (continuous_snd.tendsto (v₀ b)).comp (tendsto_pi_nhds.mp br b)
lemma zh {r:ℝ} (hr:0≤r) (c:ℂ) :
  closedBall c r=(fun u:ℂ=>c+r • u) '' closedBall 0 1:=by
 rw [← affinity_unitClosedBall hr c]
 change (fun z:ℂ=>c+z) '' ((fun u:ℂ=>r • u) '' closedBall 0 1)=_
 rw [image_image]
lemma adI
  {c d x:ℂ} {r s:ℝ} (hr:0≤r) (hs:0≤ s)
  (hx:x∈closedBall c r) :
  ∃ y∈closedBall d s,dist x y≤dist c d + |r - s|:=by
 rw [zh hr c] at hx
 obtain ⟨u,hu,rfl⟩:=hx
 refine ⟨d+s • u,?_,?_⟩
 ·rw [zh hs d]
  exact mem_image_of_mem _ hu
 ·have hu': ‖u‖ ≤ 1:=by simpa only [mem_closedBall,dist_zero_right] using hu
  have heq:c+r • u - (d+s • u)=(c - d)+(r - s) • u:=by
   rw [sub_smul]
   abel
  calc
   dist (c+r • u) (d+s • u) = ‖(c - d)+(r - s) • u‖:=by
    rw [dist_eq_norm,heq]
   _ ≤ ‖c - d‖ + ‖(r - s) • u‖:=norm_add_le _ _
   _≤dist c d + |r - s|:=by
    rw [norm_smul,Real.norm_eq_abs,dist_eq_norm]
    nlinarith [abs_nonneg (r - s)]
lemma aMy
  {c d:ℂ} {r s:ℝ} (hr:0≤r) (hs:0≤ s) :
  hausdorffDist (closedBall c r) (closedBall d s)≤dist c d + |r - s|:=by
 refine hausdorffDist_le_of_mem_dist (by positivity)
  (fun _ hx=>adI hr hs hx) ?_
 intro y hy
 simpa only [dist_comm d c,abs_sub_comm s r] using
  adI (d:=c) hs hr hy
lemma bhB
  {c:ℕ->ℂ} {r:ℕ->ℝ} {c₀:ℂ} {r₀:ℝ}
  (hr: ∀ n,0≤r n) (pk:0≤r₀)
  (hc:Tendsto c atTop (𝓝 c₀)) (br:Tendsto r atTop (𝓝 r₀)) :
  Tendsto (fun n=>hausdorffDist (closedBall (c n) (r n)) (closedBall c₀ r₀))
   atTop (𝓝 0):=by
 have hb:Tendsto (fun n=>dist (c n) c₀ + |r n - r₀|) atTop (𝓝 0):=by
  simpa only [dist_self,sub_self,abs_zero,add_zero] using
   (hc.dist (tendsto_const_nhds (x:=c₀))).add
    ((br.sub (tendsto_const_nhds (x:=r₀))).abs)
 exact squeeze_zero (fun _=>hausdorffDist_nonneg)
  (fun n=>aMy (hr n) pk) hb
end J
section J
open Asymptotics Bornology Metric
lemma aeQ {R t:ℝ} (hR:0<R) (ht:2*R≤t) :
  2*R ^ 2/t≤R:=by
 apply (div_le_iff₀ (by linarith:0<t)).mpr
 nlinarith
lemma alY
  {D:Set ℂ} {f:ℂ->ℂ} {R:ℝ} (hR:0<R)
  (hD:{z:ℂ | 2*R ≤ ‖z‖}⊆D)
  (hbound: ∀ z:ℂ,2*R ≤ ‖z‖ -> ‖f z - z‖ ≤ 2*R ^ 2 / ‖z‖) :
  ¬ ∃ c:ℂ,∀ z∈D,f z=c:=by
 rintro ⟨c,hc⟩
 let t:ℝ:=2*R + ‖c‖ + 1
 have ht:0<t:=by dsimp only [t];positivity
 have htn: ‖(t:ℂ)‖ = t:=by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
 have q2:2*R ≤ ‖(t:ℂ)‖:=by
  rw [htn]
  dsimp only [t]
  linarith [norm_nonneg c]
 have hb:=(hbound (t:ℂ) q2).trans (aeQ hR q2)
 rw [hc _ (hD q2)] at hb
 have bu:=norm_le_norm_sub_add (t:ℂ) c
 rw [norm_sub_rev,htn] at bu
 dsimp only [t] at bu
 linarith
lemma ba9
  {f:ℂ->ℂ} {R:ℝ}
  (hbound: ∀ z:ℂ,2*R ≤ ‖z‖ -> ‖f z - z‖ ≤ 2*R ^ 2 / ‖z‖) :
  (fun z=>f z - z)=O[cobounded ℂ] (fun z=>z⁻¹):=by
 apply isBigO_iff.mpr
 refine ⟨2*R ^ 2,?_⟩
 filter_upwards [eventually_cobounded_le_norm (E:=ℂ) (2*R)] with z hz
 simpa only [norm_inv,div_eq_mul_inv] using hbound z hz
set_option maxHeartbeats 480000 in
lemma aDP :
 let sy:Prop:=
  ∀ (D:ℕ->Set ℂ) (F:ℕ->ℂ->ℂ),
   (∀ n,IsOpen (D n))->Monotone D →
   (∀ n,DifferentiableOn ℂ (F n) (D n)) →
   (∀ K:Set ℂ,IsCompact K->K ⊆ ⋃ n,D n →
    ∃ M:ℝ,∀ n z,z∈K->z∈D n -> ‖F n z‖ ≤ M) →
   ∃ (s:ℕ->ℕ) (f:ℂ->ℂ),StrictMono s ∧
    TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop (⋃ n,D n)
 let rr:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D∧InjOn (F n) D) →
   TendstoLocallyUniformlyOn F f atTop D →
   (¬ ∃ c:ℂ,∀ z∈D,f z=c)->InjOn f D
 ∀ (mK:sy) (iB:rr) {D:ℕ->Set ℂ} {F:ℕ->ℂ->ℂ} {R:ℝ} (hR:0<R) (hD: ∀ n,IsOpen (D n)) (a1: ∀ n,IsConnected (D n)) (dc:Monotone D) (hF: ∀ n,DifferentiableOn ℂ (F n) (D n)) (hFi: ∀ n,InjOn (F n) (D n)) (hext:{z:ℂ | 2*R ≤ ‖z‖}⊆D 0) (gy: ∀ n z,z∈D n -> ‖z‖ ≤ 4*R -> ‖F n z‖ ≤ 5*R) (LJ: ∀ n z,2*R ≤ ‖z‖ -> ‖F n z - z‖ ≤ 2*R ^ 2 / ‖z‖),∃ (s:ℕ->ℕ) (f:ℂ->ℂ),StrictMono s ∧
   TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop (⋃ n,D n) ∧
   DifferentiableOn ℂ f (⋃ n,D n)∧InjOn f (⋃ n,D n) ∧
   (fun z=>f z - z)=O[cobounded ℂ] (fun z=>z⁻¹) ∧
   ∀ z:ℂ,2*R ≤ ‖z‖ -> ‖f z - z‖ ≤ 2*R ^ 2 / ‖z‖:=by
 intro sy rr mK iB D F R hR hD a1 dc hF hFi hext gy LJ
 have cd: ∀ K:Set ℂ,IsCompact K->K ⊆ ⋃ n,D n →
   ∃ M:ℝ,∀ n z,z∈K->z∈D n -> ‖F n z‖ ≤ M:=by
  intro K hK _
  obtain ⟨A,hA⟩:=hK.isBounded.subset_closedBall (0:ℂ)
  refine ⟨A+5*R,?_⟩
  intro n z hzK hzD
  have hzA: ‖z‖ ≤ A:=by simpa only [mem_closedBall,dist_zero_right] using hA hzK
  by_cases hz: ‖z‖ ≤ 4*R
  ·linarith [gy n z hzD hz,norm_nonneg z]
  ·have q2:2*R ≤ ‖z‖:=by linarith
   have hb:=(LJ n z q2).trans (aeQ hR q2)
   have hn:=norm_le_norm_sub_add (F n z) z
   linarith
 obtain ⟨s,f,hs,br⟩:=mK D F hD dc hF cd
 have TS: ∀ z:ℂ,2*R ≤ ‖z‖ -> ‖f z - z‖ ≤ 2*R ^ 2 / ‖z‖:=by
  intro z hz
  have hzU:z ∈ ⋃ n,D n:=mem_iUnion.mpr ⟨0,hext hz⟩
  exact le_of_tendsto ((br.tendsto_at hzU).sub tendsto_const_nhds).norm
   (Eventually.of_forall (fun n=>LJ (s n) z hz))
 have mL (n:ℕ): ¬ ∃ c:ℂ,∀ z∈D n,f z=c:=
  alY hR (hext.trans (dc (Nat.zero_le n))) TS
 exact ⟨s,f,hs,br,aRt hD dc hF hs br,
  bi2 iB hD a1 dc hF hFi hs br mL,
  ba9 TS,TS⟩
lemma a3a
  {D:Set ℂ} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} {s:ℕ->ℕ}
  (br:TendstoLocallyUniformlyOn F f atTop D) (hs:StrictMono s) :
  TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop D:=by
 intro u hu z hz
 obtain ⟨O,hO,h⟩:=br u hu z hz
 exact ⟨O,hO,hs.tendsto_atTop.eventually h⟩
end J
section J
open Asymptotics Bornology
lemma Rh (F:ℂ->ℂ) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 bB F OnePoint.infty=OnePoint.infty:=by
 intro bB
 exact rfl
lemma g4 (F:ℂ->ℂ) (z:ℂ) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 bB F (z:Sphere)=(F z:Sphere):=by
 intro bB
 exact rfl
lemma Eb {F:ℂ->ℂ}
  (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
  Tendsto (fun z=>F z - z) (cobounded ℂ) (𝓝 0):=
 hF.trans_tendsto (tendsto_inv₀_cobounded (α:=ℂ))
lemma bbb {F:ℂ->ℂ}
  (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
  Tendsto F (cobounded ℂ) (cobounded ℂ):=by
 apply tendsto_norm_atTop_iff_cobounded.mp
 apply tendsto_atTop.mpr
 intro A
 have hb: ∀ᶠ z in cobounded ℂ,‖F z - z‖ ≤ 1:=by
  have hn:Tendsto (fun z => ‖F z - z‖) (cobounded ℂ) (𝓝 (0:ℝ)):=by
   simpa only [norm_zero] using (Eb hF).norm
  have h:=hn.eventually
   (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  exact h.mono (fun _ hz=>hz.le)
 filter_upwards [hb,eventually_cobounded_le_norm (E:=ℂ) (A+1)] with z hz hzn
 have hn:=norm_le_norm_sub_add z (F z)
 rw [norm_sub_rev] at hn
 linarith
lemma awK {F:ℂ->ℂ} (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 ContinuousAt (bB F) OnePoint.infty:=by
 intro bB
 rw [OnePoint.continuousAt_infty']
 change Tendsto (fun z:ℂ=>(F z:Sphere)) (coclosedCompact ℂ) (𝓝 OnePoint.infty)
 have SV:Tendsto ((↑):ℂ->Sphere) (cobounded ℂ) (𝓝 OnePoint.infty):=by
  simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
   (OnePoint.tendsto_coe_infty (X:=ℂ))
 rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
 exact SV.comp (bbb hF)
set_option maxHeartbeats 480000 in
lemma aMo {F:ℂ->ℂ} (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 HasDerivAt (fun u=>chart OnePoint.infty
   (bB F (chartSymm OnePoint.infty u))) 1 0:=by
 intro bB
 let G:ℂ->ℂ:=fun u=>chart OnePoint.infty
  (bB F (chartSymm OnePoint.infty u))
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 have hG0:G 0=0:=by simp [G,chart,chartSymm,sphereInv,finiteCoord,bB]
 have hGu (u:ℂ) (hu:u≠0):G u=(F u⁻¹)⁻¹:=by
  simp only [G,chart,chartSymm,ite_true]
  have hsu:sphereInv (u:Sphere)=(u⁻¹:ℂ):=by simp [sphereInv,hu]
  rw [hsu,g4,FA]
 have hid:Tendsto (fun u:ℂ=>u) (𝓝[≠] (0:ℂ)) (𝓝 0):=nhdsWithin_le_nhds
 have he:=hid.mul ((Eb hF).comp
  (tendsto_inv₀_nhdsNE_zero (α:=ℂ)))
 have pj:Tendsto (fun u:ℂ=>u*F u⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 1):=by
  have h:=(tendsto_const_nhds (x:=(1:ℂ))).add he
  simp only [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu':u≠0:=hu
  change 1+u*(F u⁻¹ - u⁻¹)=u*F u⁻¹
  rw [mul_sub,mul_inv_cancel₀ hu']
  ring
 apply hasDerivAt_iff_tendsto_slope.mpr
 have h:=pj.inv₀ one_ne_zero
 simp only [inv_one] at h
 apply h.congr'
 filter_upwards [self_mem_nhdsWithin] with u hu
 have hu':u≠0:=hu
 change (u*F u⁻¹)⁻¹=slope G 0 u
 rw [slope_def_field,hG0,sub_zero,sub_zero,hGu u hu',div_eq_mul_inv,mul_inv_rev]
lemma a0w {F:ℂ->ℂ} (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 IsConformalAt (bB F) OnePoint.infty:=by
 intro bB
 have Rh: ∀ (F:ℂ->ℂ),bB F OnePoint.infty=OnePoint.infty:=@Rh
 have awK: ∀ {F:ℂ->ℂ} (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)),ContinuousAt (bB F) OnePoint.infty:=@awK
 have aMo: ∀ {F:ℂ->ℂ} (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)),HasDerivAt (fun u=>chart OnePoint.infty (bB F (chartSymm OnePoint.infty u))) 1 0:=@aMo
 refine ⟨awK hF,1,one_ne_zero,?_⟩
 simpa only [Rh,xe] using aMo hF
lemma a05 {F:ℂ->ℂ} (hF:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
 let lk (f:Sphere->Sphere):Prop:=
  f OnePoint.infty=OnePoint.infty ∧
   (fun z:ℂ=>finiteCoord (f (z:Sphere)) - z)=O[cobounded ℂ] (fun z=>z⁻¹)
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 lk (bB F):=by
 intro lk bB
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 exact ⟨rfl,by simpa only [g4,fP] using hF⟩
lemma ae5
  {f:Sphere->Sphere} {z:ℂ}
  (hf:IsConformalAt f (z:Sphere)) (aH:f (z:Sphere)≠OnePoint.infty) :
  deriv (fun w:ℂ=>finiteCoord (f (w:Sphere))) z≠0:=by
 obtain ⟨_,d,hd,jN⟩:=hf
 have he:(fun w=>chart (f (z:Sphere)) (f (chartSymm (z:Sphere) w))) =
   (fun w:ℂ=>finiteCoord (f (w:Sphere))):=by
  funext w
  simp only [chart,aH,ite_false,vf]
 rw [he,sE] at jN
 rwa [jN.deriv]
lemma ayr :
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 ∀ (iB:oW) {D:Set ℂ} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} (hD:IsOpen D) (a1:IsConnected D) (hF: ∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,deriv (F n) z≠0) (br:TendstoLocallyUniformlyOn F f atTop D) (mL: ¬ ∃ c:ℂ,∀ z∈D,f z=c),∀ z∈D,deriv f z≠0:=by
 intro oW iB D F f hD a1 hF br mL
 have gl: ∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D:=hF.mono fun _ h=>h.1
 have aNX: ∀ᶠ n in atTop,
   DifferentiableOn ℂ (deriv (F n)) D ∧ ∀ z∈D,deriv (F n) z≠0:=by
  filter_upwards [hF] with n hn
  exact ⟨hn.1.deriv hD,hn.2⟩
 have aN5:=br.deriv gl hD
 rcases iB D (fun n=>deriv (F n)) (deriv f) hD a1 aNX aN5 with hz | hn
 ·exact (mL (hD.exists_is_const_of_deriv_eq_zero a1.isPreconnected
   (br.differentiableOn gl hD) (fun z hzD=>hz z hzD))).elim
 ·exact hn
lemma ays :
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 ∀ (iB:oW) {D:ℕ->Set ℂ} {F:ℕ->ℂ->ℂ} {s:ℕ->ℕ} {f:ℂ->ℂ} (hD: ∀ n,IsOpen (D n)) (a1: ∀ n,IsConnected (D n)) (dc:Monotone D) (hF: ∀ n,DifferentiableOn ℂ (F n) (D n)) (hFn: ∀ n z,z∈D n->deriv (F n) z≠0) (hs:StrictMono s) (br:TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop (⋃ n,D n)) (mL: ∀ n,¬ ∃ c:ℂ,∀ z∈D n,f z=c),∀ z ∈ ⋃ n,D n,deriv f z≠0:=by
 intro oW iB D F s f hD a1 dc hF hFn hs br mL
 intro z hz
 obtain ⟨m,hm⟩:=mem_iUnion.mp hz
 apply ayr iB (hD m) (a1 m) ?_
  (br.mono (subset_iUnion D m)) (mL m) z hm
 filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with n hn
 exact ⟨(hF (s n)).mono (dc hn),fun w hw=>hFn (s n) w (dc hn hw)⟩
lemma a0v {F:ℂ->ℂ} {z:ℂ} (hF:DifferentiableAt ℂ F z) (hd:deriv F z≠0) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 IsConformalAt (bB F) (z:Sphere):=by
 intro bB
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 refine ⟨OnePoint.continuousAt_coe.mpr ?_,deriv F z,hd,?_⟩
 ·exact OnePoint.continuous_coe.continuousAt.comp hF.continuousAt
 ·simpa only [g4,Kd,vf,
   sE,fP] using hF.hasDerivAt
lemma ajE {D:Set ℂ} {F:ℂ->ℂ} (hD:IsOpen D) (hF:DifferentiableOn ℂ F D) (hd: ∀ z∈D,deriv F z≠0) (bu:(fun z=>F z - z)=O[cobounded ℂ] (fun z=>z⁻¹)) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 IsConformalOn (bB F) (((↑):ℂ->Sphere) '' D∪{OnePoint.infty}):=by
 intro bB
 rintro p (⟨z,hz,rfl⟩ | hp)
 ·exact a0v
   ((hF z hz).differentiableAt (hD.mem_nhds hz)) (hd z hz)
 ·rw [mem_singleton_iff] at hp
  subst p
  exact a0w bu
lemma Nb
  {D:Set ℂ} (hD:IsOpen D) {R:ℝ}
  (hext:{z:ℂ | R ≤ ‖z‖}⊆D) :
  IsOpen (((↑):ℂ->Sphere) '' D∪{OnePoint.infty}):=by
 have hc:IsCompact Dᶜ:=by
  apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset hD.isClosed_compl
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra hn
  exact hz (hext (le_of_lt (lt_of_not_ge hn)))
 apply (OnePoint.isOpen_iff_of_mem' (by simp)).mpr
 simpa only [preimage_union,OnePoint.coe_injective.preimage_image,
  OnePoint.coe_preimage_infty,union_empty] using And.intro hc hD
lemma aiU {D:Set ℂ} {F:ℂ->ℂ} (hF:InjOn F D) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 InjOn (bB F) (((↑):ℂ->Sphere) '' D∪{OnePoint.infty}):=by
 intro bB
 rintro p (⟨z,hz,rfl⟩ | hp) q (⟨w,hw,rfl⟩ | hq) he
 ·exact congrArg ((↑):ℂ->Sphere) (hF hz hw (OnePoint.coe_injective he))
 ·rw [mem_singleton_iff] at hq
  subst q
  exact (OnePoint.coe_ne_infty (F z) he).elim
 ·rw [mem_singleton_iff] at hp
  subst p
  exact (OnePoint.coe_ne_infty (F w) he.symm).elim
 ·rw [mem_singleton_iff] at hp hq
  exact hp.trans hq.symm
end J
section J
open Metric
lemma ajt {C:Set ℂ} (hC:IsClosed C) :
  IsClosed (((↑):ℂ->Sphere) '' C∪{OnePoint.infty}):=by
 have he:(((↑):ℂ->Sphere) '' C∪{OnePoint.infty})ᶜ =
   ((↑):ℂ->Sphere) '' Cᶜ:=by
  ext p
  cases p using OnePoint.rec with
  | infty=> simp
  | coe z=> simp only [mem_compl_iff,mem_union,OnePoint.coe_injective.mem_set_image,
    mem_singleton_iff,OnePoint.coe_ne_infty,or_false]
 rw [← isOpen_compl_iff,he]
 exact OnePoint.isOpen_image_coe.mpr hC.isOpen_compl
set_option maxHeartbeats 480000 in
lemma Rc
  {G:Set Sphere} (hG:IsOpen G) (a1:IsConnected G)
  (aL:OnePoint.infty∈G) :
  ∃ (R:ℝ) (D:ℕ->Set ℂ) (K:ℕ->Set Sphere),
   0<R∧(∀ n,IsOpen (D n))∧(∀ n,IsConnected (D n))∧Monotone D ∧
   (∀ n,K n=((↑):ℂ->Sphere) '' closure (D n)∪{OnePoint.infty}) ∧
   (∀ n,IsCompact (K n)∧K n⊆G) ∧
   (∀ n,((↑):ℂ->Sphere) '' D n∪{OnePoint.infty}⊆interior (K n)) ∧
   (⋃ n,((↑):ℂ->Sphere) '' D n∪{OnePoint.infty})=G ∧
   {z:ℂ | 2*R ≤ ‖z‖}⊆D 0 ∧
   ((((↑):ℂ->Sphere) '' ball 0 R)ᶜ)⊆G:=by
 let A:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' G
 have hA:IsOpen A:=hG.preimage OnePoint.continuous_coe
 have hAc:IsCompact Aᶜ:=((OnePoint.isOpen_iff_of_mem aL).mp hG).2
 obtain ⟨R,hR,hbound⟩:=hAc.isBounded.exists_pos_norm_lt
 have hext:{z:ℂ | R ≤ ‖z‖}⊆A:=by
  intro z hz
  by_contra hzA
  exact (not_lt_of_ge hz) (hbound z hzA)
 have hAn:A.Nonempty:=by
  refine ⟨(R:ℂ),hext ?_⟩
  change R ≤ ‖(R:ℂ)‖
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,le_refl]
 have aNs:IsConnected A:=⟨hAn,
  (zH a1.isPreconnected (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds aL))).1⟩
 obtain ⟨D,hDo,hDc,hDm,afD,aJS,afF⟩:=
  aA4 hA aNs hR hext
 let K:ℕ->Set Sphere:=fun n=>((↑):ℂ->Sphere) '' closure (D n)∪{OnePoint.infty}
 have hDG (n:ℕ):((↑):ℂ->Sphere) '' D n∪{OnePoint.infty}⊆G:=by
  rintro p (⟨z,hz,rfl⟩ | hp)
  ·exact afD n (subset_closure hz)
  ·exact mem_singleton_iff.mp hp ▸ aL
 have hDE (n:ℕ):{z:ℂ | 2*R ≤ ‖z‖}⊆D n:=
  afF.trans (hDm (Nat.zero_le n))
 refine ⟨R,D,K,hR,hDo,hDc,hDm,fun _=>rfl,?_,?_,?_,afF,?_⟩
 ·intro n
  refine ⟨(ajt isClosed_closure).isCompact,?_⟩
  rintro p (⟨z,hz,rfl⟩ | hp)
  ·exact afD n hz
  ·exact mem_singleton_iff.mp hp ▸ aL
 ·intro n
  apply interior_maximal ?_ (Nb (hDo n) (hDE n))
  exact union_subset_union_left _ (image_mono subset_closure)
 ·apply Subset.antisymm (iUnion_subset hDG)
  intro p hp
  cases p using OnePoint.rec with
  | infty=>exact mem_iUnion.mpr ⟨0,Or.inr rfl⟩
  | coe z =>
   have hz:z∈A:=hp
   obtain ⟨n,hn⟩:=mem_iUnion.mp (aJS.symm ▸ hz)
   exact mem_iUnion.mpr ⟨n,Or.inl ⟨z,hn,rfl⟩⟩
 ·intro p hp
  cases p using OnePoint.rec with
  | infty=>exact aL
  | coe z =>
   apply hext
   change R ≤ ‖z‖
   simpa only [OnePoint.coe_injective.mem_set_image,mem_compl_iff,mem_ball,
    dist_zero_right,not_lt] using hp
lemma auC (D:Set ℂ) :
  closure (((↑):ℂ->Sphere) '' D∪{OnePoint.infty}) =
   ((↑):ℂ->Sphere) '' closure D∪{OnePoint.infty}:=by
 apply Subset.antisymm
 ·exact closure_minimal (union_subset_union_left _ (image_mono subset_closure))
   (ajt isClosed_closure)
 ·apply union_subset
  ·exact (image_closure_subset_closure_image OnePoint.continuous_coe).trans
    (closure_mono subset_union_left)
  ·exact subset_union_right.trans subset_closure
lemma a0E
  {D:Set ℂ} (hD:IsConnected D) {R:ℝ}
  (hext:{z:ℂ | R ≤ ‖z‖}⊆D) :
  IsConnected (((↑):ℂ->Sphere) '' D∪{OnePoint.infty}):=by
 have AD: ¬ Bornology.IsBounded D:=by
  intro h
  have hc:=(isBounded_closedBall (x:=(0:ℂ)) (r:=R)).union h
  apply NormedSpace.unbounded_univ ℝ ℂ
  apply hc.subset
  intro z _
  by_cases hz: ‖z‖ ≤ R
  ·exact Or.inl (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  ·exact Or.inr (hext (le_of_lt (lt_of_not_ge hz)))
 have aL:=Wd AD
 apply (hD.image _ OnePoint.continuous_coe.continuousOn).subset_closure subset_union_left
 exact union_subset subset_closure (singleton_subset_iff.mpr aL)
lemma aBf
  {G S:Set Sphere} (hG:IsOpen G) (a1:IsConnected G)
  (aL:OnePoint.infty∈G) (hS:IsCompact S) (hSG:S⊆G) :
  ∃ P:Set Sphere,IsCompact P∧IsConnected P∧P⊆G ∧
   S⊆interior P∧OnePoint.infty∈interior P:=by
 obtain ⟨R,D,K,hR,hDo,hDc,hDm,aKC,hK,hDK,ay,hext,_⟩:=
  Rc hG a1 aL
 let U:ℕ->Set Sphere:=fun n=>((↑):ℂ->Sphere) '' D n∪{OnePoint.infty}
 have hUo (n:ℕ):IsOpen (U n):=
  Nb (hDo n) (hext.trans (hDm (Nat.zero_le n)))
 have hUm:Monotone U:=fun _ _ h=>union_subset_union_left _ (image_mono (hDm h))
 obtain ⟨n,hn⟩:=hS.elim_directed_cover U hUo
  (fun p hp=>ay.symm ▸ hSG hp) hUm.directed_le
 refine ⟨K n,(hK n).1,?_,(hK n).2,hn.trans (hDK n),hDK n (Or.inr rfl)⟩
 rw [aKC n,← auC]
 exact (a0E (hDc n)
  (hext.trans (hDm (Nat.zero_le n)))).closure
lemma axh {r:ℝ} (hr:0<r) :
 let Bh (r:ℝ) (z:ℂ):ℂ:=(r/max r ‖z‖) • z
 Continuous (Bh r):=by
 intro Bh
 apply (continuous_const.div (continuous_const.max continuous_norm) ?_).smul continuous_id
 intro z
 exact ne_of_gt (lt_of_lt_of_le hr (le_max_left _ _))
lemma Ym {r:ℝ} (hr:0<r) {z:ℂ} (hz: ‖z‖ ≤ r) :
 let Bh (r:ℝ) (z:ℂ):ℂ:=(r/max r ‖z‖) • z
 Bh r z=z:=by
 intro Bh
 simp only [Bh,max_eq_left hz,div_self hr.ne',one_smul]
lemma a6w {r:ℝ} (hr:0<r) {z:ℂ} (hz:r ≤ ‖z‖) :
 let Bh (r:ℝ) (z:ℂ):ℂ:=(r/max r ‖z‖) • z
 ‖Bh r z‖ = r:=by
 intro Bh
 have hn: ‖z‖ ≠ 0:=ne_of_gt (hr.trans_le hz)
 unfold Bh;rw [max_eq_right hz,norm_smul,Real.norm_eq_abs,
  abs_of_nonneg (div_nonneg hr.le (norm_nonneg z)),div_mul_cancel₀ _ hn]
lemma aYz
  {W:Set ℂ} (hW:IsOpen W) (aV:sphere (0:ℂ) 1⊆W) :
  ∃ δ:ℝ,0<δ ∧ ∀ r:ℝ,0<r->r<1->1 - r<δ-> sphere (0:ℂ) r⊆W:=by
 obtain ⟨δ,hδ,aq⟩:=(isCompact_sphere (0:ℂ) 1).exists_cthickening_subset_open hW aV
 refine ⟨δ,hδ,?_⟩
 intro r hr hr1 eb z hz
 have hzn: ‖z‖ = r:=mem_sphere_zero_iff_norm.mp hz
 let w:ℂ:=r⁻¹ • z
 have hwn: ‖w‖ = 1:=by
  simp only [w,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,hzn,
   inv_mul_cancel₀ hr.ne']
 have hzw:z=r • w:=by simp only [w,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
 apply aq
 apply mem_cthickening_of_dist_le z w δ (sphere (0:ℂ) 1)
  (mem_sphere_zero_iff_norm.mpr hwn)
 calc
  dist z w = ‖(r - 1) • w‖:=by rw [hzw,dist_eq_norm,sub_smul,one_smul]
  _=1 - r:=by rw [norm_smul,Real.norm_eq_abs,hwn,mul_one,abs_of_neg (sub_neg.mpr hr1)];ring
  _≤δ:=eb.le
set_option maxHeartbeats 480000 in
lemma a01 {W:Set ℂ} (hW:IsOpen W) (a1:IsPreconnected W) (aV:sphere (0:ℂ) 1⊆W) :
 IsPreconnected (W∩ball 0 1):=by
 let Bh (r:ℝ) (z:ℂ):ℂ:=(r/max r ‖z‖) • z
 have axh: ∀ {r:ℝ} (hr:0<r),Continuous (Bh r):=@axh
 have Ym: ∀ {r:ℝ} (hr:0<r) {z:ℂ} (hz: ‖z‖ ≤ r),Bh r z=z:=@Ym
 have a6w: ∀ {r:ℝ} (hr:0<r) {z:ℂ} (hz:r ≤ ‖z‖),‖Bh r z‖ = r:=@a6w
 obtain ⟨δ,hδ,om⟩:=aYz hW aV
 apply isPreconnected_of_forall_pair
 intro x hx y hy
 have hxn: ‖x‖ < 1:=by simpa only [mem_ball,dist_zero_right] using hx.2
 have hyn: ‖y‖ < 1:=by simpa only [mem_ball,dist_zero_right] using hy.2
 have ot:max (max ‖x‖ ‖y‖) (1 - δ)<1:=
  max_lt (max_lt hxn hyn) (by linarith)
 obtain ⟨r,ahw,Ux⟩:=exists_between ot
 have hxr: ‖x‖ < r:=(le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ahw)
 have hyr: ‖y‖ < r:=(le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt ahw)
 have hr:0<r:=(norm_nonneg x).trans_lt hxr
 have eb:1 - r<δ:=by linarith [le_max_right (max ‖x‖ ‖y‖) (1 - δ)]
 have bn:Bh r '' W⊆W∩ball 0 1:=by
  rintro _ ⟨z,hz,rfl⟩
  by_cases hzr: ‖z‖ ≤ r
  ·rw [Ym hr hzr]
   exact ⟨hz,by simpa only [mem_ball,dist_zero_right] using hzr.trans_lt Ux⟩
  ·have he:=a6w hr (le_of_lt (lt_of_not_ge hzr))
   exact ⟨om r hr Ux eb (mem_sphere_zero_iff_norm.mpr he),by
    simpa only [mem_ball,dist_zero_right,he] using Ux⟩
 refine ⟨Bh r '' W,bn,?_,?_,a1.image _ (axh hr).continuousOn⟩
 ·exact ⟨x,hx.1,Ym hr hxr.le⟩
 ·exact ⟨y,hy.1,Ym hr hyr.le⟩
lemma ajR {W:Set ℂ} (hW:IsOpen W) (a1:IsPreconnected W) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV:frontier (ag H)⊆W),IsPreconnected (W∩ag H):=by
 intro ag aV
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 have f0:IsPreconnected (H ⁻¹' W):=H.isPreconnected_preimage.mpr a1
 have hbd:sphere (0:ℂ) 1⊆H ⁻¹' W:=by
  intro z hz
  apply aV
  rw [l8]
  exact mem_image_of_mem _ hz
 have hi:=a01 (hW.preimage H.continuous) f0 hbd
 have he:H '' ((H ⁻¹' W)∩ball 0 1)=W∩ag H:=by
  rw [image_preimage_inter]
 exact he ▸ hi.image H H.continuous.continuousOn
end J
section J
open al
lemma a04 {G:Set Sphere} (hG:IsOpen G) (a1:IsPreconnected G) (aL:OnePoint.infty∈G) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV:((↑):ℂ->Sphere) '' frontier (ag H)⊆G),IsPreconnected (G∩(((↑):ℂ->Sphere) '' ag H)):=by
 intro ag aV
 let W:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' G
 have hW:IsPreconnected W:=(zH a1
  (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds aL))).1
 have hi:=ajR (hG.preimage OnePoint.continuous_coe) hW H
  (fun z hz=>aV (mem_image_of_mem _ hz))
 have he:((↑):ℂ->Sphere) '' (W∩ag H) =
   G∩(((↑):ℂ->Sphere) '' ag H):=image_preimage_inter _ _ _
 exact he ▸ hi.image _ OnePoint.continuous_coe.continuousOn
set_option maxHeartbeats 480000 in
lemma a7b {I:Type} [Finite I] (H J:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let iU {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,((↑):ℂ->Sphere) '' ag (H i))ᶜ
 ∀ (hd:Pairwise (Disjoint on fun i=>closure (ag (H i)))) {G:Set Sphere} (hG:IsOpen G) (a1:IsConnected G) (aL:OnePoint.infty∈G) (hKG:iU H⊆G) {f:Sphere->Sphere} (hf:ContinuousOn f G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hi:InjOn f G) (aV: ∀ i,f '' (((↑):ℂ->Sphere) '' frontier (ag (H i))) =
   ((↑):ℂ->Sphere) '' frontier (ag (J i))) (dm:(f '' iU H)ᶜ =
   ⋃ i,((↑):ℂ->Sphere) '' ag (J i)) (i:I),f '' (G∩(((↑):ℂ->Sphere) '' ag (H i))) ⊆
   ((↑):ℂ->Sphere) '' ag (J i):=by
 intro ag iU hd G hG a1 aL hKG f hf ho hi aV dm i
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 classical
 let S:Set Sphere:=G∩(((↑):ℂ->Sphere) '' ag (H i))
 let O:Set Sphere:=((↑):ℂ->Sphere) '' ag (J i)
 have hOo:IsOpen O:=OnePoint.isOpen_image_coe.mpr (b2 (J i))
 have zT:IsClosed (iU H):=
  (isOpen_iUnion fun j=>OnePoint.isOpen_image_coe.mpr (b2 (H j))).isClosed_compl
 have UH (j:I):((↑):ℂ->Sphere) '' frontier (ag (H j))⊆G:=by
  intro q hq
  apply hKG
  have hfq:q∈frontier (iU H):=by
   rw [zJ H hd]
   exact mem_iUnion.mpr ⟨j,hq⟩
  simpa only [zT.closure_eq] using frontier_subset_closure hfq
 have hS:IsPreconnected S:=
  a04 hG a1.isPreconnected aL (H i) (UH i)
 have agE:frontier O=((↑):ℂ->Sphere) '' frontier (ag (J i)):=
  qQ (J i)
 have cv:Disjoint (f '' S) (frontier O):=by
  apply Set.disjoint_left.mpr
  rintro q ⟨x,hx,rfl⟩ hq
  rw [agE,← aV i] at hq
  obtain ⟨y,hy,he⟩:=hq
  have hyx:y=x:=hi (UH i hy) hx.1 he
  rw [hyx] at hy
  obtain ⟨z,hz,hez⟩:=hy
  obtain ⟨w,hw,hew⟩:=hx.2
  have hwz:w=z:=OnePoint.coe_injective (hew.trans hez.symm)
  exact hz.2 ((b2 (H i)).interior_eq.symm ▸ (hwz ▸ hw))
 obtain ⟨z,hz⟩:=(pw (H i)).nonempty
 let x:Sphere:=(z:Sphere)
 have p0:x∈((↑):ℂ->Sphere) '' frontier (ag (H i)):=⟨z,hz,rfl⟩
 let B:Set Sphere:=⋃ j:{j:I // j≠i},ba (H j)
 have RE:IsClosed B:=isClosed_iUnion_of_finite fun j =>
  (p5 (H j)).isClosed
 have hxB:x∉B:=by
  intro h
  obtain ⟨j,w,hw,he⟩:=mem_iUnion.mp h
  have hwz:w=z:=OnePoint.coe_injective he
  exact Set.disjoint_left.mp (hd j.property.symm) (frontier_subset_closure hz) (hwz ▸ hw)
 let N:Set Sphere:=G∩Bᶜ
 have hN:IsOpen N:=hG.inter RE.isOpen_compl
 have hxN:x∈N:=⟨UH i p0,hxB⟩
 have hfN:IsOpen (f '' N):=ho _ hN inter_subset_left
 have aO9:f x∈frontier O:=by
  rw [agE,← aV i]
  exact mem_image_of_mem _ p0
 obtain ⟨y,hyN,hyO⟩:=mem_closure_iff_nhds.mp (frontier_subset_closure aO9)
  (f '' N) (hfN.mem_nhds (mem_image_of_mem _ hxN))
 obtain ⟨w,hwN,rfl⟩:=hyN
 have hwK:w∉iU H:=by
  intro hw
  have dd:f w∈(f '' iU H)ᶜ:=by
   rw [dm]
   exact mem_iUnion.mpr ⟨i,hyO⟩
  exact dd (mem_image_of_mem _ hw)
 have hwS:w∈S:=by
  refine ⟨hwN.1,?_⟩
  have hwU:w ∈ ⋃ j,((↑):ℂ->Sphere) '' ag (H j):=not_not.mp hwK
  obtain ⟨j,v,hv,he⟩:=mem_iUnion.mp hwU
  by_cases hji:j=i
  ·exact hji ▸ ⟨v,hv,he⟩
  ·exact (hwN.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,v,subset_closure hv,he⟩)).elim
 have kx:(f '' S∩O).Nonempty:=⟨f w,mem_image_of_mem _ hwS,hyO⟩
 have ay:f '' S⊆O∪(closure O)ᶜ:=by
  intro q hq
  by_cases hqo:q∈O
  ·exact Or.inl hqo
  ·right
   intro hqc
   exact Set.disjoint_left.mp cv hq ⟨hqc,by
    simpa only [hOo.interior_eq] using hqo⟩
 exact (hS.image f (hf.mono inter_subset_left)).subset_left_of_subset_union
  hOo isClosed_closure.isOpen_compl
  (Set.disjoint_left.mpr fun _ h₁ h₂=>h₂ (subset_closure h₁)) ay kx
lemma a7a {I:Type} [Finite I] (H J:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let iU {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,((↑):ℂ->Sphere) '' ag (H i))ᶜ
 ∀ (hd:Pairwise (Disjoint on fun i=>closure (ag (H i)))) (hJd:Pairwise (Disjoint on fun i=>closure (ag (J i)))) {G:Set Sphere} (hG:IsOpen G) (a1:IsConnected G) (aL:OnePoint.infty∈G) (hKG:iU H⊆G) {f:Sphere->Sphere} (hf:ContinuousOn f G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hi:InjOn f G) (aV: ∀ i,f '' (((↑):ℂ->Sphere) '' frontier (ag (H i))) =
   ((↑):ℂ->Sphere) '' frontier (ag (J i))) (dm:(f '' iU H)ᶜ =
   ⋃ i,((↑):ℂ->Sphere) '' ag (J i)) (i:I),f '' (G∩(((↑):ℂ->Sphere) '' ag (H i))) =
   f '' G∩(((↑):ℂ->Sphere) '' ag (J i)):=by
 intro ag iU hd hJd G hG a1 aL hKG f hf ho hi aV dm i
 have ahz:=a7b H J hd hG a1 aL hKG hf ho hi aV dm
 apply Subset.antisymm
 ·rintro _ ⟨x,hx,rfl⟩
  exact ⟨mem_image_of_mem _ hx.1,ahz i (mem_image_of_mem _ hx)⟩
 ·rintro y ⟨⟨x,hx,rfl⟩,hy⟩
  have aRg:x∉iU H:=by
   intro hxK
   have hnot:f x∈(f '' iU H)ᶜ:=by
    rw [dm]
    exact mem_iUnion.mpr ⟨i,hy⟩
   exact hnot (mem_image_of_mem _ hxK)
  obtain ⟨j,hj⟩:=mem_iUnion.mp (not_not.mp aRg)
  have hj':=ahz j (mem_image_of_mem f ⟨hx,hj⟩)
  have hji:j=i:=by
   by_contra hne
   exact Set.disjoint_left.mp (rC J hJd hne)
    (by obtain ⟨z,hz,he⟩:=hj';exact ⟨z,subset_closure hz,he⟩)
    (by obtain ⟨z,hz,he⟩:=hy;exact ⟨z,subset_closure hz,he⟩)
  exact ⟨x,⟨hx,hji ▸ hj⟩,rfl⟩
end J
lemma IH
  {C:ℕ->Set Sphere} (au: ∀ n,IsClosed (C n))
  (bY:Antitone C) {O:Set Sphere} (hO:IsOpen O)
  (aq:(⋂ n,C n)⊆O): ∃ n,C n⊆O:=by
 obtain ⟨n,hn⟩:=hO.isClosed_compl.isCompact.elim_directed_family_closed C au
  (disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr aq)) bY.directed_ge
 exact ⟨n,disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hn)⟩
lemma WD
  {C:ℕ->Set Sphere} (au: ∀ n,IsClosed (C n))
  (a1: ∀ n,IsConnected (C n)) (bY:Antitone C) :
  IsConnected (⋂ n,C n):=by
 refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
  (fun n=>bY (Nat.le_succ n)) (fun n=>(a1 n).nonempty)
  (au 0).isCompact au,?_⟩
 rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter au)]
 intro a b ha hb hab av
 obtain ⟨u,v,hu,hv,hau,hbv,huv⟩:=normal_separation ha hb av
 obtain ⟨n,hn⟩:=IH au bY (hu.union hv)
  (hab.trans (union_subset_union hau hbv))
 rcases (a1 n).isPreconnected.subset_or_subset hu hv huv hn with aQ3 | aQ4
 ·left
  exact Disjoint.left_le_of_le_sup_right hab
   (huv.mono ((iInter_subset C n).trans aQ3) hbv)
 ·right
  exact (huv.symm.mono ((iInter_subset C n).trans aQ4) hau).left_le_of_le_sup_left hab
lemma Qi
  {I:Type} [Finite I] {E:Set Sphere}
  (C:I->Set Sphere) (hC: ∀ i,IsClosed (C i))
  (av:Pairwise (Disjoint on C)) (ay:E ⊆ ⋃ i,C i)
  {i:I} {p:Sphere} (hp:p∈E) (hpi:p∈C i) :
  connectedComponentIn E p⊆C i:=by
 classical
 let R:Set Sphere:=⋃ j:{j:I // j≠i},C j
 have hR:IsClosed R:=isClosed_iUnion_of_finite (fun j=>hC j)
 have hCR:Disjoint (C i) R:=by
  apply Set.disjoint_left.mpr
  rintro x hx hxR
  obtain ⟨j,hj⟩:=mem_iUnion.mp hxR
  exact Set.disjoint_left.mp (av j.property.symm) hx hj
 have Aa:E⊆C i∪R:=by
  intro x hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp (ay hx)
  by_cases hji:j=i
  ·exact Or.inl (hji ▸ hj)
  ·exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
 rcases isPreconnected_iff_subset_of_disjoint_closed.mp
   (isPreconnected_connectedComponentIn (F:=E) (x:=p))
   (C i) R (hC i) hR ((connectedComponentIn_subset _ _).trans Aa)
   (by rw [hCR.inter_eq,inter_empty]) with h | h
 ·exact h
 ·exact fun _ _=>(Set.disjoint_left.mp hCR hpi (h (mem_connectedComponentIn hp))).elim
lemma Qg
  {I:ℕ->Type} [∀ n,Finite (I n)] {E:Set Sphere}
  (C:(n:ℕ)->I n->Set Sphere) (b:(n:ℕ)->I n)
  (au: ∀ n i,IsClosed (C n i))
  (a1: ∀ n,IsConnected (C n (b n)))
  (av: ∀ n,Pairwise (Disjoint on C n))
  (ay: ∀ n,E ⊆ ⋃ i,C n i)
  (bY:Antitone (fun n=>C n (b n)))
  (bR:(⋂ n,C n (b n))⊆E)
  {p:Sphere} (hp:p ∈ ⋂ n,C n (b n)) :
  connectedComponentIn E p = ⋂ n,C n (b n):=by
 apply Subset.antisymm
 ·apply subset_iInter
  intro n
  exact Qi (C n) (au n)
   (av n) (ay n) (bR hp) (mem_iInter.mp hp n)
 ·exact (WD (fun n=>au n (b n)) a1
   bY).isPreconnected.subset_connectedComponentIn hp bR
section J
open al
set_option maxHeartbeats 480000 in
lemma ab9 {I:ℕ->Type} [∀ n,Finite (I n)] (H:(n:ℕ)->I n->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (hd: ∀ n,Pairwise (Disjoint on fun i=>closure (ag (H n i)))) (A:ℕ->Set Sphere) {V:Set Sphere} (hA: ∀ n,(A n)ᶜ = ⋃ i,((↑):ℂ->Sphere) '' ag (H n i)) (gf: ∀ n,A n⊆interior (A (n+1))) (ay:(⋃ n,A n)=V) {p:Sphere} (hp:p∈Vᶜ),∃ b:(n:ℕ)->I n,
   connectedComponentIn Vᶜ p = ⋂ n,ba (H n (b n)) ∧
   (∀ n,ba (H (n+1) (b (n+1))) ⊆
    ((↑):ℂ->Sphere) '' ag (H n (b n))) ∧
   ∀ n,connectedComponentIn Vᶜ p ⊆
    ((↑):ℂ->Sphere) '' ag (H n (b n)):=by
 intro ag ba hd A V hA gf ay p hp
 let iU {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,((↑):ℂ->Sphere) '' ag (H i))ᶜ
 classical
 have hAV (n:ℕ):A n⊆V:=by rw [← ay];exact subset_iUnion A n
 have hAe (n:ℕ):A n=iU (H n):=by
  apply compl_injective
  simpa only [iU,compl_compl] using hA n
 have mE (n:ℕ) (i:I n):ba (H n i)⊆(interior (A n))ᶜ:=by
  rw [hAe n,uE]
  intro q hq CZ
  exact CZ (mem_iUnion.mpr ⟨i,hq⟩)
 have Lv (n:ℕ) (i:I n):IsClosed (ba (H n i)):=
  (p5 (H n i)).isClosed
 have hCd (n:ℕ):Pairwise (Disjoint on fun i=>ba (H n i)):=
  rC (H n) (hd n)
 have RH (n:ℕ):Vᶜ ⊆ ⋃ i,ba (H n i):=by
  intro q hq
  have hqa:q∈(A n)ᶜ:=fun h=>hq (hAV n h)
  obtain ⟨i,z,hz,rfl⟩:=mem_iUnion.mp (hA n ▸ hqa)
  exact mem_iUnion.mpr ⟨i,z,subset_closure hz,rfl⟩
 have Uf (n:ℕ): ∃ i:I n,p∈((↑):ℂ->Sphere) '' ag (H n i):=by
  have hpa:p∈(A n)ᶜ:=fun h=>hp (hAV n h)
  exact mem_iUnion.mp (hA n ▸ hpa)
 choose b hb using Uf
 have hpb (n:ℕ):p∈ba (H n (b n)):=by
  obtain ⟨z,hz,he⟩:=hb n
  exact ⟨z,subset_closure hz,he⟩
 have bh (n:ℕ):ba (H (n+1) (b (n+1)))⊆(A n)ᶜ:=by
  intro q hq hqa
  exact mE (n+1) (b (n+1)) hq (gf n hqa)
 have bY (n:ℕ):ba (H (n+1) (b (n+1))) ⊆
   ((↑):ℂ->Sphere) '' ag (H n (b n)):=by
  have aq:ba (H (n+1) (b (n+1))) ⊆
    ⋃ i,ba (H n i):=by
   intro q hq
   obtain ⟨i,z,hz,rfl⟩:=mem_iUnion.mp (hA n ▸ bh n hq)
   exact mem_iUnion.mpr ⟨i,z,subset_closure hz,rfl⟩
  have q4:=Qi
   (fun i=>ba (H n i)) (Lv n) (hCd n) aq (hpb (n+1)) (hpb n)
  have vC:=(AY (H (n+1) (b (n+1)))).subset_connectedComponentIn
   (hpb (n+1)) (Subset.refl _)
  intro q hq
  have aSl:=q4 (vC hq)
  obtain ⟨i,z,hz,he⟩:=mem_iUnion.mp (hA n ▸ bh n hq)
  have hqi:q∈ba (H n i):=⟨z,subset_closure hz,he⟩
  by_cases hi:i=b n
  ·exact hi ▸ ⟨z,hz,he⟩
  ·exact (Set.disjoint_left.mp (hCd n hi) hqi aSl).elim
 have cV:Antitone (fun n=>ba (H n (b n))):=by
  apply antitone_nat_of_succ_le
  intro n q hq
  obtain ⟨z,hz,he⟩:=bY n hq
  exact ⟨z,subset_closure hz,he⟩
 have bR:(⋂ n,ba (H n (b n)))⊆Vᶜ:=by
  intro q hq hqV
  obtain ⟨n,hn⟩:=mem_iUnion.mp (ay.symm ▸ hqV)
  exact bh n (mem_iInter.mp hq (n+1)) hn
 have he:=Qg
  (fun n i=>ba (H n i)) b Lv
  (fun n=>⟨⟨p,hpb n⟩,AY (H n (b n))⟩)
  hCd RH cV bR (mem_iInter.mpr hpb)
 refine ⟨b,he,bY,?_⟩
 intro n
 rw [he]
 exact (iInter_subset _ (n+1)).trans (bY n)
lemma DG {G:Set Sphere} {f:Sphere->Sphere} (hi:InjOn f G) (H₀ H₁ J₀ J₁:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (xJ:((↑):ℂ->Sphere) '' frontier (ag H₁)⊆G) (aV:f '' (((↑):ℂ->Sphere) '' frontier (ag H₁)) =
   ((↑):ℂ->Sphere) '' frontier (ag J₁)) (dR:f '' (G∩(((↑):ℂ->Sphere) '' ag H₀)) =
   f '' G∩(((↑):ℂ->Sphere) '' ag J₀)),(ba H₁⊆((↑):ℂ->Sphere) '' ag H₀) ↔
   (ba J₁⊆((↑):ℂ->Sphere) '' ag J₀):=by
 intro ag ba xJ aV dR
 constructor
 ·intro aq
  apply image_mono
  apply EW J₁ J₀
  intro z hz
  have aVx:(z:Sphere)∈f '' (((↑):ℂ->Sphere) '' frontier (ag H₁)):=by
   rw [aV]
   exact mem_image_of_mem _ hz
  obtain ⟨x,hx,hfx⟩:=aVx
  have U9:x∈ba H₁:=by
   obtain ⟨w,hw,rfl⟩:=hx
   exact ⟨w,frontier_subset_closure hw,rfl⟩
  have aUS:f x∈f '' G∩(((↑):ℂ->Sphere) '' ag J₀):=by
   rw [← dR]
   exact mem_image_of_mem _ ⟨xJ hx,aq U9⟩
  have aVI:(z:Sphere)∈((↑):ℂ->Sphere) '' ag J₀:=hfx ▸ aUS.2
  exact OnePoint.coe_injective.mem_set_image.mp aVI
 ·intro aq
  apply image_mono
  apply EW H₁ H₀
  intro z hz
  have hzG:=xJ (mem_image_of_mem _ hz)
  have i1:f (z:Sphere)∈((↑):ℂ->Sphere) '' frontier (ag J₁):=by
   rw [← aV]
   exact mem_image_of_mem _ (mem_image_of_mem _ hz)
  have Hp:f (z:Sphere)∈ba J₁:=by
   obtain ⟨w,hw,he⟩:=i1
   exact ⟨w,frontier_subset_closure hw,he⟩
  have Hr:f (z:Sphere)∈f '' (G∩(((↑):ℂ->Sphere) '' ag H₀)):=by
   rw [dR]
   exact ⟨mem_image_of_mem _ hzG,aq Hp⟩
  obtain ⟨w,hw,he⟩:=Hr
  have hwz:w=(z:Sphere):=hi hw.1 hzG he
  exact OnePoint.coe_injective.mem_set_image.mp (hwz ▸ hw.2)
lemma auH {G:Set Sphere} {f:Sphere->Sphere} (H J:ℕ->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (dR: ∀ j,f '' (G∩(((↑):ℂ->Sphere) '' ag (H j))) =
   f '' G∩(((↑):ℂ->Sphere) '' ag (J j))) {q p:Sphere} (hq: ∀ j,q∈((↑):ℂ->Sphere) '' ag (H j)) {x:ℕ->Sphere} (hx:Tendsto x atTop (𝓝 q)) (hxG: ∀ᶠ n in atTop,x n∈G) (hy:Tendsto (f∘x) atTop (𝓝 p)),p ∈ ⋂ j,ba (J j):=by
 intro ag ba dR q p hq x hx hxG hy
 apply mem_iInter.mpr
 intro j
 have oo: ∀ᶠ n in atTop,x n∈((↑):ℂ->Sphere) '' ag (H j):=
  hx.eventually ((OnePoint.isOpen_image_coe.mpr (b2 (H j))).mem_nhds (hq j))
 apply (p5 (J j)).isClosed.mem_of_tendsto hy
 filter_upwards [oo,hxG] with n hn hnG
 have hfn:f (x n)∈f '' G∩(((↑):ℂ->Sphere) '' ag (J j)):=by
  rw [← dR j]
  exact mem_image_of_mem _ ⟨hnG,hn⟩
 obtain ⟨z,hz,he⟩:=hfn.2
 exact ⟨z,subset_closure hz,he⟩
lemma auG {G:Set Sphere} {f:Sphere->Sphere} (H J:ℕ->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (dR: ∀ j,f '' (G∩(((↑):ℂ->Sphere) '' ag (H j))) =
   f '' G∩(((↑):ℂ->Sphere) '' ag (J j))) {q p p₀:Sphere} (hq: ∀ j,q∈((↑):ℂ->Sphere) '' ag (H j)) (ij:connectedComponentIn (f '' G)ᶜ p₀ = ⋂ j,ba (J j)) {x:ℕ->Sphere} (hx:Tendsto x atTop (𝓝 q)) (hxG: ∀ᶠ n in atTop,x n∈G) (hy:Tendsto (f∘x) atTop (𝓝 p)),p∈connectedComponentIn (f '' G)ᶜ p₀:=by
 intro ag ba dR q p p₀ hq ij x hx hxG hy
 rw [ij]
 exact auH H J dR hq hx hxG hy
lemma ajY {I:ℕ->Type} (C:(n:ℕ)->I n->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (hd: ∀ n,Pairwise (Disjoint on fun i=>closure (ag (C n i)))) {b d:(n:ℕ)->I n} {x:Sphere} (hb:x ∈ ⋂ n,ba (C n (b n))) (hd':x ∈ ⋂ n,ba (C n (d n))),b=d:=by
 intro ag ba hd b d x hb hd'
 funext n
 by_contra hne
 exact Set.disjoint_left.mp (rC (C n) (hd n) hne)
  (mem_iInter.mp hb n) (mem_iInter.mp hd' n)
end J
section J
open Metric
lemma If (H:ℂ ≃ₜ ℂ) {r:ℝ} (hr:0<r) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 ag (Ca H r hr)=H '' ball (0:ℂ) r:=by
 intro ag Ca
 change (fun z:ℂ=>H ((r:ℂ)*z)) '' ball 0 1=H '' ball 0 r
 rw [← image_image]
 congr 1
 change (fun z:ℂ=>r • z) '' ball 0 1=ball 0 r
 exact smul_unitBall_of_pos (E:=ℂ) hr
set_option maxHeartbeats 480000 in
lemma Ck (H:ℂ ≃ₜ ℂ) (J:ℕ->ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (γn:ℕ->Circle->ℂ) (hγ:Continuous γ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:range γ=frontier (ag H)) (uk: ∀ᶠ n in atTop,range (γn n)=frontier (ag (J n))) (br:TendstoUniformly γn γ atTop) {O:Set ℂ} (hO:IsOpen O) (hHO:closure (ag H)⊆O),∀ᶠ n in atTop,closure (ag (J n))⊆O:=by
 intro ag a5 uk br O hO hHO
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 obtain ⟨r,hr,hrO,_⟩:=Q0
  (fun _:Unit=>H) (by intro i j hij;exact (hij (Subsingleton.elim _ _)).elim)
  (fun _=>O) (fun _=>hO) (fun _=>hHO)
 let K:=Ca H (r Unit.unit) (by linarith [hr Unit.unit])
 have hK:ag K=H '' ball (0:ℂ) (r Unit.unit):=
  If H (by linarith [hr Unit.unit])
 have xX:range γ⊆ag K:=by
  rw [a5,l8,hK]
  apply image_mono
  intro z hz
  simpa only [mem_ball,mem_sphere,dist_zero_right] using
   (show ‖z‖ < r Unit.unit by
    have hz': ‖z‖ = 1:=mem_sphere_zero_iff_norm.mp hz
    linarith [hr Unit.unit])
 obtain ⟨δ,hδ,VD⟩:=(isCompact_range hγ).exists_thickening_subset_open
  (b2 K) xX
 have iW:=Metric.tendstoUniformly_iff.mp br δ hδ
 filter_upwards [iW,uk] with n hn TZ
 apply (EW (J n) K ?_).trans
  (show ag K⊆O by
   rw [hK]
   exact (image_mono ball_subset_closedBall).trans (hrO Unit.unit))
 rw [← TZ]
 rintro _ ⟨t,rfl⟩
 apply VD
 apply mem_thickening_iff.mpr
 exact ⟨γ t,mem_range_self t,by simpa only [dist_comm] using hn t⟩
lemma a5w (H:ℂ ≃ₜ ℂ) (J:ℕ->ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (γn:ℕ->Circle->ℂ) (hγ:Continuous γ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:range γ=frontier (ag H)) (uk: ∀ᶠ n in atTop,range (γn n)=frontier (ag (J n))) (br:TendstoUniformly γn γ atTop) {z:ℂ} {zn:ℕ->ℂ} (hz:Tendsto zn atTop (𝓝 z)) (hzn: ∀ᶠ n in atTop,zn n∈closure (ag (J n))),z∈closure (ag H):=by
 intro ag a5 uk br z zn hz hzn
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 by_contra hnot
 have bu:1 < ‖H.symm z‖:=by
  have hn:H.symm z∉closedBall (0:ℂ) 1:=by
   intro h
   apply hnot
   rw [qB]
   exact ⟨H.symm z,h,H.apply_symm_apply z⟩
  simpa only [mem_closedBall,dist_zero_right,not_le] using hn
 obtain ⟨r,hr,hrz⟩:=exists_between bu
 let K:=Ca H r (by linarith)
 have hK:ag K=H '' ball (0:ℂ) r:=If H (by linarith)
 have hHK:closure (ag H)⊆ag K:=by
  rw [qB,hK]
  exact image_mono (closedBall_subset_ball hr)
 have oo:=Ck H J γ γn hγ a5 uk br
  (b2 K) hHK
 have hzK:z∈closure (ag K):=
  isClosed_closure.mem_of_tendsto hz (by
   filter_upwards [oo,hzn] with n hn hnz
   exact subset_closure (hn hnz))
 rw [hK,← H.image_closure,closure_ball 0 (by linarith:r≠0)] at hzK
 obtain ⟨w,hw,hwz⟩:=hzK
 have hw':w=H.symm z:=H.injective (hwz.trans (H.apply_symm_apply z).symm)
 have aUz: ‖H.symm z‖ ≤ r:=by simpa only [hw',mem_closedBall,dist_zero_right] using hw
 exact (not_le_of_gt hrz) aUz
end J
section J
open Metric al
lemma a1S (H:ℂ ≃ₜ ℂ) (J:ℕ->ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (γn:ℕ->Circle->ℂ) (hγ:Continuous γ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:range γ=frontier (ag H)) (uk: ∀ᶠ n in atTop,range (γn n)=frontier (ag (J n))) (br:TendstoUniformly γn γ atTop) {c:ℕ->ℂ} {r:ℕ->ℝ} {c₀:ℂ} {r₀:ℝ} (hr: ∀ n,0≤r n) (pk:0≤r₀) (hc:Tendsto c atTop (𝓝 c₀)) (q6:Tendsto r atTop (𝓝 r₀)) (UT: ∀ᶠ n in atTop,closedBall (c n) (r n)⊆closure (ag (J n))),closedBall c₀ r₀⊆closure (ag H):=by
 intro ag a5 uk br c r c₀ r₀ hr pk hc q6 UT
 intro z hz
 rw [zh pk c₀] at hz
 obtain ⟨u,hu,rfl⟩:=hz
 apply a5w H J γ γn hγ a5 uk br
  (hc.add (q6.smul_const u))
 filter_upwards [UT] with n hn
 apply hn
 rw [zh (hr n) (c n)]
 exact mem_image_of_mem _ hu
lemma Ee {f:Sphere->Sphere} {γ:Circle->ℂ} {H L:ℂ ≃ₜ ℂ} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hγ:frontier (ag H)=range γ) (hb:f '' (((↑):ℂ->Sphere) '' frontier (ag H)) =
  ((↑):ℂ->Sphere) '' frontier (ag L)) (aH: ∀ t,f ((γ t:ℂ):Sphere)≠OnePoint.infty),range (fun t=>finiteCoord (f ((γ t:ℂ):Sphere)))=frontier (ag L):=by
 intro ag hγ hb aH
 apply OnePoint.coe_injective.image_injective
 rw [← hb,hγ,image_image,← range_comp,← range_comp]
 congr 1
 funext t
 exact ln (aH t)
end J
section J
open al
open scoped ContDiff
lemma Qo {Y:Type} [TopologicalSpace Y] {w:(ℝ × ℝ)->Y} {z:ℂ} (hw:ContinuousAt w (Complex.equivRealProdCLM z)) :
 let cw {Y:Type} (w:(ℝ × ℝ)->Y) (p:Sphere):Y:=
  w (Complex.equivRealProdCLM (finiteCoord p))
 ContinuousAt (cw w) (z:Sphere):=by
 intro cw
 apply OnePoint.continuousAt_coe.mpr
 have heq:cw w∘((↑):ℂ->Sphere) =
   w∘Complex.equivRealProdCLM:=by
  funext x
  simp only [cw,comp_apply,fP]
 rw [heq]
 exact hw.comp Complex.equivRealProdCLM.continuous.continuousAt
lemma bgg {T:ℂ ≃ₜ ℂ} {w:(ℝ × ℝ)->ℝ} {F:(ℝ × ℝ)->UnitAddCircle} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 let cw {Y:Type} (w:(ℝ × ℝ)->Y) (p:Sphere):Y:=
  w (Complex.equivRealProdCLM (finiteCoord p))
 ∀ (ed: ∀ᶠ x in 𝓝ˢ (frontier (de T)),
   (w x:UnitAddCircle)=F x),∀ᶠ q in 𝓝ˢ (((↑):ℂ->Sphere) '' frontier (ag T)),
   ((cw w q:ℝ):UnitAddCircle)=cw F q:=by
 intro ag de cw ed
 have qP: ∀ (H:ℂ ≃ₜ ℂ),frontier (de H)=Complex.equivRealProdCLM '' frontier (ag H):=@qP
 apply eventually_nhdsSet_iff_forall.mpr
 rintro q ⟨z,hz,rfl⟩
 have gd:Complex.equivRealProdCLM z∈frontier (de T):=by
  rw [qP]
  exact mem_image_of_mem _ hz
 have hp:=eventually_nhdsSet_iff_forall.mp ed _ gd
 have hc:=Qo (w:=id) (z:=z) continuousAt_id
 exact hc.tendsto hp
lemma ZB (w:(ℝ × ℝ)->ℝ) (fi:Sphere->Sphere) :
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 let cw {Y:Type} (w:(ℝ × ℝ)->Y) (p:Sphere):Y:=
  w (Complex.equivRealProdCLM (finiteCoord p))
 (cw w∘fi)∘((↑):ℂ->Sphere) =
   (w∘bo fi)∘Complex.equivRealProdCLM:=by
 intro bo cw
 funext z
 simp only [cw,bo,comp_apply,
  ContinuousLinearEquiv.symm_apply_apply]
end J
section J
open scoped ComplexConjugate
lemma aIy (a b c d z:ℂ) :
  ‖((Complex.normSq a - Complex.normSq c:ℝ):ℂ)*z+(conj a*b - conj c*d)‖ ^ 2 -
   ‖a*d - b*c‖ ^ 2 =
   (Complex.normSq a - Complex.normSq c)*(‖a*z+b‖ ^ 2 - ‖c*z+d‖ ^ 2):=by
 simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
  Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
  Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
 ring
end J
section J
open scoped ComplexConjugate Classical
set_option maxHeartbeats 480000 in
lemma aIx
  (a b c d:ℂ) (hA:0<Complex.normSq a - Complex.normSq c) :
  {z:ℂ | ‖a*z+b‖ ≤ ‖c*z+d‖} =
   Metric.closedBall (-(conj a*b - conj c*d)/((Complex.normSq a - Complex.normSq c:ℝ):ℂ))
    (‖a*d - b*c‖ / (Complex.normSq a - Complex.normSq c)):=by
 let A:ℝ:=Complex.normSq a - Complex.normSq c
 let B:ℂ:=conj a*b - conj c*d
 have hA':0<A:=hA
 have hAc:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
 have hnA: ‖(A:ℂ)‖ = A:=by
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA']
 ext z
 change ‖a*z+b‖ ≤ ‖c*z+d‖ ↔ dist z (-B/(A:ℂ)) ≤ ‖a*d - b*c‖ / A
 have he:(A:ℂ)*z+B=(A:ℂ)*(z - -B/(A:ℂ)):=by field_simp;ring
 have hid:=aIy a b c d z
 change ‖(A:ℂ)*z+B‖ ^ 2 - ‖a*d - b*c‖ ^ 2 =
  A*(‖a*z+b‖ ^ 2 - ‖c*z+d‖ ^ 2) at hid
 have bu: ‖(A:ℂ)*z+B‖ = A*dist z (-B/(A:ℂ)):=by
  rw [he,norm_mul,hnA,dist_eq_norm]
 rw [le_div_iff₀ hA,mul_comm (dist z (-B/(A:ℂ))) A,← bu]
 constructor
 ·intro h
  have hsq: ‖a*z+b‖ ^ 2 ≤ ‖c*z+d‖ ^ 2:=
   (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hp:=mul_nonpos_of_nonneg_of_nonpos hA'.le (sub_nonpos.mpr hsq)
  linarith
 ·intro h
  have hsq: ‖(A:ℂ)*z+B‖ ^ 2 ≤ ‖a*d - b*c‖ ^ 2:=
   (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  have aN8: ‖a*z+b‖ ^ 2 ≤ ‖c*z+d‖ ^ 2:=by nlinarith [hA']
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp aN8
end J
section J
open scoped ComplexConjugate
lemma a5R (M:Mobius) (z:ℂ) :
  M • (z:Sphere)∈((↑):ℂ->Sphere) '' Metric.closedBall 0 1 ↔
   ‖M 0 0*z+M 0 1‖ ≤ ‖M 1 0*z+M 1 1‖:=by
 have iA:M 0 0*M 1 1 - M 0 1*M 1 0≠0:=by
  simpa only [Matrix.det_fin_two] using M.det_ne_zero
 by_cases iJ:M 1 0*z+M 1 1=0
 ·have aRk:M 0 0*z+M 0 1≠0:=by
   intro hn
   apply iA
   calc
    M 0 0*M 1 1 - M 0 1*M 1 0 =
     M 0 0*(M 1 0*z+M 1 1) - M 1 0*(M 0 0*z+M 0 1):=by ring
    _=0:=by rw [iJ,hn];ring
  simp only [OnePoint.smul_some_eq_ite,iJ,ite_true,OnePoint.infty_notMem_image_coe,
   norm_zero,norm_le_zero_iff,aRk]
 ·rw [OnePoint.smul_some_eq_ite,if_neg iJ,
   OnePoint.coe_injective.mem_set_image,Metric.mem_closedBall,dist_zero_right,
   norm_div,div_le_one (norm_pos_iff.mpr iJ)]
lemma a5Q (M:Mobius)
  (aL:M • (OnePoint.infty:Sphere)∉((↑):ℂ->Sphere) '' Metric.closedBall 0 1) :
  0<Complex.normSq (M 0 0) - Complex.normSq (M 1 0):=by
 have iA:M 0 0*M 1 1 - M 0 1*M 1 0≠0:=by
  simpa only [Matrix.det_fin_two] using M.det_ne_zero
 by_cases hc:M 1 0=0
 ·have ha:M 0 0≠0:=by
   intro ha
   apply iA
   simp only [ha,hc,zero_mul,mul_zero,sub_zero]
  rw [hc,Complex.normSq_zero,sub_zero]
  exact Complex.normSq_pos.mpr ha
 ·rw [OnePoint.smul_infty_eq_ite,if_neg hc,
   OnePoint.coe_injective.mem_set_image,Metric.mem_closedBall,dist_zero_right,
   norm_div,not_le] at aL
  have hn: ‖M 1 0‖ < ‖M 0 0‖:=by
   simpa only [one_mul] using (lt_div_iff₀ (norm_pos_iff.mpr hc)).mp aL
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (M 1 0)]
lemma a08
  {K:Set Sphere} (hK:IsRoundClosedDisk K) (aL:OnePoint.infty∉K) :
  ∃ (c:ℂ) (r:ℝ),0<r∧K=((↑):ℂ->Sphere) '' Metric.closedBall c r:=by
 obtain ⟨M,rfl⟩:=hK
 let N:Mobius:=M⁻¹
 let S:Set Sphere:=((↑):ℂ->Sphere) '' Metric.closedBall 0 1
 have bw (p:Sphere):p∈(fun q:Sphere=>M • q) '' S ↔ N • p∈S:=by
  constructor
  ·rintro ⟨q,hq,rfl⟩
   simpa only [N,inv_smul_smul] using hq
  ·intro hp
   exact ⟨N • p,hp,smul_inv_smul M p⟩
 have Sa:N • (OnePoint.infty:Sphere)∉S:=by
  intro h
  exact aL ((bw _).mpr h)
 have hA:=a5Q N Sa
 have iA:N 0 0*N 1 1 - N 0 1*N 1 0≠0:=by
  simpa only [Matrix.det_fin_two] using N.det_ne_zero
 let c:ℂ:=-(conj (N 0 0)*N 0 1 - conj (N 1 0)*N 1 1) /
  ((Complex.normSq (N 0 0) - Complex.normSq (N 1 0):ℝ):ℂ)
 let r:ℝ:=‖N 0 0*N 1 1 - N 0 1*N 1 0‖ /
  (Complex.normSq (N 0 0) - Complex.normSq (N 1 0))
 have il:{z:ℂ | ‖N 0 0*z+N 0 1‖ ≤ ‖N 1 0*z+N 1 1‖} =
   Metric.closedBall c r:=aIx _ _ _ _ hA
 refine ⟨c,r,div_pos (norm_pos_iff.mpr iA) hA,?_⟩
 ext p
 cases p using OnePoint.rec with
 | infty=>exact iff_of_false aL OnePoint.infty_notMem_image_coe
 | coe z =>
  rw [bw,a5R,
   OnePoint.coe_injective.mem_set_image,← il]
  rfl
end J
lemma aa7
  {V:Set Sphere} (hV:IsCircleDomain V) (aL:OnePoint.infty∈V)
  {p:Sphere} (hp:p∈Vᶜ) :
  ∃ (c:ℂ) (r:ℝ),0≤r ∧
   connectedComponentIn Vᶜ p=((↑):ℂ->Sphere) '' Metric.closedBall c r:=by
 have hnot:OnePoint.infty∉connectedComponentIn Vᶜ p:=by
  intro h
  exact connectedComponentIn_subset Vᶜ p h aL
 rcases hV.2.2 p hp with ⟨q,hq⟩ | hq
 ·have aSf:q≠OnePoint.infty:=by
   intro h
   apply hnot
   rw [hq,← h]
   exact mem_singleton q
  refine ⟨finiteCoord q,0,le_rfl,?_⟩
  rw [Metric.closedBall_zero,image_singleton,ln aSf]
  exact hq
 ·obtain ⟨c,r,hr,he⟩:=a08 hq hnot
  exact ⟨c,r,hr.le,he⟩
lemma aus
  {c:ℂ} {r L:ℝ} (hr:0≤r)
  (aq:Metric.closedBall c r⊆Metric.closedBall (0:ℂ) L) :
  ‖c‖ ≤ L∧r≤L:=by
 have o8: ‖c‖ ≤ L:=by
  simpa only [Metric.mem_closedBall,dist_zero_right] using
   aq (Metric.mem_closedBall_self hr)
 have CY:c+(r:ℂ)∈Metric.closedBall c r:=by
  simp only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,
   Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,le_refl]
 have L7:c - (r:ℂ)∈Metric.closedBall c r:=by
  simp only [Metric.mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,
   Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,le_refl]
 have hp: ‖c+(r:ℂ)‖ ≤ L:=by
  simpa only [Metric.mem_closedBall,dist_zero_right] using aq CY
 have hm: ‖c - (r:ℂ)‖ ≤ L:=by
  simpa only [Metric.mem_closedBall,dist_zero_right] using aq L7
 have eT:=norm_sub_le (c+(r:ℂ)) (c - (r:ℂ))
 have heq:c+(r:ℂ) - (c - (r:ℂ))=(2*r:ℝ):=by push_cast;ring
 rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at eT
 exact ⟨o8,by linarith⟩
lemma ath
  {V:Set Sphere} (hV:IsCircleDomain V) (aL:OnePoint.infty∈V)
  {L:ℝ} (hbound:Vᶜ⊆((↑):ℂ->Sphere) '' Metric.closedBall 0 L)
  {p:Sphere} (hp:p∈Vᶜ) :
  ∃ (c:ℂ) (r:ℝ),‖c‖ ≤ L∧r∈Icc 0 L ∧
   connectedComponentIn Vᶜ p=((↑):ℂ->Sphere) '' Metric.closedBall c r:=by
 obtain ⟨c,r,hr,he⟩:=aa7 hV aL hp
 have aq:Metric.closedBall c r⊆Metric.closedBall (0:ℂ) L:=by
  intro z hz
  have hzs:(z:Sphere)∈connectedComponentIn Vᶜ p:=by
   rw [he]
   exact mem_image_of_mem _ hz
  have hb:=hbound (connectedComponentIn_subset Vᶜ p hzs)
  exact OnePoint.coe_injective.mem_set_image.mp hb
 obtain ⟨hc,hrL⟩:=aus hr aq
 exact ⟨c,r,hc,⟨hr,hrL⟩,he⟩
section J
open Metric
set_option maxHeartbeats 480000 in
lemma aCe
  {B:Type} [Countable B] (V:ℕ->Set Sphere)
  (hV: ∀ n,IsCircleDomain (V n)) (aL: ∀ n,OnePoint.infty∈V n)
  {L:ℝ} (hL:0≤L)
  (hbound: ∀ n,(V n)ᶜ⊆((↑):ℂ->Sphere) '' closedBall 0 L)
  (p:ℕ->B->Sphere) (hp: ∀ b,∀ᶠ n in atTop,p n b∈(V n)ᶜ)
  {D:Set ℂ} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ}
  (br:TendstoLocallyUniformlyOn F f atTop D) :
  ∃ (s:ℕ->ℕ) (c:ℕ->B->ℂ) (r:ℕ->B->ℝ)
   (c₀:B->ℂ) (r₀:B->ℝ),
   StrictMono s∧TendstoLocallyUniformlyOn (fun n=>F (s n)) f atTop D ∧
   (∀ n b,‖c n b‖ ≤ L∧r n b∈Icc 0 L) ∧
   (∀ b,‖c₀ b‖ ≤ L∧r₀ b∈Icc 0 L) ∧
   (∀ b,∀ᶠ n in atTop,
    connectedComponentIn (V (s n))ᶜ (p (s n) b) =
     ((↑):ℂ->Sphere) '' closedBall (c n b) (r n b)) ∧
   (∀ b,Tendsto (fun n=>c n b) atTop (𝓝 (c₀ b))) ∧
   (∀ b,Tendsto (fun n=>r n b) atTop (𝓝 (r₀ b))):=by
 classical
 have hex: ∀ n b,∃ (c:ℂ) (r:ℝ),‖c‖ ≤ L∧r∈Icc 0 L ∧
   (p n b∈(V n)ᶜ->connectedComponentIn (V n)ᶜ (p n b) =
    ((↑):ℂ->Sphere) '' closedBall c r):=by
  intro n b
  by_cases hb:p n b∈(V n)ᶜ
  ·obtain ⟨c,r,hc,hr,he⟩:=
    ath (hV n) (aL n) (hbound n) hb
   exact ⟨c,r,hc,hr,fun _=>he⟩
  ·exact ⟨0,0,by simpa using hL,⟨le_rfl,hL⟩,fun h=>(hb h).elim⟩
 choose c r hc hr he using hex
 obtain ⟨s,c₀,r₀,hs,hb,Gq,q6⟩:=
  aDl c r hc hr
 refine ⟨s,(fun n=>c (s n)),(fun n=>r (s n)),c₀,r₀,hs,
  a3a br hs,(fun n b=>⟨hc (s n) b,hr (s n) b⟩),
  hb,?_,Gq,q6⟩
 intro b
 filter_upwards [hs.tendsto_atTop (hp b)] with n hn
 exact he (s n) b hn
end J
set_option maxHeartbeats 480000 in
lemma a64 :
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 ∀ (iB:oW) {D:Set ℂ} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} {w:ℕ->ℂ} {w₀:ℂ} (hD:IsOpen D) (a1:IsConnected D) (hF: ∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠w n) (br:TendstoLocallyUniformlyOn F f atTop D) (hw:Tendsto w atTop (𝓝 w₀)) (mL: ¬ ∃ c:ℂ,∀ z∈D,f z=c),∀ z∈D,f z≠w₀:=by
 intro oW iB D F f w w₀ hD a1 hF br hw mL
 have hconst:TendstoLocallyUniformlyOn (fun n (_:ℂ)=>w n)
   (fun _=>w₀) atTop D:=(hw.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn
 have aq:TendstoLocallyUniformlyOn (fun n z=>F n z - w n)
   (fun z=>f z - w₀) atTop D:=by
  exact uniformContinuous_sub.comp_tendstoLocallyUniformlyOn (br.prodMk hconst)
 have aTh: ∀ᶠ n in atTop,
   DifferentiableOn ℂ (fun z=>F n z - w n) D ∧ ∀ z∈D,F n z - w n≠0:=by
  filter_upwards [hF] with n hn
  exact ⟨hn.1.sub_const _,fun z hz=> sub_ne_zero.mpr (hn.2 z hz)⟩
 rcases iB D (fun n z=>F n z - w n) (fun z=>f z - w₀)
   hD a1 aTh aq with hz | hn
 ·exact (mL ⟨w₀,fun z hzD=> sub_eq_zero.mp (hz z hzD)⟩).elim
 ·exact fun z hz=> sub_ne_zero.mp (hn z hz)
lemma a62 :
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 ∀ (iB:oW) {D:Set ℂ} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} {c:ℕ->ℂ} {r:ℕ->ℝ} {c₀:ℂ} {r₀:ℝ} (hD:IsOpen D) (a1:IsConnected D) (hF: ∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧
   ∀ z∈D,F n z∉Metric.closedBall (c n) (r n)) (hr: ∀ n,0≤r n) (pk:0≤r₀) (br:TendstoLocallyUniformlyOn F f atTop D) (hc:Tendsto c atTop (𝓝 c₀)) (q6:Tendsto r atTop (𝓝 r₀)) (mL: ¬ ∃ a:ℂ,∀ z∈D,f z=a),Metric.closedBall c₀ r₀⊆(f '' D)ᶜ:=by
 intro oW iB D F f c r c₀ r₀ hD a1 hF hr pk br hc q6 mL
 intro w hw
 rw [zh pk c₀] at hw
 obtain ⟨u,hu,rfl⟩:=hw
 let v:ℕ->ℂ:=fun n=>c n+r n • u
 have hv (n:ℕ):v n∈Metric.closedBall (c n) (r n):=by
  rw [zh (hr n) (c n)]
  exact mem_image_of_mem _ hu
 have aUh:Tendsto v atTop (𝓝 (c₀+r₀ • u)):=
  hc.add (q6.smul tendsto_const_nhds)
 have hzero: ∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧
   ∀ z∈D,F n z≠v n:=by
  filter_upwards [hF] with n hn
  exact ⟨hn.1,fun z hz he=>hn.2 z hz (he ▸ hv n)⟩
 rintro ⟨z,hz,he⟩
 exact a64 iB hD a1 hzero br aUh mL z hz he
lemma a63 :
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 ∀ (iB:oW) {D:ℕ->Set ℂ} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} {c:ℕ->ℂ} {r:ℕ->ℝ} {c₀:ℂ} {r₀:ℝ} (hD: ∀ m,IsOpen (D m)) (a1: ∀ m,IsConnected (D m)) (hF: ∀ m,∀ᶠ n in atTop,DifferentiableOn ℂ (F n) (D m) ∧
   ∀ z∈D m,F n z∉Metric.closedBall (c n) (r n)) (hr: ∀ n,0≤r n) (pk:0≤r₀) (br:TendstoLocallyUniformlyOn F f atTop (⋃ m,D m)) (hc:Tendsto c atTop (𝓝 c₀)) (q6:Tendsto r atTop (𝓝 r₀)) (mL: ∀ m,¬ ∃ a:ℂ,∀ z∈D m,f z=a),Metric.closedBall c₀ r₀⊆(f '' (⋃ m,D m))ᶜ:=by
 intro oW iB D F f c r c₀ r₀ hD a1 hF hr pk br hc q6 mL
 rintro w hw ⟨z,hz,he⟩
 obtain ⟨m,hm⟩:=mem_iUnion.mp hz
 exact a62 iB (hD m) (a1 m) (hF m) hr pk
  (br.mono (subset_iUnion D m)) hc q6 (mL m) hw ⟨z,hm,he⟩
lemma bgh {D:Set ℂ} {f:ℂ->ℂ} {c:ℂ} {r:ℝ} (h:Metric.closedBall c r⊆(f '' D)ᶜ) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 ((↑):ℂ->Sphere) '' Metric.closedBall c r ⊆
   (bB f '' (((↑):ℂ->Sphere) '' D∪{OnePoint.infty}))ᶜ:=by
 intro bB
 rintro _ ⟨w,hw,rfl⟩ ⟨p,hp,he⟩
 rcases hp with ⟨z,hz,rfl⟩ | hp
 ·exact h hw ⟨z,hz,OnePoint.coe_injective he⟩
 ·rw [mem_singleton_iff] at hp
  subst p
  exact OnePoint.coe_ne_infty w he.symm
set_option maxHeartbeats 480000 in
lemma a3q :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 let oW:Prop:=
  ∀ (D:Set ℂ) (F:ℕ->ℂ->ℂ) (f:ℂ->ℂ),
   IsOpen D->IsConnected D →
   (∀ᶠ n in atTop,DifferentiableOn ℂ (F n) D ∧ ∀ z∈D,F n z≠0) →
   TendstoLocallyUniformlyOn F f atTop D →
   (∀ z∈D,f z=0)∨(∀ z∈D,f z≠0)
 ∀ (iB:oW) {D:ℕ->Set ℂ} {V:ℕ->Set Sphere} {p:ℕ->Sphere} {F:ℕ->ℂ->ℂ} {f:ℂ->ℂ} {c:ℕ->ℂ} {r:ℕ->ℝ} {c₀:ℂ} {r₀:ℝ} (hD: ∀ m,IsOpen (D m)) (a1: ∀ m,IsConnected (D m)) (hF: ∀ m,∀ᶠ n in atTop,DifferentiableOn ℂ (F n) (D m) ∧
   ∀ z∈D m,(F n z:Sphere)∈V n) (he: ∀ᶠ n in atTop,connectedComponentIn (V n)ᶜ (p n) =
   ((↑):ℂ->Sphere) '' Metric.closedBall (c n) (r n)) (hr: ∀ n,0≤r n) (pk:0≤r₀) (br:TendstoLocallyUniformlyOn F f atTop (⋃ m,D m)) (hc:Tendsto c atTop (𝓝 c₀)) (q6:Tendsto r atTop (𝓝 r₀)) (mL: ∀ m,¬ ∃ a:ℂ,∀ z∈D m,f z=a),((↑):ℂ->Sphere) '' Metric.closedBall c₀ r₀ ⊆
   (bB f '' (((↑):ℂ->Sphere) '' (⋃ m,D m)∪{OnePoint.infty}))ᶜ:=by
 intro bB oW iB D V p F f c r c₀ r₀ hD a1 hF he hr pk br hc q6 mL
 apply bgh
 apply a63 iB hD a1 ?_
  hr pk br hc q6 mL
 intro m
 filter_upwards [hF m,he] with n hn hen
 refine ⟨hn.1,?_⟩
 intro z hz bV
 have hcomp:(F n z:Sphere)∈connectedComponentIn (V n)ᶜ (p n):=by
  rw [hen]
  exact mem_image_of_mem _ bV
 exact connectedComponentIn_subset (V n)ᶜ (p n) hcomp (hn.2 z hz)
section J
open Metric
lemma a6P {D:Set ℂ} {F:ℂ->ℂ} (hD:IsOpen D) (hne:D.Nonempty) :
 let bB (F:ℂ->ℂ):Sphere->Sphere:=
  fun p=>p.elim OnePoint.infty (fun z=>(F z:Sphere))
 ∀ (iI:IsConformalOn (bB F) (((↑):ℂ->Sphere) '' D)),¬ ∃ c:ℂ,∀ z∈D,F z=c:=by
 intro bB iI
 have g4: ∀ (F:ℂ->ℂ) (z:ℂ),bB F (z:Sphere)=(F z:Sphere):=@g4
 rintro ⟨c,hc⟩
 obtain ⟨z,hz⟩:=hne
 have hd:=ae5 (iI _ (mem_image_of_mem _ hz))
  (OnePoint.coe_ne_infty (F z))
 have he:F=ᶠ[𝓝 z] (fun _=>c):=by
  filter_upwards [hD.mem_nhds hz] with w hw
  exact hc w hw
 apply hd
 simpa only [g4,fP,deriv_const] using he.deriv_eq
lemma QU
  {D:ℕ->Set ℂ} (hD: ∀ n,IsOpen (D n)) (dc:Monotone D)
  {Q:ℕ->Set Sphere} (hDQ: ∀ n z,z∈D n->(z:Sphere)∈Q n)
  {R:ℝ} (eu: ∀ n,((((↑):ℂ->Sphere) '' ball 0 R)ᶜ)⊆Q n)
  {K:Set Sphere} (hK:IsCompact K)
  (hKG:K⊆((↑):ℂ->Sphere) '' (⋃ n,D n)∪{OnePoint.infty}) :
  ∀ᶠ n in atTop,K⊆Q n:=by
 let S:Set ℂ:=(((↑):ℂ->Sphere) ⁻¹' K)∩closedBall 0 R
 have hS:IsCompact S:=(isCompact_closedBall (0:ℂ) R).inter_left
  (hK.isClosed.preimage OnePoint.continuous_coe)
 have hSD:S ⊆ ⋃ n,D n:=by
  intro z hz
  rcases hKG hz.1 with hzD | hzi
  ·exact OnePoint.coe_injective.mem_set_image.mp hzD
  ·exact (OnePoint.coe_ne_infty z hzi).elim
 obtain ⟨m,hm⟩:=hS.elim_directed_cover D hD hSD dc.directed_le
 filter_upwards [eventually_ge_atTop m] with n hn
 intro x hx
 cases x using OnePoint.rec with
 | infty=>exact eu n (by simp)
 | coe z =>
  by_cases hz:z∈closedBall (0:ℂ) R
  ·exact hDQ n z (dc hn (hm ⟨hx,hz⟩))
  ·apply eu n
   rintro ⟨w,hw,he⟩
   have hwz:w=z:=OnePoint.coe_injective he
   exact hz (hwz ▸ ball_subset_closedBall hw)
end J
namespace al
section J
open Metric
lemma NH (n:ℕ) :
 let nX (n:ℕ):ℝ:=1/((n:ℝ)+1)
 0<nX n:=by
 intro nX
 unfold nX
 positivity
lemma IF :
 let nX (n:ℕ):ℝ:=1/((n:ℝ)+1)
 Tendsto nX atTop (𝓝 0):=by
 intro nX
 exact tendsto_one_div_add_atTop_nhds_zero_nat
lemma a3p :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {S:Type} (σ:S->Sphere) (n:ℕ) (s:S),
 let nX (n:ℕ):ℝ:=1/((n:ℝ)+1)
 let r0 {S:Type} (σ:S->Sphere) (n:ℕ) (s:S):Set Sphere:=
  ball (σ s) (nX n)
 r0 σ n s∈𝓝 (σ s):=by
 intro gMet S σ n s
 intro nX r0
 exact ball_mem_nhds _ (NH n)
lemma akz :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {S:Type} (σ:S->Sphere) (s:S) {W:Set Sphere} (hW:W∈𝓝 (σ s)),
 let nX (n:ℕ):ℝ:=1/((n:ℝ)+1)
 let r0 {S:Type} (σ:S->Sphere) (n:ℕ) (s:S):Set Sphere:=
  ball (σ s) (nX n)
 ∀ᶠ n in atTop,r0 σ n s⊆W:=by
 intro gMet S σ s W hW
 intro nX r0
 obtain ⟨δ,hδ,bV⟩:=Metric.mem_nhds_iff.mp hW
 filter_upwards [IF.eventually (gt_mem_nhds hδ)] with n hn
 exact (ball_subset_ball hn.le).trans bV
end J
end al
section J
open Metric al
lemma a0Z {G:Set Sphere}
  (hG:IsOpen G) (a1:IsPreconnected G) :
  IsPreconnected (((↑):ℂ->Sphere) ⁻¹' G):=by
 by_cases hi:OnePoint.infty∈G
 ·exact (zH a1
   (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds hi))).1
 ·have he:finiteCoord '' G=((↑):ℂ->Sphere) ⁻¹' G:=by
   ext z
   constructor
   ·rintro ⟨p,hp,rfl⟩
    exact (CannonMobius.od (fun h=>hi (h ▸ hp))).symm ▸ hp
   ·intro hz
    exact ⟨(z:Sphere),hz,fP z⟩
  rw [← he]
  exact a1.image _ (Qp hi)
lemma ajS {G:Set Sphere} (hG:IsOpen G) (a1:IsPreconnected G) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV:((↑):ℂ->Sphere) '' frontier (ag H)⊆G),IsPreconnected (G∩(((↑):ℂ->Sphere) '' ag H)):=by
 intro ag aV
 have hi:=ajR
  (hG.preimage OnePoint.continuous_coe) (a0Z hG a1) H
  (fun z hz=>aV (mem_image_of_mem _ hz))
 rw [← image_preimage_inter ((↑):ℂ->Sphere) (ag H) G]
 exact hi.image _ OnePoint.continuous_coe.continuousOn
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma aCX :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ai:aG) {G:Set Sphere} {f:Sphere->Sphere} (hf:ContinuousOn f G) (hi:InjOn f G) (aL:OnePoint.infty∈G) (bq:f OnePoint.infty=OnePoint.infty) (H:ℂ ≃ₜ ℂ) (hbd:((↑):ℂ->Sphere) '' frontier (ag H)⊆G),∃ J:ℂ ≃ₜ ℂ,
   f '' (((↑):ℂ->Sphere) '' frontier (ag H)) =
    ((↑):ℂ->Sphere) '' frontier (ag J):=by
 intro aG ag ai G f hf hi aL bq H hbd
 let γ:Circle->Sphere:=fun t=>(H (t:ℂ):ℂ)
 have hγ:Continuous γ:=OnePoint.continuous_coe.comp
  (H.continuous.comp continuous_subtype_val)
 have rX (t:Circle):γ t∈G:=
  hbd ⟨H t,by rw [l8];exact ⟨t,t.property,rfl⟩,rfl⟩
 have aH (t:Circle):f (γ t)≠OnePoint.infty:=
  rF hi aL bq (rX t)
 let δ:Circle->ℂ:=fun t=>finiteCoord (f (γ t))
 have HC (t:Circle):(δ t:Sphere)=f (γ t):=
  CannonMobius.od (aH t)
 have hδ:Continuous δ:=by
  apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
  have he:((↑):ℂ->Sphere)∘δ=f∘γ:=funext HC
  rw [he]
  exact hf.comp_continuous hγ rX
 have VG:Injective δ:=by
  intro x y hxy
  apply Subtype.ext
  apply H.injective
  apply OnePoint.coe_injective
  apply hi (rX x) (rX y)
  exact (HC x).symm.trans ((congrArg ((↑):ℂ->Sphere) hxy).trans (HC y))
 obtain ⟨J,hJ⟩:=ai δ hδ VG
 refine ⟨J,?_⟩
 rw [sN J δ hJ,l8]
 ext p
 constructor
 ·rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  exact ⟨δ ⟨z,hz⟩,⟨⟨z,hz⟩,rfl⟩,HC ⟨z,hz⟩⟩
 ·rintro ⟨_,⟨t,rfl⟩,rfl⟩
  exact ⟨γ t,⟨H t,⟨t,t.property,rfl⟩,rfl⟩,(HC t).symm⟩
lemma bhs {G S V:Set Sphere} {f:Sphere->Sphere} (H J:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (hbd:((↑):ℂ->Sphere) '' frontier (ag H)⊆G) (aV:f '' (((↑):ℂ->Sphere) '' frontier (ag H)) =
   ((↑):ℂ->Sphere) '' frontier (ag J)) (dR:f '' (G∩(((↑):ℂ->Sphere) '' ag H)) =
   V∩(((↑):ℂ->Sphere) '' ag J)) (eu:G∩ba H⊆S),V∩ba J⊆f '' S:=by
 intro ag ba hbd aV dR eu
 rintro _ ⟨hyV,z,hz,rfl⟩
 by_cases hzi:z∈ag J
 ·have hyt:(z:Sphere)∈f '' (G∩(((↑):ℂ->Sphere) '' ag H)):=
   dR.symm ▸ ⟨hyV,z,hzi,rfl⟩
  obtain ⟨x,hx,he⟩:=hyt
  refine ⟨x,eu ⟨hx.1,?_⟩,he⟩
  obtain ⟨w,hw,rfl⟩:=hx.2
  exact ⟨w,subset_closure hw,rfl⟩
 ·have i1:z∈frontier (ag J):=
   ⟨hz,(b2 J).interior_eq.symm ▸ hzi⟩
  obtain ⟨x,hx,he⟩:=aV.symm ▸
   (show (z:Sphere)∈((↑):ℂ->Sphere) '' frontier (ag J) from
    ⟨z,i1,rfl⟩)
  refine ⟨x,eu ⟨hbd hx,?_⟩,he⟩
  obtain ⟨w,hw,rfl⟩:=hx
  exact ⟨w,frontier_subset_closure hw,rfl⟩
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma QY
  {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) (hr: ∀ i,0≤r i)
  (hd:Pairwise (Disjoint on fun i=>closedBall (c i) (r i)))
  {U:Set ℂ} (hU:IsOpen U) (hin: ∀ i,closedBall (c i) (r i)⊆U) :
  ∃ ε>0,∀ ρ∈Ioc (0:ℝ) ε,
   (∀ i,closedBall (c i) (r i+ρ)⊆U) ∧
   Pairwise (Disjoint on fun i=>closedBall (c i) (r i+ρ)):=by
 classical
 have hn:Pairwise (Disjoint on fun i=>𝓝ˢ (closedBall (c i) (r i))):=by
  intro i j hij
  exact disjoint_nhdsSet_nhdsSet isClosed_closedBall isClosed_closedBall (hd hij)
 obtain ⟨V,hV,Sq⟩:=hn.exists_mem_filter_basis_of_disjoint
  (fun i=>hasBasis_nhdsSet (closedBall (c i) (r i)))
 have he (i:I): ∃ δ>0,closedBall (c i) (r i+δ)⊆V i∩U:=by
  obtain ⟨δ,hδ,hs⟩:=(isCompact_closedBall (c i) (r i)).exists_cthickening_subset_open
   ((hV i).1.inter hU) (fun z hz=>⟨(hV i).2 hz,hin i hz⟩)
  refine ⟨δ,hδ,?_⟩
  simpa only [cthickening_closedBall hδ.le (hr i),add_comm δ] using hs
 choose δ hδ uy using he
 let S:Finset ℝ:=insert 1 (Finset.univ.image δ)
 have hS:S.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
 let ε:=S.min' hS
 have hε:0<ε:=by
  have hm:ε∈S:=Finset.min'_mem S hS
  rcases Finset.mem_insert.mp hm with hm | hm
  ·rw [hm];exact zero_lt_one
  ·obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hm
   rw [← hi]
   exact hδ i
 have aWC (i:I):ε≤δ i:=
  Finset.min'_le S (δ i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
 refine ⟨ε,hε,?_⟩
 intro ρ hρ
 have aq (i:I):closedBall (c i) (r i+ρ)⊆V i∩U:=
  (closedBall_subset_closedBall (add_le_add le_rfl (hρ.2.trans (aWC i)))).trans (uy i)
 exact ⟨fun i z hz=>(aq i hz).2,fun i j hij=>(Sq hij).mono
  (fun z hz=>(aq i hz).1) (fun z hz=>(aq j hz).1)⟩
end J
section J
open Metric al
lemma aD4
  {X:Type} [TopologicalSpace X] {K U:Set X}
  (hK:IsCompact K) (hne:K.Nonempty) (hU:IsOpen U) (hKU:K⊆U)
  (v:X->ℝ) (hv:ContinuousOn v U) (A:ℝ)
  (hA: ∀ x∈K,∀ y∈K,|v x - v y| ≤ A) {ε:ℝ} (hε:0<ε) :
  ∃ O:Set X,IsOpen O∧K⊆O∧O⊆U ∧
   ∀ x∈O,∀ y∈O,|v x - v y| ≤ A+ε:=by
 obtain ⟨a,ha,lv⟩:=hK.exists_isMinOn hne (hv.mono hKU)
 obtain ⟨b,hb,ot⟩:=hK.exists_isMaxOn hne (hv.mono hKU)
 let O:Set X:=U∩v ⁻¹' Ioo (v a - ε/2) (v b+ε/2)
 have hO:IsOpen O:=hv.isOpen_inter_preimage hU isOpen_Ioo
 have hKO:K⊆O:=by
  intro x hx
  refine ⟨hKU hx,?_,?_⟩
  ·have hh:v a≤v x:=lv hx
   linarith
  ·have hh:v x≤v b:=ot hx
   linarith
 refine ⟨O,hO,hKO,inter_subset_left,?_⟩
 intro x hx y hy
 have hba:=(abs_le.mp (hA b hb a ha)).2
 exact abs_le.mpr ⟨by linarith [hx.2.1,hy.2.2],by linarith [hx.2.2,hy.2.1]⟩
end J
lemma bjN
  (φ dφ u du:ℝ->ℝ) {T K A:ℝ} (hT:0≤T)
  (hφ: ∀ x∈uIcc (0:ℝ) T,HasDerivAt φ (dφ x) x)
  (hu: ∀ x∈uIcc (0:ℝ) T,HasDerivAt u (du x) x)
  (lP:IntervalIntegrable dφ volume 0 T) (hdu:IntervalIntegrable du volume 0 T)
  (kN:u T=u 0)
  (hK: ∀ x∈Icc (0:ℝ) T,|dφ x| ≤ K)
  (hA: ∀ x∈Icc (0:ℝ) T,|u x - u 0| ≤ A) :
  |∫ x in (0:ℝ)..T,φ x*du x| ≤ T*K*A:=by
 have aRK:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ
  (fun x hx=>(hu x hx).sub_const (u 0)) lP hdu
 have he:(∫ x in (0:ℝ)..T,φ x*du x) =
   -(∫ x in (0:ℝ)..T,dφ x*(u x - u 0)):=by
  simpa only [kN,sub_self,mul_zero,zero_sub] using aRK
 have hK0:0≤K:=(abs_nonneg _).trans (hK 0 ⟨le_rfl,hT⟩)
 have hb: ‖∫ x in (0:ℝ)..T,dφ x*(u x - u 0)‖ ≤
   ∫ _x in (0:ℝ)..T,K*A:=by
  apply intervalIntegral.norm_integral_le_of_norm_le hT _ (intervalIntegrable_const)
  apply Eventually.of_forall
  intro x hx
  have hx':x∈Icc (0:ℝ) T:=⟨hx.1.le,hx.2⟩
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hK x hx') (hA x hx') (abs_nonneg _) hK0
 rw [he,abs_neg]
 simpa only [Real.norm_eq_abs,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
  mul_assoc] using hb
lemma awt
  (u du:ℝ->ℝ) (T ρ:ℝ)
  (hu: ∀ x∈uIcc (0:ℝ) T,HasDerivAt u (du x) x)
  (hdu:IntervalIntegrable du volume 0 T) :
  (∫ x in (0:ℝ)..T,ρ*du x)=ρ*(u T - u 0):=by
 rw [intervalIntegral.integral_const_mul,
  intervalIntegral.integral_eq_sub_of_hasDerivAt hu hdu]
section J
open al
lemma Ky (c:ℂ) (r:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ContDiff ℝ (⊤: ℕ∞) (aW c r):=by
 intro aW
 exact (contDiff_circleMap c r).comp (contDiff_const.mul contDiff_id)
lemma a2B (c:ℂ) (r:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 LipschitzWith (Real.nnabs r * ‖(2*Real.pi:ℝ)‖₊) (aW c r):=by
 intro aW
 exact (lipschitzWith_circleMap c r).comp (lipschitzWith_smul (2*Real.pi:ℝ))
lemma Kx {O:Set ℂ} {u:ℂ->UnitAddCircle} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 ∀ (hu:bZ u O) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) {v:ℝ->ℝ} (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),ContDiff ℝ (⊤: ℕ∞) v:=by
 intro bZ hu γ hγ gp v hv bd
 apply contDiffOn_univ.mp
 apply Qn isOpen_univ _ hv.continuousOn (fun t _=>bd t)
 intro t _ a ha
 exact (hu (γ t) (gp t) a ha).comp t hγ.contDiffAt
set_option maxHeartbeats 480000 in
lemma at5 {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} :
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
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let fl (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ):ℝ:=
  d3 (φ*fun z=>bL u z 1)
   (φ*fun z=>bL u z Complex.I) γ
 ∀ (hu:bZ u O) (φ:ℂ->ℝ) (hφ:ContDiffOn ℝ (⊤: ℕ∞) φ O) (Dp:LipschitzWith 1 φ) (c:ℂ) {r:ℝ} (hr:0≤r) (om: ∀ t,aW c r t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (aW c r t)) (kN:v 1=v 0) (A:ℝ) (hA: ∀ t∈Icc (0:ℝ) 1,|v t - v 0| ≤ A),|fl φ u (aW c r)| ≤ 2*Real.pi*r*A:=by
 intro bZ gu iH k0 bL d3 aW fl hu φ hφ Dp c r hr om v hv bd kN A hA
 have zf: ∀ {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} (hu:bZ u O) (φ:ℂ->ℝ) (γ:ℝ->ℂ) (hγ:Differentiable ℝ γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),fl φ u γ = ∫ t in (0:ℝ)..1,φ (γ t)*deriv v t:=@zf
 have hc:=Ky c r
 have hvs:=Kx hu hc om hv bd
 have VX:ContDiff ℝ (⊤: ℕ∞) (φ∘aW c r):=by
  apply contDiffOn_univ.mp
  intro t _
  exact ((hφ.contDiffAt (hO.mem_nhds (om t))).comp t hc.contDiffAt).contDiffWithinAt
 rw [zf hO hu φ _ (hc.differentiable (by simp)) om v hv bd]
 have hb:=bjN (K:=2*Real.pi*r) (φ∘aW c r)
  (deriv (φ∘aW c r)) v (deriv v) zero_le_one
  (fun t _=>(VX.differentiable (by simp) t).hasDerivAt)
  (fun t _=>(hvs.differentiable (by simp) t).hasDerivAt)
  ((VX.continuous_deriv (by simp)).intervalIntegrable 0 1)
  ((hvs.continuous_deriv (by simp)).intervalIntegrable 0 1) kN ?_ hA
 ·simpa only [one_mul,Function.comp_apply] using hb
 ·intro t _
  have hd:=(VX.differentiable (by simp) t).hasDerivAt.le_of_lipschitz
   (Dp.comp (a2B c r))
  have hb: |deriv (φ∘aW c r) t| ≤ r*(2*Real.pi):=by
   simpa only [Real.norm_eq_abs,NNReal.coe_mul,NNReal.coe_one,one_mul,
    Real.coe_nnabs,coe_nnnorm,abs_of_nonneg hr,
    abs_of_pos (show (0:ℝ)<2*Real.pi by positivity)] using hd
  calc
   _≤r*(2*Real.pi):=hb
   _=_:=by ring
lemma abb {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} :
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
 ∀ (hu:bZ u O) (φ:ℂ->ℝ) (γ:ℝ->ℂ) (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)) (ρ:ℝ) (hφ: ∀ t∈Icc (0:ℝ) 1,φ (γ t)=ρ),fl φ u γ=ρ*(v 1 - v 0):=by
 intro bZ gu iH k0 bL d3 fl hu φ γ hγ gp v hv bd ρ hφ
 have zf: ∀ {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} (hu:bZ u O) (φ:ℂ->ℝ) (γ:ℝ->ℂ) (hγ:Differentiable ℝ γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),fl φ u γ = ∫ t in (0:ℝ)..1,φ (γ t)*deriv v t:=@zf
 have hvs:=Kx hu hγ gp hv bd
 rw [zf hO hu φ γ (hγ.differentiable (by simp)) gp v hv bd]
 calc
  _ = ∫ t in (0:ℝ)..1,ρ*deriv v t:=by
   apply intervalIntegral.integral_congr
   intro t ht
   change φ (γ t)*deriv v t=ρ*deriv v t
   rw [hφ t (by simpa only [uIcc_of_le zero_le_one] using ht)]
  _=ρ*(v 1 - v 0):=awt v (deriv v) 1 ρ
   (fun t _=>(hvs.differentiable (by simp) t).hasDerivAt)
   ((hvs.continuous_deriv (by simp)).intervalIntegrable 0 1)
end J
section J
open Metric al
open scoped BigOperators
lemma abn {n:ℕ} (H:ℂ ≃ₜ ℂ) (c:Fin n->ℂ) (r:Fin n->ℝ) (hr: ∀ i,0≤r i) (hd:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ∀ (hin: ∀ i,closedBall (c i) (r i)⊆ag H) {O:Set ℂ} (aq:(closure (ag H) \ ⋃ i,ball (c i) (r i))⊆O) (i:Fin n) (t:ℝ),aW (c i) (r i) t∈O:=by
 intro ag aW hin O aq i t
 have hs:aW (c i) (r i) t∈sphere (c i) (r i):=
  circleMap_mem_sphere _ (hr i) _
 have hc:=sphere_subset_closedBall hs
 apply aq
 refine ⟨subset_closure (hin i hc),?_⟩
 rintro hm
 obtain ⟨j,hj⟩:=mem_iUnion.mp hm
 by_cases hij:i=j
 ·subst j
  have he:=mem_sphere.mp hs
  have hl:=mem_ball.mp hj
  linarith
 ·exact Set.disjoint_left.mp (hd hij) hc (ball_subset_closedBall hj)
lemma auf
  {I:Type} [DecidableEq I] (s:Finset I) (r A:I->ℝ) {L:ℝ}
  (hL:0≤L) (hr: ∑ i∈s,r i ^ 2≤L ^ 2) :
  (∑ i∈s,2*Real.pi*r i*A i) ≤
   2*Real.pi*L*Real.sqrt (∑ i∈s,A i ^ 2):=by
 have hs:Real.sqrt (∑ i∈s,r i ^ 2)≤L:=by
  simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt hr
 calc
  _=(2*Real.pi) * ∑ i∈s,r i*A i:=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   ring
  _≤(2*Real.pi)*(Real.sqrt (∑ i∈s,r i ^ 2) *
    Real.sqrt (∑ i∈s,A i ^ 2)):=
   mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s r A) (by positivity)
  _≤(2*Real.pi)*(L*Real.sqrt (∑ i∈s,A i ^ 2)):=
   mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by positivity)
  _=_:=by ring
end J
section J
open Metric
lemma MU (c z:ℂ) {r:ℝ} (hr:0≤r)
  (hz:r<dist z c) :
  infDist z (closedBall c r)=dist z c - r:=by
 have hd:0<dist z c:=hr.trans_lt hz
 have hne:dist z c≠0:=hd.ne'
 let a:=r/dist z c
 let p:=c+a • (z - c)
 have ha:0≤a:=div_nonneg hr hd.le
 have ha1:a≤1:=(div_le_one hd).mpr hz.le
 have hp:p∈closedBall c r:=by
  rw [mem_closedBall,dist_eq_norm]
  dsimp only [p]
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  rw [← dist_eq_norm,div_mul_cancel₀ r hne]
 have ff:dist z p=dist z c - r:=by
  have heq:z - p=(1 - a) • (z - c):=by dsimp only [p];module
  rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,
   abs_of_nonneg (sub_nonneg.mpr ha1),← dist_eq_norm]
  dsimp only [a]
  rw [sub_mul,one_mul,div_mul_cancel₀ r hne]
 apply le_antisymm
 ·exact (infDist_le_dist_of_mem hp).trans_eq ff
 ·apply (le_infDist ⟨c,mem_closedBall_self hr⟩).mpr
  intro y hy
  have Mu:=dist_triangle z y c
  have hy':=mem_closedBall.mp hy
  linarith
lemma awz (c:ℂ) {r:ℝ} (hr:0≤r) :
  ContDiffOn ℝ (⊤: ℕ∞) (fun z=> infDist z (closedBall c r)) (closedBall c r)ᶜ:=by
 intro z hz
 have hzr:r<dist z c:=lt_of_not_ge hz
 have hzc:z≠c:=by
  intro he
  subst z
  simp only [dist_self] at hzr
  linarith
 have hs:ContDiffAt ℝ (⊤: ℕ∞) (fun w:ℂ=>dist w c - r) z:=
  (contDiffAt_id.dist ℝ contDiffAt_const hzc).sub contDiffAt_const
 apply (hs.congr_of_eventuallyEq _).contDiffWithinAt
 filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
 exact MU c w hr (lt_of_not_ge hw)
lemma aYr (c:ℂ) {r ρ:ℝ} (hr:0≤r) (hρ:0<ρ) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 infDist (aW c (r+ρ) t) (closedBall c r)=ρ:=by
 intro aW
 have MU: ∀ (c z:ℂ) {r:ℝ} (hr:0≤r) (hz:r<dist z c),infDist z (closedBall c r)=dist z c - r:=@MU
 have hc:dist (aW c (r+ρ) t) c=r+ρ:=
  mem_sphere.mp (circleMap_mem_sphere c (by linarith:0≤r+ρ) _)
 rw [MU c _ hr (by rw [hc];linarith),hc]
 ring
end J
section J
open Metric al
lemma aqy (c:ℂ) (r:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 aW c r 1=aW c r 0:=by
 intro aW
 simpa only [aW,mul_one,mul_zero,zero_add] using (periodic_circleMap c r) 0
lemma aqw {I:Type} (c:I->ℂ) (r:I->ℝ) (hr: ∀ i,0≤r i) {ρ:ℝ} (hρ:0<ρ) (hd:Pairwise (Disjoint on fun i=>closedBall (c i) (r i+ρ))) (i:I) (t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 aW (c i) (r i+ρ) t ∉ ⋃ j,closedBall (c j) (r j):=by
 intro aW
 have hs:aW (c i) (r i+ρ) t∈sphere (c i) (r i+ρ):=
  circleMap_mem_sphere _ (by linarith [hr i]) _
 rintro hm
 obtain ⟨j,hj⟩:=mem_iUnion.mp hm
 by_cases hij:i=j
 ·subst j
  have he:=mem_sphere.mp hs
  have hl:=mem_closedBall.mp hj
  linarith
 ·exact Set.disjoint_left.mp (hd hij) (sphere_subset_closedBall hs)
   (closedBall_subset_closedBall (by linarith:r j≤r j+ρ) hj)
end J
section J
open Metric
lemma aCh {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) (hr: ∀ i,0≤r i) (hd:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) (i:I) {O:Set ℂ} (hO:IsOpen O) (hiO:closedBall (c i) (r i)⊆O) :
 ∃ z∈O,z ∉ ⋃ j,closedBall (c j) (r j):=by
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 obtain ⟨δ,hδ,agt⟩:=QY c r hr hd
  isOpen_univ (fun _=> subset_univ _)
 obtain ⟨η,hη,aWF⟩:=(isCompact_closedBall (c i) (r i)).exists_cthickening_subset_open hO hiO
 let ρ:=min δ η/2
 have hρ:0<ρ:=half_pos (lt_min hδ hη)
 have Dm:ρ≤δ:=(half_le_self (le_of_lt (lt_min hδ hη))).trans (min_le_left _ _)
 have bkO:ρ≤η:=(half_le_self (le_of_lt (lt_min hδ hη))).trans (min_le_right _ _)
 let z:=aW (c i) (r i+ρ) 0
 have hz:z∈closedBall (c i) (r i+ρ):=
  sphere_subset_closedBall (circleMap_mem_sphere _ (by linarith [hr i]) _)
 refine ⟨z,?_,aqw c r hr hρ (agt ρ ⟨hρ,Dm⟩).2 i 0⟩
 apply aWF
 have aVQ:z∈closedBall (c i) (r i+η):=
  closedBall_subset_closedBall (show r i+ρ≤r i+η by linarith) hz
 simpa only [cthickening_closedBall hη.le (hr i),add_comm] using aVQ
lemma bd3 (H:ℂ ≃ₜ ℂ) (c:ℂ) (r:ℝ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (cv:Disjoint (closedBall c r) (frontier (ag H))),closedBall c r⊆ag H ∨
   Disjoint (closedBall c r) (closure (ag H)):=by
 intro ag cv
 have ho:=b2 H
 have hs:closedBall c r⊆ag H∪(closure (ag H))ᶜ:=by
  intro z hz
  by_cases hi:z∈ag H
  ·exact Or.inl hi
  ·exact Or.inr (fun hc=>Set.disjoint_left.mp cv hz
    ⟨hc,ho.interior_eq.symm ▸ hi⟩)
 rcases isPreconnected_closedBall.subset_or_subset ho isClosed_closure.isOpen_compl
  (Set.disjoint_left.mpr (fun _ h h'=>h' (subset_closure h))) hs with h | h
 ·exact Or.inl h
 ·exact Or.inr (Set.disjoint_left.mpr (fun _ hz hc=>h hz hc))
set_option maxHeartbeats 480000 in
lemma aFg {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) (V:Set Sphere) (hext:((↑):ℂ->Sphere) ⁻¹' V=(⋃ i,closedBall (c i) (r i))ᶜ) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hbd:((↑):ℂ->Sphere) '' frontier (ag H)⊆V),∃ (m:ℕ) (κ:Fin m->I),Injective κ ∧
   (∀ j,closedBall (c (κ j)) (r (κ j))⊆ag H) ∧
   (∀ i,i∈range κ ↔ closedBall (c i) (r i)⊆ag H) ∧
   closure (ag H) \ ⋃ j,closedBall (c (κ j)) (r (κ j)) =
    closure (ag H)∩((↑):ℂ->Sphere) ⁻¹' V:=by
 intro ag hbd
 classical
 let A:={i:I | closedBall (c i) (r i)⊆ag H}
 let e:=(Fintype.equivFin A).symm
 let κ:Fin (Fintype.card A)->I:=fun j=>(e j).val
 have hk:Injective κ:=Subtype.val_injective.comp e.injective
 have hki (j):closedBall (c (κ j)) (r (κ j))⊆ag H:=(e j).property
 have eo (i:I):i∈range κ ↔ closedBall (c i) (r i)⊆ag H:=by
  constructor
  ·rintro ⟨j,rfl⟩
   exact hki j
  ·intro hi
   exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
 refine ⟨Fintype.card A,κ,hk,hki,eo,?_⟩
 ext z
 rw [Set.mem_sdiff,mem_inter_iff,hext,mem_compl_iff]
 constructor
 ·rintro ⟨hz,hnot⟩
  refine ⟨hz,?_⟩
  intro hu
  obtain ⟨i,hi⟩:=mem_iUnion.mp hu
  have hav:Disjoint (closedBall (c i) (r i)) (frontier (ag H)):=by
   apply Set.disjoint_left.mpr
   intro x hx hxf
   have hv:(x:Sphere)∈V:=hbd ⟨x,hxf,rfl⟩
   rw [← mem_preimage,hext] at hv
   exact hv (mem_iUnion.mpr ⟨i,hx⟩)
  rcases bd3 H (c i) (r i) hav with hin | eL
  ·obtain ⟨j,hj⟩:=(eo i).mpr hin
   apply hnot
   exact mem_iUnion.mpr ⟨j,hj.symm ▸ hi⟩
  ·exact Set.disjoint_left.mp eL hi hz
 ·rintro ⟨hz,hnot⟩
  refine ⟨hz,?_⟩
  intro hu
  obtain ⟨j,hj⟩:=mem_iUnion.mp hu
  exact hnot (mem_iUnion.mpr ⟨κ j,hj⟩)
end J
section J
open Metric al
lemma ani {V:Set Sphere} {p:Sphere} {q:ℂ} {w:Sphere->ℝ} {t:ℝ} (hq:(q:Sphere)∈connectedComponentIn Vᶜ p) (ht:MapClusterPt t (𝓝[((↑):ℂ->Sphere) ⁻¹' V] q)
   (w∘((↑):ℂ->Sphere))) :
 let ab5 (V:Set Sphere) (p:Sphere) (v:Sphere->ℝ):Set ℝ:=
  {t | ∃ y∈connectedComponentIn Vᶜ p,∃ yn:ℕ->Sphere,
   Tendsto yn atTop (𝓝 y)∧(∀ᶠ n in atTop,yn n∈V) ∧
    Tendsto (v∘yn) atTop (𝓝 t)}
 t∈ab5 V p w:=by
 intro ab5
 obtain ⟨x,hwx,hx⟩:=ht.exists_seq_tendsto
 have hx':=tendsto_nhdsWithin_iff.mp hx
 refine ⟨(q:Sphere),hq,(fun n=>(x n:Sphere)),?_,?_,hwx⟩
 ·exact OnePoint.continuous_coe.continuousAt.tendsto.comp hx'.1
 ·exact hx'.2
lemma Zu
  {V:Set Sphere} {p:Sphere} {c:ℂ} {r L:ℝ}
  (he:connectedComponentIn Vᶜ p=((↑):ℂ->Sphere) '' closedBall c r)
  (hbound:Vᶜ⊆((↑):ℂ->Sphere) '' closedBall (0:ℂ) L) :
  closedBall c r⊆closedBall (0:ℂ) L:=by
 intro z hz
 have hzc:(z:Sphere)∈connectedComponentIn Vᶜ p:=by
  rw [he]
  exact mem_image_of_mem _ hz
 exact OnePoint.coe_injective.mem_set_image.mp (hbound (connectedComponentIn_subset _ _ hzc))
end J
namespace al
section J
open Metric
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma aGc (H:ℂ ≃ₜ ℂ) (F:(ℝ × ℝ)->UnitAddCircle) (w:(ℝ × ℝ)->ℝ) (E:Set (ℝ × ℝ)) (hE:IsOpen E) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 let cw {Y:Type} (w:(ℝ × ℝ)->Y) (p:Sphere):Y:=
  w (Complex.equivRealProdCLM (finiteCoord p))
 ∀ (hHE:frontier (de H)⊆E) (hw:ContDiffOn ℝ ∞ w E) (bd: ∀ᶠ x in 𝓝ˢ (frontier (de H)),(w x:UnitAddCircle)=F x),∃ V:Set Sphere,IsOpen V ∧
   ((↑):ℂ->Sphere) '' frontier (ag H)⊆V ∧
   ContinuousOn (cw w) V ∧
   (∀ x∈V,((cw w x:ℝ):UnitAddCircle)=cw F x) ∧
   ∀ x∈frontier (ag H),∀ y∈frontier (ag H),
    |cw w (x:Sphere) - cw w (y:Sphere)| ≤
     Metric.diam (w '' frontier (de H)):=by
 intro ag de cw hHE hw bd
 have qP: ∀ (H:ℂ ≃ₜ ℂ),frontier (de H)=Complex.equivRealProdCLM '' frontier (ag H):=@qP
 obtain ⟨P,hP,hHP,aKP⟩:=mem_nhdsSet_iff_exists.mp (bgg bd)
 let V:=((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' E)∩P
 have hVE:IsOpen V:=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hE.preimage Complex.equivRealProdCLM.continuous)).inter hP
 have hHV:((↑):ℂ->Sphere) '' frontier (ag H)⊆V:=by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z,hHE (by rw [qP];exact mem_image_of_mem _ hz),rfl⟩,
   hHP (mem_image_of_mem _ hz)⟩
 refine ⟨V,hVE,hHV,?_,fun _ hx=>aKP hx.2,?_⟩
 ·rintro p ⟨⟨z,hz,rfl⟩,_⟩
  exact (Qo (hw.continuousOn.continuousAt (hE.mem_nhds hz))).continuousWithinAt
 ·intro x hx y hy
  have hxf:Complex.equivRealProdCLM x∈frontier (de H):=by
   rw [qP]
   exact mem_image_of_mem _ hx
  have hyf:Complex.equivRealProdCLM y∈frontier (de H):=by
   rw [qP]
   exact mem_image_of_mem _ hy
  have hb:Bornology.IsBounded (w '' frontier (de H)):=
   ((uY H).2.1.image_of_continuousOn (hw.continuousOn.mono hHE)).isBounded
  simpa only [cw,fP,Real.dist_eq] using
   Metric.dist_le_diam_of_mem hb (mem_image_of_mem w hxf) (mem_image_of_mem w hyf)
end J
end al
section J
open al
lemma axo (c:ℂ) (r:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 Continuous (fun p:ℝ × ℝ=>aW c (r+p.1) p.2):=by
 intro aW
 unfold aW circleMap
 fun_prop
set_option maxHeartbeats 480000 in
lemma aBK {O:Set ℂ} {u:ℂ->UnitAddCircle} (hu:ContinuousOn u O) (c:ℂ) (r:ℝ) {δ:ℝ} (hδ:0<δ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ∀ (hc: ∀ ρ∈Ioo (0:ℝ) δ,∀ t,aW c (r+ρ) t∈O),∃ (v:ℝ->ℝ->ℝ) (k:ℝ),∀ ρ∈Ioo (0:ℝ) δ,
   Continuous (v ρ) ∧
   (∀ t,(v ρ t:UnitAddCircle)=u (aW c (r+ρ) t)) ∧
   v ρ 1 - v ρ 0=k:=by
 intro aW hc
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let D:Set (ℝ × ℝ):=Ioo 0 δ ×ˢ univ
 have hD:IsOpen D:=isOpen_Ioo.prod isOpen_univ
 have gI:δ/2∈Ioo (0:ℝ) δ:=⟨half_pos hδ,half_lt_self hδ⟩
 let:ContractibleSpace D:=
  ((convex_Ioo (0:ℝ) δ).prod convex_univ).contractibleSpace ⟨(δ/2,0),gI,mem_univ _⟩
 let:LocallyPathConnectedSpace D:=hD.locallyPathConnectedSpace
 let F:ℝ × ℝ->UnitAddCircle:=fun p=>u (aW c (r+p.1) p.2)
 have hF:ContinuousOn F D:=hu.comp (axo c r).continuousOn
  (fun p hp=>hc p.1 hp.1 p.2)
 obtain ⟨v,hv,_,hp⟩:=Fx F hF
  (show (δ/2,0)∈D from ⟨gI,mem_univ _⟩)
  (gu (F (δ/2,0))) (zj _)
 let A:=Ioo (0:ℝ) δ
 let:PreconnectedSpace A:=Subtype.preconnectedSpace (convex_Ioo (0:ℝ) δ).isPreconnected
 let v₀:A->ℝ:=fun ρ=>v (ρ,0)
 let v₁:A->ℝ:=fun ρ=>v (ρ,1)
 have xR:Continuous v₀:=hv.comp_continuous (continuous_subtype_val.prodMk continuous_const)
  (fun ρ=>⟨ρ.property,mem_univ _⟩)
 have ahV:Continuous v₁:=hv.comp_continuous (continuous_subtype_val.prodMk continuous_const)
  (fun ρ=>⟨ρ.property,mem_univ _⟩)
 have kN:=H9 ahV xR (fun ρ=>by
  rw [hp (ρ,1) ⟨ρ.property,mem_univ _⟩,hp (ρ,0) ⟨ρ.property,mem_univ _⟩]
  exact congrArg u (aqy c (r+ρ)))
 refine ⟨fun ρ t=>v (ρ,t),v₁ ⟨δ/2,gI⟩ - v₀ ⟨δ/2,gI⟩,?_⟩
 intro ρ hρ
 refine ⟨hv.comp_continuous (continuous_const.prodMk continuous_id)
  (fun t=>⟨hρ,mem_univ t⟩),fun t=>hp (ρ,t) ⟨hρ,mem_univ _⟩,?_⟩
 exact kN.apply_eq_of_preconnectedSpace ⟨ρ,hρ⟩ ⟨δ/2,gI⟩
end J
section J
open Metric al
open scoped BigOperators
lemma aqQ
  {I:Type} [Fintype I] [DecidableEq I] (b:I)
  (outer:ℝ) (inner:I->ℝ) (E B:ℝ) (cost:I->ℝ)
  (ch: |outer - ∑ i,inner i| ≤ E) (hb: |inner b| ≤ B)
  (aRE: ∀ i≠b,|inner i| ≤ cost i) :
  |outer| ≤ E+B + ∑ i∈Finset.univ.erase b,cost i:=by
 have hsum:(∑ i,|inner i|)≤B + ∑ i∈Finset.univ.erase b,cost i:=by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),add_comm]
  exact add_le_add hb (Finset.sum_le_sum fun i hi=>aRE i (Finset.mem_erase.mp hi).1)
 calc
  |outer| = |(outer - ∑ i,inner i) + ∑ i,inner i|:=by congr 1;ring
  _ ≤ |outer - ∑ i,inner i| + |∑ i,inner i|:=abs_add_le _ _
  _≤E + ∑ i,|inner i|:=add_le_add ch (Finset.abs_sum_le_sum_abs _ _)
  _≤E+(B + ∑ i∈Finset.univ.erase b,cost i):=add_le_add le_rfl hsum
  _=_:=by ring
lemma bjM
  {I:Type} (s:Finset I) (r A:I->ℝ) (hA: ∀ i∈s,0≤A i)
  (outer E k:ℝ)
  (hbound: ∀ ε>0,∃ ρ>0,ρ≤ε ∧
   |outer| ≤ E+ε+ρ * |k| + ∑ i∈s,2*Real.pi*(r i+ρ)*(A i+ε)) :
  |outer| ≤ E + ∑ i∈s,2*Real.pi*r i*A i:=by
 let g:ℝ->ℝ:=fun ε=>E+ε+ε * |k| + ∑ i∈s,2*Real.pi*(r i+ε)*(A i+ε)
 have hg:Continuous g:=by dsimp only [g];fun_prop
 have br:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (E + ∑ i∈s,2*Real.pi*r i*A i)):=by
  simpa only [g,add_zero,zero_mul] using
   (hg.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
 apply ge_of_tendsto br
 filter_upwards [self_mem_nhdsWithin] with ε hε
 obtain ⟨ρ,_,Dn,hI⟩:=hbound ε hε
 refine hI.trans ?_
 apply add_le_add
 ·exact add_le_add le_rfl (mul_le_mul_of_nonneg_right Dn (abs_nonneg k))
 ·apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left (add_le_add le_rfl Dn) (by positivity))
   (add_nonneg (hA i hi) hε.le)
end J
section J
open Metric al
lemma al7 {I:Type} (H:ℂ ≃ₜ ℂ) (c:I->ℂ) (r:I->ℝ) {ρ:ℝ} (hρ:0<ρ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 closure (ag H) \ ⋃ i,ball (c i) (r i+ρ) ⊆
  closure (ag H) \ ⋃ i,closedBall (c i) (r i):=by
 intro ag
 intro z hz
 refine ⟨hz.1,?_⟩
 rintro hm
 obtain ⟨i,hi⟩:=mem_iUnion.mp hm
 apply hz.2
 apply mem_iUnion.mpr
 refine ⟨i,?_⟩
 rw [mem_ball]
 exact (mem_closedBall.mp hi).trans_lt (by linarith)
lemma a61 {I:Type} (H:ℂ ≃ₜ ℂ) (c:I->ℂ) (r:I->ℝ) {ρ:ℝ} (hρ:0≤ρ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ag H \ ⋃ i,closedBall (c i) (r i+ρ) ⊆
  ag H \ ⋃ i,closedBall (c i) (r i):=by
 intro ag
 intro z hz
 refine ⟨hz.1,?_⟩
 rintro hm
 obtain ⟨i,hi⟩:=mem_iUnion.mp hm
 exact hz.2 (mem_iUnion.mpr ⟨i,closedBall_subset_closedBall (by linarith) hi⟩)
lemma aug {S T:Set ℂ} (hST:S⊆T) (u:ℂ->UnitAddCircle) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 ∀ (hE:MemLp (bL u) 2 (volume.restrict T)),Real.sqrt (∫ z in S,‖bL u z‖ ^ 2) ≤
   Real.sqrt (∫ z in T,‖bL u z‖ ^ 2):=by
 intro gu iH k0 bL hE
 apply Real.sqrt_le_sqrt
 exact setIntegral_mono_set (hE.integrable_norm_pow (p:=2) (by norm_num))
  (Eventually.of_forall fun _=> sq_nonneg _)
  (Eventually.of_forall fun _ hz=>hST hz)
lemma aBb {I:Type} [Fintype I]
  (d:I->ℝ) (hd: ∀ i,0<d i) :
  ∃ δ>0,∀ i,δ≤d i:=by
 classical
 let S:Finset ℝ:=insert 1 (Finset.univ.image d)
 have hS:S.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
 refine ⟨S.min' hS,?_,?_⟩
 ·have hm:=Finset.min'_mem S hS
  rcases Finset.mem_insert.mp hm with hm | hm
  ·rw [hm];exact zero_lt_one
  ·obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hm
   rw [← hi]
   exact hd i
 ·intro i
  exact Finset.min'_le S (d i)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
end J
section J
open scoped BigOperators
lemma aul
  {I S:Type} [Fintype I] (label:I->S) (hinj:Injective label)
  (fI:S->ℝ) (bO:Summable (fun s=>fI s ^ 2))
  (r A:I->ℝ) (hA: ∀ i,0≤A i) (hb: ∀ i,0≤fI (label i))
  {L e η outer:ℝ} (hL:0≤L)
  (hr: ∑ i,r i ^ 2≤L ^ 2)
  (nP:Real.sqrt (∑ i,max (A i - fI (label i)) 0 ^ 2)≤η)
  (ahG: |outer| ≤ Real.sqrt Real.pi*L*e +
   ∑ i,2*Real.pi*r i*A i) :
  |outer| ≤ Real.sqrt Real.pi*L*e +
   2*Real.pi*L*(Real.sqrt (∑' s,fI s ^ 2)+η):=by
 classical
 have bu:=Zi A (fI∘label) hA hb
  (FB label hinj fI bO) nP
 have bE:=auf Finset.univ r A hL hr
 exact ahG.trans (add_le_add le_rfl (bE.trans
  (mul_le_mul_of_nonneg_left bu (by positivity))))
lemma Zo {I:Type} [Fintype I] [DecidableEq I]
  (b:I) (f:I->ℝ) :
  (∑ i:{i:I // i≠b},f i) = ∑ i∈Finset.univ.erase b,f i:=
 (Finset.sum_subtype (Finset.univ.erase b) (by simp) f).symm
lemma apH {I:Type} [Fintype I] [DecidableEq I]
  (b:I) (f:I->ℝ) (hf: ∀ i,0≤f i) :
  (∑ i:{i:I // i≠b},f i) ≤ ∑ i,f i:=by
 rw [Zo]
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
  (fun i _ _=>hf i)
lemma aum
  {I S:Type} [Fintype I] [DecidableEq I] (label:I->S) (hinj:Injective label) (b:I)
  (fI:S->ℝ) (bO:Summable (fun s=>fI s ^ 2))
  (r A:I->ℝ) (hA: ∀ i≠b,0≤A i) (hb: ∀ s,0≤fI s)
  {L e η outer:ℝ} (hL:0≤L)
  (hr: ∑ i,r i ^ 2≤L ^ 2)
  (nP:Real.sqrt (∑ i,max (A i - fI (label i)) 0 ^ 2)≤η)
  (ahG: |outer| ≤ Real.sqrt Real.pi*L*e +
   ∑ i∈Finset.univ.erase b,2*Real.pi*r i*A i) :
  |outer| ≤ Real.sqrt Real.pi*L*e +
   2*Real.pi*L *
    (Real.sqrt (∑' s:{s:S // s≠label b},fI s ^ 2)+η):=by
 classical
 let label':{i:I // i≠b}->{s:S // s≠label b}:=
  fun i=>⟨label i,fun h=> i.property (hinj h)⟩
 have hi:Injective label':=by
  intro i j h
  exact Subtype.ext (hinj (congrArg Subtype.val h))
 have hr':(∑ i:{i:I // i≠b},r i ^ 2)≤L ^ 2:=
  (apH b (fun i=>r i ^ 2) (fun i=> sq_nonneg _)).trans hr
 have he':Real.sqrt (∑ i:{i:I // i≠b},max (A i - fI (label i)) 0 ^ 2)≤η:=
  (Real.sqrt_le_sqrt (apH b _ (fun i=> sq_nonneg _))).trans nP
 have hs': |outer| ≤ Real.sqrt Real.pi*L*e +
   ∑ i:{i:I // i≠b},2*Real.pi*r i*A i:=by
  rwa [Zo b (fun i=>2*Real.pi*r i*A i)]
 exact aul label' hi (fun s=>fI s)
  (bO.subtype _) (fun i=>r i) (fun i=>A i)
  (fun i=>hA i i.property) (fun i=>hb _) hL hr' he' hs'
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma a7r {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) {L:ℝ} (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (hL:0≤L) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v (⋃ i,closedBall (c i) (r i))ᶜ) :
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 ∀ (aF:IntegrableOn (d8 v)
    ((⋃ i,closedBall (c i) (r i))ᶜ∩closedBall 0 L)) (qT: ∀ i p q u w,p∈closedBall (c i) (r i)->q∈closedBall (c i) (r i) →
    MapClusterPt u (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] p) v →
    MapClusterPt w (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] q) v -> |w - u| ≤ A i) {J:Set ℝ} (hJ:MeasurableSet J) (dT: ∀ y∈J,∃ a b:ℝ,a<b∧a∈i5 c r y ∧
    b∈i5 c r y∧bX y a∈closedBall 0 L ∧
    bX y b∈closedBall 0 L∧v (bX y a)=0 ∧
    v (bX y b)=1),(volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt
    (∫ z in (⋃ i,closedBall (c i) (r i))ᶜ∩closedBall 0 L,d8 v z) +
    ∑ i,2*r i*A i:=by
 intro i5 bX d8 aF qT J hJ dT
 let xx (v:ℂ->ℝ) (z:ℂ):ℝ:=
  Real.sqrt (d8 v z)
 let U:=(⋃ i,closedBall (c i) (r i))ᶜ
 let E:=U∩closedBall (0:ℂ) L
 let ρ:=E.indicator (xx v)
 have WO: ∀ {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) {y a b:ℝ} (hab:a<b) (ha:a∈i5 c r y) (hb:b∈i5 c r y) {f ρ:ℝ->ℝ} (hf:ContDiffOn ℝ 1 f (i5 c r y)) (hzero:f a=0) (bK:f b=1) (hρ:Integrable ρ) (a0: ∀ x,0≤ρ x) (uq: ∀ x∈Icc a b∩i5 c r y,|deriv f x| ≤ ρ x) (qT: ∀ i p q u v,(⟨p,y⟩:ℂ)∈closedBall (c i) (r i)->(⟨q,y⟩:ℂ)∈closedBall (c i) (r i)->MapClusterPt u (𝓝[i5 c r y] p) f->MapClusterPt v (𝓝[i5 c r y] q) f -> |v - u| ≤ A i),1≤(∫ x,ρ x) + ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y:=@WO
 have ace: ∀ (y:ℝ),ContDiff ℝ 1 (bX y):=@ace
 have QT: ∀ (v:ℂ->ℝ) (z:ℂ),xx v z ^ 2=d8 v z:=@QT
 have alC: ∀ {v:ℂ->ℝ} {E:Set ℂ} (hE:MeasurableSet E) (aF:IntegrableOn (d8 v) E),MemLp (E.indicator (xx v)) 2 volume:=@alC
 have aha: ∀ {v:ℂ->ℝ} {x y:ℝ} (hv:DifferentiableAt ℝ v (bX y x)),|deriv (v∘bX y) x| ≤ xx v (bX y x):=@aha
 have Mc: ∀ {U:Set ℂ} {v:ℂ->ℝ} {x y t:ℝ} (h:MapClusterPt t (𝓝[bX y ⁻¹' U] x) (v∘bX y)),MapClusterPt t (𝓝[U] (bX y x)) v:=@Mc
 let lR (c:ℂ) (r y:ℝ):ℝ × ℝ:=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re+Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
 have tu: ∀ (c:ℂ) {r y x:ℝ} (hr:0≤r) (hy:y∈Icc (c.im - r) (c.im+r)),(⟨x,y⟩:ℂ)∈closedBall c r ↔ x∈Icc (lR c r y).1 (lR c r y).2:=@tu
 have hU:IsOpen U:=(isClosed_iUnion_of_finite (fun i=> isClosed_closedBall)).isOpen_compl
 have hE:MeasurableSet E:=hU.measurableSet.inter measurableSet_closedBall
 have hρ:MemLp ρ 2 volume:=alC hE aF
 have uD: ∀ z,0≤ρ z:=fun _=> indicator_nonneg
  (fun z _=>Real.sqrt_nonneg (d8 v z)) _
 have HQ:support ρ⊆closedBall 0 L:=by
  intro z hz
  by_contra h
  exact hz (indicator_of_notMem (fun he:z∈E=>h he.2) _)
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
  obtain ⟨a,b,hab,haD,hbD,haB,hbB,hzero,bK⟩:=dT y hy
  have hf:ContDiffOn ℝ 1 (v∘bX y) (i5 c r y):=
    hv.comp (ace y).contDiffOn (fun _ hx=>hx)
  apply WO c r A hr hA av hab haD hbD hf hzero bK hiy
    (fun x=>uD _) _ _
  ·
    intro x hx
    have hyL:=(Md (0:ℂ)).mp ⟨a,haB⟩
    have hai:=(tu (0:ℂ) hL hyL).mp haB
    have hbi:=(tu (0:ℂ) hL hyL).mp hbB
    have hxB:bX y x∈closedBall 0 L:=
     (tu (0:ℂ) hL hyL).mpr
      ⟨hai.1.trans hx.1.1,hx.1.2.trans hbi.2⟩
    have hxE:bX y x∈E:=⟨hx.2,hxB⟩
    change |deriv (v∘bX y) x| ≤ E.indicator (xx v) (bX y x)
    rw [indicator_of_mem hxE]
    exact aha ((hv.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by norm_num))
  ·
    intro i p q u w hp hq hu hw
    exact qT i _ _ u w hp hq (Mc hu)
     (Mc hw)
 have h:=ajd c r A FZ hr hA hL hρ uD HQ ee
 have hsq:(fun z=>ρ z ^ 2)=E.indicator (d8 v):=by
  funext z
  by_cases hz:z∈E
  ·simp only [ρ,indicator_of_mem hz,QT]
  ·simp only [ρ,indicator_of_notMem hz,zero_pow (by norm_num:2≠0)]
 rw [hsq,integral_indicator hE] at h
 exact h
lemma amj {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) {L:ℝ} (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (hL:0≤L) (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) (aq: ∀ i,closedBall (c i) (r i)⊆closedBall 0 L) {v:ℂ->ℝ} (hv:ContDiffOn ℝ 1 v (⋃ i,closedBall (c i) (r i))ᶜ) :
 let i5 {I:Type} (c:I->ℂ) (r:I->ℝ) (y:ℝ):Set ℝ:=
  {x | (⟨x,y⟩:ℂ)∈(⋃ i,closedBall (c i) (r i))ᶜ}
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 let d8 (v:ℂ->ℝ) (z:ℂ):ℝ:=
  (fderiv ℝ v z 1) ^ 2+(fderiv ℝ v z Complex.I) ^ 2
 ∀ (aF:IntegrableOn (d8 v)
   ((⋃ i,closedBall (c i) (r i))ᶜ∩closedBall 0 L)) (qT: ∀ i p q u w,p∈closedBall (c i) (r i)->q∈closedBall (c i) (r i) →
   MapClusterPt u (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] p) v →
   MapClusterPt w (𝓝[(⋃ j,closedBall (c j) (r j))ᶜ] q) v -> |w - u| ≤ A i) {J:Set ℝ} (hJ:MeasurableSet J) (dT: ∀ y∈J,∃ a b:ℝ,a<b∧a∈i5 c r y ∧
   b∈i5 c r y∧bX y a∈closedBall 0 L ∧
   bX y b∈closedBall 0 L∧v (bX y a)=0 ∧
   v (bX y b)=1),(volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt
   (∫ z in (⋃ i,closedBall (c i) (r i))ᶜ∩closedBall 0 L,d8 v z) +
   2*L*Real.sqrt (∑ i,A i ^ 2):=by
 intro i5 bX d8 aF qT J hJ dT
 have h:=a7r c r A hr hA hL av hv aF
  qT hJ dT
 have ht:=ami c r A hr hL av aq
 rw [MY c r A hr] at ht
 exact h.trans (add_le_add le_rfl ht)
end J
namespace al
section J
open Metric
open scoped ContDiff
lemma D9 (l:ℕ) :
 let gB (l n:ℕ):Fin (n+1):=
  ⟨min l n,Nat.lt_succ_of_le (Nat.min_le_right l n)⟩
 ∀ᶠ n in atTop,(gB l n).val=l:=by
 intro gB
 filter_upwards [eventually_ge_atTop l] with n hn
 exact Nat.min_eq_left hn
end J
end al
section J
open Metric
set_option maxHeartbeats 480000 in
lemma Ch (H:ℂ ≃ₜ ℂ) (J:ℕ->ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (γn:ℕ->Circle->ℂ) (hγ:Continuous γ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:range γ=frontier (ag H)) (uk: ∀ᶠ n in atTop,range (γn n)=frontier (ag (J n))) (br:TendstoUniformly γn γ atTop) {z:ℂ} {zn:ℕ->ℂ} (hz:z∈ag H) (hzn:Tendsto zn atTop (𝓝 z)) (iz: ∀ᶠ n in atTop,zn n∈ag (J n)) {K:Set ℂ} (hK:IsCompact K) (hKH:K⊆ag H),∀ᶠ n in atTop,K⊆ag (J n):=by
 intro ag a5 uk br z zn hz hzn iz K hK hKH
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 let S:=H.symm '' (K∪{z})
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have fM: ∀ (H:ℂ ≃ₜ ℂ),IsCompact (closure (ag H)):=@fM
 have rY: ∀ (H:ℂ ≃ₜ ℂ),IsConnected (ag H):=@rY
 have If: ∀ (H:ℂ ≃ₜ ℂ) {r:ℝ} (hr:0<r),ag (Ca H r hr)=H '' ball (0:ℂ) r:=@If
 have hS:IsCompact S:=(hK.union isCompact_singleton).image H.symm.continuous
 have aK9:S⊆ball (0:ℂ) 1:=by
  rintro x ⟨w,hw,rfl⟩
  have hwH:w∈ag H:=hw.elim (fun h=>hKH h) (fun h=> mem_singleton_iff.mp h ▸ hz)
  obtain ⟨t,ht,rfl⟩:=hwH
  simpa only [H.symm_apply_apply] using ht
 obtain ⟨r,⟨hr,hr1⟩,hSr⟩:=exists_pos_lt_subset_ball zero_lt_one hS.isClosed aK9
 let D:=Ca H r hr
 let C:=closure (ag D)
 have hD:ag D=H '' ball (0:ℂ) r:=If H hr
 have hC:C=H '' closedBall (0:ℂ) r:=by
  dsimp only [C]
  rw [hD,← H.image_closure,closure_ball 0 hr.ne']
 have hKC:K⊆C:=by
  intro x hx
  apply subset_closure
  rw [hD]
  exact ⟨H.symm x,hSr ⟨x,Or.inl hx,rfl⟩,H.apply_symm_apply x⟩
 have hzD:z∈ag D:=by
  rw [hD]
  exact ⟨H.symm z,hSr ⟨z,Or.inr rfl,rfl⟩,H.apply_symm_apply z⟩
 have hCH:C⊆ag H:=by
  rw [hC]
  apply image_mono
  exact closedBall_subset_ball hr1
 have aJD:IsCompact C:=fM D
 have zP:IsPreconnected C:=(rY D).isPreconnected.closure
 have aWd:range γ⊆Cᶜ:=by
  rw [a5]
  intro x hx hxC
  have hxH:=hCH hxC
  have hnot:x∉ag H:=by
   simpa only [(b2 H).interior_eq] using hx.2
  exact hnot hxH
 obtain ⟨δ,hδ,MC⟩:=(isCompact_range hγ).exists_thickening_subset_open
  aJD.isClosed.isOpen_compl aWd
 have iW:=Metric.tendstoUniformly_iff.mp br δ hδ
 have aVE: ∀ᶠ n in atTop,zn n∈ag D:=
  hzn ((b2 D).mem_nhds hzD)
 filter_upwards [iW,uk,aVE,iz] with n hn TZ hnD aQ5
 have hnC:frontier (ag (J n))⊆Cᶜ:=by
  rw [← TZ]
  rintro x ⟨t,rfl⟩
  apply MC
  exact mem_thickening_iff.mpr ⟨γ t,mem_range_self t,by simpa only [dist_comm] using hn t⟩
 have hCJ:C⊆ag (J n):=by
  apply zP.subset_of_closure_inter_subset (b2 (J n))
   ⟨zn n,subset_closure hnD,aQ5⟩
  rintro x ⟨xT,hxC⟩
  by_contra hxJ
  have hxf:x∈frontier (ag (J n)):=by
   rw [frontier,(b2 (J n)).interior_eq]
   exact ⟨xT,hxJ⟩
  exact hnC hxf hxC
 exact hKC.trans hCJ
lemma adu (H K:ℂ ≃ₜ ℂ) (Hn Kn:ℕ->ℂ ≃ₜ ℂ) (γ δ:Circle->ℂ) (γn δn:ℕ->Circle->ℂ) (hγ:Continuous γ) (hδ:Continuous δ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (tg:range γ=frontier (ag H)) (HG:range δ=frontier (ag K)) (AL: ∀ᶠ n in atTop,range (γn n)=frontier (ag (Hn n))) (HI: ∀ᶠ n in atTop,range (δn n)=frontier (ag (Kn n))) (md:TendstoUniformly γn γ atTop) (rb:TendstoUniformly δn δ atTop) (hHK:closure (ag H)⊆ag K) {z:ℂ} {zn:ℕ->ℂ} (hz:z∈ag K) (hzn:Tendsto zn atTop (𝓝 z)) (iz: ∀ᶠ n in atTop,zn n∈ag (Kn n)),∀ᶠ n in atTop,closure (ag (Hn n))⊆ag (Kn n):=by
 intro ag tg HG AL HI md rb hHK z zn hz hzn iz
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 obtain ⟨r,hr,xQ,_⟩:=Q0 (fun _:Unit=>H)
  (by intro i j hij;exact (hij (Subsingleton.elim _ _)).elim)
  (fun _=>ag K) (fun _=>b2 K) (fun _=>hHK)
 let r₀:=r Unit.unit
 let C:=H '' closedBall (0:ℂ) r₀
 let O:=H '' ball (0:ℂ) r₀
 have hC:IsCompact C:=(isCompact_closedBall (0:ℂ) r₀).image H.continuous
 have hO:IsOpen O:=H.isOpenMap _ isOpen_ball
 have hCO:O⊆C:=image_mono ball_subset_closedBall
 have hHC:closure (ag H)⊆O:=by
  rw [qB]
  exact image_mono (closedBall_subset_ball (hr Unit.unit))
 have hCK:C⊆ag K:=xQ Unit.unit
 have Al:=Ck H Hn γ γn hγ tg AL md hO hHC
 have ph:=Ch K Kn δ δn hδ HG
  HI rb hz hzn iz hC hCK
 filter_upwards [Al,ph] with n hn hn'
 exact hn.trans (hCO.trans hn')
lemma aeb {U:Set ℂ} (hU:IsOpen U) (cH:IsCompact (closure U)) {y:ℝ} (hne: ∃ z∈closure U,z.im=y) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 ∃ x:ℝ,bX y x∈frontier U ∧
   ∀ z∈closure U,z.im=y->x≤z.re:=by
 intro bX
 let K:=closure U∩{z:ℂ | z.im=y}
 have hK:IsCompact K:=cH.inter_right (isClosed_eq Complex.continuous_im continuous_const)
 have xE:K.Nonempty:=by
  obtain ⟨z,hz,hy⟩:=hne
  exact ⟨z,hz,hy⟩
 obtain ⟨x,hx⟩:=(hK.image Complex.continuous_re).exists_isLeast (xE.image Complex.re)
 obtain ⟨p,hp,hpx⟩:=hx.1
 have Ub:p=bX y x:=by
  apply Complex.ext
  ·exact hpx
  ·exact hp.2
 have Va:bX y x∈closure U:=Ub ▸ hp.1
 have lv: ∀ z∈closure U,z.im=y->x≤z.re:=by
  intro z hz hy
  exact hx.2 (mem_image_of_mem _ ⟨hz,hy⟩)
 have Vd:bX y x∉U:=by
  intro hxU
  have f0:(bX y) ⁻¹' U∈𝓝 x:=
   (hU.preimage (Qs y)).mem_nhds hxU
  obtain ⟨ε,hε,bV⟩:=Metric.mem_nhds_iff.mp f0
  have eb:x - ε/2∈ball x ε:=by
   rw [mem_ball,Real.dist_eq]
   rw [show x - ε/2 - x = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
   linarith
  have vw:bX y (x - ε/2)∈U:=bV eb
  have hbound:=lv (bX y (x - ε/2)) (subset_closure vw) rfl
  change x≤x - ε/2 at hbound
  linarith
 refine ⟨x,?_,lv⟩
 rw [frontier,hU.interior_eq]
 exact ⟨Va,Vd⟩
lemma aCK {W U:Set ℂ} (hW:IsOpen W) (hU:IsOpen U) (zZ:IsCompact (closure W)) (sR:IsCompact (closure U)) (hWU:closure W⊆U) {y:ℝ} (hne: ∃ z∈closure W,z.im=y) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 ∃ a b:ℝ,a<b∧bX y a∈frontier U ∧
   bX y b∈frontier W:=by
 intro bX
 obtain ⟨b,hb,TT⟩:=aeb hW zZ hne
 have hbU:bX y b∈U:=hWU (frontier_subset_closure hb)
 obtain ⟨a,ha,GV⟩:=aeb hU sR
  ⟨bX y b,subset_closure hbU,rfl⟩
 refine ⟨a,b,?_,ha,hb⟩
 have hab:a≤b:=GV _ (subset_closure hbU) rfl
 apply lt_of_le_of_ne hab
 intro he
 have haU:bX y a∈U:=he.symm ▸ hbU
 have hnot:bX y a∉U:=by
  simpa only [bX,hU.interior_eq] using ha.2
 exact hnot haU
lemma aRC {W U D:Set ℂ} (hW:IsOpen W) (hU:IsOpen U) (zZ:IsCompact (closure W)) (sR:IsCompact (closure U)) (hWU:closure W⊆U) {L:ℝ} (hUL:closure U⊆closedBall 0 L) (hUD:frontier U⊆D) (hWD:frontier W⊆D) {v:ℂ->ℝ} (hzero: ∀ z∈frontier U,v z=0) (bK: ∀ z∈frontier W,v z=1) {J:Set ℝ} (hJ:J⊆Complex.im '' closure W) :
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 ∀ y∈J,∃ a b:ℝ,a<b∧bX y a∈D ∧
   bX y b∈D∧bX y a∈closedBall 0 L ∧
   bX y b∈closedBall 0 L∧v (bX y a)=0 ∧
   v (bX y b)=1:=by
 intro bX
 intro y hy
 obtain ⟨z,hz,hzy⟩:=hJ hy
 obtain ⟨a,b,hab,ha,hb⟩:=aCK hW hU zZ sR
  hWU ⟨z,hz,hzy⟩
 exact ⟨a,b,hab,hUD ha,hWD hb,hUL (frontier_subset_closure ha),
  hUL (subset_closure (hWU (frontier_subset_closure hb))),hzero _ ha,bK _ hb⟩
set_option maxHeartbeats 480000 in
lemma az0 (H K:ℂ ≃ₜ ℂ) (Hn Kn:ℕ->ℂ ≃ₜ ℂ) (γ δ:Circle->ℂ) (γn δn:ℕ->Circle->ℂ) (hγ:Continuous γ) (hδ:Continuous δ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let bX (y:ℝ) (x:ℝ):ℂ:=⟨x,y⟩
 ∀ (tg:range γ=frontier (ag H)) (HG:range δ=frontier (ag K)) (AL: ∀ᶠ n in atTop,range (γn n)=frontier (ag (Hn n))) (HI: ∀ᶠ n in atTop,range (δn n)=frontier (ag (Kn n))) (md:TendstoUniformly γn γ atTop) (rb:TendstoUniformly δn δ atTop) (hHK:closure (ag H)⊆ag K) {z w:ℂ} {zn wn:ℕ->ℂ} (hz:z∈ag H) (hw:w∈ag K) (hzn:Tendsto zn atTop (𝓝 z)) (hwn:Tendsto wn atTop (𝓝 w)) (Vi: ∀ᶠ n in atTop,zn n∈ag (Hn n)) (U7: ∀ᶠ n in atTop,wn n∈ag (Kn n)) {C:Set ℂ} (hC:IsCompact C) (hCH:C⊆ag H) (D:ℕ->Set ℂ) (v:ℕ->ℂ->ℝ) {L:ℝ} (hbound: ∀ᶠ n in atTop,closure (ag (Kn n))⊆closedBall 0 L) (aV: ∀ᶠ n in atTop,frontier (ag (Hn n))⊆D n ∧
   frontier (ag (Kn n))⊆D n) (ra: ∀ᶠ n in atTop,
   (∀ p∈frontier (ag (Kn n)),v n p=0) ∧
   (∀ p∈frontier (ag (Hn n)),v n p=1)) {J:Set ℝ} (hJ:J⊆Complex.im '' C),∀ᶠ n in atTop,∀ y∈J,∃ a b:ℝ,a<b∧bX y a∈D n ∧
   bX y b∈D n∧bX y a∈closedBall 0 L ∧
   bX y b∈closedBall 0 L∧v n (bX y a)=0 ∧
   v n (bX y b)=1:=by
 intro ag bX tg HG AL HI md rb hHK z w zn wn hz hw hzn hwn Vi U7 C hC hCH D v L hbound aV ra J hJ
 have ip:=Ch H Hn γ γn
  hγ tg AL md hz hzn Vi hC hCH
 have s6:=adu H K Hn Kn γ δ γn δn
  hγ hδ tg HG AL HI md rb hHK hw hwn U7
 filter_upwards [ip,s6,hbound,aV,ra] with n hnC s6 hnB hnD hnv
 apply aRC
  (b2 (Hn n)) (b2 (Kn n))
  (fM (Hn n)) (fM (Kn n))
  s6 hnB hnD.2 hnD.1 hnv.1 hnv.2
 exact hJ.trans (image_mono (hnC.trans subset_closure))
end J
section J
open Metric al
lemma adU {G:Set Sphere} (hG:IsOpen G) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV:((↑):ℂ->Sphere) '' frontier (ag H)⊆G),∃ q:ℂ,(q:Sphere)∈G∧q∈ag H:=by
 intro ag aV
 obtain ⟨p,hp⟩:=(pw H).nonempty
 have hpG:p∈((↑):ℂ->Sphere) ⁻¹' G:=aV ⟨p,hp,rfl⟩
 exact mem_closure_iff_nhds.mp (frontier_subset_closure hp)
  (((↑):ℂ->Sphere) ⁻¹' G) ((hG.preimage OnePoint.continuous_coe).mem_nhds hpG)
end J
section J
open scoped ENNReal Manifold
set_option maxHeartbeats 480000 in
lemma aGN :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 let dk:Prop:=
  ∀ (D:Set ℂ),IsOpen D -> ∀ (f:ℂ->ℝ),ContDiffOn ℝ 1 f D →
   ∀ (q:ℂ->ℝ≥0∞),Measurable q-> sB D f q
 ∀ (aP:dk) (aD:bt) {A F V:Set ℂ} (hA:IsCompact A) (hAF:A⊆F) (hFA:IsClosed (F \ A)) (hV:IsOpen V) (hAV:A⊆V) (q:ℂ->ℝ≥0∞) (hq:Measurable q) (hq2:(∫⁻ z,q z ^ 2) < ∞),∃ (f:ℂ->ℝ) (t:ℝ),ContDiff ℝ (↑(⊤: ℕ∞)) f∧t∈Ioo 0 1 ∧
   IsOpen {z | t<f z}∧A⊆{z | t<f z} ∧
   IsCompact (closure {z | t<f z})∧closure {z | t<f z}⊆V ∧
   closure {z | t<f z}∩F=A∧IsCompact {z | f z=t} ∧
   fb f t∧Disjoint {z | f z=t} F ∧
   iu univ f q t < ∞:=by
 intro fb bt iu sB dk aP aD A F V hA hAF hFA hV hAV q hq hq2
 let O:=V∩(F \ A)ᶜ
 have hO:IsOpen O:=hV.inter hFA.isOpen_compl
 have hAO:A⊆O:=fun z hz=>⟨hAV hz,fun aI=>aI.2 hz⟩
 obtain ⟨f,t,hf,_,gJ,_,ht,eU,hAU,cH,Gp,
  a9,iL,_,aH⟩:=
  aCq aP aD hA hO hAO q hq hq2
 have SR:closure {z | t<f z}∩F=A:=by
  apply Subset.antisymm
  ·intro z hz
   by_contra hzA
   exact (Gp hz.1).2 ⟨hz.2,hzA⟩
  ·intro z hz
   exact ⟨subset_closure (hAU hz),hAF hz⟩
 have av:Disjoint {z | f z=t} F:=by
  apply disjoint_left.mpr
  intro z hz hzF
  have Vh:z∈tsupport f:=subset_tsupport f (by
   change f z≠0
   rw [hz]
   exact ht.1.ne')
  have hzA:z∈A:=by
   by_contra hnot
   exact (gJ Vh).2 ⟨hzF,hnot⟩
  have hh:=hAU hzA
  change t<f z at hh
  rw [hz] at hh
  exact hh.false
 exact ⟨f,t,hf,ht,eU,hAU,cH,fun z hz=>(Gp hz).1,
  SR,a9,iL,av,aH⟩
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma aAP {δ:ℝ} (hδ:0<δ) (w:ℝ × ℝ->ℂ) (hw:ContinuousOn w (Ioo (-δ) δ ×ˢ univ)) (hw0: ∀ p∈Ioo (-δ) δ ×ˢ (univ:Set ℝ),w p≠0) (hw1: ∀ p∈Ioo (-δ) δ ×ˢ (univ:Set ℝ),‖w p‖ ≤ 1) (q:ℝ->ℝ) (hq:Continuous q) (hq0:q 0=0) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 let d6:={z:ℂ // 0≤z.im}
 ∀ (aV: ∀ t,w (0,t)=b6 (q t:ℂ)),∃ L:ℝ × ℝ->d6,
   ContinuousOn L (Ioo (-δ) δ ×ˢ univ) ∧
   (∀ p∈Ioo (-δ) δ ×ˢ (univ:Set ℝ),b6 (L p).val=w p) ∧
   (∀ t,(L (0,t)).val=(q t:ℂ)):=by
 intro eR b6 d6 aV
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let mr (z:ℂ):d6:=
  ⟨⟨z.re,max z.im 0⟩,le_max_right _ _⟩
 let D:Set (ℝ × ℝ):=Ioo (-δ) δ ×ˢ univ
 have tX: ∀ {z:ℂ} (hz:z≠0),ContinuousAt bS z:=@tX
 have pU: ∀ (z:ℂ),‖b6 z‖ = Real.exp (-z.im):=@pU
 have qK: ∀ (z:ℂ),bS (b6 z)=(z.re:UnitAddCircle):=@qK
 have KD:Continuous mr:=@KD
 have wY: ∀ {z:ℂ} (hz:0≤z.im),(mr z).val=z:=@wY
 have hzero:(0,0)∈D:=⟨⟨by linarith,hδ⟩,mem_univ _⟩
 have hD:IsOpen D:=isOpen_Ioo.prod isOpen_univ
 let:ContractibleSpace D:=
  ((convex_Ioo (-δ) δ).prod convex_univ).contractibleSpace ⟨_,hzero⟩
 let:LocallyPathConnectedSpace D:=hD.locallyPathConnectedSpace
 have ha:ContinuousOn (bS∘w) D:=fun p hp =>
  (tX (hw0 p hp)).comp_continuousWithinAt (hw p hp)
 obtain ⟨u,hu,hu0,hup⟩:=Fx (bS∘w) ha hzero 0 (by
  change (0:UnitAddCircle)=bS (w (0,0))
  rw [aV,qK]
  simp only [Complex.ofReal_re,hq0,AddCircle.coe_zero])
 have huB:Continuous (fun t:ℝ=>u (0,t)):=
  hu.comp_continuous (continuous_const.prodMk continuous_id)
   (fun _=>⟨hzero.1,mem_univ _⟩)
 have gl:=H9 huB hq (fun t=>by
  rw [hup (0,t) ⟨hzero.1,mem_univ _⟩]
  change bS (w (0,t))=(q t:UnitAddCircle)
  rw [aV,qK,Complex.ofReal_re])
 have aTN (t:ℝ):u (0,t)=q t:=by
  have he:=gl.apply_eq_of_preconnectedSpace t 0
  rw [hu0,hq0] at he
  linarith
 let Ψ:ℝ × ℝ->ℂ:=fun p=>(u p:ℂ)+((-Real.log ‖w p‖: ℝ):ℂ)*Complex.I
 have him (p):(Ψ p).im = -Real.log ‖w p‖:=by simp [Ψ]
 have hre (p):(Ψ p).re=u p:=by simp [Ψ]
 have hc:ContinuousOn Ψ D:=
  (Complex.continuous_ofReal.comp_continuousOn hu).add
   ((Complex.continuous_ofReal.comp_continuousOn
    ((hw.norm.log (fun p hp=>norm_ne_zero_iff.mpr (hw0 p hp))).neg)).mul_const _)
 have hn (p) (hp:p∈D):0≤(Ψ p).im:=by
  rw [him]
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hw1 p hp))
 let L:ℝ × ℝ->d6:=fun p=> mr (Ψ p)
 have hLv (p) (hp:p∈D):(L p).val=Ψ p:=wY (hn p hp)
 refine ⟨L,KD.comp_continuousOn hc,?_,?_⟩
 ·intro p hp
  rw [hLv p hp]
  apply Complex.ext_norm_arg
  ·rw [pU,him,neg_neg,
    Real.exp_log (norm_pos_iff.mpr (hw0 p hp))]
  ·apply Complex.arg_coe_angle_eq_iff.mp
   apply (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective
   change bS (b6 (Ψ p))=bS (w p)
   rw [qK,hre]
   exact hup p hp
 ·intro t
  rw [hLv (0,t) ⟨hzero.1,mem_univ _⟩]
  apply Complex.ext
  ·simpa only [Complex.ofReal_re,hre] using aTN t
  ·rw [him,aV,pU]
   simp
lemma biP {δ:ℝ} (hδ:0<δ) :
 let d6:={z:ℂ // 0≤z.im}
 ∀ (L:ℝ × ℝ->d6) (hL:ContinuousOn L (Ioo (-δ) δ ×ˢ univ)) (q:ℝ->ℝ) (aV: ∀ t,(L (0,t)).val=(q t:ℂ)),∀ ε>0,∃ η>0,η<δ ∧ ∀ ρ∈Ioo (-η) η,
   ∀ t∈Icc (0:ℝ) 1,dist (L (ρ,t)).val (q t:ℂ)<ε:=by
 intro d6 L hL q aV
 let K:Set (ℝ × ℝ):=Icc (-δ/2) (δ/2) ×ˢ Icc 0 1
 have hKD:K⊆Ioo (-δ) δ ×ˢ (univ:Set ℝ):=by
  rintro ⟨ρ,t⟩ ⟨hρ,_⟩
  exact ⟨⟨by linarith [hρ.1],by linarith [hρ.2]⟩,mem_univ _⟩
 have hu:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
  ((continuous_subtype_val.comp_continuousOn hL).mono hKD)
 intro ε hε
 obtain ⟨d,hd,ff⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
 let η:=min (δ/4) (d/2)
 have hη:0<η:=lt_min (by linarith) (half_pos hd)
 refine ⟨η,hη,(min_le_left _ _).trans_lt (by linarith),?_⟩
 intro ρ hρ t ht
 have hr: |ρ| < η:=abs_lt.mpr hρ
 have aXi:(ρ,t)∈K:=by
  refine ⟨⟨?_,?_⟩,ht⟩ <;> dsimp only [η] at hr <;>
   have hh:=min_le_left (δ/4) (d/2) <;> linarith [(abs_lt.mp hr).1,(abs_lt.mp hr).2]
 have h0K:(0,t)∈K:=⟨⟨by linarith,by linarith⟩,ht⟩
 have hp:dist (ρ,t) (0,t)<d:=by
  rw [Prod.dist_eq,dist_self,max_eq_left (show (0:ℝ)≤dist ρ 0 from dist_nonneg),Real.dist_eq,sub_zero]
  exact hr.trans_le ((show η≤d/2 from min_le_right _ _).trans (by linarith))
 simpa only [Function.comp_apply,aV] using ff (ρ,t) aXi (0,t) h0K hp
lemma oX.Qk {f:Sphere->Sphere} {z:ℂ} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let oX (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧ContDiffAt ℝ (⊤: ℕ∞) (c3 f p) (chart p p)
 ∀ (hf:oX f (z:Sphere)) (bj:f (z:Sphere)≠OnePoint.infty),ContDiffAt ℝ (⊤: ℕ∞) (fun w:ℂ=>finiteCoord (f (w:Sphere))) z:=by
 intro c3 oX hf bj
 let bo (f:Sphere->Sphere) (x:ℝ × ℝ):ℝ × ℝ:=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x:ℂ):Sphere)))
 have hs:oX f
   ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z):ℂ):Sphere):=by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
 have GC:f ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z):ℂ):Sphere) ≠
   OnePoint.infty:=by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using bj
 have h:=Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
  ((_root_.OMA.S_arxiv_2603_15098.oX.Ql hs GC).comp z Complex.equivRealProdCLM.contDiff.contDiffAt)
 simpa only [Function.comp_def,bo,ContinuousLinearEquiv.symm_apply_apply] using h
end J
section J
open Metric
lemma aoN (c:ℂ) (r:ℝ) (hr:0<r) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 let Eg (c:ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  Ca (Homeomorph.addRight c) r hr
 ag (Eg c r hr)=ball c r:=by
 intro ag Ca Eg
 have If: ∀ (H:ℂ ≃ₜ ℂ) {r:ℝ} (hr:0<r),ag (Ca H r hr)=H '' ball (0:ℂ) r:=@If
 unfold Eg;rw [If _ hr]
 ext z
 constructor
 ·rintro ⟨w,hw,rfl⟩
  rw [mem_ball,dist_eq_norm]
  change ‖(w+c) - c‖ < r
  simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hw
 ·intro hz
  refine ⟨z - c,?_,?_⟩
  ·simpa only [mem_ball,dist_eq_norm,sub_zero] using hz
  ·simp
lemma YR (c:ℂ) (r:ℝ) (hr:0<r) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 let Eg (c:ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  Ca (Homeomorph.addRight c) r hr
 closure (ag (Eg c r hr))=closedBall c r:=by
 intro ag Ca Eg
 have aoN: ∀ (c:ℂ) (r:ℝ) (hr:0<r),ag (Eg c r hr)=ball c r:=@aoN
 rw [aoN c r hr,closure_ball _ hr.ne']
lemma aF7 {f:ℂ->ℂ} {G W:Set ℂ} (hG:IsOpen G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hW:IsOpen W) {a:ℂ} (ha:a∈f '' G) (haW:a∈W) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∃ (H:ℂ ≃ₜ ℂ) (δ:ℝ),0<δ ∧
   closure (ag H)⊆G∧closedBall a δ⊆f '' ag H∩W:=by
 intro ag
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 let Eg (c:ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  Ca (Homeomorph.addRight c) r hr
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have aoN: ∀ (c:ℂ) (r:ℝ) (hr:0<r),ag (Eg c r hr)=ball c r:=@aoN
 have YR: ∀ (c:ℂ) (r:ℝ) (hr:0<r),closure (ag (Eg c r hr))=closedBall c r:=@YR
 obtain ⟨p,hp,rfl⟩:=ha
 obtain ⟨r,hr,hrG⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hp)
 let H:=Eg p r hr
 have hHG:closure (ag H)⊆G:=by
  dsimp only [H]
  rw [YR p r hr]
  exact hrG
 have hpH:p∈ag H:=by
  dsimp only [H]
  rw [aoN p r hr]
  simpa only [mem_ball,dist_self] using hr
 have eU:IsOpen (f '' ag H∩W):=
  (ho _ (b2 H) (subset_closure.trans hHG)).inter hW
 obtain ⟨δ,hδ,uy⟩:=Metric.nhds_basis_closedBall.mem_iff.mp
  (eU.mem_nhds ⟨mem_image_of_mem _ hpH,haW⟩)
 exact ⟨H,δ,hδ,hHG,uy⟩
lemma a1h (H:ℂ ≃ₜ ℂ) {c:ℂ} {R:ℝ} (hR:0<R) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hbound:frontier (ag H)⊆closedBall c R),closure (ag H)⊆closedBall c R:=by
 intro ag hbound
 let Ca (H:ℂ ≃ₜ ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  (Homeomorph.mulLeft₀ (r:ℂ) (by exact_mod_cast hr.ne')).trans H
 let Eg (c:ℂ) (r:ℝ) (hr:0<r):ℂ ≃ₜ ℂ:=
  Ca (Homeomorph.addRight c) r hr
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have fM: ∀ (H:ℂ ≃ₜ ℂ),IsCompact (closure (ag H)):=@fM
 have amf: ∀ {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))) {U:Set ℂ} (hU:IsOpen U) (F9:Bornology.IsBounded U) (a5:frontier U ⊆ ⋃ i,closure (ag (H i))),U ⊆ ⋃ i,closure (ag (H i)):=@amf
 have YR: ∀ (c:ℂ) (r:ℝ) (hr:0<r),closure (ag (Eg c r hr))=closedBall c r:=@YR
 have ds:ag H⊆closedBall c R:=by
  have h:=amf
   (fun _:Unit=>Eg c R hR) (by intro i j hij;exact (hij (Subsingleton.elim i j)).elim)
   (b2 H) ((fM H).isBounded.subset subset_closure)
   (show frontier (ag H) ⊆ ⋃ _:Unit,
    closure (ag (Eg c R hR)) from by
    intro z hz
    exact mem_iUnion.mpr ⟨(),by rw [YR c R hR];exact hbound hz⟩)
  simpa only [iUnion_const,YR] using h
 exact closure_minimal ds isClosed_closedBall
lemma aiR (c z:ℂ) {r:ℝ} (hr:0≤r) :
  infDist z (closedBall c r)=max (dist z c - r) 0:=by
 by_cases hz:dist z c≤r
 ·rw [infDist_zero_of_mem (mem_closedBall.mpr hz),max_eq_right (sub_nonpos.mpr hz)]
 ·rw [MU c z hr (lt_of_not_ge hz),
   max_eq_left (sub_nonneg.mpr (le_of_not_ge hz))]
lemma bd1 (c d z w:ℂ) {r s:ℝ} (hr:0≤r) (hs:0≤ s) :
  |infDist z (closedBall c r) - infDist w (closedBall d s)| ≤
   dist z w+dist c d + |r - s|:=by
 rw [aiR c z hr,aiR d w hs]
 calc
  _≤ max |(dist z c - r) - (dist w d - s)| |(0:ℝ) - 0|:=
   abs_max_sub_max_le_max _ _ _ _
  _ = |(dist z c - dist w d) - (r - s)|:=by
   rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
   congr 1
   ring
  _ ≤ |dist z c - dist w d| + |r - s|:=by
   simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (dist z c - dist w d) (-(r - s))
  _≤dist z w+dist c d + |r - s|:=by
   exact add_le_add (by simpa only [Real.dist_eq] using dist_dist_dist_le z c w d) le_rfl
set_option maxHeartbeats 480000 in
lemma aoM (f g:ℝ->ℂ) (hf:Continuous f) (hg:Continuous g) (c d:ℂ) {r s:ℝ} (hr:0≤r) (hs:0≤ s) (v:ℝ->ℝ) (hv:ContDiff ℝ (⊤: ℕ∞) v) {e M:ℝ} (he:0≤e) (iW: ∀ t∈Icc (0:ℝ) 1,dist (f t) (g t)≤e) (dJ: ∀ t∈Icc (0:ℝ) 1,|deriv v t| ≤ M) :
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 |tI f c r v - tI g d s v| ≤
    (e+dist c d + |r - s|)*M:=by
 intro tI
 have hdv:Continuous (deriv v):=hv.continuous_deriv (by simp)
 have hfi:IntervalIntegrable (fun t=> infDist (f t) (closedBall c r)*deriv v t) volume 0 1:=((continuous_infDist_pt _).comp hf).mul hdv |>.intervalIntegrable 0 1
 have hgi:IntervalIntegrable (fun t=> infDist (g t) (closedBall d s)*deriv v t) volume 0 1:=((continuous_infDist_pt _).comp hg).mul hdv |>.intervalIntegrable 0 1
 unfold tI
 rw [← intervalIntegral.integral_sub hfi hgi]
 have hb: ∀ t∈Ioc (0:ℝ) 1,
    ‖infDist (f t) (closedBall c r)*deriv v t -
     infDist (g t) (closedBall d s)*deriv v t‖ ≤
    (e+dist c d + |r - s|)*M:=by
  intro t ht
  have ht':t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2⟩
  have eg:=(bd1 c d (f t) (g t) hr hs).trans
    (add_le_add (add_le_add (iW t ht') le_rfl) le_rfl)
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right eg (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (dJ t ht') (by positivity))
 simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
  intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=(1:ℝ))
    (fun t ht=>hb t (by simpa only [uIoc_of_le zero_le_one] using ht))
end J
section J
open Metric al
set_option maxHeartbeats 480000 in
lemma at3 (O:Set ℂ) (hO:IsOpen O) (u:ℂ->UnitAddCircle) :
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
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 ∀ (hu:bZ u O) (γ:ℝ->ℂ) (hγ:Differentiable ℝ γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)) (c:ℂ) (r:ℝ),fl (fun z=> infDist z (closedBall c r)) u γ =
    tI γ c r v:=by
 intro bZ gu iH k0 bL d3 fl tI hu γ hγ gp v hv bd c r
 exact zf hO hu _ γ hγ gp v hv bd
end J
section J
open Metric
open scoped NNReal
lemma aaJ (γ:ℝ->ℂ) (hγ:Continuous γ) (c:ℂ) (r:ℝ≥0) (v:ℝ->ℝ) :
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 let BN (γ:ℝ->ℂ) (hγ:Continuous γ):C(unitInterval,ℂ):=
  ⟨fun t=>γ t,hγ.comp continuous_subtype_val⟩
 ve v (BN γ hγ,c,r) =
    tI γ c r v:=by
 intro tI Pc ve BN
 apply intervalIntegral.integral_congr
 intro t ht
 have ht':t∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using ht
 change infDist (γ (projIcc 0 1 zero_le_one t)) (closedBall c (r:ℝ))*deriv v t=_
 rw [coe_projIcc,min_eq_right ht'.2,max_eq_right ht'.1]
set_option maxHeartbeats 480000 in
lemma as4 (v:ℝ->ℝ) (hv:ContDiff ℝ (⊤: ℕ∞) v) :
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 ∃ L:ℝ≥0,LipschitzWith L (ve v):=by
 intro tI Pc ve
 obtain ⟨M,hM⟩:=(isCompact_Icc:IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
  (hv.continuous_deriv (by simp)).continuousOn
 have hM0:0≤M:=le_trans (norm_nonneg _) (hM 0 (by simp))
 refine ⟨⟨3*M,by positivity⟩,LipschitzWith.of_dist_le_mul ?_⟩
 intro p q
 have h:=aoM
  (p.1∘projIcc 0 1 zero_le_one) (q.1∘projIcc 0 1 zero_le_one)
  (p.1.continuous.comp continuous_projIcc) (q.1.continuous.comp continuous_projIcc)
  p.2.1 q.2.1 p.2.2.property q.2.2.property v hv (dist_nonneg (x:=p.1) (y:=q.1))
  (fun t _=>ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one t))
  (fun t ht=>by simpa only [Real.norm_eq_abs] using hM t ht)
 have hf:dist p.1 q.1≤dist p q:=by
  exact le_max_left _ _
 have hc:dist p.2.1 q.2.1≤dist p q:=
  (le_max_left _ _).trans (le_max_right _ _)
 have hr: |(p.2.2:ℝ) - q.2.2| ≤ dist p q:=by
  change dist p.2.2 q.2.2≤dist p q
  exact (le_max_right _ _).trans (le_max_right _ _)
 change |ve v p - ve v q| ≤ 3*M*dist p q
 have hs:dist p.1 q.1+dist p.2.1 q.2.1 + |(p.2.2:ℝ) - q.2.2| ≤ 3*dist p q:=by
  linarith
 exact h.trans ((mul_le_mul_of_nonneg_right hs hM0).trans_eq (by ring))
lemma awX (v:ℝ->ℝ) (hv:ContDiff ℝ (⊤: ℕ∞) v) :
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 Continuous (ve v):=by
 intro tI Pc ve
 exact (as4 v hv).choose_spec.continuous
lemma ajK (v:ℝ->ℝ) (hv:ContDiff ℝ (⊤: ℕ∞) v) (iG:ℝ) :
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 let y8 (v:ℝ->ℝ) (iG:ℝ):Set Pc:=
  {p | iG < |ve v p|}
 IsOpen (y8 v iG):=by
 intro tI Pc ve y8
 exact isOpen_lt continuous_const (awX v hv).abs
end J
section J
open Metric al
open scoped NNReal
set_option maxHeartbeats 480000 in
lemma Rb {O:Set ℂ} (hO:IsOpen O) {w:ℂ->UnitAddCircle} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 ∀ (hw:bZ w O) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O),∃ v:ℝ->ℝ,ContDiff ℝ (⊤: ℕ∞) v ∧ ∀ t,(v t:UnitAddCircle)=w (γ t):=by
 intro bZ hw γ hγ gp
 have Kx: ∀ {O:Set ℂ} {u:ℂ->UnitAddCircle} (hu:bZ u O) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) {v:ℝ->ℝ} (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),ContDiff ℝ (⊤: ℕ∞) v:=@Kx
 let:ContractibleSpace (univ:Set ℝ):=convex_univ.contractibleSpace Set.univ_nonempty
 let:LocallyPathConnectedSpace (univ:Set ℝ):=isOpen_univ.locallyPathConnectedSpace
 have hc:Continuous (w∘γ):=
  continuous_iff_continuousAt.mpr (fun t =>
   ((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hw).continuousAt (hO.mem_nhds (gp t))).comp hγ.continuous.continuousAt)
 obtain ⟨v,hv,_,hp⟩:=Fx (w∘γ) hc.continuousOn
  (mem_univ 0) ((AddCircle.equivIco (1:ℝ) 0 (w (γ 0))):ℝ) (by
   simp only [Function.comp_apply,AddCircle.coe_equivIco])
 have hv':=continuousOn_univ.mp hv
 have hp': ∀ t,(v t:UnitAddCircle)=w (γ t):=fun t=>hp t (mem_univ t)
 exact ⟨v,Kx hw hγ gp hv' hp',hp'⟩
lemma awy
  {O:Set ℂ} {f:ℂ->ℂ} (hf:ContDiffOn ℝ (⊤: ℕ∞) f O)
  (c:ℂ) {r:ℝ} (hr:0≤r)
  (lS: ∀ z∈O,r<dist (f z) c) :
  ContDiffOn ℝ (⊤: ℕ∞) (fun z=> infDist (f z) (closedBall c r)) O:=by
 have hne: ∀ z∈O,f z≠c:=by
  intro z hz h
  have:=lS z hz
  rw [h,dist_self] at this
  linarith
 have hs:=(hf.dist ℝ contDiffOn_const hne).sub (contDiffOn_const (c:=r))
 apply hs.congr
 intro z hz
 exact MU c (f z) hr (lS z hz)
set_option maxHeartbeats 480000 in
lemma atZ {O:Set ℂ} (hO:IsOpen O) {w:ℂ->UnitAddCircle} :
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
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 let BN (γ:ℝ->ℂ) (hγ:Continuous γ):C(unitInterval,ℂ):=
  ⟨fun t=>γ t,hγ.comp continuous_subtype_val⟩
 ∀ (hw:bZ w O) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) (f:ℂ->ℂ) (hf:ContinuousOn f O) (c:ℂ) (r:ℝ≥0) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=w (γ t)),fl (fun z=> infDist (f z) (closedBall c (r:ℝ))) w γ =
    ve v
     (BN (f∘γ) (hf.comp_continuous hγ.continuous gp),c,r):=by
 intro bZ gu iH k0 bL d3 fl tI Pc ve BN hw γ hγ gp f hf c r v hv bd
 have zf: ∀ {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} (hu:bZ u O) (φ:ℂ->ℝ) (γ:ℝ->ℂ) (hγ:Differentiable ℝ γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),fl φ u γ = ∫ t in (0:ℝ)..1,φ (γ t)*deriv v t:=@zf
 have aaJ: ∀ (γ:ℝ->ℂ) (hγ:Continuous γ) (c:ℂ) (r:ℝ≥0) (v:ℝ->ℝ),ve v (BN γ hγ,c,r)=tI γ c r v:=@aaJ
 rw [aaJ,
  zf hO hw _ γ (hγ.differentiable (by simp)) gp v hv bd]
 rfl
 all_goals exact hf.comp_continuous hγ.continuous gp
lemma aD1 {O:Set ℂ} (hO:IsOpen O) {w:ℂ->UnitAddCircle} :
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
 let tI (f:ℝ->ℂ) (c:ℂ) (r:ℝ) (v:ℝ->ℝ):ℝ:=
   ∫ t in (0:ℝ)..1,infDist (f t) (closedBall c r)*deriv v t
 let Pc:=C(unitInterval,ℂ) × (ℂ × ℝ≥0)
 let ve (v:ℝ->ℝ) (p:Pc):ℝ:=
  tI (p.1∘projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
 let BN (γ:ℝ->ℂ) (hγ:Continuous γ):C(unitInterval,ℂ):=
  ⟨fun t=>γ t,hγ.comp continuous_subtype_val⟩
 let y8 (v:ℝ->ℝ) (iG:ℝ):Set Pc:=
  {p | iG < |ve v p|}
 ∀ (hw:bZ w O) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) (f:ℂ->ℂ) (hf:ContinuousOn f O) (c:ℂ) (r:ℝ≥0) (iG:ℝ) (gH:iG < |fl (fun z=> infDist (f z) (closedBall c (r:ℝ))) w γ|),∃ v:ℝ->ℝ,ContDiff ℝ (⊤: ℕ∞) v ∧
    (∀ t,(v t:UnitAddCircle)=w (γ t)) ∧
    IsOpen (y8 v iG) ∧
    (BN (f∘γ) (hf.comp_continuous hγ.continuous gp),c,r) ∈
     y8 v iG:=by
 intro bZ gu iH k0 bL d3 fl tI Pc ve BN y8 hw γ hγ gp f hf c r iG gH
 have atZ: ∀ {O:Set ℂ} (hO:IsOpen O) {w:ℂ->UnitAddCircle} (hw:bZ w O) {γ:ℝ->ℂ} (hγ:ContDiff ℝ (⊤: ℕ∞) γ) (gp: ∀ t,γ t∈O) (f:ℂ->ℂ) (hf:ContinuousOn f O) (c:ℂ) (r:ℝ≥0) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=w (γ t)),fl (fun z=> infDist (f z) (closedBall c (r:ℝ))) w γ=ve v (BN (f∘γ) (hf.comp_continuous hγ.continuous gp),c,r):=@atZ
 obtain ⟨v,hv,bd⟩:=Rb hO hw hγ gp
 refine ⟨v,hv,bd,ajK v hv iG,?_⟩
 change iG < |ve v _|
 rwa [← atZ hO hw hγ gp f hf c r v hv.continuous bd]
end J
section J
open Metric
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aAW
  (f:ℕ->ℝ->ℂ) (g:ℝ->ℂ)
  (hf:TendstoUniformlyOn f g atTop (Icc (0:ℝ) 1)) :
  ∃ e:ℕ->ℝ,(∀ n,0≤e n)∧Tendsto e atTop (𝓝 0) ∧
   ∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) 1,dist (f n t) (g t)≤e n:=by
 classical
 let D (n:ℕ):=(fun t=>dist (f n t) (g t)) '' Icc (0:ℝ) 1
 have hD (n):(D n).Nonempty:=⟨dist (f n 0) (g 0),0,⟨le_rfl,zero_le_one⟩,rfl⟩
 let e (n:ℕ):=if h:BddAbove (D n) then sSup (D n) else 0
 have he (n):0≤e n:=by
  by_cases h:BddAbove (D n)
  ·exact (dist_nonneg:0≤dist (f n 0) (g 0)).trans
    (by simp only [e,dif_pos h];exact le_csSup h ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩)
  ·simp only [e,dif_neg h,le_refl]
 have hε (δ:ℝ) (hδ:0<δ) :
   ∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) 1,dist (f n t) (g t)<δ:=by
  simpa only [dist_comm] using (Metric.tendstoUniformlyOn_iff.mp hf δ hδ)
 have gy {n:ℕ} {δ:ℝ}
   (h: ∀ t∈Icc (0:ℝ) 1,dist (f n t) (g t)<δ):BddAbove (D n):=by
  refine ⟨δ,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (h t ht).le
 refine ⟨e,he,?_,?_⟩
 ·apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hε (δ/2) (half_pos hδ)] with n hn
  have hnB:=gy hn
  have hle:e n≤δ/2:=by
   simp only [e,dif_pos hnB]
   exact csSup_le (hD n) (by rintro _ ⟨t,ht,rfl⟩;exact (hn t ht).le)
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (he n)] using
   (hle.trans_lt (half_lt_self hδ))
 ·filter_upwards [hε 1 zero_lt_one] with n hn t ht
  simp only [e,dif_pos (gy hn)]
  exact le_csSup (gy hn) ⟨t,ht,rfl⟩
end J
section J
open scoped ENNReal
lemma XM {D:Set (EuclideanSpace ℝ (Fin 2))} {w:(EuclideanSpace ℝ (Fin 2))->ℝ} {x:(EuclideanSpace ℝ (Fin 2))} (hx:x∈D) :
 let wG (D:Set (EuclideanSpace ℝ (Fin 2))) (w:(EuclideanSpace ℝ (Fin 2))->ℝ):(EuclideanSpace ℝ (Fin 2))->ℝ:=by
  classical
  exact D.piecewise w (fun _=>0)
 wG D w x=w x:=by
 intro wG
 classical
 exact piecewise_eq_of_mem D w (fun _=>0) hx
lemma a68 {D:Set (EuclideanSpace ℝ (Fin 2))} (hD:IsOpen D) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} (hw:ContinuousOn w D) :
 let wG (D:Set (EuclideanSpace ℝ (Fin 2))) (w:(EuclideanSpace ℝ (Fin 2))->ℝ):(EuclideanSpace ℝ (Fin 2))->ℝ:=by
  classical
  exact D.piecewise w (fun _=>0)
 Measurable (wG D w):=by
 intro wG
 classical
 exact hw.measurable_piecewise continuousOn_const hD.measurableSet
lemma ama {D:Set (EuclideanSpace ℝ (Fin 2))} {w:(EuclideanSpace ℝ (Fin 2))->ℝ} (hw:ContDiffOn ℝ (⊤: ℕ∞) w D) :
 let wG (D:Set (EuclideanSpace ℝ (Fin 2))) (w:(EuclideanSpace ℝ (Fin 2))->ℝ):(EuclideanSpace ℝ (Fin 2))->ℝ:=by
  classical
  exact D.piecewise w (fun _=>0)
 ContDiffOn ℝ (⊤: ℕ∞) (wG D w) D:=by
 intro wG
 exact hw.congr (fun _ hx=>XM hx)
lemma amb {D:Set (EuclideanSpace ℝ (Fin 2))} (hD:IsOpen D) (w:(EuclideanSpace ℝ (Fin 2))->ℝ) {x:(EuclideanSpace ℝ (Fin 2))} (hx:x∈D) :
 let wG (D:Set (EuclideanSpace ℝ (Fin 2))) (w:(EuclideanSpace ℝ (Fin 2))->ℝ):(EuclideanSpace ℝ (Fin 2))->ℝ:=by
  classical
  exact D.piecewise w (fun _=>0)
 fderiv ℝ (wG D w) x=fderiv ℝ w x:=by
 intro wG
 have he:wG D w=ᶠ[𝓝 x] w:=by
  filter_upwards [hD.mem_nhds hx] with y hy
  exact XM hy
 exact he.fderiv_eq
lemma amc {D:Set (EuclideanSpace ℝ (Fin 2))} (hD:IsOpen D) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} {i:Fin 2} (hw:MemLp (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict D)) :
 let wG (D:Set (EuclideanSpace ℝ (Fin 2))) (w:(EuclideanSpace ℝ (Fin 2))->ℝ):(EuclideanSpace ℝ (Fin 2))->ℝ:=by
  classical
  exact D.piecewise w (fun _=>0)
 MemLp (fun x=>(fderiv ℝ (wG D w) x) (EuclideanSpace.single i 1))
   2 (volume.restrict D):=by
 intro wG
 apply hw.ae_eq
 filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
 rw [amb hD w hx]
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma bcv {D:Set (ℝ × ℝ)} (hD:IsOpen D) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 ∀ (hw:ContDiffOn ℝ (⊤: ℕ∞) w (bk ⁻¹' D)) (i:Fin 2) (hi:MemLp (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1))
   2 (volume.restrict (bk ⁻¹' D))),eLpNorm (fun p=>(fderiv ℝ (w∘bk.symm) p)
    (if i=0 then (1,0) else (0,1))) 2 (volume.restrict D) =
   eLpNorm (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1))
    2 (volume.restrict (bk ⁻¹' D)):=by
 intro bk hw i hi
 have hmp:MeasurePreserving bk.symm (volume.restrict D)
   (volume.restrict (bk ⁻¹' D)):=by
  have he:=Fq.restrict_preimage (hD.preimage bk.continuous).measurableSet
  have hs':bk.symm ⁻¹' (bk ⁻¹' D)=D:=by
   ext x
   simp only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
  rw [hs'] at he
  exact he
 have heq:(fun p=>(fderiv ℝ (w∘bk.symm) p)
    (if i=0 then (1,0) else (0,1)))=ᵐ[volume.restrict D]
   (fun p=>(fderiv ℝ w (bk.symm p)) (EuclideanSpace.single i 1)):=by
  filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
  exact Ys hD hw hp i
 have he:=eLpNorm_comp_measurePreserving (p:=(2:ℝ≥0∞)) hi.aestronglyMeasurable hmp
 exact (eLpNorm_congr_ae (p:=(2:ℝ≥0∞)) heq).trans he
lemma bcx {D:Set (ℝ × ℝ)} (hD:IsOpen D) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let wG (D:Set (EuclideanSpace ℝ (Fin 2))) (w:(EuclideanSpace ℝ (Fin 2))->ℝ):(EuclideanSpace ℝ (Fin 2))->ℝ:=by
  classical
  exact D.piecewise w (fun _=>0)
 ∀ (hw:ContDiffOn ℝ (⊤: ℕ∞) w (bk ⁻¹' D)) (i:Fin 2) (hi:MemLp (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1))
   2 (volume.restrict (bk ⁻¹' D))),eLpNorm (fun p =>
    (fderiv ℝ ((wG (bk ⁻¹' D) w) ∘
     bk.symm) p) (if i=0 then (1,0) else (0,1)))
    2 (volume.restrict D) =
   eLpNorm (fun x=>(fderiv ℝ w x) (EuclideanSpace.single i 1))
    2 (volume.restrict (bk ⁻¹' D)):=by
 intro bk wG hw i hi
 have hΩ:=hD.preimage bk.continuous
 rw [bcv hD (ama hw) i
  (amc hΩ hi)]
 apply eLpNorm_congr_ae
 filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
 rw [amb hΩ w hx]
end J
section J
open scoped Classical
variable {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)]
lemma bga {G:Set Sphere} {w:(EuclideanSpace ℝ (Fin 2))->ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 let fG (G:Set Sphere):Set (EuclideanSpace ℝ (Fin 2)):=cC ⁻¹' G
 let mn (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (p:Sphere):ℝ:=by
  classical
  exact if p=OnePoint.infty then 0 else w (c4.symm (finiteCoord p))
 ∀ (hw: ∀x∈fG G,w x∈Icc 0 1),∀p∈G,mn w p∈Icc 0 1:=by
 intro bk c4 cC fG mn hw
 have Jk (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (z:ℂ):mn w (z:Sphere)=w (c4.symm z):=Jk (w:=w) (z:=z)
 intro p hp
 cases p using OnePoint.rec with
 | infty=> simp [mn]
 | coe z =>
  rw [Jk]
  apply hw
  change (c4 (c4.symm z):Sphere)∈G
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp
end J
section J
open scoped ENNReal
lemma a6r (L:ℂ →L[ℝ] ℝ) :
  ‖L‖ ≤ |L 1| + |L Complex.I|:=by
 apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
 intro z
 have kP:z=z.re • (1:ℂ)+z.im • Complex.I:=by
  apply Complex.ext <;> simp
 calc
  ‖L z‖ = ‖z.re • L 1+z.im • L Complex.I‖:=by
   conv_lhs=>rw [kP,map_add,map_smul,map_smul]
  _ ≤ ‖z.re • L 1‖ + ‖z.im • L Complex.I‖:=norm_add_le _ _
  _ = |z.re| * |L 1| + |z.im| * |L Complex.I|:=by simp only [norm_smul,Real.norm_eq_abs]
  _ ≤ ‖z‖ * |L 1| + ‖z‖ * |L Complex.I|:=
   add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))
  _=(|L 1| + |L Complex.I|) * ‖z‖:=by ring
end J
section J
open scoped ENNReal NNReal
lemma a2y
  {X Y:Type} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {f:X->Y} (hf:Measurable f) {K:ℝ≥0} {S:Set X}
  (hK:LipschitzOnWith K f S) :
  (μH[1]:Measure Y).restrict (f '' S) ≤
   (K:ℝ≥0∞) • ((μH[1]:Measure X).restrict S).map f:=by
 apply Measure.le_iff.mpr
 intro T hT
 rw [Measure.restrict_apply hT,Measure.smul_apply,Measure.map_apply hf hT,
  Measure.restrict_apply (hf hT)]
 have heq:T∩f '' S=f '' (f ⁻¹' T∩S):=by
  ext y
  constructor
  ·rintro ⟨hy,x,hx,rfl⟩
   exact ⟨x,⟨hy,hx⟩,rfl⟩
  ·rintro ⟨x,⟨hx,hxS⟩,rfl⟩
   exact ⟨hx,x,hxS,rfl⟩
 rw [heq]
 simpa only [ENNReal.rpow_one,smul_eq_mul] using
  (hK.mono inter_subset_right).hausdorffMeasure_image_le (by norm_num:(0:ℝ)≤1)
lemma a2z
  {X Y:Type} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {f:X->Y} (hf:Measurable f) {K:ℝ≥0} {S:Set X}
  (hK:LipschitzOnWith K f S) (g:Y->ℝ≥0∞) (hg:Measurable g) :
  (∫⁻y in f '' S,g y ∂(μH[1]:Measure Y)) ≤
   (K:ℝ≥0∞) * ∫⁻x in S,g (f x) ∂(μH[1]:Measure X):=by
 calc
  _ ≤ ∫⁻y,g y ∂((K:ℝ≥0∞) • ((μH[1]:Measure X).restrict S).map f):=
   lintegral_mono' (a2y hf hK) le_rfl
  _=_:=by rw [lintegral_smul_measure,lintegral_map hg hf,smul_eq_mul]
set_option maxHeartbeats 480000 in
lemma a2k
  {X Y:Type} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {f:X->Y} (hf:Measurable f) (A:ℕ->Set X)
  (hA: ∀n,MeasurableSet (A n)) (av:Pairwise (Disjoint on A))
  (ay: ⋃n,A n=univ) (K:ℕ->ℝ≥0)
  (hK: ∀n,LipschitzOnWith (K n) f (A n))
  (w:X->ℝ≥0∞)
  (eg: ∀n x,x∈A n->(K n:ℝ≥0∞)≤w x)
  {S:Set X} (hS:MeasurableSet S) (g:Y->ℝ≥0∞) (hg:Measurable g) :
  (∫⁻y in f '' S,g y ∂(μH[1]:Measure Y)) ≤
   ∫⁻x in S,w x*g (f x) ∂(μH[1]:Measure X):=by
 have uv: ⋃n,S∩A n=S:=by rw [← inter_iUnion,ay,inter_univ]
 calc
  _ = ∫⁻y in ⋃n,f '' (S∩A n),g y ∂(μH[1]:Measure Y):=by
   rw [← image_iUnion,uv]
  _ ≤ ∑'n,∫⁻y in f '' (S∩A n),g y ∂(μH[1]:Measure Y):=
   lintegral_iUnion_le _ _
  _ ≤ ∑'n,∫⁻x in S∩A n,w x*g (f x) ∂(μH[1]:Measure X):=by
   apply ENNReal.tsum_le_tsum
   intro n
   calc
    _≤(K n:ℝ≥0∞) * ∫⁻x in S∩A n,g (f x) ∂(μH[1]:Measure X):=
     a2z hf ((hK n).mono inter_subset_right) g hg
    _ = ∫⁻x in S∩A n,(K n:ℝ≥0∞)*g (f x) ∂(μH[1]:Measure X):=
     (lintegral_const_mul _ (hg.comp hf)).symm
    _≤_:=setLIntegral_mono' (hS.inter (hA n)) fun x hx =>
     mul_le_mul' (eg n x hx.2) le_rfl
  _=_:=by
   rw [← lintegral_iUnion (fun n=>hS.inter (hA n))
    (fun i j hij=>(av hij).mono inter_subset_right inter_subset_right),uv]
end J
section J
open scoped RealInnerProductSpace
lemma bgO :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v w:cM),stereoInvFunAux v w =
   v+(4/(‖w‖ ^ 2+4)) • (w - (2:ℝ) • v):=by
 intro cM v w
 have hn: ‖w‖ ^ 2+4≠0:=by positivity
 have h1:(‖w‖ ^ 2+4)⁻¹*4=4/(‖w‖ ^ 2+4):=by ring
 have h2:(‖w‖ ^ 2+4)⁻¹*(‖w‖ ^ 2 - 4) =
   1 - (4/(‖w‖ ^ 2+4))*2:=by
  field_simp
  ring
 simp only [stereoInvFunAux,smul_add,smul_smul,h1,h2]
 module
lemma bgQ {r:ℝ} (hr:0≤r) :
  4/(r ^ 2+4)+8*r*(r+2)/(r ^ 2+4) ^ 2 ≤
   16/(r ^ 2+4):=by
 have hD:0<r ^ 2+4:=by positivity
 have aRX:4*(r ^ 2+4)+8*r*(r+2)≤16*(r ^ 2+4):=by
  nlinarith [sq_nonneg (r - 2)]
 calc
  _=(4*(r ^ 2+4)+8*r*(r+2))/(r ^ 2+4) ^ 2:=by
   field_simp
  _≤(16*(r ^ 2+4))/(r ^ 2+4) ^ 2:=
   (div_le_div_iff_of_pos_right (sq_pos_of_pos hD)).2 aRX
  _=_:=by field_simp
lemma bgP :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v w h:cM),(fderiv ℝ (stereoInvFunAux v) w) h =
   (4/(‖w‖ ^ 2+4)) • h -
    (8*inner ℝ w h/(‖w‖ ^ 2+4) ^ 2) • (w - (2:ℝ) • v):=by
 intro cM v w h
 let D:ℝ:=‖w‖ ^ 2+4
 have hD:D≠0:=by dsimp [D];positivity
 have hQ:=(hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const (4:ℝ)
 have ha:HasFDerivAt (fun z:cM=>4/(‖z‖ ^ 2+4))
   ((-8/D ^ 2) • innerSL ℝ w) w:=by
  convert (postTransparency:=.instances) ((hasFDerivAt_inv hD).comp w hQ).const_mul (4:ℝ) using 1
  ·funext z
   simp only [Function.comp_apply,div_eq_mul_inv]
  ·ext z
   simp only [ContinuousLinearMap.comp_apply,smul_apply,innerSL_apply_apply,
    smul_eq_mul]
   dsimp [D]
   ring
 have hF:=(hasFDerivAt_const v w).add
  (ha.smul ((hasFDerivAt_id w).sub_const ((2:ℝ) • v)))
 have heq:stereoInvFunAux v =
   fun z:cM=>v+(4/(‖z‖ ^ 2+4)) • (z - (2:ℝ) • v):=
  funext (bgO v)
 have hd:=hF.fderiv
 change fderiv ℝ (fun z:cM =>
  v+(4/(‖z‖ ^ 2+4)) • (z - (2:ℝ) • v)) w=_ at hd
 rw [heq,hd]
 simp only [zero_add,add_apply,smul_apply,ContinuousLinearMap.id_apply,
  ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_eq_mul]
 dsimp [D]
 module
set_option maxHeartbeats 480000 in
lemma a6y :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v w h:cM) (hv: ‖v‖ ≤ 1),‖(fderiv ℝ (stereoInvFunAux v) w) h‖ ≤
   (16/(‖w‖ ^ 2+4)) * ‖h‖:=by
 intro cM v w h hv
 have bgP: ∀ (v w h:cM),(fderiv ℝ (stereoInvFunAux v) w) h=(4/(‖w‖ ^ 2+4)) • h - (8*inner ℝ w h/(‖w‖ ^ 2+4) ^ 2) • (w - (2:ℝ) • v):=@bgP
 have hD:0 < ‖w‖ ^ 2+4:=by positivity
 have hc: |8*inner ℝ w h/(‖w‖ ^ 2+4) ^ 2| ≤
   8 * ‖w‖ * ‖h‖ / (‖w‖ ^ 2+4) ^ 2:=by
  calc
   _=8 * |inner ℝ w h| / (‖w‖ ^ 2+4) ^ 2:=by
    rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hD)]
    norm_num
   _≤8*(‖w‖ * ‖h‖)/(‖w‖ ^ 2+4) ^ 2:=
    div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w h) (by norm_num))
     (sq_nonneg _)
   _=_:=by ring
 have aUb: ‖w - (2:ℝ) • v‖ ≤ ‖w‖ + 2:=by
  calc
   _ ≤ ‖w‖ + ‖(2:ℝ) • v‖:=norm_sub_le _ _
   _ = ‖w‖ + 2 * ‖v‖:=by rw [norm_smul,Real.norm_eq_abs];norm_num
   _≤_:=by linarith
 have fh: ‖(4/(‖w‖ ^ 2+4)) • h‖ = (4/(‖w‖ ^ 2+4)) * ‖h‖:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hD)]
 have uu: ‖(8*inner ℝ w h/(‖w‖ ^ 2+4) ^ 2) • (w - (2:ℝ) • v)‖ ≤
   (8 * ‖w‖ * ‖h‖ / (‖w‖ ^ 2+4) ^ 2)*(‖w‖ + 2):=by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hc aUb (norm_nonneg _) (by positivity)
 rw [bgP]
 calc
  _ ≤ ‖(4/(‖w‖ ^ 2+4)) • h‖ +
    ‖(8*inner ℝ w h/(‖w‖ ^ 2+4) ^ 2) • (w - (2:ℝ) • v)‖:=norm_sub_le _ _
  _≤(4/(‖w‖ ^ 2+4)) * ‖h‖ +
    (8 * ‖w‖ * ‖h‖ / (‖w‖ ^ 2+4) ^ 2)*(‖w‖ + 2):=
   add_le_add fh.le uu
  _=(4/(‖w‖ ^ 2+4)+8 * ‖w‖ * (‖w‖ + 2)/(‖w‖ ^ 2+4) ^ 2) * ‖h‖:=by ring
  _≤_:=mul_le_mul_of_nonneg_right (bgQ (norm_nonneg w)) (norm_nonneg h)
end J
lemma a17 :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ {v:cM} (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z:ℂ),16 * ‖A.toContinuousLinearMap‖ / (‖A z‖ ^ 2+4) ≤
   (16 * ‖A.toContinuousLinearMap‖ * (1 + ‖A.symm.toContinuousLinearMap‖ ^ 2)) /
    (1 + ‖z‖ ^ 2):=by
 intro cM v A z
 have kM: ‖z‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A z‖:=by
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
   A.symm.toContinuousLinearMap.le_opNorm (A z)
 have hsq:=pow_le_pow_left₀ (norm_nonneg z) kM 2
 simp only [mul_pow] at hsq
 have iJ:1 + ‖z‖ ^ 2 ≤
   (1 + ‖A.symm.toContinuousLinearMap‖ ^ 2)*(‖A z‖ ^ 2+4):=by
  nlinarith [sq_nonneg ‖A.symm.toContinuousLinearMap‖,sq_nonneg ‖A z‖]
 apply (div_le_div_iff₀ (by positivity) (by positivity)).2
 calc
  _≤(16 * ‖A.toContinuousLinearMap‖) *
    ((1 + ‖A.symm.toContinuousLinearMap‖ ^ 2)*(‖A z‖ ^ 2+4)):=
   mul_le_mul_of_nonneg_left iJ (by positivity)
  _=_:=by ring
lemma a6x :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v w:cM) (hv: ‖v‖ ≤ 1),‖fderiv ℝ (stereoInvFunAux v) w‖ ≤ 16/(‖w‖ ^ 2+4):=by
 intro cM v w hv
 apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
 intro h
 exact a6y v w h hv
lemma a6u :
 let cM:=EuclideanSpace ℝ (Fin 3)
 let Ih (v:cM) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) :
   ℂ →L[ℝ] cM:=(ℝ ∙ v)ᗮ.subtypeL.comp A.toContinuousLinearMap
 ∀ (v:cM) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ),‖Ih v A‖ ≤ ‖A.toContinuousLinearMap‖:=by
 intro cM Ih v A
 apply ContinuousLinearMap.opNorm_le_bound (Ih v A)
  (norm_nonneg A.toContinuousLinearMap)
 intro h
 exact A.toContinuousLinearMap.le_opNorm h
lemma a19 :
 let cM:=EuclideanSpace ℝ (Fin 3)
 let Ih (v:cM) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) :
   ℂ →L[ℝ] cM:=(ℝ ∙ v)ᗮ.subtypeL.comp A.toContinuousLinearMap
 ∀ (v:cM) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z:ℂ),fderiv ℝ (fun z:ℂ=> stereoInvFunAux v (A z:cM)) z =
   (fderiv ℝ (stereoInvFunAux v) (A z:cM)).comp (Ih v A):=by
 intro cM Ih v A z
 have hA:HasFDerivAt (fun z:ℂ=>(A z:cM)) (Ih v A) z:=
  (ℝ ∙ v)ᗮ.subtypeL.hasFDerivAt.comp z A.hasFDerivAt
 have hF:ContDiff ℝ (↑(⊤: ℕ∞)) (stereoInvFunAux v):=contDiff_stereoInvFunAux
 have hD:DifferentiableAt ℝ (stereoInvFunAux v) (A z:cM):=
  (hF.differentiable (by simp)).differentiableAt
 have hFD:HasFDerivAt (stereoInvFunAux v)
   (fderiv ℝ (stereoInvFunAux v) (A z:cM)) (A z:cM):=
  hD.hasFDerivAt
 have heq:=(hFD.comp z hA).fderiv
 exact heq
lemma a18 :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v:cM) (hv: ‖v‖ ≤ 1) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z:ℂ),‖fderiv ℝ (fun z:ℂ=> stereoInvFunAux v (A z:cM)) z‖ ≤
   (16 * ‖A.toContinuousLinearMap‖ * (1 + ‖A.symm.toContinuousLinearMap‖ ^ 2)) /
    (1 + ‖z‖ ^ 2):=by
 intro cM v hv A z
 let Ih (v:cM) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) :
   ℂ →L[ℝ] cM:=(ℝ ∙ v)ᗮ.subtypeL.comp A.toContinuousLinearMap
 rw [a19]
 calc
  _ ≤ ‖fderiv ℝ (stereoInvFunAux v) (A z:cM)‖ *
    ‖Ih v A‖:=ContinuousLinearMap.opNorm_comp_le _ _
  _≤(16/(‖A z‖ ^ 2+4)) * ‖A.toContinuousLinearMap‖:=
   mul_le_mul (a6x v _ hv) (a6u v A)
    (norm_nonneg _) (by positivity)
  _=16 * ‖A.toContinuousLinearMap‖ / (‖A z‖ ^ 2+4):=by ring
  _≤_:=a17 A z
section J
open Metric
open scoped NNReal
lemma bbu {x y:ℂ} (hxy:dist x y≤1) :
  1 + ‖x‖ ^ 2≤3*(1 + ‖y‖ ^ 2):=by
 have bu: ‖x‖ ≤ ‖y‖ + 1:=by
  have hn:=norm_sub_norm_le x y
  rw [← dist_eq_norm] at hn
  linarith
 have hs:=pow_le_pow_left₀ (norm_nonneg x) bu 2
 nlinarith [sq_nonneg (‖y‖ - 1)]
lemma acP {x y:ℂ} (hxy:dist x y≤1) {C:ℝ} (hC:0≤C) :
  C/(1 + ‖y‖ ^ 2)≤3*C/(1 + ‖x‖ ^ 2):=by
 have hx:0<1 + ‖x‖ ^ 2:=by positivity
 have hy:0<1 + ‖y‖ ^ 2:=by positivity
 apply (div_le_div_iff₀ hy hx).2
 nlinarith [mul_le_mul_of_nonneg_left (bbu hxy) hC]
set_option maxHeartbeats 480000 in
lemma ae9 :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {C:ℝ} (hC:0≤C),
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (dJ: ∀z:ℂ,
   ‖fderiv ℝ (fun z:ℂ=>(ez (z:Sphere):cM)) z‖ ≤
    C/(1 + ‖z‖ ^ 2)) {K:Set ℂ} (hK:Convex ℝ K) (hne:K.Nonempty) (eT: ∀x∈K,∀y∈K,dist x y≤1),∃L:ℝ≥0,LipschitzOnWith L ((↑):ℂ->Sphere) K ∧
   ∀z∈K,(L:ℝ)≤9*C/(1 + ‖z‖ ^ 2):=by
 intro gMet C hC
 intro ez cM dJ K hK hne eT
 obtain ⟨c,hc⟩:=hne
 let L:ℝ≥0:=⟨3*C/(1 + ‖c‖ ^ 2),by positivity⟩
 let F:ℂ->cM:=fun z=>ez (z:Sphere)
 have hF:ContDiff ℝ (↑(⊤: ℕ∞)) F:=ach
 have i7:LipschitzOnWith L F K:=
  Convex.lipschitzOnWith_of_nnnorm_fderiv_le
   (fun _ _=>(hF.differentiable (by simp)).differentiableAt)
   (fun z hz=>by
    change ‖fderiv ℝ F z‖₊ ≤ L
    exact_mod_cast (dJ z).trans (acP (eT c hc z hz) hC)) hK
 refine ⟨L,?_,?_⟩
 ·intro z hz w hw
  exact i7 hz hw
 ·intro z hz
  change 3*C/(1 + ‖c‖ ^ 2)≤_
  have h:=acP (eT z hz c hc) (show 0≤3*C by positivity)
  convert (postTransparency:=.instances) h using 1
  ring
end J
section J
open scoped ENNReal
lemma Zh (z:ℂ) :
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 (1/(1 + ‖z‖ ^ 2)) ^ 2≤jF z:=by
 intro jF
 rw [div_pow,one_pow];unfold jF
 exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
set_option maxHeartbeats 480000 in
lemma Ry :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),MemLp (fun z:ℂ=>(g (z:Sphere)).toReal/(1 + ‖z‖ ^ 2)) 2 volume:=by
 intro gBorel gBor g hg
 intro jF aR he
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have Zh: ∀ (z:ℂ),(1/(1 + ‖z‖ ^ 2)) ^ 2≤jF z:=@Zh
 let k:ℂ->ℝ≥0∞:=fun z =>
  ENNReal.ofReal (1/(1 + ‖z‖ ^ 2))*g (z:Sphere)
 have iJ (z:ℂ):0≤1/(1 + ‖z‖ ^ 2):=by positivity
 have hc:Continuous (fun z:ℂ=>1/(1 + ‖z‖ ^ 2)):=
  continuous_const.div (continuous_const.add (continuous_norm.pow 2))
   (fun z=>ne_of_gt (by positivity))
 have hk:Measurable k:=by
  apply Measurable.mul
  ·exact hc.measurable.ennreal_ofReal
  ·exact hg.comp OnePoint.continuous_coe.measurable
 have hke:(∫⁻z,k z ^ 2) < ∞:=by
  rw [yb _ (hg.pow_const 2)] at he
  apply lt_of_le_of_lt (lintegral_mono fun z => ?_) he
  dsimp [k]
  rw [mul_pow,← ENNReal.ofReal_pow (iJ z)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Zh z)) le_rfl
 have hm:=Xw volume hk hke.ne
 convert (postTransparency:=.instances) hm using 1
 funext z
 dsimp [k]
 rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (iJ z)]
 simp only [div_eq_mul_inv,one_mul,mul_comm]
lemma afo :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),MemLp (fun p:ℝ × ℝ =>
   (g ((⟨p.1,p.2⟩:ℂ):Sphere)).toReal/(1 + ‖(⟨p.1,p.2⟩:ℂ)‖ ^ 2))
   2 volume:=by
 intro gBorel gBor g hg
 intro jF aR he
 exact (Ry g hg he).comp_measurePreserving
  (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
lemma aI0 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),MemLp (fun x:(EuclideanSpace ℝ (Fin 2)) =>
   (g ((⟨x 0,x 1⟩:ℂ):Sphere)).toReal/(1 + ‖(⟨x 0,x 1⟩:ℂ)‖ ^ 2))
   2 volume:=by
 intro gBorel gBor g hg
 intro jF aR he
 exact (afo g hg he).comp_measurePreserving
  zA
end J
section J
open Metric
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma aHY :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ {C:ℝ} (hC:0≤C),
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (dJ: ∀z:ℂ,
   ‖fderiv ℝ (fun z:ℂ=>(ez (z:Sphere):cM)) z‖ ≤
    C/(1 + ‖z‖ ^ 2)) {S:Set ℂ} (hS:MeasurableSet S) (g:Sphere->ℝ≥0∞) (hg:Measurable g),(∫⁻y in ((↑):ℂ->Sphere) '' S,g y ∂(μH[1]:Measure Sphere)) ≤
   ∫⁻z in S,ENNReal.ofReal (9*C/(1 + ‖z‖ ^ 2))*g (z:Sphere)
    ∂(μH[1]:Measure ℂ):=by
 intro gMet gBorel gBor C hC
 intro ez cM dJ S hS g hg
 obtain ⟨c,hc⟩:=TopologicalSpace.exists_dense_seq ℂ
 let V:ℕ->Set ℂ:=fun n=>closedBall (c n) (1/2)
 have hV (n:ℕ):MeasurableSet (V n):=isClosed_closedBall.measurableSet
 have ay: ⋃n,V n=univ:=by
  apply eq_univ_of_forall
  intro z
  obtain ⟨n,hn⟩:=hc.exists_dist_lt z (by norm_num:(0:ℝ)<1/2)
  exact mem_iUnion.mpr ⟨n,hn.le⟩
 have bh (n:ℕ): ∀x∈V n,∀y∈V n,dist x y≤1:=by
  intro x hx y hy
  have h1:dist x (c n)≤1/2:=hx
  have h2:dist (c n) y≤1/2:=by
   change dist y (c n)≤1/2 at hy
   simpa only [dist_comm] using hy
  exact (dist_triangle x (c n) y).trans (by linarith)
 choose K hK eg using fun n=>ae9
  hC dJ (convex_closedBall (c n) (1/2))
   (nonempty_closedBall.mpr (by norm_num)) (bh n)
 apply a2k OnePoint.continuous_coe.measurable
  (disjointed V) (MeasurableSet.disjointed hV) (disjoint_disjointed V)
  (by rw [iUnion_disjointed,ay]) K
  (fun n=>(hK n).mono (disjointed_subset V n))
  (fun z=>ENNReal.ofReal (9*C/(1 + ‖z‖ ^ 2)))
  (fun n z hz => ?_) hS g hg
 have hw:=ENNReal.ofReal_le_ofReal (eg n z (disjointed_subset V n hz))
 simpa using hw
lemma bgw :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),(∫⁻z:ℂ,(ENNReal.ofReal (1/(1 + ‖z‖ ^ 2))*g (z:Sphere)) ^ 2) < ∞:=by
 intro gBorel gBor g hg
 intro jF aR he
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have Zh: ∀ (z:ℂ),(1/(1 + ‖z‖ ^ 2)) ^ 2≤jF z:=@Zh
 rw [yb _ (hg.pow_const 2)] at he
 apply lt_of_le_of_lt (lintegral_mono fun z => ?_) he
 rw [mul_pow,← ENNReal.ofReal_pow (by positivity:0≤1/(1 + ‖z‖ ^ 2))]
 exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Zh z)) le_rfl
set_option maxHeartbeats 480000 in
lemma bgx :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ {C:ℝ} (hC:0≤C),
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (dJ: ∀z:ℂ,
   ‖fderiv ℝ (fun z:ℂ=>(ez (z:Sphere):cM)) z‖ ≤
    C/(1 + ‖z‖ ^ 2)) (A:Set Sphere) (hA:MeasurableSet (((↑):ℂ->Sphere) ⁻¹' A)) (g:Sphere->ℝ≥0∞) (hg:Measurable g),(∫⁻y in A,g y ∂(μH[1]:Measure Sphere)) ≤
   ∫⁻z in ((↑):ℂ->Sphere) ⁻¹' A,
    ENNReal.ofReal (9*C/(1 + ‖z‖ ^ 2))*g (z:Sphere)
     ∂(μH[1]:Measure ℂ):=by
 intro gMet gBorel gBor C hC
 intro ez cM dJ A hA g hg
 let:NullSingletonClass (μH[1]:Measure Sphere):=
  Measure.nullSingletonClass_hausdorff Sphere (by norm_num)
 have ay:A⊆((↑):ℂ->Sphere) '' (((↑):ℂ->Sphere) ⁻¹' A) ∪
   {OnePoint.infty}:=by
  intro y hy
  cases y using OnePoint.rec with
  | infty=>exact Or.inr rfl
  | coe z=>exact Or.inl ⟨z,hy,rfl⟩
 calc
  _ ≤ ∫⁻y in ((↑):ℂ->Sphere) '' (((↑):ℂ->Sphere) ⁻¹' A) ∪
    {OnePoint.infty},g y ∂(μH[1]:Measure Sphere):=lintegral_mono_set ay
  _≤(∫⁻y in ((↑):ℂ->Sphere) '' (((↑):ℂ->Sphere) ⁻¹' A),
    g y ∂(μH[1]:Measure Sphere)) +
    ∫⁻y in ({OnePoint.infty}:Set Sphere),g y ∂(μH[1]:Measure Sphere):=
   lintegral_union_le _ _ _
  _ = ∫⁻y in ((↑):ℂ->Sphere) '' (((↑):ℂ->Sphere) ⁻¹' A),
    g y ∂(μH[1]:Measure Sphere):=by simp
  _≤_:=aHY hC dJ hA g hg
lemma beh :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (C:ℝ) (hC:0≤C) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (he:(∫⁻x,g x ^ 2 ∂aR) < ∞),(∫⁻z:ℂ,(ENNReal.ofReal (C/(1 + ‖z‖ ^ 2))*g (z:Sphere)) ^ 2) < ∞:=by
 intro gBorel gBor C hC g hg
 intro jF aR he
 have heq (z:ℂ):ENNReal.ofReal (C/(1 + ‖z‖ ^ 2)) =
   ENNReal.ofReal C*ENNReal.ofReal (1/(1 + ‖z‖ ^ 2)):=by
  rw [← ENNReal.ofReal_mul hC]
  congr 1
  ring
 simp_rw [heq,mul_assoc,mul_pow]
 rw [lintegral_const_mul' _ _ (by finiteness)]
 apply ENNReal.mul_lt_top (by finiteness)
 simpa only [mul_pow] using bgw g hg he
end J
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma Z6 :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 let dk:Prop:=
  ∀ (D:Set ℂ),IsOpen D -> ∀ (f:ℂ->ℝ),ContDiffOn ℝ 1 f D →
   ∀ (q:ℂ->ℝ≥0∞),Measurable q-> sB D f q
 let cM:=EuclideanSpace ℝ (Fin 3)
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (aP:dk) {C:ℝ} (hC:0≤C) (dJ: ∀z:ℂ,
   ‖fderiv ℝ (fun z:ℂ=>(ez (z:Sphere):cM)) z‖ ≤
    C/(1 + ‖z‖ ^ 2)) {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D) (hf2:(∫⁻z in D,ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞) (A:UnitAddCircle->Set Sphere) (hA: ∀t:UnitAddCircle,((↑):ℂ->Sphere) ⁻¹' A t =
   D∩{z | (f z:UnitAddCircle)=t}) (g:Sphere->ℝ≥0∞) (hg:Measurable g) (aF:(∫⁻x,g x ^ 2 ∂aR) < ∞),∀ᵐt ∂volume,(∫⁻y in A t,g y ∂(μH[1]:Measure Sphere)) < ∞:=by
 intro gMet gBorel gBor
 intro ez iu sB dk cM jF aR aP C hC dJ D hD f hf hf2 A hA g hg aF
 let u7 (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | (f z:UnitAddCircle)=(t:UnitAddCircle)},
   q z ∂(μH[1]:Measure ℂ)
 let q:ℂ->ℝ≥0∞:=fun z =>
  ENNReal.ofReal (9*C/(1 + ‖z‖ ^ 2))*g (z:Sphere)
 have hq:Measurable q:=by
  apply Measurable.mul
  ·apply Measurable.ennreal_ofReal
   apply Continuous.measurable
   exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun z=>ne_of_gt (by positivity))
  ·exact hg.comp OnePoint.continuous_coe.measurable
 have hq2:(∫⁻z in D,q z ^ 2) < ∞:=
  (lintegral_mono_set (subset_univ D)).trans_lt (by
   simpa only [Measure.restrict_univ] using
    beh (9*C) (by positivity) g hg aF)
 have aH:=(bjv aP hD hf q hq hq2 hf2).2.2
 apply ara
 filter_upwards [aH] with t ht
 have hS:MeasurableSet (((↑):ℂ->Sphere) ⁻¹' A (t:UnitAddCircle)):=by
  rw [hA,ZG]
  exact MeasurableSet.iUnion fun k=>Xg hD hf.continuousOn _
 apply lt_of_le_of_lt (bgx hC dJ _ hS g hg)
 simpa only [hA,u7,q] using ht
lemma bfh (N k:ℕ) :
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 jY (N+k)=jY N*jY k:=by
 intro jY
 exact pow_add _ _ _
end J
section J
open scoped ENNReal Classical
lemma bfi :
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 Antitone jY:=by
 intro jY
 intro n m hnm
 exact pow_le_pow_right_of_le_one' (by norm_num) hnm
lemma aF9 (a:ℕ->ℝ≥0∞) (ha: ∀ k,a k < ∞) {ε:ℝ≥0∞} (hε:0<ε) :
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 ∃ e:ℕ ↪ ℕ,(∑' k,jY (e k)*a k)≤ε:=by
 intro jY
 have ZD: ∑' k,jY k=2:=@ZD
 have hex: ∀ k,∃ n,jY n*a k<(ε/2)*jY k:=by
  intro k
  have ht:0<(ε/2)*jY k:=
   ENNReal.mul_pos (ENNReal.div_pos_iff.mpr ⟨hε.ne',by norm_num⟩).ne'
    (Y7 k).ne'
  have hw:Tendsto jY atTop (𝓝 0):=
   ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hc:Tendsto (fun n=>jY n*a k) atTop (𝓝 0):=by
   simpa only [zero_mul] using ENNReal.Tendsto.mul_const hw (Or.inr (ne_of_lt (ha k)))
  exact ((tendsto_order.mp hc).2 _ ht).exists
 choose n hn using hex
 let e:ℕ ↪ ℕ:=⟨fun k=>Nat.pair k (n k),fun i j hij=>(Nat.pair_eq_pair.mp hij).1⟩
 refine ⟨e,?_⟩
 calc
  ∑' k,jY (e k)*a k ≤ ∑' k,(ε/2)*jY k:=by
   apply ENNReal.tsum_le_tsum
   intro k
   exact le_trans (mul_le_mul' (bfi (Nat.right_le_pair k (n k))) le_rfl)
    (hn k).le
  _=(ε/2)*2:=by rw [ENNReal.tsum_mul_left,ZD]
  _=ε:=ENNReal.div_mul_cancel (by norm_num) (by norm_num)
end J
section J
open scoped ENNReal
lemma bho {S T: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)} (h: ∀ n l,S n l⊆T n l) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let aiX (n:ℕ) (l:Fin (n+1)->ℕ)
   (p:(Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval):bC:=
  Sum.inr ⟨n,l,p⟩
 let l0 (N: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)) :
   Set bC:=
  ⋃ n,⋃ l,aiX n l '' (N n l ×ˢ (univ:Set (unitInterval × unitInterval)))
 l0 S⊆l0 T:=by
 intro y1 g2 bC aiX l0
 apply iUnion_mono
 intro n
 apply iUnion_mono
 intro l
 exact image_mono (Set.prod_mono (h n l) Subset.rfl)
lemma ZS {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  (μ:Measure A) {f:A->B} (hf:Measurable f) {q:B->ℝ≥0∞} (hq:Measurable q) :
  (μ.map f).withDensity q=(μ.withDensity (q∘f)).map f:=by
 ext E hE
 rw [withDensity_apply q hE,Measure.restrict_map hf hE,
  lintegral_map hq hf,Measure.map_apply hf hE,
  withDensity_apply (q∘f) (hf hE)]
 rfl
end J
section J
open scoped ENNReal NNReal
lemma bgB {Y:Type} [MeasurableSpace Y] (μ:Measure Y) {f g:Y->ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
 let f4 {Y:Type} [MeasurableSpace Y]
   (μ:Measure Y) (f:Y->ℝ≥0∞):ℝ≥0∞:=(∫⁻ y,f y ^ 2 ∂μ) ^ (1/2:ℝ)
 f4 μ (f+g)≤f4 μ f+f4 μ g:=by
 intro f4
 simpa only [f4,ENNReal.rpow_two] using
  ENNReal.lintegral_Lp_add_le (μ:=μ) (p:=(2:ℝ)) hf.aemeasurable hg.aemeasurable
   (by norm_num)
lemma bgC {Y:Type} [MeasurableSpace Y] (μ:Measure Y) (δ:ℝ≥0∞) :
 let f4 {Y:Type} [MeasurableSpace Y]
   (μ:Measure Y) (f:Y->ℝ≥0∞):ℝ≥0∞:=(∫⁻ y,f y ^ 2 ∂μ) ^ (1/2:ℝ)
 f4 μ (fun _=>δ)=δ*(μ univ) ^ (1/2:ℝ):=by
 intro f4
 unfold f4;rw [lintegral_const,
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
 have he:(δ ^ 2) ^ (1/2:ℝ)=δ:=by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num
 rw [he]
lemma QF {D:Type} (δ:ℝ≥0∞) (c:D->ℝ≥0∞) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (fun s=>δ*c s)=δ*a8 c:=by
 intro a8
 simp only [a8,mul_pow]
 rw [ENNReal.tsum_mul_left,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
 have he:(δ ^ 2) ^ (1/2:ℝ)=δ:=by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num
 rw [he]
end J
section J
open scoped ENNReal
lemma a1F {X Y:Type} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (π:Y->X) (hπ:Measurable π) (G:Set Y) (H:Set X) (g:Y->ℝ≥0∞) (m:X->ℝ≥0∞) (hg:(∫⁻y in G∩π ⁻¹' H,g y ∂(μH[1]:Measure Y)) < ∞) :
 let oa {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞):Measure X:=
  Measure.sum (fun x=> m x • Measure.dirac x)
 let oI {X Y:Type} [MeasurableSpace X]
   [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
   (π:Y->X) (G:Set Y) (H:Set X) (g:Y->ℝ≥0∞) (m:X->ℝ≥0∞):Measure X:=
  (((μH[1]:Measure Y).restrict (G∩π ⁻¹' H)).withDensity g).map π +
   (oa m).restrict H
 ∀ (hm:oa m H < ∞),IsFiniteMeasure (oI π G H g m):=by
 intro oa oI hm
 constructor
 unfold oI;rw [Measure.add_apply,Measure.map_apply hπ MeasurableSet.univ,
  preimage_univ,withDensity_apply _ MeasurableSet.univ,
  Measure.restrict_apply_univ,setLIntegral_univ]
 exact ENNReal.add_lt_top.mpr ⟨hg,hm⟩
lemma a1G {X Y:Type} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (π:Y->X) (hπ:Measurable π) {G:Set Y} {U B H F:Set X} (hF:MeasurableSet F) (th:MapsTo π G U) (hUB:Disjoint U B) (hFB:F⊆B) (g:Y->ℝ≥0∞) (m:X->ℝ≥0∞) (hm: ∀x∈F,m x=0) :
 let oa {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞):Measure X:=
  Measure.sum (fun x=> m x • Measure.dirac x)
 let oI {X Y:Type} [MeasurableSpace X]
   [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
   (π:Y->X) (G:Set Y) (H:Set X) (g:Y->ℝ≥0∞) (m:X->ℝ≥0∞):Measure X:=
  (((μH[1]:Measure Y).restrict (G∩π ⁻¹' H)).withDensity g).map π +
   (oa m).restrict H
 oI π G H g m F=0:=by
 intro oa oI
 have he:π ⁻¹' F∩(G∩π ⁻¹' H) = ∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hyF,hyG,_⟩
  exact Set.disjoint_left.mp hUB (th hyG) (hFB hyF)
 have fZ:(((μH[1]:Measure Y).restrict (G∩π ⁻¹' H)).withDensity g).map π F=0:=by
  rw [Measure.map_apply hπ hF,withDensity_apply _ (hF.preimage hπ),
   Measure.restrict_restrict (hF.preimage hπ),he,Measure.restrict_empty,lintegral_zero_measure]
 have SB:(oa m).restrict H F=0:=by
  apply le_antisymm ?_ bot_le
  calc
   _≤oa m F:=Measure.restrict_apply_le _ _
   _=0:=asr m hF hm
 unfold oI;rw [Measure.add_apply,fZ,SB,zero_add]
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma bdD {X:Type} [TopologicalSpace X] {B:Set X} (γ:C(unitInterval,X)) (n:ℕ) (labels:Fin (n+1)->ℕ) (levels:Fin (n+1)->UnitAddCircle) (h0:γ ⊥ ∉ B) (h1:γ ⊤ ∉ B) :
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
 let nm:bC:=Sum.inl ()
 let Ll (n:ℕ) (labels:Fin (n+1)->ℕ)
   (levels:Fin (n+1)->UnitAddCircle):bC:=
  Sum.inr ⟨n,labels,levels,⊥,⊤⟩
 let FH {X:Type} [TopologicalSpace X]
   (γ:C(unitInterval,X)) (n:ℕ) (labels:Fin (n+1)->ℕ)
   (levels:Fin (n+1)->UnitAddCircle):b5 X:=
  (γ,fun k=> if k=0 then Ll n labels levels else nm)
 ej B (FH γ n labels levels) = ∅:=by
 intro y1 g2 bC c7 dO b5 Oq ej nm Ll FH
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro t ⟨htB,ht⟩
 change γ t∈B at htB
 have ht0:=ht 0
 change t≤(⊥: unitInterval)∨(⊤: unitInterval)≤t at ht0
 rcases ht0 with ht0 | ht1
 ·exact h0 (by simpa only [le_bot_iff.mp ht0] using htB)
 ·exact h1 (by simpa only [top_le_iff.mp ht1] using htB)
end J
lemma beQ
  {X:Type} [TopologicalSpace X] {U B:Set X}
  (hB:IsTotallyDisconnected B) (hBU:Bᶜ⊆U)
  (γ:unitInterval->X) (hγ:Continuous γ) (hinj:Injective γ) :
  Dense (γ ⁻¹' U):=by
 apply dense_of_exists_between
 intro a b hab
 by_contra hn
 push Not at hn
 have aq:γ '' Ioo a b⊆B:=by
  rintro z ⟨t,ht,rfl⟩
  by_contra htB
  exact hn t (hBU htB) ht
 have gm:=hB (γ '' Ioo a b) aq
  (isPreconnected_Ioo.image γ hγ.continuousOn)
 obtain ⟨c,hac,hcb⟩:=exists_between hab
 obtain ⟨d,hcd,hdb⟩:=exists_between hcb
 have heq:γ c=γ d:=gm ⟨c,⟨hac,hcb⟩,rfl⟩
  ⟨d,⟨hac.trans hcd,hdb⟩,rfl⟩
 exact hcd.ne (hinj heq)
lemma aoX
  {X:Type} [TopologicalSpace X] {U B:Set X}
  (hB:IsTotallyDisconnected B) (hBU:Bᶜ⊆U)
  (γ:unitInterval->X) (hγ:Continuous γ) (hinj:Injective γ) (t:unitInterval) :
  γ t∈closure (range γ∩U):=by
 have hd:=beQ hB hBU γ hγ hinj
 have ht:t∈closure (γ ⁻¹' U):=by rw [hd.closure_eq];trivial
 have him:=image_closure_subset_closure_image hγ ⟨t,ht,rfl⟩
 apply closure_mono (fun z hz => ?_) him
 obtain ⟨s,hs,rfl⟩:=hz
 exact ⟨mem_range_self s,hs⟩
lemma bh8
  {X:Type} [TopologicalSpace X] [FirstCountableTopology X]
  {S U:Set X} (hSU:S⊆U) {x y:X}
  (hx:x∈closure S) (hy:y∈closure S)
  (u:X->ℝ) {a b A:ℝ}
  (ha:Tendsto u (𝓝[U] x) (𝓝 a)) (hb:Tendsto u (𝓝[U] y) (𝓝 b))
  (ee: ∀p∈S,∀q∈S,|u p - u q| ≤ A): |a - b| ≤ A:=by
 obtain ⟨p,hp,hpx⟩:=mem_closure_iff_seq_limit.mp hx
 obtain ⟨q,hq,hqy⟩:=mem_closure_iff_seq_limit.mp hy
 have hpU:Tendsto p atTop (𝓝[U] x):=
  tendsto_nhdsWithin_iff.mpr ⟨hpx,Eventually.of_forall (fun n=>hSU (hp n))⟩
 have hqU:Tendsto q atTop (𝓝[U] y):=
  tendsto_nhdsWithin_iff.mpr ⟨hqy,Eventually.of_forall (fun n=>hSU (hq n))⟩
 have br:Tendsto (fun n => |u (p n) - u (q n)|) atTop (𝓝 |a - b|):=
  ((ha.comp hpU).sub (hb.comp hqU)).abs
 exact le_of_tendsto br (Eventually.of_forall (fun n=>ee _ (hp n) _ (hq n)))
lemma beM
  {X:Type} [TopologicalSpace X] [FirstCountableTopology X]
  {U B:Set X} (hB:IsTotallyDisconnected B) (hBU:Bᶜ⊆U)
  {x y:X} (γ:Path x y) (hinj:Injective γ)
  (u:X->ℝ) {a b A:ℝ}
  (ha:Tendsto u (𝓝[U] x) (𝓝 a)) (hb:Tendsto u (𝓝[U] y) (𝓝 b))
  (ee: ∀p∈range γ∩U,∀q∈range γ∩U,|u p - u q| ≤ A) :
  |a - b| ≤ A:=by
 apply bh8 inter_subset_right ?_ ?_ u ha hb ee
 ·simpa only [γ.source] using
   aoX hB hBU γ γ.continuous hinj 0
 ·simpa only [γ.target] using
   aoX hB hBU γ γ.continuous hinj 1
section J
open scoped ENNReal
lemma afj {X T Λ:Type} [TopologicalSpace X] (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:Fin 0->Λ) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 dr F Rnew R labels = ∅:=by
 intro IJ i6 dr
 apply eq_empty_iff_forall_notMem.mpr
 rintro z ⟨⟨x,t,θ⟩,hx,_⟩
 have he:{y | (y,θ)∈i6 R labels} = ∅:=by
  simp [i6]
 have hh:=hx.2.2
 change (connectedComponentIn {y | (y,θ)∈i6 R labels} x).Nontrivial at hh
 rw [he,connectedComponentIn_eq_empty (by simp)] at hh
 exact not_nontrivial_empty hh
end J
section J
open scoped ENNReal
variable {X:Type} [TopologicalSpace X] [T1Space X]
omit [TopologicalSpace X] [T1Space X] in
lemma aH1 {m:X->ℝ≥0∞} (hm:(∑' x,m x ^ 2) ≠ ∞)
  {a:ℝ≥0∞} (ha:a≠0):{x | a≤ m x}.Finite:=by
 apply (ENNReal.finite_const_le_of_tsum_ne_top hm (pow_ne_zero 2 ha)).subset
 intro x hx
 change a≤ m x at hx
 exact pow_le_pow_left' hx 2
lemma bgD {m:X->ℝ≥0∞}
  (hm:(∑' x,m x ^ 2) ≠ ∞):UpperSemicontinuous m:=by
 apply upperSemicontinuous_iff_isClosed_preimage.mpr
 intro a
 by_cases ha:a=0
 ·simp [ha]
 ·exact (aH1 hm ha).isClosed
omit [T1Space X] in
lemma aAf {m:X->ℝ≥0∞} (hm:UpperSemicontinuous m) {s:X} {U:ℕ->Set X} (hU: ∀ V∈𝓝 s,∀ᶠ j in atTop,U j⊆V) {a:ℝ≥0∞} (ha:m s<a) :
 let r5 {X:Type} (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 ∀ᶠ j in atTop,r5 m (U j)≤a:=by
 intro r5
 have hv:{x | m x<a}∈𝓝 s:=hm s a ha
 filter_upwards [hU _ hv] with j hj
 exact iSup_le fun x=> iSup_le fun hx=>(hj hx).le
lemma beE {m:X->ℝ≥0∞} (hm:(∑' x,m x ^ 2) ≠ ∞) {s:X} {U:ℕ->Set X} (hU: ∀ V∈𝓝 s,∀ᶠ j in atTop,U j⊆V) {ρ:ℕ->ℝ≥0∞} (hρ:Tendsto ρ atTop (𝓝 0)) :
 let r5 {X:Type} (m:X->ℝ≥0∞) (U:Set X):ℝ≥0∞:=⨆ x∈U,m x
 limsup (fun j=> max (ρ j) (r5 m (U j))) atTop≤ m s:=by
 intro r5
 apply le_of_forall_gt
 intro a ha
 obtain ⟨b,hb,hba⟩:=exists_between ha
 have ht:=aAf
  (bgD hm) hU hb
 have hr: ∀ᶠ j in atTop,ρ j<b:=hρ.eventually (gt_mem_nhds (lt_of_le_of_lt bot_le hb))
 apply lt_of_le_of_lt (limsup_le_of_le (a:=b) (h:=?_)) hba
 filter_upwards [ht,hr] with j hj aXk
 exact max_le aXk.le hj
end J
section J
open scoped ENNReal
lemma QE {X:Type} {m:X->ℝ≥0∞}
  (hm:(∑' x,m x ^ 2) ≠ ∞):{x | m x≠0}.Countable:=by
 simpa only [Function.support,ne_eq,sq_eq_zero_iff] using
  (Summable.countable_support_ennreal hm)
lemma aaM {X:Type} [TopologicalSpace X] {G B:Set X} {u:X->ℝ} {m:X->ℝ≥0∞} (hu: ∀x∈G,u x∈Icc 0 1) (hB:B⊆closure G) (hm:(∑' x,m x ^ 2) ≠ ∞) (bO: ∀s∈B,ENNReal.ofReal (limsup u (𝓝[G] s) - liminf u (𝓝[G] s))≤4*m s) :
 let tD {X:Type} [TopologicalSpace X]
   (G:Set X) (f:X->ℝ) (x:X):ℝ:=liminf f (𝓝[G] x)
 {x | m x≠0}.Countable ∧ ∀s∈B,m s=0 →
   Tendsto u (𝓝[G] s) (𝓝 (tD G u s)):=by
 intro tD
 refine ⟨QE hm,?_⟩
 intro s hs hzero
 apply apR (M:=1)
 ·intro x hx
  rw [abs_of_nonneg (hu x hx).1]
  exact (hu x hx).2
 ·exact hB hs
 ·have h:=bO s hs
  rw [hzero,mul_zero] at h
  exact ENNReal.ofReal_eq_zero.mp (le_antisymm h bot_le)
end J
lemma an9 {X:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] (U:Set X) (u v:X->ℝ) (hu: ∀x,u x∈Icc 0 1) (hv: ∀x,v x∈Icc 0 1) {x:X} (hx:x∈closure U) (hlo:liminf u (𝓝[U] x)≤liminf v (𝓝[U] x)) (hhi:limsup v (𝓝[U] x)≤limsup u (𝓝[U] x)) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 {t:ℝ | (x,t)∈c0 (cx U v)} ⊆
   {t:ℝ | (x,t)∈c0 (cx U u)}:=by
 intro cx c0
 have hu': ∀x∈U,|u x| ≤ 1:=fun x _=>abs_le.mpr ⟨by linarith [(hu x).1],(hu x).2⟩
 have hv': ∀x∈U,|v x| ≤ 1:=fun x _=>abs_le.mpr ⟨by linarith [(hv x).1],(hv x).2⟩
 rw [rd hv' hx,
  rd hu' hx]
 exact Icc_subset_Icc hlo hhi
lemma abm {X:Type} [TopologicalSpace X] (U:Set X) (u v:X->ℝ) {x:X} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 ∀ (h:{t:ℝ | (x,t)∈c0 (cx U v)} ⊆
   {t:ℝ | (x,t)∈c0 (cx U u)}),∀t,(x,t)∈bm U v->(x,t)∈bm U u:=by
 intro cx c0 bm h
 intro t ht
 obtain ⟨⟨y,r⟩,hr,heq⟩:=ht
 have hy:y=x:=congrArg Prod.fst heq
 subst y
 exact ⟨(x,r),h hr,heq⟩
lemma aIA {X T J Λ:Type} [TopologicalSpace X] (F:Set X) (Rnew Snew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) (aq: ∀x∈F,∀t,(x,t)∈Rnew->(x,t)∈Snew) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 dr F Rnew R labels⊆dr F Snew R labels:=by
 intro IJ i6 dr
 rintro t ⟨⟨x,s⟩,hx,heq⟩
 exact ⟨(x,s),⟨hx.1,aq x hx.1 s.1 hx.2.1,hx.2.2⟩,heq⟩
lemma aay {X T J Λ:Type} [TopologicalSpace X] [TopologicalSpace T] [MeasurableSpace (T × (J->T))] (μ:Measure (T × (J->T))) (F:Set X) (Rnew Snew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) (aq: ∀x∈F,∀t,(x,t)∈Rnew->(x,t)∈Snew) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 ∀ (hzero:μ (dr F Snew R labels)=0),μ (dr F Rnew R labels)=0:=by
 intro IJ i6 dr hzero
 exact measure_mono_null (aIA F Rnew Snew R labels aq) hzero
section J
open scoped ENNReal
lemma Yy {A B:Type} (v:A->ℝ) (w:B->ℝ≥0∞) (e:A->B) (he:Injective e) (hv: ∀ a,0≤v a) (hb: ∀ a,ENNReal.ofReal (v a)≤w (e a)) (hw:(∑' b,w b ^ 2) < ∞) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 Real.sqrt (∑' a,v a ^ 2)≤(a8 w).toReal:=by
 intro a8
 have hE:(∑' a,ENNReal.ofReal (v a ^ 2)) ≤ ∑' b,w b ^ 2:=by
  calc
   _ = ∑' a,ENNReal.ofReal (v a) ^ 2:=by
    congr 1
    funext a
    exact ENNReal.ofReal_pow (hv a) 2
   _ ≤ ∑' a,w (e a) ^ 2:=ENNReal.tsum_le_tsum
    (fun a=>pow_le_pow_left' (hb a) 2)
   _≤_:=ENNReal.tsum_comp_le_tsum_of_injective he (fun b=>w b ^ 2)
 have hr:=ENNReal.toReal_mono hw.ne hE
 rw [ENNReal.tsum_toReal_eq (fun _=>ENNReal.ofReal_ne_top)] at hr
 simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hr
 unfold a8;rw [← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow]
 exact Real.sqrt_le_sqrt hr
end J
section J
open scoped Classical
variable {X:Type} {C:Type*}
lemma wHigh68882 (B:ℕ->Set X) (U:C->Set X) (gC:Set C->C->Prop) (n:ℕ) (A:Set C) :
 let ua {X:Type} (B:ℕ->Set X) (U:C->Set X)
   (gC:Set C->C->Prop) (n:ℕ) (A:Set C):Set C:=by
  classical
  exact if h: ∃ c,gC A c∧B n⊆U c then insert h.choose A else A
 A⊆ua B U gC n A:=by
 intro ua
 classical
 unfold ua
 split
 ·exact subset_insert _ _
 ·exact Subset.refl _
lemma wHigh68890 (B:ℕ->Set X) (U:C->Set X) (gC:Set C->C->Prop) (n:ℕ) {A:Set C} (hA:A.Finite) :
 let ua {X:Type} (B:ℕ->Set X) (U:C->Set X)
   (gC:Set C->C->Prop) (n:ℕ) (A:Set C):Set C:=by
  classical
  exact if h: ∃ c,gC A c∧B n⊆U c then insert h.choose A else A
 (ua B U gC n A).Finite:=by
 intro ua
 classical
 unfold ua
 split
 ·exact hA.insert _
 ·exact hA
lemma wHigh68898 (B:ℕ->Set X) (U:C->Set X) (gC:Set C->C->Prop) (n:ℕ) (A:Set C) :
 let ua {X:Type} (B:ℕ->Set X) (U:C->Set X)
   (gC:Set C->C->Prop) (n:ℕ) (A:Set C):Set C:=by
  classical
  exact if h: ∃ c,gC A c∧B n⊆U c then insert h.choose A else A
 (ua B U gC n A \ A).Subsingleton:=by
 intro ua
 classical
 unfold ua
 split
 ·intro c hc d hd
  exact (hc.1.resolve_right hc.2).trans (hd.1.resolve_right hd.2).symm
 ·intro c hc
  exact (hc.2 hc.1).elim
set_option maxHeartbeats 480000 in
lemma wHighA [TopologicalSpace X] [SecondCountableTopology X] (U:C->Set X) (hU: ∀ c,IsOpen (U c)) (gC:Set C->C->Prop) (Uv: ∀ {A D:Set C},A⊆D -> ∀ c,gC D c →
   ∃ d,gC A d∧U c⊆U d) :
 ∃ A:ℕ->Set C,
   A 0 = ∅ ∧ (∀ n,(A n).Finite)∧Monotone A ∧
   (∀ n,(A (n+1) \ A n).Subsingleton) ∧
   (∀ n c,c∈A (n+1) \ A n->gC (A n) c) ∧
   (⋃ n,A n).Countable ∧
   ∀ c,gC (⋃ n,A n) c->U c ⊆ ⋃ d ∈ ⋃ n,A n,U d:=by
 let ua {X:Type} (B:ℕ->Set X) (U:C->Set X)
   (gC:Set C->C->Prop) (n:ℕ) (A:Set C):Set C:=by
  classical
  exact if h: ∃ c,gC A c∧B n⊆U c then insert h.choose A else A
 classical
 obtain ⟨B,hB⟩:=TopologicalSpace.exists_seq_basis X
 let A:ℕ->Set C:=Nat.rec ∅ (fun n D=>ua B U gC n D)
 have gn (n:ℕ):A (n+1)=ua B U gC n (A n):=rfl
 have dc:Monotone A:=monotone_nat_of_le_succ fun n =>
  wHigh68882 B U gC n (A n)
 have bj (n:ℕ):(A n).Finite:=by
  induction n with
  | zero=>exact finite_empty
  | succ n ih=>exact wHigh68890 B U gC n ih
 refine ⟨A,rfl,bj,dc,fun n=>wHigh68898 B U gC n (A n),
  ?_,countable_iUnion fun n=>(bj n).countable,?_⟩
 ·intro n c hc
  rw [gn] at hc
  unfold ua at hc
  split at hc
  ·rename_i h
   have he:c=h.choose:=hc.1.resolve_right hc.2
   subst c
   exact h.choose_spec.1
  ·exact (hc.2 hc.1).elim
 ·intro c hc x hx
  obtain ⟨V,hV,hxV,hVU⟩:=hB.exists_subset_of_mem_open hx (hU c)
  obtain ⟨n,rfl⟩:=hV
  obtain ⟨d,hd,hcd⟩:=Uv (subset_iUnion A n) c hc
  have hn: ∃ d,gC (A n) d∧B n⊆U d:=⟨d,hd,hVU.trans hcd⟩
  have CK:hn.choose∈A (n+1):=by
   rw [gn]
   simp only [ua,dif_pos hn,mem_insert_iff,true_or]
  exact mem_iUnion₂.mpr ⟨hn.choose,mem_iUnion.mpr ⟨n+1,CK⟩,hn.choose_spec.2 hxV⟩
end J
section J
variable {X C:Type}
lemma aBU
  [TopologicalSpace X] [SecondCountableTopology X]
  (U:C->Set X) (hU: ∀ c,IsOpen (U c)) (grade:C->ℕ)
  (gC:Set C->C->Prop)
  (Uv: ∀ {A D:Set C},A⊆D -> ∀ c,gC D c →
   ∃ d,gC A d∧grade d=grade c∧U c⊆U d) :
  ∃ A:ℕ->Set C,
   A 0 = ∅ ∧ (∀ n,(A n).Finite)∧Monotone A ∧
   (∀ n,(A (n+1) \ A n).Subsingleton) ∧
   (∀ n c,c∈A (n+1) \ A n->gC (A n) c) ∧
   (⋃ n,A n).Countable ∧
   ∀ c,gC (⋃ n,A n) c -> ∀ x∈U c,
    ∃ d ∈ ⋃ n,A n,grade d=grade c∧x∈U d:=by
 let V:C->Set (ℕ × X):=fun c=>{grade c} ×ˢ U c
 have hV (c:C):IsOpen (V c):=(isOpen_discrete _).prod (hU c)
 have mc {A D:Set C} (hAD:A⊆D) (c:C) (hc:gC D c) :
   ∃ d,gC A d∧V c⊆V d:=by
  obtain ⟨d,hd,hg,hcd⟩:=Uv hAD c hc
  refine ⟨d,hd,?_⟩
  intro p hp
  exact ⟨by simpa only [V,mem_prod,mem_singleton_iff,hg] using hp.1,hcd hp.2⟩
 obtain ⟨A,h0,bj,dc,gm,fu,en,ay⟩:=
  wHighA V hV gC mc
 refine ⟨A,h0,bj,dc,gm,fu,en,?_⟩
 intro c hc x hx
 obtain ⟨d,hd,hp⟩:=mem_iUnion₂.mp (ay c hc (show (grade c,x)∈V c from ⟨rfl,hx⟩))
 exact ⟨d,hd,hp.1.symm,hp.2⟩
end J
namespace eX
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] in
lemma Cw {X T I J K:Type} [TopologicalSpace X] (F:Set X) (N:Set (X × T)) (R:I->Set (X × T)) (S:J->Set (X × T)) (a:K->I) (b:K->J) (h: ∀ k,R (a k)=S (b k)) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 dr F N R a=dr F N S b:=by
 intro IJ i6 dr
 have he:i6 R a=i6 S b:=by
  unfold i6
  apply iUnion_congr
  intro k
  rw [h k]
 unfold dr
 rw [he]
end J
end eX
section J
variable {X:Type}
lemma O4 (t:UnitAddCircle):volume ({t}:Set UnitAddCircle)=0:=by
 obtain ⟨x,rfl⟩:=QuotientAddGroup.mk_surjective t
 simpa only [Set.image_singleton] using
  (yO (show volume ({x}:Set ℝ)=0 from measure_singleton x))
lemma a1N (H:ℕ->Set (UnitAddCircle × X)) (x:X)
  (c2: ∀ i t u,(t,x)∈H i->(u,x)∈H i->t=u) (i:ℕ) :
  volume {t:UnitAddCircle | (t,x)∈H i}=0:=by
 have hs:({t:UnitAddCircle | (t,x)∈H i}).Subsingleton:=by
  intro t ht u hu
  exact c2 i t u ht hu
 let:NullSingletonClass (volume:Measure UnitAddCircle):=
  ⟨O4⟩
 exact hs.countable.measure_zero volume
end J
section J
variable {X:Type}
variable [MeasurableSpace X]
lemma arl (H:ℕ->Set (UnitAddCircle × X)) (B flags:Set X)
  (ν:Measure X) [NullSingletonClass ν] (dN:flags.Countable) (hB:ν Bᶜ=0)
  (c2: ∀ x∈B \ flags,∀ i t u,(t,x)∈H i->(u,x)∈H i->t=u) :
  ∀ᵐ x ∂ν,x∈B ∧ ∀ i,volume {t:UnitAddCircle | (t,x)∈H i}=0:=by
 have bw: ∀ᵐ x ∂ν,x∈B:=by
  rw [ae_iff]
  change ν Bᶜ=0
  exact hB
 have hnot: ∀ᵐ x ∂ν,x∉flags:=
  (measure_eq_zero_iff_ae_notMem).mp (dN.measure_zero ν)
 filter_upwards [bw,hnot] with x hx Vc
 exact ⟨hx,a1N H x (c2 x ⟨hx,Vc⟩)⟩
end J
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] in
lemma n7.mono {H:ℕ->Set (UnitAddCircle × Sphere)} {F K:Set Sphere} :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 let nn {X:Type} (H:ℕ->Set (UnitAddCircle × X)) (i:ℕ):Set (X × UnitAddCircle):=
  Prod.swap ⁻¹' H i
 let n7 {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)) (F:Set X):Prop:=
  ∀ (j n:ℕ) (l:Fin n->ℕ),(∀ k,l k<j) →
   ((volume:Measure UnitAddCircle).prod
    (volume:Measure (Fin n->UnitAddCircle)))
    (dr F (nn H j) (nn H) l)=0
 ∀ (h:n7 H K) (hFK:F⊆K),n7 H F:=by
 intro IJ i6 dr nn n7 h hFK
 intro j n labels hlt
 apply measure_mono_null _ (h j n labels hlt)
 rintro _ ⟨⟨x,t,θ⟩,hx,rfl⟩
 exact ⟨(x,t,θ),⟨hFK hx.1,hx.2⟩,rfl⟩
end J
section J
open Metric
open scoped ENNReal
lemma aq3 (a b:ℝ) :
  ((↑):ℝ->UnitAddCircle) '' Icc a b =
   closedBall (((a+b)/2:ℝ):UnitAddCircle) ((b - a)/2):=by
 apply Subset.antisymm (Z1 a b)
 intro θ hθ
 obtain ⟨y,rfl⟩:=QuotientAddGroup.mk_surjective θ
 have hy:y∈((↑):ℝ->UnitAddCircle) ⁻¹'
   closedBall (((a+b)/2:ℝ):UnitAddCircle) ((b - a)/2):=hθ
 rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at hy
 obtain ⟨z,hz⟩:=mem_iUnion.mp hy
 rw [mem_closedBall,Real.dist_eq] at hz
 simp only [zsmul_eq_mul,mul_one] at hz
 refine ⟨y - (z:ℝ),?_,?_⟩
 ·obtain ⟨hl,hu⟩:=abs_le.mp hz
  constructor <;> linarith
 ·apply ZF.mpr
  refine ⟨-z,?_⟩
  push_cast
  ring
lemma bji (a b:ℝ) :
  volume (((↑):ℝ->UnitAddCircle) '' Icc a b) =
   ENNReal.ofReal (min 1 (b - a)):=by
 rw [aq3,AddCircle.volume_closedBall]
 congr 2
 ring
end J
section J
open scoped ENNReal NNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] in
set_option maxHeartbeats 480000 in
lemma bcC {G U:Set Sphere} (e:G ≃ₜ U) (hU:IsOpen U) (π:Sphere->Sphere) (he: ∀ y:G,(e y).val=π y.val) (f:Sphere->ℝ) (hf:ContinuousOn f U) {K:Set ℂ} (hzero: ∀ z:ℂ,(z:Sphere)∈G->z∉K->f (π (z:Sphere))=0) (aU:OnePoint.infty∈G->f (π OnePoint.infty)=0) {t:UnitAddCircle} (ht0:t≠0) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 U∩{x | (x,t)∈bm U f} ⊆
   (fun z:ℂ=>π (z:Sphere)) ''
    ((K∩((↑):ℂ->Sphere) ⁻¹' G) ∩
     {z | (f (π (z:Sphere)):UnitAddCircle)=t}):=by
 intro cx c0 bm
 intro x hx
 let y:=e.symm ⟨x,hx.1⟩
 have hy:π y.val=x:=by rw [← he y];exact congrArg Subtype.val (e.apply_symm_apply _)
 have hft:(f x:UnitAddCircle)=t:=(ze hU hf hx.1).mp hx.2
 cases hp:y.val using OnePoint.rec with
 | infty =>
   have hz:f x=0:=by rw [← hy,hp];exact aU (hp ▸ y.property)
   exact (ht0 (by simpa only [hz,AddCircle.coe_zero] using hft.symm)).elim
 | coe z =>
   have hzG:(z:Sphere)∈G:=hp ▸ y.property
   have hzK:z∈K:=by
    by_contra hn
    have hz:f x=0:=by rw [← hy,hp];exact hzero z hzG hn
    exact ht0 (by simpa only [hz,AddCircle.coe_zero] using hft.symm)
   refine ⟨z,⟨⟨hzK,hzG⟩,?_⟩,?_⟩
   ·change (f (π (z:Sphere)):UnitAddCircle)=t
    rwa [← hp,hy]
   ·change π (z:Sphere)=x
    rw [← hp,hy]
end J
section J
variable {Ω T Z:Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace Z]
lemma Xr (f:Ω->T) (hf:Measurable f) :
  Measurable (fun μ:ProbabilityMeasure Ω=>μ.map hf.aemeasurable):=by
 apply Measurable.subtype_mk
 exact (Measure.measurable_map f hf).comp measurable_subtype_coe
lemma bbf (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω) (cN:Measurable law) (f:Ω->T) (hf:Measurable f) :
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 (lg P law cN).map hf.aemeasurable =
   lg P (fun z=>(law z).map hf.aemeasurable)
    ((Xr f hf).comp cN):=by
 intro lg
 apply Subtype.ext
 ext E hE
 change ((P:Measure Z).bind (fun z=>(law z:Measure Ω))).map f E =
  ((P:Measure Z).bind (fun z=>((law z).map hf.aemeasurable:Measure T))) E
 have hm:Measurable (fun z=>(law z:Measure Ω)):=
  measurable_subtype_coe.comp cN
 have hn:Measurable (fun z=>((law z).map hf.aemeasurable:Measure T)):=
  measurable_subtype_coe.comp ((Xr f hf).comp cN)
 rw [Measure.map_apply hf hE,Measure.bind_apply (hf hE) hm.aemeasurable,
  Measure.bind_apply hE hn.aemeasurable]
 apply lintegral_congr
 intro z
 exact (Measure.map_apply hf hE).symm
end J
section J
open ProbabilityTheory
open scoped ENNReal
variable {Z X:Type} [MeasurableSpace Z] [MeasurableSpace X]
 [MeasurableSpace.CountablyGenerated X]
set_option maxHeartbeats 480000 in
lemma akY (μ:Z->Measure X) (hμ:Measurable μ) (σ:Measure X) [IsFiniteMeasure σ] (mass energy:ℝ≥0∞) (ik:mass < ∞) :
 let w3 {X:Type} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] (σ μ:Measure X) (mass energy:ℝ≥0∞):Prop:=
  μ univ≤ mass ∧ ∃ g:X->ℝ≥0∞,
   Measurable g∧μ=σ.withDensity g∧(∫⁻ x,g x ^ 2 ∂σ)≤energy
 MeasurableSet {z | w3 σ (μ z) mass energy}:=by
 intro w3
 classical
 let A:Set Z:={z | μ z univ≤ mass}
 have hA:MeasurableSet A:=
  measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hμ) measurable_const
 let κ:Kernel Z X:=⟨A.piecewise μ (fun _=>0),hμ.piecewise hA measurable_const⟩
 let:IsFiniteKernel κ:=⟨⟨mass,ik,fun z=>by
  change A.piecewise μ (fun _=>0) z univ≤ mass
  by_cases hz:z∈A
  ·change μ z univ≤ mass at hz
   simpa only [Set.piecewise_eq_of_mem A μ _ hz] using hz
  ·simp [Set.piecewise_eq_of_notMem A μ _ hz]⟩⟩
 let η:Kernel Z X:=Kernel.const Z σ
 have heq (z:Z) (hz:z∈A):κ z=μ z:=by
  change A.piecewise μ (fun _=>0) z=μ z
  exact Set.piecewise_eq_of_mem A μ _ hz
 have hrn (z:Z):κ.rnDeriv η z=ᵐ[σ] (κ z).rnDeriv σ:=
  Kernel.rnDeriv_eq_rnDeriv_measure
 have ft:Measurable (fun z => ∫⁻ x,κ.rnDeriv η z x ^ 2 ∂σ):=
  (Kernel.measurable_rnDeriv κ η).pow_const 2 |>.lintegral_prod_right'
 have iM:MeasurableSet {z | κ z ≪ σ ∧
   (∫⁻ x,κ.rnDeriv η z x ^ 2 ∂σ)≤energy}:=
  (Kernel.measurableSet_absolutelyContinuous κ η).inter
   (measurableSet_le ft measurable_const)
 convert (postTransparency:=.instances) hA.inter iM using 1
 ext z
 change w3 σ (μ z) mass energy ↔
  z∈A∧κ z ≪ σ∧(∫⁻ x,κ.rnDeriv η z x ^ 2 ∂σ)≤energy
 constructor
 ·rintro ⟨hz,g,hg,MF,hge⟩
  have hk:κ z=σ.withDensity g:=(heq z hz).trans MF
  refine ⟨hz,hk ▸ withDensity_absolutelyContinuous _ _,?_⟩
  have aSI:κ.rnDeriv η z=ᵐ[σ] g:=
   (hrn z).trans (by rw [hk];exact Measure.rnDeriv_withDensity σ hg)
  apply le_trans (le_of_eq (lintegral_congr_ae ?_)) hge
  filter_upwards [aSI] with x hx
  exact congrArg (fun t:ℝ≥0∞ => t ^ 2) hx
 ·rintro ⟨hz,hac,he⟩
  refine ⟨hz,κ.rnDeriv η z,Kernel.measurable_rnDeriv_right κ η z,?_,he⟩
  rw [← heq z hz]
  exact ((withDensity_congr_ae (hrn z)).trans
   (Measure.withDensity_rnDeriv_eq (κ z) σ hac)).symm
end J
section J
open scoped ENNReal
variable {Z:Type} [MeasurableSpace Z] (P:Measure Z) [IsProbabilityMeasure P]
lemma aps {f:Z->ℝ≥0∞}
  (hf:AEMeasurable f P):(∫⁻ z,f z ∂P) ^ 2 ≤ ∫⁻ z,f z ^ 2 ∂P:=by
 have vA:(2:ℝ).HolderConjugate 2:=
  Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
 have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq P vA hf
  (g:=fun _=>1) measurable_const.aemeasurable
 have hb:(∫⁻ z,f z ∂P)≤(∫⁻ z,f z ^ 2 ∂P) ^ (1/2:ℝ):=by
  simpa [Pi.mul_apply,ENNReal.rpow_two] using h
 apply (pow_le_pow_left' hb 2).trans_eq
 rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
 norm_num
lemma aHZ {I:Type} (F:Finset I)
  (f:I->Z->ℝ≥0∞) (hf: ∀ i∈F,Measurable (f i))
  (E:ℝ≥0∞) (hE: ∀ᵐ z ∂P,∑ i∈F,f i z ^ 2≤E) :
  (∑ i∈F,(∫⁻ z,f i z ∂P) ^ 2)≤E:=by
 calc
  _ ≤ ∑ i∈F,∫⁻ z,f i z ^ 2 ∂P:=
   Finset.sum_le_sum fun i hi=>aps P (hf i hi).aemeasurable
  _ = ∫⁻ z,∑ i∈F,f i z ^ 2 ∂P:=
   (lintegral_finsetSum F (fun i hi=>(hf i hi).pow_const 2)).symm
  _ ≤ ∫⁻ _z,E ∂P:=lintegral_mono_ae hE
  _=E:=by simp
lemma ayp {X:Type} [MeasurableSpace X]
  (σ:Measure X) [SFinite σ] (g:Z × X->ℝ≥0∞) (hg:Measurable g)
  (E:ℝ≥0∞) (hE: ∀ᵐ z ∂P,∫⁻ x,g (z,x) ^ 2 ∂σ≤E) :
  (∫⁻ x,(∫⁻ z,g (z,x) ∂P) ^ 2 ∂σ)≤E:=by
 calc
  _ ≤ ∫⁻ x,∫⁻ z,g (z,x) ^ 2 ∂P ∂σ:=by
   apply lintegral_mono
   intro x
   exact aps P
    (hg.comp measurable_prodMk_right).aemeasurable
  _ = ∫⁻ z,∫⁻ x,g (z,x) ^ 2 ∂σ ∂P:=
   lintegral_lintegral_swap ((hg.comp measurable_swap).pow_const 2).aemeasurable
  _ ≤ ∫⁻ _z,E ∂P:=lintegral_mono_ae hE
  _=E:=by simp
end J
section J
open ProbabilityTheory
open scoped ENNReal
variable {Z X:Type} [MeasurableSpace Z] [MeasurableSpace X]
 [MeasurableSpace.CountablyGenerated X]
lemma a1f (μ:Z->Measure X) (hμ:Measurable μ) (σ:Measure X) [IsFiniteMeasure σ] (mass energy:ℝ≥0∞) (ik:mass < ∞) :
 let w3 {X:Type} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] (σ μ:Measure X) (mass energy:ℝ≥0∞):Prop:=
  μ univ≤ mass ∧ ∃ g:X->ℝ≥0∞,
   Measurable g∧μ=σ.withDensity g∧(∫⁻ x,g x ^ 2 ∂σ)≤energy
 ∀ (dE: ∀ z,w3 σ (μ z) mass energy),∃ g:Z × X->ℝ≥0∞,Measurable g ∧ ∀ z,
   μ z=σ.withDensity (fun x=>g (z,x))∧(∫⁻ x,g (z,x) ^ 2 ∂σ)≤energy:=by
 intro w3 dE
 let κ:Kernel Z X:=⟨μ,hμ⟩
 let:IsFiniteKernel κ:=⟨⟨mass,ik,fun z=>(dE z).1⟩⟩
 let η:Kernel Z X:=Kernel.const Z σ
 let g:Z × X->ℝ≥0∞:=fun p=>κ.rnDeriv η p.1 p.2
 refine ⟨g,Kernel.measurable_rnDeriv κ η,?_⟩
 intro z
 obtain ⟨f,hf,aip,hfe⟩:=(dE z).2
 have hrn:(fun x=>g (z,x))=ᵐ[σ] (μ z).rnDeriv σ:=
  Kernel.rnDeriv_eq_rnDeriv_measure
 have hgf:(fun x=>g (z,x))=ᵐ[σ] f:=
  hrn.trans (by rw [aip];exact Measure.rnDeriv_withDensity σ hf)
 refine ⟨aip.trans (withDensity_congr_ae hgf).symm,?_⟩
 apply le_trans (le_of_eq (lintegral_congr_ae ?_)) hfe
 filter_upwards [hgf] with x hx
 exact congrArg (fun t:ℝ≥0∞ => t ^ 2) hx
lemma aaN (μ:Z->Measure X) (hμ:Measurable μ) (σ:Measure X) [IsFiniteMeasure σ] (mass energy:ℝ≥0∞) (ik:mass < ∞) :
 let w3 {X:Type} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] (σ μ:Measure X) (mass energy:ℝ≥0∞):Prop:=
  μ univ≤ mass ∧ ∃ g:X->ℝ≥0∞,
   Measurable g∧μ=σ.withDensity g∧(∫⁻ x,g x ^ 2 ∂σ)≤energy
 ∀ (dE: ∀ z,w3 σ (μ z) mass energy) (P:Measure Z) [IsProbabilityMeasure P],w3 σ (P.bind μ) mass energy:=by
 intro w3 dE P _
 obtain ⟨g,hg,MF⟩:=a1f μ hμ σ
  mass energy ik dE
 have aQJ:(P.bind μ) univ≤ mass:=by
  rw [Measure.bind_apply MeasurableSet.univ hμ.aemeasurable]
  calc
   _ ≤ ∫⁻ _z,mass ∂P:=lintegral_mono fun z=>(dE z).1
   _=mass:=by simp
 refine ⟨aQJ,(fun x => ∫⁻ z,g (z,x) ∂P),
  (hg.comp measurable_swap).lintegral_prod_right',?_,?_⟩
 ·ext s hs
  rw [Measure.bind_apply hs hμ.aemeasurable,withDensity_apply _ hs]
  simp_rw [(MF _).1,withDensity_apply _ hs]
  exact lintegral_lintegral_swap hg.aemeasurable
 ·exact ayp P σ g hg energy
   (Eventually.of_forall fun z=>(MF z).2)
end J
section J
open scoped ENNReal
variable {Ω S Z:Type} [MeasurableSpace Ω] [MeasurableSpace Z]
lemma a4p [Countable S] (v:S->Ω->ℝ≥0∞) (hv: ∀ s,Measurable (v s)) (iG:ℝ≥0∞) :
 let sw {Ω:Type} {S:Type} [MeasurableSpace Ω] (v:S->Ω->ℝ≥0∞) (iG:ℝ≥0∞)
   (μ:ProbabilityMeasure Ω):Prop:=
  ∀ F:Finset S,∑ s∈F,(∫⁻ w,v s w ∂(μ:Measure Ω)) ^ 2≤ iG
 MeasurableSet {μ:ProbabilityMeasure Ω | sw v iG μ}:=by
 intro sw
 simp only [sw,Set.ofPred_forall]
 apply MeasurableSet.iInter
 intro F
 apply measurableSet_le _ measurable_const
 exact Finset.measurable_sum F fun s _ =>
  (((Measure.measurable_lintegral (hv s)).comp measurable_subtype_coe).pow_const 2)
set_option maxHeartbeats 480000 in
lemma sw.IE (v:S->Ω->ℝ≥0∞) (hv: ∀ s,Measurable (v s)) (iG:ℝ≥0∞) (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω) (cN:Measurable law) :
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 let sw {Ω:Type} {S:Type} [MeasurableSpace Ω] (v:S->Ω->ℝ≥0∞) (iG:ℝ≥0∞)
   (μ:ProbabilityMeasure Ω):Prop:=
  ∀ F:Finset S,∑ s∈F,(∫⁻ w,v s w ∂(μ:Measure Ω)) ^ 2≤ iG
 ∀ (hbound: ∀ᵐ z ∂(P:Measure Z),sw v iG (law z)),sw v iG (lg P law cN):=by
 intro lg sw hbound
 have akj (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω) (cN:Measurable law) {f:Ω->ℝ≥0∞} (hf:Measurable f): ∫⁻ x,f x ∂(lg P law cN:Measure Ω) = ∫⁻ z,∫⁻ x,f x ∂(law z:Measure Ω) ∂(P:Measure Z):=akj (P:=P) (law:=law) (cN:=cN) (f:=f) (hf:=hf)
 intro F
 simp_rw [akj P law cN (hv _)]
 apply aHZ (P:Measure Z) F
  (fun s z => ∫⁻ w,v s w ∂(law z:Measure Ω))
  (fun s _=>(Measure.measurable_lintegral (hv s)).comp
   (measurable_subtype_coe.comp cN)) iG
 exact hbound.mono fun z hz=>hz F
end J
section J
open scoped ENNReal
variable {X:Type} [MeasurableSpace X]
lemma KK (σ:Measure X) [IsFiniteMeasure σ] {energy:ℝ≥0∞} (aF:energy < ∞) :
 let lr {X:Type} [MeasurableSpace X] (σ:Measure X) (energy:ℝ≥0∞):ℝ≥0∞:=
  energy ^ (1/2:ℝ)*(σ univ) ^ (1/2:ℝ)
 lr σ energy < ∞:=by
 intro lr
 exact ENNReal.mul_lt_top
  (ENNReal.rpow_lt_top_of_nonneg (by norm_num) aF.ne)
  (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top σ univ))
lemma W4 (σ:Measure X) {g:X->ℝ≥0∞} (hg:Measurable g) {energy:ℝ≥0∞} (aF:(∫⁻ x,g x ^ 2 ∂σ)≤energy) :
 let lr {X:Type} [MeasurableSpace X] (σ:Measure X) (energy:ℝ≥0∞):ℝ≥0∞:=
  energy ^ (1/2:ℝ)*(σ univ) ^ (1/2:ℝ)
 (σ.withDensity g) univ≤lr σ energy:=by
 intro lr
 have vA:(2:ℝ).HolderConjugate 2:=
  Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
 have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq σ vA hg.aemeasurable
  (g:=fun _=>1) measurable_const.aemeasurable
 have hb:(∫⁻ x,g x ∂σ) ≤
   (∫⁻ x,g x ^ 2 ∂σ) ^ (1/2:ℝ)*(σ univ) ^ (1/2:ℝ):=by
  simpa [Pi.mul_apply,ENNReal.rpow_two] using h
 rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
 exact hb.trans (mul_le_mul' (ENNReal.rpow_le_rpow aF (by norm_num)) le_rfl)
lemma aaO (σ:Measure X) (μ:Measure X) {g:X->ℝ≥0∞} (hg:Measurable g) (hμ:μ=σ.withDensity g) {energy:ℝ≥0∞} (aF:(∫⁻ x,g x ^ 2 ∂σ)≤energy) :
 let w3 {X:Type} [MeasurableSpace X] (σ μ:Measure X) (mass energy:ℝ≥0∞):Prop:=
  μ univ≤ mass ∧ ∃ g:X->ℝ≥0∞,
   Measurable g∧μ=σ.withDensity g∧(∫⁻ x,g x ^ 2 ∂σ)≤energy
 let lr {X:Type} [MeasurableSpace X] (σ:Measure X) (energy:ℝ≥0∞):ℝ≥0∞:=
  energy ^ (1/2:ℝ)*(σ univ) ^ (1/2:ℝ)
 w3 σ μ (lr σ energy) energy:=by
 intro w3 lr
 refine ⟨?_,g,hg,hμ,aF⟩
 rw [hμ]
 exact W4 σ hg aF
end J
section J
open scoped ENNReal
lemma B8 {A B:Type} (v:B->ℝ≥0∞) (e:A->B) (he:Injective e) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (v∘e)≤a8 v:=by
 intro a8
 apply ENNReal.rpow_le_rpow _ (by norm_num)
 exact ENNReal.tsum_comp_le_tsum_of_injective he (fun b=>v b ^ 2)
lemma acK {X A B:Type} (v:X->ℝ≥0∞) (a:A->X) (b:B->X) (ha:Injective a) (hab:range a⊆range b) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (v∘a)≤a8 (v∘b):=by
 intro a8
 classical
 choose e he using fun s=>hab (mem_range_self s)
 have hinj:Injective e:=by
  intro s t h
  apply ha
  rw [← he s,← he t,h]
 simpa only [Function.comp_def,he] using
  B8 (v∘b) e hinj
end J
section J
variable {X:Type} [MeasurableSpace X]
lemma bhb (μ:ProbabilityMeasure X) (A:Set X) (hA:MeasurableSet A) (bw: ∀ᵐ x ∂(μ:Measure X),x∈A) :
 let apM {X:Type} [MeasurableSpace X] (μ:ProbabilityMeasure X) (A:Set X)
   (hA:MeasurableSet A) (bw: ∀ᵐ x ∂(μ:Measure X),x∈A):ProbabilityMeasure A:=
  ⟨(μ:Measure X).comap Subtype.val,⟨by
   rw [(MeasurableEmbedding.subtype_coe hA).comap_apply,image_univ,Subtype.range_coe]
   exact (measure_congr (s:=A) (t:=univ) (bw.mono fun x hx=>propext ⟨fun _=> mem_univ x,fun _=>hx⟩)).trans measure_univ⟩⟩
 (apM μ A hA bw).map measurable_subtype_coe.aemeasurable=μ:=by
 intro apM
 apply ProbabilityMeasure.toMeasure_injective
 rw [ProbabilityMeasure.toMeasure_map]
 ext s hs
 rw [Measure.map_apply measurable_subtype_coe hs]
 change (μ:Measure X).comap Subtype.val (Subtype.val ⁻¹' s)=(μ:Measure X) s
 rw [(MeasurableEmbedding.subtype_coe hA).comap_apply]
 rw [image_preimage_eq_inter_range,Subtype.range_coe]
 apply measure_congr
 filter_upwards [bw] with x hx
 exact propext ⟨fun h=>h.1,fun h=>⟨h,hx⟩⟩
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
set_option maxHeartbeats 480000 in
lemma a3l {Z:Type} [MeasurableSpace Z] (P:ProbabilityMeasure Z) (γmap:Z->C(unitInterval,X)) (kQ:Measurable γmap) {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (U Flags:Set X) (hU:IsSigmaCompact U) (cz:Flags.Countable) (av:Disjoint U Flags) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 ∀ (pe: ∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ z,aX {x | (t,x)∈H} (γmap z) ∂(P:Measure Z)) < ∞ ∧
   ∀ᵐ z ∂(P:Measure Z),
    ¬ ∃ x∈range (γmap z)∩(Uᶜ \ Flags),(t,x)∈H),∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ γ,aX {x | (t,x)∈H} γ
    ∂(P.map kQ.aemeasurable:Measure C(unitInterval,X))) < ∞ ∧
   ∀ᵐ γ:C(unitInterval,X) ∂(P.map kQ.aemeasurable:Measure C(unitInterval,X)),
    ¬ ∃ x∈range γ∩(Uᶜ \ Flags),(t,x)∈H:=by
 intro aX pe
 have jn:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX {x | (p.2,x)∈H} p.1):=by
  simpa only [exists_const,Prod.swap_prod_mk,mem_preimage] using
   (DJ
    (H:=fun _:ℕ=>Prod.swap ⁻¹' H) (fun _=>hH.preimage continuous_swap))
 have ea:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX (U∩{x | (p.2,x)∈H}) p.1):=
  DM hU (hH.preimage continuous_swap)
 have jv:=DK hH Flags cz
 filter_upwards [pe] with t ht
 have hm:Measurable (fun γ:C(unitInterval,X)=>aX {x | (t,x)∈H} γ):=
  jn.comp (measurable_id.prodMk (measurable_const (a:=t)))
 have hd:=ea.comp (measurable_id.prodMk (measurable_const (a:=t)))
 have hb:=jv.comp (measurable_id.prodMk (measurable_const (a:=t)))
 have hp:MeasurableSet {γ:C(unitInterval,X) |
   aX {x | (t,x)∈H} γ < ∞ ∧
   aX {x | (t,x)∈H} γ ≤
    aX (U∩{x | (t,x)∈H}) γ +
    aX (Flags∩{x | (t,x)∈H}) γ}:=
  (measurableSet_lt hm measurable_const).inter (measurableSet_le hm (hd.add hb))
 have eu: ∀ᵐ z ∂(P:Measure Z),
   aX {x | (t,x)∈H} (γmap z) < ∞ ∧
   aX {x | (t,x)∈H} (γmap z) ≤
    aX (U∩{x | (t,x)∈H}) (γmap z) +
    aX (Flags∩{x | (t,x)∈H}) (γmap z):=by
  filter_upwards [ht.2,ae_lt_top (hm.comp kQ) ht.1.ne] with z hz bj
  exact ⟨bj,N0 U Flags _ (γmap z) hz⟩
 have bn: ∀ᵐ γ:C(unitInterval,X) ∂(P.map kQ.aemeasurable:Measure C(unitInterval,X)),
   aX {x | (t,x)∈H} γ < ∞ ∧
   aX {x | (t,x)∈H} γ ≤
    aX (U∩{x | (t,x)∈H}) γ +
    aX (Flags∩{x | (t,x)∈H}) γ:=by
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff kQ.aemeasurable hp).mpr eu
 refine ⟨?_,bn.mono fun γ hγ =>
  XB U Flags _ av γ hγ.1 hγ.2⟩
 rw [ProbabilityMeasure.toMeasure_map,lintegral_map' hm.aemeasurable kQ.aemeasurable]
 exact ht.1
end J
section J
open scoped ENNReal Classical
lemma Ew {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (B:Set X) (μ:Measure C(unitInterval,X)) :
 let qf {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × X):=
  {p | ∃ t:unitInterval,p.1 t=p.2}
 let iP {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:Measure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  μ {η | (η,x)∈qf}
 let ie {X:Type} [MetricSpace X]
   [MeasurableSpace C(unitInterval,X)] (B:Set X) (μ:Measure C(unitInterval,X)):X->ℝ≥0∞:=
  fun x=> if x∈B then iP μ x else 0
 support (ie B μ)=B∩support (iP μ):=by
 intro qf iP ie
 ext x
 by_cases hx:x∈B <;> simp [ie,hx]
end J
lemma ad0 {X:Type} (S:Set X) (hS:S.Countable) :
  ∃ F:ℕ->Finset X,Monotone F∧(∀ n,(F n:Set X)⊆S) ∧
   ∀ x∈S,∀ᶠ n in atTop,x∈F n:=by
 classical
 rcases S.eq_empty_or_nonempty with rfl | hne
 ·exact ⟨fun _ => ∅,fun _ _ _=>le_rfl,by simp,by simp⟩
 obtain ⟨f,rfl⟩:=hS.exists_eq_range hne
 refine ⟨fun n=>(Finset.range n).image f,?_,?_,?_⟩
 ·intro m n hmn
  exact Finset.image_mono f (Finset.range_mono hmn)
 ·intro n x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  exact mem_range_self i
 ·rintro x ⟨i,rfl⟩
  exact eventually_atTop.2 ⟨i+1,fun n hn =>
   Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) hn),rfl⟩⟩
lemma aBT {I A:Type} [Countable I]
  (f:I->A) (a₀:A) :
  ∃ g:ℕ->A,(∀ i,∃ n,g n=f i) ∧ ∀ n,g n=a₀ ∨ ∃ i,g n=f i:=by
 let:=Encodable.ofCountable I
 let g (n:ℕ):A:=(Encodable.decode (α:=I) n).elim a₀ f
 refine ⟨g,?_,?_⟩
 ·intro i
  exact ⟨Encodable.encode i,by simp [g]⟩
 ·intro n
  cases h:Encodable.decode (α:=I) n with
  | none=>exact Or.inl (by simp [g,h])
  | some i=>exact Or.inr ⟨i,by simp [g,h]⟩
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [MeasurableSpace X] [BorelSpace C(unitInterval,X)] in
lemma a7K (μ:ProbabilityMeasure C(unitInterval,X)) (B:Set X) (C:ℝ) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 ∀ (aH: ∀ F:Finset B,∑ x∈F,cJ μ x.val ^ 2≤C ^ 2),(∑' x:B,cp μ x.val ^ 2)≤ENNReal.ofReal (C ^ 2):=by
 intro cp cJ aH
 have mS (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):0≤cJ μ x:=mS (μ:=μ) (x:=x)
 apply ENNReal.summable.tsum_le_of_sum_le
 intro F
 have he:(∑ x∈F,cp μ x.val ^ 2) =
   ENNReal.ofReal (∑ x∈F,cJ μ x.val ^ 2):=by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ENNReal.ofReal_pow (mS μ x.val)]
  unfold cJ;rw [ENNReal.ofReal_toReal (ne_of_lt ((oM μ x.val).trans_lt (by simp)))]
 rw [he]
 exact ENNReal.ofReal_le_ofReal (aH F)
end J
lemma asg {α:Type} [LinearOrder α] (a:ℕ->α) (ha:Antitone a) :
  Pairwise (Disjoint on fun j=>Ioo (a (j+1)) (a j)):=by
 intro i j hij
 apply disjoint_left.mpr
 intro t hi hj
 rcases lt_or_gt_of_ne hij with hlt | hgt
 ·exact (hj.2.trans_le (ha (Nat.add_one_le_iff.mpr hlt))).not_ge hi.1.le
 ·exact (hi.2.trans_le (ha (Nat.add_one_le_iff.mpr hgt))).not_ge hj.1.le
section J
variable {X:Type} [TopologicalSpace X]
lemma afc (γ:C(unitInterval,X)) (V:ℕ->Set X) (hV: ∀j,IsOpen (V j)) (cV:Antitone V) (bg:γ ⊤ ∉ V 0) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 Antitone (fun j=>dB γ (V j)):=by
 intro dB
 intro i j hij
 apply afe γ (hV i) (cV hij)
 exact fun h=>bg (cV (Nat.zero_le i) h)
lemma afb (γ:C(unitInterval,X)) (V:ℕ->Set X) (hV: ∀j,IsOpen (V j)) (bY: ∀j,closure (V (j+1))⊆V j) {n:ℕ} (bc:γ ⊥ ∈ V (n+1)) (bg:γ ⊤ ∉ V 0) {j:ℕ} (hj:j≤n) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 dB γ (V (j+1))<dB γ (V j):=by
 intro dB
 have cV:Antitone V:=antitone_nat_of_succ_le (fun j=> subset_closure.trans (bY j))
 exact aff γ (hV (j+1)) (hV j) (bY j)
  (cV (Nat.add_le_add_right hj 1) bc)
  (fun h=>bg (cV (Nat.zero_le j) h))
end J
section J
open Metric Topology
lemma awa
  (G:Set Sphere) (π:Sphere->Sphere)
  (hr: ∀ x y,π x=π y ↔ x=y ∨
   (x∈Gᶜ∧y∈connectedComponentIn Gᶜ x))
  (S:Set Sphere) (hS:S⊆G):π ⁻¹' (π '' S)=S:=by
 ext x
 constructor
 ·rintro ⟨y,hy,hxy⟩
  rcases (hr y x).mp hxy with h | ⟨hg,_⟩
  ·exact h ▸ hy
  ·exact (hg (hS hy)).elim
 ·exact fun hx=> mem_image_of_mem π hx
end J
section J
open scoped ENNReal
variable {X:Type} [MeasurableSpace X]
lemma a22 (σ:Measure X) {g:X->ℝ≥0∞} (hg:Measurable g) {A:Set X} (hA:MeasurableSet A) :
 ((σ.withDensity g) A) ^ 2≤(∫⁻ x in A,g x ^ 2 ∂σ)*σ A:=by
 let lr {X:Type} [MeasurableSpace X] (σ:Measure X) (energy:ℝ≥0∞):ℝ≥0∞:=
  energy ^ (1/2:ℝ)*(σ univ) ^ (1/2:ℝ)
 have h:=W4 (σ.restrict A) hg
  (le_refl (∫⁻ x,g x ^ 2 ∂σ.restrict A))
 rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
 rw [withDensity_apply _ hA]
 apply (pow_le_pow_left' h 2).trans_eq
 rw [mul_pow,← ENNReal.rpow_two,← ENNReal.rpow_mul]
 norm_num
 rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
 norm_num
lemma bhE (σ:Measure X) {g:X->ℝ≥0∞}
  (Ty:(∫⁻ x,g x ^ 2 ∂σ) < ∞)
  (A:ℕ->Set X) (hA: ∀ n,MeasurableSet (A n)) (cV:Antitone A)
  (dK:σ (⋂ n,A n)=0) :
  Tendsto (fun n => ∫⁻ x in A n,g x ^ 2 ∂σ) atTop (𝓝 0):=by
 let ν:=σ.withDensity (fun x=>g x ^ 2)
 have bj:ν univ < ∞:=by
  rw [show ν=σ.withDensity (fun x=>g x ^ 2) from rfl,
   withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact Ty
 have hν:IsFiniteMeasure ν:=⟨bj⟩
 have hz:ν (⋂ n,A n)=0:=withDensity_absolutelyContinuous σ _ dK
 have ht:=tendsto_measure_iInter_atTop (μ:=ν)
  (fun n=>(hA n).nullMeasurableSet) cV ⟨0,measure_ne_top ν _⟩
 rw [hz] at ht
 simpa only [Function.comp_def,ν,withDensity_apply _ (hA _)] using ht
end J
section J
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma a2R {X:Type} [MeasurableSpace X]
  (σ:Measure X) {g:X->ℝ≥0∞} (hg:Measurable g)
  (Ty:(∫⁻ x,g x ^ 2 ∂σ) < ∞)
  (A:ℕ->Set X) (hA: ∀ n,MeasurableSet (A n)) (cV:Antitone A)
  (dK:σ (⋂ n,A n)=0) (r:ℕ->ℝ≥0) (hr: ∀ n,0<r n)
  (K p:ℝ≥0∞) (hK:K ≠ ∞)
  (ch: ∀ n,σ (A n)≤K*(r n:ℝ≥0∞) ^ 2)
  (ik: ∀ n,(r n:ℝ≥0∞)*p≤(σ.withDensity g) (A n)):p=0:=by
 have hb (n:ℕ):p ^ 2≤(∫⁻ x in A n,g x ^ 2 ∂σ)*K:=by
  have hmul:p ^ 2*(r n:ℝ≥0∞) ^ 2 ≤
    ((∫⁻ x in A n,g x ^ 2 ∂σ)*K)*(r n:ℝ≥0∞) ^ 2:=by
   calc
    _=((r n:ℝ≥0∞)*p) ^ 2:=by rw [mul_pow,mul_comm]
    _≤((σ.withDensity g) (A n)) ^ 2:=pow_le_pow_left' (ik n) 2
    _≤(∫⁻ x in A n,g x ^ 2 ∂σ)*σ (A n):=a22 σ hg (hA n)
    _≤(∫⁻ x in A n,g x ^ 2 ∂σ)*(K*(r n:ℝ≥0∞) ^ 2):=
     mul_le_mul' le_rfl (ch n)
    _=_:=(mul_assoc _ _ _).symm
  exact (ENNReal.mul_le_mul_iff_left
   (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (hr n).ne'))
   (ENNReal.pow_ne_top ENNReal.coe_ne_top)).mp hmul
 have ht:=ENNReal.Tendsto.mul_const
  (bhE σ Ty A hA cV dK) (Or.inr hK)
 have hp:p ^ 2≤0:=by
  have ht':Tendsto (fun n=>(∫⁻ x in A n,g x ^ 2 ∂σ)*K) atTop (𝓝 0):=by
   simpa using ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht' (Eventually.of_forall hb)
 simpa using (le_antisymm hp bot_le:p ^ 2=0)
end J
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] in
lemma axJ {X:Type} (m:X->ℝ≥0∞) (B:Set X) (p:X)
  (hB:{x | x∈B∧0< m x}.Countable)
  (hz: ∀ x,x∉B->x≠p-> m x=0):(support m).Countable:=by
 apply (hB.insert p).mono
 intro x hx
 by_cases hxp:x=p
 ·exact Or.inl hxp
 ·right
  have hxB:x∈B:=by
   by_contra hn
   exact hx (hz x hn hxp)
  exact ⟨hxB,pos_iff_ne_zero.mpr hx⟩
end J
section J
open scoped Classical
lemma wHighB {C:Type*} (A:ℕ->Set C)
  (hzero:A 0 = ∅) (dc:Monotone A)
  (gm: ∀ n,(A (n+1) \ A n).Subsingleton) :
  ∃ q:ℕ->Option C,
   (∀ n c,q n=some c ↔ c∈A (n+1) \ A n) ∧
   (∀ n c,c∈A n ↔ ∃ k<n,q k=some c):=by
 classical
 let q (n:ℕ):Option C:=
  if h:(A (n+1) \ A n).Nonempty then some h.choose else none
 have hq (n:ℕ) (c:C):q n=some c ↔ c∈A (n+1) \ A n:=by
  dsimp only [q]
  split_ifs with h
  ·constructor
   ·intro hc
    have he:=Option.some.inj hc
    exact he ▸ h.choose_spec
   ·intro hc
    exact congrArg some (gm n h.choose_spec hc)
  ·constructor
   ·intro hc
    exact hc.elim
   ·intro hc
    exact (h ⟨c,hc⟩).elim
 refine ⟨q,hq,?_⟩
 intro n c
 induction n with
 | zero=> simp [hzero]
 | succ n ih =>
   constructor
   ·intro hc
    by_cases s8:c∈A n
    ·obtain ⟨k,hk,he⟩:=ih.mp s8
     exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self n),he⟩
    ·exact ⟨n,Nat.lt_succ_self n,(hq n c).mpr ⟨hc,s8⟩⟩
   ·rintro ⟨k,hk,he⟩
    by_cases hkn:k<n
    ·exact dc (Nat.le_succ n) (ih.mpr ⟨k,hkn,he⟩)
    ·have hke:k=n:=Nat.eq_of_lt_succ_of_not_lt hk hkn
     subst k
     exact ((hq n c).mp he).1
end J
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] in
lemma atT (U:Set Sphere) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 bm U (fun _=>0)⊆{p:Sphere × UnitAddCircle | p.2=0}:=by
 intro cx c0 bm
 rintro _ ⟨⟨x,t⟩,ht,rfl⟩
 obtain ⟨a,b,s,ha,hb,_,he⟩:=tv.mp ht
 have hza:a=0:=xg continuousAt_const ha
 have hzb:b=0:=xg continuousAt_const hb
 have ht0:t=0:=by simpa only [hza,hzb,mul_zero,add_zero] using he
 change (t:UnitAddCircle)=0
 rw [ht0]
 rfl
omit [MeasurableSpace C(unitInterval,Sphere)] in
set_option maxHeartbeats 480000 in
lemma aqI (U F:Set Sphere) {I:Type} (R:I->Set (Sphere × UnitAddCircle)) (n:ℕ) (labels:Fin n->I) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 (volume.prod (Measure.pi (fun _:Fin n=>(volume:Measure UnitAddCircle))))
   (dr F (bm U (fun _=>0)) R labels)=0:=by
 intro cx c0 bm IJ i6 dr
 apply measure_mono_null (t:=({0}:Set UnitAddCircle) ×ˢ univ)
 ·rintro _ ⟨⟨x,t,θ⟩,hx,rfl⟩
  exact ⟨atT U hx.2.1,mem_univ _⟩
 ·simp only [Measure.prod_prod,O4,zero_mul]
end J
section J
open al
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] in
lemma Cx {X T I J:Type} [TopologicalSpace X] {F K:Set X} (hFK:F⊆K) (N:Set (X × T)) (R:I->Set (X × T)) (labels:J->I) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 dr F N R labels⊆dr K N R labels:=by
 intro IJ i6 dr
 rintro _ ⟨⟨x,t,θ⟩,h,rfl⟩
 exact ⟨(x,t,θ),⟨hFK h.1,h.2⟩,rfl⟩
end J
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma mZ.aaw :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {μ ν:ProbabilityMeasure C(unitInterval,Sphere)},
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let mZ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
   (μ η:ProbabilityMeasure C(unitInterval,X)):Prop:=
  ∃ f:C(unitInterval,X)->C(unitInterval,X),
   AEMeasurable f (μ:Measure C(unitInterval,X)) ∧
   (∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),range (f γ)⊆range γ) ∧
   (η:Measure C(unitInterval,X))≤(2:ℝ≥0∞) • ((μ:Measure C(unitInterval,X)).map f:Measure C(unitInterval,X))
 ∀ (ly:mZ μ ν) {x:Sphere} (hx:cp μ x=0),∀ᵐ γ:C(unitInterval,Sphere) ∂(ν:Measure C(unitInterval,Sphere)),x∉range γ:=by
 intro gMet μ ν
 intro cp mZ ly x hx
 obtain ⟨f,hf,hs,hν⟩:=ly
 have hμ: ∀ᵐ γ:C(unitInterval,Sphere) ∂(μ:Measure C(unitInterval,Sphere)),x∉range γ:=by
  apply ae_iff.mpr
  simpa only [not_not,mem_range,cp] using hx
 have Aw: ∀ᵐ γ:C(unitInterval,Sphere) ∂(μ:Measure C(unitInterval,Sphere)),
   x∉range (f γ):=by
  filter_upwards [hμ,hs] with γ hγ aq
  exact fun hx=>hγ (aq hx)
 have bn: ∀ᵐ γ:C(unitInterval,Sphere) ∂(μ.map hf:Measure C(unitInterval,Sphere)),
   x∉range γ:=by
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hf ?_).mpr Aw
  exact (pv x).isOpen_compl.measurableSet
 exact (Measure.absolutelyContinuous_of_le_smul hν).ae_le bn
end J
section J
open al
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma auh {μ:Measure (ℝ × ℝ)} {f:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hf:MemLp (a7 f) 2 μ),(∫ x,cq (a7 f) (fun z=>bT z • 1) x ∂μ) =
   (eLpNorm (fun x=>bL f x (1,0)) 2 μ).toReal ^ 2 +
    (eLpNorm (fun x=>bL f x (0,1)) 2 μ).toReal ^ 2:=by
 intro gF bT gu iH k0 bL a7 cq hf
 have aeU: ∀ (v:(ℝ × ℝ)->ℝ × ℝ) (z:ℝ × ℝ),cq v (fun z=>bT z • 1) z=(v z).1 ^ 2+(v z).2 ^ 2:=@aeU
 calc
  _ = ∫ x,(a7 f x).1 ^ 2+(a7 f x).2 ^ 2 ∂μ:=by
   apply integral_congr_ae
   exact Filter.Eventually.of_forall (aeU (a7 f))
  _=(∫ x,(a7 f x).1 ^ 2 ∂μ) +
    (∫ x,(a7 f x).2 ^ 2 ∂μ):=
   integral_add hf.fst.integrable_sq hf.snd.integrable_sq
  _=_:=by
   rw [MZ hf.fst,MZ hf.snd]
lemma aui {μ:Measure (ℝ × ℝ)} {f:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hf:MemLp (a7 f) 2 μ),Real.sqrt (∫ x,cq (a7 f)
   (fun z=>bT z • 1) x ∂μ) ≤
   (eLpNorm (fun x=>bL f x (1,0)) 2 μ).toReal +
    (eLpNorm (fun x=>bL f x (0,1)) 2 μ).toReal:=by
 intro gF bT gu iH k0 bL a7 cq hf
 have auh: ∀ {μ:Measure (ℝ × ℝ)} {f:(ℝ × ℝ)->UnitAddCircle} (hf:MemLp (a7 f) 2 μ),(∫ x,cq (a7 f) (fun z=>bT z • 1) x ∂μ)=(eLpNorm (fun x=>bL f x (1,0)) 2 μ).toReal ^ 2+(eLpNorm (fun x=>bL f x (0,1)) 2 μ).toReal ^ 2:=@auh
 rw [auh hf,Real.sqrt_le_iff]
 constructor
 ·positivity
 ·have hx:=ENNReal.toReal_nonneg
   (a:=eLpNorm (fun x=>bL f x (1,0)) 2 μ)
  have hy:=ENNReal.toReal_nonneg
   (a:=eLpNorm (fun x=>bL f x (0,1)) 2 μ)
  nlinarith [mul_nonneg hx hy]
end J
section J
open scoped ENNReal NNReal
lemma azq
  {X:Type} [MeasurableSpace X] (μ:Measure X) (g:X->ℝ≥0∞)
  (bw:MemLp (fun x=>(g x).toReal) 2 μ) :
  eLpNorm (fun x=>(g x).toReal) 2 μ≤(∫⁻ x,g x ^ 2 ∂μ) ^ (1/2:ℝ):=by
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
 simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
 apply ENNReal.rpow_le_rpow _ (by positivity)
 apply lintegral_mono
 intro x
 apply pow_le_pow_left'
 rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
 exact ENNReal.ofReal_toReal_le
lemma bfa :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (aF:(∫⁻ p,g p ^ 2 ∂aR) < ∞),eLpNorm (fun z:ℂ=>(gL B g z).toReal) 2 volume ≤
   (2*(B:ℝ≥0∞))*(∫⁻ p,g p ^ 2 ∂aR) ^ (1/2:ℝ):=by
 intro gBorel gBor B g hg
 intro jF aR gL aF
 apply (azq volume (gL B g)
  (Y4 B g hg aF)).trans
 have h:=ENNReal.rpow_le_rpow (ao3 B g hg)
  (by norm_num:(0:ℝ)≤1/2)
 rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
 have hconst:(4*(B:ℝ≥0∞) ^ 2) ^ (1/2:ℝ)=2*B:=by
  rw [show (4:ℝ≥0∞)*B ^ 2=(2*(B:ℝ≥0∞)) ^ 2 by ring,
   ← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num
 rwa [hconst] at h
set_option maxHeartbeats 480000 in
lemma bfb :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (aF:(∫⁻ p,g p ^ 2 ∂aR) < ∞) (Ω:Set (EuclideanSpace ℝ (Fin 2))),eLpNorm (fun x:(EuclideanSpace ℝ (Fin 2))=>(gL B g ⟨x 0,x 1⟩).toReal)
   2 (volume.restrict Ω) ≤
   (2*(B:ℝ≥0∞))*(∫⁻ p,g p ^ 2 ∂aR) ^ (1/2:ℝ):=by
 intro gBorel gBor B g hg
 intro jF aR gL aF Ω
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 have hmp:MeasurePreserving c4 volume volume:=
  (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
   zA
 calc
  _≤eLpNorm (fun x:(EuclideanSpace ℝ (Fin 2))=>(gL B g ⟨x 0,x 1⟩).toReal)
    2 volume:=eLpNorm_mono_measure _ Measure.restrict_le_self
  _=eLpNorm (fun z:ℂ=>(gL B g z).toReal) 2 volume:=
   eLpNorm_comp_measurePreserving
    (Y4 B g hg aF).aestronglyMeasurable hmp
  _≤_:=bfa B g hg aF
end J
section J
open scoped NNReal ENNReal
lemma akI (B:ℝ≥0) {R δ:ℝ} (hR:0≤R) (hδ:0<δ) :
 let uN (B:ℝ≥0) (R:ℝ):ℝ:=
  2*Real.sqrt Real.pi*R*(1+2*(B:ℝ))+2*Real.pi*R
 let rf (B:ℝ≥0) (R δ:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (δ/(uN B R+1))
 0<rf B R δ:=by
 intro uN rf
 apply ENNReal.ofReal_pos.mpr
 apply div_pos hδ
 have hc:0≤uN B R:=by unfold uN;positivity
 linarith
lemma akH (B:ℝ≥0) (R δ:ℝ) :
 let uN (B:ℝ≥0) (R:ℝ):ℝ:=
  2*Real.sqrt Real.pi*R*(1+2*(B:ℝ))+2*Real.pi*R
 let rf (B:ℝ≥0) (R δ:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (δ/(uN B R+1))
 rf B R δ ≠ ∞:=by
 intro uN rf
 exact ENNReal.ofReal_ne_top
set_option maxHeartbeats 480000 in
lemma a3X (B:ℝ≥0) {R δ:ℝ} (hR:0≤R) (hδ:0<δ) {a b:ℝ≥0∞} :
 let uN (B:ℝ≥0) (R:ℝ):ℝ:=
  2*Real.sqrt Real.pi*R*(1+2*(B:ℝ))+2*Real.pi*R
 let rf (B:ℝ≥0) (R δ:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (δ/(uN B R+1))
 ∀ (bh:a+b<rf B R δ),2*Real.sqrt Real.pi*R *
    (rf B R δ+(2*(B:ℝ≥0∞))*a).toReal +
   2*Real.pi*R*b.toReal<δ:=by
 intro uN rf bh
 let t:ℝ:=δ/(uN B R+1)
 have akH: ∀ (B:ℝ≥0) (R δ:ℝ),rf B R δ ≠ ∞:=@akH
 have hc:0≤uN B R:=by unfold uN;positivity
 have ht:0<t:=div_pos hδ (by linarith)
 have ha:a≤ENNReal.ofReal t:=(le_add_right le_rfl).trans bh.le
 have hb:b≤ENNReal.ofReal t:=(le_add_left le_rfl).trans bh.le
 have ha':a.toReal≤t:=by
  simpa only [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
 have hb':b.toReal≤t:=by
  simpa only [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
 have he:(rf B R δ+(2*(B:ℝ≥0∞))*a).toReal =
   t+(2*(B:ℝ))*a.toReal:=by
  rw [ENNReal.toReal_add (akH B R δ)
   (ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha)),
   ENNReal.toReal_mul]
  simp only [rf,ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofNat,
   ENNReal.coe_toReal,ENNReal.toReal_mul,t]
 rw [he]
 calc
  _≤2*Real.sqrt Real.pi*R*(t+(2*(B:ℝ))*t) +
    2*Real.pi*R*t:=by gcongr
  _=uN B R*t:=by unfold uN;ring
  _<(uN B R+1)*t:=by nlinarith
  _=δ:=mul_div_cancel₀ δ (by linarith:uN B R+1≠0)
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma apA
  (q:ℝ->ℝ) (hq:Continuous q) (hm:StrictMonoOn q (Ioo (0:ℝ) 1)) :
  StrictMonoOn q (Icc (0:ℝ) 1):=by
 have h0:(0:ℝ)∈closure (Ioo (0:ℝ) 1):=by
  rw [closure_Ioo zero_ne_one]
  exact ⟨le_rfl,zero_le_one⟩
 have h1:(1:ℝ)∈closure (Ioo (0:ℝ) 1):=by
  rw [closure_Ioo zero_ne_one]
  exact ⟨zero_le_one,le_rfl⟩
 have hm0:=hm.monotoneOn.insert_of_continuousWithinAt
  (mem_closure_iff_clusterPt.mp h0) hq.continuousAt.continuousWithinAt
 have hm1:=hm0.insert_of_continuousWithinAt
  (mem_closure_iff_clusterPt.mp ((closure_mono (subset_insert 0 _)) h1))
  hq.continuousAt.continuousWithinAt
 have hs:insert (1:ℝ) (insert 0 (Ioo (0:ℝ) 1))=Icc 0 1:=by
  ext x
  simp only [mem_insert_iff,mem_Ioo,mem_Icc]
  constructor
  ·rintro (rfl | rfl | hx)
   ·exact ⟨zero_le_one,le_rfl⟩
   ·exact ⟨le_rfl,zero_le_one⟩
   ·exact ⟨hx.1.le,hx.2.le⟩
  ·intro hx
   by_cases h0x:x=0
   ·exact Or.inr (Or.inl h0x)
   by_cases h1x:x=1
   ·exact Or.inl h1x
   exact Or.inr (Or.inr ⟨lt_of_le_of_ne hx.1 (Ne.symm h0x),lt_of_le_of_ne hx.2 h1x⟩)
 rw [hs] at hm1
 intro x hx y hy hxy
 obtain ⟨a,hxa,hay⟩:=exists_between hxy
 obtain ⟨b,hab,hby⟩:=exists_between hay
 have ha:a∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_lt hx.1 hxa,hay.trans_le hy.2⟩
 have hb:b∈Ioo (0:ℝ) 1:=⟨ha.1.trans hab,hby.trans_le hy.2⟩
 exact (hm1 hx ⟨ha.1.le,ha.2.le⟩ hxa.le).trans_lt
  ((hm ha hb hab).trans_le (hm1 ⟨hb.1.le,hb.2.le⟩ hy hby.le))
lemma ano
  (q:ℝ->ℝ) (hq:Continuous q) (hq0:q 0=0)
  (hinj:InjOn (fun t=>(q t:UnitAddCircle)) (Ico (0:ℝ) 1))
  (jx:(q 1:UnitAddCircle)=(q 0:UnitAddCircle)) (a0:0<q 1) :
  q 1=1:=by
 obtain ⟨k,hk⟩:=(ll 1 (q 1) (q 0)).mp jx
 have hk':q 1=(k:ℝ):=by simpa only [hq0,zero_add,mul_one] using hk
 have aQg:(0:ℤ)<k:=by exact_mod_cast (hk' ▸ a0)
 have hle:(1:ℝ)≤q 1:=by rw [hk'];exact_mod_cast (Int.add_one_le_iff.mpr aQg)
 apply le_antisymm _ hle
 by_contra hn
 have hlt:1<q 1:=lt_of_not_ge hn
 obtain ⟨t,ht,hqt⟩:=intermediate_value_Icc zero_le_one hq.continuousOn
  (show (1:ℝ)∈Icc (q 0) (q 1) by rw [hq0];exact ⟨zero_le_one,hlt.le⟩)
 have ht0:t≠0:=by intro h;rw [h,hq0] at hqt;norm_num at hqt
 have ht1:t≠1:=by intro h;rw [h] at hqt;linarith
 have heq:(q t:UnitAddCircle)=(q 0:UnitAddCircle):=by
  rw [hqt,hq0]
  exact (ll 1 (1:ℝ) 0).mpr ⟨1,by norm_num⟩
 exact ht0 (hinj ⟨ht.1,lt_of_le_of_ne ht.2 ht1⟩ ⟨le_rfl,zero_lt_one⟩ heq)
set_option maxHeartbeats 480000 in
lemma as9
  (q:ℝ->ℝ) (hq:Continuous q) (hq0:q 0=0)
  (hinj:InjOn (fun t=>(q t:UnitAddCircle)) (Ico (0:ℝ) 1))
  (jx:(q 1:UnitAddCircle)=(q 0:UnitAddCircle)) :
  (StrictMonoOn q (Icc (0:ℝ) 1)∧q 1=1) ∨
   (StrictAntiOn q (Icc (0:ℝ) 1)∧q 1 = -1):=by
 have hqi:InjOn q (Ioo (0:ℝ) 1):=by
  intro x hx y hy heq
  exact hinj (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) (congrArg (fun r:ℝ=>(r:UnitAddCircle)) heq)
 rcases hq.continuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one hqi with hm | ha
 ·have hm':=apA q hq hm
  refine Or.inl ⟨hm',ano q hq hq0 hinj jx ?_⟩
  simpa only [hq0] using hm' (left_mem_Icc.mpr zero_le_one)
   (right_mem_Icc.mpr zero_le_one) zero_lt_one
 ·have hn:StrictMonoOn (fun t => -q t) (Ioo (0:ℝ) 1):=by
   intro x hx y hy hxy
   exact neg_lt_neg (ha hx hy hxy)
  have hn':=apA _ hq.neg hn
  have hni:InjOn (fun t=>((-q t:ℝ):UnitAddCircle)) (Ico (0:ℝ) 1):=by
   intro x hx y hy heq
   apply hinj hx hy
   exact neg_injective (by simpa only [AddCircle.coe_neg] using heq)
  have hp:0 < -q 1:=by
   have hh: -q 0 < -q 1:=hn' (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
   simpa only [hq0,neg_zero] using hh
  have kN:=ano (fun t => -q t) hq.neg
   (by simp only [hq0,neg_zero]) hni
   (by simpa only [AddCircle.coe_neg] using congrArg Neg.neg jx) hp
  refine Or.inr ⟨?_,by linarith⟩
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hn' hx hy hxy)
lemma aEa
  (g:ℝ->UnitAddCircle) (hg:Continuous g) (kN:Function.Periodic g 1)
  (hg0:g 0=0) (hinj:InjOn g (Ico (0:ℝ) 1)) :
  ∃ q:ℝ->ℝ,Continuous q∧q 0=0∧(∀ t,(q t:UnitAddCircle)=g t) ∧
   ((StrictMonoOn q (Icc (0:ℝ) 1)∧q 1=1) ∨
    (StrictAntiOn q (Icc (0:ℝ) 1)∧q 1 = -1)):=by
 let:ContractibleSpace (univ:Set ℝ):=convex_univ.contractibleSpace Set.univ_nonempty
 let:LocallyPathConnectedSpace (univ:Set ℝ):=isOpen_univ.locallyPathConnectedSpace
 obtain ⟨q,hq,hq0,hqp⟩:=Fx g hg.continuousOn (mem_univ 0) 0
  (by simpa only [AddCircle.coe_zero] using hg0.symm)
 have Mk: ∀ t,(q t:UnitAddCircle)=g t:=fun t=>hqp t (mem_univ t)
 have hqi:InjOn (fun t=>(q t:UnitAddCircle)) (Ico (0:ℝ) 1):=by
  intro x hx y hy heq
  apply hinj hx hy
  simpa only [Mk] using heq
 refine ⟨q,continuousOn_univ.mp hq,hq0,Mk,?_⟩
 apply as9 q (continuousOn_univ.mp hq) hq0 hqi
 rw [Mk,Mk,kN.eq]
end J
section J
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aAQ
  (q:ℝ->ℝ) (hq:Continuous q) (hm:StrictMonoOn q (Icc (0:ℝ) 1))
  (hq0:q 0=0) (hq1:q 1=1) :
  ∃ e:ℝ ≃o ℝ,e 0=0∧e 1=1∧EqOn e q (Icc (0:ℝ) 1):=by
 classical
 let f:ℝ->ℝ:=fun x=> if x<0 then x else if 1<x then x else q x
 have hfx {x:ℝ} (hx:x∈Icc (0:ℝ) 1):f x=q x:=by
  simp only [f,if_neg (not_lt.mpr hx.1),if_neg (not_lt.mpr hx.2)]
 have hb {x:ℝ} (hx:x∈Icc (0:ℝ) 1):0≤q x∧q x≤1:=by
  have h0:=hm.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1
  have h1:=hm.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2
  simpa only [hq0,hq1] using And.intro h0 h1
 have hf:StrictMono f:=by
  intro x y hxy
  by_cases hx:x<0
  ·by_cases hy:y<0
   ·simpa only [f,if_pos hx,if_pos hy] using hxy
   ·by_cases hy1:1<y
    ·simpa only [f,if_pos hx,if_neg hy,if_pos hy1] using hxy
    ·rw [show f x=x by simp only [f,if_pos hx],hfx ⟨le_of_not_gt hy,le_of_not_gt hy1⟩]
     exact hx.trans_le (hb ⟨le_of_not_gt hy,le_of_not_gt hy1⟩).1
  ·by_cases hx1:1<x
   ·have hy: ¬ y<0:=by linarith
    have hy1:1<y:=hx1.trans hxy
    simpa only [f,if_neg hx,if_pos hx1,if_neg hy,if_pos hy1] using hxy
   ·have hxI:x∈Icc (0:ℝ) 1:=⟨le_of_not_gt hx,le_of_not_gt hx1⟩
    have hy: ¬ y<0:=by linarith [hxI.1]
    by_cases hy1:1<y
    ·rw [hfx hxI,show f y=y by simp only [f,if_neg hy,if_pos hy1]]
     exact (hb hxI).2.trans_lt hy1
    ·have hyI:y∈Icc (0:ℝ) 1:=⟨le_of_not_gt hy,le_of_not_gt hy1⟩
     rw [hfx hxI,hfx hyI]
     exact hm hxI hyI hxy
 have hs:Surjective f:=by
  intro y
  by_cases hy:y<0
  ·exact ⟨y,by simp only [f,if_pos hy]⟩
  ·by_cases hy1:1<y
   ·exact ⟨y,by simp only [f,if_neg hy,if_pos hy1]⟩
   ·obtain ⟨x,hx,hqx⟩:=intermediate_value_Icc zero_le_one hq.continuousOn
     (show y∈Icc (q 0) (q 1) by rw [hq0,hq1];exact ⟨le_of_not_gt hy,le_of_not_gt hy1⟩)
    exact ⟨x,(hfx hx).trans hqx⟩
 let e:=hf.orderIsoOfSurjective f hs
 refine ⟨e,?_,?_,?_⟩
 ·change f 0=0
  rw [hfx (left_mem_Icc.mpr zero_le_one),hq0]
 ·change f 1=1
  rw [hfx (right_mem_Icc.mpr zero_le_one),hq1]
 ·exact fun x hx=>hfx hx
end J
section J
open al
lemma XE {z w:ℂ} (hz: ‖z‖ = 1) (hw: ‖w‖ = 1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 ∀ (h:bS z=bS w),z=w:=by
 intro bS h
 apply Complex.ext_norm_arg
 ·exact hz.trans hw.symm
 ·apply Complex.arg_coe_angle_eq_iff.mp
  exact (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective h
lemma a6I {z w:ℂ} (hz:z≠0) (hw:w≠0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 bS (z/w)=bS z - bS w:=by
 intro bS
 let e:Real.Angle ≃+ UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero
 change e (Complex.arg (z/w):Real.Angle)=e (Complex.arg z) - e (Complex.arg w)
 rw [Complex.arg_div_coe_angle hz hw,e.map_sub]
lemma aD9 (z:ℝ->ℂ) (hz:Continuous z) (bu: ∀ t,‖z t‖ = 1) (kN:Function.Periodic z 1) (hinj:InjOn z (Ico (0:ℝ) 1)) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 ∃ q:ℝ->ℝ,Continuous q∧q 0=0 ∧
   (∀ t,(q t:UnitAddCircle)=bS (z t/z 0)) ∧
   ((StrictMonoOn q (Icc (0:ℝ) 1)∧q 1=1) ∨
    (StrictAntiOn q (Icc (0:ℝ) 1)∧q 1 = -1)):=by
 intro bS
 have hne (t:ℝ):z t≠0:=by
  intro h
  have hn:=bu t
  rw [h,norm_zero] at hn
  norm_num at hn
 let g:ℝ->UnitAddCircle:=fun t=>bS (z t) - bS (z 0)
 have hc:Continuous (fun t:ℝ=>bS (z t)):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (tX (hne t)).comp hz.continuousAt
 have dZ:Continuous g:=hc.sub continuous_const
 have aPz:Function.Periodic g 1:=fun t=>by dsimp only [g];rw [kN t]
 have hgi:InjOn g (Ico (0:ℝ) 1):=by
  intro x hx y hy heq
  exact hinj hx hy (XE (bu x) (bu y)
   (by simpa only [g,sub_left_inj] using heq))
 obtain ⟨q,hq,hq0,hqp,s7⟩:=aEa g dZ aPz
  (sub_self _) hgi
 refine ⟨q,hq,hq0,?_,s7⟩
 intro t
 exact (hqp t).trans (a6I (hne t) (hne 0)).symm
end J
lemma a8j {α:Type} {f:ℝ->α}
  (hp:Function.Periodic f 1) (hi:InjOn f (Ico (0:ℝ) 1))
  {x y:ℝ} (he:f x=f y) (hd: |x - y| < 1):x=y:=by
 have hx:f (Int.fract x)=f x:=by
  simpa only [Int.fract,mul_one] using hp.sub_int_mul_eq (x:=x) ⌊x⌋
 have hy:f (Int.fract y)=f y:=by
  simpa only [Int.fract,mul_one] using hp.sub_int_mul_eq (x:=y) ⌊y⌋
 have hh:=hi ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩
  ⟨Int.fract_nonneg y,Int.fract_lt_one y⟩ (hx.trans (he.trans hy.symm))
 have hk:((⌊x⌋ - ⌊y⌋: ℤ):ℝ)=x - y:=by
  simp only [Int.fract,Int.cast_sub] at hh ⊢
  linarith
 have hb:=abs_lt.mp hd
 have bkl:(-1:ℤ) < ⌊x⌋ - ⌊y⌋:=by exact_mod_cast (show (-1:ℝ)<((⌊x⌋ - ⌊y⌋: ℤ):ℝ) by rw [hk];exact hb.1)
 have bkk: ⌊x⌋ - ⌊y⌋ < (1:ℤ):=by exact_mod_cast (show ((⌊x⌋ - ⌊y⌋: ℤ):ℝ)<(1:ℝ) by rw [hk];exact hb.2)
 have hk0: ⌊x⌋ - ⌊y⌋ = 0:=by omega
 rw [hk0,Int.cast_zero] at hk
 linarith
lemma a8l {α:Type} {f:ℝ->α}
  (hp:Function.Periodic f 1) (hi:InjOn f (Ico (0:ℝ) 1)) (a:ℝ) :
  InjOn (fun t=>f (a+t)) (Ico (0:ℝ) 1):=by
 intro x hx y hy he
 have hh:=a8j hp hi he (show |(a+x) - (a+y)| < 1 by
  apply abs_lt.mpr
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
 linarith
lemma XX {α:Type} {f:ℝ->α}
  (hp:Function.Periodic f 1) (a:ℝ) :
  Function.Periodic (fun t=>f (a+t)) 1:=by
 intro t
 simpa only [← add_assoc] using hp (a+t)
lemma a8k {α:Type} {f:ℝ->α}
  (hp:Function.Periodic f 1):Function.Periodic (fun t=>f (1 - t)) 1:=by
 intro t
 change f (1 - (t+1))=f (1 - t)
 rw [show 1 - (t+1)=(1 - t) - 1 by ring]
 exact hp.sub_eq (1 - t)
lemma ayt {f:ℝ->ℂ} (hp:Function.Periodic f 1) :
  Function.Periodic (deriv f) 1:=by
 intro t
 rw [← deriv_comp_add_const]
 exact congrArg (fun g:ℝ->ℂ=>deriv g t) (funext hp)
lemma a9M (P Q:ℂ->ℝ) {γ:ℝ->ℂ} (hp:Function.Periodic γ 1) (a:ℝ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 d3 P Q (fun t=>γ (a+t))=d3 P Q γ:=by
 intro d3
 let f:ℝ->ℝ:=fun t=>P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 have hfp:Function.Periodic f 1:=by
  intro t
  simp only [f,hp t,ayt hp t]
 have hd (t:ℝ):deriv (fun s=>γ (a+s)) t=deriv γ (a+t):=by
  exact deriv_comp_const_add γ a t
 change (∫ t in (0:ℝ)..1,_) = ∫ t in (0:ℝ)..1,f t
 simp_rw [hd]
 change (∫ t in (0:ℝ)..1,f (a+t))=_
 rw [intervalIntegral.integral_comp_add_left]
 simpa only [add_zero,zero_add] using hfp.intervalIntegral_add_eq a 0
lemma a9L (P Q:ℂ->ℝ) {γ:ℝ->ℂ} (hγ:Differentiable ℝ γ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 d3 P Q (fun t=>γ (1 - t)) = -d3 P Q γ:=by
 intro d3
 have hd (t:ℝ):deriv (fun s=>γ (1 - s)) t = -deriv γ (1 - t):=by
  simpa only [Function.comp_def,neg_one_smul] using
   ((hγ (1 - t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_sub 1)).deriv
 unfold d3
 simp_rw [hd,Complex.neg_re,Complex.neg_im,mul_neg,← neg_add]
 rw [intervalIntegral.integral_neg]
 change -(∫ t in (0:ℝ)..1,(fun s=>P (γ s)*(deriv γ s).re +
  Q (γ s)*(deriv γ s).im) (1 - t))=_
 exact congrArg Neg.neg (by
  simpa only [sub_self,sub_zero] using
   intervalIntegral.integral_comp_sub_left
    (fun s:ℝ=>P (γ s)*(deriv γ s).re+Q (γ s)*(deriv γ s).im)
    (a:=0) (b:=1) (1:ℝ))
lemma abd (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) {γ:ℝ->ℂ} (hp:Function.Periodic γ 1) (a:ℝ) :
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
 fl φ u (fun t=>γ (a+t))=fl φ u γ:=by
 intro gu iH k0 bL d3 fl
 exact a9M _ _ hp a
lemma at4 (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) {γ:ℝ->ℂ} (hγ:Differentiable ℝ γ) :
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
 fl φ u (fun t=>γ (1 - t)) = -fl φ u γ:=by
 intro gu iH k0 bL d3 fl
 exact a9L _ _ hγ
section J
open al
open scoped Classical
lemma acg (a:ℝ) (reverse:Bool) :
 let lX (a:ℝ) (reverse:Bool) (t:ℝ):ℝ:=
  if reverse then a+(1 - t) else a+t
 ContDiff ℝ (⊤: ℕ∞) (lX a reverse):=by
 intro lX
 cases reverse
 ·exact contDiff_const.add contDiff_id
 ·exact contDiff_const.add (contDiff_const.sub contDiff_id)
lemma amg {α:Type} {γ:ℝ->α} (hp:Function.Periodic γ 1) (a:ℝ) (reverse:Bool) :
 let lX (a:ℝ) (reverse:Bool) (t:ℝ):ℝ:=
  if reverse then a+(1 - t) else a+t
 Function.Periodic (γ∘lX a reverse) 1:=by
 intro lX
 cases reverse
 ·exact XX hp a
 ·exact a8k (XX hp a)
set_option maxHeartbeats 480000 in
lemma aqN (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) {γ:ℝ->ℂ} (hγ:Differentiable ℝ γ) (hp:Function.Periodic γ 1) (a:ℝ) (reverse:Bool) :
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
 let lX (a:ℝ) (reverse:Bool) (t:ℝ):ℝ:=
  if reverse then a+(1 - t) else a+t
 |fl φ u (γ∘lX a reverse)| = |fl φ u γ|:=by
 intro gu iH k0 bL d3 fl lX
 have abd: ∀ (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) {γ:ℝ->ℂ} (hp:Function.Periodic γ 1) (a:ℝ),fl φ u (fun t=>γ (a+t))=fl φ u γ:=@abd
 have at4: ∀ (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) {γ:ℝ->ℂ} (hγ:Differentiable ℝ γ),fl φ u (fun t=>γ (1 - t)) = -fl φ u γ:=@at4
 cases reverse
 ·exact congrArg abs (abd φ u hp a)
 ·change |fl φ u (fun t=>(fun s=>γ (a+s)) (1 - t))| = _
  have hd:Differentiable ℝ (fun s:ℝ=>γ (a+s)):=by
   apply hγ.comp
   exact (contDiff_const.add contDiff_id:ContDiff ℝ (⊤: ℕ∞) (fun s:ℝ=>a+s)).differentiable (by simp)
  rw [at4 φ u hd,abs_neg,abd φ u hp a]
end J
end OMA.S_arxiv_2603_15098
end Work

namespace OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1
open Set Function MeasureTheory OMA.S_arxiv_2603_15098
open scoped ENNReal NNReal
open Metric
set_option maxHeartbeats 480000 in
def H1 : Prop :=
  let w : Sphere := OnePoint.infty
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
  ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C → ∀ U : Set C, IsOpen U → IsConnected U →
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ γ : Path x y, Injective γ ∧ range γ ⊆ U
theorem main : H1 → H2 → OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1.H1 := by
  intro h a
  exact h a
end OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1
