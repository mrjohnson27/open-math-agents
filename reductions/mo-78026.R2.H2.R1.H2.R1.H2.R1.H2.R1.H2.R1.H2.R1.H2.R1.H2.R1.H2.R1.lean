import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance Xge:NormedAddCommGroup TF:=inferInstance
local instance Xgf:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgc: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgd: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xgg (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xgh (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsP (i:A.centers) (j:B.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t
                  (JP.pI x)=
                A.zbw i (B.zaL B.zap j
                  (fun y=>zaU (zb5 P ε
                    (B.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,Q,hQ,hvalue⟩:=
    A.ZsO B i j P hP hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,L,hL,hLe⟩:=
    A.ZsQ B i j hK hKe
  refine ⟨U₁ ∩ U₂,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zup L Q,
    zAf hL hQ,?_⟩
  intro F hF x hx hw ε t
  have hq:=hvalue F hF x hx.1 hw ε t
  have hr:=A.ZsW B i j
    (fun y=>zb5 P ε (B.zaj j F) t
      (JP.pI y)) (hU₁e hx.1)
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
  calc
    _=L x (zb5 Q ε (A.zaj i F) t
        (JP.pI x)):=
      zAe L Q ε (A.zaj i F) t x
    _=L x (zb5 P ε (B.zaj j F) t
        (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (L x) hq
    _=A.zDF B i j x
        (zb5 P ε (B.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (fun C:zae.Tensor→L[ℝ] zae.Tensor=>C
        (zb5 P ε (B.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x)))) (hLe hx.2)
    _=_:=hr.symm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance Xf8:NormedAddCommGroup TF:=inferInstance
local instance Xf9:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xf6: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xf7: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xga (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xgb (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsV (i:A.centers) (j:B.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ):
    ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε t:ℝ,
          zb5 P' ε (A.zaj i F) t (JP.pI x)=
            A.zbw i (B.zaL B.zap j
              (fun y=>zaU (zb5 P ε
                (B.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U,hU,hKU,hUe,Q,hQ,hread⟩:=A.ZsP B i j P hP
    (A.zKa B i j) (A.zUT B i j)
  obtain ⟨χ,hχ,_,_,hχU,hχone⟩:=
    zax.zky (A.zKa B i j) hU hKU
  let L:Base→ zae.Tensor→L[ℝ] zae.Tensor:=
    fun x=>χ x • ContinuousLinearMap.id ℝ zae.Tensor
  have hL:ContDiff ℝ ∞ L:=hχ.smul contDiff_const
  refine ⟨zup L Q,zAf hL hQ,?_⟩
  intro F hF x hx ε t
  have hxt:x∈ (chart (i:M)).target:=by
    by_contra hn
    exact hx (by simp only [zbk,indicator_of_notMem hn])
  have hw:A.weight i ((chart (i:M)).symm x)≠ 0:=by
    simpa only [zbk,indicator_of_mem hxt] using hx
  have hvalue:=zAe L Q ε (A.zaj i F) t x
  rw [hvalue]
  change χ x • zb5 Q ε (A.zaj i F) t
    (JP.pI x)=_
  by_cases hz:B.outer j ((chart (i:M)).symm x)=0
  · have hzero:=A.ZsX B i j
      (fun y=>zaU (zb5 P ε (B.zaj j F) t
        (JP.pI y))) hxt hz
    by_cases hxU:x∈ U
    · rw [hread F hF x hxU hw ε t,hzero,smul_zero]
    · have hχx:χ x=0:=
        image_eq_zero_of_notMem_tsupport (fun h=>hxU (hχU h))
      rw [hχx,zero_smul,hzero]
  · have hxK:x∈ A.zJ9 B i j:=by
      refine ⟨(chart (i:M)).symm x,⟨subset_tsupport _ hw,subset_tsupport _ hz⟩,?_⟩
      exact (chart (i:M)).right_inv hxt
    rw [hχone x hxK,one_smul,hread F hF x (hKU hxK) hw ε t]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance Xf2:NormedAddCommGroup TF:=inferInstance
local instance Xf3:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xf0: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xf1: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xf4 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xf5 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsL {n:B.centers→ ℕ}
    (P: ∀ j:B.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (JP.pI x)=
            A.zbw i (B.zen P ε F) x:=by
  classical
  choose Q hQ hvalue using fun j:B.centers=>
    A.ZsV B i j (P j) (hP j)
  refine ⟨zGS Q,ZgH hQ,?_⟩
  intro F hF x hx ε
  have hrestore:B.zen P ε F=
      ∑ j:B.centers,B.zaL B.zap j
        (fun y=>zaU (zb5 (P j) ε (B.zaj j F) 0
          (JP.pI y))):=by
    funext p
    simp only [zen,zba,Finset.sum_apply]
  rw [ZgI,hrestore,A.zPD]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hvalue j F hF x hx ε 0
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base Expression pI)
open JP.Perturbation
local instance Xwt:NormedAddCommGroup TF:=inferInstance
local instance Xwu:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xwr: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xws: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xwv (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xww (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsM {n:B.centers→ ℕ}
    (P: ∀ j:B.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ):
    ∃ Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression,
      (∀ i k r,(Q i k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→ ∀ ε:ℝ,
        A.zcK Q ε F=B.zcK P ε F:=by
  classical
  choose R hR hrep using fun i:A.centers=>A.ZsL B P hP i
  let L:A.centers→ Base→ zae.Tensor→L[ℝ] zae.Tensor:=
    fun i x=>(A.zbk i x)^2 • ContinuousLinearMap.id ℝ zae.Tensor
  have hL (i:A.centers):ContDiff ℝ ∞ (L i):=(A.zjk i).pow 2 |>.smul contDiff_const
  let Q:=fun i=>zup (L i) (R i)
  refine ⟨Q,fun i=>zAf (hL i) (hR i),?_⟩
  intro F hF ε
  have hvalue:A.zen Q ε F=B.zen P ε F:=by
    have heq:(fun i=>zb5 (Q i) ε (A.zaj i F) 0)=
        (fun i x=>(A.zaY i x)^2 • A.zaw i (B.zen P ε F) x):=by
      funext i x
      let y:=pI.symm x
      have hxy:pI y=x:=pI.apply_symm_apply x
      rw [← hxy,zAe]
      change (A.zbk i y)^2 • zb5 (R i) ε (A.zaj i F) 0
          (pI y)=
        (A.zaY i (pI y))^2 •
          A.zaw i (B.zen P ε F) (pI y)
      simp only [zaY,zaw,Function.comp_apply,pI.symm_apply_apply]
      by_cases hy:A.zbk i y=0
      · simp only [hy,zero_pow (by decide:2≠ 0),zero_smul]
      · rw [hrep i F hF y hy ε]
    change A.zba _=B.zen P ε F
    rw [heq,A.ZUA _ (B.zRp P ε F)]
  exact congrArg (fun T=>zaA F+T) hvalue
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zgC WE
local instance Xnc:NormedAddCommGroup TF:=inferInstance
local instance Xnd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xna: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xnb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xne (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xnf (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZKi (data:zaI g F)
    (B:SmoothingAtlas M) {n:B.centers→ ℕ}
    (Pol: ∀ i:B.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (R N:ℕ) (σmax:ℝ) (hσmax:0 < σmax):
    ∃ (b u η L C:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧b < σmax∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧(∀ m,0≤ P m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      B.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,B.za1 2 m (z^b) (P m) G)∧
      B.TW 1 R (C*z^N) (B.zcK Pol z G-g.inner):=by
  obtain ⟨Q,hQ,hrep⟩:=data.A.ZsM B Pol hPol
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbσ,hu,hη,hη1,hL,hC,hP,hfamily⟩:=
    data.zFL Q hQ hF hmetric R N σmax hσmax
  obtain ⟨Dv,hDv,hv⟩:=data.A.zti (V:=Space) B 3
  obtain ⟨Dt,hDt,ht⟩:=data.A.zx2 B R
  choose Ds hDs hs using fun m:ℕ=>data.A.ZfB (V:=Space) B 2 m
  refine ⟨b,u,η,Dv*L,Dt*C,(fun m=>Ds m*P m),hb,hb16,hbσ,hu,hη,hη1,
    mul_nonneg hDv hL,mul_nonneg hDt hC,fun m=>mul_nonneg (hDs m) (hP m),?_⟩
  intro z hz hzη
  obtain ⟨G,hG,hclose,hshift,herror⟩:=hfamily z hz hzη
  have hz1:=hzη.le.trans hη1
  have hbz:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hbz1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have herr:data.A.TW 1 R (C*z^N)
      (B.zcK Pol z G-g.inner):=by
    rw [← hrep G hG z]
    exact herror
  refine ⟨G,hG,?_,?_,?_⟩
  · have hh:=hv (G-F) 1 (L*z^u) zero_lt_one le_rfl
      (mul_nonneg hL (Real.rpow_nonneg hz.le _)) (hG.sub hF) hclose
    simpa only [mul_assoc] using hh
  · intro m
    exact hs m G (z^b) (P m) hbz hbz1 (hP m) hG (hshift m)
  · have hh:=ht _ 1 (C*z^N) zero_lt_one le_rfl
      (mul_nonneg hC (pow_nonneg hz.le _))
      ((B.zrk hPol hG z).sub_section g.contMDiff) herr
    simpa only [mul_assoc] using hh
end zaI
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open SM RM zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBa (data:zaI g F) (B:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (i:B.centers) {c:ℝ} (hc:0 < c):
    ∃ ρ c₀:ℝ,0 < ρ∧0 < c₀∧
      ∀ (G V:M→ Space),ContMDiff pM sM ∞ G→
        ContMDiff pM sM ∞ V→
      (∀ p,Function.Injective (mfderiv pM sM V p))→
      ∀ b:ℝ,0≤ b→ b < ρ→ B.WB 1 2 b (G-F)→
      (∀ p∈ tsupport (B.weight i),
        c < ‖zak (sC ∘ B.zab i V)
          (pI (chart (i:M) p))‖)→
      (∀ p ∉ tsupport (B.weight i),V=ᶠ[𝓝 p] G)→
      ∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
        c₀ < ‖zak (sC ∘ data.A.zab j V) x‖ :=by
  classical
  obtain ⟨ρ,ce,hρ,hce,hextbound⟩:=data.Zig hF
  let K (j:data.A.centers):=tsupport (data.A.weight j) ∩ tsupport (B.weight i)
  have hK (j:data.A.centers):IsCompact (K j):=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
  have hKs (j:data.A.centers):K j ⊆ (ccV (i:M)).source:=by
    intro p hp
    simpa only [zcD,chart_source] using B.weight_support i hp.2
  have hKt (j:data.A.centers):K j ⊆ (ccV (j:M)).source:=by
    intro p hp
    simpa only [zcD,chart_source] using data.A.weight_support j hp.1
  choose C hC hcompare using fun j=>zSX (hK j)
    (j:M) (i:M) (hKs j) (hKt j)
  let C₀:=1+∑ j,C j
  have hsum:0≤ ∑ j,C j:=Finset.sum_nonneg (fun j _=>(hC j).le)
  have hC₀:0 < C₀:=by
    change 0 < 1+∑ j,C j
    linarith
  have hCC (j:data.A.centers):C j≤ C₀:=by
    have hh:=Finset.single_le_sum (fun k _=>(hC k).le) (Finset.mem_univ j)
    change C j≤ 1+∑ j,C j
    linarith
  obtain ⟨D,hD,hchange⟩:=B.zti (V:=Space) data.A 2
  have hDp:0 < D+1:=by positivity
  refine ⟨ρ/(D+1),min ce (c/C₀),div_pos hρ hDp,lt_min hce (div_pos hc hC₀),?_⟩
  intro G V hG hV hI b hb hbρ hclose hlocal hexterior j x hx
  have hDb:D*b < ρ:=by
    have hh:=(lt_div_iff₀ hDp).mp hbρ
    nlinarith
  have hcloseA:=hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hx
  have hpoint (k:M):
      ccV (k:M) p=pI (chart (k:M) p):=by
    rw [zuL]
    rfl
  by_cases hpi:p∈ tsupport (B.weight i)
  · have hxi:ccV (j:M) p∈ zeA (j:M):=by
      rw [← zjr]
      exact (ccV (j:M)).map_source (by
        simpa only [zcD,chart_source] using data.A.weight_support j hp)
    have hcmp:=hcompare j V hV p ⟨hp,hpi⟩
      (ztL hV hI (j:M) hxi)
    have hei:=(zg8
      (B.zki V i (houter i) hpi)).eq_of_nhds
    have hej:=(zg8
      (data.A.zki V j (data.outer_locally_one j) hp)).eq_of_nhds
    rw [hpoint i,hpoint j,← hei,← hej] at hcmp
    have hnorm:=(hlocal p hpi).trans_le (hcmp.trans
      (mul_le_mul_of_nonneg_right (hCC j) (norm_nonneg _)))
    exact (min_le_right _ _).trans_lt ((div_lt_iff₀ hC₀).mpr (by
      simpa only [mul_comm] using hnorm))
  · have he:=data.A.zxk (hexterior p hpi) j hp
      (data.outer_locally_one j)
    rw [(zg8 he).eq_of_nhds]
    exact (min_le_left _ _).trans_lt (hextbound G hG (D*b) (mul_nonneg hD hb) hDb hcloseA j _
      ⟨chart (j:M) p,⟨p,hp,rfl⟩,rfl⟩)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance Xno:NormedAddCommGroup TF:=inferInstance
local instance Xnp:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xnm: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xnn: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xnq (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xnr (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zgC
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBc (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    :
    ∃ c cB V₀:ℝ,0 < c∧0 < cB∧0≤ V₀∧ ∀ R N:ℕ,
    ∃ lp:ℕ,∃ (b u η L C Cv Dp:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧0≤ Cv∧0≤ Dp∧
      b < 1/(1+(lp:ℝ))∧(∀ m,0≤ P m)∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ G V:M→ Space,
        ContMDiff pM sM ∞ G∧ContMDiff pM sM ∞ V∧
        A₀.WB 1 3 (L*z^u) (G-F)∧
        (∀ m,A₀.za1 2 m (z^b) (P m) G)∧
        A₀.WB z R Cv V∧
        A₀.WB 1 0 V₀ V∧
        A₀.za1 2 R z (Cv/z^2) V∧
        A₀.TW 1 R (C*z^N)
          (zaA V-(g.inner+A₀.zaL A₀.zap i
            (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))))∧
        (∀ p,Function.Injective (mfderiv pM sM V p))∧
        (∀ p,∃ v w:SM.Base,
          RM.zaf (zaG V p) v w (zbd p)≠ 0)∧
        (∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
          cB < ‖RM.zak (sC ∘ data.A.zab j V) x‖)∧
        (∀ p∈ (S:Set JP.Base) ∩ e.target,
          let H:=SV.Loop.zeC (A₀.zay i V ∘ e.symm) p
          NF.gramDet (H 0) (H 1)≠ 0∧
            c < ‖RM.zaQ (H 0) (H 1) (H 2)‖)∧
        (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        (∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G)∧
        ∃ hGs:ContMDiff pM sM ∞ G,
        ∃ hGO:MapsTo (lowJet (A₀.zaj i G ∘ e.symm)) S O,
          ∀ p∈ (S:Set JP.Base) ∩ e.target,
            let geom:=l.geometry (A₀.zaj i G ∘ e.symm)
              ((A₀.za3 i hGs).comp hi) hGO
            let t:Period:=((ℓ p/z:ℝ):Period)
            ‖SV.Loop.zdO
                (A₀.zay i V ∘ e.symm) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp:=by
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩:=A₀.ZaE i hF hi
    S.isOpen hSc hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩:=l.zH0 (S:=S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨Dt,hDt,htransport⟩:=A₀.Zcx i e he hi hcover
  have hcLocal:0 < c/Dt:=div_pos hc hDt
  obtain ⟨ρg,hρg,hgeometry⟩:=data.ZBf A₀ houter hF i
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩:=data.ZBa A₀ houter hF i hcLocal
  obtain ⟨V₀,hV₀,hF₀⟩:=A₀.zp7 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩:=A₀.ZgT i e he hi hχ hχc hχs
    l ha hamp S hTS hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩:=hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩:=l.zQe (S:=S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss:=max (max lm ln) lp
  have hcap:0 < 1/(1+(loss:ℝ)):=by positivity
  have hPol':=zKk hχ (zHk hPol he hi)
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩:=
    data.ZKi A₀ (A₀.zhy i
      (zlS χ (zk4 Pol e e.symm)))
      (A₀.zuQ i hPol') hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss:ℝ))) hcap
  have hblm:b < 1/(1+(lm:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_left lm ln).trans (Nat.le_max_left _ _)) 1))
  have hbln:b < 1/(1+(ln:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_right lm ln).trans (Nat.le_max_left _ _)) 1))
  have hblp:b < 1/(1+(lp:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right (max lm ln) lp) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩:=zbr.zdK L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩:=zbr.zdK L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩:=A₀.ZaD i hi S.isOpen hSc P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩:=hconstruct (R+2) (B ((R+2)+(2*(N+(R+2)+1)+1))) (hB _)
  obtain ⟨Dn,_,hnormal⟩:=hnb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨Dp,hDp,hprofile⟩:=hpb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨ηn,hηn,_,hnsmall⟩:=zqG hb hbln hε Dn
  obtain ⟨ηs,hηs,_,hslowzero⟩:=zbr.zdK L u (1/2) hu (by norm_num)
  obtain ⟨ηv,hηv,_,hinczero⟩:=zqG hb hblm (by norm_num:(0:ℝ) < 1/2) Dmap
  let ηold:=min η (min η₀ (min ηn (min ηg ηB)))
  have hηold:0 < ηold:=lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB)))
  refine ⟨lp,b,u,min ηold (min ηs ηv),L,C+D,P 0+P R+Dmap,Dp,P,hb,hb16,hu,
    lt_min hηold (lt_min hηs hηv),
    (min_le_left _ _).trans ((min_le_left _ _).trans hη1),hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hDp,hblp,hP,?_⟩
  intro z hz hznew
  have hzη:z < ηold:=hznew.trans_le (min_le_left _ _)
  have hzs0:z < ηs:=hznew.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv0:z < ηv:=hznew.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzη':z < η:=hzη.trans_le (min_le_left _ _)
  have hz1:z≤ 1:=hzη'.le.trans hη1
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have hzs:z≤ z^b:=by
    have hb1:b≤ 1:=by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩:=hmean z hz hzη'
  have hGQ:MapsTo (lowJet (A₀.zaj i G ∘ e.symm)) S Q':=
    hnear G hG (fun j=>((hclose j).zaH (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv: ∀ p∈ S,p ∉ K→ ∀ t,
      l.velocity (lowJet (A₀.zaj i G ∘ e.symm) p,t)=
        SV.normal (lowJet (A₀.zaj i G ∘ e.symm) p):=by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [zqq] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩:=hprimitive G hG hGQ K hK hKS hKA hone hGv
  let V:=A₀.zir i G e χ U ℓ (N+(R+2)+1) z
  have hjet:=(hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved:A₀.TW z (R+2) (C*z^(N+(R+2)))
      (A₀.zcK (A₀.zhy i
        (zlS χ (zk4 Pol e e.symm))) z G-g.inner):=
    fun j=>(hmean j).zdg hz.le hz1
  have herr:=(herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot:0≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm:=by positivity
  have hfinal:=A₀.zBR hz hz1 htot herr
  have hincrement:=(herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc:Dmap*z/(z^b)^lm≤ Dmap:=by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (zGG hz hz1 hb hblm) hDmap
  have hGweighted:=A₀.zHN hz.le hzs hs1 (hmap R)
  have hincweighted:A₀.WB z R Dmap (V-G):=
    fun j=>((hincrement j).zaH (by omega)).mono_const hsmallinc
  have hVweighted:=A₀.zhE hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd:G+(V-G)=V:=by abel
  change A₀.WB z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted':A₀.WB z R (P 0+P R+Dmap) V:=
    fun j=>(hVweighted j).mono_const (by linarith [hP 0])
  have hshift:=A₀.zym (q:=2) (m:=R) hz hz1
    (show 0≤ Dmap*z/(z^b)^lm by positivity)
    (show A₀.WB z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift':A₀.za1 2 R z (Dmap/z^2) (V-G):=by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap:=A₀.zxK hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change A₀.za1 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap':A₀.za1 2 R z ((P 0+P R+Dmap)/z^2) V:=by
    intro j k hk x
    exact (hvmap j k hk x).trans (zFY hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall: ∀ p∈ (S:Set JP.Base) ∩ e.target,
      let H:=SV.Loop.zeC (A₀.zay i V ∘ e.symm) p
      NF.gramDet (H 0) (H 1)≠ 0∧c < ‖RM.zaQ (H 0) (H 1) (H 2)‖ :=by
    intro p hp
    have heq:=A₀.ZbZ i G e hi hχs U hK hKA hzero hone ℓ
      (N+(R+2)+1) z hp.2
    change NF.gramDet _ _≠ 0∧c < ‖_‖
    rw [show SV.Loop.zeC (A₀.zay i V ∘ e.symm) p=
      SV.Loop.zeC
        (zbp (A₀.zay i G ∘ e.symm) U ℓ (N+(R+2)+1) z) p from heq]
    have hh:=hnormal (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi)
      hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      U hUs hrep hinit p hp.1
    have heuc:(fun q=>zaE.toEuclidean ((A₀.zaj i G ∘ e.symm) q))=
      A₀.zay i G ∘ e.symm:=by
      funext q
      exact sC.symm_apply_apply _
    rw [heuc] at hh
    exact hh
  have hext: ∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact A₀.ZbV i G e hi hχs U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hextK: ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact A₀.ZbW i G e hi hχs U hK hzero ℓ
      (N+(R+2)+1) z hp
  have hlocal: ∀ p∈ tsupport (A₀.weight i),
      Function.Injective (fderiv ℝ (sC ∘ A₀.zab i V)
        (pI (chart (i:M) p)))∧
      c/Dt < ‖RM.zak (sC ∘ A₀.zab i V)
        (pI (chart (i:M) p))‖ :=by
    intro p hp
    have hx:chart (i:M) p∈ (A₀.zan i:Set JP.Base):=⟨p,hp,rfl⟩
    exact htransport V (hVs z) _ hx c hc
      (hnall _ ⟨hTS (hcover hx),e.map_source (hcover hx)⟩)
  have hglobal:=hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j=>(hclose j).zaH (by omega))
    (fun p hp=>⟨(hlocal p hp).1,norm_pos_iff.mp (hcLocal.trans (hlocal p hp).2)⟩) hext
  have hBglobal:=hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j=>(hclose j).zaH (by omega)) (fun p hp=>(hlocal p hp).2) hext
  have hFzero:A₀.WB 1 0 V₀ F:=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0:A₀.WB 1 0 (1/2) (G-F):=fun j=>
    ((hclose j).zaH (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0:A₀.WB 1 0 (1/2) (V-G):=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    have hh:=hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0:=A₀.zhE hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1:=A₀.zhE (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero:A₀.WB 1 0 (V₀+1) V:=by
    change A₀.WB 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
    have hsumid:F+(G-F)+(V-G)=V:=by abel
    rw [hsumid] at hsum1
    convert hsum1 using 1; ring
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hVzero,hvmap',?_,hglobal.1,hglobal.2,hBglobal,hnall,hext,hextK,?_⟩
  · intro j
    apply ((hfinal j).zaH (by omega)).mono_const
    have hlead:C*z^(N+(R+2))/z^(R+2)=C*z^N:=by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail:=mul_le_mul_of_nonneg_left
      (zFZ (N:=N) (R:=R+2) hz hz1 hb hblm) hD
    have heq:D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)=D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)):=by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2))≤ C*z^N+D*z^N:=add_le_add le_rfl htail
      _=(C+D)*z^N:=by ring
  · refine ⟨hG,fun p hp=>hQ'O (hGQ hp),?_⟩
    intro p hp
    change ‖SV.Loop.zdO
      (A₀.zay i V ∘ e.symm) z p - _‖ ≤ _
    rw [show SV.Loop.zdO
        (A₀.zay i V ∘ e.symm) z p=
        SV.Loop.zdO
          (zbp (A₀.zay i G ∘ e.symm) U ℓ (N+(R+2)+1) z) z p from
      A₀.ZbY i G e hi hχs U hK hKA hzero hone ℓ
        (N+(R+2)+1) z hp.2]
    have hh:=hprofile (A₀.zaj i G ∘ e.symm)
      ((A₀.za3 i hG).comp hi) hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp.1
    have heuc:(fun q=>zaE.toEuclidean ((A₀.zaj i G ∘ e.symm) q))=
        A₀.zay i G ∘ e.symm:=by
      funext q
      exact sC.symm_apply_apply _
    rw [heuc] at hh
    exact hh
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zgC zaR
local instance Xni:NormedAddCommGroup TF:=inferInstance
local instance Xnj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xng: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xnh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xnk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xnl (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBb (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∃ V₀ R₁ c₁ c₂:ℝ,0≤ V₀∧0 < R₁∧0 < c₁∧0 < c₂∧ ∀ ε:ℝ,0 < ε→
      data.A.ztn h R₁ c₁ c₂ V₀
        (A₀.zvD F i e hi l S ℓ K ε):=by
  obtain ⟨ρ,R₁,c₁,hρ,hR₁,hc₁,hjet⟩:=data.A.Zaj h
  obtain ⟨c,c₂,V₀,hc,hc₂,hV₀,hfamilies⟩:=data.ZBc
    A₀ houter hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
  obtain ⟨D₀,hD₀,hd₀⟩:=A₀.zti (V:=Space) data.A 0
  obtain ⟨Dw,hDw,hdw⟩:=A₀.zti (V:=Space) data.A 442
  obtain ⟨Ds,hDs,hds⟩:=A₀.ZfB (V:=Space) data.A 2 440
  obtain ⟨Dt,hDt,hdt⟩:=A₀.zx2 data.A 440
  refine ⟨D₀*V₀,R₁,c₁,c₂,mul_nonneg hD₀ hV₀,hR₁,hc₁,hc₂,?_⟩
  intro ε hε N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,_,hu,hη,hη1,hL,hC,hCv,_,hblp,hP,hfamily⟩:=
    hfamilies 442 (N+1)
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK (Dt*C) (N+1) ρ
    (by positivity) hρ
  obtain ⟨ηs,hηs,_,hslow⟩:=zbr.zdK L u ε hu hε
  obtain ⟨ηp,hηp,_,hprofile⟩:=zqG hb hblp hε Dp
  refine ⟨min η (min η₀ (min ηs ηp)),Dt*C,(Dw+Ds)*Cv,
    lt_min hη (lt_min hη₀ (lt_min hηs hηp)),mul_nonneg hDt hC,mul_nonneg (add_nonneg hDw hDs) hCv,?_⟩
  intro z hz hzη
  have hzbase:=hzη.trans_le (min_le_left _ _)
  have hzother:=hzη.trans_le (min_le_right _ _)
  have hzmetric:=hzother.trans_le (min_le_left _ _)
  have hzprofiles:=hzother.trans_le (min_le_right _ _)
  have hzslow:=hzprofiles.trans_le (min_le_left _ _)
  have hzprofile:=hzprofiles.trans_le (min_le_right _ _)
  obtain ⟨G,V,hG,hV,hclose,hmap,hweighted,hzeroV,hshift,herror,hI,hB,hBmargin,hN,hext,hextK,hGs,hGO,hprof⟩:=
    hfamily z hz hzbase
  have herr₀:A₀.TW 1 440 (C*z^(N+1)) (zaA V-h.inner):=by
    rw [htarget]
    exact fun j=>(herror j).zaH (by omega)
  have hz1:=hzbase.le.trans hη1
  have herr:data.A.TW 1 440 ((Dt*C)*z^(N+1)) (zaA V-h.inner):=by
    have hh:=hdt _ 1 (C*z^(N+1)) zero_lt_one le_rfl (by positivity)
      ((A₀.zgL hV).sub_section h.contMDiff) herr₀
    simpa only [mul_assoc] using hh
  have hexp:(N:ℝ)+1=((N+1:ℕ):ℝ):=by norm_num
  have hjet':=hjet V hV ((Dt*C)*z^(N+1)) (by positivity)
    (by simpa only [hexp,Real.rpow_natCast] using hsmall z hz hzmetric)
    (fun j=>(herr j).zaH (by omega))
  have hzeroA:=hd₀ V 1 V₀ zero_lt_one le_rfl hV₀ hV hzeroV
  have hwA:data.A.WB z 442 ((Dw+Ds)*Cv) V:=by
    have hh:=hdw V z Cv hz hz1 hCv hV hweighted
    exact fun j=>(hh j).mono_const (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDs) hCv)
  have hsA:data.A.za1 2 440 z (((Dw+Ds)*Cv)/z^2) V:=by
    have hh:=hds V z (Cv/z^2) hz hz1 (by positivity) hV
      (fun j k hk x=>hshift j k (by omega) x)
    intro j k hk x
    apply (hh j k hk x).trans
    have heq:Ds*(Cv/z^2)=(Ds*Cv)/z^2:=by ring
    rw [heq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDw) hCv) (sq_nonneg z)
  refine ⟨V,hV,?_,hzeroA,hwA,hsA,herr,?_⟩
  · refine ⟨G,hGs,hGO,?_,?_,hext,hextK⟩
    · exact fun j=>(hclose j).mono_const (hslow z hz hzslow).le
    · intro p hp
      exact (hprof p hp).trans (hprofile z hz hzprofile).le
  · intro j x hx
    exact ⟨(hjet' j x hx).1,(hjet' j x hx).2,(hBmargin j x hx).le⟩
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM
local instance Xm6:NormedAddCommGroup TF:=inferInstance
local instance Xm7:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xm4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xm5: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xm8 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xm9 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA4 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ V G:M→ Space,
      ContMDiff pM sM ∞ V∧
      A₀.zvD F i e hi l S ℓ K ε z V∧
      IsSmoothIsometricImmersion M h G∧Nonempty (zaI h G)∧
      A₀.WB 1 2 (z^8) (G-V):=by
  obtain ⟨V₀,R,c,b,hV₀,hR,hc,hb,hfamily⟩:=data.ZBb
    A₀ houter hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  exact data.A.ZvP A₀ h data.outer_locally_one R c b V₀ hc hb hV₀
    (A₀.zvD F i e hi l S ℓ K ε) (hfamily ε hε) ζ hζ
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR
local instance XmU:NormedAddCommGroup TF:=inferInstance
local instance XmV:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XmS: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XmT: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XmW (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XmX (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA2 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ G:M→ Space,∃ hG:ContMDiff pM sM ∞ G,
      ∃ hGO:MapsTo (lowJet (A₀.zaj i G ∘ e.symm)) S O,
      A₀.WB 1 3 ε (G-F)∧
      (∀ p∈ (S:Set JP.Base) ∩ e.target,
        let geom:=l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO
        let t:Period:=((ℓ p/z:ℝ):Period)
        ‖SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p-
          ![geom.longitudinal.val p t,geom.Y p,geom.C p,
            (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤ ε)∧
      ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
        A₀.WB 1 2 (z^8) (W-V)∧
        (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZA4 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  obtain ⟨D,hD,hprofile⟩:=A₀.zNp i hi S.isOpen hSc
  intro ε hε ζ hζ
  obtain ⟨η,hη,_,hsmall⟩:=zbr.zdK D 8 (ε/2)
    (by norm_num) (half_pos hε)
  obtain ⟨z,hz,hzcap,hz1,V,W,hV,hnear,hW,hgeometry,hclose⟩:=
    hall (ε/2) (half_pos hε) (min η ζ) (lt_min hη hζ)
  obtain ⟨G,hG,hGO,hslow,hprof,hext,hextK⟩:=hnear
  have hzη:=hzcap.trans_le (min_le_left _ _)
  have hzζ:=hzcap.trans_le (min_le_right _ _)
  have herror:D*z^8 < ε/2:=by
    simpa only [Real.rpow_ofNat] using hsmall z hz hzη
  have hcorrection:=hprofile V W hV hW.1 (z^8) z (pow_nonneg hz.le _) hz.le hz1 hclose
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,?_,?_,V,hV,hclose,hext,hextK⟩
  · exact fun j=>(hslow j).mono_const (by linarith)
  · intro p hp
    dsimp only
    have htriangle:=dist_triangle
      (SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p)
      (SV.Loop.zdO (A₀.zay i V ∘ e.symm) z p)
      (![((l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).longitudinal.val p
          ((ℓ p/z:ℝ):Period)),
        (l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).Y p,
        (l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).C p,
        ((l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).longitudinal.slow
          (cvV 1)).val p ((ℓ p/z:ℝ):Period),
        (l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).V.angle.val p
          ((ℓ p/z:ℝ):Period)])
    simp only [dist_eq_norm] at htriangle
    exact htriangle.trans ((add_le_add (hcorrection p hp.1) (hprof p hp)).trans (by linarith))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR
local instance Xm0:NormedAddCommGroup TF:=inferInstance
local instance Xm1:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XmY: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XmZ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xm2 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xm3 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA3 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,
        ‖SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p-
          l.zfv (A₀.zaj i F ∘ e.symm) ((A₀.za3 i hF).comp hi)
            (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period)‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZA2 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  obtain ⟨ρ,hρ,hstable⟩:=A₀.Zcu i hF hi l hSc
    (fun _ hp=>hQO (hFQ hp)) hC (fun _ hp=>(hCS hp).1) (ε/2) (half_pos hε)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,hslow,hprofile,V,hV,hcorrection,hexterior⟩:=
    hall (min (ε/2) ρ) (lt_min (half_pos hε) hρ) ζ hζ
  have hslowρ:A₀.WB 1 3 ρ (G-F):=
    fun j=>(hslow j).mono_const (min_le_right _ _)
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hexterior⟩
  · intro p hp
    have hfirst:
        ‖SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p-
          l.zfv (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi)
            hGO p ((ℓ p/z:ℝ):Period)‖ ≤ ε/2:=
      (hprofile p (hCS hp)).trans (min_le_left _ _)
    have hsecond:=hstable G hG hGO hslowρ p hp ((ℓ p/z:ℝ):Period)
    have htriangle:=dist_triangle
      (SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p)
      (l.zfv (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi)
        hGO p ((ℓ p/z:ℝ):Period))
      (l.zfv (A₀.zaj i F ∘ e.symm) ((A₀.za3 i hF).comp hi)
        (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period))
    simp only [dist_eq_norm] at htriangle
    linarith
  · exact fun j=>(hslow j).mono_const ((min_le_left _ _).trans (by linarith))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XnZ:NormedAddCommGroup TF:=inferInstance
local instance Xn0:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnX: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XnY: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xn1 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xn2 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA1 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,
        ‖zaO (A₀.zao i e.symm W) z (zbh.zac p)-
          zc0 (l.zfv (A₀.zaj i F ∘ e.symm)
            ((A₀.za3 i hF).comp hi)
            (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period))‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZA3 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
  intro ε hε ζ hζ
  let δ:=ε/(‖zc0‖+1)
  have hδ:0 < δ:=div_pos hε (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    hall δ hδ ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    exact A₀.Zcd i hi hW.1 z p _ hε (hprofiles p hp)
  · exact fun j=>(hslow j).mono_const (div_le_self hε.le (by linarith [norm_nonneg zc0]))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XnT:NormedAddCommGroup TF:=inferInstance
local instance XnU:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XnS: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XnV (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XnW (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma zYx [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG (a ∘ zac))
    {Z:TopologicalSpace.Opens zbo} (hOZ:(O:Set LowJet) ⊆ zg1 Z)
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,∃ t:ℝ,t∈ Icc (0:ℝ) 1∧
        ‖zaO (A₀.zao i e.symm W) z (zac p)-
          zfr (A₀.zao i e.symm F) a e₁ e₂ α (zac p,t)‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.ZA1 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l (ha.comp zac.contDiff) hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS ε hε ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,hslow,V,hV,hcorrection,hext⟩
  intro p hp
  obtain ⟨t,ht,heq⟩:=A₀.Zco i hF hi ha hOZ l hamp h₁ h₂ hα hvel
    (fun _ hp=>hQO (hFQ hp)) (hCS hp).1 ((ℓ p/z:ℝ):Period)
  refine ⟨t,ht,?_⟩
  rw [← heq]
  exact hprofiles p hp
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XnN:NormedAddCommGroup TF:=inferInstance
local instance XnO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnL: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XnM: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XnP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XnQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma Xn3 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG (a ∘ zac))
    {Z:TopologicalSpace.Opens zbo} (hOZ:(O:Set LowJet) ⊆ zg1 Z)
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    {ι:Type*} {Curves:ι→ Set SM.Base} {b c k:ι→ SM.Base→ ℝ}
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)
    (η:ℝ) (hη:0 < η)
    (havoid: ∀ z:ℝ,0 < z→ z < η→ ∀ j x,x∈ Curves j→
      ∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (A₀.zao i e.symm F)
        a e₁ e₂ α (x,t)‖ < η→
      k j x≤ RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p→
      RM.zaf G (b j x,c j x) (b j x,c j x) p≠ 0∧
      VF.normalize (RM.zaf G (b j x,c j x) (b j x,c j x) p)≠
        -zbt (zaO G z p)):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  let δ:=min ε η
  have hδ:0 < δ:=lt_min hε hη
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.zYx A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro j x hx
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hCurveC j x hx)
    rw [zac.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (A₀.zao i e.symm W) (A₀.zfM i hi hW.1) x
      (herror.trans_le (min_le_right _ _))
    rw [A₀.zsF i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · exact fun j=>(hslow j).mono_const (min_le_left _ _)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XnH:NormedAddCommGroup TF:=inferInstance
local instance XnI:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnF: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XnG: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XnJ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XnK (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA0 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG (a ∘ zac))
    {Z:TopologicalSpace.Opens zbo} (hOZ:(O:Set LowJet) ⊆ zg1 Z)
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    {ι:Type*} {Curves:ι→ Set SM.Base} {b c k:ι→ SM.Base→ ℝ}
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)
    (η:ℝ) (hη:0 < η)
    (havoid: ∀ z:ℝ,0 < z→ z < η→ ∀ j x,x∈ Curves j→
      ∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (A₀.zao i e.symm F)
        a e₁ e₂ α (x,t)‖ < η→
      k j x≤ RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p→
      RM.zaf G (b j x,c j x) (b j x,c j x) p≠ 0∧
      VF.normalize (RM.zaf G (b j x,c j x) (b j x,c j x) p)≠
        -zbt (zaO G z p))
    {E:Set SM.Base}
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hactiveE: ∀ x∈ E,A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hdetE: ∀ x∈ E,A₀.zbC i e.symm h x 0 * A₀.zbC i e.symm h x 2 -
      (A₀.zbC i e.symm h x 1)^2≠ 0)
    (B slopeBound:ℝ)
    (hcurvE: ∀ x∈ E,-B≤ RM.zco
      (fun y=>A₀.zbC i e.symm h y 0)
      (fun y=>A₀.zbC i e.symm h y 1)
      (fun y=>A₀.zbC i e.symm h y 2) x)
    (hcross: ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (A₀.zao i e.symm F)
        a e₁ e₂ α (x,t)‖ < η→ ∀ κ:ℝ,
      RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p=
        κ*NF.gramDet (SM.zaa SM.dx G p) (SM.zaa SM.dy G p)→
      -B≤ RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p→
      ∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        0 < zbs G (1,r) (1,s) p κ∧0 < zbs G (1,s) (1,r) p κ∧
        ((0 < RM.zaf G (1,r) (1,r) p ⬝ᵥ zbt (zaO G z p)∧
          0 < RM.zaf G (1,s) (1,s) p ⬝ᵥ zbt (zaO G z p)) ∨
         (0 < RM.zaf G (1,r) (1,r) p ⬝ᵥ RM.zaf G (1,s) (1,s) p∧
          ∃ w:NF.Vec,zbt (zaO G z p) ⬝ᵥ w=0∧
            0 < RM.zaf G (1,r) (1,r) p ⬝ᵥ w∧
            0 < RM.zaf G (1,s) (1,s) p ⬝ᵥ w)))
    (hregular: ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,
      zfr (A₀.zao i e.symm F) a e₁ e₂ α (zac p,t)∈
        zcG):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  let hGO:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S O:=fun _ hp=>hQO (hFQ hp)
  have hreg: ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,
      zc0 (l.zfv (A₀.zaj i F ∘ e.symm)
        ((A₀.za3 i hF).comp hi) hGO p (t:Period))∈ zcG:=by
    intro p hp t ht
    rw [A₀.zFz i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t]
    exact hregular p hp t ht
  obtain ⟨δreg,hδreg,hnearreg⟩:=l.zSQ
    ((A₀.za3 i hF).comp hi) hGO hC (fun p hp=>(hCS hp).1) hreg
  let δ:=min ε (min η δreg)
  have hδ:0 < δ:=lt_min hε (lt_min hη hδreg)
  have hδη:δ≤ η:=(min_le_right _ _).trans (min_le_left _ _)
  have hδr:δ≤ δreg:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.zYx A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,?_,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    obtain ⟨t,ht,herror⟩:=hprofiles p hp
    have heq:=A₀.zFz i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t
    rw [← heq] at herror
    exact hnearreg p hp t ht _ (herror.trans_le hδr)
  · intro j x hx
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hCurveC j x hx)
    rw [zac.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (A₀.zao i e.symm W) (A₀.zfM i hi hW.1) x
      (herror.trans_le hδη)
    rw [A₀.zsF i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · intro x hx r s hr hs
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hEC x hx)
    rw [zac.apply_symm_apply] at herror
    let H:=A₀.zao i e.symm W
    have hDH:NF.gramDet (SM.zaa SM.dx H x)
        (SM.zaa SM.dy H x)≠ 0:=by
      rw [A₀.zNg i hi hW (hactiveE x hx)]
      exact hdetE x hx
    apply hcross z hz (hzζ.trans_le (min_le_right _ _)) x hx t ht H
      (A₀.zfM i hi hW.1) x (herror.trans_le hδη)
      _ (RM.zzh H x hDH) _ r s hr hs
    rw [A₀.zsF i hi hW (hactiveE x hx)]
    exact hcurvE x hx
  · exact fun j=>(hslow j).mono_const (min_le_left _ _)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XnA:NormedAddCommGroup TF:=inferInstance
local instance XnB:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xny: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xnz: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XnC (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XnD (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZAZ [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c k:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hk: ∀ j,ContDiff ℝ ∞ (k j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (B:ℝ) (hB:0≤ B) (hkb: ∀ j,∀ x∈ Curves j,-B≤ k j x)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + k j x*(b j x)^2)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hactiveE: ∀ x∈ E,A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurvE: ∀ x∈ E,-B≤ RM.zco
      (fun y=>A₀.zbC i e.symm h y 0)
      (fun y=>A₀.zbC i e.symm h y 1)
      (fun y=>A₀.zbC i e.symm h y 2) x):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hFr:=A₀.zfM i hi hF
  obtain ⟨Z,hTZ,hZU,O,hOZ,l,hQc,hQO,hamp,hzero,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,havoid,hcross⟩:=
    zQU hFr ha hT hU hTU hn hI hN hHess haT hboundary
      hCurves hCurvesT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q:=lowJet (A₀.zaj i F ∘ e.symm) '' closure (S:Set JP.Base)
  have heq:A₀.zao i e.symm F ∘ zac=A₀.zaj i F ∘ e.symm:=
    A₀.zFv i e.symm F
  have hQT:Q ⊆ lowJet (A₀.zao i e.symm F ∘ zac) '' (zac ⁻¹' T):=by
    rintro _ ⟨p,hp,rfl⟩
    rw [heq]
    exact mem_image_of_mem _ (hST (mem_image_of_mem _ hp))
  have hQ:IsCompact Q:=hSc.image (zep ((A₀.za3 i hF).comp hi)).continuous
  have hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q:=
    fun p hp=>mem_image_of_mem _ (subset_closure hp)
  have hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=normal J:=by
    intro J hJ hp
    exact hzero J hJ (haoff _ hp)
  have hdetE (x:SM.Base) (hx:x∈ E):
      A₀.zbC i e.symm h x 0 * A₀.zbC i e.symm h x 2 -
        (A₀.zbC i e.symm h x 1)^2≠ 0:=by
    have hh:=(A₀.zAL i h e he hi (hCS (hEC x hx)).2 (hactiveE x hx)).2
    rw [zac.apply_symm_apply] at hh
    exact ne_of_gt hh
  exact data.ZA0 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp hOZ h₁ h₂ hα (fun J hJ t=>hvel J t) S hSc hTS hQ
    (hQT.trans hQO) hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
    hCurveC hactive hcurv η hη havoid hEC hactiveE hdetE B slopeBound hcurvE hcross
    (fun p hp t _=>hreg _ (hST (mem_image_of_mem _ (subset_closure (hCS hp).1))) t)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xoi:NormedAddCommGroup TF:=inferInstance
local instance Xoj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xog: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xoh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xok (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xol (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA8 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)*(b j x)^2)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hactiveR (x:SM.Base) (hx:x∈ zac '' C):
      A₀.zbk i (e.symm (zac.symm x))≠ 0:=by
    rcases hx with ⟨p,hp,rfl⟩
    simpa only [zac.symm_apply_apply] using hactiveC p hp
  have hdetR (x:SM.Base) (hx:x∈ zac '' C):
      A₀.zbC i e.symm h x 0 * A₀.zbC i e.symm h x 2 -
        (A₀.zbC i e.symm h x 1)^2≠ 0:=by
    rcases hx with ⟨p,hp,rfl⟩
    exact ne_of_gt (A₀.zAL i h e he hi (hCS hp).2 (hactiveC p hp)).2
  obtain ⟨V,hV,hCV,γ,hγ,hγeq,B,hB,hbound,_⟩:=A₀.Zct i hi h
    (hC.image zac.continuous) hactiveR hdetR
  have hmem (j:ι) (x:SM.Base) (hx:x∈ Curves j):x∈ zac '' C:=by
    exact ⟨zac.symm x,hCurveC j x hx,zac.apply_symm_apply x⟩
  have hmemE (x:SM.Base) (hx:x∈ E):x∈ zac '' C:=
    ⟨zac.symm x,hEC x hx,zac.apply_symm_apply x⟩
  have hγbound (x:SM.Base) (hx:x∈ zac '' C): -B≤ γ x:=
    (abs_le.mp (hbound x hx)).1
  apply data.ZAZ A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
    slopeBound hSlope hb hc (fun _=>hγ) hbc B (le_trans (by norm_num) hB)
    (fun j x hx=>hγbound x (hmem j x hx))
    (fun j x hx hz=> ?_) S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
    h htarget hC hCS hCurveC
    (fun j x hx=>hactiveR x (hmem j x hx))
    (fun j x hx=>le_of_eq (hγeq x (hCV (hmem j x hx))))
    hEC (fun x hx=>hactiveR x (hmemE x hx))
    (fun x hx=> ?_)
  · rw [hγeq x (hCV (hmem j x hx))]
    exact hold j x hx hz
  · rw [← hγeq x (hCV (hmemE x hx))]
    exact hγbound x (hmemE x hx)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xzd:NormedAddCommGroup TF:=inferInstance
local instance Xze:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xzb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xzc: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xzf (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xzg (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZLl [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (data.A.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (data.A.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (data.A.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,data.A.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (data.A.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (data.A.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (data.A.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>data.A.zbC i e.symm h y 0)
        (fun y=>data.A.zbC i e.symm h y 1)
        (fun y=>data.A.zbC i e.symm h y 2) x)*(b j x)^2)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (data.A.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (data.A.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (data.A.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (data.A.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=data.A.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hactiveR (x:SM.Base) (hx:x∈ zac '' C):
      data.A.zbk i (e.symm (zac.symm x))≠ 0:=by
    rcases hx with ⟨p,hp,rfl⟩
    simpa only [zac.symm_apply_apply] using hactiveC p hp
  have hdetR (x:SM.Base) (hx:x∈ zac '' C):
      data.A.zbC i e.symm h x 0 * data.A.zbC i e.symm h x 2 -
        (data.A.zbC i e.symm h x 1)^2≠ 0:=by
    rcases hx with ⟨p,hp,rfl⟩
    exact ne_of_gt (data.A.zAL i h e he hi (hCS hp).2 (hactiveC p hp)).2
  obtain ⟨V,hV,hCV,γ,hγ,hγeq,B,hB,hbound,_⟩:=data.A.Zct i hi h
    (hC.image zac.continuous) hactiveR hdetR
  have hmem (j:ι) (x:SM.Base) (hx:x∈ Curves j):x∈ zac '' C:=by
    exact ⟨zac.symm x,hCurveC j x hx,zac.apply_symm_apply x⟩
  have hmemE (x:SM.Base) (hx:x∈ E):x∈ zac '' C:=
    ⟨zac.symm x,hEC x hx,zac.apply_symm_apply x⟩
  have hγbound (x:SM.Base) (hx:x∈ zac '' C): -B≤ γ x:=
    (abs_le.mp (hbound x hx)).1
  apply data.ZqE hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
    slopeBound hSlope hb hc (fun _=>hγ) hbc B (le_trans (by norm_num) hB)
    (fun j x hx=>hγbound x (hmem j x hx))
    (fun j x hx hz=> ?_) S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
    h htarget hC hCS hCurveC
    (fun j x hx=>hactiveR x (hmem j x hx))
    (fun j x hx=>le_of_eq (hγeq x (hCV (hmem j x hx))))
    hEC (fun x hx=>hactiveR x (hmemE x hx))
    (fun x hx=> ?_)
  · rw [hγeq x (hCV (hmem j x hx))]
    exact hold j x hx hz
  · rw [← hγeq x (hCV (hmemE x hx))]
    exact hγbound x (hmemE x hx)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xoo:NormedAddCommGroup TF:=inferInstance
local instance Xop:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xom: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xon: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xoq (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xor (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA9 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)*(b j x)^2)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      (∃ U₀:Set SM.Base,IsOpen U₀∧zac '' C ⊆ U₀∧
        ∃ ν:SM.Base→ NF.Vec,ContDiffOn ℝ ∞ ν U₀∧
          (∀ p∈ U₀,ν p ⬝ᵥ ν p=1)∧
          (∀ p∈ U₀,∀ v:SM.Base,
            SM.zaa v (A₀.zao i e.symm W) p ⬝ᵥ ν p=0)∧
          (∀ p∈ U₀,p ∉ V→ ν p=
            zbt (zaO (A₀.zao i e.symm W) z p))∧
          (∀ j p,p∈ Curves j→ ν p≠ -normalize
            (zaf (A₀.zao i e.symm W) (b j p,c j p) (b j p,c j p) p))∧
          ∀ j,
            let H:=A₀.zao i e.symm W
            let κ:=zcu (zaq H SM.dx SM.dx)
              (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
            0 < zbs H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ∧
            0 < zbs H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ∧
            0 < zaf H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j)∧
            0 < zaf H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  classical
  let _:Fintype ι:=Fintype.ofFinite ι
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hrest⟩:=
    data.ZA8 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
      slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
      h htarget hC hCS hCurveC hactiveC hEC hold ε hε ζ hζ
  let H:=A₀.zao i e.symm W
  let Y:ι→ SM.Base→ SM.Base:=fun j p=>(b j p,c j p)
  have hmem (j:ι) (p:SM.Base) (hp:p∈ Curves j):p∈ zac '' C:=
    ⟨zac.symm p,hCurveC j p hp,zac.apply_symm_apply p⟩
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,hνavoid,hνcross⟩:=
    zTd (T:=zac '' C) (A₀.zfM i hi hW.1) z hV
      (by rintro _ ⟨p,hp,rfl⟩; exact hreg p hp) Y (fun j=>(hb j).prodMk (hc j))
      left right x hxinj
      (fun j=>⟨zac.symm (x j),hEC _ (hxE j),zac.apply_symm_apply _⟩)
      hxV Curves (fun j=>(hCurves j).isClosed) honly
      (fun j p _ hp=>(havoid j p hp).2) hfirst slopeBound hslopes
      (zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy))
      (fun j=>hcross (x j) (hxE j))
  refine ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,?_,hrest⟩
  exact ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,
    (fun j p hp=>hνavoid j p (hmem j p hp) hp),hνcross⟩
end zaI
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.RM
open SM
private lemma zne {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Base):
    ContDiff ℝ ∞ (zaa v f):=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma zxF {f g:Base→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (v p:Base):
    zaa v (fun x=>f x*g x) p=zaa v f p*g p+f p*zaa v g p:=by
  unfold zaa
  rw [fderiv_fun_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring
private lemma zxE {f g:Base→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (v p:Base):
    zaa v (fun x=>f x+g x) p=zaa v f p+zaa v g p:=by
  unfold zaa
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl
lemma ZgF {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a) {p:Base}
    (hzero:a p=0) (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    (fun q=>(a q)^2) p=0∧
      (∀ v,zaa v (fun q=>(a q)^2) p=0)∧
      ∀ v w,zaa v (zaa w (fun q=>(a q)^2)) p=0:=by
  have hmin:IsLocalMin a p:=by simpa only [IsLocalMin,IsMinFilter,hzero] using hnonneg
  have hda:fderiv ℝ a p=0:=hmin.fderiv_eq_zero
  have hd (v:Base):zaa v a p=0:=by simp [zaa,hda]
  have heq (w:Base):zaa w (fun q=>(a q)^2)=
      fun q=>zaa w a q*a q+a q*zaa w a q:=by
    funext q
    simpa only [pow_two] using zxF ha ha w q
  refine ⟨by simp [hzero],?_,?_⟩
  · intro v
    rw [heq]
    simp [hzero]
  · intro v w
    rw [heq,zxE ((zne ha w).mul ha)
      (ha.mul (zne ha w)),
      zxF (zne ha w) ha,
      zxF ha (zne ha w)]
    simp [hzero,hd]
lemma Xfs {E F G a:Base→ ℝ}
    (hE:ContDiff ℝ ∞ E) (ha:ContDiff ℝ ∞ a) {p:Base}
    (hzero:a p=0) (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    zco (fun q=>E q+(a q)^2) F G p=zco E F G p:=by
  obtain ⟨hz,hd,hdd⟩:=ZgF ha hzero hnonneg
  have hsq:ContDiff ℝ ∞ (fun q=>(a q)^2):=ha.pow 2
  have hfirst (v:Base):zaa v (fun q=>E q+(a q)^2)=
      fun q=>zaa v E q+zaa v (fun q=>(a q)^2) q:=by
    funext q
    exact zxE hE hsq v q
  have hsecond (v w:Base):zaa v (zaa w (fun q=>E q+(a q)^2)) p=
      zaa v (zaa w E) p:=by
    rw [hfirst,zxE (zne hE w)
      (zne hsq w),hdd,add_zero]
  unfold zco
  rw [hsecond]
  simp only [hfirst,hd,hzero,zero_pow (by decide:2≠ 0),add_zero]
lemma Zxo {a f:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hf:ContDiff ℝ ∞ f) {p:Base} (hzero:a p=0)
    (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    (fun q=>f q*(a q)^2) p=0∧
      (∀ v,zaa v (fun q=>f q*(a q)^2) p=0)∧
      ∀ v w,zaa v (zaa w (fun q=>f q*(a q)^2)) p=0:=by
  obtain ⟨hz,hd,hdd⟩:=ZgF ha hzero hnonneg
  have hsq:ContDiff ℝ ∞ (fun q=>(a q)^2):=ha.pow 2
  have heq (w:Base):zaa w (fun q=>f q*(a q)^2)=
      fun q=>zaa w f q*(a q)^2+f q*zaa w (fun q=>(a q)^2) q:=by
    funext q
    exact zxF hf hsq w q
  refine ⟨by simp [hzero],?_,?_⟩
  · intro v
    rw [heq]
    simp only [hz,hd,mul_zero,add_zero]
  · intro v w
    rw [heq,zxE ((zne hf w).mul hsq)
      (hf.mul (zne hsq w)),
      zxF (zne hf w) hsq,
      zxF hf (zne hsq w)]
    simp only [hz,hd,hdd,mul_zero,add_zero]
lemma Zry {E F G a f:Base→ ℝ}
    (hE:ContDiff ℝ ∞ E) (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) {p:Base}
    (hzero:a p=0) (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    zco (fun q=>E q+f q*(a q)^2) F G p=zco E F G p:=by
  obtain ⟨hz,hd,hdd⟩:=Zxo ha hf hzero hnonneg
  have hsq:ContDiff ℝ ∞ (fun q=>f q*(a q)^2):=hf.mul (ha.pow 2)
  have hfirst (v:Base):zaa v (fun q=>E q+f q*(a q)^2)=
      fun q=>zaa v E q+zaa v (fun q=>f q*(a q)^2) q:=by
    funext q
    exact zxE hE hsq v q
  have hsecond (v w:Base):zaa v (zaa w (fun q=>E q+f q*(a q)^2)) p=
      zaa v (zaa w E) p:=by
    rw [hfirst,zxE (zne hE w)
      (zne hsq w),hdd,add_zero]
  unfold zco
  rw [hsecond]
  simp only [hfirst,hd,hz,add_zero]
end SR.RM
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.JP
lemma ZUa
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:Base} (hp:p∈ e.target) (H:zae.Tensor):
    zhD e.symm p (zhD e (e.symm p) H)=H:=by
  have hinv:e ∘ e.symm=ᶠ[𝓝 p] id:=by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact e.right_inv hq
  have hchain:(fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)=
      ContinuousLinearMap.id ℝ Base:=by
    rw [← fderiv_comp p (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
      hinv.fderiv_eq,fderiv_id]
  have hcancel (v:SM.Base):
      zpv e (e.symm p) (zpv e.symm p v)=v:=by
    change pI
      ((fderiv ℝ e (e.symm p)) (pI.symm
        (pI ((fderiv ℝ e.symm p) (pI.symm v)))))=v
    rw [LinearIsometryEquiv.symm_apply_apply]
    change pI (((fderiv ℝ e (e.symm p)).comp
      (fderiv ℝ e.symm p)) (pI.symm v))=v
    rw [hchain,ContinuousLinearMap.id_apply,LinearIsometryEquiv.apply_symm_apply]
  funext j
  change zae.evaluate (zae.pullback (zpv e (e.symm p)) H)
    (zpv e.symm p (zae.zbV j))
    (zpv e.symm p (zae.zbW j))=H j
  rw [zae.zWj,hcancel,hcancel]
  fin_cases j <;> simp [zae.evaluate,zae.zbV,zae.zbW,SM.dx,SM.dy]
end SR.JP
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP
local instance XDP:NormedAddCommGroup TF:=inferInstance
local instance XDQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XDN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XDO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDS (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZT5 (i:A.centers) (f:Base→ zae.Tensor)
    {x:Base} (hx:x∈ (chart (i:M)).target)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zbw i (A.zaL A.zap i (fun y=>zaU (f y))) x=f x:=by
  have hb:=A.zb1 i ((chart (i:M)).map_target hx)
  change zdx (localize (i:M) (A.outer i)
    (A.zdm A.zap i (A.zaL A.zap i (fun y=>zaU (f y)))) x)=_
  rw [localize,indicator_of_mem hx]
  simp only [ho,one_pow,one_smul,zdm,zaL,
    (chart (i:M)).right_inv hx]
  rw [(A.zap i).continuousLinearMapAt_symmL hb,zzB]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP zbh
local instance Xz9:NormedAddCommGroup TF:=inferInstance
local instance XAa:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xz7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xz8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAc (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIH (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (g h:SmoothMetric M) (χ:Base→ ℝ) (a:SM.Base→ ℝ)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {p:Base} (hp:p∈ e.target) (hactive:A.zbk i (e.symm p)≠ 0):
    A.zbC i e.symm h (zac p)=
      A.zbC i e.symm g (zac p) +
        χ (e.symm p) • ![(a (zac p))^2,0,0]:=by
  have hx:e.symm p∈ (chart (i:M)).target:=by
    by_contra hn
    simp [zbk,hn] at hactive
  have hw:A.weight i ((chart (i:M)).symm (e.symm p))≠ 0:=by
    simpa only [zbk,indicator_of_mem hx] using hactive
  have ho:=A.outer_one i _ (subset_tsupport (A.weight i) hw)
  simp only [zbC,zac.symm_apply_apply]
  rw [htarget,A.zPA,Pi.add_apply,map_add,
    A.ZT5 i _ hx ho,zcP,map_smul,e.right_inv hp,
    ZUa e he hi hp]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP zbh
local instance Xb2:NormedAddCommGroup TF:=inferInstance
local instance Xb3:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xb0: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xb1: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xb4 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xb5 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZII (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (g h:SmoothMetric M) (χ:Base→ ℝ) (a:SM.Base→ ℝ)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {x:SM.Base} (hx:zac.symm x∈ e.target)
    (hactive:A.zbk i (e.symm (zac.symm x))≠ 0):
    A.zbC i e.symm h=ᶠ[𝓝 x] fun y=>A.zbC i e.symm g y +
      χ (e.symm (zac.symm y)) • ![(a y)^2,0,0]:=by
  have ht:=(e.open_target.preimage zac.symm.continuous).mem_nhds hx
  have hn:=(isOpen_ne.preimage ((A.zjk i).continuous.comp
    (hi.continuous.comp zac.symm.continuous))).mem_nhds hactive
  filter_upwards [ht,hn] with y hy hya
  have hh:=A.ZIH i e he hi g h χ a htarget hy hya
  simpa only [zac.apply_symm_apply] using hh
lemma ZJi (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (g h:SmoothMetric M) {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {x:SM.Base} (hx:zac.symm x∈ e.target)
    (hactive:A.zbk i (e.symm (zac.symm x))≠ 0)
    (hz:a x=0) (hnonneg: ∀ᶠ y in 𝓝 x,0≤ a y):
    RM.zco (fun y=>A.zbC i e.symm h y 0)
      (fun y=>A.zbC i e.symm h y 1) (fun y=>A.zbC i e.symm h y 2) x=
    RM.zco (fun y=>A.zbC i e.symm g y 0)
      (fun y=>A.zbC i e.symm g y 1) (fun y=>A.zbC i e.symm g y 2) x:=by
  have heq:=A.ZII i e he hi g h χ a htarget hx hactive
  have h0:=heq.mono (fun y hy=>congrFun hy 0)
  have h1:(fun y=>A.zbC i e.symm h y 1)=ᶠ[𝓝 x]
      (fun y=>A.zbC i e.symm g y 1):=
    heq.mono (fun y hy=>by simpa using congrFun hy 1)
  have h2:(fun y=>A.zbC i e.symm h y 2)=ᶠ[𝓝 x]
      (fun y=>A.zbC i e.symm g y 2):=
    heq.mono (fun y hy=>by simpa using congrFun hy 2)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero] at h0
  rw [RM.zJN h0 h1 h2]
  exact RM.Zry
    (contDiff_pi.mp (A.zNh i hi g) 0) ha
    (hχ.comp (hi.comp zac.symm.contDiff)) hz hnonneg
lemma Zcy (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (h:SmoothMetric M) {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {x:SM.Base} (hx:zac.symm x∈ e.target)
    (hactive:A.zbk i (e.symm (zac.symm x))≠ 0)
    (hz:a x=0) (hnonneg: ∀ᶠ y in 𝓝 x,0≤ a y)
    (hD:NF.gramDet
      (SM.zaa SM.dx (A.zao i e.symm F) x)
      (SM.zaa SM.dy (A.zao i e.symm F) x)≠ 0)
    (hB:RM.zaf (A.zao i e.symm F)
      SM.dy SM.dy x≠ 0) (b c:ℝ):
    let H:=A.zao i e.symm F
    let κ:=RM.zcu
      (RM.zaq H SM.dx SM.dx)
      (RM.zaq H SM.dx SM.dy)
      (RM.zaq H SM.dy SM.dy) x
    VF.zbs H SM.dy (b,c) x κ=
      ((SM.zaa SM.dy (SM.zaa SM.dx H) x ⬝ᵥ
        VF.normalize (RM.zaf H SM.dy SM.dy x))*b +
        Real.sqrt (RM.zaf H SM.dy SM.dy x ⬝ᵥ
          RM.zaf H SM.dy SM.dy x)*c)^2 +
        (RM.zco (fun y=>A.zbC i e.symm h y 0)
          (fun y=>A.zbC i e.symm h y 1)
          (fun y=>A.zbC i e.symm h y 2) x)*b^2:=by
  dsimp only
  rw [VF.ZHk (A.zfM i hi hF.1) x hD hB,
    ← RM.zzh _ _ hD,
    A.zsF i hi hF hactive,
    ← A.ZJi i e he hi g h hχ ha htarget hx hactive hz hnonneg]
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xzj:NormedAddCommGroup TF:=inferInstance
local instance Xzk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xzh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xzi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xzl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xzm (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZLm [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (data.A.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (data.A.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (data.A.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,data.A.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (data.A.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (data.A.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (data.A.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>data.A.zbC i e.symm h y 0)
        (fun y=>data.A.zbC i e.symm h y 1)
        (fun y=>data.A.zbC i e.symm h y 2) x)*(b j x)^2)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (data.A.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (data.A.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (data.A.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (data.A.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=data.A.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      (∃ U₀:Set SM.Base,IsOpen U₀∧zac '' C ⊆ U₀∧
        ∃ ν:SM.Base→ NF.Vec,ContDiffOn ℝ ∞ ν U₀∧
          (∀ p∈ U₀,ν p ⬝ᵥ ν p=1)∧
          (∀ p∈ U₀,∀ v:SM.Base,
            SM.zaa v (data.A.zao i e.symm W) p ⬝ᵥ ν p=0)∧
          (∀ p∈ U₀,p ∉ V→ ν p=
            zbt (zaO (data.A.zao i e.symm W) z p))∧
          (∀ j p,p∈ Curves j→ ν p≠ -normalize
            (zaf (data.A.zao i e.symm W) (b j p,c j p) (b j p,c j p) p))∧
          ∀ j,
            let H:=data.A.zao i e.symm W
            let κ:=zcu (zaq H SM.dx SM.dx)
              (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
            0 < zbs H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ∧
            0 < zbs H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ∧
            0 < zaf H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j)∧
            0 < zaf H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  classical
  let _:Fintype ι:=Fintype.ofFinite ι
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hrest⟩:=
    data.ZLl hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
      slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
      h htarget hC hCS hCurveC hactiveC hEC hold ε hε ζ hζ
  let H:=data.A.zao i e.symm W
  let Y:ι→ SM.Base→ SM.Base:=fun j p=>(b j p,c j p)
  have hmem (j:ι) (p:SM.Base) (hp:p∈ Curves j):p∈ zac '' C:=
    ⟨zac.symm p,hCurveC j p hp,zac.apply_symm_apply p⟩
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,hνavoid,hνcross⟩:=
    zTd (T:=zac '' C) (data.A.zfM i hi hW.1) z hV
      (by rintro _ ⟨p,hp,rfl⟩; exact hreg p hp) Y (fun j=>(hb j).prodMk (hc j))
      left right x hxinj
      (fun j=>⟨zac.symm (x j),hEC _ (hxE j),zac.apply_symm_apply _⟩)
      hxV Curves (fun j=>(hCurves j).isClosed) honly
      (fun j p _ hp=>(havoid j p hp).2) hfirst slopeBound hslopes
      (zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy))
      (fun j=>hcross (x j) (hxE j))
  refine ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,?_,hrest⟩
  exact ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,
    (fun j p hp=>hνavoid j p (hmem j p hp) hp),hνcross⟩
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xn6:NormedAddCommGroup TF:=inferInstance
local instance Xn7:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xn4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xn5: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xn8 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xn9 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA5 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=A₀.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      (∃ U₀:Set SM.Base,IsOpen U₀∧zac '' C ⊆ U₀∧
        ∃ ν:SM.Base→ NF.Vec,ContDiffOn ℝ ∞ ν U₀∧
          (∀ p∈ U₀,ν p ⬝ᵥ ν p=1)∧
          (∀ p∈ U₀,∀ v:SM.Base,
            SM.zaa v (A₀.zao i e.symm W) p ⬝ᵥ ν p=0)∧
          (∀ p∈ U₀,p ∉ V→ ν p=
            zbt (zaO (A₀.zao i e.symm W) z p))∧
          (∀ j p,p∈ Curves j→ ν p≠ -normalize
            (zaf (A₀.zao i e.symm W) (b j p,c j p) (b j p,c j p) p))∧
          ∀ j,
            let H:=A₀.zao i e.symm W
            let κ:=zcu (zaq H SM.dx SM.dx)
              (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
            0 < zbs H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ∧
            0 < zbs H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ∧
            0 < zaf H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j)∧
            0 < zaf H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  have hs: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)*(b j x)^2:=by
    intro j x hx hz
    have hcx:=hCurveC j x hx
    have hd:=RM.zfX _ (hI x (hTU (hCurvesT j hx)))
    rw [← A₀.Zcy i e he hi hFiso h hχ ha htarget
      (hCS hcx).2 (hactiveC _ hcx) hz (Filter.Eventually.of_forall ha0) hd
      (hboundary x (hCurvesT j hx) hz).1 (b j x) (c j x)]
    exact hold j x hx hz
  exact data.ZA9 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess (fun p _=>ha0 p) hboundary hCurves hCurvesT hP hlocal
    hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
    ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hs left right x hxinj hxE
    hV hxV honly hfirst hslopes
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XkS:NormedAddCommGroup TF:=inferInstance
local instance XkT:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XkQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XkR: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XkU (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XkV (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZzL [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (data.A.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (data.A.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (data.A.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,data.A.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=data.A.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (data.A.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (data.A.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (data.A.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (data.A.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=data.A.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      (∃ U₀:Set SM.Base,IsOpen U₀∧zac '' C ⊆ U₀∧
        ∃ ν:SM.Base→ NF.Vec,ContDiffOn ℝ ∞ ν U₀∧
          (∀ p∈ U₀,ν p ⬝ᵥ ν p=1)∧
          (∀ p∈ U₀,∀ v:SM.Base,
            SM.zaa v (data.A.zao i e.symm W) p ⬝ᵥ ν p=0)∧
          (∀ p∈ U₀,p ∉ V→ ν p=
            zbt (zaO (data.A.zao i e.symm W) z p))∧
          (∀ j p,p∈ Curves j→ ν p≠ -normalize
            (zaf (data.A.zao i e.symm W) (b j p,c j p) (b j p,c j p) p))∧
          ∀ j,
            let H:=data.A.zao i e.symm W
            let κ:=zcu (zaq H SM.dx SM.dx)
              (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
            0 < zbs H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ∧
            0 < zbs H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ∧
            0 < zaf H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j)∧
            0 < zaf H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  have hs: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (data.A.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (data.A.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (data.A.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>data.A.zbC i e.symm h y 0)
        (fun y=>data.A.zbC i e.symm h y 1)
        (fun y=>data.A.zbC i e.symm h y 2) x)*(b j x)^2:=by
    intro j x hx hz
    have hcx:=hCurveC j x hx
    have hd:=RM.zfX _ (hI x (hTU (hCurvesT j hx)))
    rw [← data.A.Zcy i e he hi hFiso h hχ ha htarget
      (hCS hcx).2 (hactiveC _ hcx) hz (Filter.Eventually.of_forall ha0) hd
      (hboundary x (hCurvesT j hx) hz).1 (b j x) (c j x)]
    exact hold j x hx hz
  exact data.ZLm hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess (fun p _=>ha0 p) hboundary hCurves hCurvesT hP hlocal
    hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
    ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hs left right x hxinj hxE
    hV hxV honly hfirst hslopes
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xoc:NormedAddCommGroup TF:=inferInstance
local instance Xod:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xoa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xob: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xoe (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xof (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA6 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=A₀.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B:SmoothingAtlas M) (curves:ι→ zcb B)
    (n₀:zct F)
    (hglobal: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0∧
      sC (n₀.vector p)≠ -normalize ((curves j).second F p))
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,A₀.weight i p≠ 0)
    (E₀:Set M) (hE₀:E₀.Finite) (hE₀f:Disjoint E₀ (frontier D))
    (hsupport:A₀.zev i e K=closure D)
    (hDC: ∀ p∈ closure D,e (chart (i:M) p)∈ C)
    (hcurveChart: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      zac (e (chart (i:M) p))∈ Curves j)
    (hvector: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))=
        fderiv ℝ (zbS ((curves j).index:M) (curves j).phase (i:M) e)
          ((curves j).coordinate p) SM.dy)
    (hworldBoundary: ∀ p∈ frontier D,
      zaf (A₀.zao i e.symm F) SM.dy SM.dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n₀.vector p)≠ -normalize (zaf (A₀.zao i e.symm F)
        SM.dy SM.dy (zac (e (chart (i:M) p)))))
    (haFrontier: ∀ p∈ frontier D,a (zac (e (chart (i:M) p)))=0)
    (hpositive: ∀ j p,p∈ (curves j).carrier→ p∈ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p))
    (hVfrontier: ∀ p∈ frontier D,zac (e (chart (i:M) p)) ∉ V)
    (hσD: ∀ j,(zas (i:M) e).symm (x j)∈ E₀ ∩ D):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        (∀ j p,p∈ (curves j).carrier→ (curves j).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves j).second W p))∧
        (∀ p∈ E₀,p ∉ D→ N.vector p=A₀.zef W n₀.vector p)∧
        (∀ j,
          let H:=A₀.zao i e.symm W
          let κ:=zcu (zaq H SM.dx SM.dx)
            (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
          let p:=(zas (i:M) e).symm (x j)
          0 < zbs H (b (left j) (x j),c (left j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) κ∧
          0 < zbs H (b (right j) (x j),c (right j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) κ∧
          0 < zaf H (b (left j) (x j),c (left j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ sC (N.vector p)∧
          0 < zaf H (b (right j) (x j),c (right j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ sC (N.vector p))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
          ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,hextend⟩:=A₀.zXQ B hFiso n₀ houter
    curves hglobal i e he hi hD hDr hDs hDe hDw E₀ hE₀ hE₀f
    (fun j p=>(b j p,c j p)) (fun j=>(hb j).continuous.prodMk (hc j).continuous)
    hvector hworldBoundary hpositive (fun j p hp hpf=>
      hold j _ (hcurveChart j p hp (frontier_subset_closure hpf)) (haFrontier p hpf))
  intro ε hε ζ hζ
  let ε₀:=min ε (ρ/4)
  let ζ₀:=min ζ (ρ/4)
  have hε₀:0 < ε₀:=lt_min hε (by positivity)
  have hζ₀:0 < ζ₀:=lt_min hζ (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hlocal,hrest⟩:=
    data.ZA5 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes ε₀ hε₀ ζ₀ hζ₀
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hunit,hnormal,hcanonical,hνavoid,hνcross⟩:=hlocal
  obtain ⟨G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩:=hrest
  have hsmall:ε₀+z^8 < ρ:=by
    have hz8:z^8≤ z:=calc
      z^8=z*z^7:=by ring
      _≤ z*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
      _=z:=mul_one _
    have heps:ε₀≤ ρ/4:=min_le_right _ _
    have hzz:z < ρ/4:=hzζ.trans_le (min_le_right _ _)
    linarith
  have hGF₂:A₀.WB 1 2 ε₀ (G-F):=fun j=>(hGF j).zaH (by decide)
  obtain ⟨N,hNav,hNmatch⟩:=hextend G V₀ W hG hV₀ h hW ε₀ (z^8) hε₀.le
    (pow_nonneg hz.le _) hsmall hGF₂ hWV
    (fun p hp=>hVsupport p (by rwa [hsupport])) z U₀ hU₀ ν hν hunit hnormal
    (fun p hp=>hCU₀ ⟨e (chart (i:M) p),hDC p hp,rfl⟩)
    (fun p hp=>hcanonical _ (hCU₀ ⟨e (chart (i:M) p),hDC p (frontier_subset_closure hp),rfl⟩)
      (hVfrontier p hp))
    (fun j p hp hpD=>⟨(havoid j _ (hcurveChart j p hp (subset_closure hpD))).1,
      hνavoid j _ (hcurveChart j p hp (subset_closure hpD))⟩)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hdata,N,hNav,
    (fun p hp hpD=>(hNmatch p hp).2 hpD),?_,G,hG,?_,V₀,hV₀,hWV,hVouter,hVsupport⟩
  · intro j
    have hxT:x j∈ (zas (i:M) e).target:=by
      constructor
      · change zac.symm (x j)∈ e.target
        exact (hCS (hEC _ (hxE j))).2
      · change e.symm (zac.symm (x j))∈ (chart (i:M)).target
        have ha:=hactiveC _ (hEC _ (hxE j))
        by_contra hh
        simp only [SmoothingAtlas.zbk,indicator_of_notMem hh] at ha
        exact ha rfl
    have heq:sC (N.vector ((zas (i:M) e).symm (x j)))=ν (x j):=by
      rw [(hNmatch _ (hσD j).1).1 (hσD j).2,A₀.zAM]
      exact congrArg ν ((zas (i:M) e).right_inv hxT)
    dsimp only
    rw [heq]
    exact hνcross j
  · exact fun j=>(hGF j).mono_const (min_le_left _ _)
end zaI
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c d:zcb B)
lemma Zxl (A:SmoothingAtlas M)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {K:Set M} (hK:IsCompact K) (hKc:K ⊆ c.carrier) (hKd:K ⊆ d.carrier)
    (O:Set M) (hKO:K ⊆ closure O)
    (hpositive: ∀ p∈ K,0 < c.second F p ⬝ᵥ sC (n.vector p)∧
      0 < d.second F p ⬝ᵥ sC (n.vector p))
    (hcross: ∀ p∈ K,0 < c.crossing d F p∧0 < d.crossing c F p):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b a:ℝ,0≤ b→ 0≤ a→ b+a < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 a (W-V)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ K,
      (0 < c.second W p ⬝ᵥ sC (A.zef W n.vector p)∧
       0 < d.second W p ⬝ᵥ sC (A.zef W n.vector p))∧
      0 < c.crossing d W p∧0 < d.crossing c W p:=by
  have:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let Q:K→ JP.Base:=fun p=>c.phase (chart (c.index:M) p)
  have hQ:Continuous Q:=((chart (c.index:M)).trans c.phase).continuousOn.comp_continuous
    continuous_subtype_val (fun p=>c.source (hKc p.property))
  obtain ⟨S,hS,hQS,hSc,_⟩:=zax.zjM (isCompact_range hQ)
    isOpen_univ (subset_univ _)
  let P:=zAK (c.index:M) c.phase O
  have hP:=zNe (c.index:M) c.phase O
  have hu:Continuous (fun p:K=>d.zmH c p):=
    (d.Zuy c).comp_continuous continuous_subtype_val
      (fun p=>⟨hKd p.property,hKc p.property⟩)
  have hleft {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (p:K):=c.zu5 W (hKc p.property)
  have hright {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (p:K):=d.ZQx c hW (hKd p.property) (hKc p.property)
  have hrev {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (p:K):=d.ZPz c hW (hKd p.property) (hKc p.property)
  obtain ⟨ρ,hρ,hpres⟩:=A.Zpp B hF.1
    (IsSmoothIsometricImmersion.mfderiv_injective hF) n houter c.index c.inverse_smooth hS hSc
    continuous_subtype_val hQ O P (fun y hy=>(hP y hy).1) (fun y hy=>(hP y hy).2)
    (fun p:K=>hKO p.property)
    (fun p:K=>⟨zNd (c.index:M) c.phase O
      (c.source (hKc p.property)) (hKO p.property),hQS (mem_range_self p)⟩)
    (fun p:K=>B.zAP c.index c.phase c.smooth c.inverse_smooth hF
      (c.source (hKc p.property)) (c.active p (hKc p.property)))
    (v:=fun _=>dy) (w:=fun p:K=>d.zmH c p) continuous_const hu
    (fun p:K=>by
      have hh:=hpositive p p.property
      rw [hleft hF p,hright hF p] at hh
      exact hh)
    (fun p:K=>by
      have hh:=hcross p p.property
      rw [hrev hF p] at hh
      exact hh)
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV h hW b a hb ha hba hGF hWV hext p hp
  have hh:=hpres G V W hG hV hW.1 b a hb ha hba hGF hWV hext (⟨p,hp⟩:K)
  rw [hleft hW ⟨p,hp⟩,hright hW ⟨p,hp⟩,hrev hW ⟨p,hp⟩]
  exact hh
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM VF
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [Fintype ι]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zyj
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (curves:ι→ zcb B)
    {D:Set M} (hDr:interior (closure D)=D)
    {E:Set M} (hE:E.Finite)
    (hold: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
       0 < (curves k).second F p ⬝ᵥ sC (n.vector p))∧
      0 < (curves j).crossing (curves k) F p∧0 < (curves k).crossing (curves j) F p):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b a:ℝ,0≤ b→ 0≤ a→ b+a < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 a (W-V)→
      (∀ p ∉ closure D,V=ᶠ[𝓝 p] G)→ ∀ N:zct W,
      (∀ p∈ E,p ∉ D→ N.vector p=A.zef W n.vector p)→
      ∀ j k,j≠ k→ ∀ p∈ E,p ∉ D→ p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second W p ⬝ᵥ sC (N.vector p)∧
       0 < (curves k).second W p ⬝ᵥ sC (N.vector p))∧
      0 < (curves j).crossing (curves k) W p∧0 < (curves k).crossing (curves j) W p:=by
  classical
  let P:={q:ι × ι // q.1≠ q.2}
  let K:P→ Set M:=fun q=>{p | p∈ E∧p ∉ D∧
    p∈ (curves q.val.1).carrier∧p∈ (curves q.val.2).carrier}
  have hp (q:P):=(curves q.val.1).Zxl (curves q.val.2) A
    hF n houter (hE.subset (fun _ h=>h.1)).isCompact
    (show K q ⊆ (curves q.val.1).carrier from fun _ h=>h.2.2.1)
    (show K q ⊆ (curves q.val.2).carrier from fun _ h=>h.2.2.2)
    (closure D)ᶜ (by
      intro p hp
      rw [closure_compl,hDr]
      exact hp.2.1)
    (fun p hp=>(hold q.val.1 q.val.2 q.property p hp.1 hp.2.2.1 hp.2.2.2).1)
    (fun p hp=>(hold q.val.1 q.val.2 q.property p hp.1 hp.2.2.1 hp.2.2.2).2)
  choose r hr hpres using hp
  obtain ⟨ρ,hρ,_,hle⟩:=zgo r hr
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV h hW b a hb ha hba hGF hWV hext N hN j k hjk p hp hpD hpj hpk
  have hh:=hpres ⟨(j,k),hjk⟩ G V W hG hV h hW b a hb ha
    (hba.trans_le (hle ⟨(j,k),hjk⟩)) hGF hWV hext p ⟨hp,hpD,hpj,hpk⟩
  rw [hN p hp hpD]
  exact hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xk0:NormedAddCommGroup TF:=inferInstance
local instance Xk1:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XkY: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XkZ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xk2 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xk3 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma Xlt [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (data.A.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (data.A.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (data.A.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,data.A.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=data.A.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B:SmoothingAtlas M) (curves:ι→ zcb B)
    (n₀:zct F)
    (hglobal: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0∧
      sC (n₀.vector p)≠ -normalize ((curves j).second F p))
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,data.A.weight i p≠ 0)
    (E₀:Set M) (hE₀:E₀.Finite) (hE₀f:Disjoint E₀ (frontier D))
    (hsupport:data.A.zev i e K=closure D)
    (hDC: ∀ p∈ closure D,e (chart (i:M) p)∈ C)
    (hcurveChart: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      zac (e (chart (i:M) p))∈ Curves j)
    (hvector: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))=
        fderiv ℝ (zbS ((curves j).index:M) (curves j).phase (i:M) e)
          ((curves j).coordinate p) SM.dy)
    (hworldBoundary: ∀ p∈ frontier D,
      zaf (data.A.zao i e.symm F) SM.dy SM.dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n₀.vector p)≠ -normalize (zaf (data.A.zao i e.symm F)
        SM.dy SM.dy (zac (e (chart (i:M) p)))))
    (haFrontier: ∀ p∈ frontier D,a (zac (e (chart (i:M) p)))=0)
    (hpositive: ∀ j p,p∈ (curves j).carrier→ p∈ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p))
    (hVfrontier: ∀ p∈ frontier D,zac (e (chart (i:M) p)) ∉ V)
    (hσD: ∀ j,(zas (i:M) e).symm (x j)∈ E₀ ∩ D):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        (∀ j p,p∈ (curves j).carrier→ (curves j).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves j).second W p))∧
        (∀ p∈ E₀,p ∉ D→ N.vector p=data.A.zef W n₀.vector p)∧
        (∀ j,
          let H:=data.A.zao i e.symm W
          let κ:=zcu (zaq H SM.dx SM.dx)
            (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
          let p:=(zas (i:M) e).symm (x j)
          0 < zbs H (b (left j) (x j),c (left j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) κ∧
          0 < zbs H (b (right j) (x j),c (right j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) κ∧
          0 < zaf H (b (left j) (x j),c (left j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ sC (N.vector p)∧
          0 < zaf H (b (right j) (x j),c (right j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ sC (N.vector p))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
          ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,hextend⟩:=data.A.zXQ B hFiso n₀ data.outer_locally_one
    curves hglobal i e he hi hD hDr hDs hDe hDw E₀ hE₀ hE₀f
    (fun j p=>(b j p,c j p)) (fun j=>(hb j).continuous.prodMk (hc j).continuous)
    hvector hworldBoundary hpositive (fun j p hp hpf=>
      hold j _ (hcurveChart j p hp (frontier_subset_closure hpf)) (haFrontier p hpf))
  intro ε hε ζ hζ
  let ε₀:=min ε (ρ/4)
  let ζ₀:=min ζ (ρ/4)
  have hε₀:0 < ε₀:=lt_min hε (by positivity)
  have hζ₀:0 < ζ₀:=lt_min hζ (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hlocal,hrest⟩:=
    data.ZzL hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes ε₀ hε₀ ζ₀ hζ₀
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hunit,hnormal,hcanonical,hνavoid,hνcross⟩:=hlocal
  obtain ⟨G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩:=hrest
  have hsmall:ε₀+z^8 < ρ:=by
    have hz8:z^8≤ z:=calc
      z^8=z*z^7:=by ring
      _≤ z*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
      _=z:=mul_one _
    have heps:ε₀≤ ρ/4:=min_le_right _ _
    have hzz:z < ρ/4:=hzζ.trans_le (min_le_right _ _)
    linarith
  have hGF₂:data.A.WB 1 2 ε₀ (G-F):=fun j=>(hGF j).zaH (by decide)
  obtain ⟨N,hNav,hNmatch⟩:=hextend G V₀ W hG hV₀ h hW ε₀ (z^8) hε₀.le
    (pow_nonneg hz.le _) hsmall hGF₂ hWV
    (fun p hp=>hVsupport p (by rwa [hsupport])) z U₀ hU₀ ν hν hunit hnormal
    (fun p hp=>hCU₀ ⟨e (chart (i:M) p),hDC p hp,rfl⟩)
    (fun p hp=>hcanonical _ (hCU₀ ⟨e (chart (i:M) p),hDC p (frontier_subset_closure hp),rfl⟩)
      (hVfrontier p hp))
    (fun j p hp hpD=>⟨(havoid j _ (hcurveChart j p hp (subset_closure hpD))).1,
      hνavoid j _ (hcurveChart j p hp (subset_closure hpD))⟩)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hdata,N,hNav,
    (fun p hp hpD=>(hNmatch p hp).2 hpD),?_,G,hG,?_,V₀,hV₀,hWV,hVouter,hVsupport⟩
  · intro j
    have hxT:x j∈ (zas (i:M) e).target:=by
      constructor
      · change zac.symm (x j)∈ e.target
        exact (hCS (hEC _ (hxE j))).2
      · change e.symm (zac.symm (x j))∈ (chart (i:M)).target
        have ha:=hactiveC _ (hEC _ (hxE j))
        by_contra hh
        simp only [SmoothingAtlas.zbk,indicator_of_notMem hh] at ha
        exact ha rfl
    have heq:sC (N.vector ((zas (i:M) e).symm (x j)))=ν (x j):=by
      rw [(hNmatch _ (hσD j).1).1 (hσD j).2,data.A.zAM]
      exact congrArg ν ((zas (i:M) e).right_inv hxT)
    dsimp only
    rw [heq]
    exact hνcross j
  · exact fun j=>(hGF j).mono_const (min_le_left _ _)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xnu:NormedAddCommGroup TF:=inferInstance
local instance Xnv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xns: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xnt: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xnw (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xnx (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZAX [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=A₀.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type*} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B:SmoothingAtlas M) (curves:ι→ zcb B)
    (n₀:zct F)
    (hglobal: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0∧
      sC (n₀.vector p)≠ -normalize ((curves j).second F p))
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,A₀.weight i p≠ 0)
    (E₀:Set M) (hE₀:E₀.Finite) (hE₀f:Disjoint E₀ (frontier D))
    (hsupport:A₀.zev i e K=closure D)
    (hDC: ∀ p∈ closure D,e (chart (i:M) p)∈ C)
    (hcurveChart: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      zac (e (chart (i:M) p))∈ Curves j)
    (hvector: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))=
        fderiv ℝ (zbS ((curves j).index:M) (curves j).phase (i:M) e)
          ((curves j).coordinate p) SM.dy)
    (hworldBoundary: ∀ p∈ frontier D,
      zaf (A₀.zao i e.symm F) SM.dy SM.dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n₀.vector p)≠ -normalize (zaf (A₀.zao i e.symm F)
        SM.dy SM.dy (zac (e (chart (i:M) p)))))
    (haFrontier: ∀ p∈ frontier D,a (zac (e (chart (i:M) p)))=0)
    (hpositive: ∀ j p,p∈ (curves j).carrier→ p∈ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p))
    (hVfrontier: ∀ p∈ frontier D,zac (e (chart (i:M) p)) ∉ V)
    (hσD: ∀ j,(zas (i:M) e).symm (x j)∈ E₀ ∩ D)    (hinsideCover: ∀ p∈ E₀,p∈ D→ ∃ s,(zas (i:M) e).symm (x s)=p)
    (hglobalCross: ∀ j k,j≠ k→ ∀ p∈ E₀,
      p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p)∧
       0 < (curves k).second F p ⬝ᵥ sC (n₀.vector p))∧
      0 < (curves j).crossing (curves k) F p∧0 < (curves k).crossing (curves j) F p):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        (∀ j p,p∈ (curves j).carrier→ (curves j).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves j).second W p))∧
        ∀ j k,j≠ k→ ∀ p∈ E₀,p∈ (curves j).carrier→ p∈ (curves k).carrier→
          (0 < (curves j).second W p ⬝ᵥ sC (N.vector p)∧
           0 < (curves k).second W p ⬝ᵥ sC (N.vector p))∧
          0 < (curves j).crossing (curves k) W p∧0 < (curves k).crossing (curves j) W p:=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,houtside⟩:=A₀.Zyj B hFiso n₀
    houter curves hDr hE₀ hglobalCross
  have hsmall:0 < ρ/4:=by positivity
  obtain ⟨z,hz,hzρ,hz1,W,hW,hdata,N,hNav,hNout,hNcross,G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩:=
    data.ZA6 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes B curves n₀ hglobal hD hDr hDs hDe hDw E₀ hE₀ hE₀f
      hsupport hDC hcurveChart hvector hworldBoundary haFrontier hpositive hVfrontier hσD
      (ρ/4) hsmall (ρ/4) hsmall
  have hz8:z^8≤ z:=calc
    z^8=z*z^7:=by ring
    _≤ z*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
    _=z:=mul_one _
  have hsum:ρ/4+z^8 < ρ:=by linarith
  have hout:=houtside G V₀ W hG hV₀ h hW (ρ/4) (z^8) hsmall.le (pow_nonneg hz.le _)
    hsum (fun j=>(hGF j).zaH (by decide)) hWV
    (fun p hp=>hVsupport p (by rwa [hsupport])) N hNout
  have hsource (p:M) (hp:p∈ D):p∈ (zas (i:M) e).source:=
    ⟨hDs (subset_closure hp),hDe (subset_closure hp)⟩
  have hsecond (j:ι) (p:M) (hp:p∈ (curves j).carrier) (hpD:p∈ D):
      (curves j).second W p=zaf (A₀.zao i e.symm W)
        (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))
        (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))
        (zac (e (chart (i:M) p))):=by
    rw [(curves j).zGE A₀ i e he hi hW hp (hsource p hpD)
      (hDw p (subset_closure hpD)),← hvector j p hp (subset_closure hpD)]
  have hcrossing (j k:ι) (p:M) (hpj:p∈ (curves j).carrier)
      (hpk:p∈ (curves k).carrier) (hpD:p∈ D):=
    (curves j).zKe (curves k) A₀ i e he hi hW hpj hpk (hsource p hpD)
      (hDw p (subset_closure hpD))
  refine ⟨W,hW,hdata,N,hNav,?_⟩
  intro j k hjk p hpE hpj hpk
  by_cases hpD:p∈ D
  · obtain ⟨s,hsp⟩:=hinsideCover p hpE hpD
    have hxT:x s∈ (zas (i:M) e).target:=by
      constructor
      · change zac.symm (x s)∈ e.target
        exact (hCS (hEC _ (hxE s))).2
      · change e.symm (zac.symm (x s))∈ (chart (i:M)).target
        have hh:=hactiveC _ (hEC _ (hxE s))
        by_contra hn
        simp only [SmoothingAtlas.zbk,indicator_of_notMem hn] at hh
        exact hh rfl
    have hxp:zac (e (chart (i:M) p))=x s:=by
      rw [← hsp]
      exact (zas (i:M) e).right_inv hxT
    have hj:j=left s ∨ j=right s:=by
      apply honly s j
      rw [← hxp]
      exact hcurveChart j p hpj (subset_closure hpD)
    have hk:k=left s ∨ k=right s:=by
      apply honly s k
      rw [← hxp]
      exact hcurveChart k p hpk (subset_closure hpD)
    have hjk':=hcrossing j k p hpj hpk hpD
    have hkj':=hcrossing k j p hpk hpj hpD
    dsimp only at hjk' hkj'
    rw [← hvector j p hpj (subset_closure hpD),← hvector k p hpk (subset_closure hpD)] at hjk'
    rw [← hvector k p hpk (subset_closure hpD),← hvector j p hpj (subset_closure hpD)] at hkj'
    rw [hsecond j p hpj hpD,hsecond k p hpk hpD,hjk',hkj',hxp]
    have hs:=hNcross s
    dsimp only at hs
    rw [hsp] at hs
    rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact (hjk (hj.trans hk.symm)).elim
    · subst j; subst k
      exact ⟨⟨hs.2.2.1,hs.2.2.2⟩,hs.1,hs.2.1⟩
    · subst j; subst k
      exact ⟨⟨hs.2.2.2,hs.2.2.1⟩,hs.2.1,hs.1⟩
    · exact (hjk (hj.trans hk.symm)).elim
  · exact hout j k hjk p hpE hpD hpj hpk
end zaI
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
lemma zW8 {f df:ℝ→ ℝ} (hf:Continuous f)
    {K:Set ℝ} (hK:IsCompact K)
    (hd: ∀ t∈ K,HasDerivAt f (df t) t)
    (hn: ∀ t∈ K,f t=0→ df t≠ 0):
    (K ∩ {t | f t=0}).Finite:=by
  apply (hK.inter_right (isClosed_eq hf continuous_const)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  have he: ∀ᶠ s in 𝓝 t,s≠ t→ f s≠ 0:=by
    simpa only [mem_compl_iff,mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp ((hd t ht.1).eventually_ne (c:=0) (hn t ht.1 ht.2)))
  obtain ⟨U,hsub,hU,htU⟩:=mem_nhds_iff.mp he
  refine ⟨U,hU,?_⟩
  ext s
  constructor
  · rintro ⟨hsU,hsK,hs0⟩
    apply mem_singleton_iff.mpr
    by_contra hst
    exact hsub hsU hst hs0
  · rintro rfl
    exact ⟨htU,ht⟩
lemma zDL {u v w:ℝ→ zaS} {L t:ℝ} {ell:zaS}
    (hu:HasDerivAt u (v t) t) (hv:HasDerivAt v (w t) t):
    HasDerivAt (fun s=>zgK u v L s ell)
      (zg0 u v w L t ell) t:=by
  have hu1:HasDerivAt (fun s=>(u s).1) (v t).1 t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2:HasDerivAt (fun s=>(u s).2) (v t).2 t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1:HasDerivAt (fun s=>(v s).1) (w t).1 t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2:HasDerivAt (fun s=>(v s).2) (w t).2 t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hh:=(((hu1.const_mul L).const_add ell.1).mul hv1).add
    (((hu2.const_mul L).const_add ell.2).mul hv2)
  refine hh.congr_deriv ?_
  dsimp [zg0]
  ring
lemma Zyp
    (u v w:ℝ→ zaS) (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v)
    (hdu: ∀ t,HasDerivAt u (v t) t) (hdv: ∀ t,HasDerivAt v (w t) t)
    (L:ℝ) (ell:zaS) {K:Set ℝ} (hK:IsCompact K)
    (hregular: ∀ t∈ K,v t≠ 0)
    (hnondeg: ∀ t,v t≠ 0→ zgK u v L t ell=0→
      zg0 u v w L t ell≠ 0):
    (K ∩ {t | zgK u v L t ell=0}).Finite:=by
  apply zW8 (df:=fun t=>zg0 u v w L t ell)
    (by dsimp [zgK]; fun_prop) hK
  · intro t _
    exact zDL (hdu t) (hdv t)
  · intro t ht hz
    exact hnondeg t (hregular t ht) hz
end SR.zai
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR.zai
local instance XdD:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
public def zEs (u v w:ℝ→ zaS) (L:ℝ) (K:Set ℝ):Set zaS:=
  {ell | ∀ t∈ K,zgK u v L t ell=0→
    zg0 u v w L t ell≠ 0}
lemma ZAb (u v w:ℝ→ zaS) (L:ℝ)
    (hu:Continuous u) (hv:Continuous v) (hw:Continuous w)
    {K:Set ℝ} (hK:IsCompact K):IsOpen (zEs u v w L K):=by
  rw [isOpen_iff_mem_nhds]
  intro ell hell
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  let F:zaS × ℝ→ zaS:=fun z=>
    (zgK u v L z.2 z.1,zg0 u v w L z.2 z.1)
  have hF:Continuous F:=by
    dsimp [F,zgK,zg0]
    fun_prop
  have hne:F (ell,t)≠ 0:=by
    intro he
    have hv0:zgK u v L t ell=0:=congrArg Prod.fst he
    have ha0:zg0 u v w L t ell=0:=congrArg Prod.snd he
    exact hell t ht hv0 ha0
  filter_upwards [hF.continuousAt.eventually_ne hne] with z hz
  intro hv0 ha0
  apply hz
  exact Prod.ext hv0 ha0
lemma ZAa
    (u v w:ℝ→ zaS) (L:ℝ) (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v)
    (hdu: ∀ t,HasDerivAt u (v t) t) (hdv: ∀ t,HasDerivAt v (w t) t)
    (K:Set ℝ) (hregular: ∀ t∈ K,v t≠ 0):
    Dense (zEs u v w L K):=by
  have hnull:volume (zEs u v w L K)ᶜ=0:=by
    apply measure_mono_null _ (zVj u v w hu hv hdu hdv L)
    intro ell hell
    change ¬ (∀ t∈ K,zgK u v L t ell=0→
      zg0 u v w L t ell≠ 0) at hell
    push Not at hell
    obtain ⟨t,ht,hcrit,hdeg⟩:=hell
    exact ⟨t,hregular t ht,hcrit,hdeg⟩
  apply Measure.dense_of_ae (μ:=(volume:Measure zaS))
  rw [ae_iff]
  exact hnull
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
lemma ZMJ {u:ℝ→ zaS} {v ell:zaS}
    {L t:ℝ} (hu:HasDerivAt u v t):
    HasDerivAt (fun s=>zec ell L (u s))
      ((ell.1+L*(u t).1)*v.1+(ell.2+L*(u t).2)*v.2) t:=by
  have hd:=(zDm ell L (u t)).comp_hasDerivAt t hu
  refine hd.congr_deriv ?_
  simp only [zg6,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
lemma ZdM (u:ℝ→ zaS) (hu:ContDiff ℝ ∞ u)
    (ell:zaS) (L:ℝ):
    deriv (fun s=>zec ell L (u s))=
      fun t=>zgK u (deriv u) L t ell:=by
  funext t
  exact (ZMJ (ell:=ell) (L:=L)
    ((hu.differentiable (by simp) t).hasDerivAt)).deriv
lemma Xiv {α:Type*} [Countable α]
    (u:α→ ℝ→ zaS) (hu: ∀ a,ContDiff ℝ ∞ (u a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a))
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0) (L:α→ ℝ)
    (U:Set zaS) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,∀ a,
      (K a ∩ {t | deriv (fun s=>zec ell (L a) (u a s)) t=0}).Finite∧
      ∀ t∈ K a,deriv (fun s=>zec ell (L a) (u a s)) t=0→
        deriv (deriv (fun s=>zec ell (L a) (u a s))) t≠ 0:=by
  let v:=fun a=>deriv (u a)
  let w:=fun a=>deriv (v a)
  have hv: ∀ a,ContDiff ℝ ∞ (v a):=fun a=>(contDiff_infty_iff_deriv.mp (hu a)).2
  have hdu: ∀ a t,HasDerivAt (u a) (v a t) t:=fun a t=>
    ((hu a).differentiable (by simp) t).hasDerivAt
  have hdv: ∀ a t,HasDerivAt (v a) (w a t) t:=fun a t=>
    ((hv a).differentiable (by simp) t).hasDerivAt
  obtain ⟨ell,hell,hn⟩:=ZwC u v w hu hv hdu hdv L U hU hne
  refine ⟨ell,hell,fun a=> ?_⟩
  have hfirst:=ZdM (u a) (hu a) ell (L a)
  have hsecond:deriv (deriv (fun s=>zec ell (L a) (u a s)))=
      fun t=>zg0 (u a) (v a) (w a) (L a) t ell:=by
    rw [hfirst]
    funext t
    exact (zDL (L:=L a) (ell:=ell) (hdu a t) (hdv a t)).deriv
  constructor
  · simpa only [hfirst] using Zyp (u a) (v a) (w a)
      (hu a) (hv a) (hdu a) (hdv a) (L a) ell (hK a) (hregular a) (hn a)
  · intro t ht hc
    rw [hsecond]
    apply hn a t (hregular a t ht)
    simpa only [hfirst] using hc
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
lemma Zwo
    (index:α→ ι) (u:α→ ℝ→ zaS) (hu: ∀ a,ContDiff ℝ ∞ (u a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a))
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0) (L:α→ ℝ)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (A B:κ→ zaS→L[ℝ] zaS)
    (hA: ∀ k,RM.zbJ (A k)≠ 0) (hB: ∀ k,RM.zbJ (B k)≠ 0)
    (offset₁ offset₂:κ→ zaS)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ a,(K a ∩ {t | deriv (fun s=>
        zec (ell (index a)) (L a) (u a s)) t=0}).Finite)∧
      (∀ a t,t∈ K a→ deriv (fun s=>
        zec (ell (index a)) (L a) (u a s)) t=0→
          deriv (deriv (fun s=>
            zec (ell (index a)) (L a) (u a s))) t≠ 0)∧
      (∀ k,zde (RM.zc6 (A k) (ell (first k)+offset₁ k))
        (RM.zc6 (B k) (ell (second k)+offset₂ k))≠ 0):=by
  let v:=fun a=>deriv (u a)
  let w:=fun a=>deriv (v a)
  have hv: ∀ a,ContDiff ℝ ∞ (v a):=fun a=>(contDiff_infty_iff_deriv.mp (hu a)).2
  have hw: ∀ a,ContDiff ℝ ∞ (w a):=fun a=>(contDiff_infty_iff_deriv.mp (hv a)).2
  have hdu: ∀ a t,HasDerivAt (u a) (v a t) t:=fun a t=>
    ((hu a).differentiable (by simp) t).hasDerivAt
  have hdv: ∀ a t,HasDerivAt (v a) (w a t) t:=fun a t=>
    ((hv a).differentiable (by simp) t).hasDerivAt
  let O:Sum α κ→ Set (ι→ zaS)
    | .inl a=>(fun ell=>ell (index a)) ⁻¹'
        zEs (u a) (v a) (w a) (L a) (K a)
    | .inr k=>{ell | zde (RM.zc6 (A k) (ell (first k)+offset₁ k))
        (RM.zc6 (B k) (ell (second k)+offset₂ k))≠ 0}
  have ho: ∀ s,IsOpen (O s):=by
    intro s
    cases s with
    | inl a=>
        exact (ZAb (u a) (v a) (w a) (L a)
        (hu a).continuous (hv a).continuous (hw a).continuous (hK a)).preimage
          (show Continuous (fun ell:ι→ zaS=>ell (index a)) from continuous_apply (index a))
    | inr k=>
        exact (zYy (hdistinct k) (A k) (B k)
          (hA k) (hB k) (offset₁ k) (offset₂ k)).1
  have hd: ∀ s,Dense (O s):=by
    intro s
    cases s with
    | inl a=>
        exact (ZAa (u a) (v a) (w a) (L a)
        (hu a) (hv a) (hdu a) (hdv a) (K a) (hregular a)).preimage
          ((ContinuousLinearMap.proj (index a):(ι→ zaS)→L[ℝ] zaS).isOpenMap
            (ZIL (index a)))
    | inr k=>
        exact (zYy (hdistinct k) (A k) (B k)
          (hA k) (hB k) (offset₁ k) (offset₂ k)).2
  obtain ⟨ell,hell,he⟩:=(dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  have hn (a:α): ∀ t∈ K a,zgK (u a) (v a) (L a) t (ell (index a))=0→
      zg0 (u a) (v a) (w a) (L a) t (ell (index a))≠ 0:=
    mem_iInter.mp he (Sum.inl a)
  have hfirst (a:α):=ZdM (u a) (hu a) (ell (index a)) (L a)
  have hsecond (a:α):deriv (deriv (fun s=>
      zec (ell (index a)) (L a) (u a s)))=
      fun t=>zg0 (u a) (v a) (w a) (L a) t (ell (index a)):=by
    rw [hfirst]
    funext t
    exact (zDL (L:=L a) (ell:=ell (index a))
      (hdu a t) (hdv a t)).deriv
  refine ⟨ell,hell,?_,?_,?_⟩
  · intro a
    rw [hfirst]
    exact zW8
      (df:=fun t=>zg0 (u a) (v a) (w a) (L a) t (ell (index a)))
      (by
        have huc:=(hu a).continuous
        have hvc:Continuous (deriv (u a)):=(hv a).continuous
        dsimp [zgK]
        fun_prop) (hK a)
      (fun t _=>zDL (hdu a t) (hdv a t)) (hn a)
  · intro a t ht hc
    rw [hsecond]
    apply hn a t ht
    simpa only [hfirst] using hc
  · intro k
    exact mem_iInter.mp he (Sum.inr k)
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR.zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
public def zfG (q:M) (ell:zaS) (L:ℝ):M→ ℝ:=
  zce ell L (ccV q q) ∘ ccV q
lemma Zwj
    (center:ι→ M) (L:ι→ ℝ) (index:α→ ι)
    (u:α→ ℝ→ zaS) (hu: ∀ a,ContDiff ℝ ∞ (u a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a))
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (base point:κ→ M)
    (hbase: ∀ k,point k∈ (ccV (base k)).source)
    (hfirst: ∀ k,point k∈ (ccV (center (first k))).source)
    (hsecond: ∀ k,point k∈ (ccV (center (second k))).source)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ a,(K a ∩ {t | deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0}).Finite)∧
      (∀ a t,t∈ K a→ deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0→
        deriv (deriv (fun s=>zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s))) t≠ 0)∧
      (∀ k,zde
        (zaz (zfG (center (first k)) (ell (first k)) (L (first k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))
        (zaz (zfG (center (second k)) (ell (second k)) (L (second k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))≠ 0):=by
  let c:ι→ zaS:=fun i=>ccV (center i) (center i)
  let A:κ→ zaS→L[ℝ] zaS:=fun k=>
    fderiv ℝ (zbL (center (first k)) (base k)) (ccV (base k) (point k))
  let B:κ→ zaS→L[ℝ] zaS:=fun k=>
    fderiv ℝ (zbL (center (second k)) (base k)) (ccV (base k) (point k))
  have hA (k:κ):zbJ (A k)≠ 0:=zzk _ _
    (znM _ _ (hbase k) (hfirst k))
  have hB (k:κ):zbJ (B k)≠ 0:=zzk _ _
    (znM _ _ (hbase k) (hsecond k))
  have hur (a:α):ContDiff ℝ ∞ (fun t=>u a t-c (index a)):=(hu a).sub contDiff_const
  have hr: ∀ a t,t∈ K a→ deriv (fun t=>u a t-c (index a)) t≠ 0:=by
    intro a t ht
    simpa only [deriv_sub_const] using hregular a t ht
  obtain ⟨ell,hell,he,hn,hcross⟩:=Zwo index
    (fun a t=>u a t-c (index a)) hur K hK hr (fun a=>L (index a))
    first second hdistinct A B hA hB
    (fun k=>L (first k) • (ccV (center (first k)) (point k)-c (first k)))
    (fun k=>L (second k) • (ccV (center (second k)) (point k)-c (second k))) U hU hne
  refine ⟨ell,hell,he,hn,?_⟩
  intro k
  simp only [zfG]
  rw [zQV _ _ _ _ _ (hbase k) (hfirst k),
    zQV _ _ _ _ _ (hbase k) (hsecond k)]
  exact hcross k
end SR.zai
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zg5 (q p:M):
    zas q (OpenPartialHomeomorph.refl JP.Base) p=ccV q p:=rfl
lemma Zg6 (q:M) (x:SM.Base):
    (zas q (OpenPartialHomeomorph.refl JP.Base)).symm x=
      (ccV q).symm x:=by
  simp [Zg7,FS.chart,zoP,
    zdn,pM,zac,za9]
lemma zPl (q:M):
    (zas q (OpenPartialHomeomorph.refl JP.Base)).source=
      (ccV q).source:=by
  simp [zas,FS.chart,ccV]
lemma ZTn (q:M) (F:M→ Space):
    zqZ q (OpenPartialHomeomorph.refl JP.Base) F=zaG F q:=by
  funext x
  simp only [zqZ,Function.comp_apply,Zg6,
    zoP]
  rfl
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zPn (p q:M)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {a:M} (hp:a∈ (zas p e).source)
    (hq:a∈ (zas q f).source):
    Function.Injective (fderiv ℝ (zbS p e q f) (zas p e a)):=by
  have hh:=zG1 p q p e f e hi hf hfi he hp hq hp
  rw [zG2 p e ((zas p e).map_source hp)] at hh
  intro v w hvw
  have hv:=congrArg (fun L:Base→L[ℝ] Base=>L v) hh
  have hw:=congrArg (fun L:Base→L[ℝ] Base=>L w) hh
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] at hv hw
  exact hv.trans ((congrArg (fderiv ℝ (zbS q f p e)
    (zas q f a)) hvw).trans hw.symm)
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open SM RM zbh zai
namespace zai
public def zwx (L:Base→L[ℝ] Base):Base:=((L dx).1,(L dy).1)
lemma zXl (L:Base→L[ℝ] Base) (v:Base):
    za5 (zwx L) v=(L v).1:=by
  have hv:v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
  conv_rhs=>rw [hv]
  simp only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  change (L dx).1*v.1 + (L dy).1*v.2=_
  ring
lemma ZIx {T:Base→ Base} {x:Base} (hT:DifferentiableAt ℝ T x):
    zaz (Prod.fst ∘ T) x=zwx (fderiv ℝ T x):=by
  have hd:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hT.hasFDerivAt).fderiv
  change fderiv ℝ (Prod.fst ∘ T) x=_ at hd
  rw [zaz,hd]
  rfl
end zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZI6 (q₀ q₁ q₂:M)
    (e₀ e₁ e₂:OpenPartialHomeomorph JP.Base JP.Base)
    (he₀:ContDiff ℝ ∞ e₀) (hi₀:ContDiff ℝ ∞ e₀.symm)
    (he₁:ContDiff ℝ ∞ e₁) (hi₁:ContDiff ℝ ∞ e₁.symm)
    (he₂:ContDiff ℝ ∞ e₂)
    {p:M} (h₀:p∈ (zas q₀ e₀).source)
    (h₁:p∈ (zas q₁ e₁).source)
    (h₂:p∈ (zas q₂ e₂).source)
    (hcross:zde
      (zwx (fderiv ℝ (zbS q₀ e₀ q₁ e₁) (zas q₀ e₀ p)))
      (zwx (fderiv ℝ (zbS q₀ e₀ q₂ e₂) (zas q₀ e₀ p)))≠ 0):
    (fderiv ℝ (zbS q₁ e₁ q₂ e₂) (zas q₁ e₁ p) dy).1≠ 0:=by
  let L₀₁:=fderiv ℝ (zbS q₀ e₀ q₁ e₁) (zas q₀ e₀ p)
  let L₀₂:=fderiv ℝ (zbS q₀ e₀ q₂ e₂) (zas q₀ e₀ p)
  let L₁₀:=fderiv ℝ (zbS q₁ e₁ q₀ e₀) (zas q₁ e₁ p)
  let v:=L₁₀ dy
  have hv:v≠ 0:=by
    have hI:=zPn q₁ q₀ e₁ e₀ he₁ hi₁ he₀ hi₀ h₁ h₀
    intro hz
    have hh:(dy:Base)=0:=hI (hz.trans (map_zero _).symm)
    exact (show (dy:Base)≠ 0 by simp [dy]) hh
  have hid:=zG1 q₁ q₀ q₁ e₁ e₀ e₁ hi₁ he₀ hi₀ he₁ h₁ h₀ h₁
  rw [zG2 q₁ e₁ ((zas q₁ e₁).map_source h₁)] at hid
  have hv₁:za5 (zwx L₀₁) v=0:=by
    rw [zXl]
    have hh:=congrArg (fun L:Base→L[ℝ] Base=>(L dy).1) hid
    exact hh.symm
  have hn:=ZIE hcross hv hv₁
  rw [zXl] at hn
  have hc:=zG1 q₁ q₀ q₂ e₁ e₀ e₂ hi₁ he₀ hi₀ he₂ h₁ h₀ h₂
  rw [hc]
  exact hn
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma ZIS (q r:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (phi:M→ ℝ) (hphi: ∀ p,(zas r e p).1=phi p):
    Prod.fst ∘ zbS q (OpenPartialHomeomorph.refl JP.Base) r e=
      phi ∘ (ccV q).symm:=by
  funext x
  change (zas r e
    ((zas q (OpenPartialHomeomorph.refl JP.Base)).symm x)).1=_
  rw [Zg6,hphi]
  rfl
lemma Zcg (q r:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (phi:M→ ℝ)
    (hphi: ∀ p,(zas r e p).1=phi p)
    {p:M} (hq:p∈ (ccV q).source)
    (hr:p∈ (zas r e).source):
    zwx
      (fderiv ℝ (zbS q (OpenPartialHomeomorph.refl JP.Base) r e)
        (ccV q p))=
      zaz (phi ∘ (ccV q).symm) (ccV q p):=by
  have hq':p∈ (zas q (OpenPartialHomeomorph.refl JP.Base)).source:=by
    rwa [zPl]
  have hs:=zs2 q r (OpenPartialHomeomorph.refl JP.Base) e hq' hr
  have ht:=((zq0 q (OpenPartialHomeomorph.refl JP.Base)
    contDiff_id r e he) _ hs).contDiffAt
      ((zbS q (OpenPartialHomeomorph.refl JP.Base) r e).open_source.mem_nhds hs)
  have hh:=ZIx (ht.differentiableAt (by simp))
  rw [ZIS q r e phi hphi] at hh
  exact hh.symm
omit [IsManifold pM ∞ M] in
lemma zRM (q:M) (ell:Base) (L:ℝ)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he: ∀ x,(zac (e x)).1=
      zce ell L (ccV q q) (zac x)) (p:M):
    (zas q e p).1=zfG q ell L p:=by
  rw [zG0,he]
  rfl
 theorem generic_phase_crossing_first_nonzero (q q₁ q₂:M)
    (e₁ e₂:OpenPartialHomeomorph JP.Base JP.Base)
    (he₁:ContDiff ℝ ∞ e₁) (hi₁:ContDiff ℝ ∞ e₁.symm)
    (he₂:ContDiff ℝ ∞ e₂)
    (phi₁ phi₂:M→ ℝ)
    (hphi₁: ∀ p,(zas q₁ e₁ p).1=phi₁ p)
    (hphi₂: ∀ p,(zas q₂ e₂ p).1=phi₂ p)
    {p:M} (hq:p∈ (ccV q).source)
    (h₁:p∈ (zas q₁ e₁).source)
    (h₂:p∈ (zas q₂ e₂).source)
    (hcross:zde
      (zaz (phi₁ ∘ (ccV q).symm) (ccV q p))
      (zaz (phi₂ ∘ (ccV q).symm) (ccV q p))≠ 0):
    (fderiv ℝ (zbS q₁ e₁ q₂ e₂) (zas q₁ e₁ p) dy).1≠ 0:=by
  apply ZI6 q q₁ q₂
    (OpenPartialHomeomorph.refl JP.Base) e₁ e₂
    contDiff_id contDiff_id he₁ hi₁ he₂
    (by rwa [zPl]) h₁ h₂
  rw [Zg5,
    Zcg q q₁ e₁ he₁ phi₁ hphi₁ hq h₁,
    Zcg q q₂ e₂ he₂ phi₂ hphi₂ hq h₂]
  exact hcross
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace SR.FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {B:SmoothingAtlas M}
namespace zcb
lemma Zuz (c d:zcb B)
    (q:M) (phi psi:M→ ℝ)
    (hc: ∀ p,(zas (c.index:M) c.phase p).1=phi p)
    (hd: ∀ p,(zas (d.index:M) d.phase p).1=psi p)
    {p:M} (hq:p∈ (ccV q).source)
    (hp:p∈ c.carrier) (hps:p∈ (zas (d.index:M) d.phase).source)
    (hind:zde
      (zaz (phi ∘ (ccV q).symm) (ccV q p))
      (zaz (psi ∘ (ccV q).symm) (ccV q p))≠ 0):
    (c.zmH d p).1≠ 0:=
  generic_phase_crossing_first_nonzero q (c.index:M) (d.index:M)
    c.phase d.phase c.smooth c.inverse_smooth d.smooth
    phi psi hc hd hq (c.source hp) hps hind
end zcb
lemma Zyb {σ:Type*} [Fintype σ]
    (v w:σ→ Base):
    ∃ L:ℝ,0≤ L∧ ∀ j,|(v j).2/(v j).1| ≤ L∧ |(w j).2/(w j).1| ≤ L:=by
  classical
  let L:= ∑ j,(|(v j).2/(v j).1| + |(w j).2/(w j).1|)
  have hnon (j:σ):0≤ |(v j).2/(v j).1| + |(w j).2/(w j).1| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨L,Finset.sum_nonneg (fun j _=>hnon j),?_⟩
  intro j
  have hj: |(v j).2/(v j).1| + |(w j).2/(w j).1| ≤ L:=
    Finset.single_le_sum (fun k _=>hnon k) (Finset.mem_univ j)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hj,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hj⟩
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Ze6 (q r:M) (hqr:q=r)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (hfe: ∀ x,f x=e x) {p:M} (hp:p∈ (zas q e).source):
    fderiv ℝ (zbS q e r f) (zas q e p)=
      ContinuousLinearMap.id ℝ Base:=by
  have hfun:(zbS q e r f:Base→ Base)=zbS q e q e:=by
    funext x
    change zas r f ((zas q e).symm x)=
      zas q e ((zas q e).symm x)
    simp only [zG0,hfe,← hqr]
  rw [hfun]
  exact zG2 q e ((zas q e).map_source hp)
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
public def inPhase (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (K:Set M):Set Base:=(zas q e) '' (c.carrier ∩ K)
omit [CompactSpace M] in
lemma zYs (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set M} (hK:IsCompact K) (hKs:K ⊆ (zas q e).source):
    IsCompact (c.inPhase q e K):=
  (c.compact.inter hK).image_of_continuousOn
    ((zas q e).continuousOn.mono (fun _ hp=>hKs hp.2))
omit [CompactSpace M] [T2Space M] in
lemma ZAT (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set M} (hKs:K ⊆ (zas q e).source):
    c.inPhase q e K ⊆ (zbS (c.index:M) c.phase q e).target:=by
  rintro _ ⟨p,hp,rfl⟩
  change zas q e p∈
    ((zas (c.index:M) c.phase).symm.trans (zas q e)).target
  refine ⟨(zas q e).map_source (hKs hp.2),?_⟩
  change (zas q e).symm (zas q e p)∈
    (zas (c.index:M) c.phase).source
  rw [(zas q e).left_inv (hKs hp.2)]
  exact c.source hp.1
omit [CompactSpace M] [T2Space M] in
lemma Zsg (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {p:M} (hp:p∈ c.carrier):
    zbS (c.index:M) c.phase q e (c.coordinate p)=zas q e p:=by
  change zas q e ((zas (c.index:M) c.phase).symm
    ((zas (c.index:M) c.phase) p))=_
  rw [(zas (c.index:M) c.phase).left_inv (c.source hp)]
omit [CompactSpace M] in
lemma ZAS (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {K:Set M} (hK:IsCompact K) (hKs:K ⊆ (zas q e).source):
    ∃ b d:Base→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ d∧
      (∀ x∈ c.inPhase q e K,b x≠ 0 ∨ d x≠ 0)∧
      ∀ p∈ c.carrier ∩ K,
        (b (zas q e p),d (zas q e p))=
          fderiv ℝ (zbS (c.index:M) c.phase q e) (c.coordinate p) dy:=by
  let T:=zbS (c.index:M) c.phase q e
  obtain ⟨v,hv,hspec⟩:=Zp2 T
    (zq0 (c.index:M) c.phase c.inverse_smooth q e he)
    (zq0 q e hi (c.index:M) c.phase c.smooth)
    (c.zYs q e hK hKs) (c.ZAT q e hKs)
  refine ⟨fun x=>(v x).1,fun x=>(v x).2,hv.fst,hv.snd,?_,?_⟩
  · intro x hx
    by_contra hh
    push Not at hh
    exact (hspec x hx).2 (Prod.ext hh.1 hh.2)
  · intro p hp
    change v (zas q e p)=_
    have hx:zas q e p∈ c.inPhase q e K:=mem_image_of_mem _ hp
    rw [(hspec _ hx).1]
    have hxt:c.coordinate p∈ T.source:=by
      refine ⟨(zas (c.index:M) c.phase).map_source (c.source hp.1),?_⟩
      change (zas (c.index:M) c.phase).symm
        ((zas (c.index:M) c.phase) p)∈ (zas q e).source
      rw [(zas (c.index:M) c.phase).left_inv (c.source hp.1)]
      exact hKs hp.2
    rw [← c.Zsg q e hp.1,T.left_inv hxt]
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {A B:SmoothingAtlas M} {i:A.centers}
  {e:OpenPartialHomeomorph JP.Base JP.Base}
  {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
namespace zjg
variable (d:zjg A i e F amp phi D)
omit [T2Space M] in
lemma zJ0 {p:M} (hp:p∈ closure D):
    zac.symm (zas (i:M) e p)∈ d.compactSet:=by
  change zac.symm (zac (e (chart (i:M) p)))∈ _
  rw [zac.symm_apply_apply]
  exact d.closed_coordinates p hp
omit [T2Space M] in
lemma zUE {p:M} (hp:p∈ closure D):
    zas (i:M) e p∈ d.region:=by
  apply d.window_region
  refine ⟨zac.symm (zas (i:M) e p),?_,zac.apply_symm_apply _⟩
  exact subset_closure (d.support_window (d.zJ0 hp))
public def curve (_d:zjg A i e F amp phi D) (c:zcb B):Set Base:=c.inPhase (i:M) e (closure D)
lemma ZtF (c:zcb B):IsCompact (d.curve c):=
  c.zYs (i:M) e isClosed_closure.isCompact d.source_closed
omit [T2Space M] in
lemma ZtL (c:zcb B):d.curve c ⊆ d.region:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zUE hp.2
omit [T2Space M] in
lemma ZtG (c:zcb B):
    ∀ x∈ d.curve c,zac.symm x∈ d.compactSet:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zJ0 hp.2
lemma ZtE (c:zcb B):
    ∃ b k:Base→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ k∧
      (∀ x∈ d.curve c,b x≠ 0 ∨ k x≠ 0)∧
      ∀ p∈ c.carrier ∩ closure D,
        (b (zas (i:M) e p),k (zas (i:M) e p))=
          fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy:=
  c.ZAS (i:M) e d.zgP d.inverse_smooth
    isClosed_closure.isCompact d.source_closed
public def zzV (_d:zjg A i e F amp phi D) (E:Set M):Set Base:=(zas (i:M) e) '' (E ∩ D)
omit [T2Space M] in
lemma ZBB {E:Set M} (hE:E.Finite):(d.zzV E).Finite:=
  (hE.inter_of_left D).image _
omit [T2Space M] in
lemma ZBC (E:Set M): ∀ x∈ d.zzV E,0 < d.amplitude x:=by
  rintro x ⟨p,hp,rfl⟩
  exact (d.amplitude_positive _).mpr ⟨p,hp.2,rfl⟩
omit [T2Space M] in
lemma ZBD (E:Set M):d.zzV E ⊆ d.region:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zUE (subset_closure hp.2)
omit [T2Space M] in
lemma ZBA (E:Set M):
    ∀ x∈ d.zzV E,zac.symm x∈ d.compactSet:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zJ0 (subset_closure hp.2)
end zjg
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {A B:SmoothingAtlas M} {i:A.centers}
  {e:OpenPartialHomeomorph JP.Base JP.Base}
  {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
namespace zjg
variable (d:zjg A i e F amp phi D)
omit [T2Space M] in
include d in
lemma Ztt (c₀:zcb B)
    (hi:(i:M)=(c₀.index:M)) (he: ∀ x,e x=c₀.phase x)
    {g:SmoothMetric M} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hp:p∈ c₀.carrier) (hpD:p∈ closure D):
    c₀.second F p=zaf (A.zao i e.symm F) dy dy
      (zas (i:M) e p):=by
  have hs:=c₀.zGE A i e d.zgP d.inverse_smooth hF hp
    (d.source_closed hpD) (d.active_closed p hpD)
  have ht:=Ze6 (c₀.index:M) (i:M) hi.symm c₀.phase e he (c₀.source hp)
  change fderiv ℝ (zbS (c₀.index:M) c₀.phase (i:M) e)
    (c₀.coordinate p)=ContinuousLinearMap.id ℝ Base at ht
  dsimp only at hs
  rw [ht,ContinuousLinearMap.id_apply] at hs
  exact hs
omit [T2Space M] in
lemma ZYi (c:zcb B) (hD:IsOpen D)
    {p:M} (hp:p∈ c.carrier ∩ closure D)
    (ha:d.amplitude (zas (i:M) e p)=0):p∈ frontier D:=by
  refine ⟨hp.2,?_⟩
  rw [hD.interior_eq]
  intro hpin
  have hpos:=(d.amplitude_positive _).mpr ⟨p,hpin,rfl⟩
  rw [ha] at hpos
  exact lt_irrefl _ hpos
omit [T2Space M] in
lemma ZGU (c₀ c:zcb B)
    (hi:(i:M)=(c₀.index:M)) (he: ∀ x,e x=c₀.phase x)
    (hD:IsOpen D) (hfront:c₀.carrier=frontier D)
    {g:SmoothMetric M} (hF:IsSmoothIsometricImmersion M g F)
    (b k:Base→ ℝ)
    (hv: ∀ p∈ c.carrier ∩ closure D,
      (b (zas (i:M) e p),k (zas (i:M) e p))=
        fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy)
    (hpositive: ∀ p∈ c.carrier ∩ frontier D,0 < c₀.crossing c F p):
    ∀ x∈ d.curve c,d.amplitude x=0→
      0 < zbs (A.zao i e.symm F) dy (b x,k x) x
        (zcu (zaq (A.zao i e.symm F) dx dx)
          (zaq (A.zao i e.symm F) dx dy)
          (zaq (A.zao i e.symm F) dy dy) x):=by
  rintro x ⟨p,hp,rfl⟩ ha
  have hpf:=d.ZYi c hD hp ha
  have hp₀:p∈ c₀.carrier:=hfront.symm ▸ hpf
  have hcross:=c₀.zKe c A i e d.zgP d.inverse_smooth hF hp₀ hp.1
    (d.source_closed hp.2) (d.active_closed p hp.2)
  have ht:=Ze6 (c₀.index:M) (i:M) hi.symm c₀.phase e he (c₀.source hp₀)
  change fderiv ℝ (zbS (c₀.index:M) c₀.phase (i:M) e)
    (c₀.coordinate p)=ContinuousLinearMap.id ℝ Base at ht
  dsimp only at hcross
  rw [ht,ContinuousLinearMap.id_apply,← hv p hp] at hcross
  have hc:=hpositive p ⟨hp.1,hpf⟩
  rw [hcross] at hc
  exact hc
end zjg
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zbh SM RM zai VF
local instance XuL:NormedAddCommGroup TF:=inferInstance
local instance XuM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XuJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XuK: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XuN (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XuO (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zjg
variable {A:SmoothingAtlas M} {i:A.centers}
    {e:OpenPartialHomeomorph JP.Base JP.Base}
    {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
lemma ZlN {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
    (d:zjg A i e F amp phi D)
    (c₀:zcb B) (hi:(i:M)=(c₀.index:M))
    (he: ∀ x,e x=c₀.phase x)
    (curves:ι→ zcb B)
    (hpair: ∀ j k,j≠ k→ ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅)
    (hD:IsOpen D) (hDr:interior (closure D)=D) (hfront:c₀.carrier=frontier D)
    (hEf:Disjoint (zdB curves univ) (frontier D))
    {g:SmoothMetric M} (data:zaI g F)
    (hF:IsSmoothIsometricImmersion M g F) (n:zct F)
    (hgeom:zgf curves (zdB curves univ) F n)
    (hcurrent: ∀ p∈ c₀.carrier,c₀.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c₀.second F p))
    (hfrontGeom: ∀ j p,p∈ (curves j).carrier ∩ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
      0 < c₀.crossing (curves j) F p)
    (hfirst: ∀ j p,p∈ zdB curves univ ∩ D→ p∈ (curves j).carrier→
      (fderiv ℝ (zbS ((curves j).index:M) (curves j).phase
        (i:M) e) ((curves j).coordinate p) dy).1≠ 0)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,d.curve (curves j)) \ P,
      ∃ N:Set SM.Base,IsOpen N∧p∈ N∧ ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,d.curve (curves j)) ∩ N,f x=0)∧fderiv ℝ f p dy≠ 0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,zgf curves (zdB curves univ) W N:=by
  classical
  let E₀:=zdB curves (univ:Set ι)
  have hE₀:E₀.Finite:=zCK curves univ hpair
  let σ:=E₀ ∩ D
  let:Fintype σ:=(hE₀.inter_of_left D).fintype
  obtain ⟨l,r,hlr,honly⟩:=ZlL curves univ htriple
  let left:σ→ ι:=fun p=>l ⟨p,p.2.1⟩
  let right:σ→ ι:=fun p=>r ⟨p,p.2.1⟩
  let x:σ→ SM.Base:=fun p=>zas (i:M) e p
  choose b k hb hk hbk hv using fun j=>d.ZtE (curves j)
  have hsource (p:σ):(p:M)∈ (zas (i:M) e).source:=
    d.source_closed (subset_closure p.2.2)
  have hxback (p:σ):(zas (i:M) e).symm (x p)=p:=
    (zas (i:M) e).left_inv (hsource p)
  have hxinj:Function.Injective x:=by
    intro p q hpq
    apply Subtype.ext
    have hh:=congrArg (zas (i:M) e).symm hpq
    simpa only [hxback] using hh
  have hxE (p:σ):x p∈ d.zzV E₀:=⟨p,p.2,rfl⟩
  have hxl (p:σ):(p:M)∈ (curves (left p)).carrier:=(hlr ⟨p,p.2.1⟩).2.2.2.1
  have hxr (p:σ):(p:M)∈ (curves (right p)).carrier:=(hlr ⟨p,p.2.1⟩).2.2.2.2
  have hfirst' (p:σ):b (left p) (x p)≠ 0∧b (right p) (x p)≠ 0:=by
    have hf (j:ι) (hp:(p:M)∈ (curves j).carrier):b j (x p)≠ 0:=by
      have hh:=congrArg Prod.fst (hv j p ⟨hp,subset_closure p.2.2⟩)
      change b j (x p)=_ at hh
      rw [hh]
      exact hfirst j p p.2 hp
    exact ⟨hf _ (hxl p),hf _ (hxr p)⟩
  obtain ⟨L,hL,hslopes⟩:=Zyb
    (fun p:σ=>(b (left p) (x p),k (left p) (x p)))
    (fun p:σ=>(b (right p) (x p),k (right p) (x p)))
  have hmetric:g.inner=zaA F:=by
    funext p
    ext v w
    exact (hF.2 p v w).symm
  have htarget':h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e d.cutoff
        (fun q=> ![(d.amplitude (zac q))^2,0,0]) y)):=by
    rw [d.tensor]
    exact htarget
  have hCS:d.compactSet ⊆ (d.window:Set JP.Base) ∩ e.target:=
    fun _ hx=>⟨d.support_window hx,d.target hx⟩
  let ell:JP.Base→L[ℝ] ℝ:=ContinuousLinearMap.proj 0
  have hell₀:ell (cvV 0)=1:=by simp [ell,cvV]
  have hell₁:ell (cvV 1)=0:=by simp [ell,cvV]
  have hworld: ∀ p∈ frontier D,
      zaf (A.zao i e.symm F) dy dy (zas (i:M) e p)≠ 0∧
      sC (n.vector p)≠ -normalize
        (zaf (A.zao i e.symm F) dy dy (zas (i:M) e p)):=by
    intro p hp
    have hpc:p∈ c₀.carrier:=hfront.symm ▸ hp
    rw [← d.Ztt c₀ hi he hF hpc hp.1]
    exact hcurrent p hpc
  have honly': ∀ p j,x p∈ d.curve (curves j)→ j=left p ∨ j=right p:=by
    intro p j hp
    obtain ⟨q,hq,hqp⟩:=hp
    have heq:q=(p:M):=(zas (i:M) e).injOn
      (d.source_closed hq.2) (hsource p) hqp
    subst q
    exact honly ⟨p,p.2.1⟩ j hq.1
  have hafront: ∀ p∈ frontier D,d.amplitude (zas (i:M) e p)=0:=by
    intro p hp
    have hz: ¬ 0 < d.amplitude (zas (i:M) e p):=by
      rw [d.amplitude_positive]
      rintro ⟨q,hq,heq⟩
      have hqp:=(zas (i:M) e).injOn
        (d.source_closed (subset_closure hq)) (d.source_closed hp.1) heq
      subst q
      exact hp.2 (hD.interior_eq.symm ▸ hq)
    exact le_antisymm (le_of_not_gt hz) (d.amplitude_nonneg _)
  have hvfront: ∀ p∈ frontier D,zas (i:M) e p ∉ (zas (i:M) e) '' D:=by
    intro p hp hpin
    obtain ⟨q,hq,heq⟩:=hpin
    have hqp:=(zas (i:M) e).injOn
      (d.source_closed (subset_closure hq)) (d.source_closed hp.1) heq
    subst q
    exact hp.2 (hD.interior_eq.symm ▸ hq)
  obtain ⟨W,hW,hgood,N,havoid,hcross⟩:=
    data.ZAX A d.outer hF.1 hmetric i e
      d.zgP d.inverse_smooth d.zoR d.cutoff_compact d.cutoff_source d.cover
      d.zgh d.region_compact d.open_region d.zsQ d.normal_smooth
      d.immersion d.normal_properties d.convexity d.amplitude_nonneg d.boundary
      (fun j=>d.ZtF (curves j)) (fun j=>d.ZtL (curves j)) hP hlocal
      (d.ZBB hE₀) (d.ZBD E₀) (d.ZBC E₀)
      L hL hb hk hbk d.window d.window_compact d.phase_window d.window_region
      d.compactSet d.compact d.support_window d.inverse_support d.cutoff_one d.amplitude_off
      ell hell₀ hell₁ h htarget' d.compact hCS
      (fun j=>d.ZtG (curves j)) d.compact_active
      (d.ZBA E₀)
      (fun j=>d.ZGU c₀ (curves j) hi he hD hfront hF (b j) (k j)
        (hv j) (fun p hp=>(hfrontGeom j p hp).2))
      left right x hxinj hxE (V:=(zas (i:M) e) '' D)
      ((zas (i:M) e).isOpen_image_of_subset_source hD
        (fun p hp=>d.source_closed (subset_closure hp)))
      (fun p=>⟨p,p.2.2,rfl⟩) honly' hfirst' hslopes B curves n
      (fun j p hp=>⟨hgeom.nonzero j p hp,hgeom.avoids j p hp⟩)
      hD hDr (fun p hp=>(d.source_closed hp).1) (fun p hp=>(d.source_closed hp).2)
      d.active_closed E₀ hE₀ hEf d.support d.closed_coordinates
      (fun j p hp hpD=>⟨p,⟨hp,hpD⟩,rfl⟩)
      (fun j p hp hpD=>hv j p ⟨hp,hpD⟩) hworld
      hafront (fun j p hp hpD=>(hfrontGeom j p ⟨hp,hpD⟩).1) hvfront
      (fun p=>by rw [hxback]; exact p.2)
      (fun p hp hpD=>⟨⟨p,hp,hpD⟩,hxback ⟨p,hp,hpD⟩⟩)
      (fun j k hjk p hp hj hk=>
        ⟨⟨hgeom.positive j k hjk p hp hj hk,hgeom.positive k j hjk.symm p hp hk hj⟩,
          hgeom.crossing j k hjk p hp hj hk,hgeom.crossing k j hjk.symm p hp hk hj⟩)
  exact ⟨W,hW,hgood,N,{
      nonzero:=fun j p hp=>(havoid j p hp).1
      avoids:=fun j p hp=>(havoid j p hp).2
      positive:=fun j k hjk p hp hj hk=>(hcross j k hjk p hp hj hk).1.1
      crossing:=fun j k hjk p hp hj hk=>(hcross j k hjk p hp hj hk).2.1 }⟩
end zjg
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZTk (q p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base):
    zas q e p=((ccV q).trans (JP.zg7 e)) p:=by
  change zac (e (FS.chart q p))=
    zac
      (e (zac.symm (ccV q p)))
  have hq:ccV q p=zac (FS.chart q p):=rfl
  rw [hq,zac.symm_apply_apply]
lemma ZTl (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base):
    (zas q e).source=
      ((ccV q).trans (JP.zg7 e)).source:=by
  ext p
  change (p∈ (FS.chart q).source∧
    FS.chart q p∈ e.source)↔
    (p∈ (ccV q).source∧
      zac.symm (ccV q p)∈ e.source)
  have hq:ccV q p=zac (FS.chart q p):=rfl
  rw [hq,zac.symm_apply_apply,FS.chart_source,zcD]
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR.zai
open SM
lemma XjG {ι:Type*} [Fintype ι]
    (C V:ι→ Set Base) (f:ι→ Base→ ℝ)
    (hC: ∀ i,IsClosed (C i)) (hV: ∀ i,IsOpen (V i))
    (hCV: ∀ i,C i ⊆ V i) (hf: ∀ i,ContDiffOn ℝ ∞ (f i) (V i))
    (hzero: ∀ i x,x∈ C i→ f i x=0)
    {K P:Set Base} (hK:K ⊆ ⋃ i,C i)
    (hcross: ∀ i j,i≠ j→ C i ∩ C j ⊆ P)
    (hregular: ∀ i x,x∈ K \ P→ x∈ C i→ fderiv ℝ (f i) x dy≠ 0):
    ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ g:Base→ ℝ,ContDiffOn ℝ ∞ g N∧(∀ x∈ K ∩ N,g x=0)∧
        fderiv ℝ g p dy≠ 0:=by
  classical
  intro p hp
  obtain ⟨i,hi⟩:=mem_iUnion.mp (hK hp.1)
  let W:Set Base:= ⋂ j,if j=i then univ else (C j)ᶜ
  have hW:IsOpen W:=by
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact isOpen_univ
    · exact (hC j).isOpen_compl
  have hpW:p∈ W:=by
    apply mem_iInter.mpr
    intro j
    by_cases hji:j=i
    · simp [hji]
    · simp only [hji,ite_false,mem_compl_iff]
      intro hj
      exact hp.2 (hcross i j (Ne.symm hji) ⟨hi,hj⟩)
  refine ⟨V i ∩ W,(hV i).inter hW,⟨hCV i hi,hpW⟩,f i,(hf i).mono inter_subset_left,?_,
    hregular i p hp hi⟩
  intro x hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp (hK hx.1)
  have hji:j=i:=by
    by_contra hne
    have havoid:=mem_iInter.mp hx.2.2 j
    simp only [hne,ite_false,mem_compl_iff] at havoid
    exact havoid hj
  exact hzero i x (by simpa only [hji] using hj)
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM
lemma zW4 {ι X:Type*} [Fintype ι] [TopologicalSpace X]
    (C:ι→ Set X) (hC: ∀ i,IsClosed (C i)) (f:Base→ X)
    {K P:Set Base} (hf: ∀ p∈ K,ContinuousAt f p)
    (hcover: ∀ p∈ K,∃ i,f p∈ C i)
    (hcross: ∀ i j,i≠ j→ ∀ p∈ K,f p∈ C i→ f p∈ C j→ p∈ P)
    (hlocal: ∀ i p,p∈ K \ P→ f p∈ C i→
      ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ g:Base→ ℝ,
        ContDiffOn ℝ ∞ g N∧(∀ x∈ N,f x∈ C i→ g x=0)∧
          fderiv ℝ g p dy≠ 0):
    ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ g:Base→ ℝ,ContDiffOn ℝ ∞ g N∧(∀ x∈ K ∩ N,g x=0)∧
        fderiv ℝ g p dy≠ 0:=by
  classical
  intro p hp
  obtain ⟨i,hi⟩:=hcover p hp.1
  obtain ⟨N,hN,hpN,g,hg,hzero,hderiv⟩:=hlocal i p hp hi
  have hav: ∀ᶠ x in 𝓝 p,∀ j,j≠ i→ f x ∉ C j:=by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji:j=i
    · exact Filter.Eventually.of_forall (fun _ h=>(h hji).elim)
    · have hj:f p ∉ C j:=fun hj=>hp.2 (hcross i j (Ne.symm hji) p hp.1 hi hj)
      filter_upwards [(hf p hp.1).eventually ((hC j).isOpen_compl.mem_nhds hj)] with x hx _
      exact hx
  obtain ⟨W,hWsub,hW,hpW⟩:=mem_nhds_iff.mp hav
  refine ⟨N ∩ W,hN.inter hW,⟨hpN,hpW⟩,g,hg.mono inter_subset_left,?_,hderiv⟩
  intro x hx
  obtain ⟨j,hj⟩:=hcover x hx.1
  have hji:j=i:=by
    by_contra h
    exact hWsub hx.2.2 j h hj
  exact hzero x hx.2.1 (by simpa only [hji] using hj)
end SR.zai
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
lemma Zwk
    (center:ι→ M) (L:ι→ ℝ) (index:α→ ι)
    (u:α→ ℝ→ zaS) (V:α→ Set ℝ) (hV: ∀ a,IsOpen (V a))
    (hu: ∀ a,ContDiffOn ℝ ∞ (u a) (V a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a)) (hKV: ∀ a,K a ⊆ V a)
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (base point:κ→ M)
    (hbase: ∀ k,point k∈ (ccV (base k)).source)
    (hfirst: ∀ k,point k∈ (ccV (center (first k))).source)
    (hsecond: ∀ k,point k∈ (ccV (center (second k))).source)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ a,(K a ∩ {t | deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0}).Finite)∧
      (∀ a t,t∈ K a→ deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0→
        deriv (deriv (fun s=>zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s))) t≠ 0)∧
      (∀ k,zde
        (zaz (zfG (center (first k)) (ell (first k)) (L (first k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))
        (zaz (zfG (center (second k)) (ell (second k)) (L (second k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))≠ 0):=by
  choose W hW hKW hWV v hv he using fun a=>
    zax.zfT (hK a) (hV a) (hKV a) (hu a)
  have hsame (a:α) (t:ℝ) (ht:t∈ K a):v a=ᶠ[𝓝 t] u a:=by
    filter_upwards [(hW a).mem_nhds (hKW a ht)] with s hs
    exact he a hs
  have hreg: ∀ a t,t∈ K a→ deriv (v a) t≠ 0:=by
    intro a t ht
    rw [(hsame a t ht).deriv_eq]
    exact hregular a t ht
  obtain ⟨ell,hell,hfinite,hn,hcross⟩:=Zwj center L index
    v hv K hK hreg first second hdistinct base point hbase hfirst hsecond U hU hne
  let phi (a:α):zaS→ ℝ:=zce (ell (index a)) (L (index a))
    (ccV (center (index a)) (center (index a)))
  have hc (a:α) (t:ℝ) (ht:t∈ K a):
      (fun s=>phi a (v a s))=ᶠ[𝓝 t] (fun s=>phi a (u a s)):=
    (hsame a t ht).fun_comp (phi a)
  refine ⟨ell,hell,?_,?_,hcross⟩
  · intro a
    apply (hfinite a).subset
    rintro t ⟨ht,hzero⟩
    exact ⟨ht,(hc a t ht).deriv_eq.trans hzero⟩
  · intro a t ht hzero
    change deriv (deriv (fun s=>phi a (u a s))) t≠ 0
    rw [← (hc a t ht).deriv.deriv_eq]
    apply hn a t ht
    exact (hc a t ht).deriv_eq.trans hzero
end SR.zai
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
lemma Zr4 (q p:M) {x:zaS}
    (hx:x∈ (zbL q p).source):
    Function.Injective (fderiv ℝ (zbL q p) x):=by
  let e:=zbL q p
  have hd:=(((zi0 q p) x hx).contDiffAt
    (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hi:=(((zJZ q p) (e x) (e.map_source hx)).contDiffAt
    (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he:e.symm ∘ e=ᶠ[𝓝 x] id:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hc:(fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)=ContinuousLinearMap.id ℝ zaS:=by
    rw [← fderiv_comp x hi hd,he.fderiv_eq,fderiv_id]
  intro v w hvw
  have hh:=congrArg (fderiv ℝ e.symm (e x)) hvw
  change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) v=
    ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) w at hh
  simpa only [hc,ContinuousLinearMap.id_apply] using hh
end SR.zai
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zvS (q p:M) (r:ℝ):Set ℝ:=
  zlc p r ⁻¹' (ccV q).source
public def zCU (q p:M) (r:ℝ):ℝ→ zaS:=
  ccV q ∘ zlc p r
lemma Zm6 (q p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target):
    IsOpen (zvS q p r):=
  (ccV q).open_source.preimage (zCV p hreg).continuous
lemma Zm8 (q p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target):
    ContDiffOn ℝ ∞ (zCU q p r) (zvS q p r):=by
  exact ((zoO q).comp
    (zCV p hreg).contMDiffOn (fun _ ht=>ht)).contDiffOn
lemma Zm7 (q p:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target)
    {t:ℝ} (ht:t∈ zvS q p r):deriv (zCU q p r) t≠ 0:=by
  let x:=zle (ccV p p) r t
  have hx:x∈ (zbL q p).source:=⟨zvT p hreg t,ht⟩
  have hd:=((((zi0 q p) x hx).contDiffAt
    ((zbL q p).open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcurve:=hd.comp_hasDerivAt t (zSm (ccV p p) r t)
  have he:zCU q p r=zbL q p ∘ zle (ccV p p) r:=rfl
  rw [he,hcurve.deriv]
  intro hz
  have hinj:=Zr4 q p hx
  apply Znx hr.ne' t
  apply hinj
  simpa only [map_zero] using hz
variable [T2Space M]
public def zyM (q p:M) (r R:ℝ):Set ℝ:=
  Icc (-Real.pi) Real.pi ∩ zlc p r ⁻¹' zdW q R
lemma Zm4 (q p:M) {r R:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target)
    (hQ:zbU q R ⊆ (ccV q).target):
    IsCompact (zyM q p r R):=
  isCompact_Icc.inter_right ((zru q R hQ).isClosed.preimage
    (zCV p hreg).continuous)
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zSb (q p:M) {r R:ℝ}
    (hQ:zbU q R ⊆ (ccV q).target):
    zyM q p r R ⊆ zvS q p r:=by
  intro t ht
  exact zyO q R hQ ht.2
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Zm5 (q p:M) {r R:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target)
    {x:M} (hx:x∈ zcL p r ∩ zdW q R):
    ∃ t∈ zyM q p r R,zlc p r t=x:=by
  rw [zSe p hr hreg] at hx
  obtain ⟨t,ht,he⟩:=hx.1
  exact ⟨t,⟨ht,by simpa only [mem_preimage,he] using hx.2⟩,he⟩
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zrs (c x:zaS):zaS:=(-(x.2-c.2),x.1-c.1)
lemma Zm3 (c:zaS) (r t:ℝ):
    zrs c (zle c r t)=zvX r t:=by
  ext <;> dsimp [zrs,zle,zvX] <;> ring
public def zty (q p:M) (ell:zaS) (L:ℝ) (x:M):ℝ:=
  za5 (zaz (zfG q ell L ∘ (ccV p).symm)
    (ccV p x))
    (zrs (ccV p p) (ccV p x))
lemma Znt (q p:M) (ell:zaS) (L:ℝ) {r t:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target)
    (ht:t∈ zvS q p r):
    zty q p ell L (zlc p r t)=
      deriv (fun s=>zfG q ell L (zlc p r s)) t:=by
  let x:=zle (ccV p p) r t
  let f:zaS→ ℝ:=zfG q ell L ∘ (ccV p).symm
  have hx:x∈ (zbL q p).source:=⟨zvT p hreg t,ht⟩
  have hf:DifferentiableAt ℝ f x:=
    ((zku ell L (ccV q q)).differentiable (by simp) _).comp x
      ((((zi0 q p) x hx).contDiffAt
        ((zbL q p).open_source.mem_nhds hx)).differentiableAt (by simp))
  have hd:=hf.hasFDerivAt.comp_hasDerivAt t (zSm (ccV p p) r t)
  have he:(fun s=>zfG q ell L (zlc p r s))=
      f ∘ zle (ccV p p) r:=rfl
  rw [he,hd.deriv]
  unfold zty
  simp only [zlc]
  rw [(ccV p).right_inv (zvT p hreg t),
    Zm3,zuJ]
public def zlO (q p:M) (ell:zaS) (L r R:ℝ):Set M:=
  zcL p r ∩ zdW q R ∩ {x | zty q p ell L x=0}
lemma Znu (q p:M) (ell:zaS) (L:ℝ) {r R:ℝ}
    (hr:0 < r) (hreg:zbU p r ⊆ (ccV p).target)
    (hQ:zbU q R ⊆ (ccV q).target)
    (hfinite:(zyM q p r R ∩ {t |
      deriv (fun s=>zfG q ell L (zlc p r s)) t=0}).Finite):
    (zlO q p ell L r R).Finite:=by
  apply (hfinite.image (zlc p r)).subset
  rintro x ⟨⟨hx,hQx⟩,hzero⟩
  obtain ⟨t,ht,rfl⟩:=Zm5 q p hr hreg ⟨hx,hQx⟩
  refine ⟨t,⟨ht,?_⟩,rfl⟩
  change deriv (fun s=>zfG q ell L (zlc p r s)) t=0
  rw [← Znt q p ell L hreg
    (zSb q p hQ ht)]
  exact hzero
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM RM
lemma Zcn {φ ρ:Base→ ℝ} {f:Base→ Base}
    {p:Base} (hφ:DifferentiableAt ℝ φ (f p)) (hρ:DifferentiableAt ℝ ρ (f p))
    (hf:DifferentiableAt ℝ f p) (hphase:φ ∘ f=ᶠ[𝓝 p] Prod.fst)
    (hD:zbJ (fderiv ℝ f p)≠ 0)
    (hcross:zde (zaz φ (f p)) (zaz ρ (f p))≠ 0):
    fderiv ℝ (ρ ∘ f) p dy≠ 0:=by
  have hcomp (ψ:Base→ ℝ) (hψ:DifferentiableAt ℝ ψ (f p)):
      zaz (ψ ∘ f) p=zc6 (fderiv ℝ f p) (zaz ψ (f p)):=by
    unfold zaz
    rw [fderiv_comp p hψ hf]
    change ((fderiv ℝ ψ (f p)) ((fderiv ℝ f p) dx),
      (fderiv ℝ ψ (f p)) ((fderiv ℝ f p) dy))=_
    conv_lhs=>rw [← zuJ ψ (f p)]
    rfl
  have hfirst:zc6 (fderiv ℝ f p) (zaz φ (f p))=dx:=by
    rw [← hcomp φ hφ]
    unfold zaz
    rw [hphase.fderiv_eq,fderiv_fst]
    rfl
  have hdet:=zUS (fderiv ℝ f p)
    (zaz φ (f p)) (zaz ρ (f p))
  rw [hfirst,← hcomp ρ hρ] at hdet
  have hne:=mul_ne_zero hD hcross
  rw [← hdet] at hne
  simpa only [zde,dx,zaz,one_mul,zero_mul,sub_zero] using hne
lemma ZI4 {φ ρ:Base→ ℝ} {f:Base→ Base}
    (hφ:ContDiff ℝ ∞ φ) (hρ:ContDiff ℝ ∞ ρ) (hf:ContDiff ℝ ∞ f)
    {p:Base} (hphase:φ ∘ f=ᶠ[𝓝 p] Prod.fst)
    (hD:zbJ (fderiv ℝ f p)≠ 0)
    (hcross:zde (zaz φ (f p)) (zaz ρ (f p))≠ 0):
    fderiv ℝ (ρ ∘ f) p dy≠ 0:=by
  have hfirst:zc6 (fderiv ℝ f p) (zaz φ (f p))=dx:=by
    rw [← zNa hφ hf]
    unfold zaz
    rw [hphase.fderiv_eq,fderiv_fst]
    rfl
  have hdet:=zUS (fderiv ℝ f p)
    (zaz φ (f p)) (zaz ρ (f p))
  rw [hfirst,← zNa hρ hf] at hdet
  have hne:=mul_ne_zero hD hcross
  rw [← hdet] at hne
  simpa only [zde,dx,zaz,one_mul,zero_mul,sub_zero] using hne
lemma zIQ (φ:Base→ ℝ) (c p:Base):
    zde (zaz φ p) (zaz (zcn c) p)=
      -2 * za5 (zaz φ p)
        (FS.zrs c p):=by
  have hx:=zIP c p dx
  have hy:=zIP c p dy
  unfold zde zaz
  change zaa dx φ p * zaa dy (zcn c) p -
    zaa dy φ p * zaa dx (zcn c) p=_
  rw [hx,hy]
  simp only [zg6,FS.zrs,dx,dy]
  dsimp [zaa]
  ring
lemma XvU {φ:Base→ ℝ} {f:Base→ Base}
    (hφ:ContDiff ℝ ∞ φ) (hf:ContDiff ℝ ∞ f)
    {p:Base} (hphase:φ ∘ f=ᶠ[𝓝 p] Prod.fst)
    (hD:zbJ (fderiv ℝ f p)≠ 0) (c:Base) (r:ℝ)
    (hcross:za5 (zaz φ (f p))
      (FS.zrs c (f p))≠ 0):
    fderiv ℝ (fun x=>zcn c (f x) - r^2) p dy≠ 0:=by
  have h:=ZI4 hφ (zlP c) hf
    hphase hD (by rw [zIQ]; exact mul_ne_zero (by norm_num) hcross)
  have he:(fun x=>zcn c (f x) - r^2)=
      (zcn c ∘ f) - (fun _=>r^2):=rfl
  rw [he,fderiv_sub (((zlP c).comp hf).differentiable (by simp) p) (differentiableAt_const _)]
  simpa using h
end SR.zai
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Znz (q b:M) (ell:Base) (L r:ℝ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hdom:e.source ⊆ (ccV q).target)
    (hphase: ∀ x,(e x).1=zce ell L (ccV q q) x)
    {p:Base} (hp:p∈ e.target)
    (hboundary:(ccV q).symm (e.symm p)∈ zcL b r)
    (htrans:zty q b ell L ((ccV q).symm (e.symm p))≠ 0):
    ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ g:Base→ ℝ,
      ContDiffOn ℝ ∞ g N∧
      (∀ x∈ N,(ccV q).symm (e.symm x)∈ zcL b r→ g x=0)∧
      fderiv ℝ g p dy≠ 0:=by
  let m:Base→ M:=fun x=>(ccV q).symm (e.symm x)
  let f:Base→ Base:=zbL b q ∘ e.symm
  let φ:Base→ ℝ:=zfG q ell L ∘ (ccV b).symm
  let ρ:Base→ ℝ:=zcn (ccV b b)
  let N:Set Base:=e.target ∩ e.symm ⁻¹' (zbL b q).source
  have hN:IsOpen N:=e.open_target.inter
    ((zbL b q).open_source.preimage hi.continuous)
  have hxp:e.symm p∈ (zbL b q).source:=
    ⟨hdom (e.map_target hp),hboundary.1⟩
  have hpN:p∈ N:=⟨hp,hxp⟩
  have hf:ContDiffOn ℝ ∞ f N:=
    (zi0 b q).comp hi.contDiffOn (fun _ hx=>hx.2)
  have hfp:DifferentiableAt ℝ f p:=(hf.contDiffAt (hN.mem_nhds hpN)).differentiableAt (by simp)
  have hqm:m p∈ (ccV q).source:=(ccV q).map_target hxp.1
  have hfpeq:f p=ccV b (m p):=rfl
  have hback:f p∈ (zbL q b).source:=by
    rw [hfpeq]
    exact znM q b hboundary.1 hqm
  have hφ:DifferentiableAt ℝ φ (f p):=
    ((zku ell L (ccV q q)).differentiable (by simp) _).comp _
      (((zi0 q b).contDiffAt
        ((zbL q b).open_source.mem_nhds hback)).differentiableAt (by simp))
  have hcomp:φ ∘ f=ᶠ[𝓝 p] Prod.fst:=by
    filter_upwards [hN.mem_nhds hpN] with x hx
    have hbx:m x∈ (ccV b).source:=hx.2.2
    change zce ell L (ccV q q)
      (ccV q ((ccV b).symm (ccV b (m x))))=x.1
    rw [(ccV b).left_inv hbx]
    change zce ell L (ccV q q)
      (ccV q ((ccV q).symm (e.symm x)))=x.1
    rw [(ccV q).right_inv hx.2.1,← hphase,e.right_inv hx.1]
  have hdet:zbJ (fderiv ℝ f p)≠ 0:=by
    rw [show f=zbL b q ∘ e.symm from rfl,
      fderiv_comp p (((zi0 b q).contDiffAt
        ((zbL b q).open_source.mem_nhds hxp)).differentiableAt (by simp))
        (hi.differentiable (by simp) p),zza]
    exact mul_ne_zero (zzk b q hxp)
      (zkz e.open_target e.open_source hi.contDiffOn
        he.contDiffOn (fun _ hx=>e.map_target hx) (fun x hx=>e.right_inv hx) hp)
  have hangle:za5 (zaz φ (f p))
      (zrs (ccV b b) (f p))≠ 0:=htrans
  have hcross:zde (zaz φ (f p)) (zaz ρ (f p))≠ 0:=by
    rw [show ρ=zcn (ccV b b) from rfl,
      zIQ]
    exact mul_ne_zero (by norm_num) hangle
  have hd:=Zcn hφ
    ((zlP (ccV b b)).differentiable (by simp) _) hfp
    hcomp hdet hcross
  refine ⟨N,hN,hpN,fun x=>ρ (f x)-r^2,
    ((zlP (ccV b b)).comp_contDiffOn hf).sub contDiffOn_const,
    ?_,?_⟩
  · intro x hx hb
    exact sub_eq_zero.mpr hb.2
  · change fderiv ℝ ((zcn (ccV b b) ∘ f) - (fun _=>r^2)) p dy≠ 0
    rw [fderiv_sub (((zlP (ccV b b)).comp_contDiffOn hf).contDiffAt
      (hN.mem_nhds hpN) |>.differentiableAt (by simp)) (differentiableAt_const _)]
    simpa using hd
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {ι:Type*} [Fintype ι]
lemma Xdf (q:M) (ell:Base) (L R:ℝ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hdom:e.source ⊆ (ccV q).target)
    (hphase: ∀ x,(e x).1=zce ell L (ccV q q) x)
    (hQ:zbU q R ⊆ (ccV q).target)
    (hcover:zdW q R ⊆ ((ccV q).trans e).source)
    (center:ι→ M) (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hreg: ∀ j,zbU (center j) (r j) ⊆ (ccV (center j)).target)
    (E₀:Set M) (hE₀:E₀.Finite)
    (hcross: ∀ j k,j≠ k→ zcL (center j) (r j) ∩ zcL (center k) (r k) ⊆ E₀)
    (htan: ∀ j,(zlO q (center j) ell L (r j) R).Finite):
    let E:=(ccV q).trans e
    let Curves:=fun j=>E '' (zcL (center j) (r j) ∩ zdW q R)
    (∀ j,IsCompact (Curves j))∧ ∃ P:Set Base,P.Finite∧
      ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
        ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧
          (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p dy≠ 0:=by
  classical
  let E:=(ccV q).trans e
  let C:=fun j=>zcL (center j) (r j)
  let S:=zdW q R
  let Curves:=fun j=>E '' (C j ∩ S)
  let Z:=E₀ ∪ ⋃ j,zlO q (center j) ell L (r j) R
  let P:=E '' Z
  have hZ:Z.Finite:=hE₀.union (Set.finite_iUnion htan)
  have hP:P.Finite:=hZ.image E
  have hS:IsCompact S:=zru q R hQ
  have hC (j:ι):IsCompact (C j):=zIL (center j) (hr j) (hreg j)
  have hcompact (j:ι):IsCompact (Curves j):=
    ((hC j).inter hS).image_of_continuousOn (E.continuousOn.mono (fun _ hp=>hcover hp.2))
  have hback {x:Base} (hx:x∈ ⋃ j,Curves j):x∈ E.target∧E.symm x∈ S:=by
    obtain ⟨j,y,hy,rfl⟩:=mem_iUnion.mp hx
    exact ⟨E.map_source (hcover hy.2),by rw [E.left_inv (hcover hy.2)]; exact hy.2⟩
  have hpoint {j:ι} {x:Base} (hx:x∈ Curves j):E.symm x∈ C j:=by
    obtain ⟨y,hy,rfl⟩:=hx
    rw [E.left_inv (hcover hy.2)]
    exact hy.1
  refine ⟨hcompact,P,hP,?_⟩
  apply zW4 C (fun j=>(hC j).isClosed) E.symm
  · intro p hp
    exact E.continuousAt_symm (hback hp).1
  · intro p hp
    obtain ⟨j,hj⟩:=mem_iUnion.mp hp
    exact ⟨j,hpoint hj⟩
  · intro j k hjk p hp hpj hpk
    have hz:E.symm p∈ Z:=Or.inl (hcross j k hjk ⟨hpj,hpk⟩)
    exact ⟨E.symm p,hz,E.right_inv (hback hp).1⟩
  · intro j p hp hpj
    have hpE:p∈ E.target:=(hback hp.1).1
    have hpT:p∈ e.target:=hpE.1
    have hnt:zty q (center j) ell L (E.symm p)≠ 0:=by
      intro hz
      apply hp.2
      refine ⟨E.symm p,Or.inr (mem_iUnion.mpr ⟨j,?_⟩),E.right_inv hpE⟩
      exact ⟨⟨hpj,(hback hp.1).2⟩,hz⟩
    exact Znz q (center j) ell L (r j) e he hi hdom hphase
      hpT hpj hnt
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZnA (q b:M) (ell:Base) (L r:ℝ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=zce ell L (ccV q q) x)
    {p:Base} (hp:p∈ e.target) (hdom:e.symm p∈ (ccV q).target)
    (hboundary:(ccV q).symm (e.symm p)∈ zcL b r)
    (htrans:zty q b ell L ((ccV q).symm (e.symm p))≠ 0):
    ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ g:Base→ ℝ,
      ContDiffOn ℝ ∞ g N∧
      (∀ x∈ N,(ccV q).symm (e.symm x)∈ zcL b r→ g x=0)∧
      fderiv ℝ g p dy≠ 0:=by
  let m:Base→ M:=fun x=>(ccV q).symm (e.symm x)
  let f:Base→ Base:=zbL b q ∘ e.symm
  let φ:Base→ ℝ:=zfG q ell L ∘ (ccV b).symm
  let ρ:Base→ ℝ:=zcn (ccV b b)
  let N:Set Base:=e.target ∩ e.symm ⁻¹' (zbL b q).source
  have hN:IsOpen N:=e.open_target.inter
    ((zbL b q).open_source.preimage hi.continuous)
  have hxp:e.symm p∈ (zbL b q).source:=
    ⟨hdom,hboundary.1⟩
  have hpN:p∈ N:=⟨hp,hxp⟩
  have hf:ContDiffOn ℝ ∞ f N:=
    (zi0 b q).comp hi.contDiffOn (fun _ hx=>hx.2)
  have hfp:DifferentiableAt ℝ f p:=(hf.contDiffAt (hN.mem_nhds hpN)).differentiableAt (by simp)
  have hqm:m p∈ (ccV q).source:=(ccV q).map_target hxp.1
  have hfpeq:f p=ccV b (m p):=rfl
  have hback:f p∈ (zbL q b).source:=by
    rw [hfpeq]
    exact znM q b hboundary.1 hqm
  have hφ:DifferentiableAt ℝ φ (f p):=
    ((zku ell L (ccV q q)).differentiable (by simp) _).comp _
      (((zi0 q b).contDiffAt
        ((zbL q b).open_source.mem_nhds hback)).differentiableAt (by simp))
  have hcomp:φ ∘ f=ᶠ[𝓝 p] Prod.fst:=by
    filter_upwards [hN.mem_nhds hpN] with x hx
    have hbx:m x∈ (ccV b).source:=hx.2.2
    change zce ell L (ccV q q)
      (ccV q ((ccV b).symm (ccV b (m x))))=x.1
    rw [(ccV b).left_inv hbx]
    change zce ell L (ccV q q)
      (ccV q ((ccV q).symm (e.symm x)))=x.1
    rw [(ccV q).right_inv hx.2.1,← hphase,e.right_inv hx.1]
  have hdet:zbJ (fderiv ℝ f p)≠ 0:=by
    rw [show f=zbL b q ∘ e.symm from rfl,
      fderiv_comp p (((zi0 b q).contDiffAt
        ((zbL b q).open_source.mem_nhds hxp)).differentiableAt (by simp))
        (hi.differentiable (by simp) p),zza]
    exact mul_ne_zero (zzk b q hxp)
      (zkz e.open_target e.open_source hi.contDiffOn
        he.contDiffOn (fun _ hx=>e.map_target hx) (fun x hx=>e.right_inv hx) hp)
  have hangle:za5 (zaz φ (f p))
      (zrs (ccV b b) (f p))≠ 0:=htrans
  have hcross:zde (zaz φ (f p)) (zaz ρ (f p))≠ 0:=by
    rw [show ρ=zcn (ccV b b) from rfl,
      zIQ]
    exact mul_ne_zero (by norm_num) hangle
  have hd:=Zcn hφ
    ((zlP (ccV b b)).differentiable (by simp) _) hfp
    hcomp hdet hcross
  refine ⟨N,hN,hpN,fun x=>ρ (f x)-r^2,
    ((zlP (ccV b b)).comp_contDiffOn hf).sub contDiffOn_const,
    ?_,?_⟩
  · intro x hx hb
    exact sub_eq_zero.mpr hb.2
  · change fderiv ℝ ((zcn (ccV b b) ∘ f) - (fun _=>r^2)) p dy≠ 0
    rw [fderiv_sub (((zlP (ccV b b)).comp_contDiffOn hf).contDiffAt
      (hN.mem_nhds hpN) |>.differentiableAt (by simp)) (differentiableAt_const _)]
    simpa using hd
variable [T2Space M] {ι:Type*} [Fintype ι]
lemma ZnF (q:M) (ell:Base) (L R:ℝ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=zce ell L (ccV q q) x)
    (hQ:zbU q R ⊆ (ccV q).target)
    (hcover:zdW q R ⊆ ((ccV q).trans e).source)
    (center:ι→ M) (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hreg: ∀ j,zbU (center j) (r j) ⊆ (ccV (center j)).target)
    (E₀:Set M) (hE₀:E₀.Finite)
    (hcross: ∀ j k,j≠ k→ zcL (center j) (r j) ∩ zcL (center k) (r k) ⊆ E₀)
    (htan: ∀ j,(zlO q (center j) ell L (r j) R).Finite):
    let E:=(ccV q).trans e
    let Curves:=fun j=>E '' (zcL (center j) (r j) ∩ zdW q R)
    (∀ j,IsCompact (Curves j))∧ ∃ P:Set Base,P.Finite∧
      ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
        ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧
          (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p dy≠ 0:=by
  classical
  let E:=(ccV q).trans e
  let C:=fun j=>zcL (center j) (r j)
  let S:=zdW q R
  let Curves:=fun j=>E '' (C j ∩ S)
  let Z:=E₀ ∪ ⋃ j,zlO q (center j) ell L (r j) R
  let P:=E '' Z
  have hZ:Z.Finite:=hE₀.union (Set.finite_iUnion htan)
  have hP:P.Finite:=hZ.image E
  have hS:IsCompact S:=zru q R hQ
  have hC (j:ι):IsCompact (C j):=zIL (center j) (hr j) (hreg j)
  have hcompact (j:ι):IsCompact (Curves j):=
    ((hC j).inter hS).image_of_continuousOn (E.continuousOn.mono (fun _ hp=>hcover hp.2))
  have hback {x:Base} (hx:x∈ ⋃ j,Curves j):x∈ E.target∧E.symm x∈ S:=by
    obtain ⟨j,y,hy,rfl⟩:=mem_iUnion.mp hx
    exact ⟨E.map_source (hcover hy.2),by rw [E.left_inv (hcover hy.2)]; exact hy.2⟩
  have hpoint {j:ι} {x:Base} (hx:x∈ Curves j):E.symm x∈ C j:=by
    obtain ⟨y,hy,rfl⟩:=hx
    rw [E.left_inv (hcover hy.2)]
    exact hy.1
  refine ⟨hcompact,P,hP,?_⟩
  apply zW4 C (fun j=>(hC j).isClosed) E.symm
  · intro p hp
    exact E.continuousAt_symm (hback hp).1
  · intro p hp
    obtain ⟨j,hj⟩:=mem_iUnion.mp hp
    exact ⟨j,hpoint hj⟩
  · intro j k hjk p hp hpj hpk
    have hz:E.symm p∈ Z:=Or.inl (hcross j k hjk ⟨hpj,hpk⟩)
    exact ⟨E.symm p,hz,E.right_inv (hback hp).1⟩
  · intro j p hp hpj
    have hpE:p∈ E.target:=(hback hp.1).1
    have hpT:p∈ e.target:=hpE.1
    have hnt:zty q (center j) ell L (E.symm p)≠ 0:=by
      intro hz
      apply hp.2
      refine ⟨E.symm p,Or.inr (mem_iUnion.mpr ⟨j,?_⟩),E.right_inv hpE⟩
      exact ⟨⟨hpj,(hback hp.1).2⟩,hz⟩
    exact ZnA q (center j) ell L (r j) e he hi hphase
      hpT hpE.2 hpj hnt
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {A B:SmoothingAtlas M} {i:A.centers}
  {e:OpenPartialHomeomorph JP.Base JP.Base}
  {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
namespace zjg
lemma ZnC (d:zjg A i e F amp phi D)
    (ell:Base) (L R:ℝ) (hR:0 < R)
    (hD:D=zcf (i:M) R)
    (hphase: ∀ x,(JP.zg7 e x).1=
      zce ell L (ccV (i:M) i) x)
    (hreg:zbU (i:M) R ⊆ (ccV (i:M)).target)
    {ι:Type*} [Fintype ι] (curves:ι→ zcb B)
    (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hcarrier: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j))
    (hregions: ∀ j,zbU ((curves j).index:M) (r j) ⊆
      (ccV ((curves j).index:M)).target)
    (E₀:Set M) (hE₀:E₀.Finite)
    (hcross: ∀ j k,j≠ k→ (curves j).carrier ∩ (curves k).carrier ⊆ E₀)
    (htan: ∀ j,(zlO (i:M) ((curves j).index:M)
      ell L (r j) R).Finite):
    ∃ P:Set Base,P.Finite∧ ∀ p∈ (⋃ j,d.curve (curves j)) \ P,
      ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ f:Base→ ℝ,
        ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ j,d.curve (curves j)) ∩ N,f x=0)∧
        fderiv ℝ f p dy≠ 0:=by
  have hcl:closure D=zdW (i:M) R:=by
    rw [hD,zyN (i:M) hR hreg]
  have hc:zdW (i:M) R ⊆
      ((ccV (i:M)).trans (JP.zg7 e)).source:=by
    rw [← ZTl,← hcl]
    exact d.source_closed
  have hC (j:ι):d.curve (curves j)=
      ((ccV (i:M)).trans (JP.zg7 e)) ''
        (zcL ((curves j).index:M) (r j) ∩ zdW (i:M) R):=by
    change (zas (i:M) e) '' ((curves j).carrier ∩ closure D)=_
    rw [hcarrier,hcl]
    congr 1
    funext p
    exact ZTk (i:M) p e
  obtain ⟨_,P,hP,hlocal⟩:=ZnF (i:M) ell L R
    (JP.zg7 e) (JP.zBj e d.zgP)
    (JP.zxw e d.inverse_smooth) hphase hreg hc
    (fun j=>((curves j).index:M)) r hr hregions E₀ hE₀
    (fun j k hjk=>by simpa only [← hcarrier] using hcross j k hjk) htan
  refine ⟨P,hP,?_⟩
  simpa only [hC] using hlocal
end zjg
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma ZNX
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) {r r₀ R:ℝ} (hr:0 < r)
    (hrr₀:r^2 < r₀^2) (hrR:r < R)
    (hpos: ∀ p,0 < B.weight c.index p↔p∈ zcf (c.index:M) r₀)
    (hreg:zbU (c.index:M) r ⊆ (ccV (c.index:M)).target)
    (hfront:c.carrier=zcL (c.index:M) r)
    (hcover: ∀ x∈ zbU (c.index:M) r,zac.symm x∈ c.phase.source)
    (ell:Base) (L:ℝ)
    (hphase: ∀ x,(JP.zg7 c.phase x).1=
      zce ell L (ccV (c.index:M) c.index) x)
    (hconvex: ∀ p∈ tsupport (B.weight c.index),
      ‖ccV (c.index:M) p-ccV (c.index:M) (c.index:M)‖ ≤ R→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g (c.index:M))
        (zce ell L (ccV (c.index:M) c.index))
        (ccV (c.index:M) p) v v)
    (hboundary: ∀ p∈ c.carrier,c.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c.second F p))
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p)
    (hamppos: ∀ p,0 < amp p↔p∈ zcf (c.index:M) r)
    (hphi: ∀ p∈ zcf (c.index:M) r,
      phi=ᶠ[𝓝 p] (fun q=>(c.phase (chart (c.index:M) q)) 0))
    {ι:Type*} [Fintype ι] (curves:ι→ zcb B) (radii:ι→ ℝ)
    (hradii: ∀ j,0 < radii j)
    (hcarriers: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (radii j))
    (hregions: ∀ j,zbU ((curves j).index:M) (radii j) ⊆
      (ccV ((curves j).index:M)).target)
    (hpair: ∀ j k,j≠ k→ ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅)
    (hEf:Disjoint (zdB curves univ) c.carrier)
    (hgeom:zgf curves (zdB curves univ) F n)
    (hfrontGeom: ∀ j p,p∈ (curves j).carrier ∩ c.carrier→
      0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
      0 < c.crossing (curves j) F p)
    (hfirst: ∀ j p,p∈ zdB curves univ ∩ zcf (c.index:M) r→
      p∈ (curves j).carrier→ ((curves j).zmH c p).1≠ 0)
    (htan: ∀ j,(zlO (c.index:M) ((curves j).index:M)
      ell L (radii j) r).Finite)
    (data:zaI g F) (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,zgf curves (zdB curves univ) W N:=by
  obtain ⟨A,i,e,hi,he,_hinverse,⟨d⟩⟩:=c.ZS2 hF n hr hrr₀ hrR
    hpos hreg hfront hcover (zku ell L _) hphase hconvex
    hboundary hamp hamp0 hamppos hphi
  have hdisk:zcf (c.index:M) r=zcf (i:M) r:=by rw [hi]
  have hphase': ∀ x,(JP.zg7 e x).1=
      zce ell L (ccV (i:M) i) x:=by
    intro x
    rw [hi]
    change (zac (e (zac.symm x))).1=_
    rw [he]
    exact hphase x
  obtain ⟨P,hP,hlocal⟩:=d.ZnC ell L r hr hdisk hphase'
    (by simpa only [hi] using hreg) curves radii hradii hcarriers hregions
    (zdB curves univ) (zCK curves univ hpair)
    (fun j k hjk p hp=>zyB curves (mem_univ _) (mem_univ _) hjk hp.1 hp.2)
    (by simpa only [hi] using htan)
  have hcf:c.carrier=frontier (zcf (c.index:M) r):=
    hfront.trans (zSg (c.index:M) hr hreg).symm
  apply d.ZlN c hi he curves hpair htriple
    (zvU _ _) (Znb _ hr hreg) hcf
    (by rwa [← hcf]) data hF n hgeom hboundary
    (by simpa only [← hcf] using hfrontGeom) ?_ hP hlocal h htarget
  intro j p hp hpj
  rw [ZTs ((curves j).index:M) (i:M) (c.index:M)
    hi (curves j).phase e c.phase he]
  exact hfirst j p hp hpj
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
open JP (pI)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zoE (i:A.centers):M→ ℝ:=
  restore (i:M) (A.outer i)
    (zcn (ccV (i:M) (i:M)) ∘ pI)
lemma zSs (i:A.centers):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zoE i):=
  ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    ((zlP _).comp pI.contDiff)
lemma zSr (i:A.centers) {p:M} (hp:A.weight i p≠ 0):
    A.zoE i=ᶠ[𝓝 p]
      (fun x=>zcn (ccV (i:M) (i:M)) (ccV (i:M) x)):=by
  have hs:p∈ (chart (i:M)).source:=A.weight_support i (subset_tsupport _ hp)
  filter_upwards [(chart (i:M)).open_source.mem_nhds hs,
    A.zxa i hp] with x hx ho
  simp only [zoE,restore,indicator_of_mem hx,ho,one_smul,Function.comp_apply]
  rfl
lemma zSf (i:A.centers) {r r0:ℝ}
    (hsmall:r^2 < r0^2)
    (hpos: ∀ x,0 < A.weight i x↔x∈ zcf (i:M) r0)
    {p:M} (hp:p∈ zcL (i:M) r):0 < A.weight i p:=by
  apply (hpos p).mpr
  exact ⟨hp.1,by change zcn _ _ < r0^2; rw [hp.2]; exact hsmall⟩
lemma Zna (i:A.centers) {r r0:ℝ}
    (hsmall:r^2 < r0^2)
    (hpos: ∀ x,0 < A.weight i x↔x∈ zcf (i:M) r0)
    {p:M} (hp:p∈ zcL (i:M) r):
    A.zoE i p=r^2:=by
  rw [(A.zSr i (A.zSf i hsmall hpos hp).ne').eq_of_nhds]
  exact hp.2
end SmoothingAtlas
end SR.FS
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR.zex
public def zyQ (f:Plane→ Plane) (K:Set Plane):Set Plane:=
  {y | ∀ x∈ K,f x=y→ Function.Surjective (fderiv ℝ f x)}
lemma zTa (f:Plane→ Plane)
    (hf:ContDiff ℝ ∞ f) {K:Set Plane} (hK:IsCompact K):
    IsOpen (zyQ f K)∧Dense (zyQ f K):=by
  let C:Set Plane:={x | ¬ Function.Surjective (fderiv ℝ f x)}
  have heq:C={x | (fderiv ℝ f x).det=0}:=by
    ext x
    change (¬ Function.Surjective (fderiv ℝ f x))↔
      LinearMap.det (fderiv ℝ f x).toLinearMap=0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
    exact not_congr LinearMap.injective_iff_surjective.symm
  have hC:IsClosed C:=by
    rw [heq]
    exact isClosed_eq (ContinuousLinearMap.continuous_det.comp
      (hf.continuous_fderiv (by simp))) continuous_const
  have hbad:IsCompact (f '' (K ∩ C)):=(hK.inter_right hC).image hf.continuous
  have hvalues:zyQ f K=(f '' (K ∩ C))ᶜ:=by
    ext y
    simp only [zyQ,mem_ofPred_eq,mem_compl_iff,mem_image,mem_inter_iff,C]
    constructor
    · intro hy ⟨x,⟨hx,hc⟩,hxy⟩
      exact hc (hy x hx hxy)
    · intro hy x hx hxy
      by_contra hc
      exact hy ⟨x,⟨hx,hc⟩,hxy⟩
  rw [hvalues]
  refine ⟨hbad.isClosed.isOpen_compl,?_⟩
  have hnull:volume (f '' (K ∩ C))=0:=
    measure_mono_null (image_mono inter_subset_right) (Ze7 f hf)
  apply Measure.dense_of_ae (μ:=(volume:Measure Plane))
  simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hnull
end SR.zex
end
section
open Set
open scoped ContDiff
namespace SR.zex
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι κ:Type*} [Countable ι] [Countable κ]
lemma Zwp
    (pair:ι→ E→L[ℝ] Plane) (hpair: ∀ i,Function.Surjective (pair i))
    (triple:κ→ E→L[ℝ] (Plane × ℝ)) (htriple: ∀ j,Function.Surjective (triple j))
    (f:ι→ Plane→ Plane) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (K:ι→ Set Plane) (hK: ∀ i,IsCompact (K i))
    (g:κ→ Plane→ Plane × ℝ) (hg: ∀ j,ContDiff ℝ ∞ (g j))
    (L:κ→ Set Plane) (hL: ∀ j,IsCompact (L j))
    (U:Set E) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ t∈ U,
      (∀ i x,x∈ K i→ f i x=pair i t→ Function.Surjective (fderiv ℝ (f i) x))∧
      (∀ i,(K i ∩ {x | f i x=pair i t}).Finite)∧
      ∀ j x,x∈ L j→ g j x≠ triple j t:=by
  let O:Sum ι κ→ Set E
    | .inl i=>(pair i) ⁻¹' zyQ (f i) (K i)
    | .inr j=>(triple j) ⁻¹' (g j '' L j)ᶜ
  have ho: ∀ a,IsOpen (O a):=by
    intro a
    cases a with
    | inl i=>
        exact (zTa (f i) (hf i) (hK i)).1.preimage
          (pair i).continuous
    | inr j=>
        exact (zTg (g j) (hg j) (hL j)).1.preimage
          (triple j).continuous
  have hd: ∀ a,Dense (O a):=by
    intro a
    cases a with
    | inl i=>
        exact (zTa (f i) (hf i) (hK i)).2.preimage
          ((pair i).isOpenMap (hpair i))
    | inr j=>
        exact (zTg (g j) (hg j) (hL j)).2.preimage
          ((triple j).isOpenMap (htriple j))
  obtain ⟨t,htU,ht⟩:=(dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  have hreg (i:ι): ∀ x∈ K i,f i x=pair i t→
      Function.Surjective (fderiv ℝ (f i) x):=mem_iInter.mp ht (Sum.inl i)
  refine ⟨t,htU,hreg,fun i=>zW7 (hf i) (hK i) _ (hreg i),?_⟩
  intro j x hx he
  have hn:triple j t ∉ g j '' L j:=mem_iInter.mp ht (Sum.inr j)
  exact hn ⟨x,hx,he⟩
end SR.zex
end
section
open Set
namespace SR.zex
variable {ι:Type*} [DecidableEq ι]
public def zjB (i j:ι):(ι→ ℝ)→L[ℝ] Plane:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a:Fin 2=>ContinuousLinearMap.proj (if a=0 then i else j)))
omit [DecidableEq ι] in
@[simp] lemma XBr (i j:ι) (t:ι→ ℝ):
    zjB i j t 0=t i:=by
  simp [zjB]
omit [DecidableEq ι] in
@[simp] lemma XBq (i j:ι) (t:ι→ ℝ):
    zjB i j t 1=t j:=by
  simp [zjB]
lemma ZNc {i j:ι} (hij:i≠ j):
    Function.Surjective (zjB i j):=by
  intro y
  refine ⟨Function.update (Function.update (fun _=>0) i (y 0)) j (y 1),?_⟩
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).injective
  funext a
  fin_cases a
  · simp [hij]
  · simp
public def zN1 (i j k:ι):(ι→ ℝ)→L[ℝ] (Plane × ℝ):=
  (zjB i j).prod (ContinuousLinearMap.proj k)
lemma ZNd {i j k:ι}
    (hij:i≠ j) (hik:i≠ k) (hjk:j≠ k):
    Function.Surjective (zN1 i j k):=by
  intro y
  refine ⟨Function.update
    (Function.update (Function.update (fun _=>0) i (y.1 0)) j (y.1 1)) k y.2,?_⟩
  apply Prod.ext
  · change zjB i j _=y.1
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).injective
    funext a
    fin_cases a
    · simp [hij,hik]
    · simp [hjk]
  · simp [zN1]
end SR.zex
end
section
open Set
open scoped ContDiff
namespace SR.zex
variable {ι α:Type*} [Fintype ι] [DecidableEq ι] [Countable α]
public abbrev zCi (ι:Type*):={p:ι × ι // p.1≠ p.2}
public abbrev zQO (ι:Type*):=
  {p:(ι × ι) × ι // p.1.1≠ p.1.2∧p.1.1≠ p.2∧p.1.2≠ p.2}
lemma Zwn
    (ρ:α→ ι→ Plane→ ℝ) (hρ: ∀ a i,ContDiff ℝ ∞ (ρ a i))
    (K:α→ Set Plane) (hK: ∀ a,IsCompact (K a))
    (U:Set (ι→ ℝ)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ r∈ U,
      (∀ a i j,i≠ j→ ∀ x∈ K a,
        ρ a i x=r i→ ρ a j x=r j→
        Function.Surjective (fderiv ℝ (fun y=>
          zjB i j (fun k=>ρ a k y)) x))∧
      (∀ a i j,i≠ j→ (K a ∩ {x | ρ a i x=r i∧ρ a j x=r j}).Finite)∧
      ∀ a i j k,i≠ j→ i≠ k→ j≠ k→ ∀ x∈ K a,
        ¬ (ρ a i x=r i∧ρ a j x=r j∧ρ a k x=r k):=by
  let p:α × zCi ι→ (ι→ ℝ)→L[ℝ] Plane:=
    fun a=>zjB a.2.1.1 a.2.1.2
  let q:α × zQO ι→ (ι→ ℝ)→L[ℝ] (Plane × ℝ):=
    fun a=>zN1 a.2.1.1.1 a.2.1.1.2 a.2.1.2
  let f:α × zCi ι→ Plane→ Plane:=
    fun a x=>p a (fun k=>ρ a.1 k x)
  let g:α × zQO ι→ Plane→ Plane × ℝ:=
    fun a x=>q a (fun k=>ρ a.1 k x)
  have hf: ∀ a,ContDiff ℝ ∞ (f a):=fun a=>
    (p a).contDiff.comp (contDiff_pi.mpr (hρ a.1))
  have hg: ∀ a,ContDiff ℝ ∞ (g a):=fun a=>
    (q a).contDiff.comp (contDiff_pi.mpr (hρ a.1))
  obtain ⟨r,hr,hreg,hfinite,htriple⟩:=Zwp p
    (fun a=>ZNc a.2.2) q
    (fun a=>ZNd a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    f hf (fun a=>K a.1) (fun a=>hK a.1)
    g hg (fun a=>K a.1) (fun a=>hK a.1) U hU hne
  have hpairEq (a:α) (i j:ι) (hij:i≠ j) (x:Plane):
      f (a,⟨(i,j),hij⟩) x=p (a,⟨(i,j),hij⟩) r↔
        ρ a i x=r i∧ρ a j x=r j:=by
    constructor
    · intro he
      exact ⟨congrArg (fun z:Plane=>z 0) he,congrArg (fun z:Plane=>z 1) he⟩
    · rintro ⟨hi,hj⟩
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).injective
      funext b
      fin_cases b
      · exact hi
      · exact hj
  refine ⟨r,hr,?_,?_,?_⟩
  · intro a i j hij x hx hi hj
    exact hreg (a,⟨(i,j),hij⟩) x hx ((hpairEq a i j hij x).mpr ⟨hi,hj⟩)
  · intro a i j hij
    exact (hfinite (a,⟨(i,j),hij⟩)).subset (fun x hx=>
      ⟨hx.1,(hpairEq a i j hij x).mpr hx.2⟩)
  · intro a i j k hij hik hjk x hx he
    apply htriple (a,⟨((i,j),k),hij,hik,hjk⟩) x hx
    apply Prod.ext
    · exact (hpairEq a i j hij x).mpr ⟨he.1,he.2.1⟩
    · exact he.2.2
end SR.zex
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma Zwq (A:SmoothingAtlas M)
    (ρ:ι→ M→ ℝ) (hρ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ρ i))
    (U:Set (ι→ ℝ)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ r∈ U,
      (∀ i j,i≠ j→ {p:M | ρ i p=r i∧ρ j p=r j}.Finite)∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        ∀ p:M,¬ (ρ i p=r i∧ρ j p=r j∧ρ k p=r k))∧
      (∀ i j,i≠ j→ ∀ p:M,ρ i p=r i→ ρ j p=r j→
        ∃ q:M,p∈ (chartAt Plane q).source∧
          Function.Surjective (fderiv ℝ (fun y=>zjB i j
            (fun k=>ρ k ((chartAt Plane q).symm y))) (chartAt Plane q p))):=by
  classical
  let K:A.centers→ Set Plane:=fun a=>(chartAt Plane (a:M)) '' tsupport (A.weight a)
  have hsource (a:A.centers):tsupport (A.weight a) ⊆ (chartAt Plane (a:M)).source:=by
    simpa only [chart_source] using A.weight_support a
  have hK (a:A.centers):IsCompact (K a):=
    (isClosed_tsupport (A.weight a)).isCompact.image_of_continuousOn
      ((chartAt Plane (a:M)).continuousOn.mono (hsource a))
  have hKt (a:A.centers):K a ⊆ (chartAt Plane (a:M)).target:=by
    rintro x ⟨p,hp,rfl⟩
    exact (chartAt Plane (a:M)).map_source (hsource a hp)
  have hs (a:A.centers) (i:ι):ContDiffOn ℝ ∞
      (fun y=>ρ i ((chartAt Plane (a:M)).symm y)) (chartAt Plane (a:M)).target:=
    ((hρ i).comp_contMDiffOn (contMDiffOn_chart_symm (I:=pM) (x:=(a:M)))).contDiffOn
  choose W hW hKW hWt f hf he using fun a i=>
    zax.zfT (hK a) (chartAt Plane (a:M)).open_target
      (hKt a) (hs a i)
  have hgerm (a:A.centers) (i:ι) {x:Plane} (hx:x∈ K a):
      f a i=ᶠ[𝓝 x] (fun y=>ρ i ((chartAt Plane (a:M)).symm y)):=by
    filter_upwards [(hW a i).mem_nhds (hKW a i hx)] with y hy
    exact he a i hy
  obtain ⟨r,hr,hreg,hfinite,htriple⟩:=Zwn f hf K hK U hU hne
  have hcover (p:M): ∃ a:A.centers,p∈ tsupport (A.weight a):=by
    by_contra hn
    push Not at hn
    have hz: ∀ a:A.centers,A.weight a p=0:=
      fun a=>image_eq_zero_of_notMem_tsupport (hn a)
    have hh:=A.partition p
    simp only [hz,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hh
    exact zero_ne_one hh
  have heval (a:A.centers) {p:M} (hp:p∈ tsupport (A.weight a)) (i:ι):
      f a i (chartAt Plane (a:M) p)=ρ i p:=by
    rw [he a i (hKW a i ⟨p,hp,rfl⟩)]
    change ρ i ((chartAt Plane (a:M)).symm (chartAt Plane (a:M) p))=ρ i p
    rw [(chartAt Plane (a:M)).left_inv (hsource a hp)]
  refine ⟨r,hr,?_,?_,?_⟩
  · intro i j hij
    have hfin:(⋃ a:A.centers,(chartAt Plane (a:M)).symm ''
        (K a ∩ {x | f a i x=r i∧f a j x=r j})).Finite:=
      Set.finite_iUnion (fun a=>(hfinite a i j hij).image _)
    apply hfin.subset
    intro p hp
    obtain ⟨a,ha⟩:=hcover p
    exact mem_iUnion.mpr ⟨a,⟨chartAt Plane (a:M) p,
      ⟨⟨p,ha,rfl⟩,by
        change f a i (chartAt Plane (a:M) p)=r i∧f a j (chartAt Plane (a:M) p)=r j
        rw [heval a ha i,heval a ha j]
        exact hp⟩,
      (chartAt Plane (a:M)).left_inv (hsource a ha)⟩⟩
  · intro i j k hij hik hjk p hp
    obtain ⟨a,ha⟩:=hcover p
    apply htriple a i j k hij hik hjk (chartAt Plane (a:M) p) ⟨p,ha,rfl⟩
    simpa only [heval a ha i,heval a ha j,heval a ha k] using hp
  · intro i j hij p hi hj
    obtain ⟨a,ha⟩:=hcover p
    let x:Plane:=chartAt Plane (a:M) p
    have hx:x∈ K a:=⟨p,ha,rfl⟩
    have hh:=hreg a i j hij x hx
      ((heval a ha i).trans hi) ((heval a ha j).trans hj)
    have heq:(fun y=>zjB i j (fun k=>f a k y))=ᶠ[𝓝 x]
        (fun y=>zjB i j (fun k=>ρ k ((chartAt Plane (a:M)).symm y))):=by
      have hevery: ∀ᶠ y in 𝓝 x,∀ k,f a k y=ρ k ((chartAt Plane (a:M)).symm y):=
        eventually_all.mpr (fun k=>hgerm a k hx)
      filter_upwards [hevery] with y hy
      congr 1
      funext k
      exact hy k
    exact ⟨(a:M),hsource a ha,by rw [← heq.fderiv_eq]; exact hh⟩
end SR.FS
end
section
open scoped ContDiff
namespace SR.zai
open SM RM
lemma Zrt (A:zaS→L[ℝ] zaS)
    (hA:Function.Surjective A):zbJ A≠ 0:=by
  obtain ⟨x,hx⟩:=hA dx
  obtain ⟨y,hy⟩:=hA dy
  let B:zaS→L[ℝ] zaS:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
  have he:A.comp B=ContinuousLinearMap.id ℝ zaS:=by
    apply ContinuousLinearMap.ext
    intro v
    change A (v.1 • x+v.2 • y)=v
    rw [map_add,map_smul,map_smul,hx,hy]
    exact (zpI v).symm
  have hd:=congrArg zbJ he
  rw [zza,zJH] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd
lemma ZOr {f g:zaS→ ℝ} {x:zaS}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x)
    (hreg:Function.Surjective (fderiv ℝ (fun y=>(f y,g y)) x)):
    zde (zaz f x) (zaz g x)≠ 0:=by
  have h:=Zrt _ hreg
  have hd:fderiv ℝ (fun y=>(f y,g y)) x=(fderiv ℝ f x).prod (fderiv ℝ g x):=
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv
  rw [hd] at h
  convert h using 1
  dsimp [zbJ,zde,zaz]
  ring
end SR.zai
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zex zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
variable {ι:Type*} [Fintype ι]
lemma ZTN
    (ρ:ι→ M→ ℝ) (hρ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ρ i))
    (i j:ι) (q:M) {p:M} (hp:p∈ (chartAt Plane q).source)
    (hreg:Function.Surjective (fderiv ℝ (fun y=>zjB i j
      (fun k=>ρ k ((chartAt Plane q).symm y))) (chartAt Plane q p))):
    zde
      (zaz (ρ i ∘ (ccV q).symm) (ccV q p))
      (zaz (ρ j ∘ (ccV q).symm) (ccV q p))≠ 0:=by
  let x:Plane:=chartAt Plane q p
  let z:zaS:=ccV q p
  let F:Plane→ Plane:=fun y=>zjB i j (fun k=>ρ k ((chartAt Plane q).symm y))
  have hx:x∈ (chartAt Plane q).target:=(chartAt Plane q).map_source hp
  have hd (k:ι):DifferentiableAt ℝ (fun y=>ρ k ((chartAt Plane q).symm y)) x:=
    (((hρ k).comp_contMDiffOn (contMDiffOn_chart_symm (I:=pM) (x:=q))).contDiffOn
      x hx).contDiffAt ((chartAt Plane q).open_target.mem_nhds hx) |>.differentiableAt (by simp)
  have hF:DifferentiableAt ℝ F x:=
    (zjB i j).differentiableAt.comp x (differentiableAt_pi.mpr hd)
  have hfx:za9.symm z=x:=by
    change za9.symm (za9 (chartAt Plane q p))=x
    exact za9.symm_apply_apply x
  have heq:(fun y=>(ρ i ((ccV q).symm y),ρ j ((ccV q).symm y)))=
      za9 ∘ F ∘ za9.symm:=by
    funext y
    apply Prod.ext <;> rfl
  have hFx:HasFDerivAt F (fderiv ℝ F x) (za9.symm z):=by
    rw [hfx]
    exact hF.hasFDerivAt
  have hinner:=hFx.comp z za9.symm.hasFDerivAt
  have hcomp:=za9.hasFDerivAt.comp z hinner
  have hsurj:Function.Surjective (fderiv ℝ
      (fun y=>(ρ i ((ccV q).symm y),ρ j ((ccV q).symm y))) z):=by
    rw [heq,hcomp.fderiv]
    exact za9.surjective.comp (hreg.comp za9.symm.surjective)
  have hsmall (k:ι):DifferentiableAt ℝ (ρ k ∘ (ccV q).symm) z:=by
    have hk:DifferentiableAt ℝ (fun y=>ρ k ((chartAt Plane q).symm y))
        (za9.symm z):=by rw [hfx]; exact hd k
    exact hk.comp z za9.symm.differentiableAt
  exact ZOr (hsmall i) (hsmall j) hsurj
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zoD (center base p:M):zaS:=
  zaz ((fun x=>zcn (ccV center center)
    (ccV center x)) ∘ (ccV base).symm) (ccV base p)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zSq (i:A.centers) {r r0:ℝ}
    (hsmall:r^2 < r0^2)
    (hpos: ∀ x,0 < A.weight i x↔x∈ zcf (i:M) r0)
    {p q:M} (hp:p∈ zcL (i:M) r) (hq:p∈ (chartAt Plane q).source):
    zaz (A.zoE i ∘ (ccV q).symm) (ccV q p)=
      zoD (i:M) q p:=by
  have hqs:p∈ (ccV q).source:=by simpa only [zcD] using hq
  have ht:Tendsto (ccV q).symm (𝓝 (ccV q p)) (𝓝 p):=by
    simpa only [(ccV q).left_inv hqs] using
      ((ccV q).continuousAt_symm ((ccV q).map_source hqs)).tendsto
  have he:=(A.zSr i
    (A.zSf i hsmall hpos hp).ne').comp_tendsto ht
  unfold zaz zoD
  rw [he.fderiv_eq]
  rfl
variable {ι:Type*} [Fintype ι]
lemma ZjG
    (index:ι→ A.centers) (r r0:ι→ ℝ) (i j:ι)
    (hsmall: ∀ k,(r k)^2 < (r0 k)^2)
    (hpos: ∀ k x,0 < A.weight (index k) x↔x∈ zcf (index k:M) (r0 k))
    {p q:M} (hp:p∈ zcL (index i:M) (r i) ∩
      zcL (index j:M) (r j)) (hq:p∈ (chartAt Plane q).source)
    (hreg:Function.Surjective (fderiv ℝ (fun y=>zex.zjB i j
      (fun k=>A.zoE (index k) ((chartAt Plane q).symm y))) (chartAt Plane q p))):
    zde (zoD (index i:M) q p)
      (zoD (index j:M) q p)≠ 0:=by
  have hh:=ZTN (fun k=>A.zoE (index k))
    (fun k=>A.zSs (index k)) i j q hq hreg
  rw [A.zSq (index i) (hsmall i) (hpos i) hp.1 hq,
    A.zSq (index j) (hsmall j) (hpos j) hp.2 hq] at hh
  exact hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zwm
    (index:ι→ A.centers) (r0 lo hi:ι→ ℝ)
    (hlo: ∀ i,0 < lo i) (hlohi: ∀ i,lo i < hi i) (hhi: ∀ i,hi i < r0 i)
    (hpos: ∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r0 i)):
    ∃ r:ι→ ℝ,(∀ i,lo i < r i∧r i < hi i)∧
      (∀ i j,i≠ j→ (zcL (index i:M) (r i) ∩
        zcL (index j:M) (r j)).Finite)∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        zcL (index i:M) (r i) ∩ zcL (index j:M) (r j) ∩
          zcL (index k:M) (r k)= ∅)∧
      (∀ i j,i≠ j→ ∀ p∈ zcL (index i:M) (r i) ∩
          zcL (index j:M) (r j),
        ∃ q:M,p∈ (chartAt Plane q).source∧
          Function.Surjective (fderiv ℝ (fun y=>zjB i j
            (fun k=>A.zoE (index k) ((chartAt Plane q).symm y)))
            (chartAt Plane q p))):=by
  let U:Set (ι→ ℝ):={s | ∀ i,(lo i)^2 < s i∧s i < (hi i)^2}
  have hU:IsOpen U:=by
    have heq:U= ⋂ i,{s:ι→ ℝ | (lo i)^2 < s i∧s i < (hi i)^2}:=by
      ext s
      simp only [mem_iInter,mem_ofPred_eq]
      rfl
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hUexists:U.Nonempty:=by
    refine ⟨fun i=>((lo i)^2+(hi i)^2)/2,?_⟩
    intro i
    have hl:=hlo i
    have hh:=hlohi i
    constructor <;> nlinarith
  obtain ⟨s,hs,hfinite,htriple,hregular⟩:=Zwq A
    (fun i=>A.zoE (index i)) (fun i=>A.zSs (index i))
    U hU hUexists
  let r:ι→ ℝ:=fun i=>Real.sqrt (s i)
  have hspos (i:ι):0 < s i:=(sq_nonneg (lo i)).trans_lt (hs i).1
  have hrsq (i:ι):(r i)^2=s i:=Real.sq_sqrt (hspos i).le
  have hrpos (i:ι):0 < r i:=Real.sqrt_pos.mpr (hspos i)
  have hb (i:ι):lo i < r i∧r i < hi i:=by
    have hl:=hlo i
    have hh:=hlohi i
    have hsq:=hrsq i
    have hposr:=hrpos i
    have hs':=hs i
    constructor <;> nlinarith
  have hsmall (i:ι):(r i)^2 < (r0 i)^2:=by
    have h1:=(hb i).2
    have h2:=hhi i
    have h3:=hrpos i
    nlinarith
  have heval (i:ι) {p:M} (hp:p∈ zcL (index i:M) (r i)):
      A.zoE (index i) p=s i:=
    (A.Zna (index i) (hsmall i) (hpos i) hp).trans (hrsq i)
  refine ⟨r,hb,?_,?_,?_⟩
  · intro i j hij
    exact (hfinite i j hij).subset (fun p hp=>⟨heval i hp.1,heval j hp.2⟩)
  · intro i j k hij hik hjk
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact htriple i j k hij hik hjk p ⟨heval i hp.1.1,heval j hp.1.2,heval k hp.2⟩
  · intro i j hij p hp
    exact hregular i j hij p (heval i hp.1) (heval j hp.2)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zxc
    (index:ι→ A.centers) (r0 lo hi:ι→ ℝ)
    (hlo: ∀ i,0 < lo i) (hlohi: ∀ i,lo i < hi i) (hhi: ∀ i,hi i < r0 i)
    (hpos: ∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r0 i)):
    ∃ r:ι→ ℝ,(∀ i,lo i < r i∧r i < hi i)∧
      (∀ i j,i≠ j→ (zcL (index i:M) (r i) ∩
        zcL (index j:M) (r j)).Finite)∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        zcL (index i:M) (r i) ∩ zcL (index j:M) (r j) ∩
          zcL (index k:M) (r k)= ∅)∧
      (∀ i j,i≠ j→ ∀ p∈ zcL (index i:M) (r i) ∩
          zcL (index j:M) (r j),
        ∃ q:M,p∈ (ccV q).source∧
          zde (zoD (index i:M) q p)
            (zoD (index j:M) q p)≠ 0):=by
  obtain ⟨r,hr,hfinite,htriple,hregular⟩:=
    A.Zwm index r0 lo hi hlo hlohi hhi hpos
  have hsmall (i:ι):(r i)^2 < (r0 i)^2:=by
    have h1:=hlo i
    have h2:=hr i
    have h3:=hhi i
    nlinarith
  refine ⟨r,hr,hfinite,htriple,?_⟩
  intro i j hij p hp
  obtain ⟨q,hq,hreg⟩:=hregular i j hij p hp
  exact ⟨q,by simpa only [zcD] using hq,
    A.ZjG index r r0 i j hsmall hpos hp hq hreg⟩
end SmoothingAtlas
public def znE (center:ι→ M) (r:ι→ ℝ):Set M:=
  ⋃ a:zCi ι,zcL (center a.1.1) (r a.1.1) ∩
    zcL (center a.1.2) (r a.1.2)
omit [IsManifold pM ∞ M] [CompactSpace M] [DecidableEq ι] in
lemma Zne (center:ι→ M) (r:ι→ ℝ)
    (hfinite: ∀ i j,i≠ j→ (zcL (center i) (r i) ∩
      zcL (center j) (r j)).Finite):(znE center r).Finite:=
  Set.finite_iUnion (fun a=>hfinite a.1.1 a.1.2 a.2)
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι] [DecidableEq ι]
omit [CompactSpace M] [T2Space M] [Fintype ι] [DecidableEq ι] in
lemma zRI (curves:ι→ zcb B) (r:ι→ ℝ)
    (hc: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j)):
    zdB curves univ=znE (fun j=>((curves j).index:M)) r:=by
  ext p
  constructor
  · rintro ⟨j,_,k,_,hjk,hj,hk⟩
    exact mem_iUnion.mpr ⟨⟨(j,k),hjk⟩,by rw [← hc j,← hc k]; exact ⟨hj,hk⟩⟩
  · intro hp
    obtain ⟨⟨⟨j,k⟩,hjk⟩,hp⟩:=mem_iUnion.mp hp
    exact ⟨j,mem_univ _,k,mem_univ _,hjk,by simpa only [hc] using hp.1,
      by simpa only [hc] using hp.2⟩
omit [CompactSpace M] [Fintype ι] [DecidableEq ι] in
lemma ZLc (curves:ι→ zcb B)
    (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hc: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j))
    (hreg: ∀ j,zbU ((curves j).index:M) (r j) ⊆
      (ccV ((curves j).index:M)).target)
    (hcover: ∀ j x,x∈ zbU ((curves j).index:M) (r j)→
      zac.symm x∈ (curves j).phase.source)
    (ell:ι→ Base) (L:ι→ ℝ)
    (hphase: ∀ j x,(zac ((curves j).phase x)).1=
      zce (ell j) (L j) (ccV ((curves j).index:M) (curves j).index)
        (zac x))
    (hind: ∀ j k,j≠ k→ ∀ p∈ znE (fun j=>((curves j).index:M)) r,
      p∈ (ccV ((curves j).index:M)).source→
      p∈ (ccV ((curves k).index:M)).source→
      zde
        (zaz (zfG ((curves j).index:M) (ell j) (L j) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))
        (zaz (zfG ((curves k).index:M) (ell k) (L k) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))≠ 0)
    (a j:ι) (hja:j≠ a) {p:M}
    (hp:p∈ zdB curves univ ∩ zcf ((curves a).index:M) (r a))
    (hpj:p∈ (curves j).carrier):((curves j).zmH (curves a) p).1≠ 0:=by
  have hps:=B.zSu (curves a).index (hr a) (hreg a)
    (curves a).phase (hcover a) (subset_closure hp.2)
  have hqj:p∈ (ccV ((curves j).index:M)).source:=by
    rw [zcD,← chart_source]
    exact ((curves j).source hpj).1
  have hqa:p∈ (ccV ((curves a).index:M)).source:=by
    rw [zcD,← chart_source]
    exact hps.1
  apply (curves j).Zuz (curves a) ((curves j).index:M)
    (zfG ((curves j).index:M) (ell j) (L j))
    (zfG ((curves a).index:M) (ell a) (L a))
    (zRM _ _ _ _ (hphase j)) (zRM _ _ _ _ (hphase a))
    hqj hpj hps
  apply hind j a hja p _ hqj hqa
  rw [← zRI curves r hc]
  exact hp.1
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι] [DecidableEq ι]
 theorem circular_boundary_removal_step (curves:ι→ zcb B) (a:ι)
    (r r₀ R:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hrr₀:(r a)^2 < (r₀ a)^2) (hrR:r a < R a)
    (hpos: ∀ p,0 < B.weight (curves a).index p↔
      p∈ zcf ((curves a).index:M) (r₀ a))
    (hreg: ∀ j,zbU ((curves j).index:M) (r j) ⊆
      (ccV ((curves j).index:M)).target)
    (hcarrier: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j))
    (hcover: ∀ j x,x∈ zbU ((curves j).index:M) (r j)→
      zac.symm x∈ (curves j).phase.source)
    (ell:ι→ Base) (L:ι→ ℝ)
    (hphase: ∀ j x,(zac ((curves j).phase x)).1=
      zce (ell j) (L j) (ccV ((curves j).index:M) (curves j).index)
        (zac x))
    (hpair: ∀ j k,j≠ k→ ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅)
    (htan: ∀ j,(zlO ((curves a).index:M) ((curves j).index:M)
      (ell a) (L a) (r j) (r a)).Finite)
    (hind: ∀ j k,j≠ k→ ∀ p∈ znE (fun j=>((curves j).index:M)) r,
      p∈ (ccV ((curves j).index:M)).source→
      p∈ (ccV ((curves k).index:M)).source→
      zde
        (zaz (zfG ((curves j).index:M) (ell j) (L j) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))
        (zaz (zfG ((curves k).index:M) (ell k) (L k) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))≠ 0)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) (hgeom:zgf curves (zdB curves univ) F n)
    (hconvex: ∀ p∈ tsupport (B.weight (curves a).index),
      ‖ccV ((curves a).index:M) p-ccV ((curves a).index:M) (curves a).index‖ ≤ R a→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g ((curves a).index:M))
        (zce (ell a) (L a) (ccV ((curves a).index:M) (curves a).index))
        (ccV ((curves a).index:M) p) v v)
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p)
    (hamppos: ∀ p,0 < amp p↔p∈ zcf ((curves a).index:M) (r a))
    (hphi: ∀ p∈ zcf ((curves a).index:M) (r a),
      phi=ᶠ[𝓝 p] (fun q=>((curves a).phase (chart ((curves a).index:M) q)) 0))
    (data:zaI g F) (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        zgf (fun j:{j:ι // j≠ a}=>curves j)
          (zdB (fun j:{j:ι // j≠ a}=>curves j) univ) W N:=by
  classical
  apply (curves a).ZNX hF n (hr a) hrr₀ hrR hpos (hreg a)
    (hcarrier a) (hcover a) (ell a) (L a)
    (fun x=>by exact hphase a (zac.symm x)) hconvex
    (fun p hp=>⟨hgeom.nonzero a p hp,hgeom.avoids a p hp⟩)
    hamp hamp0 hamppos hphi (fun j:{j:ι // j≠ a}=>curves j)
    (fun j=>r j) (fun j=>hr j) (fun j=>hcarrier j) (fun j=>hreg j)
    (fun j k hjk=>hpair j k (fun h=>hjk (Subtype.ext h)))
    (fun j k l hjk hjl hkl=>htriple j k l
      (fun h=>hjk (Subtype.ext h)) (fun h=>hjl (Subtype.ext h)) (fun h=>hkl (Subtype.ext h)))
    (ZOB curves a htriple) (hgeom.remove a)
    (hgeom.ZOA a) ?_ (fun j=>htan j) data h htarget
  intro j p hp hpj
  exact ZLc curves r hr hcarrier hreg hcover ell L hphase hind a j j.2
    ⟨Zex curves a hp.1,hp.2⟩ hpj
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
public structure zfD (B:SmoothingAtlas M) (ι:Type*) [Fintype ι] where
  curves:ι→ zcb B
  radius:ι→ ℝ
  outerRadius:ι→ ℝ
  chartRadius:ι→ ℝ
  linearPart:ι→ Base
  convexPart:ι→ ℝ
  radius_pos: ∀ a,0 < radius a
  radius_outer: ∀ a,(radius a)^2 < (outerRadius a)^2
  radius_chart: ∀ a,radius a < chartRadius a
  weight_positive: ∀ a p,0 < B.weight (curves a).index p↔
    p∈ zcf ((curves a).index:M) (outerRadius a)
  region: ∀ a,zbU ((curves a).index:M) (radius a) ⊆
    (ccV ((curves a).index:M)).target
  carrier: ∀ a,(curves a).carrier=zcL ((curves a).index:M) (radius a)
  cover: ∀ a x,x∈ zbU ((curves a).index:M) (radius a)→
    zac.symm x∈ (curves a).phase.source
  first_coordinate: ∀ a x,(zac ((curves a).phase x)).1=
    zce (linearPart a) (convexPart a)
      (ccV ((curves a).index:M) (curves a).index) (zac x)
  pair_finite: ∀ a b,a≠ b→ ((curves a).carrier ∩ (curves b).carrier).Finite
  triple_empty: ∀ a b c,a≠ b→ a≠ c→ b≠ c→
    (curves a).carrier ∩ (curves b).carrier ∩ (curves c).carrier= ∅
  tangencies_finite: ∀ a b,(zlO ((curves a).index:M) ((curves b).index:M)
    (linearPart a) (convexPart a) (radius b) (radius a)).Finite
  independent: ∀ a b,a≠ b→ ∀ p∈ zdB curves univ,
    p∈ (ccV ((curves a).index:M)).source→
    p∈ (ccV ((curves b).index:M)).source→
    zde
      (zaz (zfG ((curves a).index:M) (linearPart a) (convexPart a) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))
      (zaz (zfG ((curves b).index:M) (linearPart b) (convexPart b) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))≠ 0
  amplitude:ι→ M→ ℝ
  phase:ι→ M→ ℝ
  zgP: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phase a)
  zgh: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amplitude a)
  amplitude_nonneg: ∀ a p,0≤ amplitude a p
  amplitude_positive: ∀ a p,0 < amplitude a p↔
    p∈ zcf ((curves a).index:M) (radius a)
  phase_germ: ∀ a p,p∈ zcf ((curves a).index:M) (radius a)→
    phase a=ᶠ[𝓝 p] (fun q=>((curves a).phase (chart ((curves a).index:M) q)) 0)
namespace zfD
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
 public def restrict (d:zfD B ι) {κ:Type*} [Fintype κ]
    (f:κ→ ι) (hf:Function.Injective f):zfD B κ where
  curves:=d.curves ∘ f
  radius:=d.radius ∘ f
  outerRadius:=d.outerRadius ∘ f
  chartRadius:=d.chartRadius ∘ f
  linearPart:=d.linearPart ∘ f
  convexPart:=d.convexPart ∘ f
  radius_pos a:=d.radius_pos (f a)
  radius_outer a:=d.radius_outer (f a)
  radius_chart a:=d.radius_chart (f a)
  weight_positive a:=d.weight_positive (f a)
  region a:=d.region (f a)
  carrier a:=d.carrier (f a)
  cover a:=d.cover (f a)
  first_coordinate a:=d.first_coordinate (f a)
  pair_finite a b hab:=d.pair_finite (f a) (f b) (fun h=>hab (hf h))
  triple_empty a b c hab hac hbc:=d.triple_empty (f a) (f b) (f c)
    (fun h=>hab (hf h)) (fun h=>hac (hf h)) (fun h=>hbc (hf h))
  tangencies_finite a b:=d.tangencies_finite (f a) (f b)
  independent a b hab p hp hpa hpb:=by
    apply d.independent (f a) (f b) (fun h=>hab (hf h)) p _ hpa hpb
    obtain ⟨j,_,k,_,hjk,hj,hk⟩:=hp
    exact ⟨f j,mem_univ _,f k,mem_univ _,fun h=>hjk (hf h),hj,hk⟩
  amplitude:=d.amplitude ∘ f
  phase:=d.phase ∘ f
  zgP a:=d.zgP (f a)
  zgh a:=d.zgh (f a)
  amplitude_nonneg a:=d.amplitude_nonneg (f a)
  amplitude_positive a:=d.amplitude_positive (f a)
  phase_germ a:=d.phase_germ (f a)
 theorem one_step [DecidableEq ι] (d:zfD B ι) (a:ι)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) (hgeom:zgf d.curves (zdB d.curves univ) F n)
    (hconvex: ∀ p∈ tsupport (B.weight (d.curves a).index),
      ‖ccV ((d.curves a).index:M) p-ccV ((d.curves a).index:M) (d.curves a).index‖ ≤ d.chartRadius a→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g ((d.curves a).index:M))
        (zce (d.linearPart a) (d.convexPart a)
          (ccV ((d.curves a).index:M) (d.curves a).index))
        (ccV ((d.curves a).index:M) p) v v)
    (data:zaI g F) (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        zgf (fun j:{j:ι // j≠ a}=>d.curves j)
          (zdB (fun j:{j:ι // j≠ a}=>d.curves j) univ) W N:=by
  apply circular_boundary_removal_step d.curves a d.radius d.outerRadius d.chartRadius
    d.radius_pos (d.radius_outer a) (d.radius_chart a) (d.weight_positive a) d.region d.carrier d.cover
    d.linearPart d.convexPart d.first_coordinate d.pair_finite d.triple_empty
    (d.tangencies_finite a) ?_ hF n hgeom hconvex (d.zgh a)
    (d.amplitude_nonneg a) (d.amplitude_positive a) (d.phase_germ a) data h htarget
  intro j k hjk p hp hj hk
  apply d.independent j k hjk p _ hj hk
  rwa [zRI d.curves d.radius d.carrier]
end zfD
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zfD
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public def zvB (d:zfD B ι) (g:SmoothMetric M) (a:ι):Prop:=
  ∀ p∈ tsupport (B.weight (d.curves a).index),
    ‖ccV ((d.curves a).index:M) p-ccV ((d.curves a).index:M) (d.curves a).index‖ ≤ d.chartRadius a→
    ∀ v:Base,v≠ 0→ 0 < zcp (zbP g ((d.curves a).index:M))
      (zce (d.linearPart a) (d.convexPart a)
        (ccV ((d.curves a).index:M) (d.curves a).index))
      (ccV ((d.curves a).index:M) p) v v
 theorem realize_sequence (N:ℕ):
    ∀ (d:zfD B (Fin N)) (g:Fin (N+1)→ SmoothMetric M),
    (∀ a:Fin N,(g a.succ).inner=(g a.castSucc).inner +
      (fun p=>(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p))→
    (∀ a:Fin N,d.zvB (g a.castSucc) a)→
    ∀ (F:M→ Space) (n:zct F),
    IsSmoothIsometricImmersion M (g 0) F→ zaI (g 0) F→
    zgf d.curves (zdB d.curves univ) F n→
    ∃ W:M→ Space,IsSmoothIsometricImmersion M (g (Fin.last N)) W∧
      Nonempty (zaI (g (Fin.last N)) W)∧Nonempty (zct W):=by
  classical
  induction N with
  | zero=>
    intro d g _ _ F n hF data _
    exact ⟨F,hF,⟨data⟩,⟨n⟩⟩
  | succ N ih=>
    intro d g hstep hconvex F n hF data hgeom
    obtain ⟨W,hW,⟨good⟩,normal,hnew⟩:=d.one_step 0 hF n hgeom (hconvex 0) data
      (g (Fin.succ 0)) (hstep 0)
    let d':=d.restrict (Fin.succ:Fin N→ Fin (N+1)) (Fin.succ_injective N)
    let g':Fin (N+1)→ SmoothMetric M:=fun a=>g a.succ
    have hstep' (a:Fin N):(g' a.succ).inner=(g' a.castSucc).inner +
        (fun p=>(d'.amplitude a p)^2 • SmoothingAtlas.zgt (d'.phase a) p):=by
      simpa only [g',d',restrict,Function.comp_apply,zvB,Fin.succ_castSucc] using hstep a.succ
    have hconvex' (a:Fin N):d'.zvB (g' a.castSucc) a:=by
      simpa only [g',d',restrict,Function.comp_apply,zvB,Fin.succ_castSucc] using hconvex a.succ
    let f:Fin N→ {j:Fin (N+1) // j≠ 0}:=fun a=>⟨a.succ,Fin.succ_ne_zero a⟩
    have hf:Function.Injective f:=by
      intro a b hab
      exact Fin.succ_injective N (congrArg Subtype.val hab)
    have hsub:zdB d'.curves univ ⊆
        zdB (fun j:{j:Fin (N+1) // j≠ 0}=>d.curves j) univ:=by
      rintro p ⟨a,_,b,_,hab,ha,hb⟩
      exact ⟨f a,mem_univ _,f b,mem_univ _,fun h=>hab (hf h),ha,hb⟩
    have hgeom':zgf d'.curves (zdB d'.curves univ) W normal:=
      hnew.restrict f hf hsub
    obtain ⟨V,hV,hgood,hN⟩:=ih d' g' hstep' hconvex' W normal hW good hgeom'
    exact ⟨V,hV,hgood,hN⟩
end zfD
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS.zfh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xaz:NormedAddCommGroup TF:=inferInstance
local instance XaA:NormedSpace ℝ TF:=inferInstance
local instance Xax: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xay: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XaB (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XaC (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {ι:Type*} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
public def znP (N:ℕ) (a:ι) (p:M):ℝ:=
  d.amplitude a p/Real.sqrt (N:ℝ)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zVw (N:ℕ) (a:ι) (p:M):
    (d.znP N a p)^2=(N:ℝ)⁻¹*(d.amplitude a p)^2:=by
  rw [znP,div_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  exact div_eq_inv_mul _ _
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt2 (N:ℕ) (a:ι):
    ContMDiff pM 𝓘(ℝ) ∞ (d.znP N a):=
  (d.smoothAmplitude a).div_const _
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt1 {N:ℕ} (hN:0 < N) (a:ι) (p:M):
    0 < d.znP N a p↔0 < d.amplitude a p:=
  div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by exact_mod_cast hN))
lemma Xha (A:SmoothingAtlas M) (g:SmoothMetric M) (N:ℕ):
    (d.zlT A g N 0 ∅).inner=g.inner:=by
  funext p
  change g.inner p+d.zht N 0 ∅ p=g.inner p
  rw [d.zKm]
  simp
lemma Xhb [DecidableEq ι] (A:SmoothingAtlas M) (g:SmoothMetric M)
    (N c:ℕ) (s:Finset ι) (a:ι) (ha:a ∉ s) (p:M)
    (v w:TangentSpace pM p):
    (d.zlT A g N c (insert a s)).inner p v w=
      (d.zlT A g N c s).inner p v w+(d.znP N a p)^2*
        (show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p v)*
        (show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p w):=by
  change (g.inner p+d.zht N c (insert a s) p) v w=_
  rw [d.Zt6 N c s a ha p]
  change g.inner p v w+(d.zht N c s p v w+(N:ℝ)⁻¹*d.term a p v w)=_
  rw [d.zHo,d.zVw]
  change g.inner p v w+(_+_)=(g.inner p v w+d.zht N c s p v w)+_
  ring
lemma Xg9 (e:zfh ι u) (A:SmoothingAtlas M)
    (g:SmoothMetric M) (N c:ℕ):
    (d.zlT A g N c Finset.univ).inner=(e.zlT A g N (c+1) ∅).inner:=by
  funext p
  change g.inner p+d.zht N c Finset.univ p=g.inner p+e.zht N (c+1) ∅ p
  rw [d.Zt5,e.zKm]
lemma Xg8 (A:SmoothingAtlas M) (g:SmoothMetric M) {N:ℕ} (hN:0 < N):
    (d.zlT A g N N ∅).inner=g.inner+u:=by
  funext p
  change g.inner p+d.zht N N ∅ p=g.inner p+u p
  rw [d.zKm,div_self (by exact_mod_cast (Nat.ne_of_gt hN)),one_smul]
end SR.FS.zfh
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR.FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xy1:NormedAddCommGroup TF:=inferInstance
local instance Xy2:NormedSpace ℝ TF:=inferInstance
local instance XyZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xy0: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xy3 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xy4 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
omit [CompactSpace M] [T2Space M] in
lemma zE1 {g h:SmoothMetric M} (he:g.inner=h.inner):g=h:=by
  cases g
  cases h
  cases he
  rfl
namespace zfD
variable {B:SmoothingAtlas M} {N:ℕ} (d:zfD B (Fin N))
public def zx6 (p:M):CT p:=
  ∑ a,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p
public def zOZ:zfh (Fin N) d.zx6 where
  amplitude:=d.amplitude
  phase:=d.phase
  smoothAmplitude:=d.zgh
  smoothPhase:=d.zgP
  sum_eq _:=rfl
public def zhn (k:Fin (N+1)):Finset (Fin N):=
  Finset.univ.filter (fun a=>a.val < k.val)
lemma ZK4:zhn (0:Fin (N+1))= ∅ :=by
  ext a
  simp [zhn]
lemma ZK2:zhn (Fin.last N)=Finset.univ:=by
  ext a
  simp [zhn]
lemma ZK3 (a:Fin N):zhn a.succ=insert a (zhn a.castSucc):=by
  ext b
  simp only [zhn,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Fin.val_succ,Fin.val_castSucc]
  constructor
  · intro h
    by_cases he:b=a
    · exact Or.inl he
    · exact Or.inr (by have hn:b.val≠ a.val:=fun h=>he (Fin.ext h); omega)
  · intro h
    rcases h with rfl | h <;> omega
lemma ZGP (a:Fin N):a ∉ zhn a.castSucc:=by
  simp [zhn]
public def zkU (g:SmoothMetric M) (k:Fin (N+1)):SmoothMetric M:=
  d.zOZ.zlT B g 1 0 (zhn k)
omit [T2Space M] in
lemma zAZ (g:SmoothMetric M) (k:Fin (N+1)):
    (d.zkU g k).inner=g.inner +
      (fun p=> ∑ a∈ zhn k,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p):=by
  funext p
  change g.inner p + (d.zOZ.zht 1 0 (zhn k) p)=_
  simp [zfh.zht,zfh.term,zOZ]
omit [T2Space M] in
lemma ZK8 (g:SmoothMetric M):d.zkU g 0=g:=by
  apply zE1
  rw [d.zAZ,ZK4]
  funext p
  simp
omit [T2Space M] in
lemma ZK7 (g:SmoothMetric M) (a:Fin N):
    (d.zkU g a.succ).inner=(d.zkU g a.castSucc).inner +
      (fun p=>(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p):=by
  rw [d.zAZ,d.zAZ,ZK3]
  funext p
  simp only [Pi.add_apply,Finset.sum_insert (ZGP a)]
  abel
omit [T2Space M] in
lemma ZK6 (g:SmoothMetric M):
    (d.zkU g (Fin.last N)).inner=g.inner+d.zx6:=by
  rw [d.zAZ,ZK2]
  rfl
 theorem realize_total (g h:SmoothMetric M)
    (htarget:h.inner=g.inner+d.zx6)
    (hconvex: ∀ a:Fin N,d.zvB (d.zkU g a.castSucc) a)
    {F:M→ Space} (n:zct F) (hF:IsSmoothIsometricImmersion M g F)
    (data:zaI g F)
    (hgeom:zgf d.curves (zdB d.curves univ) F n):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W):=by
  have hstart:d.zkU g 0=g:=d.ZK8 g
  have hend:d.zkU g (Fin.last N)=h:=
    zE1 ((d.ZK6 g).trans htarget.symm)
  have hF':IsSmoothIsometricImmersion M (d.zkU g 0) F:=by rwa [hstart]
  have hdata:zaI (d.zkU g 0) F:=by rwa [hstart]
  obtain ⟨W,hW,hgood,_⟩:=realize_sequence N d (d.zkU g)
    (d.ZK7 g) hconvex F n hF' hdata hgeom
  rw [hend] at hW hgood
  exact ⟨W,hW,hgood⟩
end zfD
end SR.FS
end
section
open scoped BigOperators
namespace SR.FS
lemma Zye {m j j' k k':ℕ} (hj:j < m) (hj':j' < m):
    j'+m*k' < j+m*k↔k' < k ∨ k'=k∧j' < j:=by
  by_cases hk:k' < k
  · have hb:=Nat.mul_le_mul_left m hk
    simp only [Nat.mul_succ] at hb
    constructor
    · exact fun _=>Or.inl hk
    · intro _
      nlinarith
  by_cases he:k'=k
  · subst k'
    simp only [lt_self_iff_false,false_or,true_and]
    omega
  · have hk':k < k':=by omega
    have hb:=Nat.mul_le_mul_left m hk'
    simp only [Nat.mul_succ] at hb
    constructor
    · intro h
      exfalso
      nlinarith
    · rintro (h | ⟨h,_⟩) <;> contradiction
 theorem finite_cycle_prefix_sum {V:Type*} [AddCommMonoid V] {N m:ℕ}
    (T:Fin N→ Fin m→ V) (u:V) (hsum: ∀ k,∑ j,T k j=u)
    (k:Fin N) (j:Fin m):
    (∑ a∈ zfD.zhn
        ((finProdFinEquiv (k,j)).castSucc),
      T a.divNat a.modNat)=
      k.val • u + ∑ b∈ zfD.zhn j.castSucc,T k b:=by
  classical
  have horder (k':Fin N) (j':Fin m):
      (finProdFinEquiv (k',j')).val < (finProdFinEquiv (k,j)).val↔
        k'.val < k.val ∨ k'=k∧j'.val < j.val:=by
    change j'.val+m*k'.val < j.val+m*k.val↔_
    rw [Fin.ext_iff]
    exact Zye j.isLt j'.isLt
  have hprefix:(∑ a∈ zfD.zhn
        ((finProdFinEquiv (k,j)).castSucc),T a.divNat a.modNat)=
      ∑ k':Fin N,∑ j':Fin m,
        if k'.val < k.val ∨ k'=k∧j'.val < j.val then T k' j' else 0:=by
    rw [zfD.zhn,Finset.sum_filter]
    rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k' _
    apply Finset.sum_congr rfl
    intro j' _
    have hinv:(finProdFinEquiv (k',j')).divNat=k'∧
        (finProdFinEquiv (k',j')).modNat=j':=by
      exact Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k',j'))
    simp only [Fin.val_castSucc,horder,hinv.1,hinv.2]
  rw [hprefix]
  have hinner (k':Fin N):
      (∑ j':Fin m,if k'.val < k.val ∨ k'=k∧j'.val < j.val then T k' j' else 0)=
      (if k'.val < k.val then u else 0) +
        (if k'=k then ∑ b∈ zfD.zhn j.castSucc,T k b else 0):=by
    by_cases hk:k'.val < k.val
    · have hne:k'≠ k:=by intro h; subst k'; omega
      simp [hk,hne,hsum]
    · by_cases he:k'=k
      · subst k'
        simp [zfD.zhn,Finset.sum_filter]
      · simp [hk,he]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hcount:(∑ k':Fin N,if k'.val < k.val then u else 0)=k.val • u:=by
    rw [← Finset.sum_filter,Finset.sum_const]
    congr 1
    have hf:Finset.univ.filter (fun k':Fin N=>k'.val < k.val)=Finset.Iio k:=by
      ext a
      simp
    rw [hf,Fin.card_Iio]
  rw [hcount]
  simp
lemma Zyf {V:Type*} [AddCommMonoid V] {N m:ℕ}
    (T:Fin N→ Fin m→ V) (u:V) (hsum: ∀ k,∑ j,T k j=u):
    (∑ a:Fin (N*m),T a.divNat a.modNat)=N • u:=by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  have hinv (k:Fin N) (j:Fin m):
      (finProdFinEquiv (k,j)).divNat=k∧(finProdFinEquiv (k,j)).modNat=j:=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,j))
  simp_rw [(hinv _ _).1,(hinv _ _).2,hsum]
  simp
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR.FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xj9:NormedAddCommGroup TF:=inferInstance
local instance Xka:NormedSpace ℝ TF:=inferInstance
local instance Xj7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xj8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xkb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xkc (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zfD
variable {B:SmoothingAtlas M} {N m:ℕ}
    (d:zfD B (Fin (N*m)))
    {u: ∀ p:M,CT p}
    (f:Fin N→ zfh (Fin m) u)
    (ha: ∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)
    (hp: ∀ a,d.phase a=(f a.divNat).phase a.modNat)
include f ha hp
omit [CompactSpace M] [T2Space M] in
lemma zXt (a:Fin (N*m)) (p:M):
    (d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p=
      (N:ℝ)⁻¹ • (f a.divNat).term a.modNat p:=by
  rw [ha,hp,zfh.zVw]
  simp only [zfh.term,smul_smul]
omit [T2Space M] in
lemma ZK5 (g:SmoothMetric M) (k:Fin N) (j:Fin m):
    d.zkU g (finProdFinEquiv (k,j)).castSucc=
      (f k).zlT B g N k.val (zhn j.castSucc):=by
  apply zE1
  rw [d.zAZ]
  funext p
  change g.inner p + _=g.inner p + (f k).zht N k.val (zhn j.castSucc) p
  congr 1
  simp_rw [d.zXt f ha hp]
  rw [← Finset.smul_sum]
  rw [finite_cycle_prefix_sum (fun a b=>(f a).term b p) (u p)
    (fun a=>(f a).sum_eq p) k j]
  rw [smul_add,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  change ((N:ℝ)⁻¹ * (k.val:ℝ)) • u p + _=_
  rw [mul_comm]
  rfl
omit [CompactSpace M] [T2Space M] in
lemma ZhT (hN:0 < N):d.zx6=u:=by
  funext p
  change (∑ a,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p)=u p
  simp_rw [d.zXt f ha hp]
  rw [← Finset.smul_sum,Zyf (fun a b=>(f a).term b p) (u p)
    (fun a=>(f a).sum_eq p),← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hN)),one_smul]
end zfD
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XuR:NormedAddCommGroup TF:=inferInstance
local instance XuS:NormedSpace ℝ TF:=inferInstance
local instance XuP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XuQ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XuT (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XuU (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWC (m:ℕ) {T: ∀ p:M,CT p}
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p))):
    ∃ C:ℝ,0≤ C∧A.TW 1 m C T:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (A.zgW A.zap A.zb1 i hT)
    (zjW (i:M) (A.weight_support i) (A.zdm A.zap i T)) m
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),fun i=> ?_⟩
  exact (hb i).mono_const (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))
lemma zQa {C:ℝ} (hC:0≤ C) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ F:M→ Space,ContMDiff pM sM ∞ F→
      A.WB 1 (m+1) C F→ A.TW 1 m D (zaA F):=by
  obtain ⟨D,hD,hbound⟩:=A.zLt m 0 C le_rfl hC
  refine ⟨D,hD,fun F hF hb=> ?_⟩
  have hz:A.WB 1 (m+1) (0*(1*1)) (0:M→ Space):=by
    intro i
    simp only [zero_mul]
    change WE.WB univ 1 (m+1) 0 (localize (i:M) (A.weight i) 0)
    have he:localize (i:M) (A.weight i) (0:M→ Space)=0:=by
      funext x
      by_cases hx:x∈ (chart (i:M)).target <;> simp [localize,hx]
    rw [he]
    exact zdF univ 1 (m+1)
  have ht:=hbound 1 1 zero_lt_one le_rfl zero_le_one le_rfl 0 F
    contMDiff_const hF hz (by simpa only [one_pow,mul_one] using hb)
  have he:zbN (0:M→ Space) F=0:=by
    funext p
    ext v w
    change inner ℝ (show Space from mfderiv pM sM (0:M→ Space) p v)
        (show Space from mfderiv pM sM F p w) +
      inner ℝ (show Space from mfderiv pM sM F p v)
        (show Space from mfderiv pM sM (0:M→ Space) p w)=0
    have hd:(mfderiv pM sM (fun _:M=>(0:Space)) p:
        TangentSpace pM p→L[ℝ] Space)=0:=mfderiv_const
    change inner ℝ ((mfderiv pM sM (fun _:M=>(0:Space)) p) v)
        (show Space from mfderiv pM sM F p w) +
      inner ℝ (show Space from mfderiv pM sM F p v)
        ((mfderiv pM sM (fun _:M=>(0:Space)) p) w)=0
    rw [hd]
    change inner ℝ (0:Space) (show Space from mfderiv pM sM F p w) +
      inner ℝ (show Space from mfderiv pM sM F p v) (0:Space)=0
    rw [inner_zero_left,inner_zero_right,add_zero]
  simpa only [he,zero_add,one_pow,div_one,mul_one] using ht
lemma ZWo (g:SmoothMetric M) {C:ℝ} (hC:0≤ C)
    (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
      (hshort: ∀ p v,zcy F p v v≤ (1/2:ℝ)*g.inner p v v),
      A.WB 1 (m+1) C F→ ∀ s:ℝ,∀ hs:0≤ s,s≤ 1→
      A.TW 1 m D (A.zxL g hF hshort hI s hs).inner:=by
  obtain ⟨D,hD,hb⟩:=A.zQa hC m
  obtain ⟨E,hE,he⟩:=A.zWC m g.contMDiff
  refine ⟨D+E,add_nonneg hD hE,?_⟩
  intro F hF hI hshort hFC s hs hs1
  have hleft:=A.ziV (A.zgL hF) (hb F hF hFC) (1-s)
  have hright:=A.ziV g.contMDiff he s
  have hsum:=A.zia (A.zgL hF).const_smul_section
    g.contMDiff.const_smul_section zero_le_one hleft hright
  have hid:(A.zxL g hF hshort hI s hs).inner=
      (1-s) • zaA F+s • g.inner:=by
    funext p
    ext v w
    exact A.zOQ g hF hshort hI s hs p v w
  rw [hid]
  intro i
  apply (hsum i).mono_const
  rw [abs_of_nonneg (sub_nonneg.mpr hs1),abs_of_nonneg hs]
  nlinarith
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XgY:NormedAddCommGroup TF:=inferInstance
local instance XgZ:NormedSpace ℝ TF:=inferInstance
local instance XgW: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XgX: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xg0 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xg1 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zfh
variable {ι:Type*} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u) (A:SmoothingAtlas M)
lemma ZHS {D:ℝ} (hD:0≤ D) (m:ℕ)
    (hb: ∀ a,A.TW 1 m D (d.term a)) (s:Finset ι):
    A.TW 1 m ((Fintype.card ι:ℝ)*D) (fun p=> ∑ a∈ s,d.term a p):=by
  classical
  intro i
  change WE.WB univ 1 m _
    (A.zcd A.zap i (fun p=> ∑ a∈ s,d.term a p))
  rw [A.zIv]
  have hh:=WE.WB.finset_sum uniqueDiffOn_univ zero_le_one s
    (fun _:ι=>D) (fun a=>A.zcd A.zap i (d.term a))
    (fun a _=>(A.zgW A.zap A.zb1 i (d.zBS A a)).contDiffOn)
    (fun a _=>hb a i)
  apply hh.mono_const
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hD
lemma ZQi {D:ℝ} (hD:0≤ D) (m:ℕ)
    (hb: ∀ a,A.TW 1 m D (d.term a)) (N:ℕ) (s:Finset ι):
    A.TW 1 m ((Fintype.card ι:ℝ)*D/(N:ℝ))
      ((N:ℝ)⁻¹ • (fun p=> ∑ a∈ s,d.term a p)):=by
  have hh:=A.ziV
    (ContMDiff.sum_section (fun a _=>d.zBS A a))
    (d.ZHS A hD m hb s) (N:ℝ)⁻¹
  convert hh using 1
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  ring
lemma Zt3 {D C:ℝ} (hD:0≤ D) (m:ℕ)
    (hb: ∀ a,A.TW 1 m D (d.term a))
    (g:SmoothMetric M) (N c:ℕ) (s:Finset ι)
    (hpath:A.TW 1 m C (g.inner+((c:ℝ)/(N:ℝ)) • u)):
    A.TW 1 m (C+(Fintype.card ι:ℝ)*D/(N:ℝ))
      (d.zlT A g N c s).inner:=by
  have hsmooth:=g.contMDiff.add_section
    ((d.ZhI A).const_smul_section (a:=(c:ℝ)/(N:ℝ)))
  have hss:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p ((N:ℝ)⁻¹ • ∑ a∈ s,d.term a p)):=
    (ContMDiff.sum_section (fun a _=>d.zBS A a)).const_smul_section
  have hh:=A.zia hsmooth hss zero_le_one hpath
    (d.ZQi A hD m hb N s)
  have he:(d.zlT A g N c s).inner=
      (g.inner+((c:ℝ)/(N:ℝ)) • u)+(N:ℝ)⁻¹ • (fun p=> ∑ a∈ s,d.term a p):=by
    funext p
    change g.inner p+(((c:ℝ)/(N:ℝ)) • u p+(N:ℝ)⁻¹ • ∑ a∈ s,d.term a p)=_
    exact (add_assoc _ _ _).symm
  rw [he]
  exact hh
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zwc (D:ℝ):
    ∃ N:ℕ,0 < N∧(Fintype.card ι:ℝ)*D/(N:ℝ)≤ 1:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (max 0 ((Fintype.card ι:ℝ)*D))
  have hN0:(0:ℝ) < N:=(le_max_left _ _).trans_lt hN
  refine ⟨N,by exact_mod_cast hN0,?_⟩
  exact (div_le_one hN0).mpr ((le_max_right _ _).trans hN.le)
end zfh
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZA7 (m:ℕ) (D:ℝ) (hD:0≤ D):
    ∃ N:ℕ,0 < N∧ ∀ (B:SmoothingAtlas M) (g g₀:SmoothMetric M)
      (c C:ℝ),(∀ p v,c*g.inner p v v≤ g₀.inner p v v)→
      ∀ (u: ∀ p:M,CT p)
        (f:Fin N→ zfh (Fin m) u),
      (∀ k a,A.TW 1 1 D ((f k).term a))→
      (∀ k:Fin N,A.TW 1 1 C (g₀.inner+((k.val:ℝ)/(N:ℝ)) • u))→
      ∀ d:zfD B (Fin (N*m)),
      (∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)→
      (∀ a,d.phase a=(f a.divNat).phase a.modNat)→
      ∀ a:Fin (N*m),A.TW 1 1 (C+1) (d.zkU g₀ a.castSucc).inner∧
        ∀ p v,c*g.inner p v v≤ (d.zkU g₀ a.castSucc).inner p v v:=by
  obtain ⟨N,hN,hcount⟩:=zfh.Zwc (ι:=Fin m) D
  refine ⟨N,hN,?_⟩
  intro B g g₀ c C hlower u f hb hpath d ha hp a
  obtain ⟨⟨k,j⟩,rfl⟩:=finProdFinEquiv.surjective a
  rw [d.ZK5 f ha hp g₀ k j]
  have he:(f k).zlT B g₀ N k.val (zfD.zhn j.castSucc)=
      (f k).zlT A g₀ N k.val (zfD.zhn j.castSucc):=
    zE1 rfl
  rw [he]
  refine ⟨?_,?_⟩
  · have hh:=(f k).Zt3 A hD 1 (hb k) g₀ N k.val
      (zfD.zhn j.castSucc) (hpath k)
    intro i
    apply (hh i).mono_const
    simpa only [Fintype.card_fin] using add_le_add_right hcount C
  · intro p v
    exact (hlower p v).trans ((f k).Zt4 A g₀ N k.val
      (zfD.zhn j.castSucc) p v)
end SmoothingAtlas
end SR.FS
end
section
open Set Metric
namespace SR.zae
open SM
lemma ZvG (H:Tensor) (c:ℝ) (v:Base):
    evaluate H (c • v) (c • v)=c^2*evaluate H v v:=by
  simp only [evaluate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
lemma zS4 {T:Set Tensor} (hT:IsCompact T)
    (hpos: ∀ H∈ T,∀ v:Base,v≠ 0→ 0 < evaluate H v v):
    ∃ c:ℝ,0 < c∧ ∀ H∈ T,∀ v:Base,c*‖v‖^2≤ evaluate H v v:=by
  let K:Set (Tensor × Base):=T ×ˢ sphere 0 1
  have hK:IsCompact K:=hT.prod (isCompact_sphere 0 1)
  have hf:Continuous (fun z:Tensor × Base=>evaluate z.1 z.2 z.2):=by
    unfold evaluate
    fun_prop
  have hp: ∀ z∈ K,0 < evaluate z.1 z.2 z.2:=by
    rintro ⟨H,v⟩ ⟨hH,hv⟩
    apply hpos H hH v
    intro hz
    have hn:‖v‖ =1:=by simpa only [mem_sphere,dist_zero_right] using hv
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨c,hc,hb⟩:=hK.exists_forall_le' hf.continuousOn hp
  refine ⟨c,hc,?_⟩
  intro H hH v
  by_cases hv:v=0
  · simp [hv,evaluate]
  have hn:0 < ‖v‖ :=norm_pos_iff.mpr hv
  let u:=‖v‖⁻¹ • v
  have hu:‖u‖ =1:=by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ hn.ne'
  have hh:=hb (H,u) ⟨hH,by simpa only [mem_sphere,dist_zero_right] using hu⟩
  calc
    c*‖v‖^2≤ evaluate H u u*‖v‖^2:=mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _=evaluate H v v:=by
      rw [ZvG]
      field_simp
end SR.zae
end
section
open Set Metric
open scoped Topology
namespace SR.zai
open SM zae
public def zAX (c B:ℝ):Set ziY:=
  {j | ‖j‖ ≤ B∧ ∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v}
lemma ZcX (c B:ℝ):
    IsCompact (zAX c B):=by
  have hclosed:IsClosed {j:ziY | ∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v}:=by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    unfold evaluate
    fun_prop
  have heq:zAX c B=
      closedBall (0:ziY) B ∩ {j | ∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v}:=by
    ext j
    simp only [zAX,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right]
  rw [heq]
  exact (isCompact_closedBall _ _).inter_right hclosed
lemma ZcY {c B:ℝ} (hc:0 < c)
    {j:ziY} (hj:j∈ zAX c B):zj1 j≠ 0:=by
  have hp: ∀ v:Base,v≠ 0→ 0 < evaluate j.1 v v:=by
    intro v hv
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hj.2 v)
  exact ((zvo j.1).mp hp).2.ne'
lemma XIi {c:ℝ} (hc:0 < c) (B:ℝ):
    ∃ D:ℝ,0≤ D∧ ∀ j:ziY,
      ‖j‖ ≤ B→ (∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v)→
      ∀ i,‖zgq j i‖ ≤ D:=by
  obtain ⟨D,hD,hb⟩:=zJc
    (ZcX c B)
    (fun _ hj=>ZcY hc hj)
  exact ⟨D,hD,fun j hj hpos=>hb j ⟨hj,hpos⟩⟩
end SR.zai
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open SM zae zai JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZUx (g h:SmoothMetric M) (c:ℝ)
    (hlower: ∀ p v,c*g.inner p v v≤ h.inner p v v)
    (i:A.centers) {x:SM.Base}
    (hx:x∈ (zad (A.zan i):Set SM.Base))
    (v:SM.Base):
    c*evaluate (A.zaw i g.inner x) v v≤
      evaluate (A.zaw i h.inner x) v v:=by
  rw [A.zxZ g i hx,A.zxZ h i hx,
    zwe,zwe]
  exact hlower (zdn (i:M) x)
    (mfderiv 𝓘(ℝ,SM.Base) pM (zdn (i:M)) x v)
lemma Zpc (g:SmoothMetric M) {c C:ℝ}
    (hc:0 < c) (hC:0≤ C):
    ∃ J:Set ziY,IsCompact J∧
      (∀ j∈ J,zj1 j≠ 0)∧
      ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
        (∀ p v,c*g.inner p v v≤ h.inner p v v)→
        ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
          (A.zaw i h.inner x,fderiv ℝ (A.zaw i h.inner) x)∈ J:=by
  classical
  obtain ⟨T,B,hT,hpos,hdet,_,hmem,_,_⟩:=A.zAl g
  obtain ⟨d,hd,hdlower⟩:=zS4 hT (by
    intro H hH
    exact (zvo H).mpr ⟨hpos H hH,hdet H hH⟩)
  choose E hE hread using fun i:A.centers=>A.zq6 i 1
  let R:ℝ:=(∑ i,E i)*C
  let J:=zAX (c*d) R
  refine ⟨J,ZcX _ _,
    fun j hj=>ZcY (mul_pos hc hd) hj,?_⟩
  intro h hbound hlower i x hx
  have hb:=hread i h.inner 1 C zero_lt_one le_rfl hC h.contMDiff hbound
  have hEi:E i≤ ∑ k,E k:=
    Finset.single_le_sum (fun k _=>hE k) (Finset.mem_univ i)
  have hv:‖A.zaw i h.inner x‖ ≤ R:=
    (hb.norm_le (mem_univ x)).trans (mul_le_mul_of_nonneg_right hEi hC)
  have hderiv:‖fderiv ℝ (A.zaw i h.inner) x‖ ≤ R:=by
    have hb':=hb.zgn zero_lt_one (le_refl 1) (mem_univ x)
    simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right hEi hC)
  refine ⟨max_le hv hderiv,?_⟩
  intro v
  calc
    (c*d)*‖v‖^2=c*(d*‖v‖^2):=by ring
    _≤ c*evaluate (A.zaw i g.inner x) v v:=
      mul_le_mul_of_nonneg_left (hdlower _ (hmem i x hx) v) hc.le
    _≤ evaluate (A.zaw i h.inner x) v v:=
      A.ZUx g h c hlower i hx v
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open SM zae zai JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVB (g:SmoothMetric M) {c C K:ℝ}
    (hc:0 < c) (hC:0≤ C) (hK:0≤ K)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    ∃ L r:ℝ,0 < L∧0 < r∧
      ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
        (∀ p v,c*g.inner p v v≤ h.inner p v v)→
        ∀ (i:A.centers) (p:M),p∈ tsupport (A.weight i)→
          ‖ccV (i:M) p-ccV (i:M) (i:M)‖ ≤ r→
          ∀ ell:SM.Base,‖ell‖ ≤ K→ ∀ v:SM.Base,
            (L/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
              (zce ell L (ccV (i:M) (i:M)))
              (ccV (i:M) p) v v:=by
  obtain ⟨J,hJ,hdet,hmem⟩:=A.Zpc g hc hC
  obtain ⟨L,r,hL,hr,hess⟩:=zTm hJ hdet hK
  refine ⟨L,r,hL,hr,?_⟩
  intro h hb hlower i p hp hsmall ell hell v
  have hx:ccV (i:M) p∈
      (zad (A.zan i):Set SM.Base):=by
    exact ⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩
  have hj:=hmem h hb hlower i _ hx
  rw [A.ZUw h i (A.weight_support i hp) (houter i p hp)] at hj
  exact hess (zbP h (i:M)) ell _ _ hell hsmall hj v
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDG (g:SmoothMetric M) {c C K:ℝ}
    (hc:0 < c) (hC:0≤ C) (hK:0≤ K) (p:M):
    ∃ (L:ℝ) (U:Set M),0 < L∧IsOpen U∧p∈ U∧
      U ⊆ (ccV p).source∧
      ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
        (∀ q v,c*g.inner q v v≤ h.inner q v v)→
        ∀ q∈ U,∀ ell:Base,‖ell‖ ≤ K→ ∀ v:Base,
          (L/2)*(v.1^2+v.2^2)≤ zcp (zbP h p)
            (zce ell L (ccV p p)) (ccV p q) v v:=by
  obtain ⟨B,i,hip,hpos,_hsupport,_hnon,houter⟩:=
    zWA p (isCompact_singleton:IsCompact ({p}:Set M))
      (mem_singleton p) (chart p).open_source
      (singleton_subset_iff.mpr (by rw [chart_source]; exact mem_chart_source Plane p))
      (Subset.refl _)
  obtain ⟨D,hD,hchange⟩:=A.zx2 B 1
  obtain ⟨L,r,hL,hr,hconvex⟩:=B.ZVB g hc
    (mul_nonneg hD hC) hK houter
  let U:Set M:={q | 0 < B.weight i q} ∩
    ((ccV p).source ∩ (ccV p) ⁻¹' Metric.ball (ccV p p) r)
  have hU:IsOpen U:=
    (isOpen_lt continuous_const (B.weight_smooth i).continuous).inter
      ((ccV p).isOpen_inter_preimage Metric.isOpen_ball)
  have hp:p∈ U:=by
    refine ⟨hpos p (mem_singleton p),?_,?_⟩
    · rw [zcD]; exact mem_chart_source Plane p
    · exact Metric.mem_ball_self hr
  refine ⟨L,U,hL,hU,hp,fun q hq=>hq.2.1,?_⟩
  intro h hb hlower q hq ell hell v
  have hb':=hchange h.inner 1 C zero_lt_one le_rfl hC h.contMDiff hb
  have hqi:q∈ tsupport (B.weight i):=subset_tsupport _ hq.1.ne'
  have hsmall:‖ccV (i:M) q-ccV (i:M) (i:M)‖ ≤ r:=by
    rw [hip]
    have hs:ccV p q∈ Metric.ball (ccV p p) r:=hq.2.2
    exact (by simpa only [Metric.mem_ball,dist_eq_norm] using hs:
      ‖ccV p q-ccV p p‖ < r).le
  have hh:=hconvex h hb' hlower i q hqi hsmall ell hell v
  simpa only [hip] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
omit [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] in
lemma ZnG (p:M) {r R:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target)
    (hsmall: ∀ q∈ zdW p r,
      ‖ccV p q-ccV p p‖ < R):r≤ R:=by
  let x:Base:=((ccV p p).1+r,(ccV p p).2)
  have hx:x∈ zbU p r:=by
    change zcn (ccV p p) x≤ r^2
    dsimp [x,zcn]
    ring_nf
    exact le_refl _
  have hh:=hsmall ((ccV p).symm x) ⟨x,hx,rfl⟩
  rw [(ccV p).right_inv (hreg hx)] at hh
  have he:x-ccV p p=(r,0):=by ext <;> simp [x]
  rw [he,Prod.norm_def] at hh
  simpa only [Real.norm_eq_abs,abs_of_pos hr,norm_zero,max_eq_left hr.le] using hh.le
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVM (g:SmoothMetric M) {c C:ℝ}
    (hc:0 < c) (hC:0≤ C) (K:M→ ℝ) (hK: ∀ p,0≤ K p):
    ∃ L:M→ ℝ,(∀ p,0 < L p)∧
      ∀ R:M→ ℝ,(∀ p,0 < R p)→
      ∀ V:M→ Set M,(∀ p,IsOpen (V p))→ (∀ p,p∈ V p)→
      ∃ (B:SmoothingAtlas M) (r:B.centers→ ℝ),
        (∀ i:B.centers,0 < r i∧r i≤ R (i:M))∧
        (∀ i:B.centers,zdW (i:M) (r i) ⊆ V i)∧
        (∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)∧
        (∀ i p,0≤ B.weight i p)∧
        (∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i))∧
        (∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1))∧
        ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
          (∀ q v,c*g.inner q v v≤ h.inner q v v)→
          ∀ (i:B.centers) (q:M),q∈ zdW (i:M) (r i)→
            ∀ ell:Base,‖ell‖ ≤ K i→ ∀ v:Base,
              (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
                (zce ell (L i) (ccV (i:M) (i:M)))
                (ccV (i:M) q) v v:=by
  classical
  choose L U hL hU hpU hUs hconvex using fun p=>
    A.ZDG g hc hC (hK p) p
  refine ⟨L,hL,?_⟩
  intro R hR V hV hpV
  let W:M→ Set M:=fun p=>(U p ∩ V p) ∩ ((ccV p).source ∩
    (ccV p) ⁻¹' Metric.ball (ccV p p) (R p))
  have hW (p:M):IsOpen (W p):=
    ((hU p).inter (hV p)).inter ((ccV p).isOpen_inter_preimage Metric.isOpen_ball)
  have hpW (p:M):p∈ W p:=by
    refine ⟨⟨hpU p,hpV p⟩,?_,Metric.mem_ball_self (hR p)⟩
    rw [zcD]; exact mem_chart_source Plane p
  obtain ⟨B,r,hr,hreg,hinside,hwnon,hwpos,_hsupp,houter⟩:=
    Zv3 W hW hpW
  refine ⟨B,r,fun i=>⟨hr i,?_⟩,(fun i p hp=>(hinside i hp).1.2),hreg,hwnon,hwpos,houter,?_⟩
  · apply ZnG (i:M) (hr i) (hreg i)
    intro q hq
    have hh:ccV (i:M) q∈ Metric.ball (ccV (i:M) (i:M)) (R (i:M)):=
      (hinside i hq).2.2
    simpa only [Metric.mem_ball,dist_eq_norm] using hh
  · intro h hb hlower i q hq ell hell v
    exact hconvex i h hb hlower q (hinside i hq).1.1 ell hell v
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
omit [CompactSpace M] in
lemma zSx {B:SmoothingAtlas M} (r:B.centers→ ℝ)
    (hreg: ∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)
    (hnon: ∀ i p,0≤ B.weight i p)
    (hpos: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i))
    (i:B.centers):tsupport (B.weight i) ⊆ zdW (i:M) (r i):=by
  apply closure_minimal _ (zru (i:M) (r i) (hreg i)).isClosed
  intro p hp
  have hd:=(hpos i p).mp (lt_of_le_of_ne (hnon i p) (Ne.symm hp))
  exact (zpP (i:M) (hreg i) p).mpr ⟨hd.1,hd.2.le⟩
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZAY (g:SmoothMetric M) (c C:ℝ)
    (B:SmoothingAtlas M) (r L K:B.centers→ ℝ)
    (hL: ∀ i,0 < L i)
    (hreg: ∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)
    (hnon: ∀ i p,0≤ B.weight i p)
    (hpos: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i))
    (hphase: ∀ h:SmoothMetric M,A.TW 1 1 (C+1) h.inner→
      (∀ q v,c*g.inner q v v≤ h.inner q v v)→
      ∀ (i:B.centers) (q:M),q∈ zdW (i:M) (r i)→
        ∀ ell:Base,‖ell‖ ≤ K i→ ∀ v:Base,
          (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
            (zce ell (L i) (ccV (i:M) i))
            (ccV (i:M) q) v v)
    (m:ℕ) (D:ℝ) (hD:0≤ D):
    ∃ N:ℕ,0 < N∧ ∀ g₀:SmoothMetric M,
      (∀ p v,c*g.inner p v v≤ g₀.inner p v v)→
      ∀ (u: ∀ p:M,CT p)
        (f:Fin N→ zfh (Fin m) u),
      (∀ k a,A.TW 1 1 D ((f k).term a))→
      (∀ k:Fin N,A.TW 1 1 C (g₀.inner+((k.val:ℝ)/(N:ℝ)) • u))→
      ∀ d:zfD B (Fin (N*m)),
      (∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)→
      (∀ a,d.phase a=(f a.divNat).phase a.modNat)→
      (∀ a,d.convexPart a=L (d.curves a).index)→
      (∀ a,‖d.linearPart a‖ ≤ K (d.curves a).index)→
      ∀ h:SmoothMetric M,h.inner=g₀.inner+u→
      ∀ (F:M→ Space) (n:zct F),IsSmoothIsometricImmersion M g₀ F→
        zaI g₀ F→
        zgf d.curves (zdB d.curves univ) F n→
      ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W):=by
  obtain ⟨N,hN,hbounds⟩:=A.ZA7 m D hD
  refine ⟨N,hN,?_⟩
  intro g₀ hlower u f hb hpath d ha hp hpart hell h htarget F n hF data hgeom
  have hcv (a:Fin (N*m)):d.zvB (d.zkU g₀ a.castSucc) a:=by
    intro q hq _hqrad v hv
    obtain ⟨hbound,hlow⟩:=hbounds B g g₀ c C hlower u f hb hpath d ha hp a
    have hqc:=zSx r hreg hnon hpos (d.curves a).index hq
    have he:=hphase _ hbound hlow (d.curves a).index q hqc (d.linearPart a) (hell a) v
    rw [hpart]
    have hs:0 < v.1^2+v.2^2:=by
      by_contra hn
      have h1:v.1=0:=sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.2])
      have h2:v.2=0:=sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1])
      exact hv (Prod.ext h1 h2)
    exact (mul_pos (half_pos (hL _)) hs).trans_le he
  apply d.realize_total g₀ h _ hcv n hF data hgeom
  rw [d.ZhT f ha hp hN]
  exact htarget
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zae zai
local instance XcN:NormedAddCommGroup TF:=inferInstance
local instance XcO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XcL: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XcM: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XcP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XcQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpL (ell:A.centers→ Fin 3→ SM.Base)
    (L:A.centers→ ℝ) (i:A.centers) (j:Fin 3):SM.Base→ ℝ:=
  zce (ell i j) (L i) (ccV (i:M) (i:M))
public def znD (P:A.centers→ zaT)
    (ell:A.centers→ Fin 3→ SM.Base) (L:A.centers→ ℝ)
    (i:A.centers) (y:JP.Base):zaT:=
  zrn (P i) (ell i) (L i) (ccV (i:M) (i:M))
    (JP.pI y)
variable [CompactSpace M]
lemma XdY
    (P:A.centers→ zaT)
    (T:A.centers→ Set zae.Tensor)
    (hT: ∀ i,IsCompact (T i))
    (hTpos: ∀ i H,H∈ T i→ ∀ j,0 < (P i).Q j H)
    (J:A.centers→ Set ziY)
    (hJ: ∀ i,IsCompact (J i))
    (hdet: ∀ i t,t∈ J i→ zj1 t≠ 0)
    (hw: ∀ i p,0≤ A.weight i p)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    ∃ L r eps:A.centers→ ℝ,
      (∀ i,0 < L i∧0 < r i∧0 < eps i)∧
      ∀ ell:A.centers→ Fin 3→ SM.Base,
        (∀ i,‖ell i-(P i).ξ‖ < eps i)→
        (∀ i p,p∈ tsupport (A.weight i)→
          ‖ccV (i:M) p-ccV (i:M) (i:M)‖ ≤ r i)→
        ∀ u: ∀ p:M,CT p,
          ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
            (fun p=>TotalSpace.mk' TF p (u p))→
          (∀ p v w,u p v w=u p w v)→
          (∀ i p,p∈ tsupport (A.weight i)→
            A.zbw i u (chart (i:M) p)∈ T i)→
          (∀ a,ContMDiff pM 𝓘(ℝ) ∞
            (A.zjt (A.znD P ell L) u a))∧
          (∀ a,ContMDiff pM 𝓘(ℝ) ∞
            (A.zhf (A.zpL ell L) a))∧
          (∀ a,tsupport (A.zjt (A.znD P ell L) u a)=
            tsupport (A.weight a.1))∧
          (∀ p,(∑ a:A.centers × Fin 3,
            A.zrR (A.znD P ell L) u a p)=u p)∧
          (∀ a p (v w:TangentSpace pM p),
            A.zrR (A.znD P ell L) u a p v w=
              (A.zjt (A.znD P ell L) u a p)^2 *
                (show ℝ from mfderiv pM 𝓘(ℝ)
                  (A.zhf (A.zpL ell L) a) p v) *
                (show ℝ from mfderiv pM 𝓘(ℝ)
                  (A.zhf (A.zpL ell L) a) p w)):=by
  choose L r eps hL hr heps hall using fun i=>
    Zos (P i) (hT i) (hTpos i) (hJ i) (hdet i)
  refine ⟨L,r,eps,fun i=>⟨hL i,hr i,heps i⟩,?_⟩
  intro ell hell hsmall u hu hsymm hvalues
  have hb (i:A.centers) (p:M) (hp:p∈ tsupport (A.weight i)):=
    hall i (ell i) (hell i) (ccV (i:M) (i:M))
      (ccV (i:M) p) (hsmall i p hp)
  have hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (A.znD P ell L i (chart (i:M) p)).Q j
        (A.zbw i u (chart (i:M) p)):=by
    intro i j p hp
    exact (hb i p hp).2.1 _ (hvalues i p hp) j
  have hQ: ∀ i j p,p∈ tsupport (A.weight i)→
      ContDiffAt ℝ ∞ (fun y=>(A.znD P ell L i y).Q j)
        (chart (i:M) p):=by
    intro i j p hp
    exact ((hb i p hp).2.2.1 j).comp (chart (i:M) p)
      JP.pI.contDiff.contDiffAt
  have hphi: ∀ i j,ContDiff ℝ ∞ (A.zpL ell L i j):=
    fun i j=>zku _ _ _
  have hfit: ∀ i j p,p∈ tsupport (A.weight i)→
      (A.znD P ell L i (chart (i:M) p)).ξ j=
        zaz (A.zpL ell L i j) (ccV (i:M) p):=by
    intro i j p hp
    exact congrFun (hb i p hp).1 j
  refine ⟨fun a=>A.ZtO _ u hu hQ hpos a,
    fun a=>A.ztS _ hphi a,?_,
    A.ZSU _ u hsymm (fun i j p hp=>(hpos i j p hp).le),
    A.ZtQ _ u _ hphi houter hfit⟩
  intro a
  change closure (Function.support _)=closure (Function.support _)
  congr 1
  ext p
  change A.zjt (A.znD P ell L) u a p≠ 0↔
    A.weight a.1 p≠ 0
  have ha:=A.ZtN (A.znD P ell L) u hw a p
  constructor
  · intro hn
    exact ((A.zVo _ u hpos a p).mp
      (lt_of_le_of_ne ha (Ne.symm hn))).ne'
  · intro hn
    exact ((A.zVo _ u hpos a p).mpr
      (lt_of_le_of_ne (hw a.1 p) (Ne.symm hn))).ne'
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZDF (g:SmoothMetric M) (p:M)
    (P:zaT) (hP: ∀ j,0 < P.Q j (zbP g p (zbd p))) (L:ℝ):
    ∃ U:Set M,IsOpen U∧p∈ U∧U ⊆ (ccV p).source∧
      ∀ q∈ U,
        zk8 P (fun j=>zaz
          (zce (P.ξ j) L (ccV p p)) (ccV p q))∧
        ∀ j,0 < (zrn P P.ξ L (ccV p p)
          (ccV p q)).Q j (zbP g p (ccV p q)):=by
  let xi:Base→ Fin 3→ Base:=fun x j=>
    zaz (zce (P.ξ j) L (zbd p)) x
  have hxi:Continuous xi:=by
    apply continuous_pi
    intro j
    simp only [xi,zvK]
    fun_prop
  have hself:xi (zbd p)=P.ξ:=by
    funext j
    simp only [xi,zvK,sub_self,smul_zero,add_zero]
  have hbase:(xi (zbd p),zbP g p (zbd p))∈
      zFM P:=by
    rw [hself]
    refine ⟨?_,P.nonzero,?_⟩
    · rw [zM7]
      exact ⟨ContinuousLinearEquiv.refl ℝ zae.Tensor,rfl⟩
    · intro j
      simpa only [ZbO] using hP j
  have hn:=(hxi.continuousAt.prodMk (zDq g p)).eventually
    ((ZcZ P).mem_nhds hbase)
  obtain ⟨W,hWsub,hW,hcW⟩:=mem_nhds_iff.mp hn
  let U:Set M:=(ccV p).source ∩ (ccV p) ⁻¹' W
  have hc:ccV p p=zbd p:=by
    simp [zzd,ziE,zbd,pM]
  refine ⟨U,(ccV p).isOpen_inter_preimage hW,⟨?_,?_⟩,fun q hq=>hq.1,?_⟩
  · rw [zcD]; exact mem_chart_source Plane p
  · change ccV p p∈ W
    rwa [hc]
  · intro q hq
    have hm:=hWsub hq.2
    change (xi (ccV p q),zbP g p (ccV p q))∈
      zFM P at hm
    have ha:zk8 P (xi (ccV p q)):=⟨hm.1,hm.2.1⟩
    rw [hc]
    refine ⟨ha,?_⟩
    intro j
    change 0 < (zpm P (xi (ccV p q))).Q j _
    rw [zOu P ha]
    exact hm.2.2 j
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM
lemma Zxh (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {K:Set Base} (hK:IsCompact K) (hKe:K ⊆ e.source):
    ∃ d:OpenPartialHomeomorph Base Base,K ⊆ d.source∧
      (d:Base→ Base)=e∧d.source ⊆ e.source∧d.target ⊆ e.target∧
      ContDiff ℝ ∞ d∧ContDiff ℝ ∞ d.symm:=by
  obtain ⟨W,hW,hKW,hWe,B,hB,hBE⟩:=zax.zfT
    (hK.image he.continuous) e.open_target (image_subset_iff.mpr (fun x hx=>e.map_source (hKe hx))) hi
  let d:OpenPartialHomeomorph Base Base:={
    toFun:=e
    invFun:=B
    source:=e.source ∩ e ⁻¹' W
    target:=e.target ∩ W
    map_source':=fun x hx=>⟨e.map_source hx.1,hx.2⟩
    map_target':=by
      intro y hy
      rw [hBE hy.2]
      refine ⟨e.map_target hy.1,?_⟩
      change e (e.symm y)∈ W
      simpa only [e.right_inv hy.1] using hy.2
    left_inv':=by
      intro x hx
      rw [hBE hx.2]
      exact e.left_inv hx.1
    right_inv':=by
      intro y hy
      rw [hBE hy.2]
      exact e.right_inv hy.1
    open_source:=e.open_source.inter (hW.preimage he.continuous)
    open_target:=e.open_target.inter hW
    continuousOn_toFun:=he.continuous.continuousOn
    continuousOn_invFun:=hB.continuous.continuousOn
  }
  exact ⟨d,fun x hx=>⟨hKe hx,hKW (mem_image_of_mem e hx)⟩,
    rfl,fun _ hx=>hx.1,fun _ hx=>hx.1,he,hB⟩
end SR.zai
end
section
open Set
open scoped ContDiff Topology
namespace SR.zai
open SM
public def zoc (k:ℝ) (p:Base):Base:=
  (p.1+(k/2)*(p.1^2+p.2^2),p.2)
public def zm3 (k:ℝ) (p:Base):ℝ:=
  1+2*k*p.1-k^2*p.2^2
public def zqy (k:ℝ) (p:Base):Base:=
  ((Real.sqrt (zm3 k p)-1)/k,p.2)
lemma Zbw (k:ℝ) (p:Base):
    zm3 k (zoc k p)=(1+k*p.1)^2:=by
  simp only [zm3,zoc]
  ring
lemma Zbz (k:ℝ):ContDiff ℝ ∞ (zoc k):=by
  unfold zoc
  fun_prop
lemma Zbx (k:ℝ):ContDiff ℝ ∞ (zm3 k):=by
  unfold zm3
  fun_prop
lemma ZHL {k:ℝ} (hk:k≠ 0) {p:Base}
    (hp:0 < zm3 k p):
    0 < 1+k*(zqy k p).1:=by
  have he:1+k*(zqy k p).1=Real.sqrt (zm3 k p):=by
    dsimp [zqy]
    field_simp
    ring
  rw [he]
  exact Real.sqrt_pos.mpr hp
lemma ZHJ {k:ℝ} (hk:k≠ 0) {p:Base}
    (hp:0 < 1+k*p.1):zqy k (zoc k p)=p:=by
  ext
  · simp only [zqy,Zbw,Real.sqrt_sq hp.le]
    field_simp
    ring
  · rfl
lemma ZHK {k:ℝ} (hk:k≠ 0) {p:Base}
    (hp:0 < zm3 k p):
    zoc k (zqy k p)=p:=by
  have hs:=Real.sq_sqrt hp.le
  ext
  · dsimp [zoc,zqy]
    field_simp
    dsimp [zm3] at hs ⊢
    nlinarith
  · rfl
lemma Zby (k:ℝ):
    ContDiffOn ℝ ∞ (zqy k) {p | 0 < zm3 k p}:=by
  apply ContDiffOn.prodMk _ contDiffOn_snd
  exact (((Zbx k).contDiffOn.sqrt (fun _ hp=>ne_of_gt hp)).sub
    contDiffOn_const).div_const k
public def ZHI (k:ℝ) (hk:k≠ 0):OpenPartialHomeomorph Base Base where
  toFun:=zoc k
  invFun:=zqy k
  source:={p | 0 < 1+k*p.1}
  target:={p | 0 < zm3 k p}
  map_source':=fun p hp=>by
    change 0 < zm3 k (zoc k p)
    rw [Zbw]
    exact sq_pos_of_pos hp
  map_target':=fun _ hp=>ZHL hk hp
  left_inv':=fun _ hp=>ZHJ hk hp
  right_inv':=fun _ hp=>ZHK hk hp
  open_source:=isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_fst))
  open_target:=isOpen_lt continuous_const (Zbx k).continuous
  continuousOn_toFun:=(Zbz k).continuous.continuousOn
  continuousOn_invFun:=(Zby k).continuousOn
end SR.zai
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR.zai
open SM
public def zl7 (ell:Base):ℝ:=ell.1^2+ell.2^2
lemma zAI {ell:Base} (hell:ell≠ 0):0 < zl7 ell:=
  ztP hell
public def zyI (ell:Base) (hell:ell≠ 0) (c:Base):Base ≃ₜ Base:=
  (Homeomorph.addRight (-c)).trans (zbf ell hell).toHomeomorph
lemma Zmx (ell:Base) (hell:ell≠ 0) (c x:Base):
    zyI ell hell c x=zbf ell hell (x-c):=by
  rfl
lemma Zmz (ell:Base) (hell:ell≠ 0) (c:Base):
    ContDiff ℝ ∞ (zyI ell hell c):=
  (zbf ell hell).contDiff.comp (contDiff_id.sub contDiff_const)
lemma Zmy (ell:Base) (hell:ell≠ 0) (c:Base):
    ContDiff ℝ ∞ (zyI ell hell c).symm:=by
  change ContDiff ℝ ∞ (fun x=>(zbf ell hell).symm x - -c)
  exact (zbf ell hell).symm.contDiff.sub contDiff_const
public def zvM (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0) (c:Base):
    OpenPartialHomeomorph Base Base:=
  (zyI ell hell c).transOpenPartialHomeomorph
    (ZHI (L/zl7 ell)
      (div_ne_zero hL (zAI hell).ne'))
lemma Zmu (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0)
    (c x:Base):
    (zvM ell hell L hL c x).1=zce ell L c x:=by
  change (zoc (L/zl7 ell) (zyI ell hell c x)).1=_
  rw [Zmx]
  simp only [zoc,Zb5,Prod.fst_sub,Prod.snd_sub,
    zce,zec,zg6,zl7]
  have hA:ell.1^2+ell.2^2≠ 0:=(zAI hell).ne'
  field_simp [hA]
  ring
lemma Zmv (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0)
    (c:Base):ContDiff ℝ ∞ (zvM ell hell L hL c):=
  (Zbz _).comp (Zmz ell hell c)
lemma Zmt (ell:Base) (hell:ell≠ 0)
    (L:ℝ) (hL:L≠ 0) (c:Base):
    ContDiffOn ℝ ∞ (zvM ell hell L hL c).symm
      (zvM ell hell L hL c).target:=by
  exact (Zmy ell hell c).comp_contDiffOn
    (Zby _)
lemma Zmw (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0)
    (c x:Base):
    x∈ (zvM ell hell L hL c).source↔
      0 < zl7 ell+L*za5 ell (x-c):=by
  change 0 < 1+(L/zl7 ell)*(zbf ell hell (x-c)).1↔_
  rw [← mul_pos_iff_of_pos_left (zAI hell)]
  have hh:zl7 ell*(1+(L/zl7 ell)*(zbf ell hell (x-c)).1)=
      zl7 ell+L*za5 ell (x-c):=by
    change zl7 ell*(1+(L/zl7 ell)*za5 ell (x-c))=_
    field_simp [(zAI hell).ne']
  rw [hh]
end SR.zai
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR.zai
open SM
lemma Zjz (ell v:Base): |za5 ell v| ≤ 2*‖ell‖*‖v‖ :=by
  calc
    _≤ |ell.1*v.1|+|ell.2*v.2| :=abs_add_le _ _
    _= |ell.1| * |v.1| + |ell.2| * |v.2| :=by rw [abs_mul,abs_mul]
    _≤ ‖ell‖*‖v‖+‖ell‖*‖v‖ :=by
      gcongr
      · exact norm_fst_le ell
      · exact norm_fst_le v
      · exact norm_snd_le ell
      · exact norm_snd_le v
    _=_:=by ring
lemma Zp4 {P:Set Base} (hP:IsCompact P)
    (hP0: ∀ ell∈ P,ell≠ 0) {L:ℝ} (hL:0 < L):
    ∃ r:ℝ,0 < r∧ ∀ ell∈ P,∀ c:Base,
      ∃ e:OpenPartialHomeomorph Base Base,
        (∀ x,(e x).1=zce ell L c x)∧
        ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
        closedBall c r ⊆ e.source:=by
  have hA:Continuous (zl7:Base→ ℝ):=by
    unfold zl7
    fun_prop
  obtain ⟨d,hd,hbound⟩:=hP.exists_forall_le' hA.continuousOn
    (fun ell hell=>zAI (hP0 ell hell))
  obtain ⟨R₀,hR₀⟩:=hP.isBounded.subset_ball (0:Base)
  let R:= |R₀|+1
  have hR:0 < R:=by dsimp [R]; positivity
  have hnorm: ∀ ell∈ P,‖ell‖ ≤ R:=by
    intro ell hell
    have hh:=hR₀ hell
    rw [mem_ball,dist_zero_right] at hh
    exact hh.le.trans (by dsimp [R]; linarith [le_abs_self R₀])
  let r:=d/(1+2*L*R)
  have hden:0 < 1+2*L*R:=by positivity
  have hr:0 < r:=div_pos hd hden
  have heq:(1+2*L*R)*r=d:=by
    dsimp [r]
    field_simp
  have hsmall:L*(2*R*r) < d:=by nlinarith
  refine ⟨r,hr,?_⟩
  intro ell hell c
  let e:=zvM ell (hP0 ell hell) L hL.ne' c
  have hcover:closedBall c r ⊆ e.source:=by
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    apply (Zmw ell (hP0 ell hell) L hL.ne' c x).mpr
    have hu: |za5 ell (x-c)| ≤ 2*R*r:=
      (Zjz ell (x-c)).trans (by gcongr; exact hnorm ell hell)
    have hlower:=neg_le_of_abs_le hu
    have hb:=hbound ell hell
    nlinarith
  obtain ⟨f,hfcover,hfe,_,_,hf,hfi⟩:=Zxh e
    (Zmv ell (hP0 ell hell) L hL.ne' c)
    (Zmt ell (hP0 ell hell) L hL.ne' c)
    (isCompact_closedBall c r) hcover
  exact ⟨f,fun x=>by rw [hfe]; exact Zmu ell (hP0 ell hell) L hL.ne' c x,
    hf,hfi,hfcover⟩
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
open zbh SM
public def zse (e:OpenPartialHomeomorph Base Base):
    OpenPartialHomeomorph JP.Base JP.Base:=
  (zac.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph zac.symm.toHomeomorph
lemma zZe (e:OpenPartialHomeomorph Base Base) (x:JP.Base):
    zse e x=zac.symm (e (zac x)):=rfl
lemma Xqd (e:OpenPartialHomeomorph Base Base) (x:JP.Base):
    (zse e).symm x=zac.symm (e.symm (zac x)):=rfl
lemma ZCv (e:OpenPartialHomeomorph Base Base):
    (zse e).source=zac ⁻¹' e.source:=rfl
lemma ZCu {e:OpenPartialHomeomorph Base Base} (he:ContDiff ℝ ∞ e):
    ContDiff ℝ ∞ (zse e):=
  zac.symm.contDiff.comp (he.comp zac.contDiff)
lemma ZCw {e:OpenPartialHomeomorph Base Base}
    (hi:ContDiff ℝ ∞ e.symm):ContDiff ℝ ∞ (zse e).symm:=
  zac.symm.contDiff.comp (hi.comp zac.contDiff)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma XFI (q p:M) (e:OpenPartialHomeomorph Base Base):
    zas q (zse e) p=e (ccV q p):=by
  rw [zG0,zZe,zac.apply_symm_apply]
  rfl
lemma XFJ (q:M) (e:OpenPartialHomeomorph Base Base):
    (zas q (zse e)).source=
      (ccV q).source ∩ (ccV q) ⁻¹' e.source:=by
  ext p
  change (p∈ (FS.chart q).source∧
    zac (FS.chart q p)∈ e.source)↔_
  rw [FS.chart_source,zcD]
  rfl
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zai zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zh5 {P:Set Base} (hP:IsCompact P)
    (hP0: ∀ ell∈ P,ell≠ 0) {L:ℝ} (hL:0 < L):
    ∃ R:ℝ,0 < R∧ ∀ (q:M) (ell:Base),ell∈ P→
      ∃ e:OpenPartialHomeomorph JP.Base JP.Base,
        ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
        (∀ x,(zac (e x)).1=zce ell L (ccV q q) (zac x))∧
        ∀ r:ℝ,0≤ r→ r≤ R→ ∀ x∈ zbU q r,
          zac.symm x∈ e.source:=by
  obtain ⟨R,hR,hcharts⟩:=Zp4 hP hP0 hL
  refine ⟨R,hR,?_⟩
  intro q ell hell
  obtain ⟨e,hphase,he,hi,hcover⟩:=hcharts ell hell (ccV q q)
  refine ⟨zse e,ZCu he,ZCw hi,?_,?_⟩
  · intro x
    rw [zZe,zac.apply_symm_apply,hphase]
  · intro r hr hrR x hx
    rw [ZCv]
    change zac (zac.symm x)∈ e.source
    rw [zac.apply_symm_apply]
    apply hcover
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (zyP hx).trans (by simpa only [abs_of_nonneg hr] using hrR)
end SR.FS
end
section
open Set Metric
open scoped Topology
namespace SR.zai
open SM
lemma ZJh (P:zaT):
    ∃ eps:ℝ,0 < eps∧eps≤ 1∧
      ∀ j:Fin 3,IsCompact (closedBall (P.ξ j) eps)∧
        ∀ ell∈ closedBall (P.ξ j) eps,ell≠ 0∧‖ell‖ ≤ ‖P.ξ‖+1:=by
  let eps:=min 1 (min (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)))
  have h0:0 < ‖P.ξ 0‖ :=norm_pos_iff.mpr (P.nonzero 0)
  have h1:0 < ‖P.ξ 1‖ :=norm_pos_iff.mpr (P.nonzero 1)
  have h2:0 < ‖P.ξ 2‖ :=norm_pos_iff.mpr (P.nonzero 2)
  have heps:0 < eps:=lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have heps1:eps≤ 1:=min_le_left _ _
  have hs (j:Fin 3):eps < ‖P.ξ j‖ :=by
    have ha:=(min_le_right 1 (min (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))))
    have hb:=min_le_left (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))
    have hc:=min_le_right (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))
    have hd:=min_le_left (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)
    have he:=min_le_right (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)
    fin_cases j
    · change eps < ‖P.ξ 0‖
      dsimp only [eps]
      linarith
    · change eps < ‖P.ξ 1‖
      dsimp only [eps]
      linarith
    · change eps < ‖P.ξ 2‖
      dsimp only [eps]
      linarith
  refine ⟨eps,heps,heps1,fun j=>⟨isCompact_closedBall _ _,?_⟩⟩
  intro ell hell
  have hb:‖ell-P.ξ j‖ ≤ eps:=by simpa only [mem_closedBall,dist_eq_norm] using hell
  refine ⟨?_,?_⟩
  · intro hz
    rw [hz,zero_sub,norm_neg] at hb
    exact (not_le_of_gt (hs j)) hb
  · calc
      ‖ell‖ ≤ ‖ell-P.ξ j‖+‖P.ξ j‖ :=by simpa only [sub_add_cancel] using norm_add_le (ell-P.ξ j) (P.ξ j)
      _≤ eps+‖P.ξ‖ :=add_le_add hb (norm_le_pi_norm P.ξ j)
      _≤ ‖P.ξ‖+1:=by linarith
end SR.zai
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM zae zai zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
public structure zdA (A:SmoothingAtlas M) (gref g:SmoothMetric M) (c C:ℝ) where
  B:SmoothingAtlas M
  P:B.centers→ zaT
  L:B.centers→ ℝ
  radius:B.centers→ ℝ
  epsilon:B.centers→ ℝ
  L_pos: ∀ i,0 < L i
  radius_pos: ∀ i,0 < radius i
  epsilon_pos: ∀ i,0 < epsilon i
  region: ∀ i:B.centers,zbU (i:M) (radius i) ⊆ (ccV (i:M)).target
  weight_nonneg: ∀ i p,0≤ B.weight i p
  weight_positive: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (radius i)
  outer: ∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1)
  parameters: ∀ i j ell,ell∈ Metric.closedBall ((P i).ξ j) (epsilon i)→
    ell≠ 0∧‖ell‖ ≤ ‖(P i).ξ‖+1
  admissible: ∀ (i:B.centers) p,p∈ zdW (i:M) (radius i)→
    zk8 (P i) (fun j=>zaz
      (zce ((P i).ξ j) (L i) (ccV (i:M) i)) (ccV (i:M) p))
  positive: ∀ (i:B.centers) p,p∈ zdW (i:M) (radius i)→ ∀ j,
    0 < (zrn (P i) (P i).ξ (L i) (ccV (i:M) i)
      (ccV (i:M) p)).Q j (zbP gref (i:M) (ccV (i:M) p))
  convex: ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
    (∀ q v,c*g.inner q v v≤ h.inner q v v)→
    ∀ (i:B.centers) p,p∈ zdW (i:M) (radius i)→
      ∀ ell:Base,‖ell‖ ≤ ‖(P i).ξ‖+1→ ∀ v:Base,
        (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
          (zce ell (L i) (ccV (i:M) i)) (ccV (i:M) p) v v
  charts: ∀ (i:B.centers) j ell,ell∈ Metric.closedBall ((P i).ξ j) (epsilon i)→
    ∃ e:OpenPartialHomeomorph JP.Base JP.Base,
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      (∀ x,(zac (e x)).1=zce ell (L i)
        (ccV (i:M) i) (zac x))∧
      ∀ x∈ zbU (i:M) (radius i),zac.symm x∈ e.source
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZwO (gref g:SmoothMetric M) {c C:ℝ}
    (hc:0 < c) (hC:0≤ C):Nonempty (zdA A gref g c C):=by
  classical
  choose P hP using fun p:M=>Zc6
    (zrK gref p).1 (zrK gref p).2
  choose eps heps heps1 hparams using fun p=>ZJh (P p)
  obtain ⟨L,hL,hchoose⟩:=A.ZVM g hc hC
    (fun p=>‖(P p).ξ‖+1) (fun _=>by positivity)
  choose R hR hcharts using fun (p:M) (j:Fin 3)=>
    Zh5 (M:=M) (isCompact_closedBall ((P p).ξ j) (eps p))
      (fun ell hell=>((hparams p j).2 ell hell).1) (hL p)
  let R₀:M→ ℝ:=fun p=>min (R p 0) (min (R p 1) (R p 2))
  have hR₀ (p:M):0 < R₀ p:=lt_min (hR p 0) (lt_min (hR p 1) (hR p 2))
  have hRle (p:M) (j:Fin 3):R₀ p≤ R p j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  choose U hU hpU hUs hgood using fun p=>ZDF gref p (P p) (hP p) (L p)
  obtain ⟨B,r,hr,hinside,hreg,hnon,hpos,houter,hconvex⟩:=hchoose R₀ hR₀ U hU hpU
  refine ⟨{
    B:=B,P:=fun i=>P i,L:=fun i=>L i,
    radius:=r,epsilon:=fun i=>eps i,
    L_pos:=fun i=>hL i,radius_pos:=fun i=>(hr i).1,
    epsilon_pos:=fun i=>heps i,region:=hreg,
    weight_nonneg:=hnon,weight_positive:=hpos,outer:=houter,
    parameters:=fun i j ell hell=>(hparams i j).2 ell hell,
    admissible:=fun i p hp=>(hgood i p (hinside i hp)).1,
    positive:=fun i p hp=>(hgood i p (hinside i hp)).2,
    convex:=hconvex,
    charts:= ?_ }⟩
  intro i j ell hell
  obtain ⟨e,he,hei,heq,hcover⟩:=hcharts (i:M) j (i:M) ell hell
  exact ⟨e,he,hei,heq,hcover (r i) (hr i).1.le ((hr i).2.trans (hRle i j))⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def zuj:=d.B.zpL (fun i=>(d.P i).ξ) d.L
public def basis:=d.B.znD d.P (fun i=>(d.P i).ξ) d.L
public def zoZ:=d.B.zhf d.zuj
omit [CompactSpace M] in
lemma supported (i:d.B.centers):
    tsupport (d.B.weight i) ⊆ zdW (i:M) (d.radius i):=
  zSx d.radius d.region d.weight_nonneg d.weight_positive i
omit [CompactSpace M] in
lemma ZlF (i:d.B.centers) {p:M} (hp:p∈ tsupport (d.B.weight i)):
    (d.basis i (chart (i:M) p)).ξ=
      fun j=>zaz (d.zuj i j) (ccV (i:M) p):=
  zRQ _ _ _ _ _ (d.admissible i p (d.supported i hp))
omit [CompactSpace M] in
lemma ztq (i:d.B.centers) {p:M} (hp:p∈ tsupport (d.B.weight i)) (j:Fin 3):
    ContDiffAt ℝ ∞ (fun y=>(d.basis i y).Q j) (chart (i:M) p):=by
  exact (zRP _ _ _ _
    (d.admissible i p (d.supported i hp)) j).comp (chart (i:M) p)
      JP.pI.contDiff.contDiffAt
omit [CompactSpace M] in
lemma Zbi (p:M):
    d.B.zhT d.basis (fun a=>d.B.weight a.1) d.zoZ p=
      ContinuousLinearMap.id ℝ (CT p):=
  d.B.ZLu d.basis d.zuj
    (fun _ _=>zku _ _ _) d.outer
    (fun i _ _p hp=>congrFun (d.ZlF i hp) _) p
omit [CompactSpace M] in
lemma ZnZ (i:d.B.centers) {p:M} (hp:p∈ tsupport (d.B.weight i)) (j:Fin 3):
    0 < d.B.zfw d.basis (i,j) p (gref.inner p):=by
  have hm:=d.B.zHi gref i hp
  change d.B.zbw i gref.inner
    (JP.pI.symm (JP.pI (chart (i:M) p)))=
    zbP gref (i:M) (ccV (i:M) p) at hm
  rw [LinearIsometryEquiv.symm_apply_apply] at hm
  rw [d.B.zpu i gref.inner hp] at hm
  change 0 < (d.basis i (chart (i:M) p)).Q j
    (zdx (d.B.zdm d.B.zap i gref.inner p))
  rw [hm]
  exact d.positive i p (d.supported i hp) j
end zdA
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
local instance XCn:NormedAddCommGroup TF:=inferInstance
local instance XCo:NormedSpace ℝ TF:=inferInstance
local instance XCm:CompleteSpace TF:=inferInstance
open zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def zro (i:d.B.centers) (j:Fin 3) (y:JP.Base):TF→L[ℝ] ℝ:=
  ((d.basis i y).Q j).comp zdx
public def zrp (i:d.B.centers) (y:JP.Base):TF:=
  zaU (d.B.zbw i gref.inner y)
lemma zRW (i:d.B.centers) (j:Fin 3):
    ContDiffOn ℝ ∞ (d.zro i j) (d.B.zan i:Set JP.Base):=by
  rintro y ⟨p,hp,rfl⟩
  exact ((d.ztq i hp j).clm_comp contDiffAt_const).contDiffWithinAt
omit [T2Space M] in
lemma zII (i:d.B.centers):ContDiff ℝ ∞ (d.zrp i):=
  zaU.contDiff.comp (d.B.zq3 i gref.contMDiff)
lemma zRV (i:d.B.centers) (j:Fin 3) {y:JP.Base}
    (hy:y∈ (d.B.zan i:Set JP.Base)):
    0 < d.zro i j y (d.zrp i y):=by
  obtain ⟨p,hp,rfl⟩:=hy
  change 0 < (d.basis i (chart (i:M) p)).Q j
    (zdx (zaU (d.B.zbw i gref.inner (chart (i:M) p))))
  rw [zzB,d.B.zpu i gref.inner hp]
  exact d.ZnZ i hp j
 theorem inverse_margin (i:d.B.centers) (j:Fin 3):
    ∃ eps:ℝ,0 < eps∧
      ∀ y∈ (d.B.zan i:Set JP.Base),
      ∀ (T:TF→L[ℝ] TF) (H:TF),
        ‖T-ContinuousLinearMap.id ℝ TF‖ < eps→
        ‖H-d.zrp i y‖ < eps→
        T.IsInvertible∧0 < d.zro i j y (T.inverse H):=by
  let f:=fun y:JP.Base=>
    ((ContinuousLinearMap.id ℝ TF,d.zro i j y),d.zrp i y)
  have hf:ContinuousOn f (d.B.zan i:Set JP.Base):=
    (continuousOn_const.prodMk (d.zRW i j).continuousOn).prodMk
      (d.zII i).continuous.continuousOn
  have hK:=(d.B.zan i).isCompact.image_of_continuousOn hf
  obtain ⟨eps,heps,hmargin⟩:=Zo3 hK
    (by rintro _ ⟨y,hy,rfl⟩; rfl)
    (by rintro _ ⟨y,hy,rfl⟩; exact d.zRV i j hy)
  refine ⟨eps,heps,?_⟩
  intro y hy T H hT hH
  apply hmargin (f y) ⟨y,hy,rfl⟩ ((T,d.zro i j y),H)
  change max (max ‖T-ContinuousLinearMap.id ℝ TF‖
    ‖d.zro i j y-d.zro i j y‖) ‖H-d.zrp i y‖ < eps
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  exact max_lt hT hH
end zdA
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
local instance XCc:NormedAddCommGroup TF:=inferInstance
local instance XCd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XCa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XCb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XCe (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XCf (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
 theorem operator_stability: ∃ eps:ℝ,0 < eps∧
    ∀ (T: ∀ p:M,CT p→L[ℝ] CT p)
      (u: ∀ p:M,CT p),
    (∀ i p,p∈ tsupport (d.B.weight i)→
      ‖d.B.zlE i p (T p)-ContinuousLinearMap.id ℝ TF‖ < eps)→
    (∀ i p,p∈ tsupport (d.B.weight i)→
      ‖(d.B.zap i).continuousLinearMapAt ℝ p (u p)-
        d.zrp i (chart (i:M) p)‖ < eps)→
    (∀ p,(T p).IsInvertible)∧
      ∀ (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight a.1)→
        0 < d.B.zfw d.basis a p ((T p).inverse (u p)):=by
  choose e he hmargin using fun a:d.B.centers × Fin 3=>d.inverse_margin a.1 a.2
  obtain ⟨eps,heps,hle⟩:=zww he
  refine ⟨eps,heps,?_⟩
  intro T u hT hu
  have hlocal (a:d.B.centers × Fin 3) (p:M) (hp:p∈ tsupport (d.B.weight a.1)):=
    hmargin a (chart (a.1:M) p) ⟨p,hp,rfl⟩ (d.B.zlE a.1 p (T p))
      ((d.B.zap a.1).continuousLinearMapAt ℝ p (u p))
      ((hT a.1 p hp).trans_le (hle a)) ((hu a.1 p hp).trans_le (hle a))
  constructor
  · intro p
    obtain ⟨i,hi⟩:=d.B.zK0 p
    have hp:=subset_tsupport _ hi
    exact (d.B.ZUu i (d.B.weight_support i hp) (T p)).mp
      (hlocal (i,0) p hp).1
  · intro a p hp
    rw [d.B.ZLn d.basis a.1 (d.B.weight_support a.1 hp) (T p) (u p) a.2]
    exact (hlocal a p hp).2
end zdA
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR.FS
local instance XB6:NormedAddCommGroup TF:=inferInstance
local instance XB7:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XB4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XB5: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XB8 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XB9 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zHn (i:B.centers) (u: ∀ p:M,CT p)
    (hu: ∀ p v w,u p v w=u p w v) {p:M} (hp:p∈ tsupport (B.weight i)):
    (B.zap i).continuousLinearMapAt ℝ p (u p)=
      zaU (B.zbw i u (chart (i:M) p)):=by
  rw [B.zpu i u hp]
  apply (ztZ _ ?_).symm
  intro v w
  change B.zdm B.zap i u p v w=B.zdm B.zap i u p w v
  rw [B.zoo i u (B.weight_support i hp),
    B.zoo i u (B.weight_support i hp)]
  exact hu p _ _
end SmoothingAtlas
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zak {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F))
    {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 eps (G-F)→
      ∀ i p,p∈ tsupport (d.B.weight i)→
        ‖(d.B.zap i).continuousLinearMapAt ℝ p
          ((g.inner-zaA (r • G)) p)-d.zrp i (chart (i:M) p)‖ < eta:=by
  obtain ⟨eps,heps,hnear⟩:=A.ZBo d.B hF r
    (div_pos heta (show 0 < ‖zaU‖+1 by positivity))
  refine ⟨eps,heps,?_⟩
  intro G hG hb i p hp
  have hsym: ∀ p v w,(g.inner-zaA (r • G)) p v w=
      (g.inner-zaA (r • G)) p w v:=by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv pM sM (r • G) p v)
      (mfderiv pM sM (r • G) p w)=
      g.inner p w v-inner ℝ (mfderiv pM sM (r • G) p w)
      (mfderiv pM sM (r • G) p v)
    rw [g.symm,real_inner_comm]
  rw [d.B.zHn i _ hsym hp]
  change ‖zaU (d.B.zbw i (g.inner-zaA (r • G)) (chart (i:M) p))-
    zaU (d.B.zbw i gref.inner (chart (i:M) p))‖ < eta
  rw [← map_sub]
  have hread:d.B.zbw i (g.inner-zaA (r • G)) (chart (i:M) p)-
      d.B.zbw i gref.inner (chart (i:M) p)=
      -d.B.zbw i (zaA (r • G)-zaA (r • F)) (chart (i:M) p):=by
    rw [href]
    simp only [d.B.zpu i _ hp,SmoothingAtlas.zdm,
      Pi.sub_apply,map_sub]
    abel
  rw [hread,map_neg,norm_neg]
  have h:=(zaU.le_opNorm
    (d.B.zbw i (zaA (r • G)-zaA (r • F)) (chart (i:M) p)))
  have hn:=hnear G hG hb i (chart (i:M) p)
  have hmul:‖zaU‖ * ‖d.B.zbw i
      (zaA (r • G)-zaA (r • F)) (chart (i:M) p)‖ < eta:=by
    have he:=(lt_div_iff₀ (show 0 < ‖zaU‖+1 by positivity)).mp hn
    nlinarith [norm_nonneg (d.B.zbw i
      (zaA (r • G)-zaA (r • F)) (chart (i:M) p))]
  exact h.trans_lt hmul
end zdA
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zdQ (i:B.centers) (ell:Base) (L:ℝ):M→ ℝ:=
  restore (i:M) (B.outer i)
    (zce ell L (ccV (i:M) i) ∘ JP.pI)
omit [CompactSpace M] [T2Space M] in
lemma zkw (i:B.centers) (ell:Base) (L:ℝ):
    ContMDiff pM 𝓘(ℝ) ∞ (B.zdQ i ell L):=
  ze2 (i:M) (B.outer_smooth i) (B.outer_support i)
    ((zku _ _ _).comp JP.pI.contDiff)
omit [CompactSpace M] [T2Space M] in
lemma Znv (i:B.centers) (ell ell₀:Base) (L:ℝ):
    B.zdQ i ell L-B.zdQ i ell₀ L=
      (ell.1-ell₀.1) • B.zdQ i (1,0) 0+
        (ell.2-ell₀.2) • B.zdQ i (0,1) 0:=by
  funext p
  by_cases hp:p∈ (chart (i:M)).source
  · simp only [zdQ,restore,hp,indicator_of_mem,Function.comp_apply,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zce,
      zec,za5,Prod.fst_sub,Prod.snd_sub,
      add_apply,smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    ring
  · simp only [zdQ,restore,indicator_of_notMem hp,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_self,mul_zero,add_zero]
omit [CompactSpace M] [T2Space M] in
lemma zSp (i:B.centers) (ell ell₀:Base) (L:ℝ) (p:M):
    (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
      (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i ell₀ L) p)=
      (ell.1-ell₀.1) • (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)+
        (ell.2-ell₀.2) • (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p):=by
  have h1:=((B.zkw i ell L) p).mdifferentiableAt (by simp)
  have h0:=((B.zkw i ell₀ L) p).mdifferentiableAt (by simp)
  have hx:=((B.zkw i (1,0) 0) p).mdifferentiableAt (by simp)
  have hy:=((B.zkw i (0,1) 0) p).mdifferentiableAt (by simp)
  erw [← mfderiv_sub h1 h0,B.Znv]
  erw [mfderiv_add (hx.const_smul _) (hy.const_smul _),
    const_smul_mfderiv hx,const_smul_mfderiv hy]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR.FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma zSo: ∃ D:ℝ,1≤ D∧
    ∀ i j p,p∈ tsupport (B.weight j)→ ∀ (ell ell₀:Base) (L:ℝ),
      ‖B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
        B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell₀ L) p)‖ ≤
        D*‖ell-ell₀‖ :=by
  choose Dx hDx hx using fun i=>B.covectorFrame_bound (B.zdQ i (1,0) 0)
    (B.zkw i (1,0) 0)
  choose Dy hDy hy using fun i=>B.covectorFrame_bound (B.zdQ i (0,1) 0)
    (B.zkw i (0,1) 0)
  let D:=1+∑ i,(Dx i+Dy i)
  have hD:1≤ D:=by
    have:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>add_nonneg (zero_le_one.trans (hDx i))
      (zero_le_one.trans (hDy i)))
    dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro i j p hp ell ell₀ L
  have he:B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
      B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell₀ L) p)=
      (ell.1-ell₀.1) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)+
      (ell.2-ell₀.2) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p):=by
    unfold ze5
    erw [← ContinuousLinearMap.sub_comp,B.zSp]
    erw [ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp]
  rw [he]
  have h1: |ell.1-ell₀.1| ≤ ‖ell-ell₀‖ :=by simpa only [Prod.fst_sub,Real.norm_eq_abs] using norm_fst_le (ell-ell₀)
  have h2: |ell.2-ell₀.2| ≤ ‖ell-ell₀‖ :=by simpa only [Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (ell-ell₀)
  have hxy:Dx i+Dy i≤ D:=by
    have:=Finset.single_le_sum (fun i _=>add_nonneg (zero_le_one.trans (hDx i))
      (zero_le_one.trans (hDy i))) (Finset.mem_univ i)
    dsimp only [D]; linarith
  calc
    _≤ ‖(ell.1-ell₀.1) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)‖+
        ‖(ell.2-ell₀.2) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p)‖ :=norm_add_le _ _
    _≤ ‖ell-ell₀‖*Dx i+‖ell-ell₀‖*Dy i:=by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul h1 (hx i j p hp) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul h2 (hy i j p hp) (norm_nonneg _) (norm_nonneg _))
    _=(Dx i+Dy i)*‖ell-ell₀‖ :=by ring
    _≤ D*‖ell-ell₀‖ :=mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zai SM
local instance Xvc:NormedAddCommGroup TF:=inferInstance
local instance Xvd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xva: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xvb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xve (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xvf (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def ziS (ell:d.B.centers→ Fin 3→ Base):=
  d.B.zhf (d.B.zpL ell d.L)
 theorem circular_operator_metric_stability {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)):
    ∃ phaseTol weightTol mapTol:ℝ,0 < phaseTol∧0 < weightTol∧0 < mapTol∧
      ∀ (ell:d.B.centers→ Fin 3→ Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < phaseTol)→
      (∀ a,tsupport (psi a) ⊆ tsupport (d.B.weight a.1))→
      (∀ a p,|psi a p-d.B.weight a.1 p| < weightTol)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mapTol (G-F)→
      (∀ p,(d.B.zhT d.basis psi (d.ziS ell) p).IsInvertible)∧
      ∀ (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight a.1)→
        0 < d.B.zfw d.basis a p
          ((d.B.zhT d.basis psi (d.ziS ell) p).inverse
            ((g.inner-zaA (r • G)) p)):=by
  obtain ⟨eta,heta,hstable⟩:=d.operator_stability
  obtain ⟨delta,hdelta,hoperator⟩:=d.B.ZLO d.basis
    (fun a _p hp=>d.ztq a.1 hp a.2) d.zoZ
    (fun a=>d.B.ztS d.zuj
      (fun _ _=>zku _ _ _) a) heta
  obtain ⟨D,hD,hphase⟩:=d.B.zSo
  obtain ⟨mapTol,hmapTol,hmetric⟩:=d.Zak hF r href heta
  have hDpos:0 < D+1:=by linarith
  refine ⟨delta/(D+1),delta,mapTol,div_pos hdelta hDpos,hdelta,hmapTol,?_⟩
  intro ell psi hell hs hw G hG hGF
  apply hstable _ _
  · intro i p hp
    have hdiff: ∀ (j:d.B.centers) (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight j)→
        p∈ tsupport (d.B.weight a.1)→
        ‖d.B.ze5 j p (d.B.zfd (d.ziS ell) a p)-
          d.B.ze5 j p (d.B.zfd d.zoZ a p)‖ < delta:=by
      intro j a p hp _ha
      change ‖d.B.ze5 j p
          (mfderiv pM 𝓘(ℝ) (d.B.zdQ a.1 (ell a.1 a.2) (d.L a.1)) p)-
        d.B.ze5 j p
          (mfderiv pM 𝓘(ℝ) (d.B.zdQ a.1 ((d.P a.1).ξ a.2) (d.L a.1)) p)‖ < delta
      have hbound:=hphase a.1 j p hp (ell a.1 a.2) ((d.P a.1).ξ a.2) (d.L a.1)
      have ht:=(lt_div_iff₀ hDpos).mp (hell a.1 a.2)
      have hn:=norm_nonneg (ell a.1 a.2-(d.P a.1).ξ a.2)
      exact hbound.trans_lt (by nlinarith)
    have hh:=hoperator psi (d.ziS ell) hs hw hdiff i p hp
    have hid:d.B.zlE i p
        (d.B.zhT d.basis (fun a=>d.B.weight a.1) d.zoZ p)=
        ContinuousLinearMap.id ℝ TF:=by
      rw [d.Zbi]
      apply ContinuousLinearMap.ext
      intro H
      change (d.B.zap i).continuousLinearMapAt ℝ p
        ((d.B.zap i).symmL ℝ p H)=H
      exact (d.B.zap i).continuousLinearMapAt_symmL
        (d.B.zb1 i (d.B.weight_support i hp)) H
    rw [hid] at hh
    exact hh
  · exact hmetric G hG hGF
end zdA
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR.FS
local instance XCi:NormedAddCommGroup TF:=inferInstance
local instance XCj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XCg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XCh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XCk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XCl (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zsu {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)):
    ∃ phaseTol weightTol mapTol:ℝ,0 < phaseTol∧0 < weightTol∧0 < mapTol∧
      ∀ (ell:d.B.centers→ Fin 3→ SM.Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < phaseTol)→
      (∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))→
      (∀ a p,0≤ psi a p)→
      (∀ a,tsupport (psi a) ⊆ tsupport (d.B.weight a.1))→
      (∀ a p,|psi a p-d.B.weight a.1 p| < weightTol)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mapTol (G-F)→
      ∃ f:zfh (d.B.centers × Fin 3) (g.inner-zaA (r • G)),
        f.phase=d.ziS ell∧
        f.amplitude=d.B.zhs d.basis psi (d.ziS ell)
          (g.inner-zaA (r • G))∧
        (∀ a p,0≤ f.amplitude a p)∧
        (∀ a p,0 < f.amplitude a p↔0 < psi a p)∧
        ∀ a,tsupport (f.amplitude a) ⊆ tsupport (psi a):=by
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hstable⟩:=d.circular_operator_metric_stability hF r href
  refine ⟨pt,wt,mt,hpt,hwt,hmt,?_⟩
  intro ell psi hell hpsi hnon hs hw G hG hnear
  obtain ⟨hinv,hpos⟩:=hstable ell psi hell hs hw G hG hnear
  let phi:=d.ziS ell
  let u:=g.inner-zaA (r • G)
  have hphi (a:d.B.centers × Fin 3):ContMDiff pM 𝓘(ℝ) ∞ (phi a):=
    d.B.ztS (d.B.zpL ell d.L)
      (fun _ _=>zai.zku _ _ _) a
  have hscaled:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)):=
    g.contMDiff.sub_section (A.zgL hscaled)
  have hsym: ∀ p v w,u p v w=u p w v:=by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv pM sM (r • G) p v)
      (mfderiv pM sM (r • G) p w)=
      g.inner p w v-inner ℝ (mfderiv pM sM (r • G) p w)
      (mfderiv pM sM (r • G) p v)
    rw [g.symm,real_inner_comm]
  have hp: ∀ a p,p∈ tsupport (psi a)→
      0 < d.B.zfw d.basis a p
        (d.B.zli d.basis psi phi u p):=
    fun a p hp=>hpos a p (hs a hp)
  let amp:=d.B.zhs d.basis psi phi u
  let f:zfh (d.B.centers × Fin 3) u:={
    amplitude:=amp
    phase:=phi
    smoothAmplitude:=fun a=>d.B.zUK
      d.basis psi phi hpsi hphi (fun a=>(hs a).trans (d.B.weight_support a.1))
      (fun a p ha=>d.ztq a.1 (hs a ha) a.2) d.outer hinv u hu hp a
    smoothPhase:=hphi
    sum_eq:=d.B.zUJ d.basis psi phi hinv u hsym
      (fun a p ha=>(hp a p ha).le) }
  refine ⟨f,rfl,rfl,?_,?_,?_⟩
  · intro a p
    exact mul_nonneg (hnon a p) (Real.sqrt_nonneg _)
  · exact d.B.Zsm d.basis psi phi u hp
  · intro a
    exact tsupport_mul_subset_left
end zdA
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Countable κ]
lemma Zwl
    (center:ι→ M) (L r:ι→ ℝ) (hr: ∀ i,0 < r i)
    (hreg: ∀ i,zbU (center i) (r i) ⊆ (ccV (center i)).target)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (base point:κ→ M)
    (hbase: ∀ k,point k∈ (ccV (base k)).source)
    (hfirst: ∀ k,point k∈ (ccV (center (first k))).source)
    (hsecond: ∀ k,point k∈ (ccV (center (second k))).source)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ i j,(zlO (center i) (center j) (ell i) (L i) (r j) (r i)).Finite)∧
      (∀ k,zde
        (zaz (zfG (center (first k)) (ell (first k)) (L (first k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))
        (zaz (zfG (center (second k)) (ell (second k)) (L (second k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))≠ 0):=by
  let K:ι × ι→ Set ℝ:=fun a=>zyM (center a.1) (center a.2) (r a.2) (r a.1)
  let V:ι × ι→ Set ℝ:=fun a=>zvS (center a.1) (center a.2) (r a.2)
  let u:ι × ι→ ℝ→ zaS:=fun a=>zCU (center a.1) (center a.2) (r a.2)
  have hK (a:ι × ι):IsCompact (K a):=Zm4 _ _ (hreg a.2) (hreg a.1)
  have hV (a:ι × ι):IsOpen (V a):=Zm6 _ _ (hreg a.2)
  have hu (a:ι × ι):ContDiffOn ℝ ∞ (u a) (V a):=Zm8 _ _ (hreg a.2)
  have hKV (a:ι × ι):K a ⊆ V a:=zSb _ _ (hreg a.1)
  have hv (a:ι × ι) (t:ℝ) (ht:t∈ K a):deriv (u a) t≠ 0:=
    Zm7 _ _ (hr a.2) (hreg a.2) (hKV a ht)
  obtain ⟨ell,hell,hfinite,_,hcross⟩:=Zwk center L Prod.fst
    u V hV hu K hK hKV hv first second hdistinct base point hbase hfirst hsecond U hU hne
  refine ⟨ell,hell,?_,hcross⟩
  intro i j
  exact Znu (center i) (center j) (ell i) (L i)
    (hr j) (hreg j) (hreg i) (hfinite (i,j))
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zW6
    (index:ι→ A.centers) (r0 lo hi L:ι→ ℝ)
    (hlo: ∀ i,0 < lo i) (hlohi: ∀ i,lo i < hi i) (hhi: ∀ i,hi i < r0 i)
    (hpos: ∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r0 i))
    (hreg: ∀ i,zbU (index i:M) (r0 i) ⊆
      (ccV (index i:M)).target)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ (r:ι→ ℝ) (ell:ι→ zaS),ell∈ U∧
      (∀ i,lo i < r i∧r i < hi i)∧
      (znE (fun i=>(index i:M)) r).Finite∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        zcL (index i:M) (r i) ∩ zcL (index j:M) (r j) ∩
          zcL (index k:M) (r k)= ∅)∧
      (∀ i j,i≠ j→ ∀ p∈ zcL (index i:M) (r i) ∩
          zcL (index j:M) (r j),
        ∃ q:M,p∈ (ccV q).source∧
          zde (zoD (index i:M) q p)
            (zoD (index j:M) q p)≠ 0)∧
      (∀ i j,(zlO (index i:M) (index j:M)
        (ell i) (L i) (r j) (r i)).Finite)∧
      (∀ i j,i≠ j→ ∀ p∈ znE (fun k=>(index k:M)) r,
        p∈ (ccV (index i:M)).source→
        p∈ (ccV (index j:M)).source→
          zde
            (zaz (zfG (index i:M) (ell i) (L i) ∘
              (ccV (index i:M)).symm) (ccV (index i:M) p))
            (zaz (zfG (index j:M) (ell j) (L j) ∘
              (ccV (index i:M)).symm) (ccV (index i:M) p))≠ 0):=by
  classical
  obtain ⟨r,hr,hpair,htriple,htrans⟩:=A.Zxc index r0 lo hi
    hlo hlohi hhi hpos
  let P:Set M:=znE (fun i=>(index i:M)) r
  have hP:P.Finite:=Zne _ _ hpair
  let:Fintype P:=hP.fintype
  let κ:={a:zCi ι × P //
    (a.2:M)∈ (ccV (index a.1.1.1:M)).source∧
    (a.2:M)∈ (ccV (index a.1.1.2:M)).source}
  let:Fintype κ:=Fintype.ofFinite κ
  let first:κ→ ι:=fun a=>a.1.1.1.1
  let second:κ→ ι:=fun a=>a.1.1.1.2
  let point:κ→ M:=fun a=>a.1.2
  let base:κ→ M:=fun a=>(index (first a):M)
  have hrad (i:ι):0 < r i:=(hlo i).trans (hr i).1
  have hnew (i:ι):zbU (index i:M) (r i) ⊆
      (ccV (index i:M)).target:=by
    have hs:(r i)^2≤ (r0 i)^2:=by
      have h1:=(hr i).2
      have h2:=hhi i
      have h3:=hrad i
      nlinarith
    intro x hx
    exact hreg i (hx.trans hs)
  obtain ⟨ell,hell,htangent,hcross⟩:=Zwl
    (fun i=>(index i:M)) L r hrad hnew first second (fun a=>a.1.1.2)
    base point (fun a=>a.2.1) (fun a=>a.2.1) (fun a=>a.2.2) U hU hne
  refine ⟨r,ell,hell,hr,hP,htriple,htrans,htangent,?_⟩
  intro i j hij p hp hi hj
  let a:κ:=⟨(⟨(i,j),hij⟩,⟨p,hp⟩),hi,hj⟩
  exact hcross a
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zai zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLd (P:ι→ Set Base)
    (hP: ∀ i,IsCompact (P i)) (hP0: ∀ i ell,ell∈ P i→ ell≠ 0)
    (L:ι→ ℝ) (hL: ∀ i,0 < L i):
    ∃ R:ι→ ℝ,(∀ i,0 < R i)∧
      ∀ (index:ι→ A.centers) (r₀ lo hi:ι→ ℝ),
      (∀ i,0 < lo i)→ (∀ i,lo i < hi i)→ (∀ i,hi i < r₀ i)→
      (∀ i,r₀ i≤ R i)→
      (∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r₀ i))→
      (∀ i,zbU (index i:M) (r₀ i) ⊆ (ccV (index i:M)).target)→
      ∀ U:Set (ι→ Base),IsOpen U→ U.Nonempty→ (∀ ell∈ U,∀ i,ell i∈ P i)→
      ∃ (r:ι→ ℝ) (ell:ι→ Base) (curves:ι→ zcb A),
        ell∈ U∧(∀ i,lo i < r i∧r i < hi i)∧
        (∀ i,(curves i).index=index i)∧
        (∀ i,(curves i).carrier=zcL (index i:M) (r i))∧
        (∀ i x,(zac ((curves i).phase x)).1=
          zce (ell i) (L i) (ccV (index i:M) (index i)) (zac x))∧
        (∀ i x,x∈ zbU (index i:M) (r i)→
          zac.symm x∈ (curves i).phase.source)∧
        (znE (fun i=>(index i:M)) r).Finite∧
        (∀ i j k,i≠ j→ i≠ k→ j≠ k→
          (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier= ∅)∧
        (∀ i j,i≠ j→ ∀ p∈ (curves i).carrier ∩ (curves j).carrier,
          ∃ q:M,p∈ (ccV q).source∧
            zde (zoD (index i:M) q p)
              (zoD (index j:M) q p)≠ 0)∧
        (∀ i j,(zlO (index i:M) (index j:M)
          (ell i) (L i) (r j) (r i)).Finite)∧
        (∀ i j,i≠ j→ ∀ p∈ znE (fun k=>(index k:M)) r,
          p∈ (ccV (index i:M)).source→ p∈ (ccV (index j:M)).source→
            zde
              (zaz (zfG (index i:M) (ell i) (L i) ∘
                (ccV (index i:M)).symm) (ccV (index i:M) p))
              (zaz (zfG (index j:M) (ell j) (L j) ∘
                (ccV (index i:M)).symm) (ccV (index i:M) p))≠ 0):=by
  choose R hR hcharts using fun i=>Zh5 (M:=M) (hP i) (hP0 i) (hL i)
  refine ⟨R,hR,?_⟩
  intro index r₀ lo hi hlo hlohi hhi hrR hpos hreg U hU hne hUP
  obtain ⟨r,ell,hell,hr,hcross,htriple,htrans,htangent,hind⟩:=
    A.zW6 index r₀ lo hi L hlo hlohi hhi hpos hreg U hU hne
  have hrpos (i:ι):0 < r i:=(hlo i).trans (hr i).1
  have hr0 (i:ι):r i < r₀ i:=(hr i).2.trans (hhi i)
  have hrreg (i:ι):zbU (index i:M) (r i) ⊆
      (ccV (index i:M)).target:=by
    intro x hx
    apply hreg i
    change zcn (ccV (index i:M) (index i)) x≤ (r i)^2 at hx
    change zcn (ccV (index i:M) (index i)) x≤ (r₀ i)^2
    exact hx.trans (by nlinarith [hrpos i,hr0 i])
  choose e he hei hephase hecover using fun i=>hcharts i (index i) (ell i) (hUP ell hell i)
  have hcover (i:ι): ∀ x∈ zbU (index i:M) (r i),
      zac.symm x∈ (e i).source:=
    hecover i (r i) (hrpos i).le ((hr0 i).le.trans (hrR i))
  let curves:ι→ zcb A:=fun i=>
    A.zIO (index i) (hrpos i) (by nlinarith [hrpos i,hr0 i])
      (hpos i) (hrreg i) (e i) (he i) (hei i) (hcover i)
  refine ⟨r,ell,curves,hell,hr,(fun _=>rfl),(fun _=>rfl),hephase,hcover,
    hcross,htriple,htrans,htangent,hind⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
public structure zje (B:SmoothingAtlas M) (ι:Type*) [Fintype ι] where
  curves:ι→ zcb B
  radius:ι→ ℝ
  outerRadius:ι→ ℝ
  chartRadius:ι→ ℝ
  linearPart:ι→ Base
  convexPart:ι→ ℝ
  radius_pos: ∀ a,0 < radius a
  radius_outer: ∀ a,(radius a)^2 < (outerRadius a)^2
  radius_chart: ∀ a,radius a < chartRadius a
  weight_positive: ∀ a p,0 < B.weight (curves a).index p↔
    p∈ zcf ((curves a).index:M) (outerRadius a)
  region: ∀ a,zbU ((curves a).index:M) (radius a) ⊆
    (ccV ((curves a).index:M)).target
  carrier: ∀ a,(curves a).carrier=zcL ((curves a).index:M) (radius a)
  cover: ∀ a x,x∈ zbU ((curves a).index:M) (radius a)→
    zac.symm x∈ (curves a).phase.source
  first_coordinate: ∀ a x,(zac ((curves a).phase x)).1=
    zce (linearPart a) (convexPart a)
      (ccV ((curves a).index:M) (curves a).index) (zac x)
  pair_finite: ∀ a b,a≠ b→ ((curves a).carrier ∩ (curves b).carrier).Finite
  triple_empty: ∀ a b c,a≠ b→ a≠ c→ b≠ c→
    (curves a).carrier ∩ (curves b).carrier ∩ (curves c).carrier= ∅
  tangencies_finite: ∀ a b,(zlO ((curves a).index:M) ((curves b).index:M)
    (linearPart a) (convexPart a) (radius b) (radius a)).Finite
  independent: ∀ a b,a≠ b→ ∀ p∈ zdB curves univ,
    p∈ (ccV ((curves a).index:M)).source→
    p∈ (ccV ((curves b).index:M)).source→
    zde
      (zaz (zfG ((curves a).index:M) (linearPart a) (convexPart a) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))
      (zaz (zfG ((curves b).index:M) (linearPart b) (convexPart b) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))≠ 0
namespace zje
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public def ZYa (d:zje B ι) (amp phi:ι→ M→ ℝ)
    (hamp: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amp a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hamp0: ∀ a p,0≤ amp a p)
    (hpos: ∀ a p,0 < amp a p↔p∈ zcf ((d.curves a).index:M) (d.radius a))
    (hgerm: ∀ a p,p∈ zcf ((d.curves a).index:M) (d.radius a)→
      phi a=ᶠ[𝓝 p] (fun q=>((d.curves a).phase (chart ((d.curves a).index:M) q)) 0)):
    zfD B ι where
  curves:=d.curves
  radius:=d.radius
  outerRadius:=d.outerRadius
  chartRadius:=d.chartRadius
  linearPart:=d.linearPart
  convexPart:=d.convexPart
  radius_pos:=d.radius_pos
  radius_outer:=d.radius_outer
  radius_chart:=d.radius_chart
  weight_positive:=d.weight_positive
  region:=d.region
  carrier:=d.carrier
  cover:=d.cover
  first_coordinate:=d.first_coordinate
  pair_finite:=d.pair_finite
  triple_empty:=d.triple_empty
  tangencies_finite:=d.tangencies_finite
  independent:=d.independent
  amplitude:=amp
  phase:=phi
  zgP:=hphi
  zgh:=hamp
  amplitude_nonneg:=hamp0
  amplitude_positive:=hpos
  phase_germ:=hgerm
end zje
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
 theorem prepared_circular_family_geometry (P:ι→ Set Base)
    (hP: ∀ i,IsCompact (P i)) (hP0: ∀ i ell,ell∈ P i→ ell≠ 0)
    (L:ι→ ℝ) (hL: ∀ i,0 < L i):
    ∃ R:ι→ ℝ,(∀ i,0 < R i)∧
      ∀ (index:ι→ A.centers) (r₀ lo hi:ι→ ℝ),
      (∀ i,0 < lo i)→ (∀ i,lo i < hi i)→ (∀ i,hi i < r₀ i)→
      (∀ i,r₀ i≤ R i)→
      (∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r₀ i))→
      (∀ i,zbU (index i:M) (r₀ i) ⊆ (ccV (index i:M)).target)→
      ∀ U:Set (ι→ Base),IsOpen U→ U.Nonempty→ (∀ ell∈ U,∀ i,ell i∈ P i)→
      ∃ d:zje A ι,
        d.linearPart∈ U∧(∀ i,lo i < d.radius i∧d.radius i < hi i)∧
        (∀ i,(d.curves i).index=index i)∧
        d.outerRadius=r₀∧d.chartRadius=r₀∧d.convexPart=L:=by
  obtain ⟨R,hR,hchoose⟩:=A.ZLd P hP hP0 L hL
  refine ⟨R,hR,?_⟩
  intro index r₀ lo hi hlo hlohi hhi hrR hpos hreg U hU hne hUP
  obtain ⟨r,ell,curves,hell,hr,hindex,hcarrier,hphase,hcover,hcross,htriple,htrans,htan,hind⟩:=
    hchoose index r₀ lo hi hlo hlohi hhi hrR hpos hreg U hU hne hUP
  have hrpos (a:ι):0 < r a:=(hlo a).trans (hr a).1
  have hrr₀ (a:ι):r a < r₀ a:=(hr a).2.trans (hhi a)
  have hc (a:ι):(curves a).carrier=zcL ((curves a).index:M) (r a):=by
    simpa only [hindex] using hcarrier a
  have hreg' (a:ι):zbU ((curves a).index:M) (r a) ⊆
      (ccV ((curves a).index:M)).target:=by
    simp only [hindex]
    intro x hx
    apply hreg a
    change zcn (ccV (index a:M) (index a)) x≤ (r a)^2 at hx
    change zcn (ccV (index a:M) (index a)) x≤ (r₀ a)^2
    exact hx.trans (by nlinarith [hrpos a,hrr₀ a])
  have hsubset:zdB curves univ ⊆ znE (fun a=>(index a:M)) r:=by
    rintro p ⟨a,_,b,_,hab,hpa,hpb⟩
    apply mem_iUnion.mpr
    exact ⟨⟨(a,b),hab⟩,by rw [← hcarrier a,← hcarrier b]; exact ⟨hpa,hpb⟩⟩
  let d:zje A ι:={
    curves:=curves,radius:=r,outerRadius:=r₀,chartRadius:=r₀,
    linearPart:=ell,convexPart:=L,
    radius_pos:=hrpos,
    radius_outer:=fun a=>by nlinarith [hrpos a,hrr₀ a],
    radius_chart:=hrr₀,
    weight_positive:=fun a=>by simpa only [hindex] using hpos a,
    region:=hreg',carrier:=hc,
    cover:=fun a=>by simpa only [hindex] using hcover a,
    first_coordinate:=fun a=>by simpa only [hindex] using hphase a,
    pair_finite:=fun a b hab=>hcross.subset (fun p hp=>hsubset
      (zyB curves (mem_univ a) (mem_univ b) hab hp.1 hp.2)),
    triple_empty:=htriple,
    tangencies_finite:=fun a b=>by simpa only [hindex] using htan a b,
    independent:=by
      intro a b hab p hp hpa hpb
      simpa only [hindex] using hind a b hab p (hsubset hp)
        (by simpa only [hindex] using hpa) (by simpa only [hindex] using hpb) }
  exact ⟨d,hell,hr,hindex,rfl,rfl,rfl⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR.FS
open SM zai zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xg4:NormedAddCommGroup TF:=inferInstance
local instance Xg5:NormedSpace ℝ TF:=inferInstance
local instance Xg2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xg3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xg6 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xg7 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zx6 {ι:Type*} [Fintype ι] [DecidableEq ι]
    (index:ι→ d.B.centers) (component:ι→ Fin 3)
    (lo hi:ι→ ℝ) (hlo: ∀ a,0 < lo a) (hlohi: ∀ a,lo a < hi a)
    (hhi: ∀ a,hi a < d.radius (index a))
    {eta:ℝ} (heta:0 < eta):
    ∃ q:zje d.B ι,
      (∀ a,lo a < q.radius a∧q.radius a < hi a)∧
      (∀ a,(q.curves a).index=index a)∧
      (∀ a,q.outerRadius a=d.radius (index a))∧
      (∀ a,q.chartRadius a=d.radius (index a))∧
      (∀ a,q.convexPart a=d.L (index a))∧
      (∀ a,‖q.linearPart a-(d.P (index a)).ξ (component a)‖ < eta)∧
      ∀ a,q.linearPart a∈ Metric.closedBall ((d.P (index a)).ξ (component a))
        (d.epsilon (index a)):=by
  classical
  let eps:ι→ ℝ:=fun a=>min eta (d.epsilon (index a))
  let U:Set (ι→ Base):={ell | ∀ a,‖ell a-(d.P (index a)).ξ (component a)‖ < eps a}
  have hU:IsOpen U:=by
    simp only [U,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    exact isOpen_lt (((continuous_apply a).sub continuous_const).norm) continuous_const
  have hne:U.Nonempty:=by
    refine ⟨fun a=>(d.P (index a)).ξ (component a),?_⟩
    intro a
    simpa only [sub_self,norm_zero] using lt_min heta (d.epsilon_pos (index a))
  obtain ⟨r,ell,hell,hr,hcross,htriple,htrans,htangent,hind⟩:=
    d.B.zW6 index (fun a=>d.radius (index a)) lo hi
      (fun a=>d.L (index a)) hlo hlohi hhi
      (fun a=>d.weight_positive (index a)) (fun a=>d.region (index a)) U hU hne
  have hball (a:ι):ell a∈ Metric.closedBall ((d.P (index a)).ξ (component a))
      (d.epsilon (index a)):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact ((hell a).trans_le (min_le_right _ _)).le
  choose e he hei hephase hecover using fun a=>d.charts (index a) (component a) (ell a) (hball a)
  have hrpos (a:ι):0 < r a:=(hlo a).trans (hr a).1
  have hrr (a:ι):r a < d.radius (index a):=(hr a).2.trans (hhi a)
  have hrreg (a:ι):zbU (index a:M) (r a) ⊆
      (ccV (index a:M)).target:=by
    intro x hx
    change zcn (ccV (index a:M) (index a)) x≤ (r a)^2 at hx
    exact d.region (index a) (hx.trans (by nlinarith [hrpos a,hrr a]))
  have hcover (a:ι): ∀ x∈ zbU (index a:M) (r a),
      zac.symm x∈ (e a).source:=by
    intro x hx
    apply hecover a x
    change zcn (ccV (index a:M) (index a)) x≤ (r a)^2 at hx
    change zcn (ccV (index a:M) (index a)) x≤ (d.radius (index a))^2
    exact hx.trans (by nlinarith [hrpos a,hrr a])
  let curves:ι→ zcb d.B:=fun a=>
    d.B.zIO (index a) (hrpos a) (by nlinarith [hrpos a,hrr a])
      (d.weight_positive (index a)) (hrreg a) (e a) (he a) (hei a) (hcover a)
  have hcarrier (a:ι):(curves a).carrier=zcL (index a:M) (r a):=rfl
  have hsub:zdB curves univ ⊆ znE (fun a=>(index a:M)) r:=by
    rintro p ⟨a,_,b,_,hab,hpa,hpb⟩
    exact mem_iUnion.mpr ⟨⟨(a,b),hab⟩,⟨hpa,hpb⟩⟩
  let q:zje d.B ι:={
    curves:=curves,radius:=r,outerRadius:=fun a=>d.radius (index a),
    chartRadius:=fun a=>d.radius (index a),linearPart:=ell,convexPart:=fun a=>d.L (index a),
    radius_pos:=hrpos,radius_outer:=fun a=>by nlinarith [hrpos a,hrr a],
    radius_chart:=hrr,weight_positive:=fun a=>d.weight_positive (index a),
    region:=hrreg,carrier:=hcarrier,cover:=hcover,first_coordinate:=hephase,
    pair_finite:=fun a b hab=>hcross.subset (fun _ hp=>hsub
      (zyB curves (mem_univ a) (mem_univ b) hab hp.1 hp.2)),
    triple_empty:=htriple,tangencies_finite:=htangent,
    independent:=fun a b hab p hp hpa hpb=>hind a b hab p (hsub hp) hpa hpb }
  exact ⟨q,hr,(fun _=>rfl),(fun _=>rfl),(fun _=>rfl),(fun _=>rfl),
    (fun a=>(hell a).trans_le (min_le_left _ _)),hball⟩
end zdA
namespace zfh
variable {u: ∀ p:M,CT p} {ι κ:Type*} [Fintype ι] [Fintype κ]
public def reindex (f:zfh ι u) (e:κ ≃ ι):zfh κ u where
  amplitude:=f.amplitude ∘ e
  phase:=f.phase ∘ e
  smoothAmplitude a:=f.smoothAmplitude (e a)
  smoothPhase a:=f.smoothPhase (e a)
  sum_eq p:=by
    simpa only [Function.comp_apply] using
      (e.sum_comp (fun a=>(f.amplitude a p)^2 •
        SmoothingAtlas.zgt (f.phase a) p)).trans (f.sum_eq p)
end zfh
namespace zje
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public def zzm (q:zje B ι) (a:ι):M→ ℝ:=
  B.zdQ (q.curves a).index (q.linearPart a) (q.convexPart a)
omit [CompactSpace M] [T2Space M] in
lemma Zsh (q:zje B ι)
    (houter: ∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1))
    (a:ι) {p:M}
    (hp:p∈ zcf ((q.curves a).index:M) (q.radius a)):
    q.zzm a=ᶠ[𝓝 p]
      (fun x=>((q.curves a).phase (chart ((q.curves a).index:M) x)) 0):=by
  have hw:B.weight (q.curves a).index p≠ 0:=by
    apply ne_of_gt ((q.weight_positive a p).mpr ?_)
    exact ⟨hp.1,hp.2.trans (q.radius_outer a)⟩
  let loc:B.centers→ Fin 3→ Base→ ℝ:=fun i _=>
    zce (q.linearPart a) (q.convexPart a) (ccV (i:M) i)
  have hg:=B.zVm loc ((q.curves a).index,0)
    (houter (q.curves a).index) (subset_tsupport _ hw)
  change q.zzm a=ᶠ[𝓝 p]
    (zce (q.linearPart a) (q.convexPart a)
      (ccV ((q.curves a).index:M) (q.curves a).index) ∘
        ccV ((q.curves a).index:M)) at hg
  apply hg.trans
  apply Filter.Eventually.of_forall
  intro x
  have hh:=q.first_coordinate a (chart ((q.curves a).index:M) x)
  change ((q.curves a).phase (chart ((q.curves a).index:M) x)) 0=_ at hh
  exact hh.symm
omit [CompactSpace M] [T2Space M] in
lemma ZYb {N m:ℕ} (q:zje B (Fin (N*m)))
    {u: ∀ p:M,CT p}
    (f:Fin N→ zfh (Fin m) u) (hN:0 < N)
    (hamp: ∀ k a p,0≤ (f k).amplitude a p)
    (hpos: ∀ a p,0 < (f a.divNat).amplitude a.modNat p↔
      p∈ zcf ((q.curves a).index:M) (q.radius a))
    (hphase: ∀ a,(f a.divNat).phase a.modNat=q.zzm a)
    (houter: ∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1)):
    ∃ D:zfD B (Fin (N*m)),
      D.curves=q.curves∧D.radius=q.radius∧D.outerRadius=q.outerRadius∧
      D.chartRadius=q.chartRadius∧D.linearPart=q.linearPart∧D.convexPart=q.convexPart∧
      (∀ a p,D.amplitude a p=(f a.divNat).znP N a.modNat p)∧
      (∀ a,D.phase a=(f a.divNat).phase a.modNat)∧D.zx6=u:=by
  let amp:=fun a:Fin (N*m)=>(f a.divNat).znP N a.modNat
  let phi:=fun a:Fin (N*m)=>(f a.divNat).phase a.modNat
  have ha: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amp a):=
    fun a=>(f a.divNat).Zt2 N a.modNat
  have hp: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a):=
    fun a=>(f a.divNat).smoothPhase a.modNat
  have hn: ∀ a p,0≤ amp a p:=fun a p=>
    div_nonneg (hamp _ _ _) (Real.sqrt_nonneg _)
  have hpos': ∀ a p,0 < amp a p↔
      p∈ zcf ((q.curves a).index:M) (q.radius a):=by
    intro a p
    exact ((f a.divNat).Zt1 hN a.modNat p).trans (hpos a p)
  have hg: ∀ a p,p∈ zcf ((q.curves a).index:M) (q.radius a)→
      phi a=ᶠ[𝓝 p] (fun x=>((q.curves a).phase (chart ((q.curves a).index:M) x)) 0):=by
    intro a p hpa
    change (f a.divNat).phase a.modNat=ᶠ[𝓝 p] _
    rw [hphase a]
    exact q.Zsh houter a hpa
  let D:=q.ZYa amp phi ha hp hn hpos' hg
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ _=>rfl),(fun _=>rfl),?_⟩
  exact D.ZhT f (fun _ _=>rfl) (fun _=>rfl) hN
end zje
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def zp2 {N m:ℕ} (e:Fin m ≃ (d.B.centers × Fin 3))
    (q:zje d.B (Fin (N*m))) (k:Fin N) (i:d.B.centers) (j:Fin 3):Base:=
  q.linearPart (finProdFinEquiv (k,e.symm (i,j)))
public def znQ {N m:ℕ} (e:Fin m ≃ (d.B.centers × Fin 3))
    (q:zje d.B (Fin (N*m))) (k:Fin N) (b:d.B.centers × Fin 3):M→ ℝ:=
  zd5 (b.1:M) (d.B.weight b.1) (d.radius b.1)
    (q.radius (finProdFinEquiv (k,e.symm b)))
lemma Zss {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F))
    {phaseBound weightBound mapBound:ℝ}
    (hphaseBound:0 < phaseBound) (hweightBound:0 < weightBound)
    (hmapBound:0 < mapBound)
    {m:ℕ} (e:Fin m ≃ (d.B.centers × Fin 3)):
    ∃ (mapTol delta:ℝ) (W:ℕ→ ℝ),
      0 < mapTol∧mapTol≤ mapBound∧0 < delta∧
      (∀ i,delta≤ d.radius i/2)∧(∀ j,0≤ W j)∧
      ∀ N:ℕ,0 < N→
      ∃ q:zje d.B (Fin (N*m)),
        (∀ a,(q.curves a).index=(e a.modNat).1)∧
        (∀ a,q.outerRadius a=d.radius (e a.modNat).1)∧
        (∀ a,q.chartRadius a=d.radius (e a.modNat).1)∧
        (∀ a,q.convexPart a=d.L (e a.modNat).1)∧
        (∀ a,‖q.linearPart a‖ ≤ ‖(d.P (e a.modNat).1).ξ‖+1)∧
        (∀ a,‖q.linearPart a-(d.P (e a.modNat).1).ξ (e a.modNat).2‖ < phaseBound)∧
        (∀ k b j,d.B.WB 1 j (W j) (d.znQ e q k b))∧
        (∀ k b p,|d.znQ e q k b p-d.B.weight b.1 p| < weightBound)∧
        ∀ G:M→ Space,ContMDiff pM sM ∞ G→
          A.WB 1 1 mapTol (G-F)→
        ∃ (f:Fin N→ zfh (Fin m) (g.inner-zaA (r • G)))
          (D:zfD d.B (Fin (N*m))),
          (∀ k a,(f k).amplitude a=d.B.zhs d.basis
            (d.znQ e q k) (d.ziS (d.zp2 e q k))
            (g.inner-zaA (r • G)) (e a))∧
          (∀ k a,(f k).phase a=d.ziS (d.zp2 e q k) (e a))∧
          D.curves=q.curves∧D.radius=q.radius∧D.outerRadius=q.outerRadius∧
          D.chartRadius=q.chartRadius∧D.linearPart=q.linearPart∧D.convexPart=q.convexPart∧
          (∀ a p,D.amplitude a p=(f a.divNat).znP N a.modNat p)∧
          (∀ a,D.phase a=(f a.divNat).phase a.modNat)∧
          D.zx6=g.inner-zaA (r • G):=by
  classical
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hcorrect⟩:=d.Zsu hF r href
  obtain ⟨delta,W,hdelta,hdeltaR,hW,hweights⟩:=d.B.ZBd
    (fun b:d.B.centers × Fin 3=>b.1) (fun b=>d.radius b.1)
    (fun b=>d.weight_nonneg b.1) (fun b=>d.radius_pos b.1) (fun b=>d.region b.1)
    (fun b=>d.weight_positive b.1) (lt_min hwt hweightBound)
  refine ⟨min mt mapBound,delta,W,lt_min hmt hmapBound,min_le_right _ _,hdelta,
    (fun i=>hdeltaR (i,0)),hW,?_⟩
  intro N hN
  let ind:=fun a:Fin (N*m)=>(e a.modNat).1
  let cmp:=fun a:Fin (N*m)=>(e a.modNat).2
  let lo:=fun a:Fin (N*m)=>d.radius (ind a)-delta
  let hi:=fun a:Fin (N*m)=>d.radius (ind a)-delta/2
  have hlo (a:Fin (N*m)):0 < lo a:=by
    have hh:=hdeltaR (ind a,cmp a)
    have hp:=d.radius_pos (ind a)
    dsimp only [lo]
    linarith
  have hmid (a:Fin (N*m)):lo a < hi a:=by dsimp only [lo,hi]; linarith
  have hhi (a:Fin (N*m)):hi a < d.radius (ind a):=by dsimp only [hi]; linarith
  obtain ⟨q,hr,hindex,houter,hchart,hL,hell,hball⟩:=
    d.Zx6 ind cmp lo hi hlo hmid hhi (lt_min hpt hphaseBound)
  let copy:=fun (k:Fin N) (b:d.B.centers × Fin 3)=>finProdFinEquiv (k,e.symm b)
  have hcopy (k:Fin N) (b:d.B.centers × Fin 3):
      (copy k b).divNat=k∧e (copy k b).modNat=b:=by
    have hh:=Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,e.symm b))
    exact ⟨hh.1,by rw [hh.2,e.apply_symm_apply]⟩
  have hcopy' (a:Fin (N*m)):copy a.divNat (e a.modNat)=a:=by
    simp only [copy,e.symm_apply_apply]
    exact finProdFinEquiv.apply_symm_apply a
  let rr:=fun (k:Fin N) (b:d.B.centers × Fin 3)=>q.radius (copy k b)
  let ell:=d.zp2 e q
  let psi:=d.znQ e q
  have hrr (k:Fin N) (b:d.B.centers × Fin 3):
      d.radius b.1-delta < rr k b∧rr k b < d.radius b.1-delta/2:=by
    have hh:=hr (copy k b)
    simpa only [lo,hi,ind,(hcopy k b).2,rr] using hh
  have hpsi (k:Fin N):=hweights (rr k) (hrr k)
  have hrsmall (k:Fin N) (b:d.B.centers × Fin 3):(rr k b)^2 < (d.radius b.1)^2:=by
    have hh:=hrr k b
    have hp:=(hpsi k).1 b
    have hR:=d.radius_pos b.1
    nlinarith
  have hnorm (a:Fin (N*m)):‖q.linearPart a‖ ≤ ‖(d.P (ind a)).ξ‖+1:=
    (d.parameters (ind a) (cmp a) (q.linearPart a) (hball a)).2
  refine ⟨q,hindex,houter,hchart,hL,hnorm,
    (fun a=>(hell a).trans_le (min_le_right _ _)),
    (fun k=>(hpsi k).2.2.2.2.2),
    (fun k b p=>((hpsi k).2.2.2.2.1 b p).trans_le (min_le_right _ _)),?_⟩
  intro G hG hGF
  have hnon (k:Fin N) (b:d.B.centers × Fin 3) (p:M):0≤ psi k b p:=
    (zOR (b.1:M) (d.B.weight b.1)
      (d.weight_nonneg b.1) (hrsmall k b).le p).1
  have hsupp (k:Fin N) (b:d.B.centers × Fin 3):
      tsupport (psi k b) ⊆ tsupport (d.B.weight b.1):=by
    apply closure_mono
    intro p hp
    change psi k b p≠ 0 at hp
    change d.B.weight b.1 p≠ 0
    intro hz
    exact hp (by simp only [psi,znQ,zd5,hz,zero_mul])
  have hell' (k:Fin N) (i:d.B.centers) (j:Fin 3):
      ‖ell k i j-(d.P i).ξ j‖ < pt:=by
    have hh:=(hell (copy k (i,j))).trans_le (min_le_left _ _)
    simpa only [ind,cmp,(hcopy k (i,j)).2,ell,zp2] using hh
  choose fc hphase hamp hnonamp hposamp hsamp using fun k:Fin N=>
    hcorrect (ell k) (psi k) (hell' k) (hpsi k).2.1 (hnon k) (hsupp k)
      (fun b p=>((hpsi k).2.2.2.2.1 b p).trans_le (min_le_left _ _)) G hG
      (fun i=>(hGF i).mono_const (min_le_left _ _))
  let f:=fun k=>(fc k).reindex e
  have hphase' (a:Fin (N*m)):(f a.divNat).phase a.modNat=q.zzm a:=by
    change (fc a.divNat).phase (e a.modNat)=_
    rw [hphase a.divNat]
    change d.B.zdQ (e a.modNat).1
      (ell a.divNat (e a.modNat).1 (e a.modNat).2) (d.L (e a.modNat).1)=_
    rw [show ell a.divNat (e a.modNat).1 (e a.modNat).2=q.linearPart a from by
      change q.linearPart (copy a.divNat (e a.modNat))=q.linearPart a
      rw [hcopy' a]]
    simp only [zje.zzm,hindex a,hL a,ind]
  have hpositive (a:Fin (N*m)) (p:M):
      0 < (f a.divNat).amplitude a.modNat p↔
        p∈ zcf ((q.curves a).index:M) (q.radius a):=by
    change 0 < (fc a.divNat).amplitude (e a.modNat) p↔_
    rw [hposamp a.divNat (e a.modNat) p]
    have hh:=(hpsi a.divNat).2.2.1 (e a.modNat) p
    change 0 < psi a.divNat (e a.modNat) p↔_ at hh
    simpa only [rr,hcopy' a,hindex a,ind] using hh
  obtain ⟨D,hD⟩:=q.ZYb f hN
    (fun k a p=>hnonamp k (e a) p) hpositive hphase' d.outer
  refine ⟨f,D,?_,?_,hD⟩
  · intro k a
    change (fc k).amplitude (e a)=_
    exact congrFun (hamp k) (e a)
  · intro k a
    change (fc k).phase (e a)=_
    exact congrFun (hphase k) (e a)
end zdA
end SR.FS
end
section
namespace SR.SphericalStart
open Set Manifold
open scoped ContDiff Topology InnerProductSpace
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
public abbrev Hyperplane (v:Space):=(ℝ ∙ v)ᗮ
public def lift (v:Space) (w:Hyperplane v):Space:=stereoInvFunAux v w
lemma zZu (v:Space):ContDiff ℝ ∞ (lift v):=
  contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff
lemma zZt {v:Space} (hv:‖v‖ =1) (w:Hyperplane v):
    ‖lift v w‖ =1:=by
  exact mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.property)
lemma ZC6 {v:Space} (hv:‖v‖ =1) (w:Hyperplane v):
    inner ℝ v (lift v w) < 1:=by
  apply (inner_lt_one_iff_real_of_norm_eq_one hv (zZt hv w)).mpr
  exact (Subtype.coe_ne_coe.mpr (stereoInvFun_ne_north_pole hv w)).symm
lemma ZC5 {v:Space} (hv:‖v‖ =1) (w:Hyperplane v):
    Function.Injective (fderiv ℝ (lift v) w):=by
  let U:Set Space:={x | inner ℝ v x≠ 1}
  have hU:IsOpen U:=isOpen_ne_fun (innerSL ℝ v).continuous continuous_const
  have hw:lift v w∈ U:=ne_of_lt (ZC6 hv w)
  have hd:DifferentiableAt ℝ (stereoToFun v) (lift v w):=by
    exact ((contDiffOn_stereoToFun (v:=v) (n:=(1:ℕ∞ω))).contDiffAt
      (hU.mem_nhds hw)).differentiableAt (by simp)
  have hl:=(zZu v).differentiable (by simp) w
  have he:stereoToFun v ∘ lift v=id:=by
    funext z
    exact stereo_right_inv hv z
  have hchain:(fderiv ℝ (stereoToFun v) (lift v w)).comp
      (fderiv ℝ (lift v) w)=ContinuousLinearMap.id ℝ (Hyperplane v):=by
    rw [← fderiv_comp w hd hl,he,fderiv_id]
  intro a b hab
  have hab':=congrArg (fderiv ℝ (stereoToFun v) (lift v w)) hab
  change ((fderiv ℝ (stereoToFun v) (lift v w)).comp
    (fderiv ℝ (lift v) w)) a=((fderiv ℝ (stereoToFun v) (lift v w)).comp
    (fderiv ℝ (lift v) w)) b at hab'
  simpa only [hchain,ContinuousLinearMap.id_apply] using hab'
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M]
omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M] in
lemma ZSt {v:Space} (hv:‖v‖ =1)
    {F:M→ Hyperplane v}
    (hF:ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Hyperplane v) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Hyperplane v) F p)):
    ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) ∞ (lift v ∘ F)∧
      (∀ p,‖lift v (F p)‖ =1)∧
      ∀ p,Function.Injective
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) (lift v ∘ F) p):=by
  have hl:=(zZu v).contMDiff
  refine ⟨hl.comp hF,fun p=>zZt hv (F p),?_⟩
  intro p
  rw [mfderiv_comp p (hl.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv]
  exact (ZC5 hv (F p)).comp (hI p)
public def ZUS {v:Space} (hv:v≠ 0):
    zgD ≃ₗᵢ[ℝ] Hyperplane v:=by
  letI:Fact (Module.finrank ℝ Space=3 + 1):=⟨by simp [Space]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton 3 hv).repr.symm
omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M] in
lemma spherical_immersion_of_three_space_immersion {v:Space} (hv:‖v‖ =1)
    {F:M→ zgD}
    (hF:ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,zgD) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,zgD) F p)):
    ∃ G:M→ Space,
      ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) ∞ G∧
      (∀ p,‖G p‖ =1)∧
      ∀ p,Function.Injective
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) G p):=by
  have hv0:v≠ 0:=by
    intro he
    rw [he,norm_zero] at hv
    norm_num at hv
  let e:=ZUS hv0
  have he:ContDiff ℝ ∞ e:=e.toContinuousLinearEquiv.contDiff
  have hi: ∀ p,Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Hyperplane v) (e ∘ F) p):=by
    intro p
    rw [mfderiv_comp p (he.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv]
    let D:EuclideanSpace ℝ (Fin 2)→L[ℝ] zgD:=
      mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,zgD) F p
    change Function.Injective ((fderiv ℝ e (F p)).comp D)
    have hde:fderiv ℝ e (F p)=e.toContinuousLinearEquiv.toContinuousLinearMap:=
      e.toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [hde]
    exact e.injective.comp (hI p)
  exact ⟨lift v ∘ (e ∘ F),
    ZSt hv (he.contMDiff.comp hF) hi⟩
end SR.SphericalStart
end
section
open Set Filter Manifold
open scoped ContDiff Topology Matrix
namespace SR.FS
open SM RM
private lemma zYT (X Y:RVec 4):
    inner ℝ (sC.symm X) (sC.symm Y)=X ⬝ᵥ Y:=by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (zeQ (sC.symm X) (sC.symm Y)).symm
private lemma zWG {F G:RField 4} {x:Base}
    (hF:DifferentiableAt ℝ F x) (hG:DifferentiableAt ℝ G x) (v:Base):
    fderiv ℝ (fun y=>F y ⬝ᵥ G y) x v=
      F x ⬝ᵥ (fderiv ℝ G x v)+(fderiv ℝ F x v) ⬝ᵥ G x:=by
  have hF':=sC.symm.hasFDerivAt.comp x hF.hasFDerivAt
  have hG':=sC.symm.hasFDerivAt.comp x hG.hasFDerivAt
  have hd:=fderiv_inner_apply ℝ hF'.differentiableAt hG'.differentiableAt v
  have he:(fun y=>inner ℝ (sC.symm (F y)) (sC.symm (G y)))=
      (fun y=>F y ⬝ᵥ G y):=funext fun y=>zYT (F y) (G y)
  simp only [Function.comp_apply] at hd
  rw [he,hF'.fderiv,hG'.fderiv] at hd
  change fderiv ℝ (fun y=>F y ⬝ᵥ G y) x v=
    inner ℝ (sC.symm (F x)) (sC.symm (fderiv ℝ G x v))+
      inner ℝ (sC.symm (fderiv ℝ F x v)) (sC.symm (G x)) at hd
  simpa only [zYT] using hd
private lemma zO5 {F:RField 4} {x:Base}
    (hF:DifferentiableAt ℝ F x) (hunit: ∀ y,F y ⬝ᵥ F y=1) (v:Base):
    F x ⬝ᵥ zaa v F x=0:=by
  have he:(fun y=>F y ⬝ᵥ F y)=(fun _=>(1:ℝ)):=funext hunit
  have hd:=congrArg (fun L:Base→L[ℝ] ℝ=>L v)
    (congrArg (fun f:Base→ ℝ=>fderiv ℝ f x) he)
  rw [zWG hF hF] at hd
  simp only [fderiv_const_apply,zero_apply] at hd
  rw [dotProduct_comm (fderiv ℝ F x v) (F x)] at hd
  change F x ⬝ᵥ fderiv ℝ F x v=0
  linarith
private lemma ZSm {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U)
    (hunit: ∀ y,F y ⬝ᵥ F y=1) {x:Base} (hx:x∈ U) (v w:Base):
    F x ⬝ᵥ zaa v (zaa w F) x=
      -(zaa v F x ⬝ᵥ zaa w F x):=by
  have hFx:=(hF x hx).contDiffAt (hU.mem_nhds hx)
  have he:(fun y=>F y ⬝ᵥ zaa w F y)=ᶠ[𝓝 x] (fun _=>(0:ℝ)):=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact zO5
      (((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) hunit w
  have hd:=congrArg (fun L:Base→L[ℝ] ℝ=>L v) he.fderiv_eq
  rw [zWG (hFx.differentiableAt (by simp))
    ((zeg hFx w).differentiableAt (by simp))] at hd
  simp only [fderiv_const_apply,zero_apply] at hd
  change F x ⬝ᵥ fderiv ℝ (zaa w F) x v=
    -(fderiv ℝ F x v ⬝ᵥ zaa w F x)
  change F x ⬝ᵥ fderiv ℝ (zaa w F) x v+
    fderiv ℝ F x v ⬝ᵥ zaa w F x=0 at hd
  linarith
lemma ZSl {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U)
    (hunit: ∀ y,F y ⬝ᵥ F y=1) {x:Base} (hx:x∈ U) (v w:Base):
    zaf F v w x ⬝ᵥ (-F x)=
      zaa v F x ⬝ᵥ zaa w F x:=by
  have hFx:=((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hX:zaa dx F x ⬝ᵥ (-F x)=0:=by
    rw [dotProduct_neg,dotProduct_comm,zO5 hFx hunit,neg_zero]
  have hY:zaa dy F x ⬝ᵥ (-F x)=0:=by
    rw [dotProduct_neg,dotProduct_comm,zO5 hFx hunit,neg_zero]
  unfold zaf zaQ
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,hX,hY,mul_zero,sub_zero]
  rw [dotProduct_neg,dotProduct_comm,ZSm hU hF hunit hx,neg_neg]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZSs {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hunit: ∀ p,‖G p‖ =1)
    (hI: ∀ p,Function.Injective (mfderiv pM sM G p)) (p:M):
    ∃ v w:Base,zaf (zaG G p) v w (zbd p)≠ 0:=by
  have hcoords: ∀ x,zaG G p x ⬝ᵥ zaG G p x=1:=by
    intro x
    dsimp only [zaG,Function.comp_apply]
    rw [zeQ,real_inner_self_eq_norm_sq,hunit]
    norm_num
  have hdir:zaa dx (zaG G p) (zbd p)≠ 0:=by
    intro hz
    change fderiv ℝ (zaG G p) (zbd p) dx=0 at hz
    have hi:=zJO hG p (hI p)
    have he:dx=(0:Base):=hi (by simpa only [map_zero] using hz)
    simp [dx] at he
  have hnorm:0 < zaa dx (zaG G p) (zbd p) ⬝ᵥ
      zaa dx (zaG G p) (zbd p):=by
    have hn:0≤ zaa dx (zaG G p) (zbd p) ⬝ᵥ
        zaa dx (zaG G p) (zbd p):=
      Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    exact hn.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hdir)
  refine ⟨dx,dx,?_⟩
  intro hz
  have hh:=ZSl (zhJ p)
    (zpX hG p) hcoords (zzb p) dx dx
  rw [hz,zero_dotProduct] at hh
  linarith
variable [T2Space M] [CompactSpace M]
lemma ZE5
    (g:SmoothMetric M) {F:M→ SphericalStart.zgD}
    (hF:ContMDiff pM 𝓘(ℝ,SphericalStart.zgD) ∞ F)
    (hI: ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,SphericalStart.zgD) F p)):
    ∃ G:M→ Space,ContMDiff pM sM ∞ G∧
      (∀ p,‖G p‖ =1)∧
      (∀ p,Function.Injective (mfderiv pM sM G p))∧
      Nonempty (zaI g G):=by
  let v:Space:=EuclideanSpace.single 0 1
  have hv:‖v‖ =1:=by simp [v]
  obtain ⟨G,hG,hu,hi⟩:=SphericalStart.spherical_immersion_of_three_space_immersion hv hF hI
  exact ⟨G,hG,hu,hi,zaI.nonempty g hG hi
    (ZSs hG hu hi)⟩
end SR.FS
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.RM
open SM NF VF
lemma zJq {F:RField 4} {R:ℝ} {x:Base}
    (hF:DifferentiableAt ℝ F x) (hR: ∀ y,F y ⬝ᵥ F y=R) (v:Base):
    F x ⬝ᵥ zaa v F x=0:=by
  have he:(fun y=>F y ⬝ᵥ F y)=fun _=>R:=funext hR
  have hd:zaa v (fun y=>F y ⬝ᵥ F y) x=0:=by
    rw [he]
    simp [zaa]
  rw [zBm hF hF,dotProduct_comm (zaa v F x) (F x)] at hd
  linarith
lemma ZqA {F:RField 4} {U:Set Base} {R:ℝ}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hR: ∀ y,F y ⬝ᵥ F y=R)
    {x:Base} (hx:x∈ U) (v w:Base):
    F x ⬝ᵥ zaa v (zaa w F) x=
      -(zaa v F x ⬝ᵥ zaa w F x):=by
  have hFx:=(hF x hx).contDiffAt (hU.mem_nhds hx)
  have he:(fun y=>F y ⬝ᵥ zaa w F y)=ᶠ[𝓝 x] (fun _=>(0:ℝ)):=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact zJq
      (((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) hR w
  have hd:zaa v (fun y=>F y ⬝ᵥ zaa w F y) x=0:=by
    change fderiv ℝ _ x v=0
    rw [he.fderiv_eq]
    simp
  rw [zBm (hFx.differentiableAt (by simp))
    ((zeg hFx w).differentiableAt (by simp))] at hd
  linarith
lemma ZqB {F:RField 4} {U:Set Base} {R:ℝ}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hR: ∀ y,F y ⬝ᵥ F y=R)
    {x:Base} (hx:x∈ U) (v w:Base):
    zaf F v w x ⬝ᵥ (-F x)=zaa v F x ⬝ᵥ zaa w F x:=by
  have hFx:=((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hX:zaa dx F x ⬝ᵥ (-F x)=0:=by
    rw [dotProduct_neg,dotProduct_comm,zJq hFx hR,neg_zero]
  have hY:zaa dy F x ⬝ᵥ (-F x)=0:=by
    rw [dotProduct_neg,dotProduct_comm,zJq hFx hR,neg_zero]
  unfold zaf zaQ
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,hX,hY,mul_zero,sub_zero]
  rw [dotProduct_neg,dotProduct_comm,ZqA hU hF hR hx,neg_neg]
lemma ZKT {X n:Vec} (hp:0 < X ⬝ᵥ n):
    X≠ 0∧normalize X≠ -n:=by
  have hn:X≠ 0:=by
    intro hz
    rw [hz,zero_dotProduct] at hp
    exact lt_irrefl _ hp
  refine ⟨hn,?_⟩
  intro he
  have hs:=zKA hn
  rw [he,dotProduct_neg] at hs
  linarith [Real.sqrt_nonneg (X ⬝ᵥ X)]
lemma zTE {F:RField 4} {U:Set Base} {R r:ℝ}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hR: ∀ y,F y ⬝ᵥ F y=R)
    (hr:0 < r) {x:Base} (hx:x∈ U)
    (hI:Function.Injective (fderiv ℝ F x)) {v:Base} (hv:v≠ 0):
    0 < zaf F v v x ⬝ᵥ (r⁻¹ • (-F x))∧
    zaf F v v x≠ 0∧
    normalize (zaf F v v x)≠ -(r⁻¹ • (-F x)):=by
  have hd:zaa v F x≠ 0:=by
    intro hz
    exact hv (hI (by simpa only [zaa,map_zero] using hz))
  have hp:0 < zaf F v v x ⬝ᵥ (r⁻¹ • (-F x)):=by
    rw [dotProduct_smul,ZqB hU hF hR hx]
    exact mul_pos (inv_pos.mpr hr) (zhu hd)
  exact ⟨hp,ZKT hp⟩
end SR.RM
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM VF NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma zO7 {G:M→ Space} {r:ℝ} (hr:0 < r)
    (hunit: ∀ p,‖G p‖ =1) {g:SmoothMetric M}
    (hF:IsSmoothIsometricImmersion M g (r • G))
    {p:M} (hp:p∈ c.carrier):
    0 < c.second (r • G) p ⬝ᵥ sC (-G p)∧
      c.second (r • G) p≠ 0∧
      sC (-G p)≠ -normalize (c.second (r • G) p):=by
  let H:=zqZ (c.index:M) c.phase (r • G)
  let x:=c.coordinate p
  have hps:p∈ (zas (c.index:M) c.phase).source:=c.source hp
  have hx:x∈ (zas (c.index:M) c.phase).target:=
    (zas (c.index:M) c.phase).map_source hps
  have hback:(zas (c.index:M) c.phase).symm x=p:=
    (zas (c.index:M) c.phase).left_inv hps
  have hg:=B.zxh c.index c.phase (r • G) hx
    (by rw [hback]; exact c.active p hp)
  have hHs:ContDiffOn ℝ ∞ H (zas (c.index:M) c.phase).target:=by
    apply ContMDiffOn.contDiffOn
    exact sC.contDiff.contMDiff.comp_contMDiffOn
      (hF.1.comp_contMDiffOn (zBJ (c.index:M) c.phase c.inverse_smooth))
  have hR: ∀ y,H y ⬝ᵥ H y=r^2:=by
    intro y
    simp only [H,zqZ,Function.comp_apply,Pi.smul_apply,zeQ]
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  have hD:gramDet (zaa dx H x) (zaa dy H x)≠ 0:=by
    change gramDet (fderiv ℝ H x dx) (fderiv ℝ H x dy)≠ 0
    rw [← hg.fderiv_eq]
    exact B.zAP c.index c.phase c.smooth c.inverse_smooth hF (c.source hp) (c.active p hp)
  have hh:=zTE (zas (c.index:M) c.phase).open_target
    hHs hR hr hx (zmP _ hD) (show (dy:SM.Base)≠ 0 by simp [dy])
  have hrad:r⁻¹ • (-H x)=sC (-G p):=by
    change r⁻¹ • (-sC ((r • G) ((zas (c.index:M) c.phase).symm x)))=_
    rw [hback]
    simp only [Pi.smul_apply,map_smul,map_neg,smul_neg,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [hrad] at hh
  have hsec:c.second (r • G) p=zaf H dy dy x:=
    (c.zu5 (r • G) hp).trans (zjC hg dy dy).eq_of_nhds
  rw [hsec]
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hbad
  apply hh.2.2
  simp only [hbad,neg_neg]
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ztN:ℝ:=1 / ((Fintype.card A.centers:ℝ)+1)
public def zvr (i:A.centers):Set M:={p | A.ztN≤ (A.weight i p)^2}
public def ziH (i:A.centers):Set Base:=(chart (i:M)) '' A.zvr i
omit [CompactSpace M] in
lemma Zsi:0 < A.ztN:=by unfold ztN; positivity
omit [CompactSpace M] in
lemma zyf (i:A.centers) {p:M} (hp:p∈ A.zvr i):
    A.weight i p≠ 0:=by
  intro hz
  have h:=A.Zsi
  change A.ztN≤ (A.weight i p)^2 at hp
  rw [hz,zero_pow (by decide:2≠ 0)] at hp
  exact (not_lt_of_ge hp) h
omit [CompactSpace M] in
lemma zre (i:A.centers):A.zvr i ⊆ (chart (i:M)).source:=
  fun _ hp=>A.weight_support i (subset_tsupport _ (A.zyf i hp))
lemma ZXe (i:A.centers):IsCompact (A.zvr i):=
  (isClosed_le continuous_const ((A.weight_smooth i).continuous.pow 2)).isCompact
lemma zzg (i:A.centers):IsCompact (A.ziH i):=
  (A.ZXe i).image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (A.zre i))
omit [CompactSpace M] in
lemma zut (p:M): ∃ i:A.centers,p∈ A.zvr i:=by
  classical
  by_contra hn
  have hi (i:A.centers):(A.weight i p)^2≤ A.ztN:=
    le_of_lt (lt_of_not_ge (fun h=>hn ⟨i,h⟩))
  have hs:=Finset.sum_le_sum (s:=(Finset.univ:Finset A.centers)) (fun i _=>hi i)
  rw [A.partition p] at hs
  have hcount:(∑ _i:A.centers,A.ztN)=
      (Fintype.card A.centers:ℝ) / ((Fintype.card A.centers:ℝ)+1):=by
    simp [ztN,div_eq_mul_inv]
  rw [hcount] at hs
  have hlt:(Fintype.card A.centers:ℝ) / ((Fintype.card A.centers:ℝ)+1) < 1:=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact (not_lt_of_ge hs) hlt
omit [CompactSpace M] in
lemma zmE (i:A.centers):A.ziH i ⊆ (chart (i:M)).target:=by
  rintro _ ⟨p,hp,rfl⟩
  exact (chart (i:M)).map_source (A.zre i hp)
omit [CompactSpace M] in
lemma zrI (i:A.centers) {x:Base}
    (hx:x∈ A.ziH i):A.weight i ((chart (i:M)).symm x)≠ 0:=by
  obtain ⟨p,hp,rfl⟩:=hx
  rw [(chart (i:M)).left_inv (A.zre i hp)]
  exact A.zyf i hp
lemma zYo {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f)
    (hI: ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) f p)):
    ∃ ε:ℝ,0 < ε∧ ∀ g:M→ V,ContMDiff pM 𝓘(ℝ,V) 1 g→
      A.C1Bound ε (g-f)→ ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) g p):=by
  classical
  let w:A.centers→ Base→ ℝ:=fun i=>ziO (i:M) (A.weight i)
  let l:A.centers→ (M→ V)→ Base→ V:=fun i h=>localize (i:M) (A.weight i) h
  have hw (i:A.centers):ContDiff ℝ 1 (w i):=
    (zwT (i:M) (A.weight_smooth i) (A.weight_support i)).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
  have hl (i:A.centers):ContDiff ℝ 1 (l i f):=
    zEQ (i:M) (A.weight_smooth i) (A.weight_support i) hf
  have hdata (i:A.centers): ∃ r D:ℝ,0 < r∧0 < D∧
      (∀ x∈ A.ziH i,‖w i x‖+‖fderiv ℝ (w i) x‖ ≤ D)∧
      ∀ x∈ A.ziH i,∀ H:Base→L[ℝ] V,
        ‖H-zgU (w i) (l i f) x‖ < r→ Function.Injective H:=by
    obtain ⟨r,hr,hrb⟩:=zSP
      ((A.zzg i).image (Zre (hw i) (hl i)))
      (by
        rintro _ ⟨x,hx,rfl⟩
        exact (zsj hf (i:M) (A.weight_smooth i)
          (A.weight_support i) (A.zmE i hx)
          (A.zrI i hx)).mpr (hI _))
    obtain ⟨C,hC⟩:=(A.zzg i).exists_bound_of_continuousOn
      (((hw i).continuous.norm.add ((hw i).continuous_fderiv one_ne_zero).norm).continuousOn)
    refine ⟨r,1+|C|,hr,by positivity,?_,?_⟩
    · intro x hx
      exact (le_abs_self _).trans ((hC x hx).trans (by linarith [le_abs_self C]))
    · intro x hx H hH
      exact hrb _ (mem_image_of_mem _ hx) H hH
  choose r D hr hD hDb hrb using hdata
  have hev: ∀ᶠ ε in 𝓝 (0:ℝ),∀ i:A.centers,ε < r i / D i:=
    Filter.eventually_all.mpr (fun i=>gt_mem_nhds (div_pos (hr i) (hD i)))
  obtain ⟨η,hη,hηb⟩:=Metric.eventually_nhds_iff.mp hev
  let ε:=η/2
  have hε:0 < ε:=half_pos hη
  have hεi (i:A.centers):ε < r i / D i:=
    hηb (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hε] using half_lt_self hη) i
  refine ⟨ε,hε,?_⟩
  intro g hg hb p
  obtain ⟨i,hi⟩:=A.zut p
  let x:=chart (i:M) p
  have hx:x∈ A.ziH i:=mem_image_of_mem _ hi
  have hgl:ContDiff ℝ 1 (l i g):=
    zEQ (i:M) (A.weight_smooth i) (A.weight_support i) hg
  have hclose:‖zgU (w i) (l i g) x-zgU (w i) (l i f) x‖ < r i:=by
    have he:zgU (w i) (localize (i:M) (A.weight i) (g-f)) x=
        zgU (w i) (l i g) x-zgU (w i) (l i f) x:=by
      have hlsub:localize (i:M) (A.weight i) (g-f)=l i g-l i f:=by
        funext y
        by_cases hy:y∈ (chart (i:M)).target
        · simp only [l,localize,indicator_of_mem hy,Pi.sub_apply,smul_sub]
        · simp only [l,localize,indicator_of_notMem hy,Pi.sub_apply,sub_self]
      rw [hlsub]
      exact ZXm ((hl i).differentiable one_ne_zero x)
        (hgl.differentiable one_ne_zero x)
    rw [← he]
    calc
      _≤ (‖w i x‖+‖fderiv ℝ (w i) x‖)*ε:=ZFZ (hb i x).1 (hb i x).2
      _≤ D i*ε:=mul_le_mul_of_nonneg_right (hDb i x hx) hε.le
      _ < r i:=by simpa only [mul_comm] using (lt_div_iff₀ (hD i)).mp (hεi i)
  have hgi:=(zsj hg (i:M) (A.weight_smooth i)
    (A.weight_support i) (A.zmE i hx)
    (A.zrI i hx)).mp (hrb i x hx _ hclose)
  change Function.Injective (mfderiv pM 𝓘(ℝ,V) g
    ((chart (i:M)).symm (chart (i:M) p))) at hgi
  rw [(chart (i:M)).left_inv (A.zre i hi)] at hgi
  exact hgi
variable [CompleteSpace V]
include A in
lemma ZRQ {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f)
    (hI: ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) f p)):
    ∃ g:M→ V,ContMDiff pM 𝓘(ℝ,V) ∞ g∧
      ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) g p):=by
  obtain ⟨ε,hε,hstable⟩:=zYo A hf hI
  obtain ⟨η,hη,happrox⟩:=A.zO0 hf hε
  obtain ⟨hs,hb⟩:=happrox (η/2) (half_pos hη) (half_lt_self hη)
  exact ⟨A.smooth 1 (η/2) f,hs,hstable _ (hs.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hb⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Metric
namespace SR.FS
open JP
lemma Zo1 {K:Set (Base→L[ℝ] Space)}
    (hK:IsCompact K) (hI: ∀ L∈ K,Function.Injective L):
    ∃ c:ℝ,0 < c∧ ∀ L∈ K,∀ H:Base→L[ℝ] Space,‖H-L‖ ≤ c→
      ∀ v:Base,c*‖v‖ ≤ ‖H v‖ :=by
  let S:Set ((Base→L[ℝ] Space) × Base):=K ×ˢ sphere 0 1
  have hS:IsCompact S:=hK.prod (isCompact_sphere 0 1)
  have hf:Continuous (fun z:(Base→L[ℝ] Space) × Base=>‖z.1 z.2‖):=by fun_prop
  have hp: ∀ z∈ S,0 < ‖z.1 z.2‖ :=by
    rintro ⟨L,v⟩ ⟨hL,hv⟩
    apply norm_pos_iff.mpr
    intro hz
    have hv0:v=0:=hI L hL (hz.trans L.map_zero.symm)
    have hnorm:‖v‖ =1:=by simpa only [mem_sphere,dist_zero_right] using hv
    rw [hv0,norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨μ,hμ,hbound⟩:=hS.exists_forall_le' hf.continuousOn hp
  have hbase (L:Base→L[ℝ] Space) (hL:L∈ K) (v:Base):μ*‖v‖ ≤ ‖L v‖ :=by
    by_cases hv:v=0
    · simp [hv]
    have hn:0 < ‖v‖ :=norm_pos_iff.mpr hv
    let u:=‖v‖⁻¹ • v
    have hu:‖u‖ =1:=by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      exact inv_mul_cancel₀ hn.ne'
    have hh:=hbound (L,u) ⟨hL,by simpa only [mem_sphere,dist_zero_right] using hu⟩
    change μ≤ ‖L u‖ at hh
    rw [show L u=‖v‖⁻¹ • L v from L.map_smul _ _] at hh
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] at hh
    exact (le_div_iff₀ hn).mp (by simpa only [div_eq_inv_mul] using hh)
  refine ⟨μ/2,half_pos hμ,?_⟩
  intro L hL H hHL v
  have hd:‖(L-H) v‖ ≤ (μ/2)*‖v‖ :=by
    exact ((L-H).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_sub_rev] using hHL) (norm_nonneg v))
  have he:L v=H v+(L-H) v:=by simp
  have ht:‖L v‖ ≤ ‖H v‖+‖(L-H) v‖ :=by rw [he]; exact norm_add_le _ _
  have hb:=hbase L hL v
  nlinarith
lemma Xqx (L:Base→L[ℝ] Space)
    (B:Base→L[ℝ] Base→L[ℝ] ℝ) {a b:ℝ} (ha:0 < a) (hb:0≤ b)
    (hL: ∀ v,a*‖v‖ ≤ ‖L v‖) (hB:‖B‖ ≤ b) (v:Base):
    a^2/(b+1) * B v v≤ ‖L v‖^2:=by
  have hBv:B v v≤ b*‖v‖^2:=by
    calc
      B v v≤ ‖B v v‖ :=le_abs_self _
      _≤ ‖B‖*‖v‖*‖v‖ :=B.le_opNorm₂ v v
      _≤ b*‖v‖^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg ‖v‖)]
  have hLv:a^2*‖v‖^2≤ ‖L v‖^2:=by
    have hh:=hL v
    nlinarith [norm_nonneg (L v),mul_nonneg ha.le (norm_nonneg v)]
  have hdiv:0≤ a^2/(b+1):=div_nonneg (sq_nonneg a) (by positivity)
  calc
    a^2/(b+1) * B v v≤ a^2/(b+1)*(b*‖v‖^2):=
      mul_le_mul_of_nonneg_left hBv hdiv
    _=(a^2*(b*‖v‖^2))/(b+1):=by ring
    _≤ a^2*‖v‖^2:=by
      apply (div_le_iff₀ (by positivity:0 < b+1)).2
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖v‖)]
    _≤ ‖L v‖^2:=hLv
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVN {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ δ c:ℝ,0 < δ∧0 < c∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 δ (G-F)→
      ∀ i:A.centers,∀ x∈ A.ziH i,∀ v:Base,
        c*‖v‖ ≤ ‖fderiv ℝ (A.zay i G) x v‖ :=by
  classical
  have hcore (i:A.centers):A.ziH i ⊆ (A.zan i:Set Base):=by
    rintro x ⟨p,hp,rfl⟩
    exact ⟨p,subset_tsupport _ (A.zyf i hp),rfl⟩
  have hdata (i:A.centers): ∃ c:ℝ,0 < c∧
      ∀ x∈ A.ziH i,∀ H:Base→L[ℝ] Space,
        ‖H-fderiv ℝ (A.zay i F) x‖ ≤ c→ ∀ v,c*‖v‖ ≤ ‖H v‖ :=by
    have hcont:=((A.zcx i hF).fderiv_right (m:= ∞) (by simp)).continuous
    obtain ⟨c,hc,hbound⟩:=Zo1
      ((A.zzg i).image hcont) (by
        rintro _ ⟨x,hx,rfl⟩
        rw [A.zHE i hF (hcore i hx),
          zEc (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M) (A.zmE i hx)]
        exact (hImm _).comp ((zjK (i:M)).symm.mfderiv_injective
          (A.zmE i hx)))
    exact ⟨c,hc,fun x hx=>hbound _ (mem_image_of_mem _ hx)⟩
  choose c hc hb using hdata
  choose R hR hr using fun i:A.centers=>A.zrb (V:=Space) i 1
  obtain ⟨δ,hδ,_,hδi⟩:=zgo (fun i=>c i/(R i+1))
    (fun i=>div_pos (hc i) (by have:=hR i; positivity))
  obtain ⟨a,ha,_,hai⟩:=zgo c hc
  refine ⟨δ,a,hδ,ha,?_⟩
  intro G hG hclose i x hx v
  have hread:=hr i (G-F) 1 δ zero_lt_one le_rfl hδ.le (hG.sub hF) hclose
  have hd:=hread 1 le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hd
  have he:A.zay i (G-F)=A.zay i G-A.zay i F:=by
    funext y
    by_cases hy:y∈ (chart (i:M)).target <;>
      simp [zay,localize,hy,smul_sub]
  rw [he,fderiv_sub ((A.zcx i hG).differentiable (by simp) x)
    ((A.zcx i hF).differentiable (by simp) x)] at hd
  have hsize:R i*δ≤ c i:=by
    have hRi:=hR i
    have he:=(le_div_iff₀ (by positivity:0 < R i+1)).mp (hδi i)
    nlinarith
  exact (mul_le_mul_of_nonneg_right (hai i) (norm_nonneg v)).trans
    (hb i x hx _ (hd.trans hsize) v)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zUk (i:A.centers) {p:M}
    (hp:p∈ (chart (i:M)).source):
    mfderiv pM 𝓘(ℝ,SM.Base) (ccV (i:M)) p=
      pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (zbB (chart (i:M)) p):=by
  have he:(ccV (i:M):M→ SM.Base)=
      pI ∘ (chart (i:M)):=rfl
  have hleft:MDifferentiable 𝓘(ℝ,Base) 𝓘(ℝ,SM.Base) pI:=
    (pI.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)
  have hh:=mfderiv_comp p hleft.mdifferentiableAt
    ((zjK (i:M)).mdifferentiableAt hp)
  rw [mfderiv_eq_fderiv] at hh
  have hd:fderiv ℝ pI (chart (i:M) p)=
      pI.toContinuousLinearEquiv.toContinuousLinearMap:=
    pI.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hd] at hh
  rw [he]
  exact hh
lemma ZVF (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ δ c:ℝ,0 < δ∧0 < c∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 δ (G-F)→
      ∀ (p:M) (v:TangentSpace pM p),
        c*g.inner p v v≤ zcy G p v v:=by
  obtain ⟨δ,a,hδ,ha,hlower⟩:=A.ZVN hF hImm
  obtain ⟨T,B,_,_,_,hB,_,hbound,_⟩:=A.zAl g
  refine ⟨δ,a^2/(4*B+1),hδ,div_pos (sq_pos_of_pos ha) (by positivity),?_⟩
  intro G hG hclose p v
  obtain ⟨i,hi⟩:=A.zut p
  have hp:p∈ tsupport (A.weight i):=subset_tsupport _ (A.zyf i hi)
  let u:=zbB (chart (i:M)) p v
  have hmetric:g.inner p v v≤ (4*B)*‖u‖^2:=by
    have hcoord:p∈ (ccV (i:M)).source:=by
      simpa only [zcD,chart_source] using A.weight_support i hp
    rw [← zDr g (i:M) hcoord v v,
      ← A.zHi g i hp,A.zUk i (A.weight_support i hp)]
    change zae.evaluate _ (pI u) (pI u)≤ _
    calc
      _≤ ‖zae.evaluate _ (pI u) (pI u)‖ :=le_abs_self _
      _≤ 4*‖A.zaw i g.inner (pI (chart (i:M) p))‖*
          ‖pI u‖*‖pI u‖ :=zae.ZaM _ _ _
      _≤ (4*B)*‖u‖^2:=by
        rw [pI.norm_map]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hbound i (pI (chart (i:M) p))))
          (sq_nonneg ‖u‖)]
  have hL:=hlower G hG hclose i (chart (i:M) p) (mem_image_of_mem _ hi) u
  have he:fderiv ℝ (A.zay i G) (chart (i:M) p) u=
      zbB G p v:=by
    rw [A.zHD i hG hp]
    rfl
  rw [he] at hL
  have hsq:a^2*‖u‖^2≤ ‖zbB G p v‖^2:=by
    nlinarith [mul_nonneg ha.le (norm_nonneg u),norm_nonneg (zbB G p v)]
  have hc:0≤ a^2/(4*B+1):=by positivity
  have hcomp:a^2/(4*B+1)*g.inner p v v≤ a^2*‖u‖^2:=by
    calc
      _≤ a^2/(4*B+1)*((4*B)*‖u‖^2):=mul_le_mul_of_nonneg_left hmetric hc
      _=(a^2*((4*B)*‖u‖^2))/(4*B+1):=by ring
      _≤ a^2*‖u‖^2:=by
        apply (div_le_iff₀ (by positivity:0 < 4*B+1)).2
        nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖u‖)]
  exact hcomp.trans (by simpa only [zcy,real_inner_self_eq_norm_sq] using hsq)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zh8 (g:SmoothMetric M) {C:ℝ} (hC:0≤ C):
    ∃ D:ℝ,0≤ D∧ ∀ F:M→ Space,ContMDiff pM sM ∞ F→
      A.WB 1 1 C F→ ∀ (p:M) (v:TangentSpace pM p),
        zcy F p v v≤ D*g.inner p v v:=by
  classical
  obtain ⟨T,B,hT,hpos,hdet,_,hmem,_,_⟩:=A.zAl g
  obtain ⟨c,hc,hcoercive⟩:=zae.zS4 hT (by
    intro H hH
    exact (zvo H).mpr ⟨hpos H hH,hdet H hH⟩)
  choose R hR hread using fun i:A.centers=>A.zrb (V:=Space) i 1
  let R0:ℝ:= ∑ i:A.centers,R i
  have hR0:0≤ R0:=Finset.sum_nonneg (fun i _=>hR i)
  let D:=(R0*C)^2/c
  have hD:0≤ D:=div_nonneg (sq_nonneg _) hc.le
  refine ⟨D,hD,?_⟩
  intro F hF hb p v
  obtain ⟨i,hi⟩:=A.zut p
  have hp:p∈ tsupport (A.weight i):=subset_tsupport _ (A.zyf i hi)
  let u:=zbB (chart (i:M)) p v
  have hlower:c*‖u‖^2≤ g.inner p v v:=by
    have hm:=hcoercive (A.zaw i g.inner
      (pI (chart (i:M) p)))
      (hmem i _ ⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩) (pI u)
    have hs:p∈ (ccV (i:M)).source:=by
      simpa only [zcD,chart_source] using A.weight_support i hp
    rw [A.zHi g i hp] at hm
    have he:=zDr g (i:M) hs v v
    rw [A.zUk i (A.weight_support i hp)] at he
    change zae.evaluate _ (pI u) (pI u)=_ at he
    rw [he,pI.norm_map] at hm
    exact hm
  have hdr:=hread i F 1 C zero_lt_one le_rfl hC hF hb
  have hdn:=hdr 1 le_rfl (chart (i:M) p) (mem_univ _)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hdn
  have hRi:R i≤ R0:=Finset.single_le_sum (fun j _=>hR j) (Finset.mem_univ i)
  have hdiff:‖zbB F p v‖ ≤ (R0*C)*‖u‖ :=by
    rw [A.zHD i hF hp]
    change ‖fderiv ℝ (A.zay i F) (chart (i:M) p) u‖ ≤ _
    exact ((fderiv ℝ (A.zay i F) (chart (i:M) p)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hdn.trans (mul_le_mul_of_nonneg_right hRi hC)) (norm_nonneg u))
  have hsq:‖zbB F p v‖^2≤ (R0*C)^2*‖u‖^2:=by
    nlinarith [norm_nonneg (zbB F p v),mul_nonneg (mul_nonneg hR0 hC) (norm_nonneg u)]
  calc
    zcy F p v v=‖zbB F p v‖^2:=real_inner_self_eq_norm_sq _
    _≤ (R0*C)^2*‖u‖^2:=hsq
    _=D*(c*‖u‖^2):=by dsimp [D]; field_simp
    _≤ D*g.inner p v v:=mul_le_mul_of_nonneg_left hlower hD
lemma ZVT (g:SmoothMetric M) {C:ℝ} (hC:0≤ C):
    ∃ r:ℝ,0 < r∧ ∀ F:M→ Space,ContMDiff pM sM ∞ F→
      A.WB 1 1 C F→ ∀ (p:M) (v:TangentSpace pM p),
        zcy (r • F) p v v≤ (1/2:ℝ)*g.inner p v v:=by
  obtain ⟨D,hD,hbound⟩:=A.Zh8 g hC
  let r:=Real.sqrt (1/(2*(D+1)))
  have hr:0 < r:=Real.sqrt_pos.mpr (by positivity)
  have hr2:r^2=1/(2*(D+1)):=Real.sq_sqrt (by positivity)
  have hsmall:r^2*D≤ (1/2:ℝ):=by
    rw [hr2,div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by positivity:0 < 2*(D+1))).2
    nlinarith
  refine ⟨r,hr,?_⟩
  intro F hF hb p v
  have he:=congrArg (fun T: ∀ p:M,CT p=>T p v v)
    (zr9 hF r)
  change zcy (r • F) p v v=r^2*zcy F p v v at he
  rw [he]
  have hg:0≤ g.inner p v v:=by
    by_cases hv:v=0
    · simp [hv]
    · exact (g.pos p v hv).le
  exact (mul_le_mul_of_nonneg_left (hbound F hF hb p v) (sq_nonneg r)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hg)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZXj {f:M→ Space} {C:ℝ}
    (hb:A.WB 1 0 C f) (p:M):
    ‖f p‖ ≤ (Fintype.card A.centers:ℝ)*C:=by
  have hpiece (i:A.centers):‖(A.weight i p)^2 • f p‖ ≤ C:=by
    by_cases hp:p∈ (chart (i:M)).source
    · have hh:=(hb i).norm_le (mem_univ (chart (i:M) p))
      rw [zsh (i:M) (A.weight i) f hp] at hh
      exact hh
    · have hz:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hp (A.weight_support i h))
      have hC:0≤ C:=(norm_nonneg _).trans ((hb i).norm_le (mem_univ 0))
      simpa [hz] using hC
  have he:f p= ∑ i:A.centers,(A.weight i p)^2 • f p:=by
    rw [← Finset.sum_smul,A.partition,one_smul]
  rw [he]
  calc
    _≤ ∑ i:A.centers,‖(A.weight i p)^2 • f p‖ :=norm_sum_le _ _
    _≤ ∑ _i:A.centers,C:=Finset.sum_le_sum (fun i _=>hpiece i)
    _=(Fintype.card A.centers:ℝ)*C:=by simp
lemma ZXh {f:M→ Space} {C:ℝ}
    (hb:A.WB 1 1 C f):A.C1Bound C f:=by
  intro i x
  refine ⟨(hb i).norm_le (mem_univ x),?_⟩
  have hh:=hb i 1 le_rfl x (mem_univ x)
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using hh
variable [CompactSpace M]
lemma ZXF {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ ε:ℝ,0 < ε∧ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 ε (G-F)→
      ∀ p,Function.Injective (mfderiv pM sM G p):=by
  obtain ⟨ε,hε,hs⟩:=A.zYo (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hI
  exact ⟨ε,hε,fun G hG hb=>hs G (hG.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (A.ZXh hb)⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Metric
open scoped ContDiff
namespace SR.zcR
open WE
public abbrev zyv:=Space × (JP.Base→L[ℝ] Space)
public def ZPL (J:zyv):zyv:=
  (zho J.1,(fderiv ℝ zho J.1).comp J.2)
lemma ZPM:Continuous ZPL:=by
  exact (zpn.continuous.comp continuous_fst).prodMk
    (((zpn.fderiv_right (m:= ∞) (by simp)).continuous.comp
      continuous_fst).clm_comp continuous_snd)
lemma ZPO (C:ℝ) (_hC:0≤ C)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧δ≤ 1∧ ∀ (x y:Space) (L A:JP.Base→L[ℝ] Space),
      ‖x‖ ≤ C→ ‖L‖ ≤ C→ ‖y-x‖ ≤ δ→ ‖A-L‖ ≤ δ→
      ‖zho y-zho x‖ ≤ ε∧
        ‖(fderiv ℝ zho y).comp A-
          (fderiv ℝ zho x).comp L‖ ≤ ε:=by
  have hu:=(isCompact_closedBall (0:zyv) (C+1)).uniformContinuousOn_of_continuous
    ZPM.continuousOn
  obtain ⟨d,hd,hclose⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 (d/2),lt_min zero_lt_one (half_pos hd),min_le_left _ _,?_⟩
  intro x y L A hx hL hy hA
  let J:zyv:=(x,L)
  let H:zyv:=(y,A)
  have hJ:‖J‖ ≤ C:=max_le hx hL
  have hHJ:‖H-J‖ ≤ min 1 (d/2):=max_le hy hA
  have hH:‖H‖ ≤ C+1:=by
    calc
      ‖H‖ ≤ ‖H-J‖+‖J‖ :=norm_le_norm_sub_add H J
      _≤ C+1:=by linarith [min_le_left (1:ℝ) (d/2)]
  have hdist:dist H J < d:=by
    rw [dist_eq_norm]
    exact hHJ.trans_lt ((min_le_right (1:ℝ) (d/2)).trans_lt (half_lt_self hd))
  have hh:=hclose H (by simpa only [mem_closedBall,dist_zero_right] using hH)
    J (by simpa only [mem_closedBall,dist_zero_right] using hJ.trans (by linarith:C≤ C+1)) hdist
  rw [dist_eq_norm] at hh
  exact ⟨(norm_fst_le _).trans hh.le,(norm_snd_le _).trans hh.le⟩
lemma ZPN (f:JP.Base→ Space)
    (hf:ContDiff ℝ ∞ f) (C:ℝ) (hC:0≤ C)
    (hb:SR.WE.WB univ 1 1 C f) {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ q:JP.Base→ Space,
      ContDiff ℝ ∞ q→ SR.WE.WB univ 1 1 δ q→
      SR.WE.WB univ 1 1 ε (fun x=>zho (f x+q x)-zho (f x)):=by
  obtain ⟨δ,hδ,_,hd⟩:=ZPO C hC hε
  refine ⟨δ,hδ,?_⟩
  intro q hq hqb
  have hpoint (x:JP.Base):
      ‖zho (f x+q x)-zho (f x)‖ ≤ ε∧
      ‖fderiv ℝ (fun x=>zho (f x+q x)-zho (f x)) x‖ ≤ ε:=by
    have hf₁:=hb 1 le_rfl x (mem_univ x)
    have hq₁:=hqb 1 le_rfl x (mem_univ x)
    simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hf₁ hq₁
    have hh:=hd (f x) (f x+q x) (fderiv ℝ f x) (fderiv ℝ (f+q) x)
      (hb.norm_le (mem_univ x)) hf₁ (by simpa using hqb.norm_le (mem_univ x)) (by
        rw [fderiv_add (hf.differentiable (by simp) x) (hq.differentiable (by simp) x)]
        simpa using hq₁)
    refine ⟨hh.1,?_⟩
    have hs:HasFDerivAt (fun y=>f y+q y) (fderiv ℝ f x+fderiv ℝ q x) x:=
      (hf.differentiable (by simp) x).hasFDerivAt.add
        (hq.differentiable (by simp) x).hasFDerivAt
    have hg:=((zpn.differentiable (by simp) (f x+q x)).hasFDerivAt.comp x hs).sub
      ((zpn.differentiable (by simp) (f x)).hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt)
    have hdf:fderiv ℝ (fun y=>zho (f y+q y)-zho (f y)) x=
        (fderiv ℝ zho (f x+q x)).comp (fderiv ℝ f x+fderiv ℝ q x)-
          (fderiv ℝ zho (f x)).comp (fderiv ℝ f x):=hg.fderiv
    rw [hdf]
    have hs':fderiv ℝ (f+q) x=fderiv ℝ f x+fderiv ℝ q x:=hs.fderiv
    rw [hs'] at hh
    exact hh.2
  intro j hj x hx
  interval_cases j
  · simpa using (hpoint x).1
  · simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using (hpoint x).2
end SR.zcR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open zcR WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZGE (i:A.centers) (F Q:M→ Space)
    (hF: ∀ p,‖F p‖ =1) (hH: ∀ p,(1/2:ℝ)≤ ‖F p+Q p‖):
    localize (i:M) (A.weight i) (zdr ∘ (F+Q)-F)=
      fun x=>(A.zbk i x)^2 •
        (zho (A.zay i F x+A.zay i Q x)-
          zho (A.zay i F x)):=by
  have he:zdr ∘ F=F:=by
    funext p
    simp [Function.comp_apply,zdr,hF p]
  have heF:=A.zML i F (fun p=>by rw [hF]; norm_num)
  rw [he] at heF
  have heH:=A.zML i (F+Q) hH
  have heR:A.zay i (F+Q)=A.zay i F+A.zay i Q:=
    zwS _ _ _ _
  have hs:localize (i:M) (A.weight i) (zdr ∘ (F+Q)-F)=
      localize (i:M) (A.weight i) (zdr ∘ (F+Q)) - localize (i:M) (A.weight i) F:=by
    funext x
    by_cases hx:x∈ (chart (i:M)).target <;> simp [localize,hx,smul_sub]
  rw [hs,heH,heF,heR]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,smul_sub]
omit [CompactSpace M] in
lemma ZXQ {F Q:M→ Space} (hF: ∀ p,‖F p‖ =1)
    {δ:ℝ} (hδ:(Fintype.card A.centers:ℝ)*δ≤ 1/2)
    (hb:A.WB 1 1 δ Q): ∀ p,(1/2:ℝ)≤ ‖F p+Q p‖ :=by
  intro p
  have h0:A.WB 1 0 δ Q:=fun i=>(hb i).zaH (by omega)
  have hn:=(A.ZXj h0 p).trans hδ
  have he:F p=(F p+Q p)-Q p:=by abel
  have ht:=norm_sub_le (F p+Q p) (Q p)
  rw [← he,hF] at ht
  linarith
lemma ZM5 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ Q:M→ Space,ContMDiff pM sM ∞ Q→
      A.WB 1 1 δ Q→
      (∀ p,(1/2:ℝ)≤ ‖F p+Q p‖)∧
      A.WB 1 1 ε (zdr ∘ (F+Q)-F):=by
  classical
  have hlocal (i:A.centers): ∃ δ:ℝ,0 < δ∧ ∀ Q:M→ Space,
      ContMDiff pM sM ∞ Q→ A.WB 1 1 δ Q→
      (∀ p,(1/2:ℝ)≤ ‖F p+Q p‖)→
      WE.WB univ 1 1 ε
        (localize (i:M) (A.weight i) (zdr ∘ (F+Q)-F)):=by
    obtain ⟨W,hW,hw⟩:=zoH ((A.zjk i).pow 2)
      (A.zR2 i) 1
    obtain ⟨C,hC,hCbound⟩:=zoH (A.zcx i hF)
      (zjW (i:M) (A.outer_support i) F) 1
    obtain ⟨η,hη,hstab⟩:=ZPN (A.zay i F)
      (A.zcx i hF) C hC hCbound
      (div_pos hε (by positivity:0 < 2*(W+1)))
    obtain ⟨R,hR,hr⟩:=A.zrb (V:=Space) i 1
    refine ⟨η/(R+1),div_pos hη (by positivity),?_⟩
    intro Q hQ hb hnorm
    have hread:WE.WB univ 1 1 η (A.zay i Q):=by
      apply (hr Q 1 (η/(R+1)) zero_lt_one le_rfl (by positivity) hQ hb).mono_const
      have:R*(η/(R+1))≤ (R+1)*(η/(R+1)):=by gcongr; linarith
      have he:(R+1)*(η/(R+1))=η:=by field_simp
      rwa [he] at this
    have hc:=hstab (A.zay i Q) (A.zcx i hQ) hread
    rw [A.ZGE i F Q hunit hnorm]
    apply (hw.smul_real uniqueDiffOn_univ zero_le_one hW (by positivity)
      ((A.zjk i).pow 2).contDiffOn
      ((zpn.comp ((A.zcx i hF).add
        (A.zcx i hQ))).sub
        (zpn.comp (A.zcx i hF))).contDiffOn hc).mono_const
    have he:2*W*(ε/(2*(W+1)))≤ 2*(W+1)*(ε/(2*(W+1))):=by gcongr; linarith
    simpa only [pow_one,mul_div_cancel₀ ε (by positivity:2*(W+1)≠ 0)] using he
  choose d hd hdb using hlocal
  obtain ⟨δ₁,hδ₁,_,hδ₁i⟩:=zgo d hd
  let δ:=min (1/(2*((Fintype.card A.centers:ℝ)+1))) δ₁
  have hδ:0 < δ:=lt_min (by positivity) hδ₁
  have hδi (i:A.centers):δ≤ d i:=(min_le_right _ _).trans (hδ₁i i)
  refine ⟨δ,hδ,?_⟩
  intro Q hQ hb
  have hnorm: ∀ p,(1/2:ℝ)≤ ‖F p+Q p‖ :=by
    apply A.ZXQ hunit _ hb
    have hδ0:δ≤ 1/(2*((Fintype.card A.centers:ℝ)+1)):=min_le_left _ _
    have hh:=(le_div_iff₀ (by positivity:0 < 2*((Fintype.card A.centers:ℝ)+1))).mp hδ0
    have hn:0≤ (Fintype.card A.centers:ℝ):=by positivity
    nlinarith
  exact ⟨hnorm,fun i=>hdb i Q hQ (fun j=>(hb j).mono_const (hδi i)) hnorm⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Metric
open scoped Topology
namespace SR.FS
lemma Zyt {M:Type*} [TopologicalSpace M] [T2Space M]
    (P:Finset M) (e:P→ OpenPartialHomeomorph M Plane)
    (he: ∀ p,(p:M)∈ (e p).source) (U:P→ Set M)
    (hU: ∀ p,IsOpen (U p)) (hpU: ∀ p,(p:M)∈ U p)
    {η:ℝ} (hη:0 < η):
    ∃ r:P→ ℝ,(∀ p,0 < r p∧r p < η∧
      closedBall (e p p) (r p) ⊆ (e p).target ∩ (e p).symm ⁻¹' U p)∧
      Pairwise (fun p q=>Disjoint ((e p).symm '' closedBall (e p p) (r p))
        ((e q).symm '' closedBall (e q q) (r q))):=by
  classical
  obtain ⟨V,hV,hdisj⟩:=P.finite_toSet.t2_separation
  have hex (p:P): ∃ r:ℝ,0 < r∧r < η∧
      closedBall (e p p) r ⊆ (e p).target ∩ (e p).symm ⁻¹' (U p ∩ V p):=by
    have ho:=(e p).isOpen_inter_preimage_symm ((hU p).inter (hV p).2)
    have hp:e p p∈ (e p).target ∩ (e p).symm ⁻¹' (U p ∩ V p):=by
      refine ⟨(e p).map_source (he p),?_⟩
      change (e p).symm (e p p)∈ U p ∩ V p
      rw [(e p).left_inv (he p)]
      exact ⟨hpU p,(hV p).1⟩
    obtain ⟨r,hr,hrsub⟩:=nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
    refine ⟨min r (η/2),lt_min hr (half_pos hη),?_,?_⟩
    · exact (min_le_right r (η/2)).trans_lt (half_lt_self hη)
    · exact (closedBall_subset_closedBall (min_le_left r (η/2))).trans hrsub
  choose r hr hrη hrsub using hex
  refine ⟨r,fun p=>⟨hr p,hrη p,?_⟩,?_⟩
  · intro x hx
    exact ⟨(hrsub p hx).1,(hrsub p hx).2.1⟩
  · intro p q hpq
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,heq⟩
    have hpV:=(hrsub p hy).2.2
    have hqV:=(hrsub q hz).2.2
    exact Set.disjoint_left.mp (hdisj p.property q.property
      (fun hpq'=>hpq (Subtype.ext hpq'))) hpV (heq ▸ hqV)
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zmI (p:M) (χ:M→ ℝ) (h:Plane→ Space):M→ Space:=
  restore p χ (h ∘ (EuclideanSpace.equiv (Fin 2) ℝ).symm)
lemma zWa (p:M) (χ:M→ ℝ) (h:Plane→ Space):
    zmI p χ h=(chartAt Plane p).source.indicator
      (fun x=>χ x • h (chartAt Plane p x)):=by
  funext x
  by_cases hx:x∈ (chartAt Plane p).source
  · simp [zmI,restore,chart,hx]
  · simp [zmI,restore,chart,hx]
lemma zWb [IsManifold pM ∞ M] (p:M) {χ:M→ ℝ}
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hχs:tsupport χ ⊆ (chartAt Plane p).source) {h:Plane→ Space}
    (hh:ContDiff ℝ ∞ h):ContMDiff pM sM ∞ (zmI p χ h):=by
  exact ze2 p hχ (by simpa only [chart_source] using hχs)
    (hh.comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff)
lemma zKH [T2Space M] (p:M) (χ:M→ ℝ) {h:Plane→ Space}
    {K:Set Plane} (hK:IsCompact K) (hKt:K ⊆ (chartAt Plane p).target)
    (hs:tsupport h ⊆ K):
    tsupport (zmI p χ h) ⊆ (chartAt Plane p).symm '' K:=by
  have hclosed:IsClosed ((chartAt Plane p).symm '' K):=
    (hK.image_of_continuousOn ((chartAt Plane p).continuousOn_symm.mono hKt)).isClosed
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hn
  rw [zWa] at hx
  by_cases hxs:x∈ (chartAt Plane p).source
  · have hh:h (chartAt Plane p x)=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hn ⟨chartAt Plane p x,hs hmem,(chartAt Plane p).left_inv hxs⟩
    exact hx (by simp [indicator_of_mem hxs,hh])
  · exact hx (indicator_of_notMem hxs _)
lemma Zvg (p:M) (χ:M→ ℝ) (h:Plane→ Space)
    {x:Plane} (hx:x∈ (chartAt Plane p).target)
    (hχ:(fun y=>χ ((chartAt Plane p).symm y))=ᶠ[𝓝 x] (fun _=>(1:ℝ))):
    (fun y=>zmI p χ h ((chartAt Plane p).symm y))=ᶠ[𝓝 x] h:=by
  filter_upwards [(chartAt Plane p).open_target.mem_nhds hx,hχ] with y hy hχy
  rw [zWa,indicator_of_mem ((chartAt Plane p).map_target hy),
    hχy,one_smul,(chartAt Plane p).right_inv hy]
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zkD (i:A.centers) (F:M→ Space):Plane→ Space:=
  A.zay i F ∘ EuclideanSpace.equiv (Fin 2) ℝ
lemma zKG (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zkD i F):=
  (A.zcx i hF).comp (EuclideanSpace.equiv (Fin 2) ℝ).contDiff
omit [CompactSpace M] in
lemma Zve (i:A.centers) (F:M→ Space):
    A.zkD i F=(chartAt Plane (i:M)).target.indicator
      (fun x=>(A.outer i ((chartAt Plane (i:M)).symm x))^2 •
        F ((chartAt Plane (i:M)).symm x)):=by
  funext x
  by_cases hx:x∈ (chartAt Plane (i:M)).target
  · simp [zkD,zay,localize,chart,hx]
    rfl
  · simp [zkD,zay,localize,chart,hx]
omit [CompactSpace M] in
lemma Zbr (i:A.centers) {p:M} (hp:A.weight i p≠ 0):
    (fun y=>A.outer i ((chartAt Plane (i:M)).symm y))=ᶠ[𝓝 (chartAt Plane (i:M) p)]
      (fun _=>(1:ℝ)):=by
  have hps:p∈ (chartAt Plane (i:M)).source:=by
    simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hpt:=(chartAt Plane (i:M)).map_source hps
  have hc:ContinuousAt (fun y=>A.weight i ((chartAt Plane (i:M)).symm y))
      (chartAt Plane (i:M) p):=
    (A.weight_smooth i).continuous.continuousAt.comp
      (((chartAt Plane (i:M)).continuousOn_symm _ hpt).continuousAt
        ((chartAt Plane (i:M)).open_target.mem_nhds hpt))
  have hn: ∀ᶠ y in 𝓝 (chartAt Plane (i:M) p),
      A.weight i ((chartAt Plane (i:M)).symm y)≠ 0:=
    hc.eventually_ne (by simpa only [(chartAt Plane (i:M)).left_inv hps] using hp)
  exact hn.mono fun y hy=>A.outer_one i _ (subset_tsupport _ hy)
omit [CompactSpace M] in
lemma zKF (i:A.centers) (F:M→ Space) {p:M}
    (hp:A.weight i p≠ 0):
    A.zkD i F=ᶠ[𝓝 (chartAt Plane (i:M) p)]
      F ∘ (chartAt Plane (i:M)).symm:=by
  have hps:p∈ (chartAt Plane (i:M)).source:=by
    simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
  filter_upwards [(chartAt Plane (i:M)).open_target.mem_nhds
    ((chartAt Plane (i:M)).map_source hps),A.Zbr i hp] with y hy ho
  rw [A.Zve,indicator_of_mem hy,ho,one_pow,one_smul]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR.zcR
public def zkW (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p x:Plane):Space:=
  (- (1 / 2:ℝ)) • B (x-p) (x-p)
lemma ZMq (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane):
    ContDiff ℝ ∞ (zkW B p):=by
  unfold zkW
  exact ((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
    (contDiff_id.sub contDiff_const)).const_smul _
lemma zNU (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (hB: ∀ v w,B v w=B w v) (p x:Plane):
    fderiv ℝ (zkW B p) x= - B (x-p):=by
  have hd:=(B.hasFDerivAt_of_bilinear ((hasFDerivAt_id x).sub_const p)
    ((hasFDerivAt_id x).sub_const p)).const_smul (- (1 / 2:ℝ))
  change HasFDerivAt (zkW B p) _ x at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (- (1/2:ℝ)) • (B (x-p) v + B v (x-p))= -(B (x-p) v)
  rw [hB v (x-p)]
  module
lemma ZdC (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (hB: ∀ v w,B v w=B w v) (p x v w:Plane):
    fderiv ℝ (fderiv ℝ (zkW B p)) x v w= - B v w:=by
  have he:fderiv ℝ (zkW B p)=fun x=> -B (x-p):=
    funext (zNU B hB p)
  rw [he]
  have hd:=(B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).neg
  change HasFDerivAt (fun x=> -B (x-p)) _ x at hd
  rw [hd.fderiv]
  simp
public def zij (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane)
    (χ:ContDiffBump p) (x:Plane):Space:=χ x • zkW B p x
lemma zKj (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane)
    (χ:ContDiffBump p):ContDiff ℝ ∞ (zij B p χ):=
  χ.contDiff.smul (ZMq B p)
lemma zVq (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane)
    (χ:ContDiffBump p):zij B p χ=ᶠ[𝓝 p] zkW B p:=by
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [zij,hx]
lemma ZtT (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (hB: ∀ v w,B v w=B w v) (p:Plane) (χ:ContDiffBump p):
    zij B p χ p=0∧fderiv ℝ (zij B p χ) p=0∧
      ∀ v w,fderiv ℝ (fderiv ℝ (zij B p χ)) p v w= -B v w:=by
  have he:=zVq B p χ
  refine ⟨?_,?_,?_⟩
  · simp [zij,zkW]
  · rw [he.fderiv_eq,zNU B hB]
    simp
  · intro v w
    rw [he.fderiv.fderiv_eq,ZdC B hB]
lemma XgT (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (p:Plane) (χ:ContDiffBump p):
    tsupport (zij B p χ) ⊆ closedBall p χ.rOut:=by
  rw [← χ.tsupport_eq]
  change tsupport (fun x=>χ x • zkW B p x) ⊆ tsupport χ
  exact tsupport_smul_subset_left χ (zkW B p)
lemma XgS (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (p:Plane) (χ:ContDiffBump p):HasCompactSupport (zij B p χ):=
  χ.hasCompactSupport.smul_right
end SR.zcR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR.zcR
public def zkd (F:Plane→ Space) (p:Plane):
    Plane→L[ℝ] Plane→L[ℝ] Space:=
  (ContinuousLinearMap.compL ℝ Plane Space Space (normalSpace F p).starProjection).comp
      (fderiv ℝ (fderiv ℝ F) p) +
    ((ContinuousLinearMap.smulRightL ℝ Plane Space).flip (F p)).comp
      (((innerSL ℝ).restrictScalars ℝ).bilinearComp (fderiv ℝ F p) (fderiv ℝ F p))
lemma ZSn (F:Plane→ Space) (p v w:Plane):
    zkd F p v w=zdk F p v w:=rfl
lemma zO6 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (p v w:Plane):zdk F p v w=zdk F p w v:=by
  unfold zdk zdc
  rw [hF.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤ ⊤)) v w,real_inner_comm]
lemma ZSo {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (p v w:Plane):
    zdk F p v w∈ normalSpace F p:=by
  apply Submodule.add_mem
  · exact Submodule.starProjection_apply_mem _ _
  · apply Submodule.smul_mem
    simpa using (normalSpace F p).neg_mem (zY6 hF hunit p)
lemma Zfm {F Q:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hQ:ContDiff ℝ ∞ Q) (p v w:Plane):
    fderiv ℝ (fderiv ℝ (F+Q)) p v w=
      fderiv ℝ (fderiv ℝ F) p v w + fderiv ℝ (fderiv ℝ Q) p v w:=by
  have he:fderiv ℝ (F+Q)=fderiv ℝ F + fderiv ℝ Q:=by
    funext x
    exact fderiv_add (hF.differentiable (by simp) x) (hQ.differentiable (by simp) x)
  rw [he,fderiv_add
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p)
    ((hQ.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p)]
  rfl
lemma XE9 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (p:Plane) (χ:ContDiffBump p):
    let Q:=zij (zkd F p) p χ
    let G:=zdr ∘ (F+Q)
    G p=F p∧fderiv ℝ G p=fderiv ℝ F p∧
      ∀ v w,zdk G p v w=0:=by
  dsimp only
  let B:=zkd F p
  let Q:=zij B p χ
  let H:=F+Q
  let G:=zdr ∘ H
  have hB: ∀ v w,B v w=B w v:=by
    intro v w
    change zdk F p v w=zdk F p w v
    exact zO6 hF p v w
  have hQ:=zKj B p χ
  obtain ⟨hq0,hq1,hq2⟩:=ZtT B hB p χ
  change Q p=0 at hq0
  change fderiv ℝ Q p=0 at hq1
  change ∀ v w,fderiv ℝ (fderiv ℝ Q) p v w= -B v w at hq2
  have hH:ContDiff ℝ ∞ H:=hF.add hQ
  have hH0:H p=F p:=by change F p + Q p=F p; rw [hq0,add_zero]
  have hH1:fderiv ℝ H p=fderiv ℝ F p:=by
    rw [show H=F+Q from rfl,fderiv_add (hF.differentiable (by simp) p)
      (hQ.differentiable (by simp) p),hq1,add_zero]
  have hn:F p≠ 0:=by intro hz; simpa [hz] using hunit p
  have hG0:G p=F p:=by simp [G,Function.comp_apply,hH0,zdr,hunit]
  have hG1:fderiv ℝ G p=fderiv ℝ F p:=by
    ext v
    rw [show G=zdr ∘ H from rfl,
      fderiv_comp p ((zBa (by rw [hH0]; exact hn)).differentiableAt
        (by simp)) (hH.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply,hH0,hH1,
      zNY (hunit p),zNZ hF hunit,zero_smul,sub_zero]
  have hN:normalSpace G p=normalSpace F p:=by unfold normalSpace; rw [hG1]
  have hrad:zdr ∘ F=F:=by
    funext x
    simp [zdr,Function.comp_apply,hunit]
  have hG2 (v w:Plane):fderiv ℝ (fderiv ℝ G) p v w=
      fderiv ℝ (fderiv ℝ F) p v w - zdk F p v w:=by
    have hd:=ZdP hF hH p v w (hunit p) hH0 hH1
    rw [hrad,Zfm hF hQ,hq2] at hd
    change _ - _=_ - inner ℝ (F p) _ • F p at hd
    have ho:inner ℝ (F p) (zdk F p v w)=0:=by
      rw [real_inner_comm]
      exact ZSq hF hunit p v w
    change fderiv ℝ (fderiv ℝ G) p v w - _=_ at hd
    change _=(_ + -zdk F p v w - _) -
      inner ℝ (F p) (_ + -zdk F p v w - _) • F p at hd
    have hc:fderiv ℝ (fderiv ℝ F) p v w + -zdk F p v w -
        fderiv ℝ (fderiv ℝ F) p v w= -zdk F p v w:=by abel
    rw [hc,inner_neg_right,ho,neg_zero,zero_smul,sub_zero] at hd
    exact sub_eq_iff_eq_add.mp hd |>.trans (by abel)
  refine ⟨hG0,hG1,?_⟩
  intro v w
  change zdk G p v w=0
  change (normalSpace G p).starProjection (fderiv ℝ (fderiv ℝ G) p v w) +
    inner ℝ (fderiv ℝ G p v) (fderiv ℝ G p w) • G p=0
  simp only [hN,hG2,map_sub,hG1,hG0]
  rw [Submodule.starProjection_eq_self_iff.mpr (ZSo hF hunit p v w)]
  change zdc F p v w - zdk F p v w + _=0
  unfold zdk
  abel
end SR.zcR
end
section
open scoped ContDiff
namespace SR.zcR
lemma ZFU (F:Plane→ Space) (p:Plane):
    ‖zkd F p‖ ≤ ‖fderiv ℝ (fderiv ℝ F) p‖ +
      ‖fderiv ℝ F p‖^2 * ‖F p‖ :=by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v w
  rw [ZSn,zdk]
  calc
    _≤ ‖zdc F p v w‖ +
        ‖inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) • F p‖ :=norm_add_le _ _
    _≤ ‖fderiv ℝ (fderiv ℝ F) p v w‖ +
        (‖fderiv ℝ F p v‖ * ‖fderiv ℝ F p w‖) * ‖F p‖ :=by
      apply add_le_add
      · exact (normalSpace F p).norm_starProjection_apply_le _
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _≤ ‖fderiv ℝ (fderiv ℝ F) p‖ * ‖v‖ * ‖w‖ +
        ((‖fderiv ℝ F p‖ * ‖v‖) * (‖fderiv ℝ F p‖ * ‖w‖)) * ‖F p‖ :=by
      apply add_le_add
      · exact ContinuousLinearMap.le_opNorm₂ _ _ _
      · gcongr
        · exact (fderiv ℝ F p).le_opNorm v
        · exact (fderiv ℝ F p).le_opNorm w
    _=(‖fderiv ℝ (fderiv ℝ F) p‖ + ‖fderiv ℝ F p‖^2 * ‖F p‖) * ‖v‖ * ‖w‖ :=by ring
lemma ZFV {F:Plane→ Space} {p:Plane}
    {C₁ C₂:ℝ} (h₁:‖fderiv ℝ F p‖ ≤ C₁) (h₂:‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C₂)
    (hp:‖F p‖ =1):‖zkd F p‖ ≤ C₂+C₁^2:=by
  apply (ZFU F p).trans
  rw [hp,mul_one]
  gcongr
end SR.zcR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zvd (i:A.centers) (F:M→ Space):
    HasCompactSupport (A.zkD i F):=
  (zjW (i:M) (A.outer_support i) F).comp_homeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
lemma ZWp {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    ∃ K:ℝ,0≤ K∧ ∀ (i:A.centers) (p:M),A.weight i p≠ 0→
      ‖zkd (A.zkD i F) (chartAt Plane (i:M) p)‖ ≤ K:=by
  classical
  have hb (i:A.centers): ∃ K:ℝ,0≤ K∧ ∀ p:M,A.weight i p≠ 0→
      ‖zkd (A.zkD i F) (chartAt Plane (i:M) p)‖ ≤ K:=by
    let f:=A.zkD i F
    have hf:=A.zKG i hF
    have hc:=A.Zvd i F
    have hd:=hf.fderiv_right (m:= ∞) (by simp)
    have hdd:=hd.fderiv_right (m:= ∞) (by simp)
    obtain ⟨C₁,h₁⟩:=hd.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
    obtain ⟨C₂,h₂⟩:=hdd.continuous.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
    have hC₁:0≤ C₁:=(norm_nonneg _).trans (h₁ 0)
    have hC₂:0≤ C₂:=(norm_nonneg _).trans (h₂ 0)
    refine ⟨C₂+C₁^2,by positivity,?_⟩
    intro p hp
    apply ZFV (h₁ _) (h₂ _)
    have he:=(A.zKF i F hp).eq_of_nhds
    have hps:p∈ (chartAt Plane (i:M)).source:=by
      simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
    simp only [Function.comp_apply,(chartAt Plane (i:M)).left_inv hps] at he
    exact (congrArg norm he).trans (hunit p)
  choose K hK hb using hb
  refine ⟨∑ i,K i,Finset.sum_nonneg (fun i _=>hK i),?_⟩
  intro i p hp
  exact (hb i p hp).trans (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR.zcR
local instance Xqo:NormedAddCommGroup (Plane→L[ℝ] Space):=inferInstance
local instance Xqw:NormedSpace ℝ (Plane→L[ℝ] Space):=inferInstance
public abbrev ziD:=Plane→L[ℝ] Plane→L[ℝ] Space
local instance Xhx:NormedAddCommGroup ((Plane→L[ℝ] Space)→L[ℝ] Space):=inferInstance
local instance Xhy:NormedSpace ℝ ((Plane→L[ℝ] Space)→L[ℝ] Space):=inferInstance
local instance Xhu:NormedAddCommGroup (ziD→L[ℝ] (Plane→L[ℝ] Space)):=inferInstance
local instance Xhv:NormedSpace ℝ (ziD→L[ℝ] (Plane→L[ℝ] Space)):=inferInstance
local instance XGj:NormedAddCommGroup ziD:=inferInstance
local instance XGx:NormedSpace ℝ ziD:=inferInstance
local instance Xue:NormedAddCommGroup (ziD→L[ℝ] Space):=inferInstance
local instance Xum:NormedSpace ℝ (ziD→L[ℝ] Space):=inferInstance
public def zlG:ContDiffBump (0:Plane):=
  ⟨1/2,1,by norm_num,by norm_num⟩
public def zna (x:Plane):ziD→L[ℝ] Space:=
  ((- (1/2:ℝ)) * zlG x) •
    ((ContinuousLinearMap.apply ℝ Space x).comp
      (ContinuousLinearMap.apply ℝ (Plane→L[ℝ] Space) x))
lemma ZMs (x:Plane) (B:ziD):
    zna x B=zij B 0 zlG x:=by
  simp [zna,zij,zkW,smul_smul,mul_comm]
lemma ZdD:ContDiff ℝ ∞ zna:=by
  let ev₁:Plane→L[ℝ] ((Plane→L[ℝ] Space)→L[ℝ] Space):=ContinuousLinearMap.apply ℝ Space
  have h₁:ContDiff ℝ ∞ (fun x:Plane=>
      (ContinuousLinearMap.apply ℝ Space x:(Plane→L[ℝ] Space)→L[ℝ] Space)):=by
    exact ev₁.contDiff
  let ev₂:Plane→L[ℝ] (ziD→L[ℝ] (Plane→L[ℝ] Space)):=
    ContinuousLinearMap.apply ℝ (Plane→L[ℝ] Space)
  have h₂:ContDiff ℝ ∞ (fun x:Plane=>
      (ContinuousLinearMap.apply ℝ (Plane→L[ℝ] Space) x:ziD→L[ℝ] (Plane→L[ℝ] Space))):=by
    exact ev₂.contDiff
  exact (contDiff_const.mul zlG.contDiff).smul (h₁.clm_comp h₂)
lemma ZMt:HasCompactSupport zna:=by
  apply zlG.hasCompactSupport.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support,not_not] at hx ⊢
  simp [zna,hx]
lemma ZWb: ∃ C:ℝ,0≤ C∧
    ∀ B:ziD,∀ j≤ 2,∀ x:Plane,
      ‖iteratedFDeriv ℝ j (zij B 0 zlG) x‖ ≤ C*‖B‖ :=by
  have hb_ex: ∀ j:ℕ,∃ C:ℝ,0≤ C∧ ∀ x:Plane,
      ‖iteratedFDeriv ℝ j zna x‖ ≤ C:=fun j=>by
    have hcont:Continuous (fun x=>‖iteratedFDeriv ℝ j zna x‖):=
      (ZdD.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M,hM⟩:=ZMt.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0,le_max_right _ _,fun x=> ?_⟩
    by_cases hx:x∈ tsupport zna
    · have hm:=hM x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · have hzero:iteratedFDeriv ℝ j zna x=0:=by
        have he:=(notMem_tsupport_iff_eventuallyEq.mp hx).iteratedFDeriv ℝ j
        exact he.eq_of_nhds.trans (by simp [iteratedFDeriv_zero])
      rw [hzero,norm_zero]; exact le_max_right _ _
  choose Cj hCj hbj using hb_ex
  have ⟨C,hC,hb⟩: ∃ C:ℝ,0≤ C∧ ∀ j≤ 2,∀ x:Plane,
      ‖iteratedFDeriv ℝ j zna x‖ ≤ C:=
    ⟨∑ j∈ Finset.range 3,Cj j,Finset.sum_nonneg (fun j _=>hCj j),fun j hj x=>
      (hbj j x).trans (Finset.single_le_sum (fun k _=>hCj k) (Finset.mem_range.mpr (by omega)))⟩
  refine ⟨C,hC,?_⟩
  intro B j hj x
  have he:zij B 0 zlG=fun y=>zna y B:=by
    funext y
    exact (ZMs y B).symm
  rw [he]
  calc
    _≤ ‖B‖*‖iteratedFDeriv ℝ j zna x‖ :=
      norm_iteratedFDeriv_clm_apply_const ZdD.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _≤ ‖B‖*C:=mul_le_mul_of_nonneg_left (hb j hj x) (norm_nonneg _)
    _=C*‖B‖ :=mul_comm _ _
public def zh7 (B:ziD) (p:Plane) (r:ℝ) (x:Plane):Space:=
  r^2 • zij B 0 zlG (r⁻¹ • (x-p))
lemma zxH (B:ziD) (p:Plane) (r:ℝ):
    ContDiff ℝ ∞ (zh7 B p r):=
  ((zKj B 0 zlG).comp
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).const_smul (r^2)
lemma ZQd (B:ziD) (p:Plane) {r:ℝ} (hr:0 < r):
    zh7 B p r=ᶠ[𝓝 p] zkW B p:=by
  have hc:Continuous (fun x:Plane=>r⁻¹ • (x-p)):=by fun_prop
  have ht:Tendsto (fun x:Plane=>r⁻¹ • (x-p)) (𝓝 p) (𝓝 0):=by
    simpa only [sub_self,smul_zero] using hc.continuousAt.tendsto (x:=p)
  have he:=(zVq B 0 zlG).comp_tendsto ht
  filter_upwards [he] with x hx
  simp only [Function.comp_apply] at hx
  unfold zh7
  rw [hx]
  simp only [zkW,sub_zero,map_smul,smul_apply,smul_smul]
  congr 1
  field_simp [hr.ne']
lemma zGA (B:ziD) (p:Plane) {r:ℝ} (hr:0 < r):
    tsupport (zh7 B p r) ⊆ closedBall p r:=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hball
  have hn:r≤ ‖x-p‖ :=(not_le.mp (by simpa only [mem_closedBall_iff_norm] using hball)).le
  have hd:1≤ dist (r⁻¹ • (x-p)) 0:=by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_inv_mul] using (one_le_div hr).mpr hn
  have hz:=zlG.zero_of_le_dist hd
  simp [zh7,zij,hz] at hx
lemma ZQe (B:ziD) (p:Plane) {r:ℝ}
    (hr:0 < r) (j:ℕ) (x:Plane):
    r^j * ‖iteratedFDeriv ℝ j (zh7 B p r) x‖ =
      r^2 * ‖iteratedFDeriv ℝ j (zij B 0 zlG)
        (r⁻¹ • (x-p))‖ :=by
  have hs:=zKj B 0 zlG
  have hc:ContDiff ℝ ∞ (fun x:Plane=>
      zij B 0 zlG (r⁻¹ • (x-p))):=
    hs.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  unfold zh7
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rw [iteratedFDeriv_comp_sub (f:=fun y=>zij B 0 zlG (r⁻¹ • y)) j p x]
  rw [congrFun (iteratedFDeriv_comp_const_smul r⁻¹ (hs.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top))) (x-p)]
  rw [norm_smul,norm_smul]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),abs_pow,abs_inv,abs_of_pos hr,
    inv_pow]
  field_simp [hr.ne']
lemma ZWn: ∃ C:ℝ,0≤ C∧
    ∀ (B:ziD) (p:Plane) (r:ℝ),0 < r→ ∀ j≤ 2,∀ x:Plane,
      r^j * ‖iteratedFDeriv ℝ j (zh7 B p r) x‖ ≤ C*‖B‖*r^2:=by
  obtain ⟨C,hC,hb⟩:=ZWb
  refine ⟨C,hC,?_⟩
  intro B p r hr j hj x
  rw [ZQe B p hr]
  nlinarith [hb B j hj (r⁻¹ • (x-p))]
end SR.zcR
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace SR.zcR
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZuF {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (q:ι→ E→ V) (hq: ∀ i∈ s,ContDiff ℝ ∞ (q i))
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (tsupport (q i)) (tsupport (q j)))
    {C:ℝ} (hC:0≤ C) (j:ℕ)
    (hb: ∀ i∈ s,∀ x,‖iteratedFDeriv ℝ j (q i) x‖ ≤ C) (x:E):
    ‖iteratedFDeriv ℝ j (fun x=> ∑ i∈ s,q i x) x‖ ≤ C:=by
  rw [iteratedFDeriv_fun_sum_apply (fun i hi=>((hq i hi).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  have hz (i:ι) (hx:x ∉ tsupport (q i)):iteratedFDeriv ℝ j (q i) x=0:=by
    by_contra hn
    exact hx (tsupport_iteratedFDeriv_subset j (subset_closure hn))
  by_cases hex: ∃ i∈ s,x∈ tsupport (q i)
  · obtain ⟨i,hi,hxi⟩:=hex
    have hzero: ∀ k∈ s,k≠ i→ iteratedFDeriv ℝ j (q k) x=0:=by
      intro k hk hki
      apply hz k
      exact fun hxk=>Set.disjoint_left.mp (hdisj hk hi hki) hxk hxi
    rw [Finset.sum_eq_single i hzero (by simp [hi])]
    exact hb i hi x
  · have hzero: ∀ i∈ s,iteratedFDeriv ℝ j (q i) x=0:=by
      intro i hi
      exact hz i (fun hxi=>hex ⟨i,hi,hxi⟩)
    rw [Finset.sum_eq_zero hzero,norm_zero]
    exact hC
lemma ZuG {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (q:ι→ E→ V) (hq: ∀ i∈ s,ContDiff ℝ ∞ (q i))
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (tsupport (q i)) (tsupport (q j)))
    {C:ℝ} (hC:0≤ C) {m:ℕ}
    (hb: ∀ i∈ s,WE.WB univ 1 m C (q i)):
    WE.WB univ 1 m C (fun x=> ∑ i∈ s,q i x):=by
  intro j hj x hx
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  apply ZuF s q hq hdisj hC j
  intro i hi y
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hb i hi j hj y (mem_univ y)
end SR.zcR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zVS {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (q:ι→ M→ Space) (hq: ∀ i∈ s,ContMDiff pM sM ∞ (q i))
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (tsupport (q i)) (tsupport (q j)))
    {C:ℝ} (hC:0≤ C) {m:ℕ}
    (hb: ∀ i∈ s,A.WB 1 m C (q i)):
    A.WB 1 m C (∑ i∈ s,q i):=by
  intro a
  rw [zul]
  have hloc:(↑s:Set ι).Pairwise fun i j=>
      Disjoint (tsupport (localize (a:M) (A.weight a) (q i)))
        (tsupport (localize (a:M) (A.weight a) (q j))):=by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨p,⟨hp,hpi⟩,hpx⟩:=zsi (a:M) (A.weight_support a) (q i) hxi
    obtain ⟨r,⟨hr,hrj⟩,hrx⟩:=zsi (a:M) (A.weight_support a) (q j) hxj
    have hpr:p=r:=(chart (a:M)).injOn (A.weight_support a hp)
      (A.weight_support a hr) (hpx.trans hrx.symm)
    exact Set.disjoint_left.mp (hdisj hi hj hij) hpi (hpr.symm ▸ hrj)
  exact zcR.ZuG s
    (fun i=>localize (a:M) (A.weight a) (q i))
    (fun i hi=>zdf (a:M) (A.weight_smooth a) (A.weight_support a) (hq i hi))
    hloc hC (fun i hi=>hb i hi a)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zcR
lemma zN0 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1) (v:Plane):
    inner ℝ (F p) (fderiv ℝ F p v)=0:=by
  have he:(fun y=>inner ℝ (F y) (F y))=ᶠ[𝓝 p] (fun _=>(1:ℝ)):=by
    filter_upwards [hunit] with y hy
    rw [real_inner_self_eq_norm_sq,hy]
    norm_num
  have hh:=congrArg (fun A:Plane→L[ℝ] ℝ=>A v) he.fderiv_eq
  rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) p)
    (hF.differentiable (by simp) p)] at hh
  simp only [fderiv_const_apply,zero_apply,real_inner_comm (F p)] at hh
  linarith
lemma ZNb {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1) (v w:Plane):
    inner ℝ (F p) (fderiv ℝ (fderiv ℝ F) p v w)=
      -inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w):=by
  have he:(fun y=>inner ℝ (F y) (fderiv ℝ F y w))=ᶠ[𝓝 p]
      (fun _=>(0:ℝ)):=by
    filter_upwards [eventually_eventually_nhds.mpr hunit] with y hy
    exact zN0 hF hy w
  have hh:=congrArg (fun A:Plane→L[ℝ] ℝ=>A v) he.fderiv_eq
  have hD:=(hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p
  rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) p)
    (hD.clm_apply (differentiableAt_const w)),derivative_apply hF] at hh
  simp only [fderiv_const_apply,zero_apply] at hh
  linarith
lemma ZdQ {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1):
    F p∈ normalSpace F p:=by
  rw [normalSpace,Submodule.mem_orthogonal]
  rintro _ ⟨v,rfl⟩
  change inner ℝ (fderiv ℝ F p v) (F p)=0
  rw [real_inner_comm]
  exact zN0 hF hunit v
lemma ZSp {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1) (v w:Plane):
    zdk F p v w∈ normalSpace F p:=by
  exact Submodule.add_mem _ (Submodule.starProjection_apply_mem _ _)
    (Submodule.smul_mem _ _ (ZdQ hF hunit))
lemma ZSr {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1)
    (v w:Plane):inner ℝ (zdk F p v w) (F p)=0:=by
  have hp:‖F p‖ =1:=Filter.EventuallyEq.eq_of_nhds hunit
  have hnorm:inner ℝ (F p) (F p)=1:=by rw [real_inner_self_eq_norm_sq,hp]; norm_num
  rw [zdk,inner_add_left,real_inner_smul_left,hnorm,mul_one,
    zdc,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (ZdQ hF hunit),
    real_inner_comm,ZNb hF hunit]
  exact neg_add_cancel _
end SR.zcR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zcR
lemma Zba {F Q:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hQ:ContDiff ℝ ∞ Q) {p:Plane}
    (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1)
    (hq0:Q p=0) (hq1:fderiv ℝ Q p=0)
    (hq2: ∀ v w,fderiv ℝ (fderiv ℝ Q) p v w= -zdk F p v w):
    let G:=zdr ∘ (F+Q)
    G p=F p∧fderiv ℝ G p=fderiv ℝ F p∧
      ∀ v w,zdk G p v w=0:=by
  let H:=F+Q
  let G:=zdr ∘ H
  have hp:‖F p‖ =1:=Filter.EventuallyEq.eq_of_nhds hunit
  have hH:ContDiff ℝ ∞ H:=hF.add hQ
  have hH0:H p=F p:=by change F p + Q p=F p; rw [hq0,add_zero]
  have hH1:fderiv ℝ H p=fderiv ℝ F p:=by
    rw [show H=F+Q from rfl,fderiv_add (hF.differentiable (by simp) p)
      (hQ.differentiable (by simp) p),hq1,add_zero]
  have hn:F p≠ 0:=by intro hz; simp [hz] at hp
  have hG0:G p=F p:=by simp [G,Function.comp_apply,hH0,zdr,hp]
  have hG1:fderiv ℝ G p=fderiv ℝ F p:=by
    apply ContinuousLinearMap.ext
    intro v
    rw [show G=zdr ∘ H from rfl,
      fderiv_comp p ((zBa (by rw [hH0]; exact hn)).differentiableAt
        (by simp)) (hH.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply,hH0,hH1,
      zNY hp,zN0 hF hunit,zero_smul,sub_zero]
  have hN:normalSpace G p=normalSpace F p:=by unfold normalSpace; rw [hG1]
  have hrad:zdr ∘ F=ᶠ[𝓝 p] F:=by
    filter_upwards [hunit] with x hx
    simp [zdr,Function.comp_apply,hx]
  have hG2 (v w:Plane):fderiv ℝ (fderiv ℝ G) p v w=
      fderiv ℝ (fderiv ℝ F) p v w - zdk F p v w:=by
    have hd:=ZdP hF hH p v w hp hH0 hH1
    rw [hrad.fderiv.fderiv_eq,Zfm hF hQ,hq2] at hd
    have hc:fderiv ℝ (fderiv ℝ F) p v w + -zdk F p v w -
        fderiv ℝ (fderiv ℝ F) p v w= -zdk F p v w:=by abel
    have ho:inner ℝ (F p) (zdk F p v w)=0:=by
      rw [real_inner_comm]
      exact ZSr hF hunit v w
    rw [hc,inner_neg_right,ho,neg_zero,zero_smul,sub_zero] at hd
    exact sub_eq_iff_eq_add.mp hd |>.trans (by abel)
  refine ⟨hG0,hG1,?_⟩
  intro v w
  change (normalSpace G p).starProjection (fderiv ℝ (fderiv ℝ G) p v w) +
    inner ℝ (fderiv ℝ G p v) (fderiv ℝ G p w) • G p=0
  simp only [hN,hG2,map_sub,hG1,hG0]
  rw [Submodule.starProjection_eq_self_iff.mpr (ZSp hF hunit v w)]
  change zdc F p v w - zdk F p v w + _=0
  unfold zdk
  abel
end SR.zcR
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace SR.zcR
lemma zK9 {E V ι:Type*}
    [TopologicalSpace E] [AddCommMonoid V] [DecidableEq ι]
    (s:Finset ι) (q:ι→ E→ V) (K:ι→ Set E)
    (hs: ∀ i∈ s,tsupport (q i) ⊆ K i)
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (K i) (K j))
    {i:ι} (hi:i∈ s) {p:E} (hp:p∈ K i):
    (fun x=> ∑ j∈ s,q j x)=ᶠ[𝓝 p] q i:=by
  have he: ∀ᶠ x in 𝓝 p,∀ j∈ s,j≠ i→ q j x=0:=by
    apply (eventually_all_finset s).mpr
    intro j hj
    by_cases hji:j=i
    · exact Filter.Eventually.of_forall fun _ hn=>False.elim (hn hji)
    · have hnot:p ∉ tsupport (q j):=by
        intro hq
        exact Set.disjoint_left.mp (hdisj hj hi hji) (hs j hj hq) hp
      exact (notMem_tsupport_iff_eventuallyEq.mp hnot).mono (fun _ hx _=>hx)
  filter_upwards [he] with x hx
  exact Finset.sum_eq_single i (fun j hj hji=>hx j hj hji) (by simp [hi])
lemma Zfj (B:ziD) (hB: ∀ v w,B v w=B w v)
    (p:Plane) {r:ℝ} (hr:0 < r):
    zh7 B p r p=0∧
      fderiv ℝ (zh7 B p r) p=0∧
      ∀ v w,fderiv ℝ (fderiv ℝ (zh7 B p r)) p v w= -B v w:=by
  have he:=ZQd B p hr
  refine ⟨?_,?_,?_⟩
  · rw [he.eq_of_nhds]
    simp [zkW]
  · rw [he.fderiv_eq,zNU B hB]
    simp
  · intro v w
    rw [he.fderiv.fderiv_eq,ZdC B hB]
lemma XjP (P:Finset Plane) (F:Plane→ Space)
    (hF:ContDiff ℝ ∞ F) (hunit: ∀ p:P,∀ᶠ x in 𝓝 (p:Plane),‖F x‖ =1)
    (r:P→ ℝ) (hr: ∀ p,0 < r p)
    (hdisj:Pairwise fun p q:P=>Disjoint (closedBall (p:Plane) (r p))
      (closedBall (q:Plane) (r q))):
    let Q:=fun x=> ∑ p:P,zh7 (zkd F p) p (r p) x
    let G:=zdr ∘ (F+Q)
    ContDiff ℝ ∞ Q∧ ∀ p:P,G p=F p∧fderiv ℝ G p=fderiv ℝ F p∧
      ∀ v w,zdk G p v w=0:=by
  classical
  let q (p:P):=zh7 (zkd F p) p (r p)
  let Q:=fun x=> ∑ p:P,q p x
  have hQ:ContDiff ℝ ∞ Q:=ContDiff.sum fun p _=>zxH _ _ _
  refine ⟨hQ,?_⟩
  intro p
  have he:Q=ᶠ[𝓝 (p:Plane)] q p:=
    zK9 Finset.univ q
      (fun p=>closedBall (p:Plane) (r p))
      (fun p _=>zGA _ _ (hr p))
      (fun p _ q _ hpq=>hdisj hpq) (Finset.mem_univ p)
      (mem_closedBall_self (hr p).le)
  obtain ⟨hq0,hq1,hq2⟩:=Zfj (zkd F p)
    (fun v w=>zO6 hF p v w) p (hr p)
  apply Zba hF hQ (hunit p)
  · exact he.eq_of_nhds.trans hq0
  · exact he.fderiv_eq.trans hq1
  · intro v w
    exact congrArg (fun L:Plane→L[ℝ] Plane→L[ℝ] Space=>L v w)
      he.fderiv.fderiv_eq |>.trans (hq2 v w)
end SR.zcR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.zcR
lemma Zgv {F G:Plane→ Space} {p:Plane}
    (h:F=ᶠ[𝓝 p] G) (v w:Plane):
    zdk F p v w=zdk G p v w:=by
  simp only [zdk,zdc,normalSpace,h.eq_of_nhds,h.fderiv_eq,
    h.fderiv.fderiv_eq]
end SR.zcR
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqa (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space):M→ Space:=fun x=> ∑ p:P,
  zmI (c p:M) (A.outer (c p))
    (zh7 (zkd (A.zkD (c p) F)
      (chartAt Plane (c p:M) p)) (chartAt Plane (c p:M) p) (r p)) x
omit [CompactSpace M] [T2Space M] in
lemma ZxT (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space):
    ContMDiff pM sM ∞ (A.zqa P c r F):=by
  apply ContMDiff.sum
  intro p _
  exact zWb _ (A.outer_smooth _) (by simpa only [chart_source]
    using (A.outer_support (c p))) (zxH _ _ _)
omit [CompactSpace M] in
lemma ZxR (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space) (hc: ∀ p,A.weight (c p) p≠ 0) (hr: ∀ p,0 < r p)
    (hball: ∀ p,closedBall (chartAt Plane (c p:M) p) (r p) ⊆
      (chartAt Plane (c p:M)).target)
    (hdisj:Pairwise fun p q:P=>
      Disjoint ((chartAt Plane (c p:M)).symm '' closedBall (chartAt Plane (c p:M) p) (r p))
        ((chartAt Plane (c q:M)).symm '' closedBall (chartAt Plane (c q:M) q) (r q)))
    (p:P):
    (fun y=>A.zqa P c r F ((chartAt Plane (c p:M)).symm y))
      =ᶠ[𝓝 (chartAt Plane (c p:M) p)]
      zh7 (zkd (A.zkD (c p) F)
        (chartAt Plane (c p:M) p)) (chartAt Plane (c p:M) p) (r p):=by
  classical
  let q (p:P):=zh7
    (zkd (A.zkD (c p) F) (chartAt Plane (c p:M) p))
    (chartAt Plane (c p:M) p) (r p)
  let Q (p:P):=zmI (c p:M) (A.outer (c p)) (q p)
  let K (p:P):=(chartAt Plane (c p:M)).symm ''
    closedBall (chartAt Plane (c p:M) p) (r p)
  have hps:(p:M)∈ (chartAt Plane (c p:M)).source:=by
    simpa only [chart_source] using A.weight_support (c p) (subset_tsupport _ (hc p))
  have hpt:=(chartAt Plane (c p:M)).map_source hps
  have hpK:(p:M)∈ K p:=⟨chartAt Plane (c p:M) p,
    mem_closedBall_self (hr p).le,(chartAt Plane (c p:M)).left_inv hps⟩
  have he:A.zqa P c r F=ᶠ[𝓝 (p:M)] Q p:=
    zK9 Finset.univ Q K
      (fun q _=>zKH _ _ (isCompact_closedBall _ _) (hball q)
        (zGA _ _ (hr q)))
      (fun p _ q _ hpq=>hdisj hpq) (Finset.mem_univ p) hpK
  have ht:Tendsto (chartAt Plane (c p:M)).symm (𝓝 (chartAt Plane (c p:M) p))
      (𝓝 (p:M)):=by
    have hh:=((chartAt Plane (c p:M)).continuousOn_symm _ hpt).continuousAt
      ((chartAt Plane (c p:M)).open_target.mem_nhds hpt)
    simpa only [(chartAt Plane (c p:M)).left_inv hps] using hh.tendsto
  exact (he.comp_tendsto ht).trans
    (Zvg _ _ _ hpt (A.Zbr (c p) (hc p)))
lemma ZxS (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (hunit: ∀ p,‖F p‖ =1) (hc: ∀ p,A.weight (c p) p≠ 0) (hr: ∀ p,0 < r p)
    (hball: ∀ p,closedBall (chartAt Plane (c p:M) p) (r p) ⊆
      (chartAt Plane (c p:M)).target)
    (hdisj:Pairwise fun p q:P=>
      Disjoint ((chartAt Plane (c p:M)).symm '' closedBall (chartAt Plane (c p:M) p) (r p))
        ((chartAt Plane (c q:M)).symm '' closedBall (chartAt Plane (c q:M) q) (r q))):
    let G:=zdr ∘ (F + A.zqa P c r F)
    ∀ p:P,G p=F p∧
      fderiv ℝ (G ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)=
        fderiv ℝ (F ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)∧
      ∀ v w,zdk (G ∘ (chartAt Plane (c p:M)).symm)
        (chartAt Plane (c p:M) p) v w=0:=by
  intro G p
  let x:=chartAt Plane (c p:M) p
  let f:=A.zkD (c p) F
  let q:=zh7 (zkd f x) x (r p)
  have hf:=A.zKG (c p) hF
  have he:=A.zKF (c p) F (hc p)
  have hu: ∀ᶠ y in 𝓝 x,‖f y‖ =1:=
    he.mono fun y hy=>(congrArg norm hy).trans (hunit _)
  obtain ⟨hq0,hq1,hq2⟩:=Zfj (zkd f x)
    (fun v w=>zO6 hf x v w) x (hr p)
  obtain ⟨hg0,hg1,hg2⟩:=Zba hf
    (zxH _ _ _) hu hq0 hq1 hq2
  have hq:=A.ZxR P c r F hc hr hball hdisj p
  have hg:G ∘ (chartAt Plane (c p:M)).symm=ᶠ[𝓝 x] zdr ∘ (f+q):=by
    filter_upwards [he,hq] with y hy hqy
    change zdr (F ((chartAt Plane (c p:M)).symm y) +
      A.zqa P c r F ((chartAt Plane (c p:M)).symm y))=_
    simp only [Function.comp_apply] at hy
    rw [← hy,hqy]
    rfl
  have hps:(p:M)∈ (chartAt Plane (c p:M)).source:=by
    simpa only [chart_source] using A.weight_support (c p) (subset_tsupport _ (hc p))
  refine ⟨?_,hg.fderiv_eq.trans (hg1.trans he.fderiv_eq),?_⟩
  · have hv:=hg.eq_of_nhds.trans (hg0.trans he.eq_of_nhds)
    simpa only [Function.comp_apply,x,(chartAt Plane (c p:M)).left_inv hps] using hv
  · intro v w
    exact (Zgv hg v w).trans (hg2 v w)
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.zcR
lemma ZQl (K:ℝ) (hK:0≤ K):
    ∃ D:ℝ,0≤ D∧ ∀ (B:ziD),‖B‖ ≤ K→
      ∀ (p:Plane) (r:ℝ),0 < r→ r≤ 1→
        WE.WB univ 1 1 (D*r) (zh7 B p r)∧
        WE.WB univ 1 2 D (zh7 B p r):=by
  obtain ⟨C,hC,hb⟩:=ZWn
  let D:=C*K
  have hD:0≤ D:=mul_nonneg hC hK
  refine ⟨D,hD,?_⟩
  intro B hB p r hr hr1
  have hCK:C*‖B‖ ≤ D:=mul_le_mul_of_nonneg_left hB hC
  have hbound (j:ℕ) (hj:j≤ 2) (x:Plane):
      r^j * ‖iteratedFDeriv ℝ j (zh7 B p r) x‖ ≤ D*r^2:=by
    exact (hb B p r hr j hj x).trans (mul_le_mul_of_nonneg_right hCK (sq_nonneg r))
  have hr2:0 < r^2:=sq_pos_of_pos hr
  have hrr:r^2≤ r:=by nlinarith
  constructor
  · intro j hj x hx
    rw [iteratedFDerivWithin_univ]
    simp only [one_pow,one_mul]
    have hh:=hbound j (by omega) x
    interval_cases j
    · simp only [pow_zero,one_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hrr hD)
    · simp only [pow_one] at hh
      nlinarith
  · intro j hj x hx
    rw [iteratedFDerivWithin_univ]
    simp only [one_pow,one_mul]
    have hh:=hbound j hj x
    interval_cases j
    · simp only [pow_zero,one_mul] at hh
      exact hh.trans (by nlinarith [mul_nonneg hD (by nlinarith:0≤ 1-r^2)])
    · simp only [pow_one] at hh
      nlinarith [mul_nonneg hD (by linarith:0≤ 1-r)]
    · nlinarith
end SR.zcR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZfM (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (i:A.centers) (f:Plane→ Space) (C:ℝ),
      0≤ C→ ContDiff ℝ ∞ f→ WE.WB univ 1 m C f→
      A.WB 1 m (D*C) (zmI (i:M) (A.outer i) f):=by
  classical
  let e:=(EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let K:ℝ:=max 1 ‖e‖ ^ m
  have hK:0≤ K:=pow_nonneg (le_max_of_le_left zero_le_one) _
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=Space) m
  refine ⟨D*K,mul_nonneg hD hK,?_⟩
  intro i f C hC hf hb
  have he:WE.WB univ 1 m (K*C) (f ∘ e):=by
    intro j hj x hx
    rw [iteratedFDerivWithin_univ,e.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
    simp only [one_pow,one_mul]
    have hnorm:=(iteratedFDeriv ℝ j f (e x)).norm_compContinuousLinearMap_le
      (fun _=>e)
    have hp:‖e‖^j≤ K:=by
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖e‖) _).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖e‖) hj)
    have hv:=hb j hj (e x) (mem_univ _)
    simp only [iteratedFDerivWithin_univ,one_pow,one_mul] at hv
    calc
      _≤ ‖iteratedFDeriv ℝ j f (e x)‖ * ∏ _:Fin j,‖e‖ :=hnorm
      _=‖iteratedFDeriv ℝ j f (e x)‖ * ‖e‖^j:=by simp
      _≤ C*K:=mul_le_mul hv hp (pow_nonneg (norm_nonneg _) _) hC
      _=K*C:=mul_comm _ _
  have hr:=hd (fun k=>if k=i then f ∘ e else 0) 1 (K*C)
    zero_lt_one le_rfl (mul_nonneg hK hC)
    (fun k=>by split_ifs; exact hf.comp e.contDiff; exact contDiff_const)
    (fun k=>by split_ifs; exact he; exact (zdF univ 1 m).mono_const (mul_nonneg hK hC))
  have heq:(∑ k:A.centers,restore (k:M) (A.outer k)
      (if k=i then f ∘ e else 0))=zmI (i:M) (A.outer i) f:=by
    funext p
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [zmI,e]
    · intro j _ hji
      simp [hji,restore]
    · simp
  rw [heq] at hr
  simpa only [mul_assoc] using hr
end SmoothingAtlas
end SR.FS
end
section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZyE {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    ∃ D:ℝ,0≤ D∧ ∀ (P:Finset M) (c:P→ A.centers) (r:P→ ℝ) (η:ℝ),
      0 < η→ η≤ 1→ (∀ p,A.weight (c p) p≠ 0)→
      (∀ p,0 < r p∧r p≤ η)→
      (∀ p,closedBall (chartAt Plane (c p:M) p) (r p) ⊆ (chartAt Plane (c p:M)).target)→
      (Pairwise fun p q:P=>Disjoint
        ((chartAt Plane (c p:M)).symm '' closedBall (chartAt Plane (c p:M) p) (r p))
        ((chartAt Plane (c q:M)).symm '' closedBall (chartAt Plane (c q:M) q) (r q)))→
      A.WB 1 1 (D*η) (A.zqa P c r F)∧
      A.WB 1 2 D (A.zqa P c r F):=by
  classical
  obtain ⟨K,hK,hKB⟩:=A.ZWp hF hunit
  obtain ⟨C,hC,hCB⟩:=ZQl K hK
  obtain ⟨D₁,hD₁,h₁⟩:=A.ZfM 1
  obtain ⟨D₂,hD₂,h₂⟩:=A.ZfM 2
  refine ⟨(D₁+D₂)*C,by positivity,?_⟩
  intro P c r η hη hη1 hc hr ht hd
  let q (p:P):=zh7
    (zkd (A.zkD (c p) F) (chartAt Plane (c p:M) p))
    (chartAt Plane (c p:M) p) (r p)
  let Q (p:P):=zmI (c p:M) (A.outer (c p)) (q p)
  have hQs (p:P):ContMDiff pM sM ∞ (Q p):=
    zWb _ (A.outer_smooth _) (by simpa only [chart_source]
      using (A.outer_support (c p))) (zxH _ _ _)
  have hQd:(↑(Finset.univ:Finset P):Set P).Pairwise
      fun p q=>Disjoint (tsupport (Q p)) (tsupport (Q q)):=by
    intro p _ q _ hpq
    exact (hd hpq).mono
      (zKH _ _ (isCompact_closedBall _ _) (ht p)
        (zGA _ _ (hr p).1))
      (zKH _ _ (isCompact_closedBall _ _) (ht q)
        (zGA _ _ (hr q).1))
  have hbud (p:P):=hCB _ (hKB (c p) p (hc p)) (chartAt Plane (c p:M) p) (r p) (hr p).1 ((hr p).2.trans hη1)
  have hsum:A.zqa P c r F= ∑ p:P,Q p:=by
    funext x
    simp only [Finset.sum_apply]
    rfl
  rw [hsum]
  constructor
  · apply A.zVS Finset.univ Q (fun p _=>hQs p) hQd
      (mul_nonneg (mul_nonneg (add_nonneg hD₁ hD₂) hC) hη.le)
    intro p _ i
    apply (h₁ (c p) (q p) (C*r p) (mul_nonneg hC (hr p).1.le)
      (zxH _ _ _) (hbud p).1 i).mono_const
    calc
      D₁*(C*r p)≤ D₁*(C*η):=by gcongr; exact (hr p).2
      _≤ ((D₁+D₂)*C)*η:=by nlinarith [mul_nonneg hD₂ (mul_nonneg hC hη.le)]
  · apply A.zVS Finset.univ Q (fun p _=>hQs p) hQd
      (mul_nonneg (add_nonneg hD₁ hD₂) hC)
    intro p _ i
    apply (h₂ (c p) (q p) C hC (zxH _ _ _) (hbud p).2 i).mono_const
    nlinarith [mul_nonneg hD₂ hC]
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZyB {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    ∃ D:ℝ,0≤ D∧ ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (c:P→ A.centers) (Q:M→ Space),
        (∀ p,A.weight (c p) p≠ 0)∧ContMDiff pM sM ∞ Q∧
        A.WB 1 1 ε Q∧A.WB 1 2 D Q∧
        let G:=zdr ∘ (F+Q)
        ∀ p:P,G p=F p∧
          fderiv ℝ (G ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)=
            fderiv ℝ (F ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (c p:M)).symm)
            (chartAt Plane (c p:M) p) v w=0:=by
  classical
  obtain ⟨D,hD,hbudget⟩:=A.ZyE hF hunit
  refine ⟨D,hD,?_⟩
  intro P ε hε
  choose c hc using fun p:P=>A.zut (p:M)
  have hcn (p:P):A.weight (c p) p≠ 0:=A.zyf (c p) (hc p)
  let U (p:P):Set M:={x | A.weight (c p) x≠ 0}
  have hU (p:P):IsOpen (U p):=isOpen_ne_fun (A.weight_smooth (c p)).continuous continuous_const
  have hpU (p:P):(p:M)∈ U p:=hcn p
  let η:=min 1 (ε/(D+1))
  have hη:0 < η:=lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1:η≤ 1:=min_le_left _ _
  have hDη:D*η≤ ε:=by
    have hm:=min_le_right (1:ℝ) (ε/(D+1))
    have hh:(D+1)*η≤ ε:=by
      simpa only [mul_comm] using (le_div_iff₀ (by positivity:0 < D+1)).mp hm
    nlinarith
  obtain ⟨r,hr,hdisj⟩:=Zyt P
    (fun p=>chartAt Plane (c p:M))
    (fun p=>by simpa only [chart_source] using (A.weight_support (c p) (subset_tsupport _ (hcn p))))
    U hU hpU hη
  have ht (p:P):closedBall (chartAt Plane (c p:M) p) (r p) ⊆
      (chartAt Plane (c p:M)).target:=fun _ hx=>(hr p).2.2 hx |>.1
  obtain ⟨hb1,hb2⟩:=hbudget P c r η hη hη1 hcn
    (fun p=>⟨(hr p).1,(hr p).2.1.le⟩) ht hdisj
  refine ⟨c,A.zqa P c r F,hcn,
    A.ZxT P c r F,?_,hb2,?_⟩
  · exact fun i=>(hb1 i).mono_const hDη
  · exact A.ZxS P c r F hF hunit hcn
      (fun p=>(hr p).1) ht hdisj
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLk {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ D:ℝ,0≤ D∧ ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (c:P→ A.centers) (G:M→ Space),
        (∀ p,A.weight (c p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM G p))∧
        A.WB 1 1 ε (G-F)∧A.WB 1 2 D G∧
        ∀ p:P,G p=F p∧
          fderiv ℝ (G ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)=
            fderiv ℝ (F ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (c p:M)).symm)
            (chartAt Plane (c p:M) p) v w=0:=by
  obtain ⟨Dq,hDq,hprep⟩:=A.ZyB hF hunit
  obtain ⟨Cf,hCf,hFb⟩:=A.zK1 2 hF
  let C:=max 1 (Cf+Dq)
  have hC:1≤ C:=le_max_left _ _
  obtain ⟨D,hD,hDb⟩:=A.ZM6 C hC
  obtain ⟨εi,hεi,hIi⟩:=A.ZXF hF hImm
  refine ⟨D,hD,?_⟩
  intro P ε hε
  obtain ⟨δ,hδ,hstable⟩:=A.ZM5 hF hunit (lt_min hε hεi)
  obtain ⟨c,Q,hc,hQ,hQ1,hQ2,hjets⟩:=hprep P δ hδ
  obtain ⟨hnorm,hclose⟩:=hstable Q hQ hQ1
  let G:=zdr ∘ (F+Q)
  have hG:ContMDiff pM sM ∞ G:=ZM7 (hF.add hQ) hnorm
  have hunitG (p:M):‖G p‖ =1:=by
    have hn:F p+Q p≠ 0:=by
      intro hz
      have:=hnorm p
      norm_num [hz] at this
    change ‖‖F p+Q p‖⁻¹ • (F p+Q p)‖ =1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hHbound:A.WB 1 2 C (F+Q):=by
    intro i
    have hb:=(hFb i).add uniqueDiffOn_univ zero_le_one
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hQ).contDiffOn (hQ2 i)
    have he:(fun x=>localize (i:M) (A.weight i) F x+localize (i:M) (A.weight i) Q x)=
        localize (i:M) (A.weight i) (F+Q):=(zwS _ _ _ _).symm
    rw [he] at hb
    exact hb.mono_const (le_max_right _ _)
  refine ⟨c,G,hc,hG,hunitG,?_,?_,hDb (F+Q) (hF.add hQ) hnorm hHbound,hjets⟩
  · exact hIi G hG (fun i=>(hclose i).mono_const (min_le_right _ _))
  · exact fun i=>(hclose i).mono_const (min_le_left _ _)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zHz (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ D c:ℝ,0≤ D∧0 < c∧ ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (a:P→ A.centers) (G:M→ Space),
        (∀ p,A.weight (a p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM G p))∧
        A.WB 1 1 ε (G-F)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ zcy G p v v)∧
        ∀ p:P,G p=F p∧
          fderiv ℝ (G ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)=
            fderiv ℝ (F ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (a p:M)).symm)
            (chartAt Plane (a p:M) p) v w=0:=by
  obtain ⟨D,hD,hprep⟩:=A.ZLk hF hunit hImm
  obtain ⟨δ,c,hδ,hc,hlower⟩:=A.ZVF g hF hImm
  refine ⟨D,c,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hI,hclose,hC,hflat⟩:=hprep P (min ε δ) (lt_min hε hδ)
  exact ⟨a,G,ha,hG,hu,hI,fun i=>(hclose i).mono_const (min_le_left _ _),hC,
    hlower G hG (fun i=>(hclose i).mono_const (min_le_right _ _)),hflat⟩
end SmoothingAtlas
end SR.FS
end
section
open Manifold
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
lemma ZR1
    (hW:zex.zvE M):
    ∃ f:M→ zex.zgD,
      ContMDiff pM 𝓘(ℝ,zex.zgD) ∞ f∧
      ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,zex.zgD) f p):=by
  obtain ⟨f,hf,hI⟩:=hW
  obtain ⟨A⟩:=exists_smoothingAtlas (M:=M)
  exact A.ZRQ hf hI
lemma zMn (g:SmoothMetric M)
    (hW:zex.zvE M):
    ∃ G:M→ Space,ContMDiff pM sM ∞ G∧
      (∀ p,‖G p‖ =1)∧
      (∀ p,Function.Injective (mfderiv pM sM G p))∧
      Nonempty (zaI g G):=by
  obtain ⟨f,hf,hI⟩:=ZR1 hW
  exact ZE5 g hf hI
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zct.const_smul {F:M→ Space} (n:zct F)
    (hF:ContMDiff pM sM ∞ F) (r:ℝ):zct (r • F) where
  vector:=n.vector
  smooth:=n.smooth
  unit:=n.unit
  normal p v:=by
    have hd:=const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) r
    change inner ℝ (show Space from mfderiv pM sM (r • F) p v) (n.vector p)=0
    rw [hd]
    change inner ℝ (r • (show Space from mfderiv pM sM F p v)) (n.vector p)=0
    rw [real_inner_smul_left,n.normal,mul_zero]
namespace FS
open zcR
variable [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
lemma XIm (g:SmoothMetric M)
    (hW:zex.zvE M):
    ∃ (I:M→ Space) (A:SmoothingAtlas M) (r D c:ℝ),
      ContMDiff pM sM ∞ I∧(∀ p,‖I p‖ =1)∧
      0 < r∧0≤ D∧0 < c∧
      ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (a:P→ A.centers) (G:M→ Space) (n:zct (r • G)),
        (∀ p,A.weight (a p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM (r • G) p))∧
        n.vector=(fun p=> -G p)∧
        A.WB 1 1 ε (G-I)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ zcy G p v v)∧
        (∀ p v,zcy (r • G) p v v≤ (1/2:ℝ)*g.inner p v v)∧
        ∀ p:P,G p=I p∧
          fderiv ℝ (G ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)=
            fderiv ℝ (I ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (a p:M)).symm)
            (chartAt Plane (a p:M) p) v w=0:=by
  obtain ⟨I,hI,hunit,hImm,⟨data⟩⟩:=zMn g hW
  let A:=data.A
  obtain ⟨D,c,hD,hc,hprep⟩:=A.zHz g hI hunit hImm
  obtain ⟨r,hr,hshort⟩:=A.ZVT g hD
  refine ⟨I,A,r,D,c,hI,hunit,hr,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩:=hprep P ε hε
  let n:=(zGQ hG hu).const_smul hG r
  have hscaled: ∀ p,Function.Injective (mfderiv pM sM (r • G) p):=by
    intro p v w h
    have hd:=const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he:=congrArg (fun z:Space=>r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv pM sM G p v))=
      r⁻¹ • (r • (mfderiv pM sM G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hbound,hlower,
    hshort G hG (fun i=>(hbound i).zaH (by omega)),hflat⟩
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Matrix
namespace SR
open SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zgw {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hunit: ∀ p,‖G p‖ =1)
    {r:ℝ} (hr:0 < r)
    (hI: ∀ p,Function.Injective (mfderiv pM sM (r • G) p))
    (p:M) {v:SM.Base} (hv:v≠ 0):
    0 < zaf (zaG (r • G) p) v v (zbd p) ⬝ᵥ
        sC (-G p)∧
      zaf (zaG (r • G) p) v v (zbd p)≠ 0∧
      normalize (zaf (zaG (r • G) p) v v (zbd p))≠
        -sC (-G p):=by
  have hs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hR: ∀ y,zaG (r • G) p y ⬝ᵥ zaG (r • G) p y=r^2:=by
    intro y
    simp only [zaG,Function.comp_apply,Pi.smul_apply,zeQ]
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  have hn:r⁻¹ • (-zaG (r • G) p (zbd p))=
      sC (-G p):=by
    rw [ZrE,Pi.smul_apply,map_smul,map_neg,smul_neg,smul_smul,
      inv_mul_cancel₀ hr.ne',one_smul]
  have hh:=zTE (zhJ p)
    (zpX hs p) hR hr (zzb p)
    (zJO hs p (hI p)) hv
  simpa only [hn] using hh
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEv:NormedAddCommGroup TF:=inferInstance
local instance XEw:NormedSpace ℝ TF:=inferInstance
local instance XEt: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XEu: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XEx (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XEy (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zQf (g:SmoothMetric M) {C ε:ℝ}
    (hC:0≤ C) (hε:0 < ε):
    ∃ r:ℝ,0 < r∧r≤ 1∧
      ∀ F:M→ Space,ContMDiff pM sM ∞ F→
        A.WB 1 2 C F→
        A.TW 1 1 ε (zaA (r • F))∧
        ∀ p v,zcy (r • F) p v v≤ (1/2:ℝ)*g.inner p v v:=by
  obtain ⟨E,hE,hbound⟩:=A.zQa hC 1
  obtain ⟨D,hD,hupper⟩:=A.Zh8 g hC
  let a:=min 1 (min (ε/(E+1)) (1/(2*(D+1))))
  have ha:0 < a:=lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let r:=Real.sqrt a
  have hr:0 < r:=Real.sqrt_pos.mpr ha
  have hr2:r^2=a:=Real.sq_sqrt ha.le
  have hr1:r≤ 1:=by
    have:r^2≤ 1:=hr2 ▸ min_le_left _ _
    nlinarith
  have hsmall:r^2*E≤ ε:=by
    have hs:r^2≤ ε/(E+1):=hr2 ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hh:=(le_div_iff₀ (by positivity:0 < E+1)).mp hs
    nlinarith [sq_nonneg r]
  have hshort:r^2*D≤ (1/2:ℝ):=by
    have hs:r^2≤ 1/(2*(D+1)):=hr2 ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hh:=(le_div_iff₀ (by positivity:0 < 2*(D+1))).mp hs
    nlinarith [sq_nonneg r]
  refine ⟨r,hr,hr1,?_⟩
  intro F hF hb
  constructor
  · rw [zr9 hF]
    have hs:=A.ziV (A.zgL hF)
      (hbound F hF hb) (r^2)
    intro i
    apply (hs i).mono_const
    simpa only [abs_of_nonneg (sq_nonneg r)] using hsmall
  · intro p v
    have he:=congrArg (fun T: ∀ p:M,CT p=>T p v v)
      (zr9 hF r)
    change zcy (r • F) p v v=r^2*zcy F p v v at he
    rw [he]
    have hu:=hupper F hF (fun i=>(hb i).zaH (by omega)) p v
    have hg:0≤ g.inner p v v:=by
      by_cases hv:v=0
      · simp [hv]
      · exact (g.pos p v hv).le
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg r)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hshort hg)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
lemma XEA (g:SmoothMetric M)
    (hW:zex.zvE M) {η:ℝ} (hη:0 < η):
    ∃ (I:M→ Space) (A:SmoothingAtlas M) (r D c:ℝ),
      ContMDiff pM sM ∞ I∧(∀ p,‖I p‖ =1)∧
      0 < r∧r≤ 1∧0≤ D∧0 < c∧
      ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (a:P→ A.centers) (G:M→ Space) (n:zct (r • G)),
        (∀ p,A.weight (a p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM (r • G) p))∧
        n.vector=(fun p=> -G p)∧
        A.WB 1 1 ε (G-I)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ zcy G p v v)∧
        A.TW 1 1 η (zaA (r • G))∧
        (∀ p v,zcy (r • G) p v v≤ (1/2:ℝ)*g.inner p v v)∧
        ∀ p:P,G p=I p∧
          fderiv ℝ (G ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)=
            fderiv ℝ (I ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (a p:M)).symm)
            (chartAt Plane (a p:M) p) v w=0:=by
  obtain ⟨I,hI,hunit,hImm,⟨data⟩⟩:=zMn g hW
  let A:=data.A
  obtain ⟨D,c,hD,hc,hprep⟩:=A.zHz g hI hunit hImm
  obtain ⟨r,hr,hr1,hsmall⟩:=A.zQf g hD hη
  refine ⟨I,A,r,D,c,hI,hunit,hr,hr1,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩:=hprep P ε hε
  let n:=(zGQ hG hu).const_smul hG r
  have hscaled: ∀ p,Function.Injective (mfderiv pM sM (r • G) p):=by
    intro p v w h
    have hd:=const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he:=congrArg (fun z:Space=>r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv pM sM G p v))=
      r⁻¹ • (r • (mfderiv pM sM G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hbound,hlower,
    (hsmall G hG hbound).1,(hsmall G hG hbound).2,hflat⟩
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZRr (g:SmoothMetric M) {I:M→ Space}
    (hI:ContMDiff pM sM ∞ I) (hunit: ∀ p,‖I p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM I p))
    {η:ℝ} (hη:0 < η):
    ∃ r D c:ℝ,
      0 < r∧r≤ 1∧0≤ D∧0 < c∧
      ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (a:P→ A.centers) (G:M→ Space) (n:zct (r • G)),
        (∀ p,A.weight (a p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM (r • G) p))∧
        n.vector=(fun p=> -G p)∧
        A.WB 1 1 ε (G-I)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ zcy G p v v)∧
        A.TW 1 1 η (zaA (r • G))∧
        (∀ p v,zcy (r • G) p v v≤ (1/2:ℝ)*g.inner p v v)∧
        ∀ p:P,G p=I p∧
          fderiv ℝ (G ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)=
            fderiv ℝ (I ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (a p:M)).symm)
            (chartAt Plane (a p:M) p) v w=0:=by
  obtain ⟨D,c,hD,hc,hprep⟩:=A.zHz g hI hunit hImm
  obtain ⟨r,hr,hr1,hsmall⟩:=A.zQf g hD hη
  refine ⟨r,D,c,hr,hr1,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩:=hprep P ε hε
  let n:=(zGQ hG hu).const_smul hG r
  have hscaled: ∀ p,Function.Injective (mfderiv pM sM (r • G) p):=by
    intro p v w h
    have hd:=const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he:=congrArg (fun z:Space=>r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv pM sM G p v))=
      r⁻¹ • (r • (mfderiv pM sM G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hbound,hlower,
    (hsmall G hG hbound).1,(hsmall G hG hbound).2,hflat⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace SR.FS
open SM RM zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLi {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) {r:ℝ} (hr:r≠ 0)
    (hI: ∀ p,Function.Injective (mfderiv pM sM (r • G) p))
    (i:A.centers) {p:M} (hp:A.weight i p≠ 0)
    (hflat: ∀ v w,zdk (G ∘ (chartAt Plane (i:M)).symm)
      (chartAt Plane (i:M) p) v w=0) (v w:SM.Base):
    zaf (zaG (r • G) (i:M)) v w (ccV (i:M) p)=
      (r⁻¹*(zaa v (zaG (r • G) (i:M)) (ccV (i:M) p) ⬝ᵥ
        zaa w (zaG (r • G) (i:M)) (ccV (i:M) p))) •
          sC (-G p):=by
  let F:=A.zkD i G
  let x:=ccV (i:M) p
  have hx:za9.symm x=chartAt Plane (i:M) p:=by
    simp [x,zzd,ziE]
  have he:=A.zKF i G hp
  have hf:ContDiff ℝ ∞ F:=A.zKG i hG
  have hflatF: ∀ a b,zdk F (za9.symm x) a b=0:=by
    intro a b
    rw [hx]
    exact (Zgv he a b).trans (hflat a b)
  have hs:ziw F r=ᶠ[𝓝 x] zaG (r • G) (i:M):=by
    have ht:Tendsto za9.symm (𝓝 x) (𝓝 (chartAt Plane (i:M) p)):=by
      rw [← hx]
      exact za9.symm.continuous.continuousAt.tendsto
    filter_upwards [he.comp_tendsto ht] with y hy
    simp only [ziw,zaG,Function.comp_apply,Pi.smul_apply]
    change F (za9.symm y)=_ at hy
    dsimp only [F]
    dsimp only [F] at hy
    rw [hy]
    rfl
  have hscaled:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hps:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hD:=zfX _
    (ztL hscaled hI (i:M)
      (by rw [← zjr]; exact (ccV (i:M)).map_source hps))
  have hD':NF.gramDet (zaa dx (ziw F r) x)
      (zaa dy (ziw F r) x)≠ 0:=by
    rw [(zfI hs dx).eq_of_nhds,(zfI hs dy).eq_of_nhds]
    exact hD
  have hvalue:F (za9.symm x)=G p:=by
    dsimp only [F]
    rw [hx,he.eq_of_nhds]
    exact congrArg G ((chartAt Plane (i:M)).left_inv (by simpa only [zcD] using hps))
  have hh:=zGC hf hr x hflatF hD' v w
  rw [(zjC hs v w).eq_of_nhds,
    (zfI hs v).eq_of_nhds,
    (zfI hs w).eq_of_nhds,hvalue] at hh
  exact hh
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZM4 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (q p a:M) (haq:a∈ (ccV q).source)
    (hap:a∈ (ccV p).source)
    (hD:NF.gramDet (zaa dx (zaG F q) (ccV q a))
      (zaa dy (zaG F q) (ccV q a))≠ 0)
    (n:RVec 4) (r:ℝ)
    (hB: ∀ v w,zaf (zaG F q) v w (ccV q a)=
      (r⁻¹*(zaa v (zaG F q) (ccV q a) ⬝ᵥ
        zaa w (zaG F q) (ccV q a))) • n)
    (v w:Base):
    zaf (zaG F p) v w (ccV p a)=
      (r⁻¹*(zaa v (zaG F p) (ccV p a) ⬝ᵥ
        zaa w (zaG F p) (ccV p a))) • n:=by
  have hx:=znM q p hap haq
  have he:=zwh q p hap
  have ht:zbL q p (ccV p a)∈ zeA q:=by
    rw [he,← zjr]
    exact (ccV q).map_source haq
  have hb:=ZMi (zbL q p).open_source
    (zhJ q) (zpX hF q)
    (zi0 q p) hx ht
    (by simpa only [he] using hD) (zzk q p hx) n r
    (by simpa only [he] using hB) v w
  have hg:=zJQ F q p hx
  rw [(zjC hg v w).eq_of_nhds,
    (zfI hg v).eq_of_nhds,
    (zfI hg w).eq_of_nhds] at hb
  exact hb
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace SR.FS
open SM RM zcR VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zdc {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hunit: ∀ p,‖G p‖ =1)
    {r:ℝ} (hr:0 < r)
    (hI: ∀ p,Function.Injective (mfderiv pM sM (r • G) p))
    (i:A.centers) {p:M} (hp:A.weight i p≠ 0)
    (hflat: ∀ v w,zdk (G ∘ (chartAt Plane (i:M)).symm)
      (chartAt Plane (i:M) p) v w=0)
    (q:M) (hq:p∈ (ccV q).source):
    (∀ v w,zaf (zaG (r • G) q) v w (ccV q p)=
      (r⁻¹*(zaa v (zaG (r • G) q) (ccV q p) ⬝ᵥ
        zaa w (zaG (r • G) q) (ccV q p))) • sC (-G p))∧
    zcu (zaq (zaG (r • G) q) dx dx)
      (zaq (zaG (r • G) q) dx dy)
      (zaq (zaG (r • G) q) dy dy) (ccV q p)=(r⁻¹)^2∧
    ∀ v w:Base,v≠ 0→ w≠ 0→
      0 < zbs (zaG (r • G) q) v w (ccV q p)
        (zcu (zaq (zaG (r • G) q) dx dx)
          (zaq (zaG (r • G) q) dx dy)
          (zaq (zaG (r • G) q) dy dy) (ccV q p)):=by
  have hs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hi:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hdi:=ztL hs hI (i:M)
    (by rw [← zjr]; exact (ccV (i:M)).map_source hi)
  have hrad:=A.ZLi hG hr.ne' hI i hp hflat
  have hB:=ZM4 hs (i:M) q p hi hq
    (zfX _ hdi) (sC (-G p)) r hrad
  have hdom:ccV q p∈ zeA q:=by
    rw [← zjr]
    exact (ccV q).map_source hq
  have hImm:=ztL hs hI q hdom
  have hD:=zfX _ hImm
  have hn:sC (-G p) ⬝ᵥ sC (-G p)=1:=by
    rw [zeQ,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  refine ⟨hB,zUq (zhJ q)
    (zpX hs q) hdom _ hn hD hB,?_⟩
  intro v w hv hw
  apply ZHn (zhJ q)
    (zpX hs q) hdom v w _ hr hn hD hB
  · intro hz
    exact hv (hImm (by simpa only [zaa,map_zero] using hz))
  · intro hz
    exact hw (hImm (by simpa only [zaa,map_zero] using hz))
end SmoothingAtlas
end SR.FS
end
end OAI
end


section
open OAI.SR OAI.SR.FS
open scoped Topology
open Filter
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (I₂ I₄)
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    (∃ f : M → EuclideanSpace ℝ (Fin 3), ContMDiff I₂ 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f ∧ ∀ x, Function.Injective (mfderiv I₂ 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f x)) → ∃ I : M → Space, ContMDiff I₂ I₄ ∞ I ∧ (∀ x, ‖I x‖ = 1) ∧
     ∀ x, Function.Injective (mfderiv I₂ I₄ I x)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    (∀ (p:M) (w:M → ℝ), ContMDiff I₂ 𝓘(ℝ) ∞ w → ∀ a b : ℝ,
     zbU p a ⊆ (ccV p).target → b^2 < a^2 →
     ContMDiff I₂ 𝓘(ℝ) ∞ (zd5 p w a b)) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F →
     (∀ p v, zcy F p v v ≤ (1/2:ℝ)*g.inner p v v) →
     ∃ h:SmoothMetric M, ∀ p v w, h.inner p v w = g.inner p v w - zcy F p v w) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F → ∀ r:ℝ, ContMDiff I₂ I₄ ∞ (r • F)) →
    (∀ (F:M → Space) (D r:ℝ), ContMDiff I₂ I₄ ∞ F →
     A.WB 1 2 D F → A.WB 1 2 (|r| * D) (r • F)) →
    (∀ (F:M → Space) (a b:ℝ), a ≤ b → A.WB 1 1 a F → A.WB 1 1 b F) →
    (∀ (n m:ℕ) (T:Type) (e:Fin m ≃ T) (k:Fin n) (u:T),
     (finProdFinEquiv (k,e.symm u)).divNat = k ∧ e (finProdFinEquiv (k,e.symm u)).modNat = u) →
    (∀ (p:M) (w:M → ℝ) (a b:ℝ), tsupport (zd5 p w a b) ⊆ tsupport w) →
    ((∃ f : M → EuclideanSpace ℝ (Fin 3), ContMDiff I₂ 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f ∧ ∀ x, Function.Injective (mfderiv I₂ 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f x)) → ∃ I : M → Space, ContMDiff I₂ I₄ ∞ I ∧ (∀ x, ‖I x‖ = 1) ∧
     ∀ x, Function.Injective (mfderiv I₂ I₄ I x)) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 p3 p4 p5 p6 p7 p8 => h M g A p2 p3 p4 p5 p6 p7 p8 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
