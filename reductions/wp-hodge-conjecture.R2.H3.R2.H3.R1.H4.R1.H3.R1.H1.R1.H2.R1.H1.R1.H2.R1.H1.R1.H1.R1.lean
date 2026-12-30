import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-!
# From a marked graph to resolution over a smooth fibre

The geometric input refers solely to a connected smooth fibre of a
projective incidence locus. It asks for local analytic inverses on the
incidence locus through that fibre. No derivative rank condition on the
family projection and no transverse curves are requested.

Local regular formulas on the source give analytic ambient extensions
and identify the marked fibre as an embedded graph. A simultaneous
field germ through every tuple, projected to the two projective factors,
gives the needed transverse curve without any implicit assumption about
the Jacobian of the total incidence equations.
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- Resolution of a projective family preserving a marked smooth fibre. -/
def H1 : Prop :=
  ∀ (s n j : ℕ) (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t →
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  let B := HSpace s × HSpace n
  ∀ (Q : MvPolynomial Bool L) (T : Set (MvPolynomial D L)),
  let q := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q
  let C := fun u b => {x : B | ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ (projPt z, projPt w) = x ∧
    ∀ P ∈ T, eval₂Hom (algebraMap L ℂ)
      (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) P = 0}
  q t a = 0 → deriv (q t) a ≠ 0 →
  (∀ P ∈ T, ∃ e, P.IsHomogeneous e) →
  (∀ x : D → ℂ, (∀ P ∈ T, eval₂Hom (algebraMap L ℂ) x P = 0) →
    ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) →
  IsConnected (C t a) →
  (∀ x ∈ C t a, ∃ (d : HChartSpace j) (g : HChartSpace j → B),
    g d = x ∧ ContDiffAt ℝ ω g d ∧ Function.Injective (fderiv ℝ g d) ∧
    (∀ᶠ v in 𝓝 d, g v ∈ C t a) ∧ (∀ W ∈ 𝓝 d, ∀ᶠ y in 𝓝[C t a] x, y ∈ g '' W)) →
  ∀ U ∈ 𝓝 t, ∀ W ∈ 𝓝 a,
  ∃ (m : ℕ) (M : Set (HSpace m)) (F : HSpace m → HSpace n),
  SmoothProj m (j+1) M ∧
  (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
    ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)) ∧
  ∃ (i : B → HSpace m) (p : HSpace m → ℂ), ∀ x ∈ C t a,
  ContDiffAt ℝ ω p (i x) ∧
  (∀ᶠ y in 𝓝[M] (i x), ∃ b z, p y ∈ U ∧ b ∈ W ∧ q (p y) b = 0 ∧ (z,F y) ∈ C (p y) b) ∧
  ∃ r : ℂ × ℂ × B → HSpace m, ContDiffAt ℝ ω r (t,a,x) ∧
  (∀ᶠ y in 𝓝[C t a] x, r (t,a,y) = i y) ∧
  ∀ᶠ y in 𝓝 (t,a,x), q y.1 y.2.1 = 0 → y.2.2 ∈ C y.1 y.2.1 →
    r y ∈ M ∧ p (r y) = y.1 ∧ F (r y) = y.2.2.2

/-- Real analytic graph charts from regular projective formulas. -/
def H2 : Prop :=
  ∀ (s n j : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
  SmoothProj s j Z →
  (∀ z : Fin (s+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = G (projPt w)) →
  let B := HSpace s × HSpace n
  let C := (fun x => (x,G x)) '' Z
  (∀ x ∈ Z, (∃ w, w ≠ 0 ∧ projPt w = G x) ∧
    ∃ r : HSpace s → HSpace n, ContDiffAt ℝ ω r x ∧
      ∀ᶠ y in 𝓝[Z] x, r y = G y) ∧
  IsConnected C ∧
  ∀ x ∈ C, ∃ (d : HChartSpace j) (g : HChartSpace j → B),
    g d = x ∧ ContDiffAt ℝ ω g d ∧ Function.Injective (fderiv ℝ g d) ∧
    (∀ᶠ v in 𝓝 d, g v ∈ C) ∧ (∀ W ∈ 𝓝 d, ∀ᶠ y in 𝓝[C] x, y ∈ g '' W)

/-- A germ of a section through every point above a transcendental value. -/
def H3 : Prop :=
  ∀ (s n : ℕ) (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t →
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  let B := HSpace s × HSpace n
  ∀ (Q : MvPolynomial Bool L) (T : Set (MvPolynomial D L)),
  let q := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q
  let C := fun u b => {x : B | ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ (projPt z, projPt w) = x ∧
    ∀ P ∈ T, eval₂Hom (algebraMap L ℂ)
      (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) P = 0}
  q t a = 0 →
  ∀ x ∈ C t a, ∃ l : ℂ → ℂ × B, l t = (a,x) ∧ DifferentiableAt ℝ l t ∧
    ∀ᶠ u in 𝓝 t, q u (l u).1 = 0 ∧ (l u).2 ∈ C u (l u).1

theorem main : H1 → H2 → H3 →
    OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro resolve graph arc s n j t a K L tr V D Q q hq dq U tu W aw T Z G R hom rankOne sz reg fibre
  let B := HSpace s × HSpace n
  let C := fun u b => {x : B | ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ (projPt z,projPt w) = x ∧ R u b z w}
  let J := fun x => (x,G x)
  obtain ⟨ext,connected,charts⟩ := graph s n j Z G sz reg
  have central : C t a = J '' Z := by
    ext x
    constructor
    · rintro ⟨z,w,nz,nw,rfl,h⟩
      obtain ⟨hz,eq⟩ := (fibre z nz w nw).mp h
      exact ⟨_,hz,Prod.ext rfl eq.symm⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨_,_,descr⟩ := sz.1
      obtain ⟨z,nz,rfl,_⟩ := (descr _).mp hx
      obtain ⟨w,nw,eq⟩ := (ext _ hx).1
      exact ⟨z,w,nz,nw,Prod.ext rfl eq,(fibre _ nz _ nw).mpr ⟨hx,eq⟩⟩
  obtain ⟨m,M,F,sm,rows,i,p,sections⟩ := resolve s n j t a K L tr Q T hq dq hom rankOne
    (show IsConnected (C t a) from central.symm ▸ connected)
    (by have e : C t a = (fun x => (x,G x)) '' Z := central; rw [← e] at charts; exact charts) U tu W aw
  let N := {y | y ∈ M ∧ ∃ b z, p y ∈ U ∧ b ∈ W ∧ q (p y) b = 0 ∧ (z,F y) ∈ C (p y) b}
  have mem (x) (hx : x ∈ Z) : J x ∈ C t a := central.symm ▸ mem_image_of_mem J hx
  have facts (x) (hx : x ∈ Z) : i (J x) ∈ N ∧ p (i (J x)) = t ∧ F (i (J x)) = G x := by
    obtain ⟨_,_,r,_,agree,near⟩ := sections _ (mem x hx)
    have eq := agree.self_of_nhdsWithin (mem _ hx)
    have h := near.self_of_nhds hq (mem x hx)
    rw [eq] at h
    exact ⟨⟨h.1,a,x,(show p (i (J x)) ∈ U by rw [h.2.1]; exact mem_of_mem_nhds tu),mem_of_mem_nhds aw,by rw [h.2.1]; exact hq,
      by rw [h.2.1,h.2.2]; exact mem x hx⟩,h.2⟩
  refine ⟨m,M,F,sm,rows,N,i ∘ J,p,fun _ h => h.1,fun x hx => (facts x hx).1,
    fun x hx => (facts x hx).2.1,fun x hx => (facts x hx).2.2,?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,r,dr,agree,_⟩ := sections _ (mem x hx)
    obtain ⟨f,df,he⟩ := (ext x hx).2
    let k := fun y => (t,a,y,f y)
    have dk : ContDiffAt ℝ ω k x :=
      contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_id.prodMk df))
    have eq : k x = (t,a,J x) := by simp [k,J,he.self_of_nhdsWithin hx]
    have ct : ContinuousAt J x := continuousAt_id.prodMk G.continuous.continuousAt
    have ret : Tendsto J (𝓝[Z] x) (𝓝[C t a] (J x)) :=
      ct.continuousWithinAt.tendsto_nhdsWithin (fun y hy => mem y hy)
    rw [← eq] at dr
    refine ⟨r ∘ k,dr.comp _ dk,eventually_nhdsWithin_iff.mp ?_⟩
    filter_upwards [ret.eventually agree,he] with y hy ey
    change i (J y) = r (t,a,y,f y)
    rw [ey]
    exact hy.symm
  · intro x hx
    obtain ⟨dp,nb,r,dr,agree,near⟩ := sections _ (mem x hx)
    obtain ⟨l,lt,dl,curve⟩ := arc s n t a K L tr Q T hq _ (mem x hx)
    let k := fun u => (u,l u)
    have dk : DifferentiableAt ℝ k t := differentiableAt_id.prodMk dl
    have eq : k t = (t,a,J x) := by simp [k,lt]
    rw [← eq] at dr near
    refine ⟨?_,dp,r ∘ k,(congrArg r eq).trans (agree.self_of_nhdsWithin (mem _ hx)),
      (dr.differentiableAt (by simp)).comp _ dk,?_⟩
    · exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin nb) (fun _ h => h)
    · filter_upwards [curve,dk.continuousAt.eventually near] with u hu h
      exact ⟨(h hu.1 hu.2).1,(h hu.1 hu.2).2.1⟩
  · rintro y ⟨_,b,v,pu,bw,qb,z,w,nz,nw,eq,h⟩
    exact ⟨b,z,w,pu,bw,qb,nz,nw,congrArg Prod.snd eq,h⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
