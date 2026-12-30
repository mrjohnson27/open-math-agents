import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1

-- Credit: @drdedge. Parent #405116. Cap convention of @William7743.
/-!
# Split off a purely homological pencil transfer

The first input is the ordinary hard Lefschetz predecessor in the
rational diagonal part. Its period functional need only agree with
integration on smooth cycles. The last input localizes a cap near
a section, with no Hodge condition. The middle input involves no
form and no diagonal class.

For the middle input the predicted identity holds after pushing to X.
On a resolution of a restricted pencil, fiber classes in homology map
into the image of cap with the fiber class by global invariant cycles
and nondegeneracy of the invariant pairing. Replacing that cap by the
ambient hyperplane cap costs a class supported on the fixed base.
The same correction accounts for components lying entirely over the
base, using strictness of weights for proper varieties. In the degree
range here, weak Lefschetz on the smooth infinity member lifts that
correction to a hyperplane cap there. Its contribution therefore
vanishes by the original invisibility hypothesis.

The exceptional set for the transfer depends on the entire map.
One cannot use a common set, as the inclusion of a pencil member shows.
-/

open OMA.S_wp_hodge_conjecture Set
open OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1
open scoped ContDiff BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1

/-- Lift by one power, without any pencil or exceptional parameters. -/
def H1 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ k : ℕ, k+1 ≤ j → j+2 < 2*(k+1) →
  let Pure := fun r (a : AmbientForm (HSpace n) (2*r)) =>
    (∀ l : ℕ, ContDiff ℝ l a) ∧
    (∀ (V : Set (HChartSpace (j+2))) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*r+1) → HChartSpace (j+2), extDeriv a (f y) (fun i => D (v i)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*r) → HChartSpace (j+2), a (f y) (fun i => D (z • v i)) =
        (z^r * (star z)^r) * a (f y) (fun i => D (v i))) ∧
    ∀ u, ChainIn X u → IsSmoothChain u → IsCycle u → ∃ q : ℚ, (q:ℂ) = period a u
  let cap := fun (θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
      let f : C(BarySimplex 2, BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      θ (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) 1)
  let Z := fun θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ =>
    ∀ c, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} c → θ (boundary 2 c) = 0
  ∀ a, Pure (k+1) a →
  ∃ b θ, Pure k b ∧ Z θ ∧
    ∃ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ,
      (∀ c, ChainIn X c → L (boundary (2*k) c) = 0) ∧
      (∀ u, ChainIn X u → IsSmoothChain u → IsCycle u → L u = period b u) ∧
      ∀ u, ChainIn X u → IsSmoothChain u → IsCycle u → L (cap θ u) = period a u

/-- Transfer all supported cycles, up to the fixed infinity member. -/
def H2 : Prop :=
  ∀ n j X, SmoothProj n (j+2) X →
  ∀ k : ℕ, k+1 ≤ j → j+2 < 2*(k+1) →
  let cap := fun (θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
      let r := fun {a : ℕ} (f : Fin (a+1) → Fin (2*k+3)) =>
        Finsupp.single (s.comp (⟨_root_.stdSimplex.map f,
          _root_.stdSimplex.continuous_map _⟩ : C(BarySimplex a, _))) (1 : ℚ)
      θ (r (a := 2) (fun i => ⟨i.val, by omega⟩)) •
        r (a := 2*k) (fun i => ⟨2+i.val, by omega⟩))
  ∀ θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
  (∀ c, ChainIn {x | ∃ z, z ≠ 0 ∧ projPt (n:=n) z = x} c → θ (boundary 2 c) = 0) →
  (∃ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
     ¬ ∃ c, ChainIn X c ∧ boundary (2*k) c = cap θ u) →
  ∃ (D : Set (HSpace n)) (A B : Fin (n+1) → ℂ),
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  D ⊆ X ∧ SmallSupport n (j+1) D ∧ SmoothProj n (j+1) D ∧
  (∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, SmoothProj n (j+1) (Y t)) ∧
  ∀ m M, ∀ (F : C(HSpace m,HSpace n)),
    SmoothProj m (j+1) M → MapsTo F M X →
    (∀ l : ℕ, ContDiff ℝ l F) →
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto X (d := j+2) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace (j+1), ∃ w : HChartSpace (j+2), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
    ∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E,
      ∀ u : Chain (2*k) (HSpace m), ChainIn (M ∩ F ⁻¹' Y t) u → IsSmoothChain u → IsCycle u →
      ∃ v w, ChainIn M v ∧ IsSmoothChain v ∧ IsCycle v ∧
        ChainIn D w ∧ IsSmoothChain w ∧ IsCycle w ∧
        ∃ c, ChainIn X c ∧ boundary (2*k) c =
          Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) u -
          (cap θ (Finsupp.mapDomain (fun s : Simplex (2*k+2) (HSpace m) => F.comp s) v) + cap θ w)

/-- A smooth representative of a cap on a given smooth section. -/
def H3 : Prop :=
  ∀ (n d k : ℕ) (X Y : Set (HSpace n)), SmoothProj n (d+1) X → SmoothProj n d Y →
  Y ⊆ X → ∀ l : Fin (n+1) → ℂ,
  (∀ x ∈ X \ Y, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ (∑ i, l i * z i) ≠ 0) →
  let cap := fun (θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
      let f : C(BarySimplex 2, BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      θ (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) 1)
  let Z := fun θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ =>
    ∀ c, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} c → θ (boundary 2 c) = 0
  ∀ θ, Z θ → ∀ u, ChainIn X u → IsCycle u →
  ∃ v, ChainIn Y v ∧ IsSmoothChain v ∧ IsCycle v ∧
    ∃ c, ChainIn X c ∧ boundary (2*k) c = cap θ u - v

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1.H2 := by
  intro lower sweep localize n j X sx k small high
  dsimp only
  intro a pa nz vanish
  obtain ⟨u,iu,su,zu,nu⟩ := nz
  obtain ⟨b,θ,pb,cl,L,closed,read,raise⟩ := lower n j X sx k small high a pa
  have alive := raise u iu su zu
  obtain ⟨D,A,B,sub,dim,sd,⟨E,fin,good⟩,transfer⟩ :=
    sweep n j X sx k small high θ cl ⟨u,iu,su,zu,by
      rintro ⟨c,ic,hc⟩
      exact nu (alive.symm.trans ((congrArg L hc.symm).trans (closed c ic)))⟩
  refine ⟨b,A,B,pb,⟨E,fin,?_⟩,?_⟩
  · intro t ht
    refine ⟨good t ht,?_⟩
    obtain ⟨v,iv,sv,zv,c,ic,hc⟩ :=
      localize n (j+1) k X _ sx (good t ht) (fun _ h => h.1) (fun i => A i - t * B i)
        (by
          intro x hx
          obtain ⟨_,_,proj⟩ := sx.1
          obtain ⟨z,hz,eq,_⟩ := (proj _).mp hx.1
          refine ⟨z,hz,eq,?_⟩
          intro e
          apply hx.2
          refine ⟨hx.1,z,hz,eq,?_⟩
          simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,sub_eq_zero] at e
          exact e) θ cl u iu zu
    refine ⟨v,iv,sv,zv,?_⟩
    have h := closed c ic
    rw [hc,map_sub,sub_eq_zero] at h
    have vx : ChainIn X v := fun s hs x => (iv s hs x).1
    rw [← read v vx sv zv,← h,alive]
    exact nu
  · intro m M F sm fm df tf no
    obtain ⟨J,fj,q⟩ := transfer m M F sm fm df tf
    refine ⟨J,fj,?_⟩
    rintro t ht ⟨x,ix,ss,zx,nx⟩
    obtain ⟨v,w,iv,sv,zv,iw,sw,zw,c,ic,hc⟩ := q t ht x ix ss zx
    have zero := closed c ic
    rw [hc,map_sub,map_add,sub_eq_zero] at zero
    have smooth := contDiff_infty.mpr df
    have ins {r : ℕ} (v : Chain r (HSpace m)) (h : ChainIn M v) :
        ChainIn X (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) v) := by
      intro s hs y
      obtain ⟨z,iz,e⟩ := OMA.R_wp_hodge_conjecture_R2_H3_R2.push_in F h s hs y
      rw [← e]
      exact fm iz
    have mx : ChainIn M x := fun s hs y => (ix s hs y).1
    have wx : ChainIn X w := fun s hs y => sub (iw s hs y)
    rw [read _ (ins x mx) (smooth_push (F := F) smooth ss)
          (OMA.R_wp_hodge_conjecture_R2_H3_R2.push_cycle F zx),
        raise _ (ins v iv) (smooth_push (F := F) smooth sv)
          (OMA.R_wp_hodge_conjecture_R2_H3_R2.push_cycle F zv),
        raise w wx sw zw,period_push (F := F) smooth ss,
        period_push (F := F) smooth sv] at zero
    apply nx
    refine zero.trans ?_
    rw [show period a w = 0 from by
      by_contra h
      exact vanish D sub dim sd ⟨w,iw,sw,zw,h⟩,add_zero]
    by_contra h
    exact no ⟨v,iv,sv,zv,h⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1
