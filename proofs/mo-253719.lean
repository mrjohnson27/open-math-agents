import OMAStatements.S_mo_253719
import Mathlib

-- Source: https://mathoverflow.net/questions/253719
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9291f4709d7d9fbc872a60b690e595c9ac98f9a9/proofs/mo-253719.lean
open OMA.S_mo_253719 in
theorem OMA.solution : type_of% @OMA.S_mo_253719.main := by
  intro Q _ _ R X hu hf hc ho
  -- A denominator change and an Ore product, independent of the chosen subring.
  have rescale {x z : X} {t : R} (e : x.val * t = z.val) (a : R) (q : Q) :
      q * (x.val : Q) = (a : Q) ↔ q * (z.val : Q) = (a*t : R) := by
    have ht : (t : Q) ≠ 0 := by
      intro h
      exact (hu z).ne_zero (by rw [← e, Subring.coe_mul, h, mul_zero])
    rw [← e, Subring.coe_mul, ← mul_assoc, Subring.coe_mul, mul_left_inj' ht]
  have mulEq {x y u : X} {a b v : R} {p q : Q}
      (ep : p * (x.val : Q) = (a : Q)) (eq : q * (y.val : Q) = (b : Q))
      (ev : b * u.val = x.val * v) :
      p*q * ((y*u).val : Q) = (a*v : R) := by
    change p*q * ((y.val : Q)*(u.val : Q)) = (a : Q)*(v : Q)
    rw [mul_assoc, ← mul_assoc q, eq, ← Subring.coe_mul, ev, Subring.coe_mul, ← mul_assoc, ep]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro F
    constructor
    · intro A
      let P := fun q : Q => ∃ (x : X) (a : R), a ∈ F x ∧ q*(x.val : Q)=(a : Q)
      have rep (q : Q) (x : X) (a : R) (eq : q*(x.val : Q)=(a : Q)) : P q ↔ a ∈ F x := by
        refine ⟨?_,fun h => ⟨x,a,h,eq⟩⟩
        rintro ⟨y,b,hb,eb⟩
        obtain ⟨z,t,s,et,es⟩ := hc x y
        apply (A.2.1 x z t a et).2
        have E : a*t = b*s :=
          Subtype.ext (((rescale et a q).1 eq).symm.trans ((rescale es b q).1 eb))
        rw [E]; exact (A.2.1 y z s b es).1 hb
      let T : Subring Q := {
        carrier := P
        zero_mem' := ⟨1,0,(F 1).zero_mem,zero_mul _⟩
        one_mem' := ⟨1,1,A.1 1,one_mul _⟩
        neg_mem' := by rintro q ⟨x,a,ha,eq⟩; exact ⟨x,-a,(F x).neg_mem ha,by rw [neg_mul,eq]; rfl⟩
        add_mem' := by
          rintro p q ⟨x,a,ha,ep⟩ ⟨y,b,hb,eq⟩
          obtain ⟨z,t,s,et,es⟩ := hc x y
          refine ⟨z, _, (F z).add_mem ((A.2.1 x z t a et).1 ha) ((A.2.1 y z s b es).1 hb), ?_⟩
          rw [add_mul, (rescale et a p).1 ep, (rescale es b q).1 eq]
          rfl
        mul_mem' := by
          rintro p q ⟨x,a,ha,ep⟩ ⟨y,b,hb,eq⟩
          obtain ⟨u,v,ev⟩ := ho x b
          exact ⟨y*u, a*v, A.2.2 x y u a b v ha hb ev, mulEq ep eq ev⟩ }
      refine ⟨T,⟨?_,?_⟩,?_⟩
      · intro a ha
        exact ⟨1,⟨a,ha⟩,by simpa using (F 1).mul_mem_left (⟨a,ha⟩ : R) (A.1 1),mul_one _⟩
      · intro x a
        obtain ⟨q,e⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp (hu x)).2 (a : Q)
        refine ⟨fun ha => ⟨q,(rep q x a e).2 ha,e⟩,?_⟩
        rintro ⟨s,hs,es⟩; exact (rep s x a es).1 hs
      · intro S H
        ext q
        obtain ⟨x,a,e⟩ := hf q
        change q ∈ S ↔ P q
        rw [rep q x a e,H.2]
        exact ⟨fun h => ⟨q,h,e⟩,by rintro ⟨s,hs,es⟩; rwa [← (hu x).mul_right_cancel (es.trans e.symm)]⟩
    · rintro ⟨S,H,-⟩
      refine ⟨fun x => (H.2 x _).2 ⟨1,S.one_mem,one_mul _⟩, ?_, ?_⟩
      · intro x z t a e
        rw [H.2, H.2]
        exact exists_congr fun s => and_congr_right fun _ => rescale e a s
      · intro x y u a b v ha hb ev
        obtain ⟨p,hp,ep⟩ := (H.2 x a).1 ha
        obtain ⟨q,hq,eq⟩ := (H.2 y b).1 hb
        exact (H.2 (y*u) _).2 ⟨p*q, S.mul_mem hp hq, mulEq ep eq ev⟩
  · intro S h
    let num (x : X) : Ideal R := {
      carrier := {a | ∃ s ∈ S, s*(x.val : Q)=(a : Q)}
      zero_mem' := ⟨0,S.zero_mem,zero_mul _⟩
      add_mem' := by rintro a b ⟨p,hp,ep⟩ ⟨q,hq,eq⟩; exact ⟨_,S.add_mem hp hq,by rw [add_mul,ep,eq]; rfl⟩
      smul_mem' := by rintro a b ⟨q,hq,eq⟩; exact ⟨_,S.mul_mem (h a.property) hq,by rw [mul_assoc,eq]; rfl⟩ }
    refine ⟨num, ⟨h,fun _ _ => Iff.rfl⟩, ?_⟩
    intro F H; funext x; ext a; exact H.2 x a
  · intro S h
    letI := (Subring.inclusion h).toModule
    intro _ _
    letI : IsScalarTower R S S := ⟨fun r a b => mul_assoc ((Subring.inclusion h) r) a b⟩
    exact ⟨isNoetherian_of_tower R (inferInstance : IsNoetherian R S),inferInstance⟩
  · intro S F H
    constructor
    · rintro rfl x a ha
      obtain ⟨r,hr,e⟩ := (H.2 x a).1 ha
      exact ⟨⟨r,hr⟩,Subtype.ext e.symm⟩
    · intro D; apply le_antisymm _ H.1; intro q hq
      obtain ⟨x,a,e⟩ := hf q
      obtain ⟨r,er⟩ := D x a ((H.2 x a).2 ⟨q,hq,e⟩)
      have E : q=(r : Q) := (hu x).mul_right_cancel (e.trans (congrArg (fun b : R => (b : Q)) er))
      rw [E]; exact r.property
