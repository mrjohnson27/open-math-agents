import OMAStatements.S_mo_191476_c2

-- Credit: @pankajarm
-- Frol Zapolsky's question 191476 (2014-12-25) gives the two-stage criterion.
-- His answer 191542 (2014-12-26) points to equivariant group cohomology.
-- Cegarra, Garcia-Calcines and Ortega, Cohomology of groups with operators,
-- Homology, Homotopy and Applications 4(1), 2002, pp. 1–23, Theorem 3.3,
-- give the equivariant extension classification for the one-object setting.
-- Cameron-Lyons (issue 201573, 2026-12-16) suggested the relative extension
-- of the semidirect product. Here the calculation uses all arrows directly.
-- CydeWeys and mradon1337 (issue 201573, 2026-12-06) identified the gap
-- in the parent statement by AndrewG179 (PR 169166, 2026-12-01) and its
-- proof by DanielZagaynov (PR 206405, 2026-12-06).
-- The direct defect calculation follows the two internal plans for this edition,
-- including the lane 2 review of 2026-12-30. Only the Lean proof is claimed.

namespace OMA.S_mo_191476_c2
open CategoryTheory
universe u v w
variable {C : Type u} [Groupoid.{v} C] {A : Type w} [CommGroup A]
variable {G H : C ⥤ GrpCat.{w}} {i : ∀ x, A →* G.obj x} {p : G ⟶ H}
variable {r : Act H A} {s t : Lift G H} {z v' : Two H A}

variable (hi : ∀ x, Function.Injective (i x))
  (hp : ∀ x, Function.Surjective (p.app x).hom)
  (he : ∀ x g, (p.app x).hom g = 1 ↔ ∃ a, i x a = g)
  (ht : ∀ x y (e : x ⟶ y) a, (G.map e).hom (i x a) = i y a)

lemma slide (hr : actionOf i p r) (x : C) (g : G.obj x) (a : A) :
    g * i x a = i x (r x ((p.app x).hom g) a) * g := by
  rw [hr, inv_mul_cancel_right]

lemma project (x y : C) (e : x ⟶ y) (g : G.obj x) :
    (p.app y).hom ((G.map e).hom g) = (H.map e).hom ((p.app x).hom g) :=
  congrArg (fun f : G.obj x ⟶ H.obj y => f.hom g) (p.naturality e)

include he in
lemma kernel (x : C) (a : A) : (p.app x).hom (i x a) = 1 :=
  (he x _).mpr ⟨a, rfl⟩

include hi he in
lemma difference (x : C) (g d : G.obj x) (h : (p.app x).hom g = (p.app x).hom d) :
    ∃! a, g = i x a * d := by
  obtain ⟨a, ha⟩ := (he x (g * d⁻¹)).mp (by rw [map_mul, map_inv, h, mul_inv_cancel])
  refine ⟨a, by
    change g = i x a * d
    rw [ha, inv_mul_cancel_right], ?_⟩
  intro b hb
  apply hi x
  rw [ha, hb, mul_inv_cancel_right]

include hi hp he in
lemma induced : ∃ r : Act H A, actionOf i p r := by
  choose lift hl using hp
  have conj : ∀ x h a, ∃ b, i x b = lift x h * i x a * (lift x h)⁻¹ := by
    intro x h a
    apply (he x _).mp
    rw [map_mul, map_mul, map_inv, kernel he, mul_one, mul_inv_cancel]
  choose r hr using conj
  refine ⟨r, ?_⟩
  intro x g a
  obtain ⟨b, hb, _⟩ := difference hi he x g (lift x ((p.app x).hom g)) (hl x _).symm
  let d := lift x ((p.app x).hom g)
  have eq : i x (r x ((p.app x).hom g) a) = d * i x a * d⁻¹ := hr _ _ _
  calc
    _ = i x b * i x (r x ((p.app x).hom g) a) * (i x b)⁻¹ := by
      rw [← map_mul, mul_comm b, map_mul, mul_assoc, mul_inv_cancel, mul_one]
    _ = g * i x a * g⁻¹ := by
      rw [eq, hb]
      change _ = i x b * d * i x a * (i x b * d)⁻¹
      group

include hi hp in
lemma mulAct (hr : actionOf i p r) (x : C) (h : H.obj x) (a b : A) :
    r x h (a*b) = r x h a * r x h b := by
  obtain ⟨g, rfl⟩ := hp x h
  apply hi x
  rw [map_mul, hr, hr, hr, map_mul]
  group

include hi hp ht in
lemma transport (hr : actionOf i p r) (x y : C) (e : x ⟶ y) (h : H.obj x) (a : A) :
    r y ((H.map e).hom h) a = r x h a := by
  obtain ⟨g, rfl⟩ := hp x h
  apply hi y
  rw [← project, hr, ← ht x y e (r x ((p.app x).hom g) a), hr, map_mul, map_mul, map_inv, ht]

include hi he in
lemma exists_defects (hs : sectionOf p s) : ∃! z, defects i s z := by
  have mul : ∀ x h k, ∃! a, s x h * s x k = i x a * s x (h*k) := by
    intro x h k
    apply difference hi he
    rw [map_mul, hs, hs, hs]
  have arr : ∀ x y (e : x ⟶ y) h, ∃! a,
      (G.map e).hom (s x h) = i y a * s y ((H.map e).hom h) := by
    intro x y e h
    apply difference hi he
    rw [project, hs, hs]
  choose F hF using (fun x h k => (mul x h k).exists)
  choose T hT using (fun x y e h => (arr x y e h).exists)
  refine ⟨(F, T), ⟨hF, hT⟩, ?_⟩
  intro z hz
  apply Prod.ext
  · funext x h k
    exact (mul x h k).unique (hz.1 x h k) (hF x h k)
  · funext x y e h
    exact (arr x y e h).unique (hz.2 x y e h) (hT x y e h)

include hi hp ht in
lemma cocycle (hr : actionOf i p r) (hs : sectionOf p s) (hz : defects i s z) :
    closed r z := by
  have move (x : C) (h : H.obj x) (a : A) :
      s x h * i x a = i x (r x h a) * s x h := by
    rw [slide hr, hs]
  refine ⟨?_, ?_, ?_⟩
  · intro x h k l
    apply hi x
    apply mul_right_cancel (b := s x (h*k*l))
    calc
      _ = (s x h * s x k) * s x l := by
        rw [map_mul, hz.1 x h k, mul_assoc (i x _) (s x (h*k)), hz.1 x (h*k) l, mul_assoc]
      _ = _ := by
        rw [mul_assoc, hz.1 x k l, ← mul_assoc, move, mul_assoc, hz.1 x h (k*l),
          map_mul, mul_assoc, mul_assoc h]
  · intro x y e h k
    apply hi y
    apply mul_right_cancel (b := s y ((H.map e).hom (h*k)))
    calc
      _ = (G.map e).hom (s x h * s x k) := by
        rw [hz.1 x h k, map_mul (G.map e).hom, ht, hz.2, map_mul, mul_assoc]
      _ = _ := by
        rw [map_mul, hz.2 x y e h, hz.2 x y e k, mul_assoc, ← mul_assoc (s y _),
          move, mul_assoc (i y (r y _ _)), hz.1, transport hi hp ht hr,
          map_mul (H.map e).hom, map_mul, map_mul, mul_assoc, mul_assoc]
  · intro x y t e f h
    apply hi t
    apply mul_right_cancel (b := s t ((H.map (e ≫ f)).hom h))
    calc
      _ = (G.map (e ≫ f)).hom (s x h) := (hz.2 x t (e ≫ f) h).symm
      _ = _ := by
        rw [G.map_comp, H.map_comp, GrpCat.hom_comp, GrpCat.hom_comp,
          MonoidHom.comp_apply, MonoidHom.comp_apply,
          hz.2 x y e h, map_mul, ht, hz.2 y t f, map_mul, mul_assoc]

def twist (i : ∀ x, A →* G.obj x) (b : One H A) (s : Lift G H) : Lift G H :=
  fun x h => i x (b x h) * s x h

include hi he in
lemma compare (hs : sectionOf p s) (ht' : sectionOf p t) :
    ∃ b : One H A, t = twist i b s := by
  have exists_b : ∀ x h, ∃ a, t x h = i x a * s x h := by
    intro x h
    exact (difference hi he x _ _ ((ht' x h).trans (hs x h).symm)).exists
  choose b hb using exists_b
  exact ⟨b, funext fun x => funext (hb x)⟩

include he ht in
lemma change_lifts (hr : actionOf i p r) (hs : sectionOf p s) (hz : defects i s z)
    (b : One H A) : sectionOf p (twist i b s) ∧ defects i (twist i b s) (z * delta r b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h
    rw [twist, map_mul, kernel he, one_mul, hs]
  · intro x h k
    change (i x (b x h) * s x h) * (i x (b x k) * s x k) =
      i x (z.1 x h k * (b x h * r x h (b x k) * (b x (h*k))⁻¹)) *
        (i x (b x (h*k)) * s x (h*k))
    rw [mul_assoc, ← mul_assoc (s x h), slide hr, hs, mul_assoc (i x (r x h _)),
      hz.1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
    apply congrArg (fun a => i x a * s x (h*k))
    rw [← mul_assoc, inv_mul_cancel_right, mul_comm]
  · intro x y e h
    change (G.map e).hom (i x (b x h) * s x h) =
      i y (z.2 x y e h * (b x h * (b y ((H.map e).hom h))⁻¹)) *
        (i y (b y ((H.map e).hom h)) * s y ((H.map e).hom h))
    rw [map_mul, ht, hz.2, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    apply congrArg (fun a => i y a * s y ((H.map e).hom h))
    rw [← mul_assoc, inv_mul_cancel_right, mul_comm]

include hi hp in
lemma delta_mul (hr : actionOf i p r) (b c : One H A) :
    delta r (b*c) = delta r b * delta r c := by
  apply Prod.ext
  · funext x h k
    change b x h * c x h * r x h (b x k * c x k) * (b x (h*k) * c x (h*k))⁻¹ =
      (b x h * r x h (b x k) * (b x (h*k))⁻¹) *
      (c x h * r x h (c x k) * (c x (h*k))⁻¹)
    rw [mulAct hi hp hr]
    simp only [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  · funext x y e h
    change b x h * c x h * (b y ((H.map e).hom h) * c y ((H.map e).hom h))⁻¹ =
      (b x h * (b y ((H.map e).hom h))⁻¹) * (c x h * (c y ((H.map e).hom h))⁻¹)
    simp only [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

include hi hp in
lemma delta_one (hr : actionOf i p r) : delta r 1 = 1 := by
  have h := delta_mul hi hp hr 1 1
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

include hi hp in
lemma divAct (hr : actionOf i p r) (x : C) (h : H.obj x) (a b : A) :
    r x h (a/b) = r x h a / r x h b := by
  apply eq_div_iff_mul_eq'.mpr
  rw [← mulAct hi hp hr, div_mul_cancel]

include hi hp in
lemma closed_div (hr : actionOf i p r) (hz : closed r z) (hv : closed r v') :
    closed r (z/v') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h k l
    change (z.1 x h k / v'.1 x h k) * (z.1 x (h*k) l / v'.1 x (h*k) l) =
      r x h (z.1 x k l / v'.1 x k l) * (z.1 x h (k*l) / v'.1 x h (k*l))
    rw [divAct hi hp hr, div_mul_div_comm, div_mul_div_comm, hz.1, hv.1]
  · intro x y e h k
    change (z.1 x h k / v'.1 x h k) * (z.2 x y e (h*k) / v'.2 x y e (h*k)) =
      (z.2 x y e h / v'.2 x y e h) * r x h (z.2 x y e k / v'.2 x y e k) *
      (z.1 y ((H.map e).hom h) ((H.map e).hom k) / v'.1 y ((H.map e).hom h) ((H.map e).hom k))
    rw [divAct hi hp hr, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      hz.2.1, hv.2.1]
  · intro x y t e f h
    change z.2 x t (e ≫ f) h / v'.2 x t (e ≫ f) h =
      (z.2 x y e h / v'.2 x y e h) *
      (z.2 y t f ((H.map e).hom h) / v'.2 y t f ((H.map e).hom h))
    rw [div_mul_div_comm, hz.2.2, hv.2.2]

include hi hp he ht in
lemma closed_delta (hr : actionOf i p r) (b : One H A) : closed r (delta r b) := by
  have lifts := hp
  choose s hs using lifts
  obtain ⟨z, hz, _⟩ := exists_defects hi he (s := s) hs
  obtain ⟨ht', hv⟩ := change_lifts he ht hr hs hz b
  have h := closed_div hi hp hr (cocycle hi hp ht hr ht' hv) (cocycle hi hp ht hr hs hz)
  rwa [mul_div_cancel_left] at h

include hi hp in
lemma same (hr : actionOf i p r) (b : One H A) : cls r (z * delta r b) = cls r z := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨b*c, by rw [delta_mul hi hp hr, mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨b⁻¹*c, by rw [mul_assoc, ← delta_mul hi hp hr, mul_inv_cancel_left]⟩

include hi hp he ht in
lemma independent (hr : actionOf i p r) (hs : sectionOf p s) (hz : defects i s z)
    (ht' : sectionOf p t) (hv : defects i t v') : cls r z = cls r v' := by
  obtain ⟨b, rfl⟩ := compare hi he hs ht'
  obtain ⟨_, hc⟩ := change_lifts he ht hr hs hz b
  rw [(exists_defects hi he ht').unique hv hc]
  exact (same hi hp hr b).symm

include hi hp he ht in
lemma obstruction_group (hr : actionOf i p r) :
    ∃ Z : Subgroup (Two H A), (∀ z, (z ∈ Z ↔ closed r z)) ∧
      ∃ d : One H A →* Z, ∀ b, (d b).val = delta r b := by
  have one_closed : closed r 1 := by
    simpa only [delta_one hi hp hr] using closed_delta hi hp he ht hr 1
  let Z : Subgroup (Two H A) :=
    { carrier := {z | closed r z}
      one_mem' := one_closed
      mul_mem' := by
        intro a b ha hb
        change closed r (a*b)
        have h := closed_div hi hp hr ha (closed_div hi hp hr one_closed hb)
        simpa only [one_div, div_inv_eq_mul] using h
      inv_mem' := by
        intro a ha
        change closed r a⁻¹
        simpa only [one_div] using closed_div hi hp hr one_closed ha }
  refine ⟨Z, fun _ => Iff.rfl, ?_⟩
  let d : One H A →* Z :=
    { toFun := fun b => ⟨delta r b, closed_delta hi hp he ht hr b⟩
      map_one' := Subtype.ext (delta_one hi hp hr)
      map_mul' := fun b c => Subtype.ext (delta_mul hi hp hr b c) }
  exact ⟨d, fun _ => rfl⟩

lemma split (hs : sectionOf p s) (hz : defects i s 1) :
    ∃ j : H ⟶ G, j ≫ p = 𝟙 H := by
  have mult (x : C) (h k : H.obj x) : s x h * s x k = s x (h*k) := by
    simpa using hz.1 x h k
  let component (x : C) : H.obj x →* G.obj x :=
    { toFun := s x
      map_mul' := fun h k => (mult x h k).symm
      map_one' := by
        have h := mult x 1 1
        rw [one_mul] at h
        exact mul_left_cancel (h.trans (mul_one _).symm) }
  let j : H ⟶ G :=
    { app := fun x => GrpCat.ofHom (component x)
      naturality := by
        intro x y e
        apply GrpCat.ext
        intro h
        change s y ((H.map e).hom h) = (G.map e).hom (s x h)
        simpa using (hz.2 x y e h).symm }
  refine ⟨j, ?_⟩
  apply NatTrans.ext
  funext x
  apply GrpCat.ext
  exact hs x

include hi hp he ht in
lemma criterion (hr : actionOf i p r) (hs : sectionOf p s) (hz : defects i s z) :
    cls r z = cls r 1 ↔ ∃ j : H ⟶ G, j ≫ p = 𝟙 H := by
  constructor
  · intro eq
    have h : (1 : Two H A) ∈ cls r z := by
      rw [eq]
      exact ⟨1, by rw [delta_one hi hp hr, one_mul]⟩
    obtain ⟨b, hb⟩ := h
    obtain ⟨ht', hv⟩ := change_lifts he ht hr hs hz b
    rw [← hb] at hv
    exact split ht' hv
  · rintro ⟨j, hj⟩
    let t : Lift G H := fun x => (j.app x).hom
    have ht' : sectionOf p t := by
      intro x h
      exact congrArg (fun f : H ⟶ H => (f.app x).hom h) hj
    have hv : defects i t 1 := by
      constructor
      · intro x h k
        change (j.app x).hom h * (j.app x).hom k =
          i x 1 * (j.app x).hom (h*k)
        rw [map_one, one_mul, map_mul]
      · intro x y e h
        change (G.map e).hom ((j.app x).hom h) =
          i y 1 * (j.app y).hom ((H.map e).hom h)
        rw [map_one, one_mul]
        exact congrArg (fun f : H.obj x ⟶ G.obj y => f.hom h) (j.naturality e).symm
    exact independent hi hp he ht hr hs hz ht' hv

end OMA.S_mo_191476_c2

open OMA.S_mo_191476_c2

theorem OMA.solution : type_of% @OMA.S_mo_191476_c2.main := by
  intro C _ A _ G H i p hi hp he ht
  obtain ⟨r, hr⟩ := induced hi hp he
  refine ⟨r, hr, obstruction_group hi hp he ht hr,
    closed_delta hi hp he ht hr, fun s hs => exists_defects hi he hs, ?_⟩
  intro s z hs hz
  exact ⟨cocycle hi hp ht hr hs hz,
    fun t v ht' hv => independent hi hp he ht hr hs hz ht' hv,
    criterion hi hp he ht hr hs hz⟩
