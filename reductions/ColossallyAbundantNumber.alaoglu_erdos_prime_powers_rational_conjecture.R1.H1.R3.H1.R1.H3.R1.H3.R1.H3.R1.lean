import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))
theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩
theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩
theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩
@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩
@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩
theorem local_id : L.Local L id := fun _ _ _ => id
theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i
theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id
theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa
theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩
theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩
public abbrev Leg (s : S) := Quotient (L.setoid s)
public def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl
theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl
public def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h
theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩
theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩
theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))
theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))
theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
public def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
public def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
public def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowerSpan ===
section
section
namespace OAI.NumberTheory.Transcendence
section
variable {K : Type*} [Field K]
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K : Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh
end Tensor
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
public abbrev Label (q : ℕ) := Fin q × Fin q
public def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
public abbrev Track (n q : ℕ) := Fin ((n+2)*q)
public def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
public abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
public def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
public def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
public def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
public def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices (A.submatrix id (Subtype.val : {j // P j} → n)) * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Rank ===
section
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Factor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Tape ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker
variable {K L X Y : Type}
public def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
public def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)
public def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
public def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
public structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K
namespace Tape
variable (t : Tape K)
public def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩
public abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl
variable [Ring K]
public def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
public def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F
public def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
public def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K
public def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)
variable [Ring K] [Ring L] (f : K →+* L)
theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]
theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _
theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]
theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]
namespace Tape
variable (t : Tape K)
theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl
theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]
theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Chain ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_mat.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] (e : Equiv.{_su2 + 1, _su1 + 1} n m), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm.{_su0, _su1, _su2} K e)) (OAI.NumberTheory.Transcendence.MatrixApprox.basisMap.{_su1, _su2, _su0} K ⇑e) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_inv.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] (e : Equiv.{_su2 + 1, _su1 + 1} n m), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm.{_su0, _su1, _su2} K e)) (OAI.NumberTheory.Transcendence.MatrixApprox.basisMap.{_su2, _su1, _su0} K ⇑(Equiv.symm.{_su2 + 1, _su1 + 1} e)) := by intros; rfl
variable (K m) in
public def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {L : Type _su1} {m : Type _su2} {n : Type _su3} [inst : Fintype.{_su2} m] [inst_1 : Fintype.{_su3} n] [inst_2 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} m n K) [inst_3 : Semiring.{_su1} L] {F : Type _su4} [inst_4 : FunLike.{_su4 + 1, _su0 + 1, _su1 + 1} F K L] [inst_5 : RingHomClass.{_su4, _su0, _su1} F K L] (σ : F), Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map.{_su0, _su1, _su2, _su3, _su4} G σ)) (Matrix.map.{_su0, _su1, _su2, _su3} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} G) ⇑σ) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {L : Type _su1} {m : Type _su2} {n : Type _su3} [inst : Fintype.{_su2} m] [inst_1 : Fintype.{_su3} n] [inst_2 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} m n K) [inst_3 : Semiring.{_su1} L] {F : Type _su4} [inst_4 : FunLike.{_su4 + 1, _su0 + 1, _su1 + 1} F K L] [inst_5 : RingHomClass.{_su4, _su0, _su1} F K L] (σ : F), Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map.{_su0, _su1, _su2, _su3, _su4} G σ)) (Matrix.map.{_su0, _su1, _su3, _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} G) ⇑σ) := by intros; rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
public def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (H : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su3, _su4, _su0} p q K), Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su3, max _su2 _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker.{_su0, _su1, _su2, _su3, _su4} G H)) (Matrix.kroneckerMap.{_su0, _su0, _su0, _su1, _su2, _su3, _su4} (fun x1 x2 => HMul.hMul.{_su0, _su0, _su0} x1 x2) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su3, _su4, _su0} H)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (H : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su3, _su4, _su0} p q K), Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su3, max _su2 _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker.{_su0, _su1, _su2, _su3, _su4} G H)) (Matrix.kroneckerMap.{_su0, _su0, _su0, _su2, _su1, _su4, _su3} (fun x1 x2 => HMul.hMul.{_su0, _su0, _su0} x1 x2) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su3, _su4, _su0} H)) := by intros; rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose_mat.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose.{_su0, _su1, _su2} G)) (Matrix.transpose.{_su0, _su1, _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose_inv.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose.{_su0, _su1, _su2} G)) (Matrix.transpose.{_su0, _su2, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G)) := by intros; rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits_mat.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Semiring.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (U : Units.{max _su0 _su1} (Matrix.{_su1, _su1, _su0} m m K)), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits.{_su0, _su1} U)) ↑U := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits_inv.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Semiring.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (U : Units.{max _su0 _su1} (Matrix.{_su1, _su1, _su0} m m K)), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits.{_su0, _su1} U)) ↑(Inv.inv.{max _su0 _su1} U) := by intros; rfl
public def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {ι : Type _su3} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] [inst_3 : DecidableEq.{_su3 + 1} ι] [inst_4 : Fintype.{_su3} ι] (G : ι → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su3, max _su2 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal.{_su2, _su1, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {ι : Type _su3} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] [inst_3 : DecidableEq.{_su3 + 1} ι] [inst_4 : Fintype.{_su3} ι] (G : ι → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su3, max _su2 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal.{_su1, _su2, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} (G i)) := by intros; rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
public def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Semiring.{_su0} K] [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : Fintype.{_su1} ι] {μ : ι → Type _su2} {ν : ι → Type _su3} [inst_3 : (i : ι) → Fintype.{_su2} (μ i)] [inst_4 : (i : ι) → Fintype.{_su3} (ν i)] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (μ i) (ν i) K), Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su2 _su1, max _su3 _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal'.{_su1, _su2, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Semiring.{_su0} K] [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : Fintype.{_su1} ι] {μ : ι → Type _su2} {ν : ι → Type _su3} [inst_3 : (i : ι) → Fintype.{_su2} (μ i)] [inst_4 : (i : ι) → Fintype.{_su3} (ν i)] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (μ i) (ν i) K), Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su2 _su1, max _su3 _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal'.{_su1, _su3, _su2, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} (G i)) := by intros; rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal_inv.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Field.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (f : m → K) (hf : ∀ (i : m), Ne.{_su0 + 1} (f i) 0), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal.{_su0, _su1} f hf)) (Matrix.diagonal.{_su0, _su1} fun i => Inv.inv.{_su0} (f i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal_mat.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Field.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (f : m → K) (hf : ∀ (i : m), Ne.{_su0 + 1} (f i) 0), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal.{_su0, _su1} f hf)) (Matrix.diagonal.{_su0, _su1} f) := by intros; rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (e : Equiv.{_su1 + 1, _su3 + 1} m p) (f : Equiv.{_su2 + 1, _su4 + 1} n q), Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su3, _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex.{_su0, _su1, _su2, _su3, _su4} G e f)) ((Matrix.reindex.{_su0, _su3, _su1, _su2, _su4} e f) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (e : Equiv.{_su1 + 1, _su3 + 1} m p) (f : Equiv.{_su2 + 1, _su4 + 1} n q), Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su3, _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex.{_su0, _su1, _su2, _su3, _su4} G e f)) ((Matrix.reindex.{_su0, _su4, _su2, _su1, _su3} f e) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G)) := by intros; rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}
lemma mean_le (h : Budget f a) : mean K f ≤ a := h.cost
lemma cost_nonneg (h : Budget f a) : 0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h : Budget f a) (hn : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) :
    Budget g a :=
  let hl := h.light.of_nonneg_of_le hn hle
  ⟨hl, hn, (mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩
lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h : Budget f a) {y : K} (hy : ∀ v : Emb K, v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a := by
  refine ⟨h.light.sub (light_log y), fun v => sub_nonneg.mpr ?_, ?_⟩
  · by_cases hz : y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub, product_formula, sub_zero]
    exact h.mean_le
lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h : Budget f a) {x : K} (hx : ∀ v : Emb K, v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Packet ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open MvPolynomial
variable {I : Type} {L : Layout Plane I} {B B' p p' w : ℝ}
    {U V : I → ℂ} {T : I → qbar}
theorem Atom.mem_packet (h : Atom (TP L) B p T) :
    (fun i => (T i : ℂ)) ∈ packet L B p :=
  subset_zcl _ ⟨T, h, rfl⟩
theorem Atom.mono (h : Atom (TP L) B p T) (hB : B ≤ B') (hp : p ≤ p') :
    Atom (TP L) B' p' T where
  integral := h.integral
  house σ i := (h.house σ i).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  cheap σ := (h.cheap σ).mono hp
theorem packet_mono (hB : B ≤ B') (hp : p ≤ p') :
    packet L B p ⊆ packet L B' p' :=
  zcl_mono fun _ ⟨a, ha, e⟩ => ⟨a, ha.mono hB hp, e⟩
@[simp] theorem zcl_packet (L : Layout Plane I) (B p : ℝ) :
    zcl (packet L B p) = packet L B p := zcl_idem _
theorem isClosed_packet (L : Layout Plane I) (B p : ℝ) :
    IsClosed (packet L B p) := isClosed_zcl _
theorem mem_packet_of_grid {J : Type*} (P : I → MvPolynomial J qbar)
    (h : ∀ x : J → qbar, (∀ j, IsOfFinOrder (x j)) → Atom (TP L) B p (eval x ∘ P))
    (y : J → ℂ) :
    (eval₂Hom qbar.val.toRingHom y ∘ P) ∈ packet L B p := by
  unfold packet
  refine mem_zcl_of_map_grid _ P _ (fun _ => infinite_roots qbar) ?_ y
  exact fun x hx => ⟨_, h x hx, rfl⟩
theorem eval_mem_packet {J : Type} {M : Layout Plane J}
    (h : U ∈ packet L B p)
    (P : J → MvPolynomial I ℂ)
    (hf : ∀ a, Atom (TP L) B p a →
      (eval (fun i => (a i : ℂ)) ∘ P) ∈ packet M B' p') :
    (eval U ∘ P) ∈ packet M B' p' := by
  rw [← zcl_packet]
  unfold packet at h
  refine mapsTo_zcl_of_polynomial P ?_ h
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha
variable [Finite I] in
theorem Atom.smul_root (h : Atom (TP L) B p T)
    {r : qbar} (hr : IsOfFinOrder r) : Atom (TP L) B p (r • T) where
  integral i := (isIntegral_root hr).mul (h.integral i)
  house σ i := by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul,
      (show IsOfFinOrder (σ r) from σ.toMonoidHom.isOfFinOrder hr).norm_eq_one, one_mul]
    exact h.house σ i
  cheap σ := ((h.cheap σ).smul (σ r)).congr fun _ => (map_mul ..).symm
theorem smul_mem_packet [Finite I] (h : U ∈ packet L B p) (s : ℂ) :
    s • U ∈ packet L B p := by
  let P (i : I) : MvPolynomial I ℂ := C s * X i
  have eq (Z : I → ℂ) : eval Z ∘ P = s • Z := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h P fun a ha => ?_
  rw [eq]
  let Q (i : I) : MvPolynomial Unit qbar := X () * C (a i)
  have hatom (x : Unit → qbar) (hx : ∀ j, IsOfFinOrder (x j)) :
      Atom (TP L) B p (eval x ∘ Q) := by
    simpa [Q, Function.comp_def, Pi.smul_def] using ha.smul_root (hx ())
  simpa [Q, Function.comp_def, Pi.smul_def] using mem_packet_of_grid Q hatom (fun _ => s)
theorem Atom.add [Finite I] {T' : I → qbar}
    (h : Atom (TP L) B p T) (h' : Atom (TP L) B p' T') (hw : Width L.supp w) :
    Atom (TP L) (B+1) (max p p' + w) (T + T') where
  integral i := (h.integral i).add (h'.integral i)
  house σ i := by
    rw [Pi.add_apply, map_add, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), mul_two]
    exact (norm_add_le ..).trans (add_le_add (h.house σ i) (h'.house σ i))
  cheap σ := ((h.cheap σ).add (h'.cheap σ) hw).congr fun _ => (map_add ..).symm
theorem add_mem_packet [Finite I] (h : U ∈ packet L B p) (h' : V ∈ packet L B p')
    (hw : Width L.supp w) :
    U + V ∈ packet L (B+1) (max p p' + w) := by
  let P (A : I → ℂ) (i : I) : MvPolynomial I ℂ := X i + C (A i)
  have eq (Z A : I → ℂ) : eval Z ∘ P A = Z + A := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h _ fun a ha => ?_
  rw [eq, add_comm _ V, ← eq]
  refine eval_mem_packet h' _ fun b hb => ?_
  rw [eq, add_comm (fun i => (b i : ℂ))]
  exact (ha.add hb hw).mem_packet
theorem Atom.galois (h : Atom (TP L) B p T) (σ : GQ) :
    Atom (TP L) B p (σ ∘ T) where
  integral i := (h.integral i).map σ
  house τ := h.house (τ.comp σ.toAlgHom.toRingHom)
  cheap τ := h.cheap (τ.comp σ.toAlgHom.toRingHom)
theorem auto_mem_packet (h : U ∈ packet L B p) (τ : Gal(ℂ/ℚ)) :
    τ ∘ U ∈ packet L B p := by
  intro f hf
  let φ := τ.symm.toAlgHom.toRingHom
  have iff (V : I → ℂ) :
      eval V (map φ f) = 0 ↔ eval (τ ∘ V) f = 0 := by
    have hφ : φ ∘ (τ ∘ V) = V := funext fun _ => τ.symm_apply_apply _
    have e := map_eval φ (τ ∘ V) f
    rw [hφ] at e
    rw [← e, map_eq_zero]
  rw [← iff]
  apply h
  rintro _ ⟨a, ha, rfl⟩
  rw [iff]
  exact hf _ ⟨_, ha.galois (galRes τ), funext fun _ => coe_galRes τ _⟩
theorem galois_mem_packet (h : (fun i => (T i : ℂ)) ∈ packet L B p) (σ : GQ) :
    (fun i => (σ (T i) : ℂ)) ∈ packet L B p := by
  obtain ⟨τ, e⟩ := Fields.exists_extend_qbar σ
  simpa only [Function.comp_def, e] using auto_mem_packet h τ
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Primes ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
open Polynomial Filter
open Real (exp log)
section PolynomialValues
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := P.div_tendsto_atTop_zero_of_degree_lt (X^d) (by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    simpa [div_le_iff₀ (pow_pos hx d)] using hu
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩
end PolynomialValues
section Support
open IntermediateField
variable (E : Type*) [Field E] [NumberField E]
theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩
end Support
section Euler
public def weight (d : ℕ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-(d : ℝ)⁻¹)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
theorem weight_nn (d n : ℕ) : 0 ≤ weight d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
variable {d : ℕ}
theorem weight_anti (d : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight d y ≤ weight d x :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    (neg_nonpos.mpr (by positivity))
theorem weight_lt (hd : 0 < d) {p : ℕ} (hp : 1 < p) : weight d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr (by positivity))
theorem factor_le (hd : 0 < d) {p : ℕ} (hp : p.Prime) :
    (1 - weight d p)⁻¹ ≤ exp (weight d p / (1 - weight d 2)) := by
  have hpos := sub_pos.mpr (weight_lt hd hp.one_lt)
  calc
    _ = weight d p / (1 - weight d p) + 1 := by
      rw [← one_div, div_add_one hpos.ne', add_sub_cancel]
    _ ≤ weight d p / (1 - weight d 2) + 1 := by
      gcongr
      · exact weight_nn ..
      · exact sub_pos.mpr (weight_lt hd (by decide))
      · exact weight_anti _ (by decide) hp.two_le
    _ ≤ _ := Real.add_one_le_exp _
theorem mass (hd : 0 < d) (k : ℕ) (m : ℕ → ℕ) (hm : Function.Injective m)
    (hm' : ∀ n, 0 < m n ∧ m n ≤ (n+k)^d) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n) ∧ C < ∑ p ∈ T, weight d p := by
  by_contra! H
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_le (c := exp (C / (1 - weight d 2))) (fun _ => by positivity)
  intro U
  let T := U.biUnion (fun n => (m n).primeFactors)
  have ht : ∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n := by
    intro p hp
    obtain ⟨n,-,hn⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hn).1, n, (Nat.mem_primeFactors.mp hn).2.1⟩
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight d) (fun {p} hp => by
      rw [Real.norm_of_nonneg (weight_nn ..)]
      exact weight_lt hd hp.one_lt) T).2
  rw [Finset.filter_true_of_mem (fun p hp => (ht p hp).1)] at hs
  have hf (n : U) : m n ∈ Nat.factoredNumbers T := by
    refine Nat.mem_factoredNumbers.mpr ⟨(hm' n).1.ne', fun p hp => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, n.2, List.mem_toFinset.mpr hp⟩
  let e : U ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨m n, hf n⟩, fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h))⟩
  calc
    _ ≤ ∑ n ∈ U, weight d (m n) := by
      refine Finset.sum_le_sum fun n _ => le_trans ?_ (weight_anti d (hm' n).1 (hm' n).2)
      change _ ≤ ((((n+k)^d : ℕ) : ℝ)) ^ (-(d : ℝ)⁻¹)
      rw [Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ ∏ p ∈ T, (1 - weight d p)⁻¹ := by
      have h := sum_le_hasSum (U.attach.map e) (fun _ _ => weight_nn ..) hs
      rw [Finset.sum_map] at h
      rwa [← Finset.sum_attach]
    _ ≤ ∏ p ∈ T, exp (weight d p / (1 - weight d 2)) :=
      Finset.prod_le_prod
        (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (weight_lt hd (ht p hp).1.one_lt).le))
        (fun p hp => factor_le hd (ht p hp).1)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (H T ht)
        (sub_nonneg.mpr (weight_lt hd (by decide)).le)
end Euler
theorem windows : Windows := by
  intro E _ D
  obtain ⟨F,B,hm,hdF,hgood⟩ := support E
  obtain ⟨d,k,m,hd,hi,hvals⟩ := values F hm hdF
  apply frequently_atTop.mpr
  intro N
  let a (s : ℕ) := (s : ℝ)^D * exp (-(d : ℝ)⁻¹ * (s : ℝ))
  have ha : Summable a := Real.summable_pow_mul_exp_neg_nat_mul D (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (B : ℝ) (exp ((N+1 : ℕ) : ℝ)))
  obtain ⟨T,hT,hlarge⟩ := mass hd k m hi (fun n => ⟨(hvals n).1, (hvals n).2.1⟩)
    ((∑' s, a s) + ∑ p ∈ Finset.range L, weight d p)
  let U := T.filter (L ≤ ·)
  have hu : ∑' s, a s < ∑ p ∈ U, weight d p := by
    by_contra! h
    apply hlarge.not_ge
    rw [← Finset.sum_filter_add_sum_filter_not T (L ≤ ·)]
    refine add_le_add h (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nn ..))
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  let bin (p : ℕ) := ⌊log p⌋₊
  have hwin : ∑ s ∈ U.image bin, a s <
      ∑ s ∈ U.image bin, ∑ p ∈ U with bin p = s, weight d p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem bin hp)]
    exact (ha.sum_le_tsum _ (by intro s _; unfold a; positivity)).trans_lt hu
  obtain ⟨s,hs,hf⟩ := Finset.exists_lt_of_sum_lt hwin
  have hslo : N+1 ≤ s := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp,hpL⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hT p hp).1.pos)]
    exact (le_max_right ..).trans (hL.le.trans (Nat.cast_le.mpr hpL))
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  let V := U.filter (fun p => bin p = s)
  have hVT {p} (hp : p ∈ V) : p ∈ T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hlog {p} (hp : p ∈ V) : log p ∈ Set.Icc (s : ℝ) (2*s) := by
    have e : ⌊log p⌋₊ = s := (Finset.mem_filter.mp hp).2
    constructor
    · rw [← e]
      exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast (hT p (hVT hp)).1.one_lt.le))
    · have h := Nat.lt_floor_add_one (log p)
      rw [e] at h
      linarith only [h,hs1]
  have hv : s^D ≤ V.card := by
    have hw : a s ≤ ∑ _p ∈ V, exp (-(d : ℝ)⁻¹ * s) := by
      apply hf.le.trans
      refine Finset.sum_le_sum fun p hp => ?_
      change (p : ℝ)^(-(d : ℝ)⁻¹) ≤ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hT p (hVT hp)).1.pos), Real.exp_le_exp,
        mul_comm]
      exact mul_le_mul_of_nonpos_left (hlog hp).1 (neg_nonpos.mpr (by positivity))
    unfold a at hw
    rw [Finset.sum_const, nsmul_eq_mul, mul_le_mul_iff_left₀ (Real.exp_pos _)] at hw
    exact_mod_cast hw
  let e : V ↪ Nat.Primes := ⟨fun p => ⟨p,(hT p (hVT p.2)).1⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  refine ⟨s, by omega, V.attach.map e, by simpa using hv, ?_⟩
  rintro p hp
  obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨-,n,hn⟩ := hT p (hVT p.2)
  have hBp : B < p :=
    (Nat.cast_lt.mp ((le_max_left ..).trans_lt hL)).trans_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
  refine ⟨hlog p.2, hgood (e p) hBp ((n+k : ℕ) : ℤ) ?_⟩
  rw [← (hvals n).2.2]
  exact Int.natCast_dvd_natCast.mpr hn
end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
theorem Windows.assemblyStep : Windows := PrimeArgument.windows
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module Matrix
open scoped InnerProductSpace
public def gaussian : Subring ℂ := GaussianInt.toComplex.range
theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩
theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩
public class TransferLaws : Prop where
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Often ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
open scoped Often
namespace Emb
lemma exists_comp_galois {L : Type*} [Field L] [CharZero L] (κ σ : qbar →+* L) :
    ∃ g : GQ, κ.comp (g : qbar →+* qbar) = σ := by
  let := κ.toAlgebra
  let f : qbar →ₐ[ℚ] L := { σ with commutes' := by simp }
  exact ⟨f.restrictNormal' qbar,
    RingHom.ext (f.restrictNormal_commutes qbar)⟩
lemma _root_.OAI.NumberTheory.Transcendence.exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))
lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)
variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
private theorem exists_desc :
    ∃ σ : qbar →+* closureAt p, (algebraMap _ _).comp σ = κ := by
  let σ : qbar →ₐ[ℚ] closureAt p := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_comp_galois ((algebraMap _ _).comp σ.toRingHom) κ
  exact ⟨σ.toRingHom.comp (g : qbar →+* qbar), hg⟩
public def descend : qbar →+* closureAt p := (exists_desc p κ).choose
public def galois (g : GQ) : Emb qbar :=
  ⟨p, (descend p κ).comp (g : qbar →+* qbar)⟩
@[simp] public lemma base_galois (g : GQ) : (galois p κ g).base = p := rfl
lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec
lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)
lemma galois_onto (σ : qbar →+* closureAt p) :
    ∃ g, galois p κ g = ⟨p, σ⟩ := by
  obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
  exact ⟨g, rfl⟩
lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]
lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)
lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => if_neg h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl
end Emb
lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
public structure LaurentLift (I X : Type) extends EntryLift I X where
  degree : X → ℤ
namespace LaurentLift
variable {I X : Type} (E : LaurentLift I X)
public def eval (t : ℂ) (T : I → ℂ) : X → ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)
public def leading (T : I → ℂ) : X → ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0
public def Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p
end LaurentLift
public class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b
theorem multiplicity_of_laurentMultiplicity [LaurentMultiplicity] : Multiplicity := by
  constructor
  intro I X _ L E Y w hY hw B h g d θ hB hI hX hg hgd hd hdh hexp hθ hθ' hrate
  let E' : LaurentLift I X := ⟨E, fun _ => 0⟩
  have lead (T) : E'.leading T = E.act T := by
    funext; simp [LaurentLift.leading, EntryLift.act, E']
  have price : E'.Price L = fun T => TP L (E.act T) := by
    have eq (t T) : E'.eval t T = E.act T := by
      funext; simp [LaurentLift.eval, EntryLift.act, E']
    funext T p
    unfold LaurentLift.Price
    simp only [eq]
    exact propext ⟨fun h => h _ one_ne_zero, fun h _ _ => h⟩
  rw [← price]
  exact LaurentMultiplicity.lift (by simp [E']) (by rwa [lead]) hw hB hI hX hg hgd hd hdh
    (by rwa [price]) hθ hθ' hrate
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Probe ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
public structure Probe (I : Type) [Fintype I]
    (target : I → ℤ) (cheap : ∀ n : ℕ, ((Fin n → I) → ℂ) → Prop) (B H : ℝ) where
  n : ℕ
  pos : 0 < n
  f : (Fin n → I) → ℤ
  small (w : Fin n → I) : |(f w : ℝ)| ≤ (2 : ℝ) ^ (H * n)
  nonzero : f ⬝ᵥ (fun w => ∏ k, target (w k)) ≠ 0
  annihilate (x : (Fin n → I) → qbar)
      (sym : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), x (w ∘ σ) = x w)
      (integral : ∀ w, IsIntegral ℤ (x w))
      (house : ∀ (σ : qbar →+* ℂ) w, ‖σ (x w)‖ ≤ (2 : ℝ) ^ (B * n))
      (cheaply : ∀ (σ : qbar →+* ℂ), cheap n (σ ∘ x)) :
    (fun w => (f w : qbar)) ⬝ᵥ x = 0
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Separation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type} [Fintype I]
section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]
omit [Fintype I] in
lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)
lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ
set_option synthInstance.maxHeartbeats 80000 in
lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    let := σ.toAlgebra
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    let g : qbar →ₐ[E] ℂ := IsAlgClosed.lift
    exact ⟨g.toRingHom, fun i => (g.commutes (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'
end Arithmetic
omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem
lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]
lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
public def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type*} {n : ℕ}
namespace PairVanishes
variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R : Type*} [CommRing R]
lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Filter
variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}
lemma extract_zero {J : Type} [Finite J] (deg : J → ℤ)
    (S : Submodule ℂ (J → ℂ))
    (x : J → ℂ) (hx : ∀ t : ℂ, t ≠ 0 → (fun i => t ^ deg i * x i) ∈ S) :
    (fun i => if deg i = 0 then x i else 0) ∈ S := by
  let := Fintype.ofFinite J
  suffices h : ∀ s : Finset ℤ, (∀ i, deg i ≠ 0 → deg i ∉ s → x i = 0) →
      (fun i => if deg i = 0 then x i else 0) ∈ S from
    h (Finset.univ.image deg) (fun i _ hi => (hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    convert hx 1 one_ne_zero using 1
    funext i
    simp
    exact fun h => (hs i h (by simp)).symm
  | @insert d s _ ih =>
    intro hs
    by_cases hd : d = 0
    · exact ih x hx fun i h hi => hs i h (by simpa [hd, h])
    let a := (1 - (2:ℂ)^d)⁻¹
    let y (i) := a * ((2:ℂ)^deg i - 2^d) * x i
    have ne : 1 - (2:ℂ)^d ≠ 0 := by
      have h := (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne (Ne.symm hd)
      simpa using (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    have eq : (fun i => if deg i = 0 then x i else 0) =
        (fun i => if deg i = 0 then y i else 0) := by
      funext i
      split
      · next h =>
          unfold y a
          rw [h, zpow_zero, inv_mul_cancel₀ ne, one_mul]
      · rfl
    rw [eq]
    refine ih y ?_ ?_
    · intro t ht
      convert S.smul_mem a (S.sub_mem (hx (t*2) (mul_ne_zero ht (by norm_num)))
        (S.smul_mem ((2:ℂ)^d) (hx t ht))) using 1
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zpow, y]
      ring
    · intro i hi hi'
      by_cases he : deg i = d
      · simp [y, he]
      · simp [y, hs i hi (by simpa [he])]
namespace LaurentLift
variable (E) (n)
public def grade (x : Fin n → X) : ℤ := ∑ k, E.degree (x k)
public def power (t : ℂ) : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x))
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring
lemma power_apply (t T x) :
    E.power n t T x =
      t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) := rfl
lemma power_tpi {t : ℂ} (ht : t ≠ 0) (F : Fin n → I → ℂ) :
    E.power n t (tpi F) = tpi fun k => E.eval t (F k) := by
  funext
  have h (f : Fin n → ℤ) (s : Finset (Fin n)) : t^(∑ i ∈ s, f i) = ∏ i ∈ s, t^(f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ht, ih]
  simp [power_apply, eval, grade, Finset.prod_mul_distrib,
    h, mul_assoc]
lemma power_tpow {t : ℂ} (ht : t ≠ 0) (T) :
    E.power n t (tpow T n) = tpow (E.eval t T) n :=
  power_tpi _ _ ht _
lemma power_symmetric (t) {T} (hT : IsSymmetric T) :
    IsSymmetric (E.power n t T) := by
  intro σ x
  simp only [power_apply, grade]
  rw [isSymmetric_tpow E.sign n σ x, ← Function.comp_assoc, hT σ]
  rw [← Equiv.sum_comp σ (fun k => E.degree (x k))]
  rfl
public def leadingSign (x : Fin n → X) : ℤ :=
  if E.grade n x = 0 then tpow E.sign n x else 0
public def extract : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := E.leadingSign n x * T (E.row ∘ x)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
lemma extract_apply (T x) :
    E.extract n T x = E.leadingSign n x * T (E.row ∘ x) := rfl
lemma extract_mem [Finite X] (S : Submodule ℂ ((Fin n → X) → ℂ))
    {T} (h : ∀ t : ℂ, t ≠ 0 → E.power n t T ∈ S) :
    E.extract n T ∈ S := by
  simpa only [show E.extract n T = _ from funext (E.extract_apply n T), leadingSign,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul] using
    extract_zero (E.grade n) S
      (fun x => ((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) h
lemma norm_extract_le (T) (x) :
    ‖E.extract n T x‖ ≤ ‖T (E.row ∘ x)‖ := by
  rw [extract_apply, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  suffices |E.leadingSign n x| ≤ 1 by exact_mod_cast this
  unfold leadingSign
  split
  · rw [tpow_apply, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => E.bound _)
  · simp
lemma extract_tpow (Y : I → ℤ)
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0) :
    E.extract n (tpow (fun i => (Y i : ℂ)) n) = tpow (E.leading fun i => Y i) n := by
  funext x
  simp only [extract_apply, leadingSign, tpow_apply, Function.comp_apply,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul, Int.cast_prod,
    ← Finset.prod_mul_distrib, leading]
  by_cases hz : ∀ i, E.degree (x i) = 0
  · simp [grade, hz]
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k =>
    if E.degree (x k) = 0 then (E.sign (x k) : ℂ) * Y (E.row (x k)) else 0) (if_neg hi)]
  split
  · next hg =>
      obtain ⟨j, hj⟩ : ∃ j, E.degree (x j) < 0 := by
        by_contra! nn
        exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp hg i (Finset.mem_univ i))
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact_mod_cast hdeg _ hj
  · rfl
end LaurentLift
lemma eventually_extract [Finite X] (E : LaurentLift I X)
    (hwidth : Width L.supp 100) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) →
      (∀ T ∈ A, ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP (L.pow n) (E.extract n U) (p + ε*n) := by
  filter_upwards [eventually_tp_span (S := Plane) (I := X) hwidth.nonneg hε] with n hn
  intro p A hs ht U hu
  let B := {V | IsSymmetric V ∧ TP (L.pow n) V p}
  refine hn _ (L.pow n) (hwidth.subset (L.supp_pow _)) LinearMap.id p B
    (fun _ h => h.1) (fun _ h => h.2) (E.extract n U) ?_
  have h : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap (E.extract n) :=
    Submodule.span_le.mpr fun T hT => E.extract_mem n (Submodule.span ℂ B) (T := T) fun t hne =>
      Submodule.subset_span ⟨E.power_symmetric n t (hs T hT), ht T hT t hne⟩
  exact h hu
public def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)
public def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) : Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}
lemma symmetric_of_close {a : (Fin n → I) → ℂ} {d : (Fin n → I) → ℤ}
    (hs : IsSymmetric a) (hc : ∀ i, ‖a i - d i‖ < 1/2) :
    IsSymmetric (fun i => (d i : ℂ)) := by
  intro σ i
  have h : ‖(d (i ∘ σ) : ℂ) - d i‖ < 1 := by
    calc
      _ ≤ ‖(d (i ∘ σ) : ℂ) - a (i ∘ σ)‖ + ‖a (i ∘ σ) - d i‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ < 1/2 + 1/2 := add_lt_add (by rw [norm_sub_rev]; exact hc _)
        (by rw [hs]; exact hc _)
      _ = _ := by norm_num
  rw [← Int.cast_sub, Complex.norm_intCast] at h
  have : |d (i ∘ σ) - d i| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  exact congrArg _ (by omega : d (i ∘ σ) = d i)
variable {w g d h B : ℝ} {Y : I → ℤ}
lemma word_card [Fintype I] (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ)^(B*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Fintype.card_eq_nat_card,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  gcongr
lemma far [Finite I] [RobustPrice]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hh : 0 < h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h))
    {u v : ℕ} (hslope : u*(h+g/4) < v*(g/4)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Z ∈ cheapSpan L E w g n, (∀ i, ∃ c : ℤ, Z i = (c : ℂ)/2^(u*n)) →
      ∀ D : (Fin n → I) → ℤ, (∀ i, (2:ℤ)^(v*n) ∣ D i) →
      (∀ i, ‖tpow (fun j => (Y j : ℂ)) n i - Z i - D i‖ ≤ (2:ℝ)^(-2*B*n)) →
      False := by
  have : Finite X := hY.finite
  let := Fintype.ofFinite X
  have hg4 : 0 < g/4 := by positivity
  filter_upwards [
    RobustPrice.obstruction hY hg4 (by positivity) hslope,
    eventually_extract E hwidth hg4,
    eventually_ge_atTop 1] with n hr hp hn
  intro Z hZ hden D hdiv herr
  let Yc : I → ℂ := fun j => Y j
  let Dc : (Fin n → I) → ℂ := fun i => D i
  refine hr ⟨E.extract n Z, E.extract n Dc, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [show (w-g/4)*n = (w-g/2)*n + g/4*n by ring]
    exact hp _ _ (fun _ h => h.1) (fun _ h => h.2) Z hZ
  ·
    rw [show (w+(h+g/4))*n = n*(w+h) + g/4*n by ring]
    have hs : IsSymmetric (tpow Yc n - Z) := by
      change (tpow Yc n - Z) ∈ symmetricSpace I ℂ n
      refine (symmetricSpace I ℂ n).sub_mem (isSymmetric_tpow Yc n) ?_
      exact span_le_symmetricSpace (fun _ h => h.1) hZ
    have hd : IsSymmetric Dc := by
      refine symmetric_of_close hs fun i => (herr i).trans_lt ?_
      rw [one_div, ← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have hbn := mul_le_mul hB (show (1:ℝ) ≤ n by exact_mod_cast hn)
        (by norm_num) (by linarith)
      linarith
    refine hp _ _ ?_ ?_ Dc hd.mem_span_tpow
    · rintro _ ⟨T, rfl⟩
      exact isSymmetric_tpow T n
    · rintro _ ⟨T, rfl⟩
      intro t ht
      rw [E.power_tpow n ht]
      exact (hexpensive T t ht).tpow n
  · intro x
    obtain ⟨c, hc⟩ := hden (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    rw [LaurentLift.extract_apply, hc, Int.cast_mul, mul_div_assoc]
  · intro x
    obtain ⟨c, hc⟩ := hdiv (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    simp only [LaurentLift.extract_apply, Dc, hc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [← E.extract_tpow n Y hdeg]
    calc
      _ ≤ ∑ _x : Fin n → X, (2:ℝ)^(-2*B*n) := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [← Pi.sub_apply, ← map_sub]
        exact (E.norm_extract_le ..).trans (herr _)
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(-2*B*n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (word_card hX n) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)]
lemma exists_parameters (hB : 100 ≤ B) (hg : 0 < g) (hgh : g ≤ h) :
    ∃ u v : ℕ, u * (h + g/4) < v * (g/4) ∧
      20 * B ≤ u ∧ (v : ℝ) + 10 * B ≤ 10^6 * B * h/g := by
  have hp := hg.trans_le hgh
  have b : 0 < B := by linarith
  let u := ⌈20*B⌉₊
  let v := ⌈1000*B*h/g⌉₊
  have hu : (u : ℝ) < 21*B :=
    (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
  refine ⟨u, v, ?_, Nat.le_ceil _, ?_⟩
  · have hv : 1000*B*h ≤ v*g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
    calc
      _ < (21*B)*(h+g/4) := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_pos b hp]
  · have hv : (v : ℝ) < 1000*B*h/g+1 := Nat.ceil_lt_add_one (by positivity)
    refine (add_le_add_left hv.le _).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_le_mul_of_nonneg_right hB hp.le]
lemma mesh_numeric [Fintype I] (hB : 100 ≤ B) (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    {u : ℕ} (hu : 20*B ≤ u) (hn : 0 < n) :
    (Fintype.card (Fin n → I) : ℝ) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) <
      ((2^(u*n) : ℤ) : ℝ) ∧
    (Fintype.card (Fin n → I) : ℝ)^2 / (2:ℝ)^(10*B*n) ≤ (2:ℝ)^(-2*B*n) := by
  have two : (0:ℝ) < 2 := by norm_num
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · calc
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) := by
        gcongr; exact word_card hI n
      _ < _ := by
        push_cast
        rw [← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_natCast (2:ℝ) (u*n),
          Nat.cast_mul]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        rw [← add_mul, ← add_mul]
        exact mul_lt_mul_of_pos_right (by linarith) hn'
  · calc
      _ ≤ ((2:ℝ)^(B*n))^2 / (2:ℝ)^(10*B*n) := by
        gcongr; exact word_card hI n
      _ ≤ _ := by
        rw [sq, ← Real.rpow_add two, ← Real.rpow_sub two]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB hn'.le]
lemma eventually_probe [Fintype I] [RobustPrice] [Arith.TransferLaws]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hgh : g ≤ h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ p : Probe I Y (cheapTest L E w g) (B+1) (10^6*B*h/g), p.n = n := by
  obtain ⟨u, v, hslope, hu, hv⟩ := exists_parameters hB hg hgh
  filter_upwards [
    far hdeg hY hwidth hB hX hg (hg.trans_le hgh) hexpensive hslope,
    eventually_gt_atTop 0] with n hfar hn
  obtain ⟨hgap, herror⟩ := mesh_numeric hB hI hu hn
  obtain ⟨f, hf, hnon, hann⟩ :=
    mesh_separate (cheapSpan L E w g n) (tpow Y n)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨z, d, hz, herr⟩
        refine hfar
          (((2:ℂ)^(u*n))⁻¹ • (fun i => (z i : ℂ)))
          (Submodule.smul_mem _ _ hz)
          (fun i => ⟨z i, (div_eq_inv_mul ..).symm⟩)
          (fun i => 2^(v*n)*d i) (fun i => dvd_mul_right ..) ?_
        intro i
        let r : ℝ := (tpow Y n i : ℤ) - (z i : ℝ) / (2^(u*n) : ℤ) -
          ((2^(v*n) : ℤ) : ℝ) * (d i : ℝ)
        have hr : ‖(r:ℂ)‖ ≤ (2:ℝ)^(-2*B*n) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (herr i).trans herror
        simpa [r, tpow, div_eq_inv_mul] using hr)
  refine ⟨⟨n, hn, f, ?_, hnon, ?_⟩, rfl⟩
  · intro i
    refine (hf i).trans ?_
    rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  · intro x sym int house cheaply
    refine hann x int house fun σ =>
      Submodule.subset_span ⟨fun π i => congrArg σ (sym π i), cheaply σ⟩
variable {θ : ℝ} {j : ℕ}
lemma logb_choose_le (hθ : 0 ≤ θ) (hj : (j:ℝ) ≤ θ*n) (hjn : j ≤ n) :
    Real.logb 2 (n.choose j) ≤ 4 * √θ * n := by
  rcases hθ.eq_or_lt with h|h
  · subst θ
    simp only [zero_mul, Nat.cast_nonpos] at hj
    simp [hj]
  let x := √θ
  have hx : 0 < x := Real.sqrt_pos.mpr h
  have sq : x * x = θ := Real.mul_self_sqrt hθ
  change _ ≤ 4 * x * n
  have hpow : x^j * n.choose j ≤ (x+1)^n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum
      (f := fun i => x^i * (n.choose i : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast Nat.choose_pos hjn)]
  have hjx : j * x⁻¹ ≤ n * x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx, mul_assoc, sq, mul_comm (n : ℝ)]
    exact hj
  calc
    _ ≤ x⁻¹ ^ j * (x+1)^n := by
      rwa [inv_pow, le_inv_mul_iff₀ (pow_pos hx j)]
    _ ≤ (Real.exp x⁻¹)^j * (Real.exp x)^n := by
      gcongr
      · linarith [Real.add_one_le_exp x⁻¹]
      · exact Real.add_one_le_exp x
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
      have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ n * x by positivity)]
lemma cheap_split [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : I → ℂ}
    (ha : E.Price L a (w-g)) (hb : E.Price L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    cheapTest L E w g n (splitPower n j a b) := by
  let word (s : Finset (Fin n)) (i : Fin n) : I → ℂ :=
    if i ∈ s then b else a
  have hword : splitPower n j a b = ∑ s ∈ Finset.univ.powersetCard j, tpi (word s) := by
    funext x
    simp only [splitPower_sum_ite, Finset.sum_apply, tpi_apply, word, ite_apply]
  intro t ht
  rw [hword, map_sum]
  refine ((TP.sum_finset (p := (w-g)*n + 2*d*j)
    (s := Finset.univ.powersetCard j) (T := fun s => E.power n t (tpi (word s)))
    (hwidth.subset (L.supp_pow _)) ?_).congr (fun x => by rw [Finset.sum_apply])).mono ?_
  · intro s hs
    rw [E.power_tpi n ht]
    have hi (i : Fin n) : TP L (E.eval t (word s i))
        ((w-g) + if i ∈ s then 2*d else 0) := by
      unfold word
      split
      · exact (hb t ht).mono (by linarith)
      · simpa using ha t ht
    apply (TP.tpi hi).mono
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp only [Finset.sum_const, Finset.card_univ, Finset.univ_inter, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    linarith only [logb_choose_le hθ hj hjn,
      mul_le_mul_of_nonneg_left hj (hg.le.trans hgd),
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n)]
lemma tp_splitPower [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : X → ℂ}
    (ha : TP L a (w-g)) (hb : TP L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    TP (L.pow n) (splitPower n j a b) ((w-g/2)*n) := by
  let E : LaurentLift X X := ⟨⟨id, fun _ => 1, by simp⟩, fun _ => 0⟩
  have eval (t c) : E.eval t c = c := by funext; simp [LaurentLift.eval, E]
  have pow (T) : E.power n 1 T = T := by funext; simp [LaurentLift.power_apply, E]
  rw [← pow (splitPower n j a b)]
  exact cheap_split hwidth hg hgd hθ hrate (fun t _ => by rwa [eval])
    (fun t _ => by rwa [eval]) hj hjn 1 one_ne_zero
lemma pair_vanishes [Fintype I] [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {H : ℝ} (p : Probe I Y (cheapTest L E w g) (B+1) H)
    (a b : I → qbar)
    (ha : Atom (E.Price L) B (w-g) a)
    (hb : Atom (E.Price L) B (w+d) b) :
    PairVanishes p.f θ a b := by
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine p.annihilate (splitPower p.n j a b)
    (fun e i => splitPower_perm _ _ _ _ i e)
    (isIntegral_splitPower ha.integral hb.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    exact norm_splitPower_le_bits (ha.house σ) (hb.house σ) j i
  · intro σ
    rw [show σ ∘ splitPower p.n j a b = splitPower p.n j (σ ∘ a) (σ ∘ b) from
      funext (map_splitPower σ _ _ _ _)]
    exact cheap_split hwidth hg hgd hθ hrate (ha.cheap σ) (hb.cheap σ) hj hjn
theorem LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : LaurentMultiplicity := by
  constructor
  intro I X _ L E Y w hdeg hY hw B h g d θ hB hI hX hg hgd _ hdh hexp hθ _ hrate
  let := Fintype.ofFinite I
  have : Finite X := hY.finite
  filter_upwards [eventually_probe hdeg hY hw hB hI hX hg (hgd.trans hdh) hexp]
  rintro _ ⟨p, rfl⟩
  refine ⟨p.f, p.small, ?_, pair_vanishes hw hg hgd hθ hrate p⟩
  simpa [splitDot_zero, dotProduct] using p.nonzero
theorem Multiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : Multiplicity :=
  @multiplicity_of_laurentMultiplicity LaurentMultiplicity.assemblyStep
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Finset
public def ArchCost (K : Type*) [NormedField K] (c : ℝ) : Prop :=
  c = 1 ∨ (c = 0 ∧ IsUltrametricDist K)
variable {K : Type*} [NormedField K] {c : ℝ}
namespace ArchCost
lemma nonneg (h : ArchCost K c) : 0 ≤ c := by rcases h with rfl | ⟨rfl, _⟩ <;> norm_num
lemma cast (h : ArchCost K c) {z : ℤ} {B : ℝ} (hz : |(z : ℝ)| ≤ exp B) :
    ‖(z : K)‖ ≤ exp (c * B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · rw [one_mul]
    apply le_trans _ hz
    simpa [Int.norm_eq_abs] using norm_zsmul_le z (1 : K)
  · simpa using IsUltrametricDist.norm_intCast_le_one K z
lemma sum (h : ArchCost K c) {ι : Type*} {s : Finset ι} {x : ι → K} {D B : ℝ}
    (hs : s.card ≤ exp D) (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∑ i ∈ s, x i‖ ≤ exp (c * D + B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · apply (norm_sum_le_of_le s hx).trans
    simpa [Real.exp_add] using mul_le_mul_of_nonneg_right hs (Real.exp_pos B).le
  · simpa using
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos B).le hx
lemma add (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x+y‖ ≤ exp (c + B) := by
  let z : Fin 2 → K := ![x,y]
  have h' := h.sum (s := univ) (x := z) (D := 1) (B := B)
    (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (by intro i _; fin_cases i <;> simpa [z])
  simpa [z, Fin.sum_univ_two] using h'
lemma sub (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x-y‖ ≤ exp (c + B) := by
  rw [sub_eq_add_neg]
  exact h.add hx (by simpa using hy)
end ArchCost
lemma expbound_mul {x y : K} {B C : ℝ} (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp C) :
    ‖x*y‖ ≤ exp (B+C) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
lemma expbound_prod {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∏ i ∈ s, x i‖ ≤ exp (s.card * B) := by
  rw [norm_prod, Real.exp_nat_mul, ← prod_const]
  exact prod_le_prod (fun _ _ ↦ norm_nonneg _) hx
private lemma expbound_weaken {x : K} {A B : ℝ}
    (hx : ‖x‖ ≤ exp A) (h : A ≤ B) : ‖x‖ ≤ exp B :=
  hx.trans (Real.exp_le_exp.mpr h)
open Polynomial
private lemma powerset_bound {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    ((s.powersetCard j).card : ℝ) ≤ exp n := by
  have hc : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  have h : (s.powersetCard j).card ≤ 2^n := by
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hc)
  apply (show ((s.powersetCard j).card : ℝ) ≤ 2^n by exact_mod_cast h).trans
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) n
variable {I : Type*} [Fintype I] {n : ℕ}
lemma norm_splitDot_step [Infinite K] (hc : ArchCost K c)
    {f : (Fin n → I) → ℤ} {a b e : I → K} {D F θ θ' H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (ha : ∀ i, ‖a i‖ ≤ exp H)
    (hb : ∀ i, ‖b i‖ ≤ exp H)
    (hP : 0 ≤ P)
    (he : ∀ i, ‖e i‖ ≤ exp (H-P))
    (hvan : 0 < P → ∀ t : K, PairVanishes f θ' (a - e) (b + t • e))
    {j : ℕ} (hj : (j : ℝ) ≤ θ*n) :
    ‖splitDot f j a b‖ ≤ exp ((c * (D + F + 4) + H - (θ'-θ)*P)*n) := by
  let B := (c + H - (θ'-θ)*P) * n
  have hsub (x) : ‖(a-e) x‖ ≤ exp (c + H) :=
    hc.sub (ha x) (expbound_weaken (he x) (sub_le_self _ hP))
  rw [show a = a-e+e from (sub_add_cancel ..).symm, splitDot_translate]
  apply expbound_weaken (hc.sum (D := n) (B := c*(n*D) + (c*n + (c*n + (c*(F*n)+B))))
    (by simpa using Real.add_one_le_exp n) ?_)
  · unfold B; apply le_of_eq; ring
  intro k hk
  by_cases hk' : 0 < P ∧ (k : ℝ) ≤ θ'*n
  · rw [PairVanishes.rev_dir (hvan hk'.1) k hk'.2, coeff_zero, norm_zero]
    exact (Real.exp_pos _).le
  simp only [coeff_splitDot, Finset.mul_sum, Finset.sum_mul]
  have hd : ((univ : Finset (Fin n → I)).card : ℝ) ≤ exp (n*D) := by
    simpa [Fintype.card_fun, Real.exp_nat_mul] using pow_le_pow_left₀
      (Nat.cast_nonneg _) hD n
  refine hc.sum hd fun i _ ↦ hc.sum (powerset_bound ..) fun s hs ↦
    hc.sum (powerset_bound ..) fun t ht ↦ expbound_mul (hc.cast (hf i)) ?_
  apply expbound_weaken (expbound_mul (expbound_mul
    (expbound_prod fun _ _ ↦ hb _) (expbound_prod fun _ _ ↦ he _))
    (expbound_prod fun _ _ ↦ hsub _))
  obtain ⟨hs, hks⟩ := mem_powersetCard.mp hs
  obtain ⟨ht, hjt⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset ht, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card ht), Nat.cast_sub (card_le_card hs), hks, hjt,
    card_univ, Fintype.card_fin]
  have hgain : (θ'-θ)*n*P ≤ ((k:ℝ)-j)*P := by
    rcases hP.eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hk'' : θ'*n < (k:ℝ) := lt_of_not_ge fun h ↦ hk' ⟨hpos,h⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hj,hk'']) hP
  unfold B
  linarith only [hgain, mul_nonneg hc.nonneg (Nat.cast_nonneg (α:=ℝ) k)]
lemma PairVanishes.far {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ}
    (h : PairVanishes f θ a ((fun i ↦ (Y i : ℂ)) - a))
    {D F H P : ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hY : ∀ i, |(Y i : ℝ)| ≤ exp H)
    (hne : splitDot f 0 Y 0 ≠ 0)
    (hP : 0 ≤ P) (hgain : D + F + 4 + H < θ*P) :
    ¬ (∀ i, ‖(Y i : ℂ) - a i‖ ≤ exp (H-P)) := by
  intro he
  let y := (Int.castRingHom ℂ) ∘ Y
  have hy (i) : ‖y i‖ ≤ exp H := by simpa [y] using hY i
  have hv (_ : 0 < P) (t : ℂ) : PairVanishes f θ (y-(y-a)) (0 + t • (y-a)) := by
    rw [sub_sub_cancel, zero_add]
    exact h.smul_right _
  have hlo : 1 ≤ ‖splitDot f 0 y 0‖ := by
    rw [show (0 : I → ℂ) = (Int.castRingHom ℂ) ∘ (0 : I → ℤ) by ext; simp,
      ← map_splitDot, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  apply not_lt_of_ge hlo
  apply lt_of_le_of_lt <| norm_splitDot_step (θ := 0) (e := y-a)
    (Or.inl rfl) hD hf hy (fun _ ↦ by simpa using (Real.exp_pos H).le)
    hP he hv (by simp)
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith only [hgain]) (by exact_mod_cast hn)
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb
theorem ArchCost.emb {K : Type*} [Field K] (v : Emb K) :
    ArchCost (completedAt v.base) (v.arch 1) := by
  unfold arch
  split
  case isTrue => exact Or.inl rfl
  case isFalse h => exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem vanish_adelic {x : K} {H : Emb K → ℝ} (hH : light H) (h : mean K H < 0)
    (hx : ∀ v : Emb K, ‖v.cHom x‖ ≤ exp (H v)) :
    x = 0 := by
  by_contra hx'
  apply not_le.mpr h
  rw [← Emb.product_formula x]
  apply Emb.mean_mono (light_log x) hH
  intro v
  exact (Real.log_le_iff_le_exp (v.abv.pos hx')).mpr (by simpa using hx v)
variable {I : Type*} [Fintype I] {n : ℕ}
theorem PairVanishes.step {f : (Fin n → I) → ℤ} {a b : I → K}
    {D F θ θ' : ℝ} {H P : Emb K → ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hP₀ : ∀ v, 0 ≤ P v)
    (ha : ∀ (v : Emb K) i, ‖v.cHom (a i)‖ ≤ exp (H v))
    (hb : ∀ (v : Emb K) i, ‖v.cHom (b i)‖ ≤ exp (H v))
    (hcost : D + F + 4 + mean K H < (θ'-θ)*mean K P)
    (hstep : ∀ v : Emb K, 0 < P v →
      ∃ e, (∀ i, ‖e i‖ ≤ exp (H v - P v)) ∧
        (∀ t : completedAt v.base, PairVanishes f θ' (v.cHom ∘ a - e) (v.cHom ∘ b + t • e))) :
    PairVanishes f θ a b := by
  intro j hj
  have hd := light_arch (K := K) (D+F+4)
  apply vanish_adelic (((hd.add hH).sub (hP.const_mul (θ'-θ))).const_mul n)
  · rw [mean_const_mul, mean_sub, mean_add, mean_arch, mean_const_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.mpr hcost)
  intro v
  have heq : v.arch (D+F+4) = v.arch 1 * (D+F+4) := by
    unfold arch; split <;> simp
  rw [map_splitDot, mul_comm (n : ℝ), heq]
  by_cases h : 0 < P v
  · obtain ⟨e, he, hv⟩ := hstep v h
    exact norm_splitDot_step (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v) he (fun _ => hv) hj
  · exact norm_splitDot_step (e := 0) (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v)
      (fun _ => by simpa using (Real.exp_pos _).le) (fun h' => (h h').elim) hj
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb
variable {X : Type} {L : Layout Plane X} {B : ℝ} {n : ℕ}
    {f : (Fin n → X) → ℤ} {θ : ℝ}
lemma pow_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^r ≤ exp r := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simpa using mul_le_mul_of_nonneg_right this hr
lemma pow_neg_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^(-r) ≤ exp (-(r/2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : 1/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right this hr]
lemma saving_vanish [Fintype X] {Y : X → ℤ}
    (hy : ∀ x, |(Y x : ℝ)| ≤ 1)
    {p q H δ Q D F : ℝ}
    (hyp : TP L (fun x => Y x) p)
    (hwidth : Width L.supp 100)
    (hn : 0 < n) (hB : 0 ≤ B)
    (hD : (Fintype.card X : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hsep : ∀ a b, Atom (TP L) (B+1) q a → Atom (TP L) (B+1) (p+100) b →
      PairVanishes f θ a b)
    (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hcost : D + F + 4 + H < (θ/2)*(Q/2*δ))
    {T : X → qbar} (hT : Saving L B p q H δ Q T) :
    PairVanishes f (θ/2) (fun x => (T x : ℂ)) (fun x => Y x) := by
  have packetY : (fun x => (Y x : ℂ)) ∈ packet L B p := by
    have h : Atom (TP L) B p (fun x => (Y x : qbar)) :=
      ⟨fun _ => isIntegral_algebraMap,
       fun σ i => by
         rw [map_intCast, Complex.norm_intCast]
         exact (hy i).trans (Real.one_le_rpow (by norm_num) hB),
       fun σ => by simpa [Function.comp_def]⟩
    simpa using h.mem_packet
  obtain ⟨P, hP, hm, hP₀, hact⟩ :=
    hT.close.alloc none qbar.val.toRingHom (div_nonneg hQ (show (0:ℝ) ≤ 2 by norm_num))
  suffices PairVanishes f (θ/2) T (fun x => Y x) by
    simpa [Function.comp_def] using this.map qbar.val.toRingHom
  have ft := Set.finite_range T
  apply PairVanishes.step (θ' := θ) hn hD hf (light_logsAff ft) hP hP₀
  · intro v i
    rw [norm_cHom]
    exact v.abv_le_exp_logsAff ft i
  · intro v i
    rw [norm_cHom]
    refine (v.abv_intCast_le (a := 0) (by simpa using hy i)).trans (Real.exp_le_exp.mpr ?_)
    simpa [arch] using v.logsAff_nonneg ft
  · rw [mean_logsAff ft, show θ-θ/2 = θ/2 by ring]
    exact (add_le_add le_rfl hT.height).trans_lt
      (hcost.trans_le <| mul_le_mul_of_nonneg_left hm (div_nonneg hθ (show (0:ℝ) ≤ 2 by norm_num)))
  intro v hv
  have hnlogs := v.logsAff_nonneg ft
  obtain ⟨eq, σ, ⟨U, hU, herr⟩, rfl⟩ := hact v hv
  rw [eq, cHom_galois]
  let V (x) := (σ (T x) : ℂ)
  refine ⟨V - U, fun x => ?_, ?_⟩
  · exact (herr x).trans <| (pow_neg_le_exp hQ).trans <| Real.exp_le_exp.mpr
      (by simpa using sub_le_sub hnlogs (show Q/2 ≤ Q/2 from le_rfl))
  let φ : qbar →+* ℂ := qbar.val.toRingHom.comp (σ : qbar →+* qbar)
  change ∀ t : ℂ, PairVanishes f θ (V - (V - U)) ((φ ∘ fun x => ↑(Y x)) + t • (V - U))
  rw [sub_sub_cancel, show (φ ∘ fun x => ↑(Y x)) = _ from funext fun _ => map_intCast φ _]
  intro t
  rw [smul_sub, ← add_sub_assoc, sub_eq_add_neg, ← neg_smul]
  apply PairVanishes.add_base
  have hV : V ∈ packet L B p := galois_mem_packet hT.packet_mem σ
  have hd := add_mem_packet packetY (smul_mem_packet hV t) hwidth
  rw [max_self] at hd
  apply PairVanishes.of_zcl_left hU
  rintro _ ⟨a, ha, rfl⟩
  apply PairVanishes.of_zcl_right hd
  rintro _ ⟨b, hb, rfl⟩
  exact (hsep a b (ha.mono (by linarith only) le_rfl) hb).map qbar.val.toRingHom
lemma transfer_rate {d g : ℝ} (hd : 1000 ≤ d) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hrate : 10^4 * √θ * d ≤ g) :
    2 * (d+100) * θ + 400 * √θ ≤ g/2 := by
  have h : θ ≤ √θ := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg θ)]
lemma transfer_cost {h g : ℝ} (hB : 1000 ≤ B) (hh : 1000 ≤ h) (hg : 0 < g) (hg' : g ≤ 1) :
    B + 10^6 * (B+1) * (h+100)/g + 4 < 10^10 * B * h/g / 4 := by
  field_simp
  linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ B by linarith)]
lemma target_int {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) :
    ∃ y : X → ℤ, (∀ x, |(y x : ℝ)| ≤ 1) ∧ (fun x => (y x : ℂ)) = Y := by
  classical
  refine ⟨fun x => if Y x = 0 then 0 else 1, fun x => ?_, funext fun x => ?_⟩
  all_goals rcases hY.zero_or_one x with h|h <;> simp [h]
theorem Transfer.assemblyStep [Multiplicity] : Transfer where
  obstruction {X L Y w} hY hwidth {B h g d θ} hB hX hg hg' hd hdh hexpensive hθ hθ' hrate
      {H δ Q P} hH _ hQ hP hsaving href {U} hU hclose := by
    obtain ⟨y, hy, rfl⟩ := target_int hY
    have := hY.finite
    let := Fintype.ofFinite X
    have hB₀ : 0 ≤ B := by linarith only [hB]
    have hh : 1000 ≤ h := hd.trans hdh
    have hh₀ : 0 ≤ h := by linarith only [hh]
    have hev := Multiplicity.exists_sep hY hwidth (B := B+1) (h := h+100)
      (by linarith only [hB])
      (hX.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only))
      hg (d := d+100) (by linarith only [hd, hg']) (by linarith only [hd])
      (by linarith only [hdh]) (fun T => (hexpensive T).mono (by linarith only))
      hθ.le (by linarith only [hθ']) (transfer_rate hd hθ hθ' hrate)
    obtain ⟨n, hn, f, hf, hne, hsep⟩ :=
      ((Filter.eventually_gt_atTop (0 : ℕ)).and hev).exists
    rw [← add_assoc] at hsep
    have hdCard : (Fintype.card X : ℝ) ≤ exp B := by
      rw [← Nat.card_eq_fintype_card]
      exact hX.trans (pow_le_exp hB₀)
    have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
    have hc := transfer_cost hB hh hg hg'
    have hv : PairVanishes f (θ/2) U (fun x => (y x : ℂ)) := by
      apply PairVanishes.of_zcl_left hU
      rintro _ ⟨T, hT, rfl⟩
      exact saving_vanish hy (hY.tp.mono (by linarith only [hd])) hwidth hn hB₀ hdCard hf'
        hsep hθ.le hQ (by linarith only [hc, hsaving, hH]) hT
    have hv' := hv.add_base (-1)
    rw [neg_one_smul, ← sub_eq_add_neg] at hv'
    exact hv'.far (H := 0) (P := P/2) hn hdCard hf'
      (by simpa using hy) (by simpa [splitDot_zero] using hne) (by positivity)
      (by linarith only [hc, href])
      (fun x => by rw [zero_sub]; exact (hclose x).trans <| pow_neg_le_exp hP)
end OAI.NumberTheory.Transcendence.Tensor.Dual
end


namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1_H3_R1

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential

def H1 : Prop := Arith.TransferLaws ∧ Tensor.RobustPrice
def H2 : Prop := Tensor.Dual.Transfer → Braid.NoBraid
def H3 : Prop := Braid.NoBraid → Readout.NoApprox
def H4 : Prop := Probe.Supply → Readout.NoApprox → Probe.NoPacket

theorem main : H1 → H2 → H3 → H4 → OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1.H3 := by
  intro ⟨hTL, hRP⟩ h2 h3 h4
  haveI := hTL; haveI := hRP
  haveI hM : Tensor.Dual.Multiplicity := Tensor.Dual.Multiplicity.assemblyStep
  have hT : Tensor.Dual.Transfer := Tensor.Dual.Transfer.assemblyStep
  have hS : Probe.Supply := @Probe.Supply.assemblyStep (@Probe.Windows.assemblyStep)
  exact h4 hS (h3 (h2 hT))

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1_H3_R1
