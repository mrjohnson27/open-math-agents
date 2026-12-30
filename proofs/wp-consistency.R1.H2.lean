import OMAReductions.R_wp_consistency_R1

-- Proof of wp-consistency.R1.H2 (Scott's normal measure theorem inside a ZFC model E)
-- Credit: @GusEllerm

namespace OMA.P_wp_consistency_R1_H2

open FirstOrder FirstOrder.Language OMA.S_wp_consistency

/-! ### 1. First-order definability DSL for `setLanguage` -/

private def DefRel (E : Membership) {n : ℕ} (P : (Fin n → ℕ) → Prop) : Prop :=
  ∃ φ : setLanguage.Formula (Fin n), ∀ v, Satisfies E φ v ↔ P v

private lemma def_mem (E : Membership) {n : ℕ} (i j : Fin n) :
    DefRel E (fun v => E (v i) (v j)) := by
  refine ⟨@BoundedFormula.rel setLanguage (Fin n) 0 2 MembershipSymbol.mem
    ![Term.var (Sum.inl i), Term.var (Sum.inl j)], fun v => ?_⟩
  rfl

private lemma def_eq (E : Membership) {n : ℕ} (i j : Fin n) :
    DefRel E (fun v => v i = v j) := by
  refine ⟨Term.equal (Term.var i) (Term.var j), fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize Term.equal
  rw [BoundedFormula.realize_bdEqual]
  rfl

private lemma def_not {E : Membership} {n : ℕ} {P : (Fin n → ℕ) → Prop}
    (h : DefRel E P) : DefRel E (fun v => ¬ P v) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.not, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize
  rw [BoundedFormula.realize_not]
  exact not_congr (hφ v)

private lemma def_and {E : Membership} {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : DefRel E P) (hQ : DefRel E Q) : DefRel E (fun v => P v ∧ Q v) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ ⊓ ψ, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize
  rw [BoundedFormula.realize_inf]
  exact and_congr (hφ v) (hψ v)

private lemma def_or {E : Membership} {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : DefRel E P) (hQ : DefRel E Q) : DefRel E (fun v => P v ∨ Q v) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ ⊔ ψ, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize
  rw [BoundedFormula.realize_sup]
  exact or_congr (hφ v) (hψ v)

private lemma def_imp {E : Membership} {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : DefRel E P) (hQ : DefRel E Q) : DefRel E (fun v => P v → Q v) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ.imp ψ, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize
  rw [BoundedFormula.realize_imp]
  exact imp_congr (hφ v) (hψ v)

private lemma def_iff {E : Membership} {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : DefRel E P) (hQ : DefRel E Q) : DefRel E (fun v => P v ↔ Q v) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ.iff ψ, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize
  rw [BoundedFormula.realize_iff]
  exact iff_congr (hφ v) (hψ v)

private lemma def_comp {E : Membership} {m n : ℕ} {P : (Fin m → ℕ) → Prop}
    (f : Fin m → Fin n) (hP : DefRel E P) : DefRel E (fun v => P (v ∘ f)) := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨Formula.relabel f φ, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies
  rw [Formula.realize_relabel]
  exact hφ (v ∘ f)

private lemma def_all {E : Membership} {n : ℕ} {P : (Fin (n + 1) → ℕ) → Prop}
    (hP : DefRel E P) : DefRel E (fun v => ∀ x, P (Fin.cons x v)) := by
  obtain ⟨φ, hφ⟩ := hP
  let g : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.cases (Sum.inr 0) Sum.inl
  let θ : setLanguage.BoundedFormula (Fin n) 1 := BoundedFormula.relabel g φ
  refine ⟨BoundedFormula.all θ, fun v => ?_⟩
  let : setLanguage.Structure ℕ := setStructure E
  unfold Satisfies Formula.Realize
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun a => ?_
  have hrel := BoundedFormula.realize_relabel (M := ℕ) (φ := φ) (g := g) (v := v)
    (xs := Fin.snoc (default : Fin 0 → ℕ) a)
  have hfn : (Sum.elim v ((Fin.snoc (default : Fin 0 → ℕ) a) ∘ Fin.castAdd 0) ∘ g) = Fin.cons a v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [g, Fin.snoc]
    · simp [g]
  have h0 : ((Fin.snoc (default : Fin 0 → ℕ) a) ∘ (Fin.natAdd 1 : Fin 0 → Fin (1 + 0))) =
      @default (Fin 0 → ℕ) Unique.instInhabited :=
    funext fun i => i.elim0
  rw [hfn, h0] at hrel
  have h2 := hφ (Fin.cons a v)
  unfold Satisfies Formula.Realize at h2
  exact hrel.trans h2

private lemma def_ex {E : Membership} {n : ℕ} {P : (Fin (n + 1) → ℕ) → Prop}
    (hP : DefRel E P) : DefRel E (fun v => ∃ x, P (Fin.cons x v)) := by
  have h := def_not (def_all (def_not hP))
  simpa only [not_forall, Classical.not_not] using h

private lemma sep_of_def {E : Membership} (hZFC : ModelsZFC E) {n : ℕ}
    {P : (Fin (n + 1) → ℕ) → Prop} (hP : DefRel E P) (v : Fin n → ℕ) (a : ℕ) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P (Fin.cons x v) := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨b, hb⟩ := hZFC.2.2.2.2.2.2.2.1 n φ v a
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => hφ (Fin.cons x v))⟩

private lemma rep_of_def {E : Membership} (hZFC : ModelsZFC E) {n : ℕ}
    {P : (Fin (n + 2) → ℕ) → Prop} (hP : DefRel E P) (v : Fin n → ℕ) (a : ℕ)
    (huniq : ∀ x, E x a → ∃! y, P (Fin.cons x (Fin.cons y v))) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ P (Fin.cons x (Fin.cons y v)) := by
  obtain ⟨φ, hφ⟩ := hP
  have hu' : ∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v)) := by
    intro x hx
    obtain ⟨y, hy, hyu⟩ := huniq x hx
    exact ⟨y, (hφ _).mpr hy, fun z hz => hyu z ((hφ _).mp hz)⟩
  obtain ⟨b, hb⟩ := hZFC.2.2.2.2.2.2.2.2.1 n φ v a hu'
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => hφ _)⟩

-- Basic definable set-theoretic predicates

private lemma def_isSubset (E : Membership) :
    DefRel E (fun v : Fin 2 → ℕ => IsSubset E (v 0) (v 1)) := by
  exact def_all (def_imp (def_mem E 0 1) (def_mem E 0 2))

private lemma def_isPair (E : Membership) :
    DefRel E (fun v : Fin 3 → ℕ => IsPair E (v 0) (v 1) (v 2)) := by
  exact def_all (def_iff (def_mem E 0 1) (def_or (def_eq E 0 2) (def_eq E 0 3)))

private lemma def_isUnion (E : Membership) :
    DefRel E (fun v : Fin 2 → ℕ => IsUnion E (v 0) (v 1)) := by
  exact def_all (def_iff (def_mem E 0 1) (def_ex (def_and (def_mem E 0 3) (def_mem E 1 0))))

private lemma def_isSuccessor (E : Membership) :
    DefRel E (fun v : Fin 2 → ℕ => IsSuccessor E (v 0) (v 1)) := by
  exact def_all (def_iff (def_mem E 0 1) (def_or (def_mem E 0 2) (def_eq E 0 2)))

private lemma def_isOrderedPair (E : Membership) :
    DefRel E (fun v : Fin 3 → ℕ => IsOrderedPair E (v 0) (v 1) (v 2)) := by
  have h1 : DefRel E (fun w : Fin 5 → ℕ =>
      IsPair E (w 1) (w 3) (w 3) ∧ IsPair E (w 0) (w 3) (w 4) ∧ IsPair E (w 2) (w 1) (w 0)) :=
    def_and (def_comp ![1, 3, 3] (def_isPair E))
      (def_and (def_comp ![0, 3, 4] (def_isPair E)) (def_comp ![2, 1, 0] (def_isPair E)))
  exact def_ex (def_ex h1)

private lemma def_graphValue (E : Membership) :
    DefRel E (fun v : Fin 3 → ℕ => GraphValue E (v 0) (v 1) (v 2)) := by
  exact def_ex (def_and (def_mem E 0 1) (def_comp ![0, 2, 3] (def_isOrderedPair E)))

private lemma def_isFunction (E : Membership) :
    DefRel E (fun v : Fin 3 → ℕ => IsFunction E (v 0) (v 1) (v 2)) := by
  have hpart1 : DefRel E (fun v : Fin 3 → ℕ =>
      ∀ p, E p (v 0) → ∃ x y, E x (v 1) ∧ E y (v 2) ∧ IsOrderedPair E p x y) :=
    def_all (def_imp (def_mem E 0 1) (def_ex (def_ex (def_and (def_mem E 1 4)
      (def_and (def_mem E 0 5) (def_comp ![2, 1, 0] (def_isOrderedPair E)))))))
  have hpart2 : DefRel E (fun v : Fin 3 → ℕ =>
      ∀ x, E x (v 1) → ∃ y, (E y (v 2) ∧ GraphValue E (v 0) x y) ∧
        ∀ z, (E z (v 2) ∧ GraphValue E (v 0) x z) → z = y) :=
    def_all (def_imp (def_mem E 0 2) (def_ex (def_and
      (def_and (def_mem E 0 4) (def_comp ![2, 1, 0] (def_graphValue E)))
      (def_all (def_imp (def_and (def_mem E 0 5) (def_comp ![3, 2, 0] (def_graphValue E))) (def_eq E 0 1))))))
  exact def_and hpart1 hpart2

private lemma def_isTransitiveSet (E : Membership) :
    DefRel E (fun v : Fin 1 → ℕ => IsTransitiveSet E (v 0)) := by
  exact def_all (def_all (def_imp (def_mem E 1 2) (def_imp (def_mem E 0 1) (def_mem E 0 2))))

/-! ### 2. Basic ZFC toolkit inside `E` -/

private lemma ext_eq {E : Membership} (hZFC : ModelsZFC E) {a b : ℕ}
    (h : ∀ x, E x a ↔ E x b) : a = b := hZFC.1 a b h

private lemma exists_empty {E : Membership} (hZFC : ModelsZFC E) :
    ∃ e, IsEmptySet E e := hZFC.2.1

private lemma exists_pair {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ p, IsPair E p a b := hZFC.2.2.1 a b

private lemma exists_union {E : Membership} (hZFC : ModelsZFC E) (a : ℕ) :
    ∃ u, IsUnion E u a := hZFC.2.2.2.1 a

private lemma exists_powerset {E : Membership} (hZFC : ModelsZFC E) (a : ℕ) :
    ∃ p, ∀ x, E x p ↔ IsSubset E x a := hZFC.2.2.2.2.1 a

private lemma exists_least {E : Membership} (hZFC : ModelsZFC E) {a : ℕ}
    (hne : ∃ x, E x a) : ∃ m, E m a ∧ ∀ y, E y a → ¬ E y m :=
  hZFC.2.2.2.2.2.2.1 a hne

private lemma exists_choice {E : Membership} (hZFC : ModelsZFC E) {a : ℕ}
    (hne : ∀ x, E x a → ∃ y, E y x) :
    ∃ u f, IsUnion E u a ∧ IsFunction E f a u ∧
      ∀ x y, E x a → GraphValue E f x y → E y x :=
  hZFC.2.2.2.2.2.2.2.2.2 a hne

private lemma exists_bunion {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨p, hp⟩ := exists_pair hZFC a b
  obtain ⟨u, hu⟩ := exists_union hZFC p
  refine ⟨u, fun x => (hu x).trans ?_⟩
  constructor
  · rintro ⟨y, hyp, hxy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (h | h)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), h⟩

private lemma exists_succ {E : Membership} (hZFC : ModelsZFC E) (a : ℕ) :
    ∃ s, IsSuccessor E s a := by
  obtain ⟨sa, hsa⟩ := exists_pair hZFC a a
  obtain ⟨u, hu⟩ := exists_bunion hZFC a sa
  refine ⟨u, fun x => (hu x).trans ?_⟩
  rw [hsa x, or_self]

private lemma exists_opair {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ p, IsOrderedPair E p a b := by
  obtain ⟨l, hl⟩ := exists_pair hZFC a a
  obtain ⟨r, hr⟩ := exists_pair hZFC a b
  obtain ⟨p, hp⟩ := exists_pair hZFC l r
  exact ⟨p, l, r, hl, hr, hp⟩

private lemma pair_inj {E : Membership} {p a b c d : ℕ}
    (h1 : IsPair E p a b) (h2 : IsPair E p c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := (h2 a).mp ((h1 a).mpr (Or.inl rfl))
  have hb : b = c ∨ b = d := (h2 b).mp ((h1 b).mpr (Or.inr rfl))
  have hc : c = a ∨ c = b := (h1 c).mp ((h2 c).mpr (Or.inl rfl))
  have hd : d = a ∨ d = b := (h1 d).mp ((h2 d).mpr (Or.inr rfl))
  omega

private lemma opair_inj {E : Membership} {p a b c d : ℕ}
    (h1 : IsOrderedPair E p a b) (h2 : IsOrderedPair E p c d) : a = c ∧ b = d := by
  obtain ⟨l1, r1, hl1, hr1, hp1⟩ := h1
  obtain ⟨l2, r2, hl2, hr2, hp2⟩ := h2
  rcases pair_inj hp1 hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ha : a = c := by
      have := (hl2 a).mp ((hl1 a).mpr (Or.inl rfl)); rcases this with h | h <;> exact h
    subst ha
    rcases pair_inj hr1 hr2 with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h2.trans h1⟩
  · have ha : a = c ∧ a = d := by
      rcases pair_inj hl1 hr2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    have hc : c = a ∧ c = b := by
      rcases pair_inj hl2 hr1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    exact ⟨ha.1, by omega⟩

private lemma opair_unique {E : Membership} (hZFC : ModelsZFC E) {p q a b : ℕ}
    (hp : IsOrderedPair E p a b) (hq : IsOrderedPair E q a b) : p = q := by
  obtain ⟨l1, r1, hl1, hr1, hp1⟩ := hp
  obtain ⟨l2, r2, hl2, hr2, hq1⟩ := hq
  have hl : l1 = l2 := ext_eq hZFC fun x => (hl1 x).trans (hl2 x).symm
  have hr : r1 = r2 := ext_eq hZFC fun x => (hr1 x).trans (hr2 x).symm
  subst hl; subst hr
  exact ext_eq hZFC fun x => (hp1 x).trans (hq1 x).symm

private lemma exists_cart {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ prod, ∀ p, E p prod ↔ ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y := by
  obtain ⟨u, hu⟩ := exists_bunion hZFC a b
  obtain ⟨pu, hpu⟩ := exists_powerset hZFC u
  obtain ⟨ppu, hppu⟩ := exists_powerset hZFC pu
  have hdef : DefRel E (fun v : Fin 3 → ℕ =>
      ∃ x y, E x (v 1) ∧ E y (v 2) ∧ IsOrderedPair E (v 0) x y) :=
    def_ex (def_ex (def_and (def_mem E 1 3) (def_and (def_mem E 0 4)
      (def_comp ![2, 1, 0] (def_isOrderedPair E)))))
  obtain ⟨prod, hprod⟩ := sep_of_def hZFC hdef ![a, b] ppu
  refine ⟨prod, fun p => (hprod p).trans ?_⟩
  constructor
  · exact And.right
  · rintro ⟨x, y, hx, hy, hop⟩
    refine ⟨?_, x, y, hx, hy, hop⟩
    obtain ⟨l, r, hl, hr, hp⟩ := hop
    rw [hppu]
    intro z hz
    rw [hpu]
    rcases (hp z).mp hz with rfl | rfl
    · intro w hw
      rcases (hl w).mp hw with hwx | hwx <;> rw [hwx] <;> exact (hu x).mpr (Or.inl hx)
    · intro w hw
      rcases (hr w).mp hw with hwx | hwy
      · rw [hwx]; exact (hu x).mpr (Or.inl hx)
      · rw [hwy]; exact (hu y).mpr (Or.inr hy)

private lemma exists_func_set {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ fs, ∀ f, E f fs ↔ IsFunction E f a b := by
  obtain ⟨prod, hprod⟩ := exists_cart hZFC a b
  obtain ⟨pp, hpp⟩ := exists_powerset hZFC prod
  obtain ⟨fs, hfs⟩ := sep_of_def hZFC (def_isFunction E) ![a, b] pp
  refine ⟨fs, fun f => (hfs f).trans ?_⟩
  constructor
  · exact And.right
  · intro hf
    refine ⟨(hpp f).mpr (fun p hp => (hprod p).mpr (hf.1 p hp)), hf⟩

private lemma exists_func_of_def {E : Membership} (hZFC : ModelsZFC E) {n : ℕ}
    {P : (Fin (n + 2) → ℕ) → Prop} (hP : DefRel E P) (v : Fin n → ℕ) (a b : ℕ)
    (htot : ∀ x, E x a → ∃! y, E y b ∧ P (Fin.cons x (Fin.cons y v))) :
    ∃ f, IsFunction E f a b ∧ ∀ x y, E x a → E y b →
      (GraphValue E f x y ↔ P (Fin.cons x (Fin.cons y v))) := by
  obtain ⟨prod, hprod⟩ := exists_cart hZFC a b
  have hdef : DefRel E (fun w : Fin (n + 1) → ℕ =>
      ∃ x y, IsOrderedPair E (w 0) x y ∧ P (Fin.cons x (Fin.cons y (w ∘ Fin.succ)))) := by
    have h1 : DefRel E (fun u : Fin (n + 3) → ℕ =>
        IsOrderedPair E (u 2) (u 1) (u 0) ∧
          P (Fin.cons (u 1) (Fin.cons (u 0) (u ∘ fun i : Fin n => i.succ.succ.succ)))) := by
      refine def_and (def_comp ![2, 1, 0] (def_isOrderedPair E)) ?_
      let idx : Fin (n + 2) → Fin (n + 3) :=
        Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))
      have hc := def_comp idx hP
      have heq : (fun u : Fin (n + 3) → ℕ => P (u ∘ idx)) =
          (fun u => P (Fin.cons (u 1) (Fin.cons (u 0) (u ∘ fun i : Fin n => i.succ.succ.succ)))) := by
        funext u; congr 1; funext i
        refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
      exact heq ▸ hc
    have h2 := def_ex (def_ex h1)
    have h2eq : (fun w : Fin (n + 1) → ℕ =>
        ∃ x y : ℕ, IsOrderedPair E
            (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) 2)
            (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) 1)
            (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) 0) ∧
          P (Fin.cons (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) 1)
            (Fin.cons (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) 0)
            (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) ∘ fun i : Fin n => i.succ.succ.succ)))) =
        (fun w : Fin (n + 1) → ℕ =>
          ∃ x y : ℕ, IsOrderedPair E (w 0) x y ∧ P (Fin.cons x (Fin.cons y (w ∘ Fin.succ)))) := by
      funext w
      apply propext
      refine exists_congr fun x => exists_congr fun y => ?_
      have hsub : (Fin.cons (α := fun _ => ℕ) y (Fin.cons (α := fun _ => ℕ) x w) ∘ fun i : Fin n => i.succ.succ.succ) =
          (w ∘ Fin.succ) := by
        funext i; rfl
      rw [hsub]
      rfl
    exact h2eq ▸ h2
  obtain ⟨f, hf⟩ := sep_of_def hZFC hdef v prod
  have hgv : ∀ x y, E x a → E y b → (GraphValue E f x y ↔ P (Fin.cons x (Fin.cons y v))) := by
    intro x y hx hy
    constructor
    · rintro ⟨p, hpf, hop⟩
      obtain ⟨_, x', y', hop', hP'⟩ := (hf p).mp hpf
      obtain ⟨rfl, rfl⟩ := opair_inj hop hop'
      exact hP'
    · intro hxy
      obtain ⟨p, hop⟩ := exists_opair hZFC x y
      exact ⟨p, (hf p).mpr ⟨(hprod p).mpr ⟨x, y, hx, hy, hop⟩, x, y, hop, hxy⟩, hop⟩
  refine ⟨f, ⟨?_, ?_⟩, hgv⟩
  · intro p hp
    exact (hprod p).mp ((hf p).mp hp).1
  · intro x hx
    obtain ⟨y, ⟨hyb, hPxy⟩, hyu⟩ := htot x hx
    exact ⟨y, ⟨hyb, (hgv x y hx hyb).mpr hPxy⟩, fun z ⟨hzb, hgz⟩ =>
      hyu z ⟨hzb, (hgv x z hx hzb).mp hgz⟩⟩

private lemma graphValue_unique {E : Membership} {f a b x y₁ y₂ : ℕ}
    (hf : IsFunction E f a b) (hx : E x a)
    (h1 : GraphValue E f x y₁) (h2 : GraphValue E f x y₂) : y₁ = y₂ := by
  have hy1 : E y₁ b := by
    obtain ⟨p, hpf, hop⟩ := h1
    obtain ⟨x', y', _, hy', hop'⟩ := hf.1 p hpf
    obtain ⟨_, rfl⟩ := opair_inj hop hop'
    exact hy'
  have hy2 : E y₂ b := by
    obtain ⟨p, hpf, hop⟩ := h2
    obtain ⟨x', y', _, hy', hop'⟩ := hf.1 p hpf
    obtain ⟨_, rfl⟩ := opair_inj hop hop'
    exact hy'
  obtain ⟨y, _, hyu⟩ := hf.2 x hx
  exact (hyu y₁ ⟨hy1, h1⟩).trans (hyu y₂ ⟨hy2, h2⟩).symm

private lemma graphValue_mem_cod {E : Membership} {f a b x y : ℕ}
    (hf : IsFunction E f a b) (h : GraphValue E f x y) : E y b := by
  obtain ⟨p, hpf, hop⟩ := h
  obtain ⟨_, y', _, hy', hop'⟩ := hf.1 p hpf
  obtain ⟨_, rfl⟩ := opair_inj hop hop'
  exact hy'

private lemma exists_img_of_func {E : Membership} (hZFC : ModelsZFC E) {f a b : ℕ}
    (hf : IsFunction E f a b) :
    ∃ img, ∀ y, E y img ↔ ∃ x, E x a ∧ GraphValue E f x y := by
  have hdef : DefRel E (fun w : Fin 3 → ℕ => ∃ x, E x (w 1) ∧ GraphValue E (w 2) x (w 0)) :=
    def_ex (def_and (def_mem E 0 2) (def_comp ![3, 0, 1] (def_graphValue E)))
  obtain ⟨img, himg⟩ := sep_of_def hZFC hdef ![a, f] b
  refine ⟨img, fun y => (himg y).trans ?_⟩
  constructor
  · exact And.right
  · rintro ⟨x, hx, hgv⟩
    exact ⟨graphValue_mem_cod hf hgv, x, hx, hgv⟩

private lemma exists_id_bijection {E : Membership} (hZFC : ModelsZFC E) (a : ℕ) :
    HasBijection E a a := by
  obtain ⟨f, hf, hgv⟩ := exists_func_of_def hZFC (def_eq E 0 1) ![] a a fun x hx =>
    ⟨x, ⟨hx, rfl⟩, fun z hz => hz.2.symm⟩
  refine ⟨f, hf, fun y hy => ⟨y, ⟨hy, (hgv y y hy hy).mpr rfl⟩, fun x ⟨hx, hgx⟩ =>
    (hgv x y hx hy).mp hgx⟩⟩

private lemma bijection_symm {E : Membership} (hZFC : ModelsZFC E) {a b : ℕ}
    (h : HasBijection E a b) : HasBijection E b a := by
  obtain ⟨f, hf, hbij⟩ := h
  have hdef : DefRel E (fun w : Fin 3 → ℕ => GraphValue E (w 2) (w 1) (w 0)) :=
    def_comp ![2, 1, 0] (def_graphValue E)
  obtain ⟨g, hg, hgv⟩ := exists_func_of_def hZFC hdef ![f] b a fun y hy => hbij y hy
  refine ⟨g, hg, fun x hx => ?_⟩
  obtain ⟨y, ⟨hy, hfx⟩, hyu⟩ := hf.2 x hx
  refine ⟨y, ⟨hy, (hgv y x hy hx).mpr hfx⟩, fun z ⟨hz, hgz⟩ => ?_⟩
  have hfxz : GraphValue E f x z := (hgv z x hz hx).mp hgz
  exact hyu z ⟨hz, hfxz⟩

private lemma exists_comp_func {E : Membership} (hZFC : ModelsZFC E) {f g a b c : ℕ}
    (hf : IsFunction E f a b) (hg : IsFunction E g b c) :
    ∃ h, IsFunction E h a c ∧ ∀ x z, E x a → E z c →
      (GraphValue E h x z ↔ ∃ y, E y b ∧ GraphValue E f x y ∧ GraphValue E g y z) := by
  have hdef : DefRel E (fun w : Fin 5 → ℕ =>
      ∃ y, E y (w 2) ∧ GraphValue E (w 3) (w 0) y ∧ GraphValue E (w 4) y (w 1)) :=
    def_ex (def_and (def_mem E 0 3)
      (def_and (def_comp ![4, 1, 0] (def_graphValue E)) (def_comp ![5, 0, 2] (def_graphValue E))))
  refine exists_func_of_def hZFC hdef ![b, f, g] a c fun x hx => ?_
  obtain ⟨y, ⟨hy, hfx⟩, hyu⟩ := hf.2 x hx
  obtain ⟨z, ⟨hz, hgy⟩, hzu⟩ := hg.2 y hy
  refine ⟨z, ⟨hz, y, hy, hfx, hgy⟩, fun z' ⟨hz', y', hy', hfx', hgy'⟩ => ?_⟩
  have hyy' : y' = y := hyu y' ⟨hy', hfx'⟩
  subst hyy'
  exact hzu z' ⟨hz', hgy'⟩

private lemma bijection_trans {E : Membership} (hZFC : ModelsZFC E) {a b c : ℕ}
    (h1 : HasBijection E a b) (h2 : HasBijection E b c) : HasBijection E a c := by
  obtain ⟨f, hf, hfbij⟩ := h1
  obtain ⟨g, hg, hgbij⟩ := h2
  obtain ⟨h, hh, hgv⟩ := exists_comp_func hZFC hf hg
  refine ⟨h, hh, fun z hz => ?_⟩
  obtain ⟨y, ⟨hy, hgy⟩, hyu⟩ := hgbij z hz
  obtain ⟨x, ⟨hx, hfx⟩, hxu⟩ := hfbij y hy
  refine ⟨x, ⟨hx, (hgv x z hx hz).mpr ⟨y, hy, hfx, hgy⟩⟩, fun x' ⟨hx', hgx'⟩ => ?_⟩
  obtain ⟨y', hy', hfx', hgy'⟩ := (hgv x' z hx' hz).mp hgx'
  have hyy' : y' = y := hyu y' ⟨hy', hgy'⟩
  subst hyy'
  exact hxu x' ⟨hx', hfx'⟩

private lemma exists_subset_diff {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ d, ∀ x, E x d ↔ E x a ∧ ¬ E x b := by
  have hdef : DefRel E (fun w : Fin 2 → ℕ => ¬ E (w 0) (w 1)) := def_not (def_mem E 0 1)
  exact sep_of_def hZFC hdef ![b] a

private lemma exists_inter {E : Membership} (hZFC : ModelsZFC E) (a b : ℕ) :
    ∃ d, ∀ x, E x d ↔ E x a ∧ E x b :=
  sep_of_def hZFC (def_mem E 0 1) ![b] a

private lemma ord_mem_is_ord {E : Membership} {α β : ℕ}
    (hα : IsOrdinal E α) (hβ : E β α) : IsOrdinal E β := by
  refine ⟨hα.2.1 β hβ, fun x hx => hα.2.1 x (hα.1 β x hβ hx),
    fun x y hx hy => hα.2.2 x y (hα.1 β x hβ hx) (hα.1 β y hβ hy)⟩

private lemma ord_trans_subset_le {E : Membership} (hZFC : ModelsZFC E) {α β : ℕ}
    (hα : IsOrdinal E α) (hsub : IsSubset E β α) (htrans : IsTransitiveSet E β) :
    β = α ∨ E β α := by
  by_cases heq : β = α
  · exact Or.inl heq
  · right
    obtain ⟨d, hd⟩ := exists_subset_diff hZFC α β
    have hdne : ∃ x, E x d := by
      by_contra hnone
      apply heq
      apply ext_eq hZFC
      intro x
      exact ⟨hsub x, fun hxα => by
        by_contra hxβ
        exact hnone ⟨x, (hd x).mpr ⟨hxα, hxβ⟩⟩⟩
    obtain ⟨m, hmd, hmmin⟩ := exists_least hZFC hdne
    obtain ⟨hmα, hmβ⟩ := (hd m).mp hmd
    have hβm : β = m := by
      apply ext_eq hZFC
      intro x
      constructor
      · intro hxβ
        have hxα : E x α := hsub x hxβ
        rcases hα.2.2 x m hxα hmα with rfl | hxm | hmx
        · exact (hmβ hxβ).elim
        · exact hxm
        · exact (hmβ (htrans x m hxβ hmx)).elim
      · intro hxm
        have hxα : E x α := hα.1 m x hmα hxm
        by_contra hxβ
        exact hmmin x ((hd x).mpr ⟨hxα, hxβ⟩) hxm
    rwa [hβm]

private lemma ord_succ_le {E : Membership} (hZFC : ModelsZFC E) {α β s : ℕ}
    (hα : IsOrdinal E α) (hβ : E β α) (hs : IsSuccessor E s β) :
    s = α ∨ E s α := by
  have hsub : IsSubset E s α := fun x hx => by
    rcases (hs x).mp hx with hxβ | rfl
    · exact hα.1 β x hβ hxβ
    · exact hβ
  have htrans : IsTransitiveSet E s := fun x y hx hy => by
    rw [hs]
    rcases (hs x).mp hx with hxβ | rfl
    · exact Or.inl (hα.2.1 β hβ x y hxβ hy)
    · exact Or.inl hy
  exact ord_trans_subset_le hZFC hα hsub htrans

private lemma omega_zero_or_succ {E : Membership} (hZFC : ModelsZFC E) {omega e : ℕ}
    (hom : IsOmega E omega) (he : IsEmptySet E e) (heω : E e omega) :
    ∀ x, E x omega → x = e ∨ ∃ k, E k omega ∧ IsSuccessor E x k := by
  have hdef : DefRel E (fun w : Fin 3 → ℕ =>
      w 0 = w 1 ∨ ∃ k, E k (w 2) ∧ IsSuccessor E (w 0) k) :=
    def_or (def_eq E 0 1) (def_ex (def_and (def_mem E 0 3) (def_comp ![1, 0] (def_isSuccessor E))))
  obtain ⟨W, hW⟩ := sep_of_def hZFC hdef ![e, omega] omega
  have hind : IsInductive E W := by
    refine ⟨⟨e, he, (hW e).mpr ⟨heω, Or.inl rfl⟩⟩, fun x hx => ?_⟩
    have hxω : E x omega := ((hW x).mp hx).1
    obtain ⟨s, hs, hsω⟩ := hom.2.1.2 x hxω
    exact ⟨s, hs, (hW s).mpr ⟨hsω, Or.inr ⟨x, hxω, hs⟩⟩⟩
  intro x hx
  exact ((hW x).mp (hom.2.2 W hind x hx)).2

private lemma succ_inj_of_irrefl {E : Membership} (_hirr : ∀ a, ¬ E a a)
    (hasym : ∀ a b, E a b → ¬ E b a) {s a b : ℕ}
    (h1 : IsSuccessor E s a) (h2 : IsSuccessor E s b) : a = b := by
  have ha : E a b ∨ a = b := (h2 a).mp ((h1 a).mpr (Or.inr rfl))
  have hb : E b a ∨ b = a := (h1 b).mp ((h2 b).mpr (Or.inr rfl))
  rcases ha with hab | rfl
  · rcases hb with hba | rfl
    · exact (hasym a b hab hba).elim
    · rfl
  · rfl

private lemma card_succ_mem {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ omega : ℕ} (hκ : IsCardinal E κ) (hom : IsOmega E omega) (hlt : E omega κ)
    {α s : ℕ} (hα : E α κ) (hs : IsSuccessor E s α) : E s κ := by
  rcases ord_succ_le hZFC hκ.1 hα hs with hsk | hsk
  · exfalso
    have hωα : IsSubset E omega α := by
      have hωs : E omega s := hsk ▸ hlt
      rcases (hs omega).mp hωs with hωα | hωeq
      · exact fun x hx => hκ.1.2.1 α hα omega x hωα hx
      · subst hωeq
        exact fun x hx => hx
    obtain ⟨e, he, heω⟩ := hom.2.1.1
    have hdef : DefRel E (fun w : Fin 5 → ℕ =>
        (w 0 = w 2 ∧ w 1 = w 3) ∨
        (E (w 0) (w 4) ∧ w 0 ≠ w 2 ∧ IsSuccessor E (w 0) (w 1)) ∨
        (¬ E (w 0) (w 4) ∧ w 1 = w 0)) := by
      refine def_or (def_and (def_eq E 0 2) (def_eq E 1 3))
        (def_or (def_and (def_mem E 0 4) (def_and (def_not (def_eq E 0 2))
          (def_comp ![0, 1] (def_isSuccessor E))))
          (def_and (def_not (def_mem E 0 4)) (def_eq E 1 0)))
    obtain ⟨f, hf, hgv⟩ := exists_func_of_def hZFC hdef ![e, α, omega] α s fun x hx => by
      by_cases hxe : x = e
      · refine ⟨α, ⟨(hs α).mpr (Or.inr rfl), Or.inl ⟨hxe, rfl⟩⟩, fun z ⟨_, hz⟩ => ?_⟩
        rcases hz with ⟨_, hza⟩ | ⟨_, hne, _⟩ | ⟨hnot, _⟩
        · exact hza
        · exact (hne hxe).elim
        · exact (hnot (hxe ▸ heω)).elim
      · by_cases hxω : E x omega
        · rcases omega_zero_or_succ hZFC hom he heω x hxω with h0 | ⟨k, hkω, hxk⟩
          · exact (hxe h0).elim
          · refine ⟨k, ⟨(hs k).mpr (Or.inl (hωα k hkω)), Or.inr (Or.inl ⟨hxω, hxe, hxk⟩)⟩,
              fun z ⟨_, hz⟩ => ?_⟩
            rcases hz with ⟨h0, _⟩ | ⟨_, _, hxz⟩ | ⟨hnot, _⟩
            · exact (hxe h0).elim
            · exact succ_inj_of_irrefl hirr hasym hxz hxk
            · exact (hnot hxω).elim
        · refine ⟨x, ⟨(hs x).mpr (Or.inl hx), Or.inr (Or.inr ⟨hxω, rfl⟩)⟩,
            fun z ⟨_, hz⟩ => ?_⟩
          rcases hz with ⟨h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, hzx⟩
          · have hxe' : x = e := h0
            exact (hxω (hxe' ▸ heω)).elim
          · exact (hxω h0).elim
          · exact hzx
    have hbij : HasBijection E α s := by
      refine ⟨f, hf, fun y hy => ?_⟩
      by_cases hyα : y = α
      · refine ⟨e, ⟨hωα e heω, (hgv e y (hωα e heω) hy).mpr (Or.inl ⟨rfl, hyα⟩)⟩,
          fun x ⟨hx, hgx⟩ => ?_⟩
        rcases (hgv x y hx hy).mp hgx with ⟨hxe, _⟩ | ⟨hxω, _, hxy⟩ | ⟨_, hyx⟩
        · exact hxe
        · exfalso
          have : E y x := (hxy y).mpr (Or.inr rfl)
          rw [hyα] at this
          exact hasym x α hx this
        · have hyx' : y = x := hyx
          rw [← hyx', hyα] at hx
          exact (hirr α hx).elim
      · have hyα' : E y α := by
          rcases (hs y).mp hy with h | h
          · exact h
          · exact (hyα h).elim
        by_cases hyω : E y omega
        · obtain ⟨sy, hsy, hsyω⟩ := hom.2.1.2 y hyω
          have hsy_ne : sy ≠ e := fun h0 => he y (h0 ▸ (hsy y).mpr (Or.inr rfl))
          refine ⟨sy, ⟨hωα sy hsyω, (hgv sy y (hωα sy hsyω) hy).mpr
            (Or.inr (Or.inl ⟨hsyω, hsy_ne, hsy⟩))⟩, fun x ⟨hx, hgx⟩ => ?_⟩
          rcases (hgv x y hx hy).mp hgx with ⟨_, h0⟩ | ⟨_, _, hxy⟩ | ⟨hnot, hyx⟩
          · exact (hyα h0).elim
          · exact ext_eq hZFC fun z => (hxy z).trans (hsy z).symm
          · exact (hnot ((show y = x from hyx) ▸ hyω)).elim
        · refine ⟨y, ⟨hyα', (hgv y y hyα' hy).mpr (Or.inr (Or.inr ⟨hyω, rfl⟩))⟩,
            fun x ⟨hx, hgx⟩ => ?_⟩
          rcases (hgv x y hx hy).mp hgx with ⟨_, h0⟩ | ⟨hxω, _, hxy⟩ | ⟨_, hyx⟩
          · exact (hyα h0).elim
          · exfalso
            have hyx' : E y x := (hxy y).mpr (Or.inr rfl)
            exact hyω (hom.1.1 x y hxω hyx')
          · exact (show y = x from hyx).symm
    rw [hsk] at hbij
    exact hκ.2 α hα hbij
  · exact hsk

/-! ### 3. Mostowski collapse of subsets of ordinals & `SmallerThan` closure -/

private def IsGoodCollapse (E : Membership) (b X h : ℕ) : Prop :=
  ∃ α, (α = b ∨ E α b) ∧ IsFunction E h α X ∧
    ∀ γ y, E γ α → GraphValue E h γ y →
      (∀ z, E z X → (∀ β, E β γ → ¬ GraphValue E h β z) → y = z ∨ E y z) ∧
      ∀ β, E β γ → ¬ GraphValue E h β y

private lemma def_isGoodCollapse (E : Membership) :
    DefRel E (fun w : Fin 3 → ℕ => IsGoodCollapse E (w 1) (w 2) (w 0)) := by
  have h1 : DefRel E (fun u : Fin 4 → ℕ =>
      (u 0 = u 2 ∨ E (u 0) (u 2)) ∧ IsFunction E (u 1) (u 0) (u 3) ∧
      ∀ γ y, E γ (u 0) → GraphValue E (u 1) γ y →
        (∀ z, E z (u 3) → (∀ β, E β γ → ¬ GraphValue E (u 1) β z) → y = z ∨ E y z) ∧
        ∀ β, E β γ → ¬ GraphValue E (u 1) β y) :=
    def_and (def_or (def_eq E 0 2) (def_mem E 0 2))
      (def_and (def_comp ![1, 0, 3] (def_isFunction E))
        (def_all (def_all (def_imp (def_mem E 1 2)
          (def_imp (def_comp ![3, 1, 0] (def_graphValue E))
            (def_and
              (def_all (def_imp (def_mem E 0 6)
                (def_imp (def_all (def_imp (def_mem E 0 3) (def_not (def_comp ![5, 0, 1] (def_graphValue E)))))
                  (def_or (def_eq E 1 0) (def_mem E 1 0)))))
              (def_all (def_imp (def_mem E 0 2) (def_not (def_comp ![4, 0, 1] (def_graphValue E)))))))))))
  exact def_ex h1

private lemma collapse_agree {E : Membership} (hZFC : ModelsZFC E)
    (_hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {b X h₁ h₂ α₁ α₂ : ℕ} (hb : IsOrdinal E b)
    (h1 : IsFunction E h₁ α₁ X)
    (hg1 : ∀ γ y, E γ α₁ → GraphValue E h₁ γ y →
      (∀ z, E z X → (∀ β, E β γ → ¬ GraphValue E h₁ β z) → y = z ∨ E y z) ∧
      ∀ β, E β γ → ¬ GraphValue E h₁ β y)
    (h2 : IsFunction E h₂ α₂ X)
    (hg2 : ∀ γ y, E γ α₂ → GraphValue E h₂ γ y →
      (∀ z, E z X → (∀ β, E β γ → ¬ GraphValue E h₂ β z) → y = z ∨ E y z) ∧
      ∀ β, E β γ → ¬ GraphValue E h₂ β y)
    (hα1 : α₁ = b ∨ E α₁ b) (hα2 : α₂ = b ∨ E α₂ b) :
    ∀ γ y₁ y₂, E γ α₁ → E γ α₂ → GraphValue E h₁ γ y₁ → GraphValue E h₂ γ y₂ → y₁ = y₂ := by
  have hdef : DefRel E (fun w : Fin 4 → ℕ =>
      E (w 0) (w 1) ∧ ∃ y₁ y₂, GraphValue E (w 2) (w 0) y₁ ∧ GraphValue E (w 3) (w 0) y₂ ∧ y₁ ≠ y₂) :=
    def_and (def_mem E 0 1) (def_ex (def_ex (def_and (def_comp ![4, 2, 1] (def_graphValue E))
      (def_and (def_comp ![5, 2, 0] (def_graphValue E)) (def_not (def_eq E 1 0))))))
  obtain ⟨diff, hdiff⟩ := sep_of_def hZFC hdef ![α₂, h₁, h₂] α₁
  intro γ y₁ y₂ hγα1 hγα2 hy1 hy2
  by_contra hne
  have hdne : ∃ x, E x diff := ⟨γ, (hdiff γ).mpr ⟨hγα1, hγα2, y₁, y₂, hy1, hy2, hne⟩⟩
  obtain ⟨m, hmd, hmmin⟩ := exists_least hZFC hdne
  obtain ⟨hmα1, hmα2, w₁, w₂, hw1, hw2, hwne⟩ := (hdiff m).mp hmd
  have hα1_ord : IsOrdinal E α₁ := by rcases hα1 with rfl | h; exact hb; exact ord_mem_is_ord hb h
  have hα2_ord : IsOrdinal E α₂ := by rcases hα2 with rfl | h; exact hb; exact ord_mem_is_ord hb h
  have hprev : ∀ β z, E β m → (GraphValue E h₁ β z ↔ GraphValue E h₂ β z) := by
    intro β z hβm
    have hβα1 : E β α₁ := hα1_ord.1 m β hmα1 hβm
    have hβα2 : E β α₂ := hα2_ord.1 m β hmα2 hβm
    obtain ⟨u₁, ⟨_, hu1⟩, _⟩ := h1.2 β hβα1
    obtain ⟨u₂, ⟨_, hu2⟩, _⟩ := h2.2 β hβα2
    have hu_eq : u₁ = u₂ := by
      by_contra hune
      exact hmmin β ((hdiff β).mpr ⟨hβα1, hβα2, u₁, u₂, hu1, hu2, hune⟩) hβm
    subst hu_eq
    constructor
    · intro hz; have := graphValue_unique h1 hβα1 hz hu1; rwa [this]
    · intro hz; have := graphValue_unique h2 hβα2 hz hu2; rwa [this]
  have hw1X : E w₁ X := graphValue_mem_cod h1 hw1
  have hw2X : E w₂ X := graphValue_mem_cod h2 hw2
  have hle1 : w₁ = w₂ ∨ E w₁ w₂ :=
    (hg1 m w₁ hmα1 hw1).1 w₂ hw2X fun β hβm hgv1 => (hg2 m w₂ hmα2 hw2).2 β hβm ((hprev β w₂ hβm).mp hgv1)
  have hle2 : w₂ = w₁ ∨ E w₂ w₁ :=
    (hg2 m w₂ hmα2 hw2).1 w₁ hw1X fun β hβm hgv2 => (hg1 m w₁ hmα1 hw1).2 β hβm ((hprev β w₁ hβm).mpr hgv2)
  rcases hle1 with h | h
  · exact hwne h
  · rcases hle2 with h' | h'
    · exact hwne h'.symm
    · exact hasym w₁ w₂ h h'

private lemma exists_collapse {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {b X : ℕ} (hb : IsOrdinal E b) (hX : IsSubset E X b) :
    ∃ c, (c = b ∨ E c b) ∧ HasBijection E c X := by
  obtain ⟨prod, hprod⟩ := exists_cart hZFC b X
  obtain ⟨pprod, hpprod⟩ := exists_powerset hZFC prod
  obtain ⟨G, hG⟩ := sep_of_def hZFC (def_isGoodCollapse E) ![b, X] pprod
  have hG_iff : ∀ h, E h G ↔ IsGoodCollapse E b X h := by
    intro h
    refine (hG h).trans ⟨And.right, fun hgc => ⟨?_, hgc⟩⟩
    obtain ⟨α, hα, hf, _⟩ := hgc
    rw [hpprod]
    intro p hp
    obtain ⟨γ, y, hγα, hyX, hop⟩ := hf.1 p hp
    have hγb : E γ b := by rcases hα with rfl | h; exact hγα; exact hb.1 α γ h hγα
    exact (hprod p).mpr ⟨γ, y, hγb, hyX, hop⟩
  obtain ⟨H, hH⟩ := exists_union hZFC G
  have hdef_dom : DefRel E (fun w : Fin 2 → ℕ => ∃ y, GraphValue E (w 1) (w 0) y) :=
    def_ex (def_comp ![2, 1, 0] (def_graphValue E))
  obtain ⟨c, hc⟩ := sep_of_def hZFC hdef_dom ![H] b
  -- Any pair in H comes from a good collapse
  have hH_mem : ∀ γ y, GraphValue E H γ y ↔ ∃ h, IsGoodCollapse E b X h ∧ GraphValue E h γ y := by
    intro γ y
    constructor
    · rintro ⟨p, hpH, hop⟩
      obtain ⟨h, hhG, hph⟩ := (hH p).mp hpH
      exact ⟨h, (hG_iff h).mp hhG, p, hph, hop⟩
    · rintro ⟨h, hgc, p, hph, hop⟩
      exact ⟨p, (hH p).mpr ⟨h, (hG_iff h).mpr hgc, hph⟩, hop⟩
  -- c is a transitive subset of b
  have hc_sub : IsSubset E c b := fun γ hγ => ((hc γ).mp hγ).1
  have hc_trans : IsTransitiveSet E c := by
    intro γ β hγc hβγ
    obtain ⟨hγb, y, hyH⟩ := (hc γ).mp hγc
    obtain ⟨h, hgc, hyh⟩ := (hH_mem γ y).mp hyH
    have ⟨α, hα, hf, _⟩ := hgc
    have hγα : E γ α := by
      obtain ⟨p, hph, hop⟩ := hyh
      obtain ⟨γ', _, hγ'α, _, hop'⟩ := hf.1 p hph
      obtain ⟨rfl, _⟩ := opair_inj hop hop'
      exact hγ'α
    have hα_ord : IsOrdinal E α := by rcases hα with rfl | h'; exact hb; exact ord_mem_is_ord hb h'
    have hβα : E β α := hα_ord.1 γ β hγα hβγ
    obtain ⟨z, ⟨_, hzh⟩, _⟩ := hf.2 β hβα
    have hβb : E β b := hb.1 γ β hγb hβγ
    exact (hc β).mpr ⟨hβb, z, (hH_mem β z).mpr ⟨h, hgc, hzh⟩⟩
  have hc_le : c = b ∨ E c b := ord_trans_subset_le hZFC hb hc_sub hc_trans
  have hc_ord : IsOrdinal E c := by rcases hc_le with rfl | h'; exact hb; exact ord_mem_is_ord hb h'
  -- H is a function c → X
  have hH_func : IsFunction E H c X := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨h, hhG, hph⟩ := (hH p).mp hp
      have hgc := (hG_iff h).mp hhG
      have ⟨α, hα, hf, _⟩ := hgc
      obtain ⟨γ, y, hγα, hyX, hop⟩ := hf.1 p hph
      have hγb : E γ b := by rcases hα with rfl | h'; exact hγα; exact hb.1 α γ h' hγα
      have hγc : E γ c := (hc γ).mpr ⟨hγb, y, (hH_mem γ y).mpr ⟨h, hgc, p, hph, hop⟩⟩
      exact ⟨γ, y, hγc, hyX, hop⟩
    · intro γ hγc
      obtain ⟨_, y, hyH⟩ := (hc γ).mp hγc
      have hyX : E y X := by
        obtain ⟨h, ⟨_, _, hf, _⟩, hyh⟩ := (hH_mem γ y).mp hyH
        exact graphValue_mem_cod hf hyh
      refine ⟨y, ⟨hyX, hyH⟩, fun z ⟨_, hzH⟩ => ?_⟩
      obtain ⟨h₁, ⟨α₁, hα1, hf1, hg1⟩, hy1⟩ := (hH_mem γ y).mp hyH
      obtain ⟨h₂, ⟨α₂, hα2, hf2, hg2⟩, hz2⟩ := (hH_mem γ z).mp hzH
      have hγα1 : E γ α₁ := by
        obtain ⟨p, hph, hop⟩ := hy1; obtain ⟨γ', _, h', _, hop'⟩ := hf1.1 p hph
        obtain ⟨rfl, _⟩ := opair_inj hop hop'; exact h'
      have hγα2 : E γ α₂ := by
        obtain ⟨p, hph, hop⟩ := hz2; obtain ⟨γ', _, h', _, hop'⟩ := hf2.1 p hph
        obtain ⟨rfl, _⟩ := opair_inj hop hop'; exact h'
      exact (collapse_agree hZFC hirr hasym hb hf1 hg1 hf2 hg2 hα1 hα2 γ y z hγα1 hγα2 hy1 hz2).symm
  -- H is a good collapse on c
  have hH_good : ∀ γ y, E γ c → GraphValue E H γ y →
      (∀ z, E z X → (∀ β, E β γ → ¬ GraphValue E H β z) → y = z ∨ E y z) ∧
      ∀ β, E β γ → ¬ GraphValue E H β y := by
    intro γ y hγc hyH
    obtain ⟨h, ⟨α, hα, hf, hg⟩, hyh⟩ := (hH_mem γ y).mp hyH
    have hγα : E γ α := by
      obtain ⟨p, hph, hop⟩ := hyh; obtain ⟨γ', _, h', _, hop'⟩ := hf.1 p hph
      obtain ⟨rfl, _⟩ := opair_inj hop hop'; exact h'
    have hα_ord : IsOrdinal E α := by rcases hα with rfl | h'; exact hb; exact ord_mem_is_ord hb h'
    have hagree : ∀ β z, E β γ → (GraphValue E H β z ↔ GraphValue E h β z) := by
      intro β z hβγ
      have hβα : E β α := hα_ord.1 γ β hγα hβγ
      have hβc : E β c := hc_ord.1 γ β hγc hβγ
      obtain ⟨u, ⟨_, huh⟩, _⟩ := hf.2 β hβα
      have huH : GraphValue E H β u := (hH_mem β u).mpr ⟨h, ⟨α, hα, hf, hg⟩, huh⟩
      constructor
      · intro hzH; have := graphValue_unique hH_func hβc hzH huH; rwa [this]
      · intro hzh; have := graphValue_unique hf hβα hzh huh; rwa [this]
    refine ⟨fun z hzX hnot => (hg γ y hγα hyh).1 z hzX fun β hβγ hzh =>
        hnot β hβγ ((hagree β z hβγ).mpr hzh),
      fun β hβγ hyH' => (hg γ y hγα hyh).2 β hβγ ((hagree β y hβγ).mp hyH')⟩
  -- H is strictly increasing: γ₁ ∈ γ₂ → H(γ₁) ∈ H(γ₂)
  have hH_strict : ∀ γ₁ γ₂ y₁ y₂, E γ₁ c → E γ₂ c → E γ₁ γ₂ →
      GraphValue E H γ₁ y₁ → GraphValue E H γ₂ y₂ → E y₁ y₂ := by
    intro γ₁ γ₂ y₁ y₂ h1c h2c h12 hy1 hy2
    have hne : y₂ ≠ y₁ := fun heq => (hH_good γ₂ y₂ h2c hy2).2 γ₁ h12 (heq ▸ hy1)
    have hnot : ∀ β, E β γ₁ → ¬ GraphValue E H β y₂ := fun β hβ1 hgv =>
      (hH_good γ₂ y₂ h2c hy2).2 β (hc_ord.1 γ₁ β h1c hβ1 |> fun _ => hc_ord.2.1 γ₂ h2c γ₁ β h12 hβ1) hgv
    have hle := (hH_good γ₁ y₁ h1c hy1).1 y₂ (graphValue_mem_cod hH_func hy2) hnot
    rcases hle with heq | hlt
    · exact (hne heq.symm).elim
    · exact hlt
  -- γ ≤ H(γ) for all γ ∈ c
  have hH_ge : ∀ γ y, E γ c → GraphValue E H γ y → γ = y ∨ E γ y := by
    have hdef_bad : DefRel E (fun w : Fin 2 → ℕ => ∃ y, GraphValue E (w 1) (w 0) y ∧ E y (w 0)) :=
      def_ex (def_and (def_comp ![2, 1, 0] (def_graphValue E)) (def_mem E 0 1))
    obtain ⟨bad, hbad⟩ := sep_of_def hZFC hdef_bad ![H] c
    intro γ y hγc hyH
    have hyb : E y b := hX y (graphValue_mem_cod hH_func hyH)
    have hγb : E γ b := hc_sub γ hγc
    rcases hb.2.2 γ y hγb hyb with rfl | hlt | hgt
    · exact Or.inl rfl
    · exact Or.inr hlt
    · exfalso
      obtain ⟨m, hmbad, hmmin⟩ := exists_least hZFC ⟨γ, (hbad γ).mpr ⟨hγc, y, hyH, hgt⟩⟩
      obtain ⟨hmc, w, hwH, hwm⟩ := (hbad m).mp hmbad
      have hwc : E w c := hc_ord.1 m w hmc hwm
      obtain ⟨u, ⟨_, huH⟩, _⟩ := hH_func.2 w hwc
      have huw : E u w := hH_strict w m u w hwc hmc hwm huH hwH
      exact hmmin w ((hbad w).mpr ⟨hwc, u, huH, huw⟩) hwm
  -- H is injective
  have hH_inj : ∀ γ₁ γ₂ y, E γ₁ c → E γ₂ c → GraphValue E H γ₁ y → GraphValue E H γ₂ y → γ₁ = γ₂ := by
    intro γ₁ γ₂ y h1c h2c hy1 hy2
    rcases hc_ord.2.2 γ₁ γ₂ h1c h2c with rfl | h12 | h21
    · rfl
    · exact (hirr y (hH_strict γ₁ γ₂ y y h1c h2c h12 hy1 hy2)).elim
    · exact (hirr y (hH_strict γ₂ γ₁ y y h2c h1c h21 hy2 hy1)).elim
  -- H is surjective onto X
  have hH_surj : ∀ y, E y X → ∃ γ, E γ c ∧ GraphValue E H γ y := by
    obtain ⟨ranH, hranH⟩ := exists_img_of_func hZFC hH_func
    obtain ⟨rem, hrem⟩ := exists_subset_diff hZFC X ranH
    intro y hyX
    by_contra hnot
    have hyrem : E y rem := (hrem y).mpr ⟨hyX, fun h => hnot ((hranH y).mp h)⟩
    obtain ⟨m, hmrem, hmmin⟩ := exists_least hZFC ⟨y, hyrem⟩
    obtain ⟨hmX, hmran⟩ := (hrem m).mp hmrem
    have hmnot : ∀ γ, E γ c → ¬ GraphValue E H γ m := fun γ hγ hgv =>
      hmran ((hranH m).mpr ⟨γ, hγ, hgv⟩)
    rcases hc_le with hcb | hcb
    · have hmc : E m c := hcb ▸ hX m hmX
      obtain ⟨w, ⟨_, hwH⟩, _⟩ := hH_func.2 m hmc
      have hge := hH_ge m w hmc hwH
      have hle := (hH_good m w hmc hwH).1 m hmX fun β hβm hgv =>
        hmnot β (hc_ord.1 m β hmc hβm) hgv
      have hwm : w = m := by
        rcases hge with rfl | hmw
        · rfl
        · rcases hle with rfl | hwm
          · rfl
          · exact (hasym m w hmw hwm).elim
      exact hmnot m hmc (hwm ▸ hwH)
    · -- Extend H to s = c ∪ {c} by mapping c ↦ m
      obtain ⟨s, hs⟩ := exists_succ hZFC c
      have hs_le : s = b ∨ E s b := ord_succ_le hZFC hb hcb hs
      obtain ⟨pcm, hpcm⟩ := exists_opair hZFC c m
      obtain ⟨spcm, hspcm⟩ := exists_pair hZFC pcm pcm
      obtain ⟨H', hH'⟩ := exists_bunion hZFC H spcm
      have hH'_gv : ∀ γ z, GraphValue E H' γ z ↔ GraphValue E H γ z ∨ (γ = c ∧ z = m) := by
        intro γ z
        constructor
        · rintro ⟨p, hpH', hop⟩
          rcases (hH' p).mp hpH' with hpH | hps
          · exact Or.inl ⟨p, hpH, hop⟩
          · have hpeq : p = pcm := by rcases (hspcm p).mp hps with rfl | rfl <;> rfl
            subst hpeq
            exact Or.inr (opair_inj hop hpcm)
        · rintro (⟨p, hpH, hop⟩ | ⟨rfl, rfl⟩)
          · exact ⟨p, (hH' p).mpr (Or.inl hpH), hop⟩
          · exact ⟨pcm, (hH' pcm).mpr (Or.inr ((hspcm pcm).mpr (Or.inl rfl))), hpcm⟩
      have hH'_func : IsFunction E H' s X := by
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases (hH' p).mp hp with hpH | hps
          · obtain ⟨γ, z, hγc, hzX, hop⟩ := hH_func.1 p hpH
            exact ⟨γ, z, (hs γ).mpr (Or.inl hγc), hzX, hop⟩
          · have hpeq : p = pcm := by rcases (hspcm p).mp hps with rfl | rfl <;> rfl
            subst hpeq
            exact ⟨c, m, (hs c).mpr (Or.inr rfl), hmX, hpcm⟩
        · intro γ hγs
          rcases (hs γ).mp hγs with hγc | hγeq
          · obtain ⟨z, ⟨hzX, hzH⟩, hzu⟩ := hH_func.2 γ hγc
            refine ⟨z, ⟨hzX, (hH'_gv γ z).mpr (Or.inl hzH)⟩, fun w ⟨hwX, hwH'⟩ => ?_⟩
            rcases (hH'_gv γ w).mp hwH' with hwH | ⟨hγc', _⟩
            · exact hzu w ⟨hwX, hwH⟩
            · exact (hirr γ (hγc' ▸ hγc)).elim
          · rw [hγeq]
            refine ⟨m, ⟨hmX, (hH'_gv c m).mpr (Or.inr ⟨rfl, rfl⟩)⟩, fun w ⟨_, hwH'⟩ => ?_⟩
            rcases (hH'_gv c w).mp hwH' with hwH | ⟨_, hwm⟩
            · exfalso
              obtain ⟨p, hpH, hop⟩ := hwH
              obtain ⟨γ', _, hγ'c, _, hop'⟩ := hH_func.1 p hpH
              obtain ⟨hce, _⟩ := opair_inj hop hop'
              exact hirr c (hce ▸ hγ'c)
            · exact hwm
      have hH'_gc : IsGoodCollapse E b X H' := by
        refine ⟨s, hs_le, hH'_func, fun γ z hγs hzH' => ?_⟩
        rcases (hs γ).mp hγs with hγc | hγeq
        · have hzH : GraphValue E H γ z := by
            rcases (hH'_gv γ z).mp hzH' with h | ⟨hγc', _⟩
            · exact h
            · exact (hirr γ (hγc' ▸ hγc)).elim
          have hprev : ∀ β w, E β γ → (GraphValue E H' β w ↔ GraphValue E H β w) := by
            intro β w hβγ
            refine (hH'_gv β w).trans (or_iff_left fun ⟨hbc, _⟩ => ?_)
            exact hasym c γ (hbc ▸ hβγ) hγc
          exact ⟨fun w hwX hnot => (hH_good γ z hγc hzH).1 w hwX fun β hβγ h =>
              hnot β hβγ ((hprev β w hβγ).mpr h),
            fun β hβγ h => (hH_good γ z hγc hzH).2 β hβγ ((hprev β z hβγ).mp h)⟩
        · rw [hγeq] at hzH' ⊢
          have hzm : z = m := by
            rcases (hH'_gv c z).mp hzH' with hzH | ⟨_, hzm'⟩
            · exfalso
              obtain ⟨p, hpH, hop⟩ := hzH; obtain ⟨γ', _, h', _, hop'⟩ := hH_func.1 p hpH
              obtain ⟨hce, _⟩ := opair_inj hop hop'; exact hirr c (hce ▸ h')
            · exact hzm'
          rw [hzm]
          refine ⟨fun w hwX hnot => ?_, fun β hβc hgv => ?_⟩
          · have hwrem : E w rem := (hrem w).mpr ⟨hwX, fun h => by
              obtain ⟨β, hβc, hβw⟩ := (hranH w).mp h
              exact hnot β hβc ((hH'_gv β w).mpr (Or.inl hβw))⟩
            rcases hb.2.2 m w (hX m hmX) (hX w hwX) with hmw | hlt | hgt
            · exact Or.inl hmw
            · exact Or.inr hlt
            · exact (hmmin w hwrem hgt).elim
          · rcases (hH'_gv β m).mp hgv with h | ⟨hβc', _⟩
            · exact hmnot β hβc h
            · exact hirr β (hβc' ▸ hβc)
      have hcmH : GraphValue E H c m :=
        (hH_mem c m).mpr ⟨H', hH'_gc, (hH'_gv c m).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      exact hirr c ((hc c).mpr ⟨hcb, m, hcmH⟩)
  refine ⟨c, hc_le, H, hH_func, fun y hyX => ?_⟩
  obtain ⟨γ, hγc, hγy⟩ := hH_surj y hyX
  exact ⟨γ, ⟨hγc, hγy⟩, fun γ' ⟨hγ'c, hγ'y⟩ => hH_inj γ' γ y hγ'c hγc hγ'y hγy⟩

private lemma smallerThan_of_surj {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ b F g : ℕ} (hκ : IsCardinal E κ) (hb : E b κ)
    (hg : IsFunction E g b F) (hsurj : ∀ y, E y F → ∃ x, E x b ∧ GraphValue E g x y) :
    SmallerThan E F κ := by
  -- Build family C = { {x ∈ b | g(x) = y} | y ∈ F } via Replacement
  have hdef_fiber : DefRel E (fun w : Fin 4 → ℕ =>
      ∀ x, E x (w 1) ↔ E x (w 2) ∧ GraphValue E (w 3) x (w 0)) :=
    def_all (def_iff (def_mem E 0 2) (def_and (def_mem E 0 3) (def_comp ![4, 0, 1] (def_graphValue E))))
  obtain ⟨C, hC⟩ := rep_of_def hZFC hdef_fiber ![b, g] F fun y hy => by
    have hdef_x : DefRel E (fun w : Fin 3 → ℕ => GraphValue E (w 1) (w 0) (w 2)) :=
      def_comp ![1, 0, 2] (def_graphValue E)
    obtain ⟨fib, hfib⟩ := sep_of_def hZFC hdef_x ![g, y] b
    exact ⟨fib, hfib, fun z hz => ext_eq hZFC fun x => (hz x).trans (hfib x).symm⟩
  have hC_ne : ∀ A, E A C → ∃ x, E x A := by
    intro A hAC
    obtain ⟨y, hyF, hA⟩ := (hC A).mp hAC
    obtain ⟨x, hxb, hgx⟩ := hsurj y hyF
    exact ⟨x, (hA x).mpr ⟨hxb, hgx⟩⟩
  obtain ⟨uC, ch, _, hch_func, hch_mem⟩ := exists_choice hZFC hC_ne
  have hdef_iota' : DefRel E (fun w : Fin 5 → ℕ =>
      ∃ A, (∀ x, E x A ↔ E x (w 2) ∧ GraphValue E (w 3) x (w 0)) ∧ GraphValue E (w 4) A (w 1)) :=
    def_ex (def_and (def_all (def_iff (def_mem E 0 1)
      (def_and (def_mem E 0 4) (def_comp ![5, 0, 2] (def_graphValue E)))))
      (def_comp ![5, 0, 2] (def_graphValue E)))
  obtain ⟨ι, hι_func, hι_gv⟩ := exists_func_of_def hZFC hdef_iota' ![b, g, ch] F b fun y hyF => by
    have hdef_x : DefRel E (fun w : Fin 3 → ℕ => GraphValue E (w 1) (w 0) (w 2)) :=
      def_comp ![1, 0, 2] (def_graphValue E)
    obtain ⟨A, hA⟩ := sep_of_def hZFC hdef_x ![g, y] b
    have hAC : E A C := (hC A).mpr ⟨y, hyF, hA⟩
    obtain ⟨x, ⟨_, hchx⟩, _⟩ := hch_func.2 A hAC
    have hxA : E x A := hch_mem A x hAC hchx
    have hxb : E x b := ((hA x).mp hxA).1
    refine ⟨x, ⟨hxb, A, hA, hchx⟩, fun z ⟨_, A', hA', hchz⟩ => ?_⟩
    have hAA' : A' = A := ext_eq hZFC fun t => (hA' t).trans (hA t).symm
    subst hAA'
    exact graphValue_unique hch_func hAC hchz hchx
  obtain ⟨X, hX⟩ := exists_img_of_func hZFC hι_func
  have hXsub : IsSubset E X b := by
    intro x hx; obtain ⟨y, _, hyx⟩ := (hX x).mp hx; exact graphValue_mem_cod hι_func hyx
  -- ι gives a bijection F ≃ X
  have hι_bij : HasBijection E F X := by
    have hι_funcX : IsFunction E ι F X := by
      refine ⟨fun p hp => ?_, fun y hyF => ?_⟩
      · obtain ⟨y, x, hyF, _, hop⟩ := hι_func.1 p hp
        exact ⟨y, x, hyF, (hX x).mpr ⟨y, hyF, p, hp, hop⟩, hop⟩
      · obtain ⟨x, ⟨_, hyx⟩, hxu⟩ := hι_func.2 y hyF
        exact ⟨x, ⟨(hX x).mpr ⟨y, hyF, hyx⟩, hyx⟩, fun z ⟨hzX, hgz⟩ => hxu z ⟨hXsub z hzX, hgz⟩⟩
    refine ⟨ι, hι_funcX, fun x hxX => ?_⟩
    obtain ⟨y, hyF, hyx⟩ := (hX x).mp hxX
    refine ⟨y, ⟨hyF, hyx⟩, fun y' ⟨hy'F, hy'x⟩ => ?_⟩
    have hxb : E x b := hXsub x hxX
    obtain ⟨A, hA, hchx⟩ := (hι_gv y x hyF hxb).mp hyx
    obtain ⟨A', hA', hchx'⟩ := (hι_gv y' x hy'F hxb).mp hy'x
    have hAC : E A C := (hC A).mpr ⟨y, hyF, hA⟩
    have hA'C : E A' C := (hC A').mpr ⟨y', hy'F, hA'⟩
    have hgx1 : GraphValue E g x y := ((hA x).mp (hch_mem A x hAC hchx)).2
    have hgx2 : GraphValue E g x y' := ((hA' x).mp (hch_mem A' x hA'C hchx')).2
    exact graphValue_unique hg hxb hgx2 hgx1
  obtain ⟨c, hc_le, hcbij⟩ := exists_collapse hZFC hirr hasym (ord_mem_is_ord hκ.1 hb) hXsub
  have hcκ : E c κ := by rcases hc_le with rfl | hlt; exact hb; exact hκ.1.1 b c hb hlt
  exact ⟨c, hcκ, bijection_trans hZFC hcbij (bijection_symm hZFC hι_bij)⟩

/-! ### 4. Regularity of `κ` and pushforward ultrafilter `D` on `κ` -/

private lemma inter_family_mem_U {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ S U b : ℕ} (hκ : IsCardinal E κ) (hU : IsCompleteUltrafilter E U S κ) (hb : E b κ)
    {n : ℕ} {P : (Fin (n + 2) → ℕ) → Prop} (hP : DefRel E P) (v : Fin n → ℕ)
    (huniq : ∀ γ, E γ b → ∃! A, E A U ∧ P (Fin.cons γ (Fin.cons A v))) :
    ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧ ∀ γ B, E γ b → E B U → P (Fin.cons γ (Fin.cons B v)) → E x B := by
  obtain ⟨g, hg_func, hg_gv⟩ := exists_func_of_def hZFC hP v b U huniq
  obtain ⟨F, hF⟩ := exists_img_of_func hZFC hg_func
  have hFU : IsSubset E F U := fun B hBF => by
    obtain ⟨γ, _, hgv⟩ := (hF B).mp hBF; exact graphValue_mem_cod hg_func hgv
  have hFsmall : SmallerThan E F κ := by
    have hgF : IsFunction E g b F := by
      refine ⟨fun p hp => ?_, fun γ hγ => ?_⟩
      · obtain ⟨γ, B, hγ, _, hop⟩ := hg_func.1 p hp
        exact ⟨γ, B, hγ, (hF B).mpr ⟨γ, hγ, p, hp, hop⟩, hop⟩
      · obtain ⟨B, ⟨_, hgv⟩, hBu⟩ := hg_func.2 γ hγ
        exact ⟨B, ⟨(hF B).mpr ⟨γ, hγ, hgv⟩, hgv⟩, fun C ⟨hCF, hCgv⟩ => hBu C ⟨hFU C hCF, hCgv⟩⟩
    exact smallerThan_of_surj hZFC hirr hasym hκ hb hgF fun B hBF => (hF B).mp hBF
  obtain ⟨A, hAU, hA⟩ := hU.2.2.2.2.2 F hFU hFsmall
  refine ⟨A, hAU, fun x => (hA x).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · intro hall γ B hγ hBU hPγB
    exact hall B ((hF B).mpr ⟨γ, hγ, (hg_gv γ B hγ hBU).mpr hPγB⟩)
  · intro hall B hBF
    obtain ⟨γ, hγ, hgv⟩ := (hF B).mp hBF
    have hBU : E B U := hFU B hBF
    exact hall γ B hγ hBU ((hg_gv γ B hγ hBU).mp hgv)

private lemma regular_kappa {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ S U b f : ℕ} (hκ : IsCardinal E κ) (hS : IsSmallPowerset E S κ κ)
    (hU : IsCompleteUltrafilter E U S κ) (hFine : IsFine E U S κ)
    (hb : E b κ) (hf : IsFunction E f b κ) :
    ∃ u, IsUnion E u (Classical.choose (exists_img_of_func hZFC hf)) ∧ E u κ := by
  let ran := Classical.choose (exists_img_of_func hZFC hf)
  have hran : ∀ α, E α ran ↔ ∃ γ, E γ b ∧ GraphValue E f γ α :=
    Classical.choose_spec (exists_img_of_func hZFC hf)
  obtain ⟨u, hu⟩ := exists_union hZFC ran
  have hu_sub : IsSubset E u κ := by
    intro x hxu
    obtain ⟨α, hαr, hxα⟩ := (hu x).mp hxu
    obtain ⟨γ, _, hgv⟩ := (hran α).mp hαr
    exact hκ.1.1 α x (graphValue_mem_cod hf hgv) hxα
  have hu_trans : IsTransitiveSet E u := by
    intro x y hxu hyx
    obtain ⟨α, hαr, hxα⟩ := (hu x).mp hxu
    obtain ⟨γ, _, hgv⟩ := (hran α).mp hαr
    have hακ : E α κ := graphValue_mem_cod hf hgv
    exact (hu y).mpr ⟨α, hαr, hκ.1.2.1 α hακ x y hxα hyx⟩
  rcases ord_trans_subset_le hZFC hκ.1 hu_sub hu_trans with huk | huk
  · exfalso
    -- Step 1: For each α ∈ κ, {x ∈ S | α ⊆ x} ∈ U
    have hcone : ∀ α, E α κ → ∃ B, E B U ∧ ∀ x, E x B ↔ E x S ∧ IsSubset E α x := by
      intro α hα
      have hdef_A : DefRel E (fun w : Fin 3 → ℕ =>
          ∀ x, E x (w 1) ↔ E x (w 2) ∧ E (w 0) x) :=
        def_all (def_iff (def_mem E 0 2) (def_and (def_mem E 0 3) (def_mem E 1 0)))
      obtain ⟨B, hBU, hB⟩ := inter_family_mem_U hZFC hirr hasym hκ hU hα hdef_A ![S] fun β hβα => by
        obtain ⟨A, hAU, hA⟩ := hFine β (hκ.1.1 α β hα hβα)
        exact ⟨A, ⟨hAU, hA⟩, fun A' ⟨_, hA'⟩ => ext_eq hZFC fun x => (hA' x).trans (hA x).symm⟩
      refine ⟨B, hBU, fun x => (hB x).trans (and_congr_right fun hxS => ?_)⟩
      constructor
      · intro hall β hβα
        obtain ⟨A, hAU, hA⟩ := hFine β (hκ.1.1 α β hα hβα)
        exact ((hA x).mp (hall β A hβα hAU hA)).2
      · intro hsub β A hβα _ hA
        exact (hA x).mpr ⟨hxS, hsub β hβα⟩
    -- Step 2: Intersect over γ ∈ b the sets {x ∈ S | f(γ) ⊆ x} ∈ U
    have hdef_B : DefRel E (fun w : Fin 4 → ℕ =>
        ∃ α, GraphValue E (w 2) (w 0) α ∧ ∀ x, E x (w 1) ↔ E x (w 3) ∧ IsSubset E α x) :=
      def_ex (def_and (def_comp ![3, 1, 0] (def_graphValue E))
        (def_all (def_iff (def_mem E 0 3)
          (def_and (def_mem E 0 5) (def_comp ![1, 0] (def_isSubset E))))))
    obtain ⟨C, hCU, hC⟩ := inter_family_mem_U hZFC hirr hasym hκ hU hb hdef_B ![f, S] fun γ hγb => by
      obtain ⟨α, ⟨hακ, hgv⟩, _⟩ := hf.2 γ hγb
      obtain ⟨B, hBU, hB⟩ := hcone α hακ
      refine ⟨B, ⟨hBU, α, hgv, hB⟩, fun B' ⟨_, α', hgv', hB'⟩ => ?_⟩
      have hαeq : α' = α := graphValue_unique hf hγb hgv' hgv
      subst hαeq
      exact ext_eq hZFC fun x => (hB' x).trans (hB x).symm
    -- C ∈ U so C is nonempty
    have hCne : ∃ x, E x C := by
      by_contra hnone
      obtain ⟨e, he⟩ := exists_empty hZFC
      have hCe : C = e := ext_eq hZFC fun x => ⟨fun hx => (hnone ⟨x, hx⟩).elim, fun hx => (he x hx).elim⟩
      exact hU.2.1 e he (hCe ▸ hCU)
    obtain ⟨x, hxC⟩ := hCne
    obtain ⟨hxS, hall⟩ := (hC x).mp hxC
    have hκx : IsSubset E κ x := by
      intro β hβκ
      have hβu : E β u := huk.symm ▸ hβκ
      obtain ⟨α, hαr, hβα⟩ := (hu β).mp hβu
      obtain ⟨γ, hγb, hgv⟩ := (hran α).mp hαr
      have hακ : E α κ := graphValue_mem_cod hf hgv
      obtain ⟨B, hBU, hB⟩ := hcone α hακ
      have hxB : E x B := hall γ B hγb hBU ⟨α, hgv, hB⟩
      exact ((hB x).mp hxB).2 β hβα
    have hxκ : x = κ := ext_eq hZFC fun β => ⟨((hS x).mp hxS).1 β, hκx β⟩
    obtain ⟨c, hcκ, hcbij⟩ := ((hS x).mp hxS).2
    rw [hxκ] at hcbij
    exact hκ.2 c hcκ hcbij
  · exact ⟨u, hu, huk⟩

private lemma union_mem_kappa_of_S {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ S U x u : ℕ} (hκ : IsCardinal E κ) (hS : IsSmallPowerset E S κ κ)
    (hU : IsCompleteUltrafilter E U S κ) (hFine : IsFine E U S κ)
    (hxS : E x S) (hu : IsUnion E u x) : E u κ := by
  obtain ⟨hxsub, b, hbκ, f, hf_func, hfbij⟩ := (hS x).mp hxS
  have hfκ : IsFunction E f b κ := by
    refine ⟨fun p hp => ?_, fun γ hγ => ?_⟩
    · obtain ⟨γ, y, hγb, hyx, hop⟩ := hf_func.1 p hp
      exact ⟨γ, y, hγb, hxsub y hyx, hop⟩
    · obtain ⟨y, ⟨hyx, hgv⟩, hyu⟩ := hf_func.2 γ hγ
      exact ⟨y, ⟨hxsub y hyx, hgv⟩, fun z ⟨_, hgz⟩ => hyu z ⟨graphValue_mem_cod hf_func hgz, hgz⟩⟩
  obtain ⟨u', hu', hu'κ⟩ := regular_kappa hZFC hirr hasym hκ hS hU hFine hbκ hfκ
  have hran_eq : Classical.choose (exists_img_of_func hZFC hfκ) = x := by
    have hran := Classical.choose_spec (exists_img_of_func hZFC hfκ)
    apply ext_eq hZFC; intro y
    rw [hran]
    constructor
    · rintro ⟨γ, _, hgv⟩; exact graphValue_mem_cod hf_func hgv
    · intro hyx; obtain ⟨γ, ⟨hγb, hgv⟩, _⟩ := hfbij y hyx; exact ⟨γ, hγb, hgv⟩
  rw [hran_eq] at hu'
  have hu_eq : u = u' := ext_eq hZFC fun z => (hu z).trans (hu' z).symm
  rwa [hu_eq]

private lemma exists_pushforward_D {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ omega S U : ℕ} (hκ : IsCardinal E κ) (hom : IsOmega E omega) (hlt : E omega κ)
    (hS : IsSmallPowerset E S κ κ) (hU : IsCompleteUltrafilter E U S κ)
    (hFine : IsFine E U S κ) :
    ∃ D, IsCompleteUltrafilter E D κ κ ∧
      ∀ α, E α κ → ∃ Y, E Y D ∧ ∀ γ, E γ Y ↔ E γ κ ∧ E α γ := by
  obtain ⟨Pκ, hPκ⟩ := exists_powerset hZFC κ
  have hdef_D : DefRel E (fun w : Fin 3 → ℕ =>
      ∃ A, E A (w 1) ∧ ∀ x, E x A ↔ E x (w 2) ∧ ∀ u, IsUnion E u x → E u (w 0)) :=
    def_ex (def_and (def_mem E 0 2) (def_all (def_iff (def_mem E 0 1)
      (def_and (def_mem E 0 4) (def_all (def_imp (def_comp ![0, 1] (def_isUnion E)) (def_mem E 0 3)))))))
  obtain ⟨D, hD⟩ := sep_of_def hZFC hdef_D ![U, S] Pκ
  have hD_iff : ∀ Y, E Y D ↔ IsSubset E Y κ ∧
      ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧ ∀ u, IsUnion E u x → E u Y := fun Y =>
    (hD Y).trans (and_congr_left fun _ => hPκ Y)
  have hpre : ∀ Y, ∃ A, ∀ x, E x A ↔ E x S ∧ ∀ u, IsUnion E u x → E u Y := by
    intro Y
    have hdef_x : DefRel E (fun w : Fin 2 → ℕ => ∀ u, IsUnion E u (w 0) → E u (w 1)) :=
      def_all (def_imp (def_comp ![0, 1] (def_isUnion E)) (def_mem E 0 2))
    exact sep_of_def hZFC hdef_x ![Y] S
  have hDU : IsCompleteUltrafilter E D κ κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hD_iff κ).mpr ⟨fun x hx => hx, S, hU.1, fun x => ⟨fun hxS => ⟨hxS, fun u hu =>
        union_mem_kappa_of_S hZFC hirr hasym hκ hS hU hFine hxS hu⟩, And.left⟩⟩
    · intro e he heD
      obtain ⟨_, A, hAU, hA⟩ := (hD_iff e).mp heD
      have hAe : A = e := ext_eq hZFC fun x =>
        ⟨fun hxA => by
          obtain ⟨_, hall⟩ := (hA x).mp hxA
          obtain ⟨u, hu⟩ := exists_union hZFC x
          exact (he u (hall u hu)).elim,
         fun hxe => (he x hxe).elim⟩
      exact hU.2.1 e he (hAe ▸ hAU)
    · intro Y hYD; exact ((hD_iff Y).mp hYD).1
    · intro Y Z hYD hYZ hZκ
      obtain ⟨_, A, hAU, hA⟩ := (hD_iff Y).mp hYD
      obtain ⟨B, hB⟩ := hpre Z
      have hAB : IsSubset E A B := fun x hxA => by
        obtain ⟨hxS, hall⟩ := (hA x).mp hxA
        exact (hB x).mpr ⟨hxS, fun u hu => hYZ u (hall u hu)⟩
      have hBS : IsSubset E B S := fun x hxB => ((hB x).mp hxB).1
      exact (hD_iff Z).mpr ⟨hZκ, B, hU.2.2.2.1 A B hAU hAB hBS, hB⟩
    · intro Y hYκ
      obtain ⟨A, hA⟩ := hpre Y
      have hAS : IsSubset E A S := fun x hx => ((hA x).mp hx).1
      rcases hU.2.2.2.2.1 A hAS with hAU | ⟨B, hBU, hB⟩
      · exact Or.inl ((hD_iff Y).mpr ⟨hYκ, A, hAU, hA⟩)
      · right
        obtain ⟨Z, hZ⟩ := exists_subset_diff hZFC κ Y
        refine ⟨Z, (hD_iff Z).mpr ⟨fun x hx => ((hZ x).mp hx).1, B, hBU, fun x => ?_⟩, hZ⟩
        rw [hB x]
        refine and_congr_right fun hxS => ?_
        constructor
        · intro hnotA u hu
          have huκ := union_mem_kappa_of_S hZFC hirr hasym hκ hS hU hFine hxS hu
          refine (hZ u).mpr ⟨huκ, fun huY => hnotA ((hA x).mpr ⟨hxS, fun u' hu' => ?_⟩)⟩
          have heq : u' = u := ext_eq hZFC fun z => (hu' z).trans (hu z).symm
          rwa [heq]
        · intro hall hxA
          obtain ⟨u, hu⟩ := exists_union hZFC x
          exact ((hZ u).mp (hall u hu)).2 (((hA x).mp hxA).2 u hu)
    · intro F hFD ⟨b, hbκ, f, hf_func, hfbij⟩
      -- Map γ ∈ b to preimage(f(γ)) ∈ U
      have hdef_pre : DefRel E (fun w : Fin 4 → ℕ =>
          ∃ Y, GraphValue E (w 2) (w 0) Y ∧
            ∀ x, E x (w 1) ↔ E x (w 3) ∧ ∀ u, IsUnion E u x → E u Y) :=
        def_ex (def_and (def_comp ![3, 1, 0] (def_graphValue E))
          (def_all (def_iff (def_mem E 0 3) (def_and (def_mem E 0 5)
            (def_all (def_imp (def_comp ![0, 1] (def_isUnion E)) (def_mem E 0 2)))))))
      obtain ⟨A, hAU, hA⟩ := inter_family_mem_U hZFC hirr hasym hκ hU hbκ hdef_pre ![f, S] fun γ hγb => by
        obtain ⟨Y, ⟨hYF, hgv⟩, _⟩ := hf_func.2 γ hγb
        obtain ⟨_, B, hBU, hB⟩ := (hD_iff Y).mp (hFD Y hYF)
        refine ⟨B, ⟨hBU, Y, hgv, hB⟩, fun B' ⟨_, Y', hgv', hB'⟩ => ?_⟩
        have hYeq : Y' = Y := graphValue_unique hf_func hγb hgv' hgv
        subst hYeq
        exact ext_eq hZFC fun x => (hB' x).trans (hB x).symm
      have hdef_int : DefRel E (fun w : Fin 2 → ℕ => ∀ Y, E Y (w 1) → E (w 0) Y) :=
        def_all (def_imp (def_mem E 0 2) (def_mem E 1 0))
      obtain ⟨I, hI⟩ := sep_of_def hZFC hdef_int ![F] κ
      refine ⟨I, (hD_iff I).mpr ⟨fun γ hγ => ((hI γ).mp hγ).1, A, hAU, fun x => ?_⟩, hI⟩
      rw [hA x]
      refine and_congr_right fun hxS => ?_
      constructor
      · intro hall u hu
        have huκ := union_mem_kappa_of_S hZFC hirr hasym hκ hS hU hFine hxS hu
        refine (hI u).mpr ⟨huκ, fun Y hYF => ?_⟩
        obtain ⟨γ, ⟨hγb, hgv⟩, _⟩ := hfbij Y hYF
        obtain ⟨_, B, hBU, hB⟩ := (hD_iff Y).mp (hFD Y hYF)
        exact ((hB x).mp (hall γ B hγb hBU ⟨Y, hgv, hB⟩)).2 u hu
      · intro hall γ B hγb _ ⟨Y, hgv, hB⟩
        have hYF : E Y F := graphValue_mem_cod hf_func hgv
        exact (hB x).mpr ⟨hxS, fun u hu => ((hI u).mp (hall u hu)).2 Y hYF⟩
  refine ⟨D, hDU, fun α hακ => ?_⟩
  obtain ⟨sα, hsα⟩ := exists_succ hZFC α
  have hsακ : E sα κ := card_succ_mem hZFC hirr hasym hκ hom hlt hακ hsα
  obtain ⟨A, hAU, hA⟩ := hFine sα hsακ
  have hdef_gt : DefRel E (fun w : Fin 2 → ℕ => E (w 1) (w 0)) := def_mem E 1 0
  obtain ⟨Y, hY⟩ := sep_of_def hZFC hdef_gt ![α] κ
  obtain ⟨B, hB⟩ := hpre Y
  have hAB : IsSubset E A B := fun x hxA => by
    obtain ⟨hxS, hsx⟩ := (hA x).mp hxA
    refine (hB x).mpr ⟨hxS, fun u hu => (hY u).mpr
      ⟨union_mem_kappa_of_S hZFC hirr hasym hκ hS hU hFine hxS hu,
        (hu α).mpr ⟨sα, hsx, (hsα α).mpr (Or.inr rfl)⟩⟩⟩
  have hBS : IsSubset E B S := fun x hx => ((hB x).mp hx).1
  exact ⟨Y, (hD_iff Y).mpr ⟨fun γ hγ => ((hY γ).mp hγ).1, B, hU.2.2.2.1 A B hAU hAB hBS, hB⟩, hY⟩

/-! ### 5. Scott's Lemma inside `E`: `ω`-recursion and normal ultrafilter `N` on `κ` -/

private lemma exists_omega_rec {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {omega e F a0 step : ℕ} (hom : IsOmega E omega) (he : IsEmptySet E e) (heω : E e omega)
    (ha0 : E a0 F) (hstep : IsFunction E step F F) :
    ∃ seq, IsFunction E seq omega F ∧ GraphValue E seq e a0 ∧
      ∀ n s a b, E n omega → IsSuccessor E s n →
        GraphValue E seq n a → GraphValue E seq s b → GraphValue E step a b := by
  -- Good finite approximation up to n ∈ omega: domain is succ(n)
  let GoodApprox (s n : ℕ) : Prop :=
    E n omega ∧ ∃ sn, IsSuccessor E sn n ∧ IsFunction E s sn F ∧
      GraphValue E s e a0 ∧
      ∀ k sk a b, E k n → IsSuccessor E sk k →
        GraphValue E s k a → GraphValue E s sk b → GraphValue E step a b
  have hdef_ga : DefRel E (fun w : Fin 6 → ℕ =>
      ∃ n sn, E n (w 1) ∧ IsSuccessor E sn n ∧ IsFunction E (w 0) sn (w 3) ∧
        GraphValue E (w 0) (w 2) (w 4) ∧
        ∀ k sk a b, E k n → IsSuccessor E sk k →
          GraphValue E (w 0) k a → GraphValue E (w 0) sk b → GraphValue E (w 5) a b) :=
    def_ex (def_ex (def_and (def_mem E 1 3) (def_and (def_comp ![0, 1] (def_isSuccessor E))
      (def_and (def_comp ![2, 0, 5] (def_isFunction E))
        (def_and (def_comp ![2, 4, 6] (def_graphValue E))
          (def_all (def_all (def_all (def_all (def_imp (def_mem E 3 5)
            (def_imp (def_comp ![2, 3] (def_isSuccessor E))
              (def_imp (def_comp ![6, 3, 1] (def_graphValue E))
                (def_imp (def_comp ![6, 2, 0] (def_graphValue E))
                  (def_comp ![11, 1, 0] (def_graphValue E)))))))))))))))
  obtain ⟨prod, hprod⟩ := exists_cart hZFC omega F
  obtain ⟨pprod, hpprod⟩ := exists_powerset hZFC prod
  obtain ⟨G, hG⟩ := sep_of_def hZFC hdef_ga ![omega, e, F, a0, step] pprod
  have hG_iff : ∀ s, E s G ↔ ∃ n, GoodApprox s n := by
    intro s
    refine (hG s).trans ⟨fun ⟨_, n, sn, h1, h2, h3, h4, h5⟩ => ⟨n, h1, sn, h2, h3, h4, h5⟩,
      fun ⟨n, hnω, sn, hsn, hf, h0, hrec⟩ => ⟨?_, n, sn, hnω, hsn, hf, h0, hrec⟩⟩
    obtain ⟨sn', hsn', hsn'ω⟩ := hom.2.1.2 n hnω
    have hsn_eq : sn = sn' := ext_eq hZFC fun x => (hsn x).trans (hsn' x).symm
    have hsnω : E sn omega := hsn_eq ▸ hsn'ω
    rw [hpprod]
    intro p hp
    obtain ⟨k, a, hksn, haF, hop⟩ := hf.1 p hp
    exact (hprod p).mpr ⟨k, a, hom.1.1 sn k hsnω hksn, haF, hop⟩
  -- Any two good approximations agree on common domain (by induction on omega)
  have hga_agree : ∀ s₁ n₁ s₂ n₂, GoodApprox s₁ n₁ → GoodApprox s₂ n₂ →
      ∀ k a₁ a₂, E k omega → GraphValue E s₁ k a₁ → GraphValue E s₂ k a₂ → a₁ = a₂ := by
    intro s₁ n₁ s₂ n₂ ⟨hn1, sn1, hsn1, hf1, h01, hrec1⟩ ⟨hn2, sn2, hsn2, hf2, h02, hrec2⟩
    have hdef_eqv : DefRel E (fun w : Fin 3 → ℕ =>
        ∀ a₁ a₂, GraphValue E (w 1) (w 0) a₁ → GraphValue E (w 2) (w 0) a₂ → a₁ = a₂) :=
      def_all (def_all (def_imp (def_comp ![3, 2, 1] (def_graphValue E))
        (def_imp (def_comp ![4, 2, 0] (def_graphValue E)) (def_eq E 1 0))))
    obtain ⟨W, hW⟩ := sep_of_def hZFC hdef_eqv ![s₁, s₂] omega
    have hsn1_dom : ∀ k a, GraphValue E s₁ k a → E k sn1 := by
      intro k a ⟨p, hp, hop⟩; obtain ⟨k', _, hk', _, hop'⟩ := hf1.1 p hp
      obtain ⟨rfl, _⟩ := opair_inj hop hop'; exact hk'
    have hsn2_dom : ∀ k a, GraphValue E s₂ k a → E k sn2 := by
      intro k a ⟨p, hp, hop⟩; obtain ⟨k', _, hk', _, hop'⟩ := hf2.1 p hp
      obtain ⟨rfl, _⟩ := opair_inj hop hop'; exact hk'
    have hind : IsInductive E W := by
      refine ⟨⟨e, he, (hW e).mpr ⟨heω, fun a₁ a₂ ha1 ha2 => ?_⟩⟩, fun k hkW => ?_⟩
      · have he1 : E e sn1 := hsn1_dom e a₁ ha1
        have he2 : E e sn2 := hsn2_dom e a₂ ha2
        exact (graphValue_unique hf1 he1 ha1 h01).trans (graphValue_unique hf2 he2 ha2 h02).symm
      · obtain ⟨hkω, hkeq⟩ := (hW k).mp hkW
        obtain ⟨sk, hsk, hskω⟩ := hom.2.1.2 k hkω
        refine ⟨sk, hsk, (hW sk).mpr ⟨hskω, fun b₁ b₂ hb1 hb2 => ?_⟩⟩
        have hsk1 : E sk sn1 := hsn1_dom sk b₁ hb1
        have hsk2 : E sk sn2 := hsn2_dom sk b₂ hb2
        have hkn1 : E k n₁ := by
          rcases (hsn1 sk).mp hsk1 with hskn1 | hskn1
          · exact hom.1.2.1 n₁ hn1 sk k hskn1 ((hsk k).mpr (Or.inr rfl))
          · exact hskn1 ▸ (hsk k).mpr (Or.inr rfl)
        have hkn2 : E k n₂ := by
          rcases (hsn2 sk).mp hsk2 with hskn2 | hskn2
          · exact hom.1.2.1 n₂ hn2 sk k hskn2 ((hsk k).mpr (Or.inr rfl))
          · exact hskn2 ▸ (hsk k).mpr (Or.inr rfl)
        obtain ⟨a₁, ⟨ha1F, ha1⟩, _⟩ := hf1.2 k ((hsn1 k).mpr (Or.inl hkn1))
        obtain ⟨a₂, ⟨_, ha2⟩, _⟩ := hf2.2 k ((hsn2 k).mpr (Or.inl hkn2))
        have haeq : a₁ = a₂ := hkeq a₁ a₂ ha1 ha2
        subst haeq
        exact graphValue_unique hstep ha1F
          (hrec1 k sk a₁ b₁ hkn1 hsk ha1 hb1) (hrec2 k sk a₁ b₂ hkn2 hsk ha2 hb2)
    intro k a₁ a₂ hkω ha1 ha2
    exact ((hW k).mp (hom.2.2 W hind k hkω)).2 a₁ a₂ ha1 ha2
  -- Existence of a good approximation at every n ∈ omega (by induction on omega)
  have hga_ex : ∀ n, E n omega → ∃ s, GoodApprox s n := by
    have hdef_exn : DefRel E (fun w : Fin 2 → ℕ =>
        ∃ s, E s (w 1) ∧ ∃ sn, IsSuccessor E sn (w 0) ∧ ∃ a, GraphValue E s (w 0) a) :=
      def_ex (def_and (def_mem E 0 2) (def_ex (def_and (def_comp ![0, 2] (def_isSuccessor E))
        (def_ex (def_comp ![2, 3, 0] (def_graphValue E))))))
    -- Even simpler: W = {n ∈ omega | ∃ s ∈ G, ∃ a, GraphValue E s n a}
    have hdef_W : DefRel E (fun w : Fin 2 → ℕ => ∃ s, E s (w 1) ∧ ∃ a, GraphValue E s (w 0) a) :=
      def_ex (def_and (def_mem E 0 2) (def_ex (def_comp ![1, 2, 0] (def_graphValue E))))
    obtain ⟨W, hW⟩ := sep_of_def hZFC hdef_W ![G] omega
    have hga_at_n : ∀ n, E n W → ∃ s, GoodApprox s n := by
      -- Better: directly prove ∀ n ∈ omega, ∃ s, GoodApprox s n using W := {n ∈ omega | ∃ s ∈ G, ∀ k, E k n → ∃ a, GraphValue E s k a}
      intro n hnW
      obtain ⟨hnω, s, hsG, a, hga⟩ := (hW n).mp hnW
      obtain ⟨m, hmω, sm, hsm, hfm, h0m, hrecm⟩ := (hG_iff s).mp hsG
      -- Restrict s to succ(n)!
      obtain ⟨sn, hsn⟩ := exists_succ hZFC n
      have hnsm : E n sm := by
        obtain ⟨p, hp, hop⟩ := hga; obtain ⟨n', _, hn', _, hop'⟩ := hfm.1 p hp
        obtain ⟨rfl, _⟩ := opair_inj hop hop'; exact hn'
      have hsnsm : IsSubset E sn sm := fun k hk => by
        rcases (hsn k).mp hk with hkn | rfl
        · exact hom.1.2.1 sm (by
            obtain ⟨sm', hsm', hsm'ω⟩ := hom.2.1.2 m hmω
            rwa [ext_eq hZFC fun x => (hsm x).trans (hsm' x).symm]) n k hnsm hkn
        · exact hnsm
      have hdef_res : DefRel E (fun w : Fin 2 → ℕ =>
          ∃ k a, E k (w 1) ∧ IsOrderedPair E (w 0) k a) :=
        def_ex (def_ex (def_and (def_mem E 1 3) (def_comp ![2, 1, 0] (def_isOrderedPair E))))
      obtain ⟨s', hs'⟩ := sep_of_def hZFC hdef_res ![sn] s
      have hs'_gv : ∀ k b, GraphValue E s' k b ↔ E k sn ∧ GraphValue E s k b := by
        intro k b
        constructor
        · rintro ⟨p, hps', hop⟩
          obtain ⟨hps, k', a', hk'sn, hop'⟩ := (hs' p).mp hps'
          obtain ⟨rfl, rfl⟩ := opair_inj hop hop'
          exact ⟨hk'sn, p, hps, hop⟩
        · rintro ⟨hksn, p, hps, hop⟩
          exact ⟨p, (hs' p).mpr ⟨hps, k, b, hksn, hop⟩, hop⟩
      have hfs' : IsFunction E s' sn F := by
        refine ⟨fun p hp => ?_, fun k hksn => ?_⟩
        · obtain ⟨hps, k, b, hksn, hop⟩ := (hs' p).mp hp
          exact ⟨k, b, hksn, graphValue_mem_cod hfm ⟨p, hps, hop⟩, hop⟩
        · obtain ⟨b, ⟨hbF, hgb⟩, hbu⟩ := hfm.2 k (hsnsm k hksn)
          exact ⟨b, ⟨hbF, (hs'_gv k b).mpr ⟨hksn, hgb⟩⟩, fun c ⟨hcF, hgc⟩ =>
            hbu c ⟨hcF, ((hs'_gv k c).mp hgc).2⟩⟩
      have he_sn : E e sn := by
        by_cases hne : n = e
        · rw [← hne]; exact (hsn n).mpr (Or.inr rfl)
        · rcases hom.1.2.2 e n heω hnω with heq | hlt | hgt
          · exact (hne heq.symm).elim
          · exact (hsn e).mpr (Or.inl hlt)
          · exact (he n hgt).elim
      refine ⟨s', hnω, sn, hsn, hfs', (hs'_gv e a0).mpr ⟨he_sn, h0m⟩, fun k sk b c hkn hsk hkb hskc => ?_⟩
      have hkm : E k m := by
        rcases (hsm n).mp hnsm with hnm | rfl
        · exact hom.1.2.1 m hmω n k hnm hkn
        · exact hkn
      exact hrecm k sk b c hkm hsk ((hs'_gv k b).mp hkb).2 ((hs'_gv sk c).mp hskc).2
    have hind : IsInductive E W := by
      refine ⟨⟨e, he, ?_⟩, fun n hnW => ?_⟩
      · -- Base case: n = e, s = {(e, a0)}
        obtain ⟨se, hse⟩ := exists_succ hZFC e
        obtain ⟨pe, hpe⟩ := exists_opair hZFC e a0
        obtain ⟨s0, hs0⟩ := exists_pair hZFC pe pe
        have hs0_gv : ∀ k b, GraphValue E s0 k b ↔ k = e ∧ b = a0 := by
          intro k b
          constructor
          · rintro ⟨p, hp, hop⟩
            have hpeq : p = pe := by rcases (hs0 p).mp hp with rfl | rfl <;> rfl
            subst hpeq; exact opair_inj hop hpe
          · rintro ⟨rfl, rfl⟩
            exact ⟨pe, (hs0 pe).mpr (Or.inl rfl), hpe⟩
        have hs0_func : IsFunction E s0 se F := by
          refine ⟨fun p hp => ?_, fun k hk => ?_⟩
          · have hpeq : p = pe := by rcases (hs0 p).mp hp with rfl | rfl <;> rfl
            subst hpeq; exact ⟨e, a0, (hse e).mpr (Or.inr rfl), ha0, hpe⟩
          · have hke : k = e := by
              rcases (hse k).mp hk with h | h
              · exact (he k h).elim
              · exact h
            rw [hke]
            exact ⟨a0, ⟨ha0, (hs0_gv e a0).mpr ⟨rfl, rfl⟩⟩, fun b ⟨_, hb⟩ => ((hs0_gv e b).mp hb).2⟩
        have hs0G : E s0 G := (hG_iff s0).mpr ⟨e, heω, se, hse, hs0_func, (hs0_gv e a0).mpr ⟨rfl, rfl⟩,
          fun k _ _ _ hke => (he k hke).elim⟩
        exact (hW e).mpr ⟨heω, s0, hs0G, a0, (hs0_gv e a0).mpr ⟨rfl, rfl⟩⟩
      · -- Inductive step: n ∈ W → succ(n) ∈ W
        obtain ⟨s, hnω, sn, hsn, hfs, h0s, hrecs⟩ := hga_at_n n hnW
        obtain ⟨sn', hsn', hsn'ω⟩ := hom.2.1.2 n hnω
        have hsn_eq : sn = sn' := ext_eq hZFC fun x => (hsn x).trans (hsn' x).symm
        have hsnω : E sn omega := hsn_eq ▸ hsn'ω
        obtain ⟨ssn, hssn⟩ := exists_succ hZFC sn
        obtain ⟨a, ⟨haF, hna⟩, _⟩ := hfs.2 n ((hsn n).mpr (Or.inr rfl))
        obtain ⟨b, ⟨hbF, hab⟩, _⟩ := hstep.2 a haF
        obtain ⟨psb, hpsb⟩ := exists_opair hZFC sn b
        obtain ⟨spsb, hspsb⟩ := exists_pair hZFC psb psb
        obtain ⟨s', hs'⟩ := exists_bunion hZFC s spsb
        have hs'_gv : ∀ k c, GraphValue E s' k c ↔ GraphValue E s k c ∨ (k = sn ∧ c = b) := by
          intro k c
          constructor
          · rintro ⟨p, hp, hop⟩
            rcases (hs' p).mp hp with hps | hpp
            · exact Or.inl ⟨p, hps, hop⟩
            · have hpeq : p = psb := by rcases (hspsb p).mp hpp with rfl | rfl <;> rfl
              subst hpeq; exact Or.inr (opair_inj hop hpsb)
          · rintro (⟨p, hps, hop⟩ | ⟨rfl, rfl⟩)
            · exact ⟨p, (hs' p).mpr (Or.inl hps), hop⟩
            · exact ⟨psb, (hs' psb).mpr (Or.inr ((hspsb psb).mpr (Or.inl rfl))), hpsb⟩
        have hfs' : IsFunction E s' ssn F := by
          refine ⟨fun p hp => ?_, fun k hk => ?_⟩
          · rcases (hs' p).mp hp with hps | hpp
            · obtain ⟨k, c, hksn, hcF, hop⟩ := hfs.1 p hps
              exact ⟨k, c, (hssn k).mpr (Or.inl hksn), hcF, hop⟩
            · have hpeq : p = psb := by rcases (hspsb p).mp hpp with rfl | rfl <;> rfl
              subst hpeq; exact ⟨sn, b, (hssn sn).mpr (Or.inr rfl), hbF, hpsb⟩
          · rcases (hssn k).mp hk with hksn | hkeq
            · obtain ⟨c, ⟨hcF, hkc⟩, hcu⟩ := hfs.2 k hksn
              refine ⟨c, ⟨hcF, (hs'_gv k c).mpr (Or.inl hkc)⟩, fun d ⟨hdF, hkd⟩ => ?_⟩
              rcases (hs'_gv k d).mp hkd with h | ⟨hksn', _⟩
              · exact hcu d ⟨hdF, h⟩
              · exact (hirr k (hksn' ▸ hksn)).elim
            · rw [hkeq]
              refine ⟨b, ⟨hbF, (hs'_gv sn b).mpr (Or.inr ⟨rfl, rfl⟩)⟩, fun d ⟨_, hkd⟩ => ?_⟩
              rcases (hs'_gv sn d).mp hkd with h | ⟨_, hdb⟩
              · exfalso
                obtain ⟨p, hps, hop⟩ := h; obtain ⟨k', _, hk', _, hop'⟩ := hfs.1 p hps
                obtain ⟨hke, _⟩ := opair_inj hop hop'; exact hirr sn (hke ▸ hk')
              · exact hdb
        have hs'G : E s' G := (hG_iff s').mpr ⟨sn, hsnω, ssn, hssn, hfs',
          (hs'_gv e a0).mpr (Or.inl h0s), fun k sk c d hksn hsk hkc hskd => by
            rcases (hsn k).mp hksn with hkn | hkeq
            · have hkc_s : GraphValue E s k c := by
                rcases (hs'_gv k c).mp hkc with h | ⟨hksn', _⟩
                · exact h
                · exact (hirr k (hksn' ▸ hksn)).elim
              have hsk_sn : E sk sn := by
                have hsk_le := ord_succ_le hZFC (ord_mem_is_ord hom.1 hsnω) hksn hsk
                rcases hsk_le with hskeq | hsklt
                · exfalso
                  have hkn_eq := succ_inj_of_irrefl hirr hasym (hskeq ▸ hsk) hsn
                  exact hirr k (hkn_eq ▸ hkn)
                · exact hsklt
              have hskd_s : GraphValue E s sk d := by
                rcases (hs'_gv sk d).mp hskd with h | ⟨hsk', _⟩
                · exact h
                · exact (hirr sk (hsk' ▸ hsk_sn)).elim
              exact hrecs k sk c d hkn hsk hkc_s hskd_s
            · rw [hkeq] at hsk hkc
              have hskeq : sk = sn := ext_eq hZFC fun x => (hsk x).trans (hsn x).symm
              rw [hskeq] at hskd
              have hcn : c = a := by
                rcases (hs'_gv n c).mp hkc with h | ⟨hne, _⟩
                · exact graphValue_unique hfs ((hsn n).mpr (Or.inr rfl)) h hna
                · exact (hirr n (hne ▸ (hsn n).mpr (Or.inr rfl))).elim
              have hdb : d = b := by
                rcases (hs'_gv sn d).mp hskd with h | ⟨_, hdb'⟩
                · exfalso
                  obtain ⟨p, hps, hop⟩ := h; obtain ⟨k', _, hk', _, hop'⟩ := hfs.1 p hps
                  obtain ⟨hke, _⟩ := opair_inj hop hop'; exact hirr sn (hke ▸ hk')
                · exact hdb'
              rw [hcn, hdb]; exact hab⟩
        exact ⟨sn, hsn, (hW sn).mpr ⟨hsnω, s', hs'G, b, (hs'_gv sn b).mpr (Or.inr ⟨rfl, rfl⟩)⟩⟩
    intro n hnω
    exact hga_at_n n (hom.2.2 W hind n hnω)
  -- Union of G is our desired function seq : omega → F
  obtain ⟨seq, hseq⟩ := exists_union hZFC G
  have hseq_gv : ∀ k a, GraphValue E seq k a ↔ ∃ s, E s G ∧ GraphValue E s k a := by
    intro k a
    constructor
    · rintro ⟨p, hp, hop⟩; obtain ⟨s, hsG, hps⟩ := (hseq p).mp hp; exact ⟨s, hsG, p, hps, hop⟩
    · rintro ⟨s, hsG, p, hps, hop⟩; exact ⟨p, (hseq p).mpr ⟨s, hsG, hps⟩, hop⟩
  have hseq_func : IsFunction E seq omega F := by
    refine ⟨fun p hp => ?_, fun k hkω => ?_⟩
    · obtain ⟨s, hsG, hps⟩ := (hseq p).mp hp
      obtain ⟨n, hnω, sn, hsn, hfs, _, _⟩ := (hG_iff s).mp hsG
      obtain ⟨sn', hsn', hsn'ω⟩ := hom.2.1.2 n hnω
      have hsnω : E sn omega := (ext_eq hZFC fun x => (hsn x).trans (hsn' x).symm) ▸ hsn'ω
      obtain ⟨k, a, hksn, haF, hop⟩ := hfs.1 p hps
      exact ⟨k, a, hom.1.1 sn k hsnω hksn, haF, hop⟩
    · obtain ⟨s, hga⟩ := hga_ex k hkω
      have ⟨_, sk, hsk, hfs, _, _⟩ := hga
      obtain ⟨a, ⟨haF, hka⟩, _⟩ := hfs.2 k ((hsk k).mpr (Or.inr rfl))
      refine ⟨a, ⟨haF, (hseq_gv k a).mpr ⟨s, (hG_iff s).mpr ⟨k, hga⟩, hka⟩⟩, fun b ⟨_, hkb⟩ => ?_⟩
      obtain ⟨s', hs'G, hkb'⟩ := (hseq_gv k b).mp hkb
      obtain ⟨m, hgam⟩ := (hG_iff s').mp hs'G
      exact hga_agree s' m s k hgam hga k b a hkω hkb' hka
  obtain ⟨s0, hga0⟩ := hga_ex e heω
  refine ⟨seq, hseq_func, (hseq_gv e a0).mpr ⟨s0, (hG_iff s0).mpr ⟨e, hga0⟩, hga0.2.choose_spec.2.2.1⟩,
    fun n sn a b hnω hsn hna hsnb => ?_⟩
  obtain ⟨sn', hsn', hsn'ω⟩ := hom.2.1.2 n hnω
  have hsnω : E sn omega := (ext_eq hZFC fun x => (hsn x).trans (hsn' x).symm) ▸ hsn'ω
  obtain ⟨s, hga⟩ := hga_ex sn hsnω
  have ⟨_, ssn, hssn, hfs, _, hrecs⟩ := hga
  have hsG : E s G := (hG_iff s).mpr ⟨sn, hga⟩
  obtain ⟨a', ⟨_, hna'⟩, _⟩ := hfs.2 n ((hssn n).mpr (Or.inl ((hsn n).mpr (Or.inr rfl))))
  obtain ⟨b', ⟨_, hsnb'⟩, _⟩ := hfs.2 sn ((hssn sn).mpr (Or.inr rfl))
  have haeq : a = a' := graphValue_unique hseq_func hnω hna ((hseq_gv n a').mpr ⟨s, hsG, hna'⟩)
  have hbeq : b = b' := graphValue_unique hseq_func hsnω hsnb ((hseq_gv sn b').mpr ⟨s, hsG, hsnb'⟩)
  subst haeq; subst hbeq
  exact hrecs n sn a b ((hsn n).mpr (Or.inr rfl)) hsn hna' hsnb'

private lemma exists_normal_on_kappa {E : Membership} (hZFC : ModelsZFC E)
    (hirr : ∀ a, ¬ E a a) (hasym : ∀ a b, E a b → ¬ E b a)
    {κ omega D : ℕ} (hκ : IsCardinal E κ) (hom : IsOmega E omega) (hlt : E omega κ)
    (hD : IsCompleteUltrafilter E D κ κ)
    (hDunb : ∀ α, E α κ → ∃ Y, E Y D ∧ ∀ γ, E γ Y ↔ E γ κ ∧ E α γ) :
    ∃ N, IsCompleteUltrafilter E N κ κ ∧
      (∀ α, E α κ → ∃ Y, E Y N ∧ ∀ β, E β Y ↔ E β κ ∧ E α β) ∧
      ∀ g, IsFunction E g κ N →
        ∃ Δ, E Δ N ∧ ∀ β, E β Δ ↔ E β κ ∧ ∀ α B, E α β → GraphValue E g α B → E β B := by
  -- 1. Build F = {f ∈ κ^κ | ∀ α ∈ κ, {γ ∈ κ | α ∈ f(γ)} ∈ D}
  obtain ⟨fset, hfset⟩ := exists_func_set hZFC κ κ
  have hdef_F : DefRel E (fun w : Fin 3 → ℕ =>
      ∀ α, E α (w 1) → ∃ Y, E Y (w 2) ∧ ∀ γ, E γ Y ↔ E γ (w 1) ∧ ∃ y, GraphValue E (w 0) γ y ∧ E α y) :=
    def_all (def_imp (def_mem E 0 2) (def_ex (def_and (def_mem E 0 4)
      (def_all (def_iff (def_mem E 0 1) (def_and (def_mem E 0 4)
        (def_ex (def_and (def_comp ![4, 1, 0] (def_graphValue E)) (def_mem E 3 0)))))))))
  obtain ⟨F, hF⟩ := sep_of_def hZFC hdef_F ![κ, D] fset
  have hF_iff : ∀ f, E f F ↔ IsFunction E f κ κ ∧
      ∀ α, E α κ → ∃ Y, E Y D ∧ ∀ γ, E γ Y ↔ E γ κ ∧ ∃ y, GraphValue E f γ y ∧ E α y := fun f =>
    (hF f).trans (and_congr_left fun _ => hfset f)
  -- id_κ ∈ F
  obtain ⟨idκ, hidκ_func, hidκ_gv⟩ := exists_func_of_def hZFC (def_eq E 0 1) ![] κ κ fun γ hγ =>
    ⟨γ, ⟨hγ, rfl⟩, fun z hz => hz.2.symm⟩
  have hidκF : E idκ F := by
    refine (hF_iff idκ).mpr ⟨hidκ_func, fun α hα => ?_⟩
    obtain ⟨Y, hYD, hY⟩ := hDunb α hα
    refine ⟨Y, hYD, fun γ => (hY γ).trans (and_congr_right fun hγκ => ?_)⟩
    constructor
    · intro hαγ; exact ⟨γ, (hidκ_gv γ γ hγκ hγκ).mpr rfl, hαγ⟩
    · rintro ⟨y, hgv, hαy⟩
      have hyγ : y = γ := ((hidκ_gv γ y hγκ (graphValue_mem_cod hidκ_func hgv)).mp hgv).symm
      rwa [← hyγ]
  -- Define LtD f g ↔ ∃ Y ∈ D, ∀ γ, γ ∈ Y ↔ γ ∈ κ ∧ ∃ y z, f(γ) = y ∧ g(γ) = z ∧ y ∈ z
  let LtD (f g : ℕ) : Prop :=
    ∃ Y, E Y D ∧ ∀ γ, E γ Y ↔ E γ κ ∧ ∃ y z, GraphValue E f γ y ∧ GraphValue E g γ z ∧ E y z
  have hdef_LtD : DefRel E (fun w : Fin 4 → ℕ =>
      ∃ Y, E Y (w 3) ∧ ∀ γ, E γ Y ↔ E γ (w 2) ∧ ∃ y z,
        GraphValue E (w 0) γ y ∧ GraphValue E (w 1) γ z ∧ E y z) :=
    def_ex (def_and (def_mem E 0 4) (def_all (def_iff (def_mem E 0 1)
      (def_and (def_mem E 0 4) (def_ex (def_ex (def_and (def_comp ![4, 2, 1] (def_graphValue E))
        (def_and (def_comp ![5, 2, 0] (def_graphValue E)) (def_mem E 1 0)))))))))
  -- 2. Prove ∃ f₀ ∈ F, ∀ g ∈ F, ¬ LtD g f₀
  have hex_min : ∃ f₀, E f₀ F ∧ ∀ g, E g F → ¬ LtD g f₀ := by
    by_contra hno
    have hall_lt : ∀ f, E f F → ∃ g, E g F ∧ LtD g f := by
      intro f hfF
      by_contra hnot
      exact hno ⟨f, hfF, fun g hgF hlt => hnot ⟨g, hgF, hlt⟩⟩
    -- Build C = { {g ∈ F | LtD g f} | f ∈ F } via Replacement
    have hdef_ltset : DefRel E (fun w : Fin 5 → ℕ =>
        -- w 0 = f, w 1 = A, w 2 = F, w 3 = κ, w 4 = D
        ∀ g, E g (w 1) ↔ E g (w 2) ∧
          ∃ Y, E Y (w 4) ∧ ∀ γ, E γ Y ↔ E γ (w 3) ∧ ∃ y z,
            GraphValue E g γ y ∧ GraphValue E (w 0) γ z ∧ E y z) :=
      def_all (def_iff (def_mem E 0 2) (def_and (def_mem E 0 3) (def_comp ![0, 1, 4, 5] hdef_LtD)))
    obtain ⟨C, hC⟩ := rep_of_def hZFC hdef_ltset ![F, κ, D] F fun f hfF => by
      obtain ⟨A, hA⟩ := sep_of_def hZFC hdef_LtD ![f, κ, D] F
      exact ⟨A, hA, fun B hB => ext_eq hZFC fun g => (hB g).trans (hA g).symm⟩
    have hCne : ∀ A, E A C → ∃ g, E g A := by
      intro A hAC
      obtain ⟨f, hfF, hA⟩ := (hC A).mp hAC
      obtain ⟨g, hgF, hlt⟩ := hall_lt f hfF
      exact ⟨g, (hA g).mpr ⟨hgF, hlt⟩⟩
    obtain ⟨_, ch, _, hch_func, hch_mem⟩ := exists_choice hZFC hCne
    -- Build step : F → F with LtD (step f) f
    have hdef_step : DefRel E (fun w : Fin 6 → ℕ =>
        -- w 0 = f, w 1 = g, w 2 = F, w 3 = κ, w 4 = D, w 5 = ch
        ∃ A, (∀ h, E h A ↔ E h (w 2) ∧
          ∃ Y, E Y (w 4) ∧ ∀ γ, E γ Y ↔ E γ (w 3) ∧ ∃ y z,
            GraphValue E h γ y ∧ GraphValue E (w 0) γ z ∧ E y z) ∧
          GraphValue E (w 5) A (w 1)) :=
      def_ex (def_and (def_all (def_iff (def_mem E 0 1)
        (def_and (def_mem E 0 4) (def_comp ![0, 2, 5, 6] hdef_LtD))))
        (def_comp ![6, 0, 2] (def_graphValue E)))
    obtain ⟨step, hstep_func, hstep_gv⟩ := exists_func_of_def hZFC hdef_step ![F, κ, D, ch] F F fun f hfF => by
      obtain ⟨A, hA⟩ := sep_of_def hZFC hdef_LtD ![f, κ, D] F
      have hAC : E A C := (hC A).mpr ⟨f, hfF, hA⟩
      obtain ⟨g, ⟨_, hchg⟩, _⟩ := hch_func.2 A hAC
      have hgF : E g F := ((hA g).mp (hch_mem A g hAC hchg)).1
      refine ⟨g, ⟨hgF, A, hA, hchg⟩, fun g' ⟨_, A', hA', hchg'⟩ => ?_⟩
      have hAA' : A' = A := ext_eq hZFC fun h => (hA' h).trans (hA h).symm
      subst hAA'
      exact graphValue_unique hch_func hAC hchg' hchg
    have hstep_lt : ∀ f g, E f F → GraphValue E step f g → LtD g f := by
      intro f g hfF hgv
      have hgF : E g F := graphValue_mem_cod hstep_func hgv
      obtain ⟨A, hA, hchg⟩ := (hstep_gv f g hfF hgF).mp hgv
      exact ((hA g).mp (hch_mem A g ((hC A).mpr ⟨f, hfF, hA⟩) hchg)).2
    -- Apply ω-recursion to get seq : omega → F
    obtain ⟨e, he, heω⟩ := hom.2.1.1
    obtain ⟨seq, hseq_func, hseq0, hseq_step⟩ :=
      exists_omega_rec hZFC hirr hasym hom he heω hidκF hstep_func
    -- Intersect A_n = {γ ∈ κ | seq(n+1)(γ) ∈ seq(n)(γ)} ∈ D over n ∈ omega
    have hdef_An : DefRel E (fun w : Fin 4 → ℕ =>
        ∃ sn f g, IsSuccessor E sn (w 0) ∧ GraphValue E (w 2) (w 0) f ∧ GraphValue E (w 2) sn g ∧
          ∀ γ, E γ (w 1) ↔ E γ (w 3) ∧ ∃ y z, GraphValue E g γ y ∧ GraphValue E f γ z ∧ E y z) :=
      def_ex (def_ex (def_ex (def_and (def_comp ![2, 3] (def_isSuccessor E))
        (def_and (def_comp ![5, 3, 1] (def_graphValue E))
          (def_and (def_comp ![5, 2, 0] (def_graphValue E))
            (def_all (def_iff (def_mem E 0 5) (def_and (def_mem E 0 7) (def_ex (def_ex
              (def_and (def_comp ![3, 2, 1] (def_graphValue E))
                (def_and (def_comp ![4, 2, 0] (def_graphValue E)) (def_mem E 1 0)))))))))))))
    obtain ⟨A, hAD, hA⟩ := inter_family_mem_U hZFC hirr hasym hκ hD hlt hdef_An ![seq, κ] fun n hnω => by
      obtain ⟨sn, hsn, hsnω⟩ := hom.2.1.2 n hnω
      obtain ⟨f, ⟨hfF, hnf⟩, _⟩ := hseq_func.2 n hnω
      obtain ⟨g, ⟨_, hsng⟩, _⟩ := hseq_func.2 sn hsnω
      have hgf : LtD g f := hstep_lt f g hfF (hseq_step n sn f g hnω hsn hnf hsng)
      obtain ⟨Y, hYD, hY⟩ := hgf
      refine ⟨Y, ⟨hYD, sn, f, g, hsn, hnf, hsng, hY⟩,
        fun Y' ⟨_, sn', f', g', hsn', hnf', hsng', hY'⟩ => ?_⟩
      have hsn_eq : sn' = sn := ext_eq hZFC fun x => (hsn' x).trans (hsn x).symm
      subst hsn_eq
      have hf_eq : f' = f := graphValue_unique hseq_func hnω hnf' hnf
      have hg_eq : g' = g := graphValue_unique hseq_func hsnω hsng' hsng
      subst hf_eq; subst hg_eq
      exact ext_eq hZFC fun γ => (hY' γ).trans (hY γ).symm
    -- Pick γ ∈ A
    have hAne : ∃ γ, E γ A := by
      by_contra hnone
      have hAe : A = e := ext_eq hZFC fun x => ⟨fun hx => (hnone ⟨x, hx⟩).elim, fun hx => (he x hx).elim⟩
      exact hD.2.1 e he (hAe ▸ hAD)
    obtain ⟨γ, hγA⟩ := hAne
    obtain ⟨hγκ, hγall⟩ := (hA γ).mp hγA
    have hdef_X' : DefRel E (fun w : Fin 4 → ℕ =>
        -- w 0 = y, w 1 = omega, w 2 = seq, w 3 = γ
        ∃ n f, E n (w 1) ∧ GraphValue E (w 2) n f ∧ GraphValue E f (w 3) (w 0)) :=
      def_ex (def_ex (def_and (def_mem E 1 3)
        (def_and (def_comp ![4, 1, 0] (def_graphValue E))
          (def_comp ![0, 5, 2] (def_graphValue E)))))
    obtain ⟨X, hX⟩ := sep_of_def hZFC hdef_X' ![omega, seq, γ] κ
    have hXne : ∃ y, E y X := by
      refine ⟨γ, (hX γ).mpr ⟨hγκ, e, idκ, heω, hseq0, (hidκ_gv γ γ hγκ hγκ).mpr rfl⟩⟩
    obtain ⟨m, hmX, hmmin⟩ := exists_least hZFC hXne
    obtain ⟨_, n, f, hnω, hnf, hfγm⟩ := (hX m).mp hmX
    obtain ⟨sn, hsn, hsnω⟩ := hom.2.1.2 n hnω
    obtain ⟨g, ⟨hgF, hsng⟩, _⟩ := hseq_func.2 sn hsnω
    have hfF : E f F := graphValue_mem_cod hseq_func hnf
    have hgf : LtD g f := hstep_lt f g hfF (hseq_step n sn f g hnω hsn hnf hsng)
    obtain ⟨Y, hYD, hY⟩ := hgf
    have hγY : E γ Y := hγall n Y hnω hYD ⟨sn, f, g, hsn, hnf, hsng, hY⟩
    obtain ⟨_, y', z', hgγy', hfγz', hy'z'⟩ := (hY γ).mp hγY
    have hz'm : z' = m := graphValue_unique ((hF_iff f).mp hfF).1 hγκ hfγz' hfγm
    subst hz'm
    have hy'κ : E y' κ := graphValue_mem_cod ((hF_iff g).mp hgF).1 hgγy'
    exact hmmin y' ((hX y').mpr ⟨hy'κ, sn, g, hsnω, hsng, hgγy'⟩) hy'z'
  obtain ⟨f₀, hf₀F, hf₀min⟩ := hex_min
  obtain ⟨hf₀_func, hf₀_unb⟩ := (hF_iff f₀).mp hf₀F
  -- 3. Define N = {Y ⊆ κ | {γ ∈ κ | f₀(γ) ∈ Y} ∈ D}
  obtain ⟨Pκ, hPκ⟩ := exists_powerset hZFC κ
  have hdef_N : DefRel E (fun w : Fin 4 → ℕ =>
      -- w 0 = Y, w 1 = D, w 2 = κ, w 3 = f₀
      ∃ A, E A (w 1) ∧ ∀ γ, E γ A ↔ E γ (w 2) ∧ ∃ y, GraphValue E (w 3) γ y ∧ E y (w 0)) :=
    def_ex (def_and (def_mem E 0 2) (def_all (def_iff (def_mem E 0 1)
      (def_and (def_mem E 0 4) (def_ex (def_and (def_comp ![6, 1, 0] (def_graphValue E)) (def_mem E 0 3)))))))
  obtain ⟨N, hN⟩ := sep_of_def hZFC hdef_N ![D, κ, f₀] Pκ
  have hN_iff : ∀ Y, E Y N ↔ IsSubset E Y κ ∧
      ∃ A, E A D ∧ ∀ γ, E γ A ↔ E γ κ ∧ ∃ y, GraphValue E f₀ γ y ∧ E y Y := fun Y =>
    (hN Y).trans (and_congr_left fun _ => hPκ Y)
  have hpreN : ∀ Y, ∃ A, ∀ γ, E γ A ↔ E γ κ ∧ ∃ y, GraphValue E f₀ γ y ∧ E y Y := by
    intro Y
    have hdef_γ : DefRel E (fun w : Fin 3 → ℕ => ∃ y, GraphValue E (w 1) (w 0) y ∧ E y (w 2)) :=
      def_ex (def_and (def_comp ![2, 1, 0] (def_graphValue E)) (def_mem E 0 3))
    exact sep_of_def hZFC hdef_γ ![f₀, Y] κ
  have hNU : IsCompleteUltrafilter E N κ κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hN_iff κ).mpr ⟨fun x hx => hx, κ, hD.1, fun γ => ⟨fun hγκ => ⟨hγκ, ?_⟩, And.left⟩⟩
      obtain ⟨y, ⟨hyκ, hgv⟩, _⟩ := hf₀_func.2 γ hγκ; exact ⟨y, hgv, hyκ⟩
    · intro e he heN
      obtain ⟨_, A, hAD, hA⟩ := (hN_iff e).mp heN
      have hAe : A = e := ext_eq hZFC fun γ =>
        ⟨fun hγA => by obtain ⟨_, y, _, hye⟩ := (hA γ).mp hγA; exact (he y hye).elim,
         fun hγe => (he γ hγe).elim⟩
      exact hD.2.1 e he (hAe ▸ hAD)
    · intro Y hYN; exact ((hN_iff Y).mp hYN).1
    · intro Y Z hYN hYZ hZκ
      obtain ⟨_, A, hAD, hA⟩ := (hN_iff Y).mp hYN
      obtain ⟨B, hB⟩ := hpreN Z
      have hAB : IsSubset E A B := fun γ hγA => by
        obtain ⟨hγκ, y, hgv, hyY⟩ := (hA γ).mp hγA
        exact (hB γ).mpr ⟨hγκ, y, hgv, hYZ y hyY⟩
      have hBκ : IsSubset E B κ := fun γ hγB => ((hB γ).mp hγB).1
      exact (hN_iff Z).mpr ⟨hZκ, B, hD.2.2.2.1 A B hAD hAB hBκ, hB⟩
    · intro Y hYκ
      obtain ⟨A, hA⟩ := hpreN Y
      have hAκ : IsSubset E A κ := fun γ hγ => ((hA γ).mp hγ).1
      rcases hD.2.2.2.2.1 A hAκ with hAD | ⟨B, hBD, hB⟩
      · exact Or.inl ((hN_iff Y).mpr ⟨hYκ, A, hAD, hA⟩)
      · right
        obtain ⟨Z, hZ⟩ := exists_subset_diff hZFC κ Y
        refine ⟨Z, (hN_iff Z).mpr ⟨fun β hβ => ((hZ β).mp hβ).1, B, hBD, fun γ => ?_⟩, hZ⟩
        rw [hB γ]
        refine and_congr_right fun hγκ => ?_
        obtain ⟨y, ⟨hyκ, hgv⟩, _⟩ := hf₀_func.2 γ hγκ
        constructor
        · intro hnotA
          exact ⟨y, hgv, (hZ y).mpr ⟨hyκ, fun hyY => hnotA ((hA γ).mpr ⟨hγκ, y, hgv, hyY⟩)⟩⟩
        · rintro ⟨y', hgv', hy'Z⟩ hγA
          obtain ⟨_, y'', hgv'', hy''Y⟩ := (hA γ).mp hγA
          have heq : y'' = y' := graphValue_unique hf₀_func hγκ hgv'' hgv'
          exact ((hZ y').mp hy'Z).2 (heq ▸ hy''Y)
    · intro G hGN ⟨b, hbκ, f, hf_func, hfbij⟩
      have hdef_pre : DefRel E (fun w : Fin 5 → ℕ =>
          -- w 0 = α, w 1 = A, w 2 = f, w 3 = κ, w 4 = f₀
          ∃ Y, GraphValue E (w 2) (w 0) Y ∧
            ∀ γ, E γ (w 1) ↔ E γ (w 3) ∧ ∃ y, GraphValue E (w 4) γ y ∧ E y Y) :=
        def_ex (def_and (def_comp ![3, 1, 0] (def_graphValue E))
          (def_all (def_iff (def_mem E 0 3) (def_and (def_mem E 0 5)
            (def_ex (def_and (def_comp ![7, 1, 0] (def_graphValue E)) (def_mem E 0 2)))))))
      obtain ⟨A, hAD, hA⟩ := inter_family_mem_U hZFC hirr hasym hκ hD hbκ hdef_pre ![f, κ, f₀] fun α hαb => by
        obtain ⟨Y, ⟨hYG, hgv⟩, _⟩ := hf_func.2 α hαb
        obtain ⟨_, B, hBD, hB⟩ := (hN_iff Y).mp (hGN Y hYG)
        refine ⟨B, ⟨hBD, Y, hgv, hB⟩, fun B' ⟨_, Y', hgv', hB'⟩ => ?_⟩
        have hYeq : Y' = Y := graphValue_unique hf_func hαb hgv' hgv
        subst hYeq
        exact ext_eq hZFC fun γ => (hB' γ).trans (hB γ).symm
      have hdef_int : DefRel E (fun w : Fin 2 → ℕ => ∀ Y, E Y (w 1) → E (w 0) Y) :=
        def_all (def_imp (def_mem E 0 2) (def_mem E 1 0))
      obtain ⟨I, hI⟩ := sep_of_def hZFC hdef_int ![G] κ
      refine ⟨I, (hN_iff I).mpr ⟨fun β hβ => ((hI β).mp hβ).1, A, hAD, fun γ => ?_⟩, hI⟩
      rw [hA γ]
      refine and_congr_right fun hγκ => ?_
      obtain ⟨y, ⟨hyκ, hgv0⟩, _⟩ := hf₀_func.2 γ hγκ
      constructor
      · intro hall
        refine ⟨y, hgv0, (hI y).mpr ⟨hyκ, fun Y hYG => ?_⟩⟩
        obtain ⟨α, ⟨hαb, hgv⟩, _⟩ := hfbij Y hYG
        obtain ⟨_, B, hBD, hB⟩ := (hN_iff Y).mp (hGN Y hYG)
        obtain ⟨_, y', hgv', hy'Y⟩ := (hB γ).mp (hall α B hαb hBD ⟨Y, hgv, hB⟩)
        have heq : y' = y := graphValue_unique hf₀_func hγκ hgv' hgv0
        rwa [← heq]
      · rintro ⟨y', hgv', hy'I⟩ α B hαb _ ⟨Y, hgv, hB⟩
        have hYG : E Y G := graphValue_mem_cod hf_func hgv
        exact (hB γ).mpr ⟨hγκ, y', hgv', ((hI y').mp hy'I).2 Y hYG⟩
  have hNunb : ∀ α, E α κ → ∃ Y, E Y N ∧ ∀ β, E β Y ↔ E β κ ∧ E α β := by
    intro α hακ
    have hdef_gt : DefRel E (fun w : Fin 2 → ℕ => E (w 1) (w 0)) := def_mem E 1 0
    obtain ⟨Y, hY⟩ := sep_of_def hZFC hdef_gt ![α] κ
    obtain ⟨A, hAD, hA⟩ := hf₀_unb α hακ
    refine ⟨Y, (hN_iff Y).mpr ⟨fun β hβ => ((hY β).mp hβ).1, A, hAD, fun γ => (hA γ).trans
      (and_congr_right fun hγκ => ?_)⟩, hY⟩
    refine exists_congr fun y => and_congr_right fun hgv => ?_
    exact ⟨fun hαy => (hY y).mpr ⟨graphValue_mem_cod hf₀_func hgv, hαy⟩, fun hyY => ((hY y).mp hyY).2⟩
  -- Binary intersection helper for any κ-complete ultrafilter
  have hbin_inter : ∀ {W : ℕ}, IsCompleteUltrafilter E W κ κ →
      ∀ A B, E A W → E B W → ∃ C, E C W ∧ ∀ x, E x C ↔ E x A ∧ E x B := by
    intro W hW A B hAW hBW
    obtain ⟨e, he, heω⟩ := hom.2.1.1
    obtain ⟨s0, hs0, hs0ω⟩ := hom.2.1.2 e heω
    obtain ⟨s1, hs1, hs1ω⟩ := hom.2.1.2 s0 hs0ω
    have hs1κ : E s1 κ := hκ.1.1 omega s1 hlt hs1ω
    have hne_es0 : s0 ≠ e := fun h => he e (h ▸ (hs0 e).mpr (Or.inr rfl))
    have hdef_p : DefRel E (fun w : Fin 5 → ℕ =>
        -- w 0 = k, w 1 = Z, w 2 = e, w 3 = A, w 4 = B
        (w 0 = w 2 ∧ w 1 = w 3) ∨ (w 0 ≠ w 2 ∧ w 1 = w 4)) :=
      def_or (def_and (def_eq E 0 2) (def_eq E 1 3)) (def_and (def_not (def_eq E 0 2)) (def_eq E 1 4))
    obtain ⟨C, hCW, hC⟩ := inter_family_mem_U hZFC hirr hasym hκ hW hs1κ hdef_p ![e, A, B] fun k hk => by
      by_cases hke : k = e
      · exact ⟨A, ⟨hAW, Or.inl ⟨hke, rfl⟩⟩, fun Z ⟨_, hZ⟩ => by
          rcases hZ with ⟨_, hZA⟩ | ⟨hne, _⟩; exact hZA; exact (hne hke).elim⟩
      · exact ⟨B, ⟨hBW, Or.inr ⟨hke, rfl⟩⟩, fun Z ⟨_, hZ⟩ => by
          rcases hZ with ⟨heq, _⟩ | ⟨_, hZB⟩; exact (hke heq).elim; exact hZB⟩
    refine ⟨C, hCW, fun x => (hC x).trans ?_⟩
    constructor
    · rintro ⟨_, hall⟩
      have he1 : E e s1 := (hs1 e).mpr (Or.inl ((hs0 e).mpr (Or.inr rfl)))
      have hs01 : E s0 s1 := (hs1 s0).mpr (Or.inr rfl)
      exact ⟨hall e A he1 hAW (Or.inl ⟨rfl, rfl⟩), hall s0 B hs01 hBW (Or.inr ⟨hne_es0, rfl⟩)⟩
    · rintro ⟨hxA, hxB⟩
      refine ⟨hW.2.2.1 A hAW x hxA, fun k Z _ _ hZ => ?_⟩
      rcases hZ with ⟨_, hZA⟩ | ⟨_, hZB⟩
      · exact (show Z = A from hZA) ▸ hxA
      · exact (show Z = B from hZB) ▸ hxB
  -- 4. Prove N is closed under diagonal intersections!
  refine ⟨N, hNU, hNunb, fun g hg => ?_⟩
  have hdef_Δ : DefRel E (fun w : Fin 2 → ℕ =>
      -- w 0 = β, w 1 = g
      ∀ α B, E α (w 0) → GraphValue E (w 1) α B → E (w 0) B) :=
    def_all (def_all (def_imp (def_mem E 1 2) (def_imp (def_comp ![3, 1, 0] (def_graphValue E))
      (def_mem E 2 0))))
  obtain ⟨Δ, hΔ⟩ := sep_of_def hZFC hdef_Δ ![g] κ
  have hΔκ : IsSubset E Δ κ := fun β hβ => ((hΔ β).mp hβ).1
  rcases hNU.2.2.2.2.1 Δ hΔκ with hΔN | ⟨C, hCN, hC⟩
  · exact ⟨Δ, hΔN, hΔ⟩
  · exfalso
    -- On C ∈ N, β ∈ C ↔ β ∈ κ ∧ ∃ α ∈ β, ∃ B, g(α) = B ∧ β ∉ B.
    -- Define regressive h : κ → κ by: for β ∈ C, h(β) = E-least α ∈ β with β ∉ g(α); else e.
    obtain ⟨e, he, heω⟩ := hom.2.1.1
    have heκ : E e κ := hκ.1.1 omega e hlt heω
    have hdef_h : DefRel E (fun w : Fin 5 → ℕ =>
        -- w 0 = β, w 1 = α, w 2 = C, w 3 = g, w 4 = e
        (E (w 0) (w 2) ∧ E (w 1) (w 0) ∧
          (∃ B, GraphValue E (w 3) (w 1) B ∧ ¬ E (w 0) B) ∧
          ∀ α', E α' (w 1) → ∀ B, GraphValue E (w 3) α' B → E (w 0) B) ∨
        (¬ E (w 0) (w 2) ∧ w 1 = w 4)) := by
      refine def_or (def_and (def_mem E 0 2) (def_and (def_mem E 1 0) (def_and ?_ ?_)))
        (def_and (def_not (def_mem E 0 2)) (def_eq E 1 4))
      · exact def_ex (def_and (def_comp ![4, 2, 0] (def_graphValue E)) (def_not (def_mem E 1 0)))
      · refine def_all (def_imp (def_mem E 0 2) (def_all (def_imp
          (def_comp ![5, 1, 0] (def_graphValue E)) (def_mem E 2 0))))
    obtain ⟨h, hh_func, hh_gv⟩ := exists_func_of_def hZFC hdef_h ![C, g, e] κ κ fun β hβκ => by
      by_cases hβC : E β C
      · have hnotΔ : ¬ E β Δ := ((hC β).mp hβC).2
        have hdef_badα : DefRel E (fun w : Fin 3 → ℕ =>
            ∃ B, GraphValue E (w 1) (w 0) B ∧ ¬ E (w 2) B) :=
          def_ex (def_and (def_comp ![2, 1, 0] (def_graphValue E)) (def_not (def_mem E 3 0)))
        obtain ⟨bad, hbad⟩ := sep_of_def hZFC hdef_badα ![g, β] β
        have hbadne : ∃ α, E α bad := by
          by_contra hnone
          apply hnotΔ
          exact (hΔ β).mpr ⟨hβκ, fun α B hαβ hgv => by
            by_contra hnot
            exact hnone ⟨α, (hbad α).mpr ⟨hαβ, B, hgv, hnot⟩⟩⟩
        obtain ⟨α, hαbad, hαmin⟩ := exists_least hZFC hbadne
        obtain ⟨hαβ, B, hgvB, hnotB⟩ := (hbad α).mp hαbad
        have hακ : E α κ := hκ.1.1 β α hβκ hαβ
        refine ⟨α, ⟨hακ, Or.inl ⟨hβC, hαβ, ⟨B, hgvB, hnotB⟩, fun α' hα'α B' hgv' => by
          by_contra hnot'
          exact hαmin α' ((hbad α').mpr ⟨hκ.1.2.1 β hβκ α α' hαβ hα'α, B', hgv', hnot'⟩) hα'α⟩⟩,
          fun α₂ ⟨hα2κ, h2⟩ => ?_⟩
        rcases h2 with ⟨_, hα2β, ⟨B2, hgv2, hnot2⟩, hmin2⟩ | ⟨hnotC, _⟩
        · rcases hκ.1.2.2 α₂ α hα2κ hακ with rfl | hlt2 | hgt2
          · rfl
          · exact (hαmin α₂ ((hbad α₂).mpr ⟨hα2β, B2, hgv2, hnot2⟩) hlt2).elim
          · exact (hnotB (hmin2 α hgt2 B hgvB)).elim
        · exact (hnotC hβC).elim
      · refine ⟨e, ⟨heκ, Or.inr ⟨hβC, rfl⟩⟩, fun α₂ ⟨_, h2⟩ => ?_⟩
        rcases h2 with ⟨hC', _⟩ | ⟨_, hαe⟩
        · exact (hβC hC').elim
        · exact hαe
    -- Form hf := h ∘ f₀ : κ → κ
    obtain ⟨hf, hhf_func, hhf_gv⟩ := exists_comp_func hZFC hf₀_func hh_func
    -- Show LtD hf f₀!
    have hlt_hf : LtD hf f₀ := by
      obtain ⟨_, A, hAD, hA⟩ := (hN_iff C).mp hCN
      have hdef_lt : DefRel E (fun w : Fin 3 → ℕ =>
          ∃ y z, GraphValue E (w 1) (w 0) y ∧ GraphValue E (w 2) (w 0) z ∧ E y z) :=
        def_ex (def_ex (def_and (def_comp ![3, 2, 1] (def_graphValue E))
          (def_and (def_comp ![4, 2, 0] (def_graphValue E)) (def_mem E 1 0))))
      obtain ⟨W, hW⟩ := sep_of_def hZFC hdef_lt ![hf, f₀] κ
      have hAW : IsSubset E A W := fun γ hγA => by
        obtain ⟨hγκ, β, hf0β, hβC⟩ := (hA γ).mp hγA
        have hβκ : E β κ := graphValue_mem_cod hf₀_func hf0β
        obtain ⟨α, ⟨hακ, hhα⟩, _⟩ := hh_func.2 β hβκ
        have hαβ : E α β := by
          rcases (hh_gv β α hβκ hακ).mp hhα with ⟨_, h, _⟩ | ⟨hnot, _⟩
          · exact h
          · exact (hnot hβC).elim
        exact (hW γ).mpr ⟨hγκ, α, β, (hhf_gv γ α hγκ hακ).mpr ⟨β, hβκ, hf0β, hhα⟩, hf0β, hαβ⟩
      exact ⟨W, hD.2.2.2.1 A W hAD hAW (fun γ hγ => ((hW γ).mp hγ).1), hW⟩
    -- By minimality of f₀ in F, hf ∉ F!
    have hhf_notF : ¬ E hf F := fun h => hf₀min hf h hlt_hf
    have hnot_unb : ∃ α, E α κ ∧ ¬ ∃ Y, E Y D ∧ ∀ γ, E γ Y ↔ E γ κ ∧ ∃ y, GraphValue E hf γ y ∧ E α y := by
      by_contra hall
      apply hhf_notF
      refine (hF_iff hf).mpr ⟨hhf_func, fun α hα => ?_⟩
      by_contra hno
      exact hall ⟨α, hα, hno⟩
    obtain ⟨α₀, hα0κ, hnoY⟩ := hnot_unb
    -- So {γ ∈ κ | hf(γ) ≤ α₀} ∈ D, i.e., {γ ∈ κ | hf(γ) ∈ succ(α₀)} ∈ D!
    obtain ⟨sα0, hsα0⟩ := exists_succ hZFC α₀
    have hsα0κ : E sα0 κ := card_succ_mem hZFC hirr hasym hκ hom hlt hα0κ hsα0
    have hdef_gt0 : DefRel E (fun w : Fin 3 → ℕ => ∃ y, GraphValue E (w 1) (w 0) y ∧ E (w 2) y) :=
      def_ex (def_and (def_comp ![2, 1, 0] (def_graphValue E)) (def_mem E 3 0))
    obtain ⟨Ygt, hYgt⟩ := sep_of_def hZFC hdef_gt0 ![hf, α₀] κ
    have hYgt_notD : ¬ E Ygt D := fun h => hnoY ⟨Ygt, h, hYgt⟩
    obtain ⟨B0, hB0D, hB0⟩ := (hD.2.2.2.2.1 Ygt (fun γ hγ => ((hYgt γ).mp hγ).1)).resolve_left hYgt_notD
    -- For every γ ∈ B0, hf(γ) ∈ sα0!
    have hB0_in_sα0 : ∀ γ y, E γ B0 → GraphValue E hf γ y → E y sα0 := by
      intro γ y hγB0 hgv
      obtain ⟨hγκ, hnotgt⟩ := (hB0 γ).mp hγB0
      have hyκ : E y κ := graphValue_mem_cod hhf_func hgv
      rcases hκ.1.2.2 y α₀ hyκ hα0κ with rfl | hlt | hgt
      · exact (hsα0 y).mpr (Or.inr rfl)
      · exact (hsα0 y).mpr (Or.inl hlt)
      · exact (hnotgt ((hYgt γ).mpr ⟨hγκ, y, hgv, hgt⟩)).elim
    -- By κ-completeness of D, ∃ α* ∈ sα0 with {γ ∈ κ | hf(γ) = α*} ∈ D!
    have hex_const : ∃ αs, E αs sα0 ∧ ∃ Z, E Z D ∧ ∀ γ, E γ Z ↔ E γ κ ∧ GraphValue E hf γ αs := by
      by_contra hnone
      have hdef_neq : DefRel E (fun w : Fin 4 → ℕ =>
          -- w 0 = α, w 1 = Z, w 2 = κ, w 3 = hf
          ∀ γ, E γ (w 1) ↔ E γ (w 2) ∧ ¬ GraphValue E (w 3) γ (w 0)) :=
        def_all (def_iff (def_mem E 0 2) (def_and (def_mem E 0 3)
          (def_not (def_comp ![4, 0, 1] (def_graphValue E)))))
      obtain ⟨J, hJD, hJ⟩ := inter_family_mem_U hZFC hirr hasym hκ hD hsα0κ hdef_neq ![κ, hf] fun α hαs => by
        have hdef_eqα : DefRel E (fun w : Fin 3 → ℕ => GraphValue E (w 1) (w 0) (w 2)) :=
          def_comp ![1, 0, 2] (def_graphValue E)
        obtain ⟨Zeq, hZeq⟩ := sep_of_def hZFC hdef_eqα ![hf, α] κ
        have hZnotD : ¬ E Zeq D := fun h => hnone ⟨α, hαs, Zeq, h, hZeq⟩
        obtain ⟨Zne, hZneD, hZne⟩ := (hD.2.2.2.2.1 Zeq (fun γ hγ => ((hZeq γ).mp hγ).1)).resolve_left hZnotD
        have hZne' : ∀ γ, E γ Zne ↔ E γ κ ∧ ¬ GraphValue E hf γ α := fun γ =>
          (hZne γ).trans (and_congr_right fun hγκ =>
            not_congr ((hZeq γ).trans (and_iff_right hγκ)))
        exact ⟨Zne, ⟨hZneD, hZne'⟩, fun Z' ⟨_, hZ'⟩ => ext_eq hZFC fun γ => (hZ' γ).trans (hZne' γ).symm⟩
      obtain ⟨K, hKD, hK⟩ := hbin_inter hD B0 J hB0D hJD
      have hKne : ∃ γ, E γ K := by
        by_contra hnoK
        have hKe : K = e := ext_eq hZFC fun x => ⟨fun hx => (hnoK ⟨x, hx⟩).elim, fun hx => (he x hx).elim⟩
        exact hD.2.1 e he (hKe ▸ hKD)
      obtain ⟨γ, hγK⟩ := hKne
      obtain ⟨hγB0, hγJ⟩ := (hK γ).mp hγK
      obtain ⟨hγκ, hγall⟩ := (hJ γ).mp hγJ
      obtain ⟨y, ⟨_, hgv⟩, _⟩ := hhf_func.2 γ hγκ
      have hys : E y sα0 := hB0_in_sα0 γ y hγB0 hgv
      have hdef_eqy : DefRel E (fun w : Fin 3 → ℕ => GraphValue E (w 1) (w 0) (w 2)) :=
        def_comp ![1, 0, 2] (def_graphValue E)
      obtain ⟨Zeq, hZeq⟩ := sep_of_def hZFC hdef_eqy ![hf, y] κ
      have hZnotD : ¬ E Zeq D := fun h => hnone ⟨y, hys, Zeq, h, hZeq⟩
      obtain ⟨Zne, hZneD, hZne⟩ := (hD.2.2.2.2.1 Zeq (fun γ' hγ' => ((hZeq γ').mp hγ').1)).resolve_left hZnotD
      have hZne' : ∀ γ', E γ' Zne ↔ E γ' κ ∧ ¬ GraphValue E hf γ' y := fun γ' =>
        (hZne γ').trans (and_congr_right fun hγ'κ => not_congr ((hZeq γ').trans (and_iff_right hγ'κ)))
      exact ((hZne' γ).mp (hγall y Zne hys hZneD hZne')).2 hgv
    obtain ⟨αs, hαs_mem, Z, hZD, hZ⟩ := hex_const
    have hαsκ : E αs κ := hκ.1.1 sα0 αs hsα0κ hαs_mem
    -- Z_N = {β ∈ κ | h(β) = αs} ∈ N!
    have hdef_ZN : DefRel E (fun w : Fin 3 → ℕ => GraphValue E (w 1) (w 0) (w 2)) :=
      def_comp ![1, 0, 2] (def_graphValue E)
    obtain ⟨ZN, hZN⟩ := sep_of_def hZFC hdef_ZN ![h, αs] κ
    have hZN_N : E ZN N := by
      refine (hN_iff ZN).mpr ⟨fun β hβ => ((hZN β).mp hβ).1, Z, hZD, fun γ => (hZ γ).trans
        (and_congr_right fun hγκ => ?_)⟩
      constructor
      · intro hgv
        obtain ⟨β, hβκ, hf0β, hhβ⟩ := (hhf_gv γ αs hγκ hαsκ).mp hgv
        exact ⟨β, hf0β, (hZN β).mpr ⟨hβκ, hhβ⟩⟩
      · rintro ⟨β, hf0β, hβZN⟩
        obtain ⟨hβκ, hhβ⟩ := (hZN β).mp hβZN
        exact (hhf_gv γ αs hγκ hαsκ).mpr ⟨β, hβκ, hf0β, hhβ⟩
    obtain ⟨Gα, ⟨hGαN, hgα⟩, _⟩ := hg.2 αs hαsκ
    obtain ⟨M1, hM1N, hM1⟩ := hbin_inter hNU ZN C hZN_N hCN
    obtain ⟨M2, hM2N, hM2⟩ := hbin_inter hNU M1 Gα hM1N hGαN
    have hM2ne : ∃ β, E β M2 := by
      by_contra hnoM
      have hMe : M2 = e := ext_eq hZFC fun x => ⟨fun hx => (hnoM ⟨x, hx⟩).elim, fun hx => (he x hx).elim⟩
      exact hNU.2.1 e he (hMe ▸ hM2N)
    obtain ⟨β, hβM2⟩ := hM2ne
    obtain ⟨hβM1, hβGα⟩ := (hM2 β).mp hβM2
    obtain ⟨hβZN, hβC⟩ := (hM1 β).mp hβM1
    obtain ⟨hβκ, hhβ⟩ := (hZN β).mp hβZN
    rcases (hh_gv β αs hβκ hαsκ).mp hhβ with ⟨_, _, ⟨B, hgvB, hnotB⟩, _⟩ | ⟨hnotC, _⟩
    · have hBeq : B = Gα := graphValue_unique hg hαsκ hgvB hgα
      exact hnotB (hBeq ▸ hβGα)
    · exact hnotC hβC

/-! ### 6. Lift `N` on `κ` to a normal fine `κ`-complete ultrafilter `U'` on `S = P_κ(κ)` -/

private lemma main_proof : OMA.R_wp_consistency_R1.H2 := by
  intro E κ omega hZFC _ hκ hom hlt _ hirr hasym _ hfam hno_norm
  exfalso
  obtain ⟨S, U, hS, hU, hFine⟩ := hfam κ hκ (Or.inl rfl)
  obtain ⟨D, hD, hDunb⟩ := exists_pushforward_D hZFC hirr hasym hκ hom hlt hS hU hFine
  obtain ⟨N, hN, hNunb, hNdiag⟩ := exists_normal_on_kappa hZFC hirr hasym hκ hom hlt hD hDunb
  -- κ ⊆ S
  have hκS : IsSubset E κ S := fun α hακ =>
    (hS α).mpr ⟨fun x hx => hκ.1.1 α x hακ hx, α, hακ, exists_id_bijection hZFC α⟩
  -- Define U' = {A ∈ P(S) | A ∩ κ ∈ N}
  obtain ⟨PS, hPS⟩ := exists_powerset hZFC S
  have hdef_U' : DefRel E (fun w : Fin 3 → ℕ =>
      -- w 0 = A, w 1 = N, w 2 = κ
      ∃ Y, E Y (w 1) ∧ ∀ β, E β Y ↔ E β (w 2) ∧ E β (w 0)) :=
    def_ex (def_and (def_mem E 0 2) (def_all (def_iff (def_mem E 0 1)
      (def_and (def_mem E 0 4) (def_mem E 0 2)))))
  obtain ⟨U', hU'⟩ := sep_of_def hZFC hdef_U' ![N, κ] PS
  have hU'_iff : ∀ A, E A U' ↔ IsSubset E A S ∧
      ∃ Y, E Y N ∧ ∀ β, E β Y ↔ E β κ ∧ E β A := fun A =>
    (hU' A).trans (and_congr_left fun _ => hPS A)
  have hU'_cu : IsCompleteUltrafilter E U' S κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hU'_iff S).mpr ⟨fun x hx => hx, κ, hN.1, fun β => ⟨fun h => ⟨h, hκS β h⟩, And.left⟩⟩
    · intro e he heU'
      obtain ⟨_, Y, hYN, hY⟩ := (hU'_iff e).mp heU'
      have hYe : Y = e := ext_eq hZFC fun β =>
        ⟨fun h => (he β ((hY β).mp h).2).elim, fun h => (he β h).elim⟩
      exact hN.2.1 e he (hYe ▸ hYN)
    · intro A hAU'; exact ((hU'_iff A).mp hAU').1
    · intro A B hAU' hAB hBS
      obtain ⟨_, Y, hYN, hY⟩ := (hU'_iff A).mp hAU'
      obtain ⟨Z, hZ⟩ := exists_inter hZFC κ B
      have hYZ : IsSubset E Y Z := fun β hβ => by
        obtain ⟨hβκ, hβA⟩ := (hY β).mp hβ; exact (hZ β).mpr ⟨hβκ, hAB β hβA⟩
      have hZκ : IsSubset E Z κ := fun β hβ => ((hZ β).mp hβ).1
      exact (hU'_iff B).mpr ⟨hBS, Z, hN.2.2.2.1 Y Z hYN hYZ hZκ, hZ⟩
    · intro A hAS
      obtain ⟨Y, hY⟩ := exists_inter hZFC κ A
      have hYκ : IsSubset E Y κ := fun β hβ => ((hY β).mp hβ).1
      rcases hN.2.2.2.2.1 Y hYκ with hYN | ⟨Z, hZN, hZ⟩
      · exact Or.inl ((hU'_iff A).mpr ⟨hAS, Y, hYN, hY⟩)
      · right
        obtain ⟨B, hB⟩ := exists_subset_diff hZFC S A
        refine ⟨B, (hU'_iff B).mpr ⟨fun x hx => ((hB x).mp hx).1, Z, hZN, fun β => ?_⟩, hB⟩
        rw [hZ β]
        refine and_congr_right fun hβκ => ?_
        rw [hB β, hY β]
        simp [hβκ, hκS β hβκ]
    · intro F hFU' ⟨b, hbκ, f, hf_func, hfbij⟩
      have hdef_cap : DefRel E (fun w : Fin 4 → ℕ =>
          -- w 0 = γ, w 1 = Y, w 2 = f, w 3 = κ
          ∃ A, GraphValue E (w 2) (w 0) A ∧ ∀ β, E β (w 1) ↔ E β (w 3) ∧ E β A) :=
        def_ex (def_and (def_comp ![3, 1, 0] (def_graphValue E))
          (def_all (def_iff (def_mem E 0 3) (def_and (def_mem E 0 5) (def_mem E 0 1)))))
      obtain ⟨Y, hYN, hY⟩ := inter_family_mem_U hZFC hirr hasym hκ hN hbκ hdef_cap ![f, κ] fun γ hγb => by
        obtain ⟨A, ⟨hAF, hgv⟩, _⟩ := hf_func.2 γ hγb
        obtain ⟨_, Z, hZN, hZ⟩ := (hU'_iff A).mp (hFU' A hAF)
        refine ⟨Z, ⟨hZN, A, hgv, hZ⟩, fun Z' ⟨_, A', hgv', hZ'⟩ => ?_⟩
        have hAeq : A' = A := graphValue_unique hf_func hγb hgv' hgv
        subst hAeq
        exact ext_eq hZFC fun β => (hZ' β).trans (hZ β).symm
      have hdef_int : DefRel E (fun w : Fin 2 → ℕ => ∀ A, E A (w 1) → E (w 0) A) :=
        def_all (def_imp (def_mem E 0 2) (def_mem E 1 0))
      obtain ⟨I, hI⟩ := sep_of_def hZFC hdef_int ![F] S
      refine ⟨I, (hU'_iff I).mpr ⟨fun x hx => ((hI x).mp hx).1, Y, hYN, fun β => ?_⟩, hI⟩
      rw [hY β]
      refine and_congr_right fun hβκ => ?_
      rw [hI β]
      constructor
      · intro hall
        refine ⟨hκS β hβκ, fun A hAF => ?_⟩
        obtain ⟨γ, ⟨hγb, hgv⟩, _⟩ := hfbij A hAF
        obtain ⟨_, Z, hZN, hZ⟩ := (hU'_iff A).mp (hFU' A hAF)
        exact ((hZ β).mp (hall γ Z hγb hZN ⟨A, hgv, hZ⟩)).2
      · rintro ⟨_, hall⟩ γ Z hγb _ ⟨A, hgv, hZ⟩
        exact (hZ β).mpr ⟨hβκ, hall A (graphValue_mem_cod hf_func hgv)⟩
  have hU'_fine : IsFine E U' S κ := by
    intro a haκ
    have hdef_cone : DefRel E (fun w : Fin 2 → ℕ => E (w 1) (w 0)) := def_mem E 1 0
    obtain ⟨A, hA⟩ := sep_of_def hZFC hdef_cone ![a] S
    obtain ⟨Y, hYN, hY⟩ := hNunb a haκ
    refine ⟨A, (hU'_iff A).mpr ⟨fun x hx => ((hA x).mp hx).1, Y, hYN, fun β => ?_⟩, hA⟩
    rw [hY β, hA β]
    exact and_congr_right fun hβκ => ⟨fun h => ⟨hκS β hβκ, h⟩, And.right⟩
  have hU'_norm : IsNormal E U' S κ := by
    intro f hf
    -- Build g : κ → N with g(a) = f(a) ∩ κ
    have hdef_g : DefRel E (fun w : Fin 4 → ℕ =>
        -- w 0 = a, w 1 = Y, w 2 = f, w 3 = κ
        ∃ B, GraphValue E (w 2) (w 0) B ∧ ∀ β, E β (w 1) ↔ E β (w 3) ∧ E β B) :=
      def_ex (def_and (def_comp ![3, 1, 0] (def_graphValue E))
        (def_all (def_iff (def_mem E 0 3) (def_and (def_mem E 0 5) (def_mem E 0 1)))))
    obtain ⟨g, hg_func, hg_gv⟩ := exists_func_of_def hZFC hdef_g ![f, κ] κ N fun a haκ => by
      obtain ⟨B, ⟨hBU', hgv⟩, _⟩ := hf.2 a haκ
      obtain ⟨_, Y, hYN, hY⟩ := (hU'_iff B).mp hBU'
      refine ⟨Y, ⟨hYN, B, hgv, hY⟩, fun Y' ⟨_, B', hgv', hY'⟩ => ?_⟩
      have hBeq : B' = B := graphValue_unique hf haκ hgv' hgv
      subst hBeq
      exact ext_eq hZFC fun β => (hY' β).trans (hY β).symm
    obtain ⟨Δ, hΔN, hΔ⟩ := hNdiag g hg_func
    have hdef_diag : DefRel E (fun w : Fin 2 → ℕ =>
        ∀ a B, E a (w 0) → GraphValue E (w 1) a B → E (w 0) B) :=
      def_all (def_all (def_imp (def_mem E 1 2)
        (def_imp (def_comp ![3, 1, 0] (def_graphValue E)) (def_mem E 2 0))))
    obtain ⟨A, hA⟩ := sep_of_def hZFC hdef_diag ![f] S
    obtain ⟨I, hI⟩ := exists_inter hZFC κ A
    have hΔI : IsSubset E Δ I := fun β hβΔ => by
      obtain ⟨hβκ, hall⟩ := (hΔ β).mp hβΔ
      refine (hI β).mpr ⟨hβκ, (hA β).mpr ⟨hκS β hβκ, fun a B haβ hgv => ?_⟩⟩
      have haκ : E a κ := hκ.1.1 β a hβκ haβ
      have hBU' : E B U' := graphValue_mem_cod hf hgv
      obtain ⟨_, Y, hYN, hY⟩ := (hU'_iff B).mp hBU'
      have hga : GraphValue E g a Y := (hg_gv a Y haκ hYN).mpr ⟨B, hgv, hY⟩
      exact ((hY β).mp (hall a Y haβ hga)).2
    have hIκ : IsSubset E I κ := fun β hβ => ((hI β).mp hβ).1
    exact ⟨A, (hU'_iff A).mpr ⟨fun x hx => ((hA x).mp hx).1, I, hN.2.2.2.1 Δ I hΔN hΔI hIκ, hI⟩, hA⟩
  exact hno_norm ⟨S, U', hS, hU'_cu, hU'_fine, hU'_norm⟩

end OMA.P_wp_consistency_R1_H2

theorem OMA.solution : OMA.R_wp_consistency_R1.H2 := OMA.P_wp_consistency_R1_H2.main_proof


