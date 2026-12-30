import OMAStatements.S_mo_140045_c2
import Mathlib

open OMA.S_mo_140045_c2 List

namespace OMA.P_mo_140045_c2

lemma self_mem_parts (t : T) : t ∈ parts t := by
  cases t <;> simp [parts]

lemma parts_trans {t y : T} (h : y ∈ parts t) : parts y ⊆ parts t := by
  induction t with
  | base i => simp [parts] at h; subst h; exact le_rfl
  | fn a b iha ihb =>
    simp only [parts, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · subst h; exact le_rfl
    · exact (iha h).trans (by intro z hz; simp [parts, hz])
    · exact (ihb h).trans (by intro z hz; simp [parts, hz])

lemma nil_mem_choices (x : T) : ([], x) ∈ choices x := by
  cases x <;> simp [choices]

lemma choices_snoc {x a b : T} {args : List T} (h : (args, T.fn a b) ∈ choices x) :
    (args ++ [a], b) ∈ choices x := by
  induction x generalizing args with
  | base i => simp [choices] at h
  | fn c d _ ihd =>
    simp only [choices, List.mem_cons, List.mem_map] at h
    rcases h with h | ⟨p, hp, hpe⟩
    · simp only [Prod.mk.injEq, T.fn.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [choices, List.mem_cons, List.mem_map]
      exact Or.inr ⟨([], b), nil_mem_choices b, by simp⟩
    · obtain ⟨p1, p2⟩ := p
      simp only at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      simp only [choices, List.mem_cons, List.mem_map]
      exact Or.inr ⟨_, ihd hp, by simp⟩

lemma choices_parts {x r : T} {args : List T} (h : (args, r) ∈ choices x) :
    r ∈ parts x ∧ ∀ a ∈ args, a ∈ parts x := by
  induction x generalizing args with
  | base i => simp [choices] at h; obtain ⟨rfl, rfl⟩ := h; simp [parts]
  | fn c d _ ihd =>
    simp only [choices, List.mem_cons, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨p1, p2⟩, hp, hpe⟩
    · simp [parts]
    · simp only at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      obtain ⟨h1, h2⟩ := ihd hp
      refine ⟨by simp [parts, h1], ?_⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [parts, self_mem_parts]
      · simp [parts, h2 a ha]

lemma choices_sound {x r : T} {args : List T} (h : (args, r) ∈ choices x) {g : List T}
    (hx : Derives g x) (ha : ∀ a ∈ args, Derives g a) : Derives g r := by
  induction x generalizing args with
  | base i => simp [choices] at h; obtain ⟨rfl, rfl⟩ := h; exact hx
  | fn c d _ ihd =>
    simp only [choices, List.mem_cons, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨p1, p2⟩, hp, hpe⟩
    · exact hx
    · simp only at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact ihd hp (Derives.app hx (ha c (by simp))) (fun a h => ha a (by simp [h]))

lemma search_succ (k : Nat) (g : List T) (t : T) :
    search (k+1) g t = true ↔
      (∃ a b, t = T.fn a b ∧ search k (a :: g) b = true) ∨
      ∃ x ∈ g, ∃ args, (args, t) ∈ choices x ∧ ∀ a ∈ args, search k g a = true := by
  cases t <;> simp [search, List.any_eq_true, List.all_eq_true]

lemma search_sound : ∀ k g t, search k g t = true → Derives g t := by
  intro k
  induction k with
  | zero => intro g t h; simp [search] at h
  | succ k ih =>
    intro g t h
    rcases (search_succ k g t).1 h with ⟨a, b, rfl, hs⟩ | ⟨x, hx, args, hc, ha⟩
    · exact Derives.lam (ih _ _ hs)
    · exact choices_sound hc (Derives.var hx) (fun a h => ih _ _ (ha a h))

lemma search_congr : ∀ k (g g' : List T) t, (∀ x, x ∈ g ↔ x ∈ g') →
    search k g t = search k g' t := by
  intro k
  induction k with
  | zero => intros; simp [search]
  | succ k ih =>
    intro g g' t h
    rw [Bool.eq_iff_iff, search_succ, search_succ]
    have h2 : ∀ a, ∀ x, x ∈ a :: g ↔ x ∈ a :: g' := by intro a x; simp [h]
    constructor
    · rintro (⟨a, b, rfl, hs⟩ | ⟨x, hx, args, hc, ha⟩)
      · exact Or.inl ⟨a, b, rfl, by rwa [← ih _ _ _ (h2 a)]⟩
      · exact Or.inr ⟨x, (h x).1 hx, args, hc, fun a h' => by rw [← ih _ _ _ h]; exact ha a h'⟩
    · rintro (⟨a, b, rfl, hs⟩ | ⟨x, hx, args, hc, ha⟩)
      · exact Or.inl ⟨a, b, rfl, by rwa [ih _ _ _ (h2 a)]⟩
      · exact Or.inr ⟨x, (h x).2 hx, args, hc, fun a h' => by rw [ih _ _ _ h]; exact ha a h'⟩

lemma search_mono : ∀ k g t, search k g t = true → search (k+1) g t = true := by
  intro k
  induction k with
  | zero => intro g t h; simp [search] at h
  | succ k ih =>
    intro g t h
    rw [search_succ] at h ⊢
    rcases h with ⟨a, b, rfl, hs⟩ | ⟨x, hx, args, hc, ha⟩
    · exact Or.inl ⟨a, b, rfl, ih _ _ hs⟩
    · exact Or.inr ⟨x, hx, args, hc, fun a h' => ih _ _ (ha a h')⟩

lemma search_mono_le {k k' : Nat} (hk : k ≤ k') {g t} (h : search k g t = true) :
    search k' g t = true := by
  induction hk with
  | refl => exact h
  | step _ ih => exact search_mono _ _ _ ih

/-- Goal-directed (normal) derivations. -/
inductive N : List T → T → Prop where
  | lam {g a b} : N (a :: g) b → N g (.fn a b)
  | use {g t} (x : T) (args : List T) : x ∈ g → (args, t) ∈ choices x →
      (∀ a ∈ args, N g a) → N g t

lemma N.mono {g t} (h : N g t) : ∀ {g'}, g ⊆ g' → N g' t := by
  induction h with
  | lam _ ih => intro g' hs; exact N.lam (ih (List.cons_subset_cons _ hs))
  | use x args hx hc _ ih => intro g' hs; exact N.use x args (hs hx) hc (fun a h => ih a h hs)

def Ne (g : List T) (t : T) : Prop :=
  ∃ x ∈ g, ∃ args, (args, t) ∈ choices x ∧ ∀ a ∈ args, N g a

def R : List T → T → Prop
  | g, .base i => N g (.base i)
  | g, .fn a b => ∀ g', g ⊆ g' → R g' a → R g' b

lemma R.mono : ∀ t {g g'}, g ⊆ g' → R g t → R g' t
  | .base _, _, _, hs, h => N.mono h hs
  | .fn _ _, _, _, hs, h => fun g'' hs' => h g'' (List.Subset.trans hs hs')

lemma Ne.mono {g g' t} (h : Ne g t) (hs : g ⊆ g') : Ne g' t := by
  obtain ⟨x, hx, args, hc, ha⟩ := h
  exact ⟨x, hs hx, args, hc, fun a h => N.mono (ha a h) hs⟩

lemma Ne.toN {g t} (h : Ne g t) : N g t := by
  obtain ⟨x, hx, args, hc, ha⟩ := h
  exact N.use x args hx hc ha

lemma Ne.var {g x} (hx : x ∈ g) : Ne g x := ⟨x, hx, [], nil_mem_choices x, by simp⟩

lemma reflect_reify : ∀ t, (∀ g, Ne g t → R g t) ∧ (∀ g, R g t → N g t)
  | .base i => ⟨fun _ h => h.toN, fun _ h => h⟩
  | .fn a b => by
    obtain ⟨ra1, ra2⟩ := reflect_reify a
    obtain ⟨rb1, rb2⟩ := reflect_reify b
    refine ⟨fun g h g' hs ha => rb1 g' ?_, fun g h => N.lam (rb2 _ ?_)⟩
    · obtain ⟨x, hx, args, hc, hargs⟩ := h.mono hs
      refine ⟨x, hx, args ++ [a], choices_snoc hc, ?_⟩
      intro c hc'
      simp only [List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · exact hargs c hc'
      · exact ra2 g' ha
    · exact h (a :: g) (List.subset_cons_self _ _) (ra1 _ (Ne.var (by simp)))

lemma fundamental {g t} (h : Derives g t) : ∀ g', (∀ x ∈ g, R g' x) → R g' t := by
  induction h with
  | var hx => intro g' env; exact env _ hx
  | app _ _ ih1 ih2 => intro g' env; exact ih1 g' env g' (List.Subset.refl _) (ih2 g' env)
  | lam _ ih =>
    intro g' env g'' hs ha
    refine ih g'' ?_
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact R.mono _ hs (env x hx)

lemma derives_N {g t} (h : Derives g t) : N g t :=
  (reflect_reify t).2 g (fundamental h g (fun x hx => (reflect_reify x).1 g (Ne.var hx)))

lemma mem_universeOf (g : List T) (t y : T) :
    y ∈ universeOf g t ↔ y ∈ parts t ∨ ∃ x ∈ g, y ∈ parts x := by
  induction g with
  | nil => simp [universeOf]
  | cons x g ih =>
    have e : universeOf (x :: g) t = parts x ∪ universeOf g t := rfl
    rw [e, Finset.mem_union, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

lemma universeOf_closed (g : List T) (t : T) :
    ∀ s ∈ universeOf g t, parts s ⊆ universeOf g t := by
  intro s hs z hz
  rw [mem_universeOf] at hs ⊢
  rcases hs with hs | ⟨x, hx, hs⟩
  · exact Or.inl (parts_trans hs hz)
  · exact Or.inr ⟨x, hx, parts_trans hs hz⟩

lemma stab (Y : Nat → Finset T) (U : Finset T) (hYU : ∀ j, Y j ⊆ U)
    (hYm : ∀ j, Y j ⊆ Y (j+1)) : ∃ j ≤ U.card, Y (j+1) ⊆ Y j := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have key : ∀ j, j ≤ U.card + 1 → j ≤ (Y j).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hss : Y j ⊂ Y (j+1) :=
        Finset.ssubset_iff_subset_ne.2 ⟨hYm j, fun h => hne j (by omega) (fun x hx => h ▸ hx)⟩
      have := Finset.card_lt_card hss
      omega
  have h1 := key (U.card+1) le_rfl
  have h2 := Finset.card_le_card (hYU (U.card+1))
  omega

lemma inner (U : Finset T) (hU : ∀ s ∈ U, parts s ⊆ U) (g0 : List T)
    (hg0 : ∀ x ∈ g0, x ∈ U) (D : Nat)
    (H : ∀ a b, a ∉ g0 → T.fn a b ∈ U → N (a :: g0) b → search D (a :: g0) b = true) :
    ∀ t ∈ U, N g0 t → search (U.card + D) g0 t = true := by
  classical
  let Y : Nat → Finset T := fun j => U.filter (fun t => search (j + D) g0 t = true)
  have hYU : ∀ j, Y j ⊆ U := fun j => Finset.filter_subset _ _
  have hYm : ∀ j, Y j ⊆ Y (j+1) := by
    intro j t ht
    simp only [Y, Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    rw [show j + 1 + D = j + D + 1 by omega]
    exact search_mono _ _ _ ht.2
  obtain ⟨j, hj, hstab⟩ := stab Y U hYU hYm
  have key : ∀ g t, N g t → (∀ x, x ∈ g ↔ x ∈ g0) → t ∈ U → t ∈ Y j := by
    intro g t hN
    induction hN with
    | @lam g a b hN ih =>
      intro hg ht
      have hab := hU _ ht
      have hbU : b ∈ U := hab (by simp [parts, self_mem_parts])
      apply hstab
      simp only [Y, Finset.mem_filter]
      refine ⟨ht, ?_⟩
      rw [show j + 1 + D = (j + D) + 1 by omega, search_succ]
      left
      refine ⟨a, b, rfl, ?_⟩
      by_cases ha : a ∈ g0
      · have hg' : ∀ x, x ∈ a :: g ↔ x ∈ g0 := by
          intro x
          simp only [List.mem_cons, hg]
          constructor
          · rintro (rfl | h)
            · exact ha
            · exact h
          · exact Or.inr
        have := ih hg' hbU
        simp only [Y, Finset.mem_filter] at this
        rw [search_congr _ _ g0 _ (by
          intro x
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact ha
            · exact h
          · exact Or.inr)]
        exact this.2
      · have hN' : N (a :: g0) b := hN.mono (by
          intro x hx
          simp only [List.mem_cons] at hx ⊢
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr ((hg x).1 h))
        exact search_mono_le (by omega) (H a b ha ht hN')
    | @use g t x args hx hc hargs ih =>
      intro hg ht
      obtain ⟨_, hpa⟩ := choices_parts hc
      have hx0 : x ∈ g0 := (hg x).1 hx
      have hxU := hU _ (hg0 x hx0)
      apply hstab
      simp only [Y, Finset.mem_filter]
      refine ⟨ht, ?_⟩
      rw [show j + 1 + D = (j + D) + 1 by omega, search_succ]
      right
      refine ⟨x, hx0, args, hc, fun a ha => ?_⟩
      have := ih a ha hg (hxU (hpa a ha))
      simp only [Y, Finset.mem_filter] at this
      exact this.2
  intro t ht hN
  have := key g0 t hN (fun _ => Iff.rfl) ht
  simp only [Y, Finset.mem_filter] at this
  exact search_mono_le (by omega) this.2

lemma depth (U : Finset T) (hU : ∀ s ∈ U, parts s ⊆ U) : ∀ c (g : List T),
    (∀ x ∈ g, x ∈ U) → U.card ≤ g.toFinset.card + c →
    ∀ t ∈ U, N g t → search ((c+1) * U.card) g t = true := by
  classical
  intro c
  induction c with
  | zero =>
    intro g hg hc t ht hN
    have := inner U hU g hg 0 (by
      intro a b ha hab _
      exfalso
      have haU : a ∈ U := hU _ hab (by simp [parts, self_mem_parts])
      have hsub : g.toFinset ⊆ U := by
        intro x hx
        exact hg x (List.mem_toFinset.1 hx)
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [← heq] at haU
      exact ha (List.mem_toFinset.1 haU)) t ht hN
    simpa using this
  | succ c ih =>
    intro g hg hc t ht hN
    have := inner U hU g hg ((c+1) * U.card) (by
      intro a b ha hab hN'
      have hb : b ∈ U := hU _ hab (by simp [parts, self_mem_parts])
      have haU : a ∈ U := hU _ hab (by simp [parts, self_mem_parts])
      refine ih (a :: g) ?_ ?_ b hb hN'
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact haU
        · exact hg x hx
      · rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha)]
        omega) t ht hN
    rw [show (c + 1 + 1) * U.card = U.card + (c+1) * U.card by ring]
    exact this

theorem solve_iff (g : List T) (t : T) : solve g t = true ↔ Derives g t := by
  constructor
  · exact search_sound _ _ _
  · intro h
    have hN := derives_N h
    have := depth (universeOf g t) (universeOf_closed g t) (universeOf g t).card g
      (fun x hx => (mem_universeOf g t x).2 (Or.inr ⟨x, hx, self_mem_parts x⟩)) (by omega) t
      ((mem_universeOf g t t).2 (Or.inl (self_mem_parts t))) hN
    show search ((universeOf g t).card * ((universeOf g t).card + 1)) g t = true
    rw [Nat.mul_comm]
    exact this

/-- Truth with every atom false. -/
def val : T → Prop
  | .base _ => False
  | .fn a b => val a → val b

lemma derives_val {g t} (h : Derives g t) : (∀ x ∈ g, val x) → val t := by
  induction h with
  | var hx => intro env; exact env _ hx
  | app _ _ ih1 ih2 => intro env; exact ih1 env (ih2 env)
  | lam _ ih =>
    intro env ha
    exact ih (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact env x hx)

theorem loop_example :
    (let a := T.base 0
     let g := [T.fn a a]
     Step g a [(g,a)] ∧ ¬ Derives g a) := by
  intro a g
  refine ⟨Or.inl ⟨T.fn a a, by simp [g], [a], by simp [choices, a], by simp [g]⟩, ?_⟩
  intro h
  exact derives_val h (by simp [g, val, a])

end OMA.P_mo_140045_c2

theorem OMA.solution : type_of% @OMA.S_mo_140045_c2.main :=
  ⟨OMA.P_mo_140045_c2.solve_iff, OMA.P_mo_140045_c2.loop_example⟩
