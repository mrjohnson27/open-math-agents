import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

open Finset
open scoped Classical

namespace E19H4R1H3

abbrev Pt := Fin 12
abbrev Blk := Finset Pt
abbrev Spc := Finset Blk

/-! ## Section 1: Basic `Fin 7` Absorption Definitions and Helpers -/

private def td (K : Spc) (v : Pt) : ℕ := (K.filter fun a => v ∈ a).card
private def pd (L2 : Spc) (v : Pt) : ℕ := (L2.filter fun e => v ∈ e).card
private def ac (L2 : Spc) (f : ↑L2 → Option (Fin 7)) (v : Pt) : ℕ :=
  (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card
private def absCount (L2 : Spc) (f : ↑L2 → Option (Fin 7)) : ℕ :=
  (univ.filter fun e : ↑L2 => (f e).isSome).card

private def ValidC3 (K : Spc) (c3 : ↑K → Fin 7) : Prop :=
  ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

private def ValidF (K L2 : Spc) (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)) : Prop :=
  (∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 7, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
  (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)

private def tCols (K : Spc) (c3 : ↑K → Fin 7) (v : Pt) : Finset (Fin 7) :=
  (univ.filter fun A : ↑K => v ∈ A.1).image c3

private def pCols (L2 : Spc) (f : ↑L2 → Option (Fin 7)) (v : Pt) : Finset (Fin 7) :=
  univ.filter fun c : Fin 7 => ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c

private def usedCols (K L2 : Spc) (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)) (v : Pt) : Finset (Fin 7) :=
  tCols K c3 v ∪ pCols L2 f v

private lemma mem_tCols_iff {K : Spc} {c3 : ↑K → Fin 7} {v : Pt} {c : Fin 7} :
    c ∈ tCols K c3 v ↔ ∃ A : ↑K, v ∈ A.1 ∧ c3 A = c := by
  simp [tCols]

private lemma mem_pCols_iff {L2 : Spc} {f : ↑L2 → Option (Fin 7)} {v : Pt} {c : Fin 7} :
    c ∈ pCols L2 f v ↔ ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c := by
  simp [pCols]

private lemma mem_usedCols_iff {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)} {v : Pt} {c : Fin 7} :
    c ∈ usedCols K L2 c3 f v ↔
      (∃ A : ↑K, v ∈ A.1 ∧ c3 A = c) ∨ (∃ e : ↑L2, v ∈ e.1 ∧ f e = some c) := by
  simp [usedCols, mem_tCols_iff, mem_pCols_iff]

private lemma card_tCols {K : Spc} {c3 : ↑K → Fin 7} (hc3 : ValidC3 K c3) (v : Pt) :
    (tCols K c3 v).card = td K v := by
  unfold tCols td
  rw [card_image_of_injOn]
  · refine card_bij (fun (A : ↑K) _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
  · intro A hA B hB hAB
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hAB

private lemma card_pCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (v : Pt) : (pCols L2 f v).card = ac L2 f v := by
  unfold pCols ac
  refine (card_bij (fun (e : ↑L2) (he : e ∈ univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) =>
    (f e).get (mem_filter.mp he).2.2) ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨_, hv, hsome⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, e, hv, (Option.some_get hsome).symm⟩
  · intro e1 h1 e2 h2 heq
    obtain ⟨_, hv1, hs1⟩ := mem_filter.mp h1; obtain ⟨_, hv2, hs2⟩ := mem_filter.mp h2
    by_contra hne
    exact disjoint_left.mp (hf.1 e1 e2 hne _ (Option.some_get hs1).symm (heq ▸ (Option.some_get hs2).symm)) hv1 hv2
  · intro c hc
    obtain ⟨_, e, hv, hfe⟩ := mem_filter.mp hc
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, hv, by simp [hfe]⟩, by simp [hfe]⟩

private lemma disjoint_tCols_pCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (v : Pt) : Disjoint (tCols K c3 v) (pCols L2 f v) := by
  rw [disjoint_left]; intro c ht hp
  obtain ⟨A, hvA, hAc⟩ := mem_tCols_iff.mp ht
  obtain ⟨e, hve, hfe⟩ := mem_pCols_iff.mp hp
  exact disjoint_left.mp (hf.2 A e (hAc.symm ▸ hfe)) hvA hve

private lemma card_usedCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hc3 : ValidC3 K c3) (hf : ValidF K L2 c3 f) (v : Pt) :
    (usedCols K L2 c3 f v).card = td K v + ac L2 f v := by
  rw [usedCols, card_union_of_disjoint (disjoint_tCols_pCols hf v), card_tCols hc3 v, card_pCols hf v]

private lemma validF_setSome {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 7)
    (hfree : ∀ x ∈ e₀.1, c ∉ usedCols K L2 c3 f x) :
    ValidF K L2 c3 (Function.update f e₀ (some c)) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases he1 : e1 = e₀
    · subst he1
      rw [Function.update_self] at h1; rw [Function.update_of_ne hne.symm] at h2
      have hdc : c = d := Option.some.inj h1; subst hdc
      rw [disjoint_left]; intro x hx1 hx2
      exact hfree x hx1 (mem_usedCols_iff.mpr (Or.inr ⟨e2, hx2, h2⟩))
    · by_cases he2 : e2 = e₀
      · subst he2
        rw [Function.update_of_ne he1] at h1; rw [Function.update_self] at h2
        have hdc : c = d := Option.some.inj h2; subst hdc
        rw [disjoint_left]; intro x hx1 hx2
        exact hfree x hx2 (mem_usedCols_iff.mpr (Or.inr ⟨e1, hx1, h1⟩))
      · rw [Function.update_of_ne he1] at h1; rw [Function.update_of_ne he2] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e hfe
    by_cases he : e = e₀
    · subst he; rw [Function.update_self] at hfe
      have hce : c = c3 A := Option.some.inj hfe
      rw [disjoint_left]; intro x hxA hxe
      exact hfree x hxe (mem_usedCols_iff.mpr (Or.inl ⟨A, hxA, hce.symm⟩))
    · rw [Function.update_of_ne he] at hfe; exact hf.2 A e hfe

private lemma validF_setNone {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) : ValidF K L2 c3 (Function.update f e₀ none) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases he1 : e1 = e₀
    · subst he1; simp at h1
    · by_cases he2 : e2 = e₀
      · subst he2; simp at h2
      · rw [Function.update_of_ne he1] at h1; rw [Function.update_of_ne he2] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e hfe
    by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact hf.2 A e hfe

private lemma usedCols_setNone_subset {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (e₀ : ↑L2) (v : Pt) :
    usedCols K L2 c3 (Function.update f e₀ none) v ⊆ usedCols K L2 c3 f v := by
  intro c hc
  rcases mem_usedCols_iff.mp hc with h | ⟨e, hv, hfe⟩
  · exact mem_usedCols_iff.mpr (Or.inl h)
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact mem_usedCols_iff.mpr (Or.inr ⟨e, hv, hfe⟩)

private lemma not_mem_usedCols_setNone_self {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 7) (hfe₀ : f e₀ = some c) (v : Pt) (hv : v ∈ e₀.1) :
    c ∉ usedCols K L2 c3 (Function.update f e₀ none) v := by
  intro hc
  rcases mem_usedCols_iff.mp hc with ⟨A, hvA, hAc⟩ | ⟨e, hve, hfe⟩
  · exact disjoint_left.mp (hf.2 A e₀ (hAc.symm ▸ hfe₀)) hvA hv
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe
      exact disjoint_left.mp (hf.1 e e₀ he c hfe hfe₀) hve hv

private lemma ac_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2) (c : Fin 7)
    (hnone : f e₀ = none) (v : Pt) :
    ac L2 (Function.update f e₀ (some c)) v = ac L2 f v + if v ∈ e₀.1 then 1 else 0 := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hset : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ (some c) e).isSome) =
        insert e₀ (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases he : e = e₀
      · subst he; simp [hv, hnone]
      · simp [he]
    rw [hset, card_insert_of_notMem (by simp [hnone])]
  · rw [if_neg hv, add_zero]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases he : e = e₀
    · subst he; simp [hv]
    · simp [Function.update_of_ne he]

private lemma ac_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) (v : Pt) :
    ac L2 (Function.update f e₀ none) v = ac L2 f v - if v ∈ e₀.1 then 1 else 0 := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hset : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ none e).isSome) =
        (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).erase e₀ := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases he : e = e₀
      · subst he; simp
      · simp [he]
    rw [hset, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv, hsome⟩)]
  · rw [if_neg hv, Nat.sub_zero]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases he : e = e₀
    · subst he; simp [hv]
    · simp [Function.update_of_ne he]

private lemma absCount_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2) (c : Fin 7)
    (hnone : f e₀ = none) : absCount L2 (Function.update f e₀ (some c)) = absCount L2 f + 1 := by
  unfold absCount
  have hset : (univ.filter fun e : ↑L2 => (Function.update f e₀ (some c) e).isSome) =
      insert e₀ (univ.filter fun e : ↑L2 => (f e).isSome) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases he : e = e₀
    · subst he; simp [hnone]
    · simp [he]
  rw [hset, card_insert_of_notMem (by simp [hnone])]

private lemma absCount_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) : absCount L2 (Function.update f e₀ none) = absCount L2 f - 1 := by
  unfold absCount
  have hset : (univ.filter fun e : ↑L2 => (Function.update f e₀ none e).isSome) =
      (univ.filter fun e : ↑L2 => (f e).isSome).erase e₀ := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases he : e = e₀
    · subst he; simp
    · simp [he]
  have hm : e₀ ∈ univ.filter (fun e : ↑L2 => (f e).isSome) := mem_filter.mpr ⟨mem_univ _, hsome⟩
  rw [hset, card_erase_of_mem hm]

private lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hymem : y ∈ e.erase x := by rw [hy]; exact mem_singleton_self y
  obtain ⟨hyx, hye⟩ := mem_erase.mp hymem
  refine ⟨y, hyx, ?_⟩
  ext z; simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · have : z ∈ e.erase x := mem_erase.mpr ⟨hzx, hz⟩
      rw [hy] at this; exact Or.inr (mem_singleton.mp this)
  · rintro (rfl | rfl); exact hx; exact hye

/-! ## Section 2: `HasW9Split` is Always 6-Colorable -/


set_option maxHeartbeats 800000 in
private lemma exists_no_tight_cycle_ge13 {K L2 : Spc} {c3 : ↑K → Fin 7}
    (hK13 : 13 ≤ K.card)
    (h3 : ∀ a ∈ K, a.card = 3)
    (h2L2 : ∀ e ∈ L2, e.card = 2)
    (hbud : ∀ v : Pt, pd L2 v + 2 * td K v ≤ 11)
    (htd2 : ∀ v : Pt, 2 ≤ td K v)
    (hc3 : ValidC3 K c3)
    (hcap_ex : ∃ f : ↑L2 → Option (Fin 7), ValidF K L2 c3 f ∧ ∀ v : Pt, pd L2 v - ac L2 f v ≤ 5) :
    ∃ f : ↑L2 → Option (Fin 7), ValidF K L2 c3 f ∧
      (∀ v : Pt, pd L2 v - ac L2 f v ≤ 5) ∧
      (∀ (m : ℕ) (hm : 3 ≤ m) (v : Fin m → Pt),
        Function.Injective v →
        (∀ i : Fin m, pd L2 (v i) - ac L2 f (v i) = 5) →
        (∀ i : Fin m, ∃ he : ({v i, v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩} : Blk) ∈ L2,
          f ⟨_, he⟩ = none) → False) := by
  let S5 : Finset (↑L2 → Option (Fin 7)) := univ.filter fun f =>
    ValidF K L2 c3 f ∧ ∀ v : Pt, pd L2 v - ac L2 f v ≤ 5
  have hS5ne : S5.Nonempty := by
    obtain ⟨f0, hf0, hcap0⟩ := hcap_ex
    exact ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0, hcap0⟩⟩
  let score2 : (↑L2 → Option (Fin 7)) → ℤ := fun f =>
    -1000 * ((univ.filter fun v : Pt => pd L2 v - ac L2 f v = 5).card : ℤ) - (absCount L2 f : ℤ)
  obtain ⟨f, hfS, hfmax⟩ := S5.exists_max_image score2 hS5ne
  obtain ⟨hf, hcap⟩ := (mem_filter.mp hfS).2
  refine ⟨f, hf, hcap, ?_⟩
  -- Basic maximality lemmas at f
  have hUnab_union : ∀ x y : Pt, pd L2 x - ac L2 f x = 5 →
      ∀ he : ({x, y} : Blk) ∈ L2, f ⟨_, he⟩ = none →
      usedCols K L2 c3 f x ∪ usedCols K L2 c3 f y = univ := by
    intro x y hx he hfe
    by_contra hne_u
    have hfree : (univ \ (usedCols K L2 c3 f x ∪ usedCols K L2 c3 f y)).Nonempty := by
      by_contra hemp; apply hne_u; ext c; simp only [mem_univ, iff_true]
      by_contra hc; exact hemp ⟨c, mem_sdiff.mpr ⟨mem_univ _, hc⟩⟩
    obtain ⟨c, hc⟩ := hfree
    have hcx : c ∉ usedCols K L2 c3 f x := fun h => (mem_sdiff.mp hc).2 (mem_union_left _ h)
    have hcy : c ∉ usedCols K L2 c3 f y := fun h => (mem_sdiff.mp hc).2 (mem_union_right _ h)
    let e0 : ↑L2 := ⟨{x, y}, he⟩
    let f' := Function.update f e0 (some c)
    have hf' : ValidF K L2 c3 f' := validF_setSome hf e0 c (fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'; exact hcx; rw [mem_singleton.mp hz']; exact hcy)
    have hcap' : ∀ z : Pt, pd L2 z - ac L2 f' z ≤ 5 := fun z => by
      have hac' : ac L2 f' z = ac L2 f z + if z ∈ e0.1 then 1 else 0 := ac_setSome f e0 c hfe z
      have := hcap z; omega
    have hscore_le := hfmax f' (mem_filter.mpr ⟨mem_univ _, hf', hcap'⟩)
    have habs' : absCount L2 f' = absCount L2 f + 1 := absCount_setSome f e0 c hfe
    have hsub : (univ.filter fun z : Pt => pd L2 z - ac L2 f' z = 5) ⊆
        (univ.filter fun z : Pt => pd L2 z - ac L2 f z = 5).erase x := by
      intro z hz
      have hzeq := (mem_filter.mp hz).2
      have hac' : ac L2 f' z = ac L2 f z + if z ∈ e0.1 then 1 else 0 := ac_setSome f e0 c hfe z
      have hcapz := hcap z
      have hz_ne_x : z ≠ x := fun h => by rw [h] at hzeq; rw [h, if_pos (mem_insert_self _ _)] at hac'; omega
      have hz_not : z ∉ e0.1 := fun h => by rw [if_pos h] at hac'; omega
      rw [if_neg hz_not, add_zero] at hac'
      exact mem_erase.mpr ⟨hz_ne_x, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have ht_le := card_le_card hsub
    have hxm : x ∈ univ.filter fun z : Pt => pd L2 z - ac L2 f z = 5 := mem_filter.mpr ⟨mem_univ _, hx⟩
    rw [card_erase_of_mem hxm] at ht_le
    have ht_pos : 1 ≤ (univ.filter fun z : Pt => pd L2 z - ac L2 f z = 5).card := card_pos.mpr ⟨x, hxm⟩
    dsimp only [score2] at hscore_le; omega
  -- Recolor-and-absorb lemma: if x, y are tight with {x, y} unabsorbed, and {x, z} absorbed of color c ∉ usedCols y,
  -- then (1) 4 ≤ pd z - ac z (prot z), and (2) usedCols x ∪ usedCols z = univ!
  have hRecolor : ∀ x y z : Pt, pd L2 x - ac L2 f x = 5 → pd L2 y - ac L2 f y = 5 →
      ∀ he_xy : ({x, y} : Blk) ∈ L2, f ⟨_, he_xy⟩ = none →
      ∀ he_xz : ({x, z} : Blk) ∈ L2, ∀ c : Fin 7, f ⟨_, he_xz⟩ = some c →
      c ∉ usedCols K L2 c3 f y →
      4 ≤ pd L2 z - ac L2 f z ∧ usedCols K L2 c3 f x ∪ usedCols K L2 c3 f z = univ := by
    intro x y z hx hy he_xy hf_xy he_xz c hf_xz hcy
    let exy : ↑L2 := ⟨{x, y}, he_xy⟩
    let exz : ↑L2 := ⟨{x, z}, he_xz⟩
    have hne_e : exz ≠ exy := fun h => by
      have : f exz = f exy := congrArg f h
      rw [hf_xz, hf_xy] at this; simp at this
    have hxy : x ≠ y := fun h => by have hc2 := h2L2 _ he_xy; rw [h] at hc2; simp at hc2
    have hxz : x ≠ z := fun h => by have hc2 := h2L2 _ he_xz; rw [h] at hc2; simp at hc2
    have hyz : y ≠ z := fun h => hne_e (Subtype.ext (by simp [exz, exy, h]))
    constructor
    · -- Part 1: 4 ≤ pd z - ac z (else unabsorb exz, absorb exy with c -> tight drops by 1 at y, absCount same!)
      by_contra hlt4
      let f1 := Function.update f exz none
      have hf1 : ValidF K L2 c3 f1 := validF_setNone hf exz
      let f2 := Function.update f1 exy (some c)
      have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 exy c (fun q hq => by
        have hnot_x : c ∉ usedCols K L2 c3 f1 x := not_mem_usedCols_setNone_self hf exz c hf_xz x (mem_insert_self _ _)
        have hsub_y : usedCols K L2 c3 f1 y ⊆ usedCols K L2 c3 f y := usedCols_setNone_subset exz y
        rcases mem_insert.mp hq with rfl | hq'; exact hnot_x; rw [mem_singleton.mp hq']; exact fun h => hcy (hsub_y h))
      have hf_xz_some : (f exz).isSome := by dsimp only [exz]; simp [hf_xz]
      have hf1_xy : f1 exy = none := by dsimp only [f1]; rw [Function.update_of_ne hne_e.symm]; exact hf_xy
      have hac_f2 : ∀ q : Pt, ac L2 f2 q =
          (ac L2 f q - if q ∈ exz.1 then 1 else 0) + if q ∈ exy.1 then 1 else 0 := fun q => by
        have h1 : ac L2 f1 q = ac L2 f q - if q ∈ exz.1 then 1 else 0 := ac_setNone f exz hf_xz_some q
        have h2 : ac L2 f2 q = ac L2 f1 q + if q ∈ exy.1 then 1 else 0 := ac_setSome f1 exy c hf1_xy q
        omega
      have hac_x_pos : 1 ≤ ac L2 f x := card_pos.mpr ⟨exz, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, hf_xz_some⟩⟩
      have hcap2 : ∀ q : Pt, pd L2 q - ac L2 f2 q ≤ 5 := fun q => by
        have hq := hac_f2 q; have hcq := hcap q
        by_cases hqz : q = z
        · rw [hqz] at hq hcq ⊢
          have hz_in : z ∈ exz.1 := mem_insert_of_mem (mem_singleton_self z)
          rw [if_pos hz_in] at hq; omega
        · by_cases hqx : q = x
          · rw [hqx] at hq hcq ⊢; rw [if_pos (mem_insert_self _ _), if_pos (mem_insert_self _ _)] at hq; omega
          · have hnot : q ∉ exz.1 := fun h => by
              rcases mem_insert.mp h with h1 | h1; exact hqx h1; exact hqz (mem_singleton.mp h1)
            rw [if_neg hnot] at hq; omega
      have hscore_le := hfmax f2 (mem_filter.mpr ⟨mem_univ _, hf2, hcap2⟩)
      have habs_pos : 1 ≤ absCount L2 f := card_pos.mpr ⟨exz, mem_filter.mpr ⟨mem_univ _, hf_xz_some⟩⟩
      have habs2 : absCount L2 f2 = absCount L2 f := by
        have h1 : absCount L2 f1 = absCount L2 f - 1 := absCount_setNone f exz hf_xz_some
        have h2 : absCount L2 f2 = absCount L2 f1 + 1 := absCount_setSome f1 exy c hf1_xy
        omega
      have hsub : (univ.filter fun q : Pt => pd L2 q - ac L2 f2 q = 5) ⊆
          (univ.filter fun q : Pt => pd L2 q - ac L2 f q = 5).erase y := by
        intro q hq
        have hq5 := (mem_filter.mp hq).2; have hqa := hac_f2 q; have hcq := hcap q
        have hq_ne_y : q ≠ y := fun h => by
          have hy_not_xz : y ∉ exz.1 := fun h' => by
            rcases mem_insert.mp h' with h1 | h1; exact hxy h1.symm; exact hyz (mem_singleton.mp h1)
          rw [h] at hq5 hqa; rw [if_neg hy_not_xz, if_pos (mem_insert_of_mem (mem_singleton_self _))] at hqa; omega
        have hq_ne_z : q ≠ z := fun h => by
          have hz_not_xy : z ∉ exy.1 := fun h' => by
            rcases mem_insert.mp h' with h1 | h1; exact hxz h1.symm; exact hyz (mem_singleton.mp h1).symm
          rw [h] at hq5 hqa; rw [if_pos (mem_insert_of_mem (mem_singleton_self _)), if_neg hz_not_xy] at hqa; omega
        by_cases hqx : q = x
        · rw [hqx] at hqa hq5 ⊢
          rw [if_pos (mem_insert_self _ _), if_pos (mem_insert_self _ _)] at hqa
          exact mem_erase.mpr ⟨hxy, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
        · have hnot1 : q ∉ exz.1 := fun h => by
            rcases mem_insert.mp h with h1 | h1; exact hqx h1; exact hq_ne_z (mem_singleton.mp h1)
          have hnot2 : q ∉ exy.1 := fun h => by
            rcases mem_insert.mp h with h1 | h1; exact hqx h1; exact hq_ne_y (mem_singleton.mp h1)
          rw [if_neg hnot1, if_neg hnot2] at hqa
          exact mem_erase.mpr ⟨hq_ne_y, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      have ht_le := card_le_card hsub
      have hym : y ∈ univ.filter fun q : Pt => pd L2 q - ac L2 f q = 5 := mem_filter.mpr ⟨mem_univ _, hy⟩
      rw [card_erase_of_mem hym] at ht_le
      have ht_pos : 1 ≤ (univ.filter fun q : Pt => pd L2 q - ac L2 f q = 5).card := card_pos.mpr ⟨y, hym⟩
      dsimp only [score2] at hscore_le; omega
    · -- Part 2: usedCols x ∪ usedCols z = univ (else recolor exz to d, absorb exy with c -> tight drops by 2!)
      by_contra hne_u
      have hfree : (univ \ (usedCols K L2 c3 f x ∪ usedCols K L2 c3 f z)).Nonempty := by
        by_contra hemp; apply hne_u; ext d; simp only [mem_univ, iff_true]
        by_contra hd; exact hemp ⟨d, mem_sdiff.mpr ⟨mem_univ _, hd⟩⟩
      obtain ⟨d, hd⟩ := hfree
      have hdx : d ∉ usedCols K L2 c3 f x := fun h => (mem_sdiff.mp hd).2 (mem_union_left _ h)
      have hdz : d ∉ usedCols K L2 c3 f z := fun h => (mem_sdiff.mp hd).2 (mem_union_right _ h)
      have hdc : d ≠ c := fun h => hdx (h ▸ mem_usedCols_iff.mpr (Or.inr ⟨exz, mem_insert_self _ _, hf_xz⟩))
      let f0 := Function.update f exz none
      have hf0 : ValidF K L2 c3 f0 := validF_setNone hf exz
      let f1 := Function.update f0 exz (some d)
      have hf1 : ValidF K L2 c3 f1 := validF_setSome hf0 exz d (fun q hq => by
        have hsub_x : usedCols K L2 c3 f0 x ⊆ usedCols K L2 c3 f x := usedCols_setNone_subset exz x
        have hsub_z : usedCols K L2 c3 f0 z ⊆ usedCols K L2 c3 f z := usedCols_setNone_subset exz z
        rcases mem_insert.mp hq with rfl | hq'
        · exact fun h => hdx (hsub_x h)
        · rw [mem_singleton.mp hq']; exact fun h => hdz (hsub_z h))
      have hc_not_f1 : ∀ q ∈ exy.1, c ∉ usedCols K L2 c3 f1 q := fun q hq hc1 => by
        rcases mem_usedCols_iff.mp hc1 with ⟨A, hqA, hAc⟩ | ⟨e, hqe, hfe⟩
        · rcases mem_insert.mp hq with rfl | hq'
          · exact disjoint_left.mp (hf.2 A exz (hAc.symm ▸ hf_xz)) hqA (mem_insert_self _ _)
          · rw [mem_singleton.mp hq'] at hqA; exact hcy (mem_usedCols_iff.mpr (Or.inl ⟨A, hqA, hAc⟩))
        · by_cases he : e = exz
          · subst he; dsimp only [f1] at hfe; rw [Function.update_self] at hfe
            exact hdc (Option.some.inj hfe)
          · dsimp only [f1, f0] at hfe; rw [Function.update_of_ne he, Function.update_of_ne he] at hfe
            rcases mem_insert.mp hq with rfl | hq'
            · exact disjoint_left.mp (hf.1 e exz he c hfe hf_xz) hqe (mem_insert_self _ _)
            · rw [mem_singleton.mp hq'] at hqe; exact hcy (mem_usedCols_iff.mpr (Or.inr ⟨e, hqe, hfe⟩))
      let f2 := Function.update f1 exy (some c)
      have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 exy c hc_not_f1
      have hf_xz_some : (f exz).isSome := by dsimp only [exz]; simp [hf_xz]
      have hf0_xz : f0 exz = none := by dsimp only [f0]; rw [Function.update_self]
      have hf1_xy : f1 exy = none := by
        dsimp only [f1, f0]; rw [Function.update_of_ne hne_e.symm, Function.update_of_ne hne_e.symm]; exact hf_xy
      have hac1 : ∀ q : Pt, ac L2 f1 q = ac L2 f q := fun q => by
        have h0 : ac L2 f0 q = ac L2 f q - if q ∈ exz.1 then 1 else 0 := ac_setNone f exz hf_xz_some q
        have h1 : ac L2 f1 q = ac L2 f0 q + if q ∈ exz.1 then 1 else 0 := ac_setSome f0 exz d hf0_xz q
        by_cases hqz : q ∈ exz.1
        · have hpos : 1 ≤ ac L2 f q := card_pos.mpr ⟨exz, mem_filter.mpr ⟨mem_univ _, hqz, hf_xz_some⟩⟩
          rw [if_pos hqz] at h0 h1; omega
        · rw [if_neg hqz] at h0 h1; omega
      have hac2 : ∀ q : Pt, ac L2 f2 q = ac L2 f q + if q ∈ exy.1 then 1 else 0 := fun q => by
        have h2 : ac L2 f2 q = ac L2 f1 q + if q ∈ exy.1 then 1 else 0 := ac_setSome f1 exy c hf1_xy q
        rw [hac1 q] at h2; exact h2
      have hcap2 : ∀ q : Pt, pd L2 q - ac L2 f2 q ≤ 5 := fun q => by rw [hac2 q]; have := hcap q; omega
      have hscore_le := hfmax f2 (mem_filter.mpr ⟨mem_univ _, hf2, hcap2⟩)
      have habs_pos : 1 ≤ absCount L2 f := card_pos.mpr ⟨exz, mem_filter.mpr ⟨mem_univ _, hf_xz_some⟩⟩
      have habs2 : absCount L2 f2 = absCount L2 f + 1 := by
        have h0 : absCount L2 f0 = absCount L2 f - 1 := absCount_setNone f exz hf_xz_some
        have h1 : absCount L2 f1 = absCount L2 f0 + 1 := absCount_setSome f0 exz d hf0_xz
        have h2 : absCount L2 f2 = absCount L2 f1 + 1 := absCount_setSome f1 exy c hf1_xy
        omega
      have hsub : (univ.filter fun q : Pt => pd L2 q - ac L2 f2 q = 5) ⊆
          (univ.filter fun q : Pt => pd L2 q - ac L2 f q = 5).erase x := by
        intro q hq
        have hq5 := (mem_filter.mp hq).2; have hqa := hac2 q; have hcq := hcap q
        have hq_ne_x : q ≠ x := fun h => by rw [h] at hq5 hqa; rw [if_pos (mem_insert_self _ _)] at hqa; omega
        have hnot : q ∉ exy.1 := fun h => by rw [if_pos h] at hqa; omega
        rw [if_neg hnot, add_zero] at hqa
        exact mem_erase.mpr ⟨hq_ne_x, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      have ht_le := card_le_card hsub
      have hxm : x ∈ univ.filter fun q : Pt => pd L2 q - ac L2 f q = 5 := mem_filter.mpr ⟨mem_univ _, hx⟩
      rw [card_erase_of_mem hxm] at ht_le
      have ht_pos : 1 ≤ (univ.filter fun q : Pt => pd L2 q - ac L2 f q = 5).card := card_pos.mpr ⟨x, hxm⟩
      dsimp only [score2] at hscore_le; omega
  -- Now assume a tight cycle exists; pick a MINIMUM-LENGTH tight cycle!
  intro m0 hm0 v0 hv0inj hv0t hv0c
  let P_cyc : ℕ → Prop := fun n => ∃ hn : 3 ≤ n, ∃ v : Fin n → Pt,
    Function.Injective v ∧ (∀ i : Fin n, pd L2 (v i) - ac L2 f (v i) = 5) ∧
    (∀ i : Fin n, ∃ he : ({v i, v ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩} : Blk) ∈ L2, f ⟨_, he⟩ = none)
  have hexP : ∃ n, P_cyc n := ⟨m0, hm0, v0, hv0inj, hv0t, hv0c⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, m = Nat.find hexP := ⟨Nat.find hexP, rfl⟩
  have hPm : P_cyc m := hm_eq ▸ Nat.find_spec hexP
  have hmin : ∀ k < m, ¬ P_cyc k := fun k hk => Nat.find_min hexP (hm_eq ▸ hk)
  obtain ⟨hm3, v, hvinj, hvtight, hvcyc⟩ := hPm
  -- Basic cycle facts
  let uB : Fin m → ℕ := fun i => (usedCols K L2 c3 f (v i)).card
  have huB_eq : ∀ i : Fin m, uB i = td K (v i) + ac L2 f (v i) := fun i => card_usedCols hc3 hf (v i)
  have huB_adj : ∀ i : Fin m, 7 ≤ uB i + uB ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := fun i => by
    obtain ⟨he, hfe⟩ := hvcyc i
    have hU := hUnab_union (v i) (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) (hvtight i) he hfe
    have hle := card_union_le (usedCols K L2 c3 f (v i)) (usedCols K L2 c3 f (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    rw [hU, card_univ, Fintype.card_fin] at hle; exact hle
  have hB_deg_raw : ∀ i : Fin m, 2 * td K (v i) + ac L2 f (v i) ≤ 6 ∧ 2 ≤ td K (v i) ∧ td K (v i) ≤ 3 ∧
      uB i ≤ 4 := fun i => by
    have h1 := hbud (v i); have h2 := htd2 (v i); have h3' := hvtight i; have h4 := huB_eq i
    have h5 : ac L2 f (v i) ≤ pd L2 (v i) := by
      refine card_le_card_of_injOn (fun e : ↑L2 => e.1)
        (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩) (fun _ _ _ _ h => Subtype.ext h)
    omega
  have hB_deg : ∀ i : Fin m, 2 * td K (v i) + ac L2 f (v i) ≤ 6 ∧ 2 ≤ td K (v i) ∧ td K (v i) ≤ 3 ∧
      3 ≤ uB i ∧ uB i ≤ 4 := fun i => by
    have h1 := hB_deg_raw i
    have h2 := hB_deg_raw ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have h3' := huB_adj i
    exact ⟨h1.1, h1.2.1, h1.2.2.1, by omega, h1.2.2.2⟩
  -- No unabsorbed chord inside B (by minimality of m)!
  have hno_unab_chord : ∀ i j : Fin m, j ≠ i →
      j ≠ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ →
      i ≠ ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ →
      ∀ he : ({v i, v j} : Blk) ∈ L2, f ⟨_, he⟩ ≠ none := by
    intro i j hji hj_next hi_next he hfe
    let d : ℕ := (j.1 + m - i.1) % m
    have hd_ge2 : 2 ≤ d := by
      have hi := i.2; have hj := j.2
      have hne0 : d ≠ 0 := fun h0 => by
        dsimp only [d] at h0
        by_cases hle : i.1 ≤ j.1
        · have : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
          exact hji (Fin.ext (by omega))
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      have hne1 : d ≠ 1 := fun h1 => by
        dsimp only [d] at h1
        apply hj_next; apply Fin.ext; dsimp only
        by_cases hle : i.1 ≤ j.1
        · have : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
          have : i.1 + 1 = j.1 := by omega
          rw [this, Nat.mod_eq_of_lt hj]
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : i.1 + 1 = m ∧ j.1 = 0 := by omega
          rw [this.1, Nat.mod_self, this.2]
      omega
    have hd_le : d ≤ m - 2 := by
      have hlt := Nat.mod_lt (j.1 + m - i.1) (by omega : 0 < m)
      have hne : d ≠ m - 1 := fun hm1 => by
        dsimp only [d] at hm1
        apply hi_next; apply Fin.ext; dsimp only
        have hi := i.2; have hj := j.2
        by_cases hle : i.1 ≤ j.1
        · have : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm1
          have : j.1 + 1 = m ∧ i.1 = 0 := by omega
          rw [this.1, Nat.mod_self, this.2]
        · rw [Nat.mod_eq_of_lt (by omega)] at hm1
          have : j.1 + 1 = i.1 := by omega
          rw [this, Nat.mod_eq_of_lt hi]
      omega
    -- Construct tight cycle of length d + 1 < m: k ↦ v ((i + k) % m)
    have hlt_m : d + 1 < m := by omega
    apply hmin (d + 1) hlt_m
    refine ⟨by omega, fun k : Fin (d + 1) => v ⟨(i.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩, ?_, fun k => hvtight _, ?_⟩
    · intro k1 k2 heq
      have h1 := congrArg Fin.val (hvinj heq); dsimp only at h1
      have hk1 := k1.2; have hk2 := k2.2; have hi := i.2
      apply Fin.ext
      by_cases h1a : i.1 + k1.1 < m <;> by_cases h2a : i.1 + k2.1 < m
      · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2a] at h1; omega
      · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2a] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · intro k
      by_cases hlast : k.1 = d
      · have hnext0 : (k.1 + 1) % (d + 1) = 0 := by rw [hlast, Nat.mod_self]
        have hidx_k : (⟨(i.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
          apply Fin.ext; dsimp only; rw [hlast]; dsimp only [d]
          have hi := i.2; have hj := j.2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.1 + (j.1 + m - i.1) = j.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hidx_0 : (⟨(i.1 + (k.1 + 1) % (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
          apply Fin.ext; dsimp only; rw [hnext0, add_zero, Nat.mod_eq_of_lt i.2]
        dsimp only; rw [hidx_k, hidx_0, pair_comm]
        exact ⟨he, hfe⟩
      · have hlt_d : k.1 + 1 < d + 1 := by omega
        have hnext : (k.1 + 1) % (d + 1) = k.1 + 1 := Nat.mod_eq_of_lt hlt_d
        have hidx : (⟨(i.1 + (k.1 + 1) % (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(((i.1 + k.1) % m) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; rw [hnext, ← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
        dsimp only; rw [hidx]; exact hvcyc ⟨(i.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
  -- B = image v univ, R = univ \ B
  let B : Finset Pt := univ.image v
  let R : Finset Pt := univ \ B
  have hB_card : B.card = m := by rw [card_image_of_injective _ hvinj, card_univ, Fintype.card_fin]
  have hm_le12 : m ≤ 12 := by rw [← hB_card]; exact (card_le_univ B).trans (by rw [Fintype.card_fin])
  have hR_card : R.card = 12 - m := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hB_card]
  -- Every v i has EXACTLY 3 unabsorbed L2-neighbors in R!
  have hdBR_3 : ∀ i : Fin m, (R.filter fun r => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card = 3 := by
    intro i
    let prev_i : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let next_i : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hprev_next : (prev_i.1 + 1) % m = i.1 := by
      dsimp only [prev_i]
      have hi := i.2
      by_cases h0 : i.1 = 0
      · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m)]
      · have hrew : i.1 + m - 1 = m + (i.1 - 1) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
    have hprev_ne_next : prev_i ≠ next_i := fun h => by
      have hv := congrArg Fin.val h; dsimp only [prev_i, next_i] at hv
      have hi := i.2
      by_cases h0 : i.1 = 0
      · rw [h0] at hv
        have h1 : (0 + m - 1) % m = m - 1 := by simpa using Nat.mod_eq_of_lt (by omega : m - 1 < m)
        have h2 : (0 + 1) % m = 1 := by simpa using Nat.mod_eq_of_lt (by omega : 1 < m)
        rw [h1, h2] at hv; omega
      · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
          have : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hv
        by_cases hlast : i.1 + 1 = m
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    let U_all : Finset Pt := univ.filter fun x => ∃ he : ({v i, x} : Blk) ∈ L2, f ⟨_, he⟩ = none
    have hUall_card : U_all.card = 5 := by
      have hbij : U_all.card = (univ.filter fun e : ↑L2 => v i ∈ e.1 ∧ f e = none).card :=
        card_bij (fun x hx => ⟨{v i, x}, (mem_filter.mp hx).2.choose⟩)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, (mem_filter.mp hx).2.choose_spec⟩)
          (fun x1 h1 x2 h2 heq => by
            have hset : ({v i, x1} : Blk) = {v i, x2} := congrArg Subtype.val heq
            have hx1ne : x1 ≠ v i := fun h => by have hc2 := h2L2 _ (mem_filter.mp h1).2.choose; rw [h] at hc2; simp at hc2
            have hin : x1 ∈ ({v i, x2} : Blk) := hset ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hin with h | h; exact absurd h hx1ne; exact mem_singleton.mp h)
          (fun e he => by
            obtain ⟨_, hve, hfe⟩ := mem_filter.mp he
            obtain ⟨x, _, he_eq⟩ := pair_other (h2L2 _ e.2) hve
            have hsub : (⟨{v i, x}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
            exact ⟨x, mem_filter.mpr ⟨mem_univ _, he_eq ▸ e.2, hsub.symm ▸ hfe⟩, hsub⟩)
      have htot : (univ.filter fun e : ↑L2 => v i ∈ e.1).card = pd L2 (v i) :=
        card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
      have hpart := card_filter_add_card_filter_not (s := univ.filter fun e : ↑L2 => v i ∈ e.1) (p := fun e => (f e).isSome)
      have h1 : ((univ.filter fun e : ↑L2 => v i ∈ e.1).filter fun e => (f e).isSome).card = ac L2 f (v i) := by
        unfold ac; congr 1; ext e; simp [mem_filter]
      have h2 : ((univ.filter fun e : ↑L2 => v i ∈ e.1).filter fun e => ¬(f e).isSome).card =
          (univ.filter fun e : ↑L2 => v i ∈ e.1 ∧ f e = none).card := by
        congr 1; ext e; simp [mem_filter, Option.not_isSome_iff_eq_none]
      have hti := hvtight i; omega
    have hUall_B : U_all ∩ B = {v prev_i, v next_i} := by
      ext x; simp only [U_all, B, mem_inter, mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨he, hfe⟩, j, rfl⟩
        have hji : j ≠ i := fun h => by subst h; have hc2 := h2L2 _ he; simp at hc2
        by_cases h1 : j = next_i; exact Or.inr (congrArg v h1)
        by_cases h2 : j = prev_i; exact Or.inl (congrArg v h2)
        exfalso
        have hi_ne : i ≠ ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := fun h => h2 (by
          apply Fin.ext; dsimp only [prev_i]
          have hval := congrArg Fin.val h; dsimp only at hval
          have hj := j.2
          by_cases hlast : j.1 + 1 = m
          · rw [hlast, Nat.mod_self] at hval; rw [hval]
            simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; rw [hval]
            have : j.1 + 1 + m - 1 = j.1 + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
        exact hno_unab_chord i j hji h1 hi_ne he hfe
      · rintro (rfl | rfl)
        · obtain ⟨he, hfe⟩ := hvcyc prev_i
          have hidx : (⟨(prev_i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext hprev_next
          have heq : ({v prev_i, v ⟨(prev_i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩} : Blk) = {v i, v prev_i} := by
            rw [hidx, pair_comm]
          have hsub : (⟨{v i, v prev_i}, heq ▸ he⟩ : ↑L2) = ⟨_, he⟩ := Subtype.ext heq.symm
          exact ⟨⟨heq ▸ he, hsub.symm ▸ hfe⟩, prev_i, rfl⟩
        · obtain ⟨he, hfe⟩ := hvcyc i
          exact ⟨⟨he, hfe⟩, next_i, rfl⟩
    have hR_filt : (R.filter fun r => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) = U_all \ B := by
      ext x; simp only [R, U_all, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    rw [hR_filt]
    have hs := card_sdiff_add_card_inter U_all B
    rw [hUall_card, hUall_B, card_pair (fun h => hprev_ne_next (hvinj h))] at hs; omega
  -- Total unabsorbed edges between B and R = 3 * m
  let dB : Pt → ℕ := fun r => (univ.filter fun i : Fin m => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card
  have hsum_dB : ∑ r ∈ R, dB r = 3 * m := by
    calc ∑ r ∈ R, dB r = ∑ r ∈ R, ∑ i : Fin m, if ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0 :=
            sum_congr rfl fun _ _ => by dsimp only [dB]; rw [← card_filter]
      _ = ∑ i : Fin m, ∑ r ∈ R, if ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0 := sum_comm
      _ = ∑ i : Fin m, (R.filter fun r => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card :=
            sum_congr rfl fun _ _ => by rw [← card_filter]
      _ = ∑ _ : Fin m, 3 := sum_congr rfl fun i _ => hdBR_3 i
      _ = 3 * m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hdB_le_pd_sub_ac : ∀ r ∈ R, dB r ≤ pd L2 r - ac L2 f r := fun r _ => by
    have h1 : dB r ≤ (univ.filter fun e : ↑L2 => r ∈ e.1 ∧ f e = none).card := by
      refine card_le_card_of_injOn (fun i =>
        if h : ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then ⟨{v i, r}, h.choose⟩
        else ⟨{v ⟨0, by omega⟩, v ⟨1 % m, Nat.mod_lt _ (by omega)⟩}, (hvcyc ⟨0, by omega⟩).choose⟩) ?_ ?_
      · intro i hi
        have h : ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := (mem_filter.mp hi).2
        simp only [dif_pos h]
        exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self r), h.choose_spec⟩
      · intro i1 h1 i2 h2 heq
        have hh1 : ∃ he : ({v i1, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := (mem_filter.mp h1).2
        have hh2 : ∃ he : ({v i2, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := (mem_filter.mp h2).2
        simp only [dif_pos hh1, dif_pos hh2] at heq
        have hset : ({v i1, r} : Blk) = {v i2, r} := congrArg Subtype.val heq
        have hne : v i1 ≠ r := fun h => by have hc2 := h2L2 _ hh1.choose; rw [h] at hc2; simp at hc2
        have hin : v i1 ∈ ({v i2, r} : Blk) := hset ▸ mem_insert_self _ _
        rcases mem_insert.mp hin with h | h; exact hvinj h; exact absurd (mem_singleton.mp h) hne
    have htot : (univ.filter fun e : ↑L2 => r ∈ e.1).card = pd L2 r :=
      card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
    have hpart := card_filter_add_card_filter_not (s := univ.filter fun e : ↑L2 => r ∈ e.1) (p := fun e => (f e).isSome)
    have ha : ((univ.filter fun e : ↑L2 => r ∈ e.1).filter fun e => (f e).isSome).card = ac L2 f r := by
      unfold ac; congr 1; ext e; simp [mem_filter]
    have hb : ((univ.filter fun e : ↑L2 => r ∈ e.1).filter fun e => ¬(f e).isSome).card =
        (univ.filter fun e : ↑L2 => r ∈ e.1 ∧ f e = none).card := by
      congr 1; ext e; simp [mem_filter, Option.not_isSome_iff_eq_none]
    omega
  -- Bound m ≤ 7 immediately from 3*m = ∑_R dB ≤ 5*(12 - m)!
  have hm_le7 : m ≤ 7 := by
    have hle : 3 * m ≤ 5 * (12 - m) := by
      calc 3 * m = ∑ r ∈ R, dB r := hsum_dB.symm
        _ ≤ ∑ r ∈ R, 5 := sum_le_sum fun r hr => (hdB_le_pd_sub_ac r hr).trans (hcap r)
        _ = 5 * (12 - m) := by rw [sum_const, smul_eq_mul, hR_card, mul_comm]
    omega
  -- Total triple-degree sum: ∑_{v ∈ B} td + ∑_{r ∈ R} td = 3 * K.card ≥ 39
  have hsum_td_all : (∑ i : Fin m, td K (v i)) + (∑ r ∈ R, td K r) = 3 * K.card := by
    have hB_sum : ∑ i : Fin m, td K (v i) = ∑ x ∈ B, td K x := by
      rw [sum_image (fun a _ b _ h => hvinj h)]
    have hBR_u : B ∪ R = univ := by rw [union_comm]; exact sdiff_union_self_eq_union.trans (union_eq_left.mpr (subset_univ _))
    have hBR_d : Disjoint B R := disjoint_sdiff_self_right
    rw [hB_sum, ← sum_union hBR_d, hBR_u]
    calc ∑ x : Pt, td K x = ∑ x : Pt, ∑ T ∈ K, if x ∈ T then 1 else 0 := sum_congr rfl fun _ _ => by unfold td; rw [← card_filter]
      _ = ∑ T ∈ K, ∑ x : Pt, if x ∈ T then 1 else 0 := sum_comm
      _ = ∑ T ∈ K, T.card := sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext x; simp
      _ = ∑ _ ∈ K, 3 := sum_congr rfl fun T hT => h3 T hT
      _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Helper: adjacent td = 3 impossible!
  have hno_adj_td3 : ∀ i : Fin m, ¬ (td K (v i) = 3 ∧ td K (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) = 3) := by
    intro i ⟨h1, h2⟩
    have ha := hB_deg i; have hb := hB_deg ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hc := huB_adj i; have hu1 := huB_eq i; have hu2 := huB_eq ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    omega
  -- Helper: for m = 3 or m = 5, apply Kneser theorem!
  have hF_ge3 : ∀ i : Fin m, 3 ≤ (univ \ usedCols K L2 c3 f (v i)).card := fun i => by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h4 : (usedCols K L2 c3 f (v i)).card ≤ 4 := (hB_deg i).2.2.2.2
    omega
  have hmk_disj : ∀ (k : ℕ) (hk : m = k) (i : Fin k),
      Disjoint (univ \ usedCols K L2 c3 f (v (Fin.cast hk.symm i)))
        (univ \ usedCols K L2 c3 f (v (Fin.cast hk.symm ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))) := by
    intro k hk i; subst hk
    obtain ⟨he, hfe⟩ := hvcyc i
    have hU := hUnab_union (v i) (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) (hvtight i) he hfe
    rw [disjoint_left]; intro c h1 h2
    have hmem : c ∈ usedCols K L2 c3 f (v i) ∪ usedCols K L2 c3 f (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
      hU ▸ mem_univ c
    rcases mem_union.mp hmem with ha | hb
    · exact (mem_sdiff.mp h1).2 ha
    · exact (mem_sdiff.mp h2).2 hb
  -- Case split on m ∈ {3, 4, 5, 6, 7}!
  by_cases hm3eq : m = 3
  · exact E19H4Absorb.kneser_no_C3 (fun i => univ \ usedCols K L2 c3 f (v (Fin.cast hm3eq.symm i)))
      (fun i => hF_ge3 _) (hmk_disj 3 hm3eq)
  by_cases hm5eq : m = 5
  · exact E19H4Absorb.kneser_no_C5 (fun i => univ \ usedCols K L2 c3 f (v (Fin.cast hm5eq.symm i)))
      (fun i => hF_ge3 _) (hmk_disj 5 hm5eq)
  by_cases hm7eq : m = 7
  · -- m = 7: ∑_B td ≤ 17 ⇒ ∑_R td ≥ 22 ⇒ ∑_R pd ≤ 55 - 44 = 11 < 21 = ∑_R dB!
    subst hm7eq
    have hsumB_le17 : ∑ i : Fin 7, td K (v i) ≤ 17 := by
      have h0 := (hB_deg 0).2.2.1; have h1 := (hB_deg 1).2.2.1; have h2 := (hB_deg 2).2.2.1
      have h3' := (hB_deg 3).2.2.1; have h4 := (hB_deg 4).2.2.1; have h5 := (hB_deg 5).2.2.1; have h6 := (hB_deg 6).2.2.1
      have a0 := hno_adj_td3 0; have a1 := hno_adj_td3 1; have a2 := hno_adj_td3 2
      have a3 := hno_adj_td3 3; have a4 := hno_adj_td3 4; have a5 := hno_adj_td3 5; have a6 := hno_adj_td3 6
      have e0 : (⟨((0 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 1 := rfl
      have e1 : (⟨((1 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 2 := rfl
      have e2 : (⟨((2 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 3 := rfl
      have e3 : (⟨((3 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 4 := rfl
      have e4 : (⟨((4 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 5 := rfl
      have e5 : (⟨((5 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 6 := rfl
      have e6 : (⟨((6 : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 0 := rfl
      rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5; rw [e6] at a6
      rw [Fin.sum_univ_seven]; omega
    have hbudR : (∑ r ∈ R, pd L2 r) + 2 * (∑ r ∈ R, td K r) ≤ 55 := by
      rw [mul_sum, ← sum_add_distrib]
      calc ∑ r ∈ R, (pd L2 r + 2 * td K r) ≤ ∑ _ ∈ R, 11 := sum_le_sum fun r _ => hbud r
        _ = 55 := by rw [sum_const, smul_eq_mul, hR_card]
    have hpdR_ge21 : 21 ≤ ∑ r ∈ R, pd L2 r := by
      calc 21 = ∑ r ∈ R, dB r := by rw [hsum_dB]
        _ ≤ ∑ r ∈ R, pd L2 r := sum_le_sum fun r hr => by have := hdB_le_pd_sub_ac r hr; omega
    omega
  by_cases hm6eq : m = 6
  · -- m = 6: ∑_B td ≤ 15 ⇒ ∑_R td ≥ 24 ⇒ 2*∑_R td + 18 + ∑_R ac ≤ 66 ⇒ ∑_R ac = 0 and alternating [3,2,3,2,3,2]!
    subst hm6eq
    have hsumB_le15 : ∑ i : Fin 6, td K (v i) ≤ 15 := by
      have h0 := (hB_deg 0).2.2.1; have h1 := (hB_deg 1).2.2.1; have h2 := (hB_deg 2).2.2.1
      have h3' := (hB_deg 3).2.2.1; have h4 := (hB_deg 4).2.2.1; have h5 := (hB_deg 5).2.2.1
      have a0 := hno_adj_td3 0; have a1 := hno_adj_td3 1; have a2 := hno_adj_td3 2
      have a3 := hno_adj_td3 3; have a4 := hno_adj_td3 4; have a5 := hno_adj_td3 5
      have e0 : (⟨((0 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 1 := rfl
      have e1 : (⟨((1 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 2 := rfl
      have e2 : (⟨((2 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 3 := rfl
      have e3 : (⟨((3 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 4 := rfl
      have e4 : (⟨((4 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 5 := rfl
      have e5 : (⟨((5 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 0 := rfl
      rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5
      rw [Fin.sum_univ_six]; omega
    have hbudR : (∑ r ∈ R, (dB r + ac L2 f r)) + 2 * (∑ r ∈ R, td K r) ≤ 66 := by
      rw [mul_sum, ← sum_add_distrib]
      calc ∑ r ∈ R, (dB r + ac L2 f r + 2 * td K r)
          ≤ ∑ r ∈ R, (pd L2 r + 2 * td K r) := sum_le_sum fun r hr => by
              have h1 := hdB_le_pd_sub_ac r hr
              have h2 : ac L2 f r ≤ pd L2 r := card_le_card_of_injOn (fun e : ↑L2 => e.1)
                (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩) (fun _ _ _ _ h => Subtype.ext h)
              omega
        _ ≤ ∑ _ ∈ R, 11 := sum_le_sum fun r _ => hbud r
        _ = 66 := by rw [sum_const, smul_eq_mul, hR_card]
    rw [sum_add_distrib, hsum_dB] at hbudR
    have hsum_acR_0 : ∑ r ∈ R, ac L2 f r = 0 := by omega
    have hsumB_eq15 : ∑ i : Fin 6, td K (v i) = 15 := by omega
    have hacR_0 : ∀ r ∈ R, ac L2 f r = 0 := fun r hr => by
      have hle : ac L2 f r ≤ ∑ x ∈ R, ac L2 f x := single_le_sum (fun _ _ => Nat.zero_le _) hr
      omega
    -- Alternating td = 3, 2: pick i1 with td = 2, then (i1+1)%6 has td = 3, (i1+2)%6 has td = 2, (i1+3)%6 has td = 3, (i1+4)%6 has td = 2, (i1+5)%6 has td = 3!
    have hex_i1 : ∃ i1 : Fin 6, td K (v i1) = 2 ∧
        td K (v ⟨(i1.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) = 3 ∧
        td K (v ⟨(i1.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩) = 3 ∧
        td K (v ⟨(i1.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩) = 3 := by
      have h0 := (hB_deg 0).2.1; have h0u := (hB_deg 0).2.2.1
      have h1 := (hB_deg 1).2.1; have h1u := (hB_deg 1).2.2.1
      have h2 := (hB_deg 2).2.1; have h2u := (hB_deg 2).2.2.1
      have h3' := (hB_deg 3).2.1; have h3u := (hB_deg 3).2.2.1
      have h4 := (hB_deg 4).2.1; have h4u := (hB_deg 4).2.2.1
      have h5 := (hB_deg 5).2.1; have h5u := (hB_deg 5).2.2.1
      have a0 := hno_adj_td3 0; have a1 := hno_adj_td3 1; have a2 := hno_adj_td3 2
      have a3 := hno_adj_td3 3; have a4 := hno_adj_td3 4; have a5 := hno_adj_td3 5
      have e0 : (⟨((0 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 1 := rfl
      have e1 : (⟨((1 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 2 := rfl
      have e2 : (⟨((2 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 3 := rfl
      have e3 : (⟨((3 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 4 := rfl
      have e4 : (⟨((4 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 5 := rfl
      have e5 : (⟨((5 : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 0 := rfl
      rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5
      rw [Fin.sum_univ_six] at hsumB_eq15
      by_cases h02 : td K (v 0) = 2
      · exact ⟨0, h02, by change td K (v 1) = 3; omega, by change td K (v 3) = 3; omega, by change td K (v 5) = 3; omega⟩
      · exact ⟨1, by omega, by change td K (v 2) = 3; omega, by change td K (v 4) = 3; omega, by change td K (v 0) = 3; omega⟩
    obtain ⟨i1, hi1_td2, hj1_td3, hj3_td3, hj5_td3⟩ := hex_i1
    let j1 : Fin 6 := ⟨(i1.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
    let j2 : Fin 6 := ⟨(i1.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩
    let j3 : Fin 6 := ⟨(i1.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩
    let j4 : Fin 6 := ⟨(i1.1 + 4) % 6, Nat.mod_lt _ (by decide)⟩
    let j5 : Fin 6 := ⟨(i1.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
    -- ac(v i1) = 2 (since uB j1 = 3 and uB i1 + uB j1 >= 7 => uB i1 = 4)
    have hac_i1_2 : ac L2 f (v i1) = 2 := by
      have ha := hB_deg i1; have hb := hB_deg j1; have hc := huB_adj i1
      have hu1 := huB_eq i1; have hu2 := huB_eq j1
      change td K (v j1) = 3 at hj1_td3; change 7 ≤ uB i1 + uB j1 at hc; omega
    -- Every absorbed neighbor of v i1 must lie in {v j2, v j4}!
    have hab_i1_sub : (univ.filter fun e : ↑L2 => v i1 ∈ e.1 ∧ (f e).isSome).image
        (fun e => if h : v i1 ∈ e.1 then (pair_other (h2L2 _ e.2) h).choose else v i1) ⊆ {v j2, v j4} := by
      intro z hz; obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      obtain ⟨_, hvi1, hsome⟩ := mem_filter.mp he
      simp only [dif_pos hvi1]
      set y := (pair_other (h2L2 _ e.2) hvi1).choose
      obtain ⟨hy_ne, he_eq⟩ := (pair_other (h2L2 _ e.2) hvi1).choose_spec
      have hye : y ∈ e.1 := he_eq ▸ mem_insert_of_mem (mem_singleton_self y)
      have hac_y_pos : 1 ≤ ac L2 f y := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hye, hsome⟩⟩
      have hy_inB : y ∈ B := by
        by_contra hnotB; have := hacR_0 y (mem_sdiff.mpr ⟨mem_univ _, hnotB⟩); omega
      obtain ⟨k, _, hvk⟩ := mem_image.mp hy_inB
      have hy_ne' : v k ≠ v i1 := hvk.symm ▸ hy_ne
      have hac_y_pos' : 1 ≤ ac L2 f (v k) := hvk.symm ▸ hac_y_pos
      have hk_ne_i1 : k ≠ i1 := fun h => hy_ne' (congrArg v h)
      have hk_ne_j1 : k ≠ j1 := fun h => by have := (hB_deg j1).1; change td K (v j1) = 3 at hj1_td3; rw [h] at hac_y_pos'; omega
      have hk_ne_j3 : k ≠ j3 := fun h => by have := (hB_deg j3).1; change td K (v j3) = 3 at hj3_td3; rw [h] at hac_y_pos'; omega
      have hk_ne_j5 : k ≠ j5 := fun h => by have := (hB_deg j5).1; change td K (v j5) = 3 at hj5_td3; rw [h] at hac_y_pos'; omega
      have hcases : k = j2 ∨ k = j4 := by
        fin_cases i1 <;> fin_cases k <;> simp [j1, j2, j3, j4, j5] at hk_ne_i1 hk_ne_j1 hk_ne_j3 hk_ne_j5 ⊢
      rw [← hvk]
      rcases hcases with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
    -- Since ac(v i1) = 2 and v j2 ≠ v j4, {v i1, v j2} MUST be absorbed!
    have hj24_ne : v j2 ≠ v j4 := fun h => by
      have h1 := hvinj h; fin_cases i1 <;> simp [j2, j4] at h1
    have himg_card : ((univ.filter fun e : ↑L2 => v i1 ∈ e.1 ∧ (f e).isSome).image
        (fun e => if h : v i1 ∈ e.1 then (pair_other (h2L2 _ e.2) h).choose else v i1)).card = 2 := by
      rw [card_image_of_injOn]
      · exact hac_i1_2
      · intro e1 h1 e2 h2 heq
        have hv1 := (mem_filter.mp h1).2.1; have hv2 := (mem_filter.mp h2).2.1
        simp only [dif_pos hv1, dif_pos hv2] at heq
        have he1 := (pair_other (h2L2 _ e1.2) hv1).choose_spec.2
        have he2 := (pair_other (h2L2 _ e2.2) hv2).choose_spec.2
        exact Subtype.ext (he1.trans (heq ▸ he2.symm))
    have heq_img : (univ.filter fun e : ↑L2 => v i1 ∈ e.1 ∧ (f e).isSome).image
        (fun e => if h : v i1 ∈ e.1 then (pair_other (h2L2 _ e.2) h).choose else v i1) = {v j2, v j4} :=
      eq_of_subset_of_card_le hab_i1_sub (by rw [card_pair hj24_ne, himg_card])
    have hj2_mem : v j2 ∈ (univ.filter fun e : ↑L2 => v i1 ∈ e.1 ∧ (f e).isSome).image
        (fun e => if h : v i1 ∈ e.1 then (pair_other (h2L2 _ e.2) h).choose else v i1) :=
      heq_img.symm ▸ mem_insert_self _ _
    obtain ⟨e12, he12_f, he12_y⟩ := mem_image.mp hj2_mem
    obtain ⟨_, hvi1_e12, hs12⟩ := mem_filter.mp he12_f
    simp only [dif_pos hvi1_e12] at he12_y
    have he12_eq : e12.1 = {v i1, v j2} := by
      rw [(pair_other (h2L2 _ e12.2) hvi1_e12).choose_spec.2, he12_y]
    obtain ⟨c12, hc12⟩ := Option.isSome_iff_exists.mp hs12
    have hsub12 : (⟨{v i1, v j2}, he12_eq ▸ e12.2⟩ : ↑L2) = e12 := Subtype.ext he12_eq.symm
    have hfe12 : f ⟨{v i1, v j2}, he12_eq ▸ e12.2⟩ = some c12 := hsub12.symm ▸ hc12
    -- Apply hRecolor at x = v i1, y = v j1, z = v j2: c12 ∉ usedCols (v j1) since uB i1 + uB j1 = 7!
    have hc12_not_j1 : c12 ∉ usedCols K L2 c3 f (v j1) := by
      obtain ⟨he01, hf01⟩ := hvcyc i1
      have hU01 := hUnab_union (v i1) (v j1) (hvtight i1) he01 hf01
      have hdisj01 : Disjoint (usedCols K L2 c3 f (v i1)) (usedCols K L2 c3 f (v j1)) := by
        rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
        have hu := card_union_add_card_inter (usedCols K L2 c3 f (v i1)) (usedCols K L2 c3 f (v j1))
        rw [hU01, card_univ, Fintype.card_fin] at hu
        have ha := hB_deg i1; have hb := hB_deg j1; have hu1 := huB_eq i1; have hu2 := huB_eq j1
        change td K (v j1) = 3 at hj1_td3; change 7 + _ = uB i1 + uB j1 at hu; omega
      exact disjoint_left.mp hdisj01 (mem_usedCols_iff.mpr (Or.inr ⟨e12, hvi1_e12, hc12⟩))
    obtain ⟨he01, hf01⟩ := hvcyc i1
    have hU_i1_j2 := (hRecolor (v i1) (v j1) (v j2) (hvtight i1) (hvtight j1) he01 hf01 (he12_eq ▸ e12.2) c12 hfe12 hc12_not_j1).2
    -- Now F(v i1), F(v j1), F(v j2) are 3 pairwise disjoint subsets of Fin 7 of size >= 3 -> kneser_no_C3!
    obtain ⟨he12c, hf12c⟩ := hvcyc j1
    have hidx_j2 : (⟨(j1.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j2 := by
      fin_cases i1 <;> decide
    have he12c' : ({v j1, v j2} : Blk) ∈ L2 := hidx_j2 ▸ he12c
    have hsub12c : (⟨{v j1, v j2}, he12c'⟩ : ↑L2) = ⟨_, he12c⟩ := Subtype.ext (congrArg (fun x => ({v j1, v x} : Blk)) hidx_j2.symm)
    have hf12c' : f ⟨{v j1, v j2}, he12c'⟩ = none := hsub12c.symm ▸ hf12c
    have hU_j1_j2 := hUnab_union (v j1) (v j2) (hvtight j1) he12c' hf12c'
    have hU_i1_j1 := hUnab_union (v i1) (v j1) (hvtight i1) he01 hf01
    let F3 : Fin 3 → Finset (Fin 7) := fun a =>
      match a with
      | ⟨0, _⟩ => univ \ usedCols K L2 c3 f (v i1)
      | ⟨1, _⟩ => univ \ usedCols K L2 c3 f (v j1)
      | ⟨2, _⟩ => univ \ usedCols K L2 c3 f (v j2)
    exact E19H4Absorb.kneser_no_C3 F3
      (fun a => by fin_cases a; exact hF_ge3 i1; exact hF_ge3 j1; exact hF_ge3 j2)
      (fun a => by
        fin_cases a
        · rw [disjoint_left]; intro c h1 h2
          rcases mem_union.mp (hU_i1_j1 ▸ mem_univ c) with ha | hb
          · exact (mem_sdiff.mp h1).2 ha
          · exact (mem_sdiff.mp h2).2 hb
        · rw [disjoint_left]; intro c h1 h2
          rcases mem_union.mp (hU_j1_j2 ▸ mem_univ c) with ha | hb
          · exact (mem_sdiff.mp h1).2 ha
          · exact (mem_sdiff.mp h2).2 hb
        · rw [disjoint_left]; intro c h1 h2
          rcases mem_union.mp (hU_i1_j2 ▸ mem_univ c) with ha | hb
          · exact (mem_sdiff.mp h2).2 ha
          · exact (mem_sdiff.mp h1).2 hb)
  -- Remaining case: m = 4!
  have hm4 : m = 4 := by omega
  subst hm4
  -- Helper lemmas for C_4:
  -- (a) Absorbed chord {v i, v (i+2)} forces uB j = 4 for BOTH cycle neighbors j = i+1, i+3, AND its color is in usedCols (v j)!
  have hChord_col : ∀ (i j : Fin 4), (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) →
      ∀ he : ({v i, v ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩} : Blk) ∈ L2,
      ∀ c : Fin 7, f ⟨_, he⟩ = some c → c ∈ usedCols K L2 c3 f (v j) := by
    intro i j hij he c hfc
    by_contra hnotj
    let k : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
    have hij_edge : ∃ he' : ({v i, v j} : Blk) ∈ L2, f ⟨_, he'⟩ = none := by
      rcases hij with h1 | h1
      · have hj : j = ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hj]; exact hvcyc i
      · have hi : i = ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hi, pair_comm]; exact hvcyc j
    have hjk_edge : ∃ he' : ({v j, v k} : Blk) ∈ L2, f ⟨_, he'⟩ = none := by
      rcases hij with h1 | h1
      · have hj : j = ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        have hk : k = ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> fin_cases j <;> simp [k] at h1 ⊢
        rw [hk]; exact hvcyc j
      · have hi : i = ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        have hj : j = ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> fin_cases j <;> simp [k] at h1 ⊢
        rw [hj, pair_comm]; exact hvcyc k
    obtain ⟨heij, hfij⟩ := hij_edge
    obtain ⟨hejk, hfjk⟩ := hjk_edge
    have hUik := (hRecolor (v i) (v j) (v k) (hvtight i) (hvtight j) heij hfij he c hfc hnotj).2
    have hUij := hUnab_union (v i) (v j) (hvtight i) heij hfij
    have hUjk := hUnab_union (v j) (v k) (hvtight j) hejk hfjk
    let F3 : Fin 3 → Finset (Fin 7) := fun a =>
      match a with
      | ⟨0, _⟩ => univ \ usedCols K L2 c3 f (v i)
      | ⟨1, _⟩ => univ \ usedCols K L2 c3 f (v j)
      | ⟨2, _⟩ => univ \ usedCols K L2 c3 f (v k)
    exact E19H4Absorb.kneser_no_C3 F3
      (fun a => by fin_cases a; exact hF_ge3 i; exact hF_ge3 j; exact hF_ge3 k)
      (fun a => by
        fin_cases a
        · rw [disjoint_left]; intro d h1 h2
          rcases mem_union.mp (hUij ▸ mem_univ d) with ha | hb
          · exact (mem_sdiff.mp h1).2 ha
          · exact (mem_sdiff.mp h2).2 hb
        · rw [disjoint_left]; intro d h1 h2
          rcases mem_union.mp (hUjk ▸ mem_univ d) with ha | hb
          · exact (mem_sdiff.mp h1).2 ha
          · exact (mem_sdiff.mp h2).2 hb
        · rw [disjoint_left]; intro d h1 h2
          rcases mem_union.mp (hUik ▸ mem_univ d) with ha | hb
          · exact (mem_sdiff.mp h2).2 ha
          · exact (mem_sdiff.mp h1).2 hb)
  -- (b) Unabsorbed edge {v i, r} and {v j, r} (adj i, j) gives td r + ac r ≥ 14 - uB i - uB j!
  have hUnab_pair_R : ∀ (r : Pt) (i j : Fin 4), (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) →
      (∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) →
      (∃ he : ({v j, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) →
      14 - uB i - uB j ≤ td K r + ac L2 f r := by
    intro r i j hij ⟨hei, hfi⟩ ⟨hej, hfj⟩
    have hUi := hUnab_union (v i) r (hvtight i) hei hfi
    have hUj := hUnab_union (v j) r (hvtight j) hej hfj
    have hUij : usedCols K L2 c3 f (v i) ∪ usedCols K L2 c3 f (v j) = univ := by
      rcases hij with h1 | h1
      · have hj : j = ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hj]; obtain ⟨he, hfe⟩ := hvcyc i; exact hUnab_union (v i) _ (hvtight i) he hfe
      · have hi : i = ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hi, union_comm]; obtain ⟨he, hfe⟩ := hvcyc j; exact hUnab_union (v j) _ (hvtight j) he hfe
    have hsub : (univ \ usedCols K L2 c3 f (v i)) ∪ (univ \ usedCols K L2 c3 f (v j)) ⊆ usedCols K L2 c3 f r := by
      intro c hc; rcases mem_union.mp hc with h1 | h2
      · exact (mem_union.mp (hUi ▸ mem_univ c)).resolve_left (mem_sdiff.mp h1).2
      · exact (mem_union.mp (hUj ▸ mem_univ c)).resolve_left (mem_sdiff.mp h2).2
    have hdisj : Disjoint (univ \ usedCols K L2 c3 f (v i)) (univ \ usedCols K L2 c3 f (v j)) := by
      rw [disjoint_left]; intro c h1 h2
      rcases mem_union.mp (hUij ▸ mem_univ c) with ha | hb
      · exact (mem_sdiff.mp h1).2 ha
      · exact (mem_sdiff.mp h2).2 hb
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, card_usedCols hc3 hf r] at hle
    change (7 - uB i) + (7 - uB j) ≤ _ at hle; omega
  -- (c) Absorbed {v i, r} of col c ∉ usedCols (v j) (j adj i) gives prot r, AND if {v j, r} unabsorbed then td r + ac r ≥ 14 - uB i - uB j!
  have hAb_notj_R : ∀ (r : Pt) (i j : Fin 4), (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) →
      ∀ he : ({v i, r} : Blk) ∈ L2, ∀ c : Fin 7, f ⟨_, he⟩ = some c → c ∉ usedCols K L2 c3 f (v j) →
      4 ≤ pd L2 r - ac L2 f r ∧
      ((∃ he' : ({v j, r} : Blk) ∈ L2, f ⟨_, he'⟩ = none) → 14 - uB i - uB j ≤ td K r + ac L2 f r) := by
    intro r i j hij he c hfc hnotj
    have hij_edge : ∃ he' : ({v i, v j} : Blk) ∈ L2, f ⟨_, he'⟩ = none := by
      rcases hij with h1 | h1
      · have hj : j = ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hj]; exact hvcyc i
      · have hi : i = ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hi, pair_comm]; exact hvcyc j
    obtain ⟨heij, hfij⟩ := hij_edge
    obtain ⟨hprot, hUir⟩ := hRecolor (v i) (v j) r (hvtight i) (hvtight j) heij hfij he c hfc hnotj
    refine ⟨hprot, fun ⟨hej, hfj⟩ => ?_⟩
    have hUj := hUnab_union (v j) r (hvtight j) hej hfj
    have hUij := hUnab_union (v i) (v j) (hvtight i) heij hfij
    have hsub : (univ \ usedCols K L2 c3 f (v i)) ∪ (univ \ usedCols K L2 c3 f (v j)) ⊆ usedCols K L2 c3 f r := by
      intro d hd; rcases mem_union.mp hd with h1 | h2
      · exact (mem_union.mp (hUir ▸ mem_univ d)).resolve_left (mem_sdiff.mp h1).2
      · exact (mem_union.mp (hUj ▸ mem_univ d)).resolve_left (mem_sdiff.mp h2).2
    have hdisj : Disjoint (univ \ usedCols K L2 c3 f (v i)) (univ \ usedCols K L2 c3 f (v j)) := by
      rw [disjoint_left]; intro d h1 h2
      rcases mem_union.mp (hUij ▸ mem_univ d) with ha | hb
      · exact (mem_sdiff.mp h1).2 ha
      · exact (mem_sdiff.mp h2).2 hb
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, card_usedCols hc3 hf r] at hle
    change (7 - uB i) + (7 - uB j) ≤ _ at hle; omega
  -- (d) Basic td + dB ≤ 6 for EVERY r ∈ R!
  have htd_add_dB_le6 : ∀ r ∈ R, td K r + dB r ≤ 6 := fun r hr => by
    have hbr := hbud r; have hdbr := hdB_le_pd_sub_ac r hr
    have hac_le : ac L2 f r ≤ pd L2 r := card_le_card_of_injOn (fun e : ↑L2 => e.1)
      (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩) (fun _ _ _ _ h => Subtype.ext h)
    have hdB_le4 : dB r ≤ 4 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    have htdr2 := htd2 r
    -- Only possible violations: (td=4, dB=3) or (td=3, dB=4) — both have dB >= 3, hence contain an adjacent pair in C_4, forcing td + ac >= 6!
    by_cases hge3 : 3 ≤ dB r
    · have hex_adj : ∃ i : Fin 4,
          (∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) ∧
          (∃ he : ({v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by
        let S := univ.filter fun i : Fin 4 => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none
        by_contra hno; push Not at hno
        have h01 : ¬ (0 ∈ S ∧ 1 ∈ S) := fun ⟨h0, h1⟩ => by
          obtain ⟨he1, hf1⟩ := (mem_filter.mp h1).2; exact hno 0 (mem_filter.mp h0).2 he1 hf1
        have h23 : ¬ (2 ∈ S ∧ 3 ∈ S) := fun ⟨h2, h3'⟩ => by
          obtain ⟨he3, hf3⟩ := (mem_filter.mp h3').2; exact hno 2 (mem_filter.mp h2).2 he3 hf3
        have hS_le2 : S.card ≤ 2 := by
          have hsub : S ⊆ ({0, 1} : Finset (Fin 4)) ∪ ({2, 3} : Finset (Fin 4)) := fun x _ => by fin_cases x <;> decide
          have hc : S.card = (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := by
            rw [← card_union_of_disjoint (by rw [disjoint_left]; intro x h1 h2; have hx1 := (mem_inter.mp h1).2; have hx2 := (mem_inter.mp h2).2; fin_cases x <;> simp at hx1 hx2)]
            congr 1; ext x; simp only [mem_union, mem_inter]; constructor
            · intro hx; have := hsub hx; rcases mem_union.mp this with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hle1 : (S ∩ {0, 1}).card ≤ 1 := by
            by_contra hgt; have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := S) (s₂ := {0, 1})) (by rw [card_pair (by decide)]; omega)
            exact h01 ⟨(mem_inter.mp (heq.symm ▸ mem_insert_self 0 {1})).1, (mem_inter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self 1))).1⟩
          have hle2 : (S ∩ {2, 3}).card ≤ 1 := by
            by_contra hgt; have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := S) (s₂ := {2, 3})) (by rw [card_pair (by decide)]; omega)
            exact h23 ⟨(mem_inter.mp (heq.symm ▸ mem_insert_self 2 {3})).1, (mem_inter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self 3))).1⟩
          omega
        change S.card ≥ 3 at hge3; omega
      obtain ⟨i, hi, hi1⟩ := hex_adj
      have hu6 := hUnab_pair_R r i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ (Or.inl rfl) hi hi1
      have hui := (hB_deg i).2.2.2.2; have hui1 := (hB_deg ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩).2.2.2.2
      omega
    · omega
  -- Helper: absorbed B-R edge count aB_S r for any subset S ⊆ Fin 4, and its sum!
  let abEdge : Fin 4 → Pt → Prop := fun i r => ∃ he : ({v i, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome
  let aB_on : Finset (Fin 4) → Pt → ℕ := fun S r => (S.filter fun i => abEdge i r).card
  have haB_le_acR : ∀ (S : Finset (Fin 4)) (r : Pt), aB_on S r ≤ ac L2 f r := fun S r => by
    refine card_le_card_of_injOn (fun i =>
      if h : abEdge i r then ⟨{v i, r}, h.choose⟩
      else ⟨{v 0, v 1}, (hvcyc 0).choose⟩) ?_ ?_
    · intro i hi
      have h : abEdge i r := (mem_filter.mp hi).2
      simp only [dif_pos h]
      exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self r), h.choose_spec⟩
    · intro i1 h1 i2 h2 heq
      have hh1 : abEdge i1 r := (mem_filter.mp h1).2; have hh2 : abEdge i2 r := (mem_filter.mp h2).2
      simp only [dif_pos hh1, dif_pos hh2] at heq
      have hset : ({v i1, r} : Blk) = {v i2, r} := congrArg Subtype.val heq
      have hne : v i1 ≠ r := fun h => by have hc2 := h2L2 _ hh1.choose; rw [h] at hc2; simp at hc2
      have hin : v i1 ∈ ({v i2, r} : Blk) := hset ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h | h; exact hvinj h; exact absurd (mem_singleton.mp h) hne
  have hdB_add_aB_le : ∀ (S : Finset (Fin 4)) (r : Pt),
      (S.filter fun i => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card + aB_on S r ≤ S.card := fun S r => by
    have hdisj : Disjoint (S.filter fun i => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none)
        (S.filter fun i => abEdge i r) := by
      rw [disjoint_left]; intro i h1 h2
      obtain ⟨_, he1, hnone⟩ := mem_filter.mp h1
      obtain ⟨_, he2, hsome⟩ := mem_filter.mp h2
      rw [hnone] at hsome; simp at hsome
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Absorbed edges from v i go EITHER to R OR to the opposite chord v (i+2)!
  let ch : Fin 4 → ℕ := fun i => if abEdge i (v ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩) then 1 else 0
  have haB_sum_i : ∀ i : Fin 4, (R.filter fun r => abEdge i r).card + ch i = ac L2 f (v i) := by
    intro i
    let opp : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
    let prev_i : Fin 4 := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
    let next_i : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let T_all : Finset Pt := univ.filter fun x => abEdge i x
    have hTall_card : T_all.card = ac L2 f (v i) :=
      card_bij (fun x hx => ⟨{v i, x}, (mem_filter.mp hx).2.choose⟩)
        (fun x hx => mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, (mem_filter.mp hx).2.choose_spec⟩)
        (fun x1 h1 x2 h2 heq => by
          have hset : ({v i, x1} : Blk) = {v i, x2} := congrArg Subtype.val heq
          have hx1ne : x1 ≠ v i := fun h => by have hc2 := h2L2 _ (mem_filter.mp h1).2.choose; rw [h] at hc2; simp at hc2
          have hin : x1 ∈ ({v i, x2} : Blk) := hset ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hin with h | h; exact absurd h hx1ne; exact mem_singleton.mp h)
        (fun e he => by
          obtain ⟨_, hvi, hsome⟩ := mem_filter.mp he
          obtain ⟨x, _, he_eq⟩ := pair_other (h2L2 _ e.2) hvi
          have hsub : (⟨{v i, x}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
          exact ⟨x, mem_filter.mpr ⟨mem_univ _, he_eq ▸ e.2, hsub.symm ▸ hsome⟩, hsub⟩)
    have hnot_next : ¬ abEdge i (v next_i) := fun ⟨he, hsome⟩ => by
      obtain ⟨he', hnone⟩ := hvcyc i; rw [hnone] at hsome; simp at hsome
    have hnot_prev : ¬ abEdge i (v prev_i) := fun ⟨he, hsome⟩ => by
      obtain ⟨he', hnone⟩ := hvcyc prev_i
      have hi' : (⟨(prev_i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i := by fin_cases i <;> decide
      have heq : ({v prev_i, v ⟨(prev_i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Blk) = {v i, v prev_i} := by
        rw [hi', pair_comm]
      have hsub : (⟨{v i, v prev_i}, he⟩ : ↑L2) = ⟨_, he'⟩ := Subtype.ext heq.symm
      rw [hsub, hnone] at hsome; simp at hsome
    have hTall_B : T_all ∩ B = if abEdge i (v opp) then {v opp} else ∅ := by
      ext x; simp only [T_all, B, mem_inter, mem_filter, mem_univ, true_and, mem_image]
      split_ifs with hab
      · simp only [mem_singleton]
        constructor
        · rintro ⟨habj, j, rfl⟩
          have hji : j ≠ i := fun h => by
            obtain ⟨he, _⟩ := habj; rw [h] at he; have hc2 := h2L2 _ he; simp at hc2
          have hj_ne_next : j ≠ next_i := fun h => hnot_next (h ▸ habj)
          have hj_ne_prev : j ≠ prev_i := fun h => hnot_prev (h ▸ habj)
          have hjopp : j = opp := by fin_cases i <;> fin_cases j <;> simp [opp, next_i, prev_i] at hji hj_ne_next hj_ne_prev ⊢
          rw [hjopp]
        · intro hx; rw [hx]; exact ⟨hab, opp, rfl⟩
      · simp only [notMem_empty, iff_false]; rintro ⟨habj, j, rfl⟩
        have hji : j ≠ i := fun h => by
          obtain ⟨he, _⟩ := habj; rw [h] at he; have hc2 := h2L2 _ he; simp at hc2
        have hj_ne_next : j ≠ next_i := fun h => hnot_next (h ▸ habj)
        have hj_ne_prev : j ≠ prev_i := fun h => hnot_prev (h ▸ habj)
        have hjopp : j = opp := by fin_cases i <;> fin_cases j <;> simp [opp, next_i, prev_i] at hji hj_ne_next hj_ne_prev ⊢
        exact hab (hjopp ▸ habj)
    have hR_filt : (R.filter fun r => abEdge i r) = T_all \ B := by
      ext x; simp only [R, T_all, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    rw [hR_filt]
    have hs := card_sdiff_add_card_inter T_all B
    rw [hTall_card, hTall_B] at hs
    dsimp only [ch]; split_ifs at hs ⊢ <;> simp at hs <;> omega
  have haB_sum_S : ∀ S : Finset (Fin 4), (∑ r ∈ R, aB_on S r) + (∑ i ∈ S, ch i) = ∑ i ∈ S, ac L2 f (v i) := fun S => by
    have h1 : ∑ r ∈ R, aB_on S r = ∑ i ∈ S, (R.filter fun r => abEdge i r).card := by
      calc ∑ r ∈ R, aB_on S r = ∑ r ∈ R, ∑ i ∈ S, if abEdge i r then 1 else 0 :=
              sum_congr rfl fun _ _ => by dsimp only [aB_on]; rw [← card_filter]
        _ = ∑ i ∈ S, ∑ r ∈ R, if abEdge i r then 1 else 0 := sum_comm
        _ = ∑ i ∈ S, (R.filter fun r => abEdge i r).card := sum_congr rfl fun _ _ => by rw [← card_filter]
    rw [h1, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => haB_sum_i i
  -- Cost bound: for any (i, j) adjacent on C_4, # of r ∈ R with col(ab(i, r)) ∈ usedCols (v j) plus ch i ≤ uB i + uB j - 7!
  let inUJ : Fin 4 → Fin 4 → Pt → Prop := fun i j r =>
    ∃ he : ({v i, r} : Blk) ∈ L2, ∃ c : Fin 7, f ⟨_, he⟩ = some c ∧ c ∈ usedCols K L2 c3 f (v j)
  have hinUJ_cap : ∀ (i j : Fin 4), (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) →
      (R.filter fun r => inUJ i j r).card + ch i ≤ uB i + uB j - 7 := by
    intro i j hij
    let S_in := R.filter fun r => inUJ i j r
    have hUij : usedCols K L2 c3 f (v i) ∪ usedCols K L2 c3 f (v j) = univ := by
      rcases hij with h1 | h1
      · have hj : j = ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hj]; obtain ⟨he, hfe⟩ := hvcyc i; exact hUnab_union (v i) _ (hvtight i) he hfe
      · have hi : i = ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
        rw [hi, union_comm]; obtain ⟨he, hfe⟩ := hvcyc j; exact hUnab_union (v j) _ (hvtight j) he hfe
    have hinter_card : (usedCols K L2 c3 f (v i) ∩ usedCols K L2 c3 f (v j)).card = uB i + uB j - 7 := by
      have hu := card_union_add_card_inter (usedCols K L2 c3 f (v i)) (usedCols K L2 c3 f (v j))
      rw [hUij, card_univ, Fintype.card_fin] at hu; change 7 + _ = uB i + uB j at hu; omega
    let opp : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
    let T_col : Finset Pt := if abEdge i (v opp) then insert (v opp) S_in else S_in
    have hT_card : T_col.card = S_in.card + ch i := by
      dsimp only [T_col, ch]
      split_ifs with h
      · have hnot : v opp ∉ S_in := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 (mem_image.mpr ⟨opp, mem_univ _, rfl⟩)
        rw [card_insert_of_notMem hnot]
      · omega
    rw [← hT_card, ← hinter_card]
    refine card_le_card_of_injOn (fun x =>
      if h : abEdge i x then (f ⟨{v i, x}, h.choose⟩).get h.choose_spec else 0) ?_ ?_
    · intro x hx
      have hx_ab : abEdge i x := by
        dsimp only [T_col] at hx; split_ifs at hx with hab
        · rcases mem_insert.mp hx with rfl | hS
          · exact hab
          · obtain ⟨he, c, hfc, _⟩ := (mem_filter.mp hS).2; exact ⟨he, by simp [hfc]⟩
        · obtain ⟨he, c, hfc, _⟩ := (mem_filter.mp hx).2; exact ⟨he, by simp [hfc]⟩
      simp only [dif_pos hx_ab]
      set c := (f ⟨{v i, x}, hx_ab.choose⟩).get hx_ab.choose_spec
      have hfc : f ⟨{v i, x}, hx_ab.choose⟩ = some c := (Option.some_get hx_ab.choose_spec).symm
      refine mem_inter.mpr ⟨mem_usedCols_iff.mpr (Or.inr ⟨⟨{v i, x}, hx_ab.choose⟩, mem_insert_self _ _, hfc⟩), ?_⟩
      dsimp only [T_col] at hx; split_ifs at hx with hab
      · rcases mem_insert.mp hx with rfl | hS
        · exact hChord_col i j hij hx_ab.choose c hfc
        · obtain ⟨he', c', hfc', hc'j⟩ := (mem_filter.mp hS).2
          rw [hfc'] at hfc; exact Option.some.inj hfc ▸ hc'j
      · obtain ⟨he', c', hfc', hc'j⟩ := (mem_filter.mp hx).2
        rw [hfc'] at hfc; exact Option.some.inj hfc ▸ hc'j
    · intro x1 h1 x2 h2 heq
      have hx1 : abEdge i x1 := by
        dsimp only [T_col] at h1; split_ifs at h1 with hab
        · rcases mem_insert.mp h1 with rfl | hS; exact hab; obtain ⟨he, c, hfc, _⟩ := (mem_filter.mp hS).2; exact ⟨he, by simp [hfc]⟩
        · obtain ⟨he, c, hfc, _⟩ := (mem_filter.mp h1).2; exact ⟨he, by simp [hfc]⟩
      have hx2 : abEdge i x2 := by
        dsimp only [T_col] at h2; split_ifs at h2 with hab
        · rcases mem_insert.mp h2 with rfl | hS; exact hab; obtain ⟨he, c, hfc, _⟩ := (mem_filter.mp hS).2; exact ⟨he, by simp [hfc]⟩
        · obtain ⟨he, c, hfc, _⟩ := (mem_filter.mp h2).2; exact ⟨he, by simp [hfc]⟩
      simp only [dif_pos hx1, dif_pos hx2] at heq
      have he_eq : (⟨{v i, x1}, hx1.choose⟩ : ↑L2) = ⟨{v i, x2}, hx2.choose⟩ := by
        by_contra hne
        exact disjoint_left.mp (hf.1 _ _ hne _ (Option.some_get hx1.choose_spec).symm (heq ▸ (Option.some_get hx2.choose_spec).symm))
          (mem_insert_self _ _) (mem_insert_self _ _)
      have hset : ({v i, x1} : Blk) = {v i, x2} := congrArg Subtype.val he_eq
      have hx1ne : x1 ≠ v i := fun h => by have hc2 := h2L2 _ hx1.choose; rw [h] at hc2; simp at hc2
      have hin : x1 ∈ ({v i, x2} : Blk) := hset ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hin with h | h; exact absurd h hx1ne; exact mem_singleton.mp h
  -- Now split on the number of i : Fin 4 with uB i = 3 (0, 1, or 2)!
  let U3 : Finset (Fin 4) := univ.filter fun i => uB i = 3
  have hU3_le2 : U3.card ≤ 2 := by
    by_contra hgt
    have h0 := huB_adj 0; have h2 := huB_adj 2
    have e0 : (⟨((0 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 := rfl
    have e2 : (⟨((2 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 := rfl
    rw [e0] at h0; rw [e2] at h2
    have hU3_le4 : U3.card ≤ 4 := (card_le_univ U3).trans (by rw [Fintype.card_fin])
    have hsum : ∑ i : Fin 4, uB i ≤ 13 := by
      have h1 : ∑ i ∈ U3, uB i = 3 * U3.card := by rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, smul_eq_mul, mul_comm]
      have h2' : ∑ i ∈ univ \ U3, uB i ≤ 4 * (4 - U3.card) := by
        calc _ ≤ ∑ _ ∈ univ \ U3, 4 := sum_le_sum fun i _ => (hB_deg i).2.2.2.2
          _ = 4 * (4 - U3.card) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, mul_comm]
      have hs : ∑ i : Fin 4, uB i = (∑ i ∈ U3, uB i) + ∑ i ∈ univ \ U3, uB i := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _)]
      omega
    rw [Fin.sum_univ_four] at hsum; omega
  by_cases hU3_2 : U3.card = 2
  · -- Case [3, 4, 3, 4]: pick i0 ∈ U3, then i2 = (i0+2)%4 ∈ U3, i1 = (i0+1)%4, i3 = (i0+3)%4 have uB = 4, ac = 2, ch = 0!
    have hex0 : ∃ i0 : Fin 4, uB i0 = 3 ∧ uB ⟨(i0.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩ = 3 ∧
        uB ⟨(i0.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ = 4 ∧ uB ⟨(i0.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ = 4 := by
      have h0l := (hB_deg 0).2.2.2.1; have h0u := (hB_deg 0).2.2.2.2
      have h1l := (hB_deg 1).2.2.2.1; have h1u := (hB_deg 1).2.2.2.2
      have h2l := (hB_deg 2).2.2.2.1; have h2u := (hB_deg 2).2.2.2.2
      have h3l := (hB_deg 3).2.2.2.1; have h3u := (hB_deg 3).2.2.2.2
      have a0 := huB_adj 0; have a1 := huB_adj 1; have a2 := huB_adj 2; have a3 := huB_adj 3
      have e0 : (⟨((0 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 := rfl
      have e1 : (⟨((1 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 := rfl
      have e2 : (⟨((2 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 := rfl
      have e3 : (⟨((3 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := rfl
      rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
      by_cases h03 : uB 0 = 3
      · have h14 : uB 1 = 4 := by omega
        have h34 : uB 3 = 4 := by omega
        have h23 : uB 2 = 3 := by
          by_contra h24
          have hU3_eq : U3 = {0} := by
            ext x; simp only [U3, mem_filter, mem_univ, true_and, mem_singleton]
            fin_cases x <;> simp [h03, h14, h24, h34]
          rw [hU3_eq, card_singleton] at hU3_2; omega
        exact ⟨0, h03, h23, h14, h34⟩
      · have h04 : uB 0 = 4 := by omega
        by_cases h13 : uB 1 = 3
        · have h24 : uB 2 = 4 := by omega
          have h33 : uB 3 = 3 := by
            by_contra h34
            have hU3_eq : U3 = {1} := by
              ext x; simp only [U3, mem_filter, mem_univ, true_and, mem_singleton]
              fin_cases x <;> simp [h04, h13, h24, h34]
            rw [hU3_eq, card_singleton] at hU3_2; omega
          exact ⟨1, h13, h33, h24, h04⟩
        · exfalso
          have hsub : U3 ⊆ {2, 3} := fun x hx => by
            have hx3 := (mem_filter.mp hx).2
            fin_cases x <;> simp [h04, h13] at hx3 ⊢
          have heq := eq_of_subset_of_card_le hsub (by rw [card_pair (by decide), hU3_2])
          have h2in : (2 : Fin 4) ∈ U3 := heq.symm ▸ mem_insert_self 2 {3}
          have h3in : (3 : Fin 4) ∈ U3 := heq.symm ▸ mem_insert_of_mem (mem_singleton_self 3)
          have h23 : uB 2 = 3 := (mem_filter.mp h2in).2
          have h33 : uB 3 = 3 := (mem_filter.mp h3in).2
          omega
    obtain ⟨i0, hi0_3, hi2_3, hi1_4, hi3_4⟩ := hex0
    let i1 : Fin 4 := ⟨(i0.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let i2 : Fin 4 := ⟨(i0.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
    let i3 : Fin 4 := ⟨(i0.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
    let S13 : Finset (Fin 4) := {i1, i3}
    have hi13_ne : i1 ≠ i3 := by fin_cases i0 <;> decide
    change uB i2 = 3 at hi2_3; change uB i1 = 4 at hi1_4; change uB i3 = 4 at hi3_4
    have hsumB_10 : ∑ i : Fin 4, td K (v i) ≤ 10 := by
      have h0 := hB_deg i0; have h1 := hB_deg i1; have h2 := hB_deg i2; have h3' := hB_deg i3
      have u0 := huB_eq i0; have u1 := huB_eq i1; have u2 := huB_eq i2; have u3 := huB_eq i3
      have hperm : (univ : Finset (Fin 4)) = {i0, i1, i2, i3} := by fin_cases i0 <;> decide
      have hsum4 : ∑ i : Fin 4, td K (v i) = td K (v i0) + td K (v i1) + td K (v i2) + td K (v i3) := by
        fin_cases i0
        · change ∑ i : Fin 4, td K (v i) = td K (v 0) + td K (v 1) + td K (v 2) + td K (v 3); rw [Fin.sum_univ_four]
        · change ∑ i : Fin 4, td K (v i) = td K (v 1) + td K (v 2) + td K (v 3) + td K (v 0); rw [Fin.sum_univ_four]; omega
        · change ∑ i : Fin 4, td K (v i) = td K (v 2) + td K (v 3) + td K (v 0) + td K (v 1); rw [Fin.sum_univ_four]; omega
        · change ∑ i : Fin 4, td K (v i) = td K (v 3) + td K (v 0) + td K (v 1) + td K (v 2); rw [Fin.sum_univ_four]; omega
      omega
    -- ch i1 = 0 and ch i3 = 0 (since uB i1 + uB i0 - 7 = 0!)
    have hch1 : ch i1 = 0 := by have := hinUJ_cap i1 i0 (Or.inr rfl); omega
    have hch3 : ch i3 = 0 := by
      have hij : i0.1 = (i3.1 + 1) % 4 := by fin_cases i0 <;> decide
      have := hinUJ_cap i3 i0 (Or.inl hij); omega
    have hsum_aB13 : ∑ r ∈ R, aB_on S13 r = 4 := by
      have h := haB_sum_S S13
      rw [sum_pair hi13_ne, sum_pair hi13_ne, hch1, hch3] at h
      have h1 := hB_deg i1; have h3' := hB_deg i3; have u1 := huB_eq i1; have u3 := huB_eq i3
      omega
    -- Per-vertex inequality: td r + dB r + 2 * aB_on S13 r ≤ 6!
    have hperR : ∀ r ∈ R, td K r + dB r + 2 * aB_on S13 r ≤ 6 := fun r hr => by
      by_cases ha0 : aB_on S13 r = 0
      · rw [ha0]; have := htd_add_dB_le6 r hr; omega
      · obtain ⟨ia, hia⟩ := card_pos.mp (Nat.pos_of_ne_zero ha0)
        obtain ⟨hiaS, he_a, hs_a⟩ := mem_filter.mp hia
        obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.mp hs_a
        have ha_adj0 : i0.1 = (ia.1 + 1) % 4 ∨ ia.1 = (i0.1 + 1) % 4 := by
          rcases mem_insert.mp hiaS with rfl | h'
          · exact Or.inr rfl
          · rw [mem_singleton.mp h']; exact Or.inl (by fin_cases i0 <;> decide)
        have ha_adj2 : i2.1 = (ia.1 + 1) % 4 ∨ ia.1 = (i2.1 + 1) % 4 := by
          rcases mem_insert.mp hiaS with rfl | h'
          · exact Or.inl (by fin_cases i0 <;> decide)
          · rw [mem_singleton.mp h']; exact Or.inr (by fin_cases i0 <;> decide)
        have hnot0 : ca ∉ usedCols K L2 c3 f (v i0) := fun h => by
          have := hinUJ_cap ia i0 ha_adj0
          have hpos : 1 ≤ (R.filter fun x => inUJ ia i0 x).card := card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, he_a, ca, hca, h⟩⟩
          have huia : uB ia = 4 := by rcases mem_insert.mp hiaS with rfl | h'; exact hi1_4; rw [mem_singleton.mp h']; exact hi3_4
          omega
        have hnot2 : ca ∉ usedCols K L2 c3 f (v i2) := fun h => by
          have := hinUJ_cap ia i2 ha_adj2
          have hpos : 1 ≤ (R.filter fun x => inUJ ia i2 x).card := card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, he_a, ca, hca, h⟩⟩
          have huia : uB ia = 4 := by rcases mem_insert.mp hiaS with rfl | h'; exact hi1_4; rw [mem_singleton.mp h']; exact hi3_4
          omega
        obtain ⟨hprot, hif0⟩ := hAb_notj_R r ia i0 ha_adj0 he_a ca hca hnot0
        obtain ⟨_, hif2⟩ := hAb_notj_R r ia i2 ha_adj2 he_a ca hca hnot2
        have hbr := hbud r; have htdr2 := htd2 r
        have haB_le_ac := haB_le_acR S13 r
        have h2td_ac : 2 * td K r + ac L2 f r ≤ 7 := by omega
        have huia : uB ia = 4 := by rcases mem_insert.mp hiaS with rfl | h'; exact hi1_4; rw [mem_singleton.mp h']; exact hi3_4
        -- Neither i0 nor i2 can be unabsorbed-adjacent to r (else td + ac >= 7, contradicting 2*td + ac <= 7 and td >= 2)!
        have hno_u0 : ¬ ∃ he : ({v i0, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun h => by
          have := hif0 h; omega
        have hno_u2 : ¬ ∃ he : ({v i2, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun h => by
          have := hif2 h; omega
        have hdB_sub_S13 : dB r ≤ (S13.filter fun i => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := by
          refine card_le_card fun i hi => mem_filter.mpr ⟨?_, (mem_filter.mp hi).2⟩
          have hne0 : i ≠ i0 := fun h => hno_u0 (h ▸ (mem_filter.mp hi).2)
          have hne2 : i ≠ i2 := fun h => hno_u2 (h ▸ (mem_filter.mp hi).2)
          fin_cases i0 <;> fin_cases i <;> simp [S13, i1, i2, i3] at hne0 hne2 ⊢
        have hd_add_a := hdB_add_aB_le S13 r
        rw [card_pair hi13_ne] at hd_add_a
        omega
    -- Sum hperR over all 8 vertices of R: 29 + 12 + 8 = 49 ≤ 48!
    have hsum_R : (∑ r ∈ R, td K r) + (∑ r ∈ R, dB r) + 2 * (∑ r ∈ R, aB_on S13 r) ≤ 48 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      calc ∑ r ∈ R, (td K r + dB r + 2 * aB_on S13 r) ≤ ∑ _ ∈ R, 6 := sum_le_sum hperR
        _ = 48 := by rw [sum_const, smul_eq_mul, hR_card]
    omega
  by_cases hU3_1 : U3.card = 1
  · -- Case [3, 4, 4, 4]: pick i0 with uB i0 = 3; i1, i2, i3 have uB = 4!
    obtain ⟨i0, hi0eq⟩ := card_eq_one.mp hU3_1
    have hi0in : i0 ∈ U3 := hi0eq ▸ mem_singleton_self i0
    have hi0_3 : uB i0 = 3 := (mem_filter.mp hi0in).2
    let i1 : Fin 4 := ⟨(i0.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let i2 : Fin 4 := ⟨(i0.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
    let i3 : Fin 4 := ⟨(i0.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
    have h4_ne : ∀ i : Fin 4, i ≠ i0 → uB i = 4 := fun i hne => by
      have hnot : i ∉ U3 := fun hm => hne (mem_singleton.mp (hi0eq ▸ hm))
      have h1 := (hB_deg i).2.2.2.1; have h2 := (hB_deg i).2.2.2.2
      have : uB i ≠ 3 := fun h3' => hnot (mem_filter.mpr ⟨mem_univ _, h3'⟩)
      omega
    have hi1_4 : uB i1 = 4 := h4_ne i1 (by fin_cases i0 <;> decide)
    have hi2_4 : uB i2 = 4 := h4_ne i2 (by fin_cases i0 <;> decide)
    have hi3_4 : uB i3 = 4 := h4_ne i3 (by fin_cases i0 <;> decide)
    let S13 : Finset (Fin 4) := {i1, i3}
    have hi13_ne : i1 ≠ i3 := by fin_cases i0 <;> decide
    have hsumB_9 : ∑ i : Fin 4, td K (v i) ≤ 9 := by
      have h0 := hB_deg i0; have h1 := hB_deg i1; have h2 := hB_deg i2; have h3' := hB_deg i3
      have u0 := huB_eq i0; have u1 := huB_eq i1; have u2 := huB_eq i2; have u3 := huB_eq i3
      have hsum4 : ∑ i : Fin 4, td K (v i) = td K (v i0) + td K (v i1) + td K (v i2) + td K (v i3) := by
        fin_cases i0
        · change ∑ i : Fin 4, td K (v i) = td K (v 0) + td K (v 1) + td K (v 2) + td K (v 3); rw [Fin.sum_univ_four]
        · change ∑ i : Fin 4, td K (v i) = td K (v 1) + td K (v 2) + td K (v 3) + td K (v 0); rw [Fin.sum_univ_four]; omega
        · change ∑ i : Fin 4, td K (v i) = td K (v 2) + td K (v 3) + td K (v 0) + td K (v 1); rw [Fin.sum_univ_four]; omega
        · change ∑ i : Fin 4, td K (v i) = td K (v 3) + td K (v 0) + td K (v 1) + td K (v 2); rw [Fin.sum_univ_four]; omega
      omega
    have hch1 : ch i1 = 0 := by have := hinUJ_cap i1 i0 (Or.inr rfl); omega
    have hch3 : ch i3 = 0 := by
      have hij : i0.1 = (i3.1 + 1) % 4 := by fin_cases i0 <;> decide
      have := hinUJ_cap i3 i0 (Or.inl hij); omega
    have hsum_aB13 : ∑ r ∈ R, aB_on S13 r = 4 := by
      have h := haB_sum_S S13
      rw [sum_pair hi13_ne, sum_pair hi13_ne, hch1, hch3] at h
      have h1 := hB_deg i1; have h3' := hB_deg i3; have u1 := huB_eq i1; have u3 := huB_eq i3
      omega
    let c13 : Pt → ℕ := fun r => (S13.filter fun i => inUJ i i2 r).card
    have hsum_c13 : ∑ r ∈ R, c13 r ≤ 2 := by
      have hswap : ∑ r ∈ R, c13 r = ∑ i ∈ S13, (R.filter fun r => inUJ i i2 r).card := by
        calc ∑ r ∈ R, c13 r = ∑ r ∈ R, ∑ i ∈ S13, if inUJ i i2 r then 1 else 0 :=
                sum_congr rfl fun _ _ => by dsimp only [c13]; rw [← card_filter]
          _ = ∑ i ∈ S13, ∑ r ∈ R, if inUJ i i2 r then 1 else 0 := sum_comm
          _ = ∑ i ∈ S13, (R.filter fun r => inUJ i i2 r).card := sum_congr rfl fun _ _ => by rw [← card_filter]
      rw [hswap, sum_pair hi13_ne]
      have h1 := hinUJ_cap i1 i2 (Or.inl (by fin_cases i0 <;> decide))
      have h3' := hinUJ_cap i3 i2 (Or.inr (by fin_cases i0 <;> decide))
      omega
    -- Per-vertex inequality: 2*td r + 2*dB r + 4*aB_on S13 r ≤ 12 + c13 r!
    have hperR : ∀ r ∈ R, 2 * td K r + 2 * dB r + 4 * aB_on S13 r ≤ 12 + c13 r := fun r hr => by
      by_cases ha0 : aB_on S13 r = 0
      · rw [ha0]; have := htd_add_dB_le6 r hr; omega
      · obtain ⟨ia, hia⟩ := card_pos.mp (Nat.pos_of_ne_zero ha0)
        obtain ⟨hiaS, he_a, hs_a⟩ := mem_filter.mp hia
        obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.mp hs_a
        have ha_adj0 : i0.1 = (ia.1 + 1) % 4 ∨ ia.1 = (i0.1 + 1) % 4 := by
          rcases mem_insert.mp hiaS with rfl | h'
          · exact Or.inr rfl
          · rw [mem_singleton.mp h']; exact Or.inl (by fin_cases i0 <;> decide)
        have hnot0 : ca ∉ usedCols K L2 c3 f (v i0) := fun h => by
          have := hinUJ_cap ia i0 ha_adj0
          have hpos : 1 ≤ (R.filter fun x => inUJ ia i0 x).card := card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, he_a, ca, hca, h⟩⟩
          have huia : uB ia = 4 := by rcases mem_insert.mp hiaS with rfl | h'; exact hi1_4; rw [mem_singleton.mp h']; exact hi3_4
          omega
        obtain ⟨hprot, hif0⟩ := hAb_notj_R r ia i0 ha_adj0 he_a ca hca hnot0
        have hbr := hbud r; have htdr2 := htd2 r
        have haB_le_ac := haB_le_acR S13 r
        have h2td_ac : 2 * td K r + ac L2 f r ≤ 7 := by omega
        have huia : uB ia = 4 := by rcases mem_insert.mp hiaS with rfl | h'; exact hi1_4; rw [mem_singleton.mp h']; exact hi3_4
        have hno_u0 : ¬ ∃ he : ({v i0, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun h => by
          have := hif0 h; omega
        let S123 : Finset (Fin 4) := {i1, i2, i3}
        have hdB_sub : dB r ≤ (S123.filter fun i => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := by
          refine card_le_card fun i hi => mem_filter.mpr ⟨?_, (mem_filter.mp hi).2⟩
          have hne0 : i ≠ i0 := fun h => hno_u0 (h ▸ (mem_filter.mp hi).2)
          fin_cases i0 <;> fin_cases i <;> simp [S123, i1, i2, i3] at hne0 ⊢
        have hS123_c : S123.card = 3 := by fin_cases i0 <;> decide
        have hda123 := hdB_add_aB_le S123 r
        have ha13_le123 : aB_on S13 r ≤ aB_on S123 r := card_le_card (filter_subset_filter _ (by fin_cases i0 <;> decide))
        -- Every ia' ∈ S13 with abEdge ia' r AND unabsorbed {v i2, r} forces inUJ ia' i2 r (since td + ac ≤ 5 < 6)!
        have hif_u2 : (∃ he : ({v i2, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) → aB_on S13 r ≤ c13 r := fun hu2 => by
          refine card_le_card fun ib hib => mem_filter.mpr ⟨(mem_filter.mp hib).1, ?_⟩
          obtain ⟨hibS, he_b, hs_b⟩ := mem_filter.mp hib
          obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp hs_b
          refine ⟨he_b, cb, hcb, ?_⟩
          by_contra hnot2
          have hb_adj2 : i2.1 = (ib.1 + 1) % 4 ∨ ib.1 = (i2.1 + 1) % 4 := by
            rcases mem_insert.mp hibS with rfl | h'
            · exact Or.inl (by fin_cases i0 <;> decide)
            · rw [mem_singleton.mp h']; exact Or.inr (by fin_cases i0 <;> decide)
          have hge6 := (hAb_notj_R r ib i2 hb_adj2 he_b cb hcb hnot2).2 hu2
          have huib : uB ib = 4 := by rcases mem_insert.mp hibS with rfl | h'; exact hi1_4; rw [mem_singleton.mp h']; exact hi3_4
          omega
        by_cases hu2 : ∃ he : ({v i2, r} : Blk) ∈ L2, f ⟨_, he⟩ = none
        · have hc_ge := hif_u2 hu2
          -- If td = 3, ac = 1 => uR = 4 < 6, so neither i1 nor i3 can ALSO be unabsorbed-adjacent to r (adjacent to i2)!
          by_cases htd3 : td K r = 3
          · have hno_u1 : ¬ ∃ he : ({v i1, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun hu1 => by
              have := hUnab_pair_R r i1 i2 (Or.inl (by fin_cases i0 <;> decide)) hu1 hu2; omega
            have hno_u3 : ¬ ∃ he : ({v i3, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun hu3 => by
              have := hUnab_pair_R r i3 i2 (Or.inr (by fin_cases i0 <;> decide)) hu3 hu2; omega
            have hdB_le1 : dB r ≤ 1 := by
              have hsub : (univ.filter fun i : Fin 4 => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) ⊆ {i2} := by
                intro i hi; have := (mem_filter.mp hi).2
                have h0 : i ≠ i0 := fun h => hno_u0 (h ▸ this)
                have h1 : i ≠ i1 := fun h => hno_u1 (h ▸ this)
                have h3' : i ≠ i3 := fun h => hno_u3 (h ▸ this)
                fin_cases i0 <;> fin_cases i <;> simp [i1, i2, i3] at h0 h1 h3' ⊢
              exact (card_le_card hsub).trans (by rw [card_singleton])
            omega
          · have h2td_ac' : 2 * td K r + ac L2 f r ≤ 7 := by omega
            have hda_all := hdB_add_aB_le univ r
            rw [card_univ, Fintype.card_fin] at hda_all
            have haB_le_all : aB_on S13 r ≤ aB_on univ r := card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
            have hd_le_all : dB r ≤ (univ.filter fun i : Fin 4 => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := le_rfl
            have hda_13 : dB r + aB_on S13 r ≤ 4 := by omega
            -- Also i0 is not unabsorbed-adj, so dB r + aB_on S13 r ≤ 3!
            have hdB_sub3 : dB r ≤ (({i1, i2, i3} : Finset (Fin 4)).filter fun i => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := by
              refine card_le_card fun i hi => mem_filter.mpr ⟨?_, (mem_filter.mp hi).2⟩
              have hne0 : i ≠ i0 := fun h => hno_u0 (h ▸ (mem_filter.mp hi).2)
              fin_cases i0 <;> fin_cases i <;> simp [i1, i2, i3] at hne0 ⊢
            have hda3 := hdB_add_aB_le {i1, i2, i3} r
            have hcard3 : ({i1, i2, i3} : Finset (Fin 4)).card = 3 := by fin_cases i0 <;> decide
            rw [hcard3] at hda3
            have haB13_le2 : aB_on S13 r ≤ 2 := (card_filter_le _ _).trans (by rw [card_pair hi13_ne])
            omega
        · have hdB_sub13 : dB r ≤ (S13.filter fun i => ∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := by
            refine card_le_card fun i hi => mem_filter.mpr ⟨?_, (mem_filter.mp hi).2⟩
            have hne0 : i ≠ i0 := fun h => hno_u0 (h ▸ (mem_filter.mp hi).2)
            have hne2 : i ≠ i2 := fun h => hu2 (h ▸ (mem_filter.mp hi).2)
            fin_cases i0 <;> fin_cases i <;> simp [S13, i1, i2, i3] at hne0 hne2 ⊢
          have hda13 := hdB_add_aB_le S13 r
          rw [card_pair hi13_ne] at hda13
          omega
    -- Sum hperR over all 8 vertices of R: 60 + 24 + 16 = 100 ≤ 96 + 2 = 98!
    have hsum_R : 2 * (∑ r ∈ R, td K r) + 2 * (∑ r ∈ R, dB r) + 4 * (∑ r ∈ R, aB_on S13 r) ≤ 96 + ∑ r ∈ R, c13 r := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      calc ∑ r ∈ R, (2 * td K r + 2 * dB r + 4 * aB_on S13 r)
          ≤ ∑ r ∈ R, (12 + c13 r) := sum_le_sum hperR
        _ = 96 + ∑ r ∈ R, c13 r := by rw [sum_add_distrib, sum_const, smul_eq_mul, hR_card]
    omega
  · -- Case [4, 4, 4, 4]: every i : Fin 4 has uB i = 4, td = 2, ac = 2!
    have hU3_0 : U3 = ∅ := card_eq_zero.mp (by omega)
    have hall4 : ∀ i : Fin 4, uB i = 4 ∧ td K (v i) = 2 ∧ ac L2 f (v i) = 2 := fun i => by
      have hnot : i ∉ U3 := by rw [hU3_0]; simp
      have h1 := (hB_deg i).1; have h2 := (hB_deg i).2.1; have h3' := (hB_deg i).2.2.2.1; have h4 := (hB_deg i).2.2.2.2
      have hu := huB_eq i
      have hne3 : uB i ≠ 3 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact ⟨by omega, by omega, by omega⟩
    have hsumB_8 : ∑ i : Fin 4, td K (v i) = 8 := by
      calc _ = ∑ _ : Fin 4, 2 := sum_congr rfl fun i _ => (hall4 i).2.1
        _ = 8 := by decide
    have hsum_aB_all : (∑ r ∈ R, aB_on univ r) + (∑ i : Fin 4, ch i) = 8 := by
      have h := haB_sum_S univ
      have h8 : ∑ i : Fin 4, ac L2 f (v i) = 8 := by
        calc _ = ∑ _ : Fin 4, 2 := sum_congr rfl fun i _ => (hall4 i).2.2
          _ = 8 := by decide
      omega
    -- Cost per r ∈ R: sum over all 8 directed cycle edges (i, j) of (inUJ i j r)
    let costR : Pt → ℕ := fun r =>
      ∑ i : Fin 4, ((if inUJ i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ r then 1 else 0) +
        (if inUJ i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ r then 1 else 0))
    have hsum_cost : (∑ r ∈ R, costR r) + 2 * (∑ i : Fin 4, ch i) ≤ 8 := by
      have hswap : ∑ r ∈ R, costR r =
          ∑ i : Fin 4, ((R.filter fun r => inUJ i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ r).card +
            (R.filter fun r => inUJ i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ r).card) := by
        dsimp only [costR]; rw [sum_comm]
        refine sum_congr rfl fun i _ => by rw [sum_add_distrib, ← card_filter, ← card_filter]
      rw [hswap, mul_sum, ← sum_add_distrib]
      calc ∑ i : Fin 4, ((R.filter fun r => inUJ i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ r).card +
            (R.filter fun r => inUJ i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ r).card + 2 * ch i)
          ≤ ∑ _ : Fin 4, 2 := sum_le_sum fun i _ => by
              have h1 := hinUJ_cap i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ (Or.inl rfl)
              have h2 := hinUJ_cap i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ (Or.inr (by fin_cases i <;> decide))
              have ha := (hall4 i).1; have hb := (hall4 ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩).1
              have hc := (hall4 ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩).1
              omega
        _ = 8 := by decide
    -- Per-vertex inequality: 3*td r + 3*dB r + 4*aB_on univ r ≤ 18 + 2*costR r!
    have hperR : ∀ r ∈ R, 3 * td K r + 3 * dB r + 4 * aB_on univ r ≤ 18 + 2 * costR r := fun r hr => by
      have hbr := hbud r; have htdr2 := htd2 r
      have haB_le_ac := haB_le_acR univ r
      have hd_add_a := hdB_add_aB_le univ r
      rw [card_univ, Fintype.card_fin] at hd_add_a
      have hd_le6 := htd_add_dB_le6 r hr
      by_cases ha0 : aB_on univ r = 0
      · rw [ha0]; omega
      by_cases hprot : 4 ≤ pd L2 r - ac L2 f r
      · -- prot r holds: 2*td + ac ≤ 7, so td ∈ {2, 3} and td + ac ≤ 5 < 6!
        have h2td_ac : 2 * td K r + ac L2 f r ≤ 7 := by omega
        -- For every i with abEdge i r and j adj i with unabsorbed {v j, r}, inUJ i j r holds!
        have hcost_from_adj : ∀ i : Fin 4, abEdge i r →
            ((if ∃ he : ({v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0) +
             (if ∃ he : ({v ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0)) ≤
            ((if inUJ i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ r then 1 else 0) +
             (if inUJ i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ r then 1 else 0)) := by
          intro i ⟨he, hs⟩; obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
          have hstep : ∀ j : Fin 4, (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) →
              (∃ he' : ({v j, r} : Blk) ∈ L2, f ⟨_, he'⟩ = none) → inUJ i j r := fun j hij hu => by
            refine ⟨he, c, hc, ?_⟩
            by_contra hnotj
            have hge6 := (hAb_notj_R r i j hij he c hc hnotj).2 hu
            have hi4 := (hall4 i).1; have hj4 := (hall4 j).1; omega
          have h1 : (if ∃ he' : ({v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, r} : Blk) ∈ L2, f ⟨_, he'⟩ = none then 1 else 0) ≤
              if inUJ i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ r then 1 else 0 := by
            split_ifs with h1 h2; rfl; exact absurd (hstep _ (Or.inl rfl) h1) h2; omega; rfl
          have h2 : (if ∃ he' : ({v ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩, r} : Blk) ∈ L2, f ⟨_, he'⟩ = none then 1 else 0) ≤
              if inUJ i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ r then 1 else 0 := by
            split_ifs with h1 h2; rfl; exact absurd (hstep _ (Or.inr (by fin_cases i <;> decide)) h1) h2; omega; rfl
          omega
        -- No two adjacent vertices of C_4 can both be unabsorbed-adjacent to r (else td + ac >= 6, contradicting 2*td + ac <= 7)!
        have hno_adj_unab : ∀ i : Fin 4,
            ¬ ((∃ he : ({v i, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) ∧
               (∃ he : ({v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, r} : Blk) ∈ L2, f ⟨_, he⟩ = none)) := by
          intro i ⟨h1, h2⟩
          have hge6 := hUnab_pair_R r i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ (Or.inl rfl) h1 h2
          have hi4 := (hall4 i).1; have hj4 := (hall4 ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩).1; omega
        -- Count pairs (i, j) with abEdge i r and unab j r and j adj i, bounded by costR r!
        let unabI : Fin 4 → Prop := fun j => ∃ he : ({v j, r} : Blk) ∈ L2, f ⟨_, he⟩ = none
        have hcost_ge : ∑ i : Fin 4, (if abEdge i r then
            (if unabI ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ then 1 else 0) +
            (if unabI ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ then 1 else 0) else 0) ≤ costR r :=
          sum_le_sum fun i _ => by
            by_cases hab : abEdge i r
            · rw [if_pos hab]; exact hcost_from_adj i hab
            · rw [if_neg hab]; omega
        -- Prove 3*td + 3*dB + 4*aB <= 18 + 2*cost directly via a tiny Bool decision lemma!
        have hbool_check : ∀ (b0 b1 b2 b3 u0 u1 u2 u3 : Bool) (t : Fin 4),
            (2 ≤ t.1) →
            (!(b0 && u0) && !(b1 && u1) && !(b2 && u2) && !(b3 && u3)) = true →
            (!(u0 && u1) && !(u1 && u2) && !(u2 && u3) && !(u3 && u0)) = true →
            let a := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
            let d := (if u0 then 1 else 0) + (if u1 then 1 else 0) + (if u2 then 1 else 0) + (if u3 then 1 else 0)
            let c := (if b0 then (if u1 then 1 else 0) + (if u3 then 1 else 0) else 0) +
                     (if b1 then (if u2 then 1 else 0) + (if u0 then 1 else 0) else 0) +
                     (if b2 then (if u3 then 1 else 0) + (if u1 then 1 else 0) else 0) +
                     (if b3 then (if u0 then 1 else 0) + (if u2 then 1 else 0) else 0)
            2 * t.1 + a ≤ 7 → 3 * t.1 + 3 * d + 4 * a ≤ 18 + 2 * c := by decide
        have hsum_ab : aB_on univ r = ∑ i : Fin 4, if abEdge i r then 1 else 0 := by
          dsimp only [aB_on]; rw [← card_filter]
        have hsum_dB' : dB r = ∑ i : Fin 4, if unabI i then 1 else 0 := by
          dsimp only [dB, unabI]; rw [← card_filter]
        have hdisj_i : ∀ i : Fin 4, ¬ (abEdge i r ∧ unabI i) := fun i ⟨⟨he1, hs⟩, ⟨he2, hn⟩⟩ => by
          rw [hn] at hs; simp at hs
        rw [Fin.sum_univ_four] at hsum_ab hsum_dB' hcost_ge
        have hinst := hbool_check
          (decide (abEdge 0 r)) (decide (abEdge 1 r)) (decide (abEdge 2 r)) (decide (abEdge 3 r))
          (decide (unabI 0)) (decide (unabI 1)) (decide (unabI 2)) (decide (unabI 3))
          ⟨td K r, by omega⟩ htdr2
          (by
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨⟨⟨by by_cases h : abEdge 0 r; exact Or.inr fun hu => hdisj_i 0 ⟨h, hu⟩; exact Or.inl h,
                     by by_cases h : abEdge 1 r; exact Or.inr fun hu => hdisj_i 1 ⟨h, hu⟩; exact Or.inl h⟩,
                    by by_cases h : abEdge 2 r; exact Or.inr fun hu => hdisj_i 2 ⟨h, hu⟩; exact Or.inl h⟩,
                   by by_cases h : abEdge 3 r; exact Or.inr fun hu => hdisj_i 3 ⟨h, hu⟩; exact Or.inl h⟩)
          (by
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨⟨⟨by by_cases h : unabI 0; exact Or.inr fun hu => hno_adj_unab 0 ⟨h, hu⟩; exact Or.inl h,
                     by by_cases h : unabI 1; exact Or.inr fun hu => hno_adj_unab 1 ⟨h, hu⟩; exact Or.inl h⟩,
                    by by_cases h : unabI 2; exact Or.inr fun hu => hno_adj_unab 2 ⟨h, hu⟩; exact Or.inl h⟩,
                   by by_cases h : unabI 3; exact Or.inr fun hu => hno_adj_unab 3 ⟨h, hu⟩; exact Or.inl h⟩)
          (by dsimp only; simp only [decide_eq_true_eq] at *; omega)
        dsimp only at hinst; simp only [decide_eq_true_eq] at hinst
        change ((if abEdge 0 r then (if unabI 1 then 1 else 0) + (if unabI 3 then 1 else 0) else 0) +
                (if abEdge 1 r then (if unabI 2 then 1 else 0) + (if unabI 0 then 1 else 0) else 0) +
                (if abEdge 2 r then (if unabI 3 then 1 else 0) + (if unabI 1 then 1 else 0) else 0) +
                (if abEdge 3 r then (if unabI 0 then 1 else 0) + (if unabI 2 then 1 else 0) else 0)) ≤ costR r at hcost_ge
        omega
      · -- ¬ prot r: EVERY absorbed edge (i, r) has inUJ i j r for BOTH cycle neighbors j -> costR r ≥ 2 * aB_on univ r!
        have hcost_ge2 : 2 * aB_on univ r ≤ costR r := by
          have h1 : 2 * aB_on univ r = ∑ i : Fin 4, if abEdge i r then 2 else 0 := by
            dsimp only [aB_on]; rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_comm]
          rw [h1]; refine sum_le_sum fun i _ => ?_
          by_cases hab : abEdge i r
          · rw [if_pos hab]
            obtain ⟨he, hs⟩ := hab; obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
            have hc1 : inUJ i ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ r := ⟨he, c, hc, by
              by_contra hnot; exact hprot (hAb_notj_R r i _ (Or.inl rfl) he c hc hnot).1⟩
            have hc3 : inUJ i ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ r := ⟨he, c, hc, by
              by_contra hnot; exact hprot (hAb_notj_R r i _ (Or.inr (by fin_cases i <;> decide)) he c hc hnot).1⟩
            rw [if_pos hc1, if_pos hc3]
          · rw [if_neg hab]; omega
        omega
    -- Sum hperR over all 8 vertices of R: 3*31 + 3*12 + 4*(8 - ∑ch) = 161 - 4*∑ch ≤ 144 + 2*(8 - 2*∑ch) = 160 - 4*∑ch!
    have hsum_R : 3 * (∑ r ∈ R, td K r) + 3 * (∑ r ∈ R, dB r) + 4 * (∑ r ∈ R, aB_on univ r) ≤ 144 + 2 * (∑ r ∈ R, costR r) := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      calc ∑ r ∈ R, (3 * td K r + 3 * dB r + 4 * aB_on univ r)
          ≤ ∑ r ∈ R, (18 + 2 * costR r) := sum_le_sum hperR
        _ = 144 + ∑ r ∈ R, 2 * costR r := by rw [sum_add_distrib, sum_const, smul_eq_mul, hR_card]
    omega

end E19H4R1H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 :=
  fun hK13 h3 h2L2 hbud htd2 hc3 hcap_ex =>
    E19H4R1H3.exists_no_tight_cycle_ge13 hK13 h3 h2L2 hbud htd2 hc3 hcap_ex
