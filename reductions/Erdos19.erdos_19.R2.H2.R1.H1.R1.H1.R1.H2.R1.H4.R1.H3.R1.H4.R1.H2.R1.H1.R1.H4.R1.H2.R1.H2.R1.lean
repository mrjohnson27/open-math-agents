import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-! Balanced seven-color absorption with quadratic residual-degree potential. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19H4Absorb7Pd8
open Finset E19QuadTight
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 7
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1
private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 7) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 7) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 7) (A : Assign) (x : V) := tc c x ∪ pc A x
private def remaining (M : S) (A : Assign) : S := Pairs M \ A.image Prod.fst
private def rdeg (M : S) (A : Assign) (x : V) : ℕ := PairDegree (remaining M A) x
private def phi (M : S) (A : Assign) : ℕ := ∑ v : V, rdeg M A v * rdeg M A v

private def cblk {M : S} (c : Paint M 7) (i : I) := (Triples M).attach.filter fun T => c T = i
private def csz {M : S} (c : Paint M 7) (i : I) : ℕ := (cblk c i).card
private def balScore {M : S} (c : Paint M 7) : ℕ := ∑ i : I, csz c i * csz c i

lemma mem_tc {M : S} {c : Paint M 7} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

lemma tc_card {M : S} {c : Paint M 7} (hc : Proper c) (x : V) :
    (tc c x).card = td M x := by
  rw [tc, card_image_of_injOn, ti_card]
  intro a ha b hb he
  by_contra hn
  exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he

lemma used_card {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

lemma valid_sub {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

lemma valid_ins {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e, i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

lemma used_sub {M : S} {c : Paint M 7} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

lemma erase_free {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) : p.2 ∉ used c (A.erase p) x := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨T, hxT, hTp⟩ := mem_tc.mp h
    exact disjoint_left.mp ((hA.1 p hp).2 T hTp) hxT hx
  · obtain ⟨q, hq, hxq, hqp⟩ := mem_pc.mp h
    obtain ⟨hne, hqA⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hqA p hp hne).2 hqp) hxq hx

lemma fresh_erase {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro h
  obtain ⟨q, hq, hqp⟩ := mem_image.mp h
  obtain ⟨hne, hqA⟩ := mem_erase.mp hq
  exact (hA.2 q hqA p hp hne).1 hqp

lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  by_cases hx : x ∈ p.1
  · have hmem : p ∈ ai A x := mem_filter.mpr ⟨hp, hx⟩
    have heq : ai (A.erase p) x = (ai A x).erase p := by
      ext q; simp [ai, mem_erase, and_assoc]
    rw [if_pos hx, ac, ac, heq, card_erase_add_one hmem]
  · have heq : ai (A.erase p) x = ai A x := by
      ext q; simp only [ai, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hq⟩, hxq⟩; exact ⟨hq, hxq⟩
      · rintro ⟨hq, hxq⟩; exact ⟨⟨fun e => hx (e ▸ hxq), hq⟩, hxq⟩
    rw [if_neg hx, ac, ac, heq, add_zero]

lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + if x ∈ p.1 then 1 else 0 := by
  by_cases hx : x ∈ p.1
  · have hmem : p ∉ ai A x := fun h => hp (mem_filter.mp h).1
    have heq : ai (insert p A) x = insert p (ai A x) := by
      ext q; simp only [ai, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hq, hxq⟩; exact Or.inl rfl; exact Or.inr ⟨hq, hxq⟩
      · rintro (rfl | ⟨hq, hxq⟩); exact ⟨Or.inl rfl, hx⟩; exact ⟨Or.inr hq, hxq⟩
    rw [if_pos hx, ac, ac, heq, card_insert_of_notMem hmem]
  · have heq : ai (insert p A) x = ai A x := by
      ext q; simp only [ai, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hq, hxq⟩; exact (hx hxq).elim; exact ⟨hq, hxq⟩
      · rintro ⟨hq, hxq⟩; exact ⟨Or.inr hq, hxq⟩
    rw [if_neg hx, ac, ac, heq, add_zero]

lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

lemma pair_comm (x y : V) : ({x, y} : B) = {y, x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x, y} : B) ∈ E

lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x, y} : B) ∈ E := by
  simp [nb]

lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x, y} : B)) ?_ ?_ ?_
  · intro y hy; exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y; simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x, z} : B) := heq ▸ (by simp : y ∈ ({x, y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h; have := (mem_filter.mp (mem_nb.mp h)).2; simp at this

lemma mem_pair_ne {M : S} {x y : V} (h : ({x, y} : B) ∈ Pairs M) : x ≠ y := by
  intro he; subst y; exact not_self_nb x (mem_nb.mpr h)

lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

lemma d_bound {L M : S} (hC : QuadCore L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

lemma d_bound_quad {L M : S} (hC : QuadCore L M) (x : V) :
    pd M x + 2 * td M x + (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have hq : (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ quadDegree L x :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

lemma residual_split {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rdeg M A x + ac A x = pd M x := by
  let P := (Pairs M).filter fun e => x ∈ e
  let U := (A.image Prod.fst).filter fun e => x ∈ e
  have hU : U ⊆ P := by
    intro e he
    obtain ⟨heI, hxe⟩ := mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp heI
    exact mem_filter.mpr ⟨(hA.1 p hp).1, hxe⟩
  have hcardU : U.card = ac A x := by
    refine (card_bij (fun p _ => p.1) ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hpA, hxp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hpA, rfl⟩, hxp⟩
    · intro p hp q hq heq
      by_contra hn
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hn).1 heq
    · intro e he
      obtain ⟨heI, hxe⟩ := mem_filter.mp he
      obtain ⟨p, hpA, rfl⟩ := mem_image.mp heI
      exact ⟨p, mem_filter.mpr ⟨hpA, hxe⟩, rfl⟩
  have hdiff : P \ U = (remaining M A).filter fun e => x ∈ e := by
    ext e; simp [P, U, remaining, mem_sdiff, mem_filter]; tauto
  have h := card_sdiff_add_card_eq_card hU
  rw [hdiff, hcardU] at h
  exact h

lemma large_count {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (Triples M).card ≤ 13 := by
  have hb := QuadFrame.budget hL
  obtain ⟨Q, hQL, hQ⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ⟩⟩
  have hb' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert hb using 2
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle := card_le_card hsub
  omega

-- ============================================================
-- Section 1: Balanced 7-coloring
-- ============================================================

lemma exists_balanced_paint {M : S} (h7 : ∃ c : Paint M 7, Proper c) :
    ∃ c : Paint M 7, Proper c ∧ ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c' := by
  classical
  let G := (univ : Finset (Paint M 7)).filter Proper
  have hne : G.Nonempty := by
    obtain ⟨c, hc⟩ := h7
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  obtain ⟨c, hcG, hmin⟩ := exists_min_image G balScore hne
  exact ⟨c, (mem_filter.mp hcG).2, fun c' hc' => hmin c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)⟩

lemma csz_pos_of_no6 {M : S} {c : Paint M 7} (hc : Proper c)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) (i : I) : 1 ≤ csz c i := by
  by_contra! h0
  have hemp : cblk c i = ∅ := card_eq_zero.mp (by unfold csz at h0; omega)
  have hne : ∀ T : ↑(Triples M), c T ≠ i := fun T h =>
    notMem_empty T (hemp ▸ mem_filter.mpr ⟨mem_attach _ _, h⟩)
  let drop (j : I) : Fin 6 :=
    if h : j.1 < i.1 then ⟨j.1, by omega⟩
    else if h2 : j.1 = i.1 then ⟨0, by omega⟩
    else ⟨j.1 - 1, by omega⟩
  have hdrop : ∀ a b : I, a ≠ i → b ≠ i → drop a = drop b → a = b := by
    intro a b ha hb h
    have hval : (drop a).1 = (drop b).1 := congrArg Fin.val h
    have ha' : a.1 ≠ i.1 := fun e => ha (Fin.ext e)
    have hb' : b.1 ≠ i.1 := fun e => hb (Fin.ext e)
    dsimp only [drop] at hval
    split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)
  apply hno6
  refine ⟨fun T => drop (c T), fun A B hAB hm hEq => ?_⟩
  exact hc A B hAB hm (hdrop (c A) (c B) (hne A) (hne B) hEq)

lemma balScore_recolor {M : S} (c : Paint M 7) (T : ↑(Triples M)) (j : I)
    (hji : j ≠ c T) :
    let c' : Paint M 7 := Function.update c T j
    balScore c' + 2 * csz c (c T) = balScore c + 2 * csz c j + 2 := by
  intro c'
  set i := c T
  have hT_in : T ∈ cblk c i := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hT_out : T ∉ cblk c j := fun h => hji ((mem_filter.mp h).2.symm)
  have hci : csz c' i + 1 = csz c i := by
    have heq : cblk c' i = (cblk c i).erase T := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, mem_erase, Function.update]
      by_cases hU : U = T
      · subst hU; simp [hji]
      · simp [hU]
    rw [csz, csz, heq, card_erase_add_one hT_in]
  have hcj : csz c' j = csz c j + 1 := by
    have heq : cblk c' j = insert T (cblk c j) := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, mem_insert, Function.update]
      by_cases hU : U = T
      · subst hU; simp
      · simp [hU]
    rw [csz, csz, heq, card_insert_of_notMem hT_out]
  have hrest (k : I) (hki : k ≠ i) (hkj : k ≠ j) : csz c' k = csz c k := by
    have heq : cblk c' k = cblk c k := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, Function.update]
      by_cases hU : U = T
      · subst hU; simp [hkj.symm, show c U ≠ k from hki.symm]
      · simp [hU]
    rw [csz, csz, heq]
  have hsplit (f : I → ℕ) :
      ∑ k : I, f k = f i + f j + ∑ k ∈ ((univ : Finset I).erase i).erase j, f k := by
    rw [← add_sum_erase (univ : Finset I) f (mem_univ i),
      ← add_sum_erase ((univ : Finset I).erase i) f (mem_erase.mpr ⟨hji, mem_univ j⟩),
      add_assoc]
  unfold balScore
  rw [hsplit (fun k => csz c' k * csz c' k), hsplit (fun k => csz c k * csz c k)]
  have hsum : ∑ k ∈ ((univ : Finset I).erase i).erase j, csz c' k * csz c' k =
      ∑ k ∈ ((univ : Finset I).erase i).erase j, csz c k * csz c k := by
    refine sum_congr rfl fun k hk => ?_
    have hk1 := (mem_erase.mp hk).1
    have hk2 := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [hrest k hk2 hk1]
  rw [hsum]
  have h1 : csz c' i * csz c' i + 2 * csz c i = csz c i * csz c i + 1 := by
    have hci' : csz c i = csz c' i + 1 := hci.symm
    rw [hci']; ring
  have h2 : csz c' j * csz c' j = csz c j * csz c j + 2 * csz c j + 1 := by
    rw [hcj]; ring
  omega

lemma rebalance_one {M : S} {c : Paint M 7} (hc : Proper c)
    (hmin : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {j : I} (hgap : csz c j + 2 ≤ csz c (c T)) :
    ∃ U ∈ cblk c j, (T.1 ∩ U.1).Nonempty := by
  by_contra! hdisj
  have hji : j ≠ c T := by intro h; rw [h] at hgap; omega
  let c' : Paint M 7 := Function.update c T j
  have hc' : Proper c' := by
    intro A B hAB hm heq
    by_cases hAT : A = T
    · subst hAT
      have hBT : B ≠ A := hAB.symm
      simp only [c', Function.update_self, Function.update_of_ne hBT] at heq
      exact not_nonempty_iff_eq_empty.mpr
        (hdisj B (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩)) hm
    · by_cases hBT : B = T
      · subst hBT
        simp only [c', Function.update_self, Function.update_of_ne hAT] at heq
        exact not_nonempty_iff_eq_empty.mpr
          (hdisj A (mem_filter.mpr ⟨mem_attach _ _, heq⟩)) (inter_comm A.1 B.1 ▸ hm)
      · simp only [c', Function.update_of_ne hAT, Function.update_of_ne hBT] at heq
        exact hc A B hAB hm heq
  have hle := hmin c' hc'
  have hbal := balScore_recolor c T j hji
  change balScore c' + 2 * csz c (c T) = balScore c + 2 * csz c j + 2 at hbal
  omega

lemma pigeonhole_triple_not_size3 {M : S} {c : Paint M 7} (hc : Proper c)
    (hmin : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {x : V} (hxT : x ∈ T.1) (hT3 : T.1.card = 3)
    (hcsz1 : csz c (c T) = 1) {j : I} (hjx : j ∉ tc c x) :
    csz c j ≤ 2 := by
  by_contra! hge3
  have hmeet : ∀ U ∈ cblk c j, (U.1 ∩ (T.1.erase x)).Nonempty := by
    intro U hU
    have hUj : c U = j := (mem_filter.mp hU).2
    have hgap : csz c (c T) + 2 ≤ csz c (c U) := by rw [hUj, hcsz1]; omega
    obtain ⟨W, hW, hUW⟩ := rebalance_one hc hmin hgap
    have hWT : W = T := by
      have h1 : W ∈ cblk c (c T) := hW
      have h2 : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      exact Finset.card_le_one.mp (show (cblk c (c T)).card ≤ 1 by rw [← csz]; omega) W h1 T h2
    subst hWT
    obtain ⟨v, hv⟩ := hUW
    obtain ⟨hvU, hvT⟩ := mem_inter.mp hv
    have hvx : v ≠ x := by
      intro h; subst h
      exact hjx (mem_tc.mpr ⟨U, hvU, hUj⟩)
    exact ⟨v, mem_inter.mpr ⟨hvU, mem_erase.mpr ⟨hvx, hvT⟩⟩⟩
  choose f hf using hmeet
  have hcard : (cblk c j).card ≤ (T.1.erase x).card := by
    refine card_le_card_of_injOn (fun U => if h : U ∈ cblk c j then f U h else x) ?_ ?_
    · intro U hU
      have hU' : U ∈ cblk c j := mem_coe.mp hU
      simp only [hU', dite_true]
      exact (mem_inter.mp (hf U hU')).2
    · intro U hU W hW heq
      have hU' : U ∈ cblk c j := mem_coe.mp hU
      have hW' : W ∈ cblk c j := mem_coe.mp hW
      simp only [hU', hW', dite_true] at heq
      by_contra hne
      have h1 := (mem_inter.mp (hf U hU')).1
      have h2 := heq ▸ (mem_inter.mp (hf W hW')).1
      exact hc U W hne ⟨f U hU', mem_inter.mpr ⟨h1, h2⟩⟩
        ((mem_filter.mp hU').2.trans (mem_filter.mp hW').2.symm)
  rw [card_erase_of_mem hxT, hT3] at hcard
  change csz c j ≤ 2 at hcard
  omega

-- ============================================================
-- Section 2: Phi-minimality and local moves
-- ============================================================

lemma exists_min_phi {M : S} (c : Paint M 7) :
    ∃ A : Assign, Valid c A ∧ ∀ D : Assign, Valid c D → phi M A ≤ phi M D := by
  classical
  have hex : ∃ n : ℕ, ∃ A : Assign, Valid c A ∧ phi M A = n :=
    ⟨phi M ∅, ∅, ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨A, hA, hm⟩ := Nat.find_spec hex
  refine ⟨A, hA, fun D hD => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨D, hD, rfl⟩

lemma rdeg_ins_of_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (hfresh : e ∉ A.image Prod.fst)
    (hins : Valid c (insert (e, i) A)) (v : V) :
    rdeg M (insert (e, i) A) v + (if v ∈ e then 1 else 0) = rdeg M A v := by
  have hp : (e, i) ∉ A := fun h => hfresh (mem_image.mpr ⟨(e, i), h, rfl⟩)
  have h1 := residual_split hins v
  have h2 := residual_split hA v
  have h3 := insert_card_inc hp v
  dsimp only at h3
  omega

lemma no_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    used c A x ∪ used c A y = univ := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne hP
  apply eq_univ_of_forall
  intro i
  by_contra hi
  have hni := not_or.mp (fun h => hi (mem_union.mpr h))
  let D := insert (({x, y} : B), i) A
  have hD : Valid c D := valid_ins hA hP hF (by
    intro v hv; rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
    · exact hni.1
    · exact hni.2)
  have hle := hmin D hD
  have hpt (v : V) : rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := by
    have h := rdeg_ins_of_valid hA hF hD v
    split_ifs at h <;> nlinarith
  have hrx : 1 ≤ rdeg M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hlt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by
    have h := rdeg_ins_of_valid hA hF hD x
    simp only [mem_insert_self, ↓reduceIte] at h
    nlinarith
  have hsum := sum_lt_sum (fun v _ => hpt v) ⟨x, mem_univ _, hlt⟩
  exact Nat.not_lt_of_ge hle hsum

lemma no_add_gt {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    7 ≤ td M x + ac A x + (td M y + ac A y) := by
  have hun := no_add hA hmin he
  have hle := card_union_le (used c A x) (used c A y)
  rw [hun, card_univ, Fintype.card_fin, used_card hc hA, used_card hc hA] at hle
  exact hle

lemma swap_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ Pairs M) (hfresh : ({x, y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x, y} : B), i) (A.erase (({y, z} : B), i))) := by
  have hR : Valid c (A.erase (({y, z} : B), i)) := valid_sub hA (erase_subset _ _)
  refine valid_ins hR he (fun h => hfresh (image_subset_image (erase_subset _ _) h)) ?_
  intro v hv
  rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
  · exact fun h => hix (used_sub (erase_subset _ _) v h)
  · exact erase_free hA hp (by simp)

lemma swap_rdeg {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ remaining M A) :
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    Valid c D ∧
    rdeg M D x + 1 = rdeg M A x ∧
    rdeg M D z = rdeg M A z + 1 ∧
    (∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w) := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  intro D
  have hD : Valid c D := swap_valid hA hp hix hP hF
  have hnot : (({x, y} : B), i) ∉ A.erase (({y, z} : B), i) :=
    fun h => hF (mem_image.mpr ⟨_, erase_subset _ _ h, rfl⟩)
  have hac (w : V) :
      ac D w + (if w ∈ ({y, z} : B) then 1 else 0) =
      ac A w + (if w ∈ ({x, y} : B) then 1 else 0) := by
    have h1 := insert_card_inc hnot w
    have h2 := erase_card_inc hp w
    dsimp only [D] at h1 h2 ⊢
    omega
  refine ⟨hD, ?_, ?_, ?_⟩
  · have h1 := residual_split hD x; have h2 := residual_split hA x; have h3 := hac x
    simp [hxy, hxz] at h3; omega
  · have h1 := residual_split hD z; have h2 := residual_split hA z; have h3 := hac z
    simp [hxz.symm, hyz.symm] at h3; omega
  · intro w hwx hwz
    have h1 := residual_split hD w; have h2 := residual_split hA w; have h3 := hac w
    simp [hwx, hwz] at h3; omega

lemma phi_swap_eq {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hrest : ∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w) :
    phi M D + rdeg M A x * rdeg M A x + rdeg M A z * rdeg M A z =
    phi M A + rdeg M D x * rdeg M D x + rdeg M D z * rdeg M D z := by
  have hsplit (f : V → ℕ) :
      ∑ w : V, f w = f x + f z + ∑ w ∈ ((univ : Finset V).erase x).erase z, f w := by
    rw [← add_sum_erase (univ : Finset V) f (mem_univ x),
      ← add_sum_erase ((univ : Finset V).erase x) f (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩),
      add_assoc]
  unfold phi
  rw [hsplit (fun w => rdeg M D w * rdeg M D w), hsplit (fun w => rdeg M A w * rdeg M A w)]
  have hsum : ∑ w ∈ ((univ : Finset V).erase x).erase z, rdeg M D w * rdeg M D w =
      ∑ w ∈ ((univ : Finset V).erase x).erase z, rdeg M A w * rdeg M A w := by
    refine sum_congr rfl fun w hw => ?_
    have hwz := (mem_erase.mp hw).1
    have hwx := (mem_erase.mp (mem_erase.mp hw).2).1
    rw [hrest w hwx hwz]
  rw [hsum]; omega

lemma swap_rdeg_ge {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    x ≠ z ∧ rdeg M A x ≤ rdeg M A z + 1 := by
  have hxy := mem_pair_ne (mem_sdiff.mp he).1
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h =>
    hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  obtain ⟨hD, hDx, hDz, hrest⟩ := swap_rdeg hA hxy hxz hyz hp hix he
  have hle := hmin _ hD
  have heq := phi_swap_eq hxz hrest
  refine ⟨hxz, ?_⟩
  nlinarith

lemma recolor_and_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i j : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (hjy : j ∉ used c A y) (hjz : j ∉ used c A z) : False := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  let p : Entry := ({y, z}, i)
  let q : Entry := ({y, z}, j)
  let R := A.erase p
  let C := insert q R
  have hij : i ≠ j := fun eq => hjy (mem_union_right _ (mem_pc.mpr ⟨p, hp, by simp [p], eq⟩))
  have hR : Valid c R := valid_sub hA (erase_subset _ _)
  have hC : Valid c C := valid_ins hR (hA.1 p hp).1 (fresh_erase hA hp) (by
    intro w hw h
    have hu := used_sub (erase_subset p A) w h
    rcases (show w = y ∨ w = z by simpa [p] using hw) with rfl | rfl
    · exact hjy hu
    · exact hjz hu)
  have hq : q ∉ R := fun h => fresh_erase hA hp (mem_image.mpr ⟨q, h, rfl⟩)
  have hacC (w : V) : ac C w = ac A w := by
    have h1 := insert_card_inc hq w
    have h2 := erase_card_inc hp w
    dsimp only [C, R, p, q] at h1 h2 ⊢
    omega
  have hrdegC (w : V) : rdeg M C w = rdeg M A w := by
    have h1 := residual_split hC w; have h2 := residual_split hA w; have h3 := hacC w; omega
  have hfC : ({x, y} : B) ∉ C.image Prod.fst := by
    rintro h; obtain ⟨a, ha, hae⟩ := mem_image.mp h
    rcases mem_insert.mp ha with rfl | ha
    · exact hF (mem_image.mpr ⟨p, hp, hae⟩)
    · exact hF (mem_image.mpr ⟨a, erase_subset _ _ ha, hae⟩)
  have hfree (w : V) (hw : w ∈ ({x, y} : B)) : i ∉ used c C w := by
    rintro hiw
    have old : i ∈ used c R w := by
      rcases mem_union.mp hiw with ht | hpw
      · exact mem_union_left _ ht
      · obtain ⟨a, ha, hwa, hai⟩ := mem_pc.mp hpw
        rcases mem_insert.mp ha with rfl | ha
        · exact (hij hai.symm).elim
        · exact mem_union_right _ (mem_pc.mpr ⟨a, ha, hwa, hai⟩)
    rcases (show w = x ∨ w = y by simpa using hw) with rfl | rfl
    · exact hix (used_sub (erase_subset p A) w old)
    · exact erase_free hA hp (by simp) old
  let D := insert (({x, y} : B), i) C
  have hD : Valid c D := valid_ins hC hP hfC hfree
  have hle := hmin D hD
  have hpt (v : V) : rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := by
    have h := rdeg_ins_of_valid hC hfC hD v
    rw [hrdegC] at h
    split_ifs at h <;> nlinarith
  have hrx : 1 ≤ rdeg M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hlt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by
    have h := rdeg_ins_of_valid hC hfC hD x
    rw [hrdegC] at h
    simp only [mem_insert_self, ↓reduceIte] at h
    nlinarith
  exact Nat.not_lt_of_ge hle (sum_lt_sum (fun v _ => hpt v) ⟨x, mem_univ _, hlt⟩)

lemma recolor_used_univ {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  apply eq_univ_of_forall
  intro j
  by_contra hj
  have hnj := not_or.mp (fun h => hj (mem_union.mpr h))
  exact recolor_and_add hA hmin he hp hix hnj.1 hnj.2

-- ============================================================
-- Section 3: Mass counting (used_cover_stats / used_cover_mass)
-- ============================================================

lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (col : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => col a = i), w a =
      ∑ a ∈ K.filter (fun a => col a ∈ F), w a := by
  classical
  have hdisj : (F : Set I).PairwiseDisjoint (fun i => K.filter fun a => col a = i) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun a ha hb => hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hu : F.biUnion (fun i => K.filter fun a => col a = i) = K.filter fun a => col a ∈ F := by
    ext a; simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨i, hi, ha, rfl⟩; exact ⟨ha, hi⟩
    · rintro ⟨ha, hi⟩; exact ⟨col a, hi, ha, rfl⟩
  rw [← sum_biUnion hdisj, hu]

lemma sum_choose_two_inter_le {H : Finset B} (hlin : Linear H) (Y : B) :
    ∑ b ∈ H, (b ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
  classical
  let P (A : B) := A.powersetCard 2
  have hdisj : (H : Set B).PairwiseDisjoint (fun b => P (b ∩ Y)) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun e hea heb => by
      have hae : e ⊆ a ∩ b := subset_inter ((mem_powersetCard.mp hea).1.trans inter_subset_left)
        ((mem_powersetCard.mp heb).1.trans inter_subset_left)
      have hcard := (card_le_card hae).trans (hlin a ha b hb hab)
      have h2 := (mem_powersetCard.mp hea).2
      omega
  have hsub : H.biUnion (fun b => P (b ∩ Y)) ⊆ P Y := by
    intro e he
    obtain ⟨b, _, heb⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp heb).1.trans inter_subset_right,
      (mem_powersetCard.mp heb).2⟩
  calc
    ∑ b ∈ H, (b ∩ Y).card.choose 2 = ∑ b ∈ H, (P (b ∩ Y)).card := by
      exact sum_congr rfl fun b _ => (card_powersetCard 2 (b ∩ Y)).symm
    _ = (H.biUnion fun b => P (b ∩ Y)).card := (card_biUnion hdisj).symm
    _ ≤ (P Y).card := card_le_card hsub
    _ = Y.card.choose 2 := card_powersetCard 2 Y

lemma used_cover_stats {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign}
    (x : V) (Y : B) (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    R.card + td M x ≤ 13 ∧
    (∑ b ∈ R, (b.1 ∩ Y).card.choose 2) ≤ Y.card.choose 2 ∧
    (7 - (used c A x).card) * Y.card ≤
      (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  classical
  let F := (univ : Finset I) \ used c A x
  let T := (Triples M).attach
  let R := T.filter fun b => c b ∈ F
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  have hF : F.card = 7 - (used c A x).card := by
    have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    simp only [card_univ, Fintype.card_fin] at h
    change F.card + _ = _ at h; omega
  have hR : R.card + td M x ≤ 13 := by
    let Tx := ti (M := M) x
    have hd : Disjoint R Tx := disjoint_left.mpr fun a ha hb =>
      (mem_sdiff.mp (mem_filter.mp ha).2).2
        (mem_union_left _ (mem_tc.mpr ⟨a, (mem_filter.mp hb).2, rfl⟩))
    have hs : R ∪ Tx ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have h := (card_le_card hs).trans (by simpa only [T, card_attach] using large_count hL hM)
    rw [card_union_of_disjoint hd, show Tx.card = td M x from ti_card x] at h
    exact h
  have hcov (i : I) (hi : i ∈ F) :
      Y.card ≤ (∑ b ∈ T.filter (fun b => c b = i), z b) +
        ∑ p ∈ A.filter (fun p => p.2 = i), (p.1 ∩ Y).card := by
    have hsub : Y ⊆ ((T.filter fun b => c b = i).biUnion (fun b => b.1 ∩ Y)) ∪
        ((A.filter fun p => p.2 = i).biUnion (fun p => p.1 ∩ Y)) := by
      intro y hy
      have hiu : i ∈ used c A x ∪ used c A y := hfull y hy ▸ mem_univ _
      have hiy := (mem_union.mp hiu).resolve_left (mem_sdiff.mp hi).2
      rcases mem_union.mp hiy with h | h
      · obtain ⟨b, hyb, hbi⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hbi⟩,
          mem_inter.mpr ⟨hyb, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hpi⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hpi⟩,
          mem_inter.mpr ⟨hyp, hy⟩⟩)
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have hl := sum_le_sum hcov
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_group_colors T F c z,
    sum_group_colors A F Prod.snd (fun p => (p.1 ∩ Y).card)] at hl
  have hFilt : A.filter (fun p => p.2 ∈ F) = A.filter (fun p => p.2 ∉ used c A x) := by
    ext p; simp [F]
  rw [hFilt] at hl
  have hmass : ∑ b ∈ R, (z b).choose 2 ≤ Y.card.choose 2 := by
    have hlin : Linear (Triples M) :=
      fun a ha b hb hab => QuadFrame.linear hL a
        (QuadCore.subset hM (mem_filter.mp ha).1) b (QuadCore.subset hM (mem_filter.mp hb).1) hab
    have h := sum_choose_two_inter_le hlin Y
    have hs := sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => c b ∈ F) T)
      (fun b _ _ => Nat.zero_le ((z b).choose 2))
    have heq : ∑ b ∈ T, (z b).choose 2 = ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 :=
      sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)
    exact hs.trans (heq.symm ▸ h)
  have hEq : R = (Triples M).attach.filter (fun b => c b ∉ used c A x) := by
    ext b; simp [R, T, F]
  have hl' : (7 - (used c A x).card) * Y.card ≤
      ∑ b ∈ (Triples M).attach.filter (fun b => c b ∉ used c A x), (b.1 ∩ Y).card +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
    rw [← hF, ← hEq]; exact hl
  exact ⟨hEq ▸ hR, hEq ▸ hmass, hl'⟩

lemma used_cover_mass_R {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign}
    (x : V) (Y : B) (hY : Y.card ≤ 8)
    (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    (7 - (used c A x).card) * Y.card * 2 ≤ Y.card.choose 2 + 3 * R.card +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  obtain ⟨_, hmass, hl⟩ := used_cover_stats hL hM x Y hfull
  have hlin (b : ↑(Triples M)) : 2 * z b ≤ (z b).choose 2 + 3 := by
    have hb : z b ≤ 8 := (card_le_card inter_subset_right).trans hY
    interval_cases z b <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlin b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
  have hmul := Nat.mul_le_mul_right 2 hl
  rw [Nat.add_mul] at hmul
  dsimp only [R, z] at htot
  omega

-- ============================================================
-- Section 4: rdeg ≤ 6 for max_pd ≤ 8
-- ============================================================

lemma rdeg_le_six {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 6 := by
  by_contra! hgt
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hsplit := residual_split hA x
  have hdx := hd x
  have hbx := d_bound hM x
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = rdeg M A x := by
    change (nb E x).card = rdeg M A x
    rw [nb_card hrem2, rdeg]
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 11 - rdeg M A x := by
    change ((univ : B) \ insert x Y).card = 11 - rdeg M A x
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
    omega
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hR_used : ((Triples M).attach.filter (fun b => c b ∉ used c A x)).card +
      (used c A x).card ≤ 13 := by
    let T := (Triples M).attach
    let R := T.filter fun b => c b ∉ used c A x
    let U := T.filter fun b => c b ∈ used c A x
    have hdisj : Disjoint R U := disjoint_left.mpr fun b hb1 hb2 =>
      (mem_filter.mp hb1).2 (mem_filter.mp hb2).2
    have hsub : R ∪ U ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have htot := (card_le_card hsub).trans (by simpa only [T, card_attach] using large_count hL hM)
    rw [card_union_of_disjoint hdisj] at htot
    have hU_ge : (used c A x).card ≤ U.card := by
      have hbi : (used c A x).biUnion (fun i => T.filter fun b => c b = i) ⊆ U := by
        intro b hb
        obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp hb
        exact mem_filter.mpr ⟨(mem_filter.mp hbi).1, (mem_filter.mp hbi).2 ▸ hi⟩
      have hpw : (used c A x : Set I).PairwiseDisjoint (fun i => T.filter fun b => c b = i) := by
        intro i _ j _ hij
        exact disjoint_left.mpr fun b hbi hbj =>
          hij ((mem_filter.mp hbi).2.symm.trans (mem_filter.mp hbj).2)
      have h1 := card_le_card hbi
      rw [card_biUnion hpw] at h1
      have h2 : ∑ _i ∈ used c A x, 1 ≤ ∑ i ∈ used c A x, (T.filter fun b => c b = i).card :=
        sum_le_sum fun i _ => csz_pos_of_no6 hc hno6 i
      simp only [sum_const, smul_eq_mul, mul_one] at h2
      exact h2.trans h1
    change R.card + (used c A x).card ≤ 13
    omega
  have hux2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ rdeg M A x - 1 ≤ rdeg M A z ∧ 1 ≤ ac A z ∧ ac A z ≤ 9 - rdeg M A x := by
    obtain ⟨hpA, hip, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
    obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
    have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
    have hspz := residual_split hA z
    have hdz := hd z
    have hzY : z ∉ Y := by
      intro hz
      have hgt7 := no_add_gt hc hA hmin (mem_nb.mp hz)
      have hbz := d_bound hM z
      omega
    exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, by omega, haz_pos, by omega⟩
  have hsum : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc
          _ = ∑ _p ∈ P, 1 := by
            refine sum_congr rfl fun p hp => ?_
            obtain ⟨y, hy, z, hz, he, _⟩ := hstep p hp
            have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
            have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
            rw [eq, card_singleton]
          _ = P.card := by simp
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  rw [hsum, hY] at hmass
  by_cases hrx8 : rdeg M A x = 8
  · have hP_le3 : P.card ≤ 3 := by
      have hW3 : W.card = 3 := by omega
      rw [← hW3]
      choose fy hfy fz hfz hfe _ _ hfaz using hstep
      refine card_le_card_of_injOn (fun p => if h : p ∈ P then fz p h else x) ?_ ?_
      · intro p hp
        have hp' : p ∈ P := mem_coe.mp hp
        simp only [hp', dite_true]; exact hfz p hp'
      · intro p hp q hq heq
        have hp' : p ∈ P := mem_coe.mp hp
        have hq' : q ∈ P := mem_coe.mp hq
        simp only [hp', hq', dite_true] at heq
        have h1 : p ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hp').1, by simp [hfe p hp']⟩
        have h2 : q ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hq').1, by rw [heq]; simp [hfe q hq']⟩
        have hle1 : (ai A (fz p hp')).card ≤ 1 := by
          have := hfaz p hp'; rw [← ac]; omega
        exact card_le_one.mp hle1 p h1 q h2
    have hux1 : (used c A x).card ≤ 1 := by rw [used_card hc hA]; omega
    rw [hrx8, show Nat.choose 8 2 = 28 by decide] at hmass
    omega
  · have hrx7 : rdeg M A x = 7 := by omega
    rw [hrx7, show Nat.choose 7 2 = 21 by decide] at hmass
    have hP_ge8 : 8 ≤ P.card := by omega
    have hW4 : W.card = 4 := by omega
    let pz (z : V) : Assign := P.filter (fun p => z ∈ p.1)
    have hP_sub : P ⊆ W.biUnion pz := by
      intro p hp
      obtain ⟨_, _, z, hz, he, _⟩ := hstep p hp
      exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hpz_le2 (z : V) (hz : z ∈ W) : (pz z).card ≤ 2 := by
      by_cases hne : (pz z).Nonempty
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
        obtain ⟨y, hy, z', hz', he, _, _, haz2⟩ := hstep p hpP
        have hzz : z = z' := by
          rw [he] at hzp
          have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
          exact (show z = y ∨ z = z' by simpa using hzp).resolve_left (fun e => hzY (e ▸ hy))
        subst hzz
        have hsub : pz z ⊆ ai A z := fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        exact (card_le_card hsub).trans (by rw [← ac]; omega)
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    have hsum_ge8 : 8 ≤ ∑ z ∈ W, (pz z).card :=
      hP_ge8.trans ((card_le_card hP_sub).trans card_biUnion_le)
    have hall2 (z : V) (hz : z ∈ W) : (pz z).card = 2 := by
      by_contra hne
      have hlt : (pz z).card < 2 := lt_of_le_of_ne (hpz_le2 z hz) hne
      have hsum_lt : ∑ w ∈ W, (pz w).card < ∑ _w ∈ W, 2 :=
        sum_lt_sum (fun w hw => hpz_le2 w hw) ⟨z, hz, hlt⟩
      simp only [sum_const, smul_eq_mul, hW4] at hsum_lt
      omega
    have hz_info (z : V) (hz : z ∈ W) :
        rdeg M A z = 6 ∧ ac A z = 2 ∧ (used c A z).card ≤ 3 := by
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (pz z).card by rw [hall2 z hz]; omega)
      obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
      obtain ⟨y, hy, z', hz', he, hrz, _, haz2⟩ := hstep p hpP
      have hzz : z = z' := by
        rw [he] at hzp
        have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
        exact (show z = y ∨ z = z' by simpa using hzp).resolve_left (fun e => hzY (e ▸ hy))
      subst hzz
      have hsub : pz z ⊆ ai A z := fun q hq =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
      have hac_ge2 : 2 ≤ ac A z := by
        have := card_le_card hsub; rw [hall2 z hz] at this; exact this
      have hspz := residual_split hA z
      have hdz := hd z
      have hbz := d_bound hM z
      have hrz6 : rdeg M A z = 6 := by omega
      have haz2' : ac A z = 2 := by omega
      have huz3 : (used c A z).card ≤ 3 := by rw [used_card hc hA]; omega
      exact ⟨hrz6, haz2', huz3⟩
    obtain ⟨z, hzW⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨hrz6, _, huz3⟩ := hz_info z hzW
    obtain ⟨p₁, p₂, hp12, hpz_eq⟩ := card_eq_two.mp (hall2 z hzW)
    have hp1 : p₁ ∈ pz z := hpz_eq ▸ mem_insert_self _ _
    have hp2 : p₂ ∈ pz z := hpz_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨y₁, hy₁, z₁, hz₁, he₁, _⟩ := hstep p₁ (mem_filter.mp hp1).1
    obtain ⟨y₂, hy₂, z₂, hz₂, he₂, _⟩ := hstep p₂ (mem_filter.mp hp2).1
    have hz1_eq : z = z₁ := by
      have hzp := (mem_filter.mp hp1).2; rw [he₁] at hzp
      have hzY : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      exact (show z = y₁ ∨ z = z₁ by simpa using hzp).resolve_left (fun e => hzY (e ▸ hy₁))
    have hz2_eq : z = z₂ := by
      have hzp := (mem_filter.mp hp2).2; rw [he₂] at hzp
      have hzY : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      exact (show z = y₂ ∨ z = z₂ by simpa using hzp).resolve_left (fun e => hzY (e ▸ hy₂))
    subst hz1_eq; subst hz2_eq
    have hy12 : y₁ ≠ y₂ := by
      intro heq
      have he12 : p₁.1 = p₂.1 := by rw [he₁, he₂, heq]
      exact hp12 (Prod.ext he12 (by
        have h := hA.2 p₁ (mem_filter.mp (mem_filter.mp hp1).1).1
          p₂ (mem_filter.mp (mem_filter.mp hp2).1).1
        by_contra hne
        exact (h hp12).1 he12))
    have hy1_not_nb : y₁ ∉ nb E z := by
      intro hm
      have h := mem_sdiff.mp (mem_nb.mp hm)
      exact h.2 (mem_image.mpr ⟨p₁, (mem_filter.mp (mem_filter.mp hp1).1).1, by rw [he₁, pair_comm]⟩)
    have hy2_not_nb : y₂ ∉ nb E z := by
      intro hm
      have h := mem_sdiff.mp (mem_nb.mp hm)
      exact h.2 (mem_image.mpr ⟨p₂, (mem_filter.mp (mem_filter.mp hp2).1).1, by rw [he₂, pair_comm]⟩)
    have hnbY_le5 : (nb E z ∩ Y).card ≤ 5 := by
      have hsub : nb E z ∩ Y ⊆ Y \ {y₁, y₂} := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
        refine mem_sdiff.mpr ⟨hw2, ?_⟩
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e => hy1_not_nb (e ▸ hw1), fun e => hy2_not_nb (e ▸ hw1)⟩
      have hle := card_le_card hsub
      have hsub12 : ({y₁, y₂} : B) ⊆ Y := by
        intro w hw; rcases (show w = y₁ ∨ w = y₂ by simpa using hw) with rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub12, card_pair hy12, hY, hrx7] at hle
      exact hle
    have hsp_nb := card_sdiff_add_card_inter (nb E z) Y
    rw [nb_card hrem2] at hsp_nb
    change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp_nb
    have hneW : (nb E z \ Y).Nonempty := card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hneW
    obtain ⟨hwE, hwY⟩ := mem_sdiff.mp hw
    have hwx : w ≠ x := by
      intro e; subst e
      have h := mem_nb.mp hwE; rw [pair_comm] at h
      exact (mem_sdiff.mp hzW).2 (mem_insert_of_mem (mem_nb.mpr h))
    have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
    obtain ⟨_, _, huw3⟩ := hz_info w hwW
    have h7 := no_add_gt hc hA hmin (mem_nb.mp hwE)
    rw [← used_card hc hA z, ← used_card hc hA w] at h7
    omega

-- ============================================================
-- Section 5: rdeg ≤ 5 for max_pd ≤ 8 (Steps 3, 2, 4 given no (rdeg=6, ac=2))
-- ============================================================

lemma sum_inter_incidence {α : Type*} [DecidableEq α] (A : Finset α) (f : α → B) (Y : B) :
    ∑ a ∈ A, (f a ∩ Y).card = ∑ y ∈ Y, (A.filter (fun a => y ∈ f a)).card := by
  calc
    _ = ∑ a ∈ A, ∑ y ∈ Y, (if y ∈ f a then 1 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_comm]
      simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_boole _ _

lemma used_card_le_four_of_rdeg_ge_five {L M : S} (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hr : 5 ≤ rdeg M A v) : (used c A v).card ≤ 4 := by
  have hsp := residual_split hA v
  have hdv := hd v
  have hbv := d_bound hM v
  rw [used_card hc hA]
  omega

lemma deg_E_add_td_le {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x y : V} {Z : B} (hxZ : x ∉ Z) (hy : y ∈ nb (remaining M A) x) :
    (nb (remaining M A) y ∩ Z).card + td M y + (used c A y).card ≤ 10 := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hbv := d_bound hM y
  have hsp := residual_split hA y
  have hxE : x ∈ nb (remaining M A) y := by
    apply mem_nb.mpr; rw [pair_comm]; exact mem_nb.mp hy
  have hinc : insert x (nb (remaining M A) y ∩ Z) ⊆ nb (remaining M A) y :=
    insert_subset_iff.mpr ⟨hxE, inter_subset_left⟩
  have hci := card_le_card hinc
  rw [card_insert_of_notMem (fun h => hxZ (mem_inter.mp h).2), nb_card hrem2] at hci
  rw [used_card hc hA]
  change (nb (remaining M A) y ∩ Z).card + 1 ≤ rdeg M A y at hci
  omega

lemma swap_tie_of_rdeg6_5 {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hrx : rdeg M A x = 6) (hrz : rdeg M A z = 5)
    (he : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    Valid c D ∧ phi M D = phi M A ∧
    rdeg M D x = 5 ∧ rdeg M D z = 6 ∧
    ac D z + 1 = ac A z ∧
    used c D z = (used c A z).erase i ∧
    (∀ w, w ≠ x → w ≠ z → used c D w = used c A w) ∧
    (∀ e ∈ remaining M A, x ∉ e → e ∈ remaining M D) := by
  have hxy := mem_pair_ne (mem_sdiff.mp he).1
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  intro D
  obtain ⟨hD, hDx, hDz, hrest⟩ := swap_rdeg hA hxy hxz hyz hp hix he
  change Valid c D at hD
  change rdeg M D x + 1 = rdeg M A x at hDx
  change rdeg M D z = rdeg M A z + 1 at hDz
  change ∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w at hrest
  have hphi : phi M D = phi M A := by
    have h := phi_swap_eq hxz hrest
    have hDx5 : rdeg M D x = 5 := by omega
    have hDz6 : rdeg M D z = 6 := by omega
    rw [hrx, hrz, hDx5, hDz6] at h
    omega
  have hacz : ac D z + 1 = ac A z := by
    have h1 := residual_split hD z; have h2 := residual_split hA z; omega
  have husedz : used c D z = (used c A z).erase i := by
    ext j
    simp only [used, mem_union, mem_erase, mem_pc]
    constructor
    · rintro (ht | ⟨q, hqD, hzq, rfl⟩)
      · refine ⟨?_, Or.inl ht⟩
        intro heq; subst heq
        exact (hA.1 _ hp).2 ⟨_, (mem_tc.mp ht).choose.2⟩ (mem_tc.mp ht).choose_spec.2
          |> fun hd => disjoint_left.mp hd (mem_tc.mp ht).choose_spec.1 (by simp)
      · rcases mem_insert.mp hqD with rfl | hqE
        · simp [hxz.symm, hyz.symm] at hzq
        · obtain ⟨hne, hqA⟩ := mem_erase.mp hqE
          refine ⟨?_, Or.inr ⟨q, hqA, hzq, rfl⟩⟩
          intro hji
          exact disjoint_left.mp ((hA.2 q hqA _ hp hne).2 hji) hzq (by simp)
    · rintro ⟨hji, ht | ⟨q, hqA, hzq, rfl⟩⟩
      · exact Or.inl ht
      · refine Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨?_, hqA⟩), hzq, rfl⟩
        intro heq; exact hji (congrArg Prod.snd heq)
  have husedw (w : V) (hwx : w ≠ x) (hwz : w ≠ z) : used c D w = used c A w := by
    ext j
    simp only [used, mem_union, mem_pc]
    constructor
    · rintro (ht | ⟨q, hqD, hwq, rfl⟩)
      · exact Or.inl ht
      · rcases mem_insert.mp hqD with rfl | hqE
        · have hwy : w = y := by simpa [hwx] using hwq
          subst hwy
          exact Or.inr ⟨({w, z}, i), hp, by simp, rfl⟩
        · exact Or.inr ⟨q, (mem_erase.mp hqE).2, hwq, rfl⟩
    · rintro (ht | ⟨q, hqA, hwq, rfl⟩)
      · exact Or.inl ht
      · by_cases hqp : q = ({y, z}, i)
        · subst hqp
          have hwy : w = y := by simpa [hwz] using hwq
          subst hwy
          exact Or.inr ⟨({x, w}, i), mem_insert_self _ _, by simp, rfl⟩
        · exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hqp, hqA⟩), hwq, rfl⟩
  have hkeep (e : B) (heA : e ∈ remaining M A) (hxe : x ∉ e) : e ∈ remaining M D := by
    obtain ⟨heP, heF⟩ := mem_sdiff.mp heA
    refine mem_sdiff.mpr ⟨heP, fun h => ?_⟩
    obtain ⟨q, hqD, hqe⟩ := mem_image.mp h
    rcases mem_insert.mp hqD with rfl | hqE
    · exact hxe (hqe ▸ mem_insert_self _ _)
    · exact heF (mem_image.mpr ⟨q, erase_subset _ _ hqE, hqe⟩)
  exact ⟨hD, hphi, by omega, by omega, hacz, husedz, husedw, hkeep⟩

lemma p_endpoint_in_W_of_rdeg6 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hux : (used c A x).card ≤ 3)
    {p : Entry} (hpA : p ∈ A) (hip : p.2 ∉ used c A x)
    (hne : (p.1 ∩ nb (remaining M A) x).Nonempty) :
    ∃ y ∈ nb (remaining M A) x, ∃ z ∈ (univ : B) \ insert x (nb (remaining M A) x),
      p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
  set Y := nb (remaining M A) x
  obtain ⟨y, hyp⟩ := hne
  obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
  obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
  have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
  obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
  have hrz5 : 5 ≤ rdeg M A z := by omega
  have hrz6 : rdeg M A z ≤ 6 := rdeg_le_six hL hM hd hno6 hc hA hmin z
  have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
  have hspz := residual_split hA z
  have hdz := hd z
  have haz_le2 : ac A z ≤ 2 := by
    by_contra! hgt2
    have haz3 : ac A z = 3 := by omega
    have hrz5eq : rdeg M A z = 5 := by omega
    let D := insert (({x, y} : B), p.2) (A.erase (({y, z} : B), p.2))
    obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hrz5eq (mem_nb.mp hyY) hp' hip
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change rdeg M D z = 6 at hDz6
    change ac D z + 1 = ac A z at hDaz
    exact hno62 D hD (fun F hF => hphi.symm ▸ hmin F hF) z hDz6 (by omega)
  have hzY : z ∉ Y := by
    intro hz
    have hp'' : (({z, y} : B), p.2) ∈ A := by rw [pair_comm]; exact hp'
    obtain ⟨_, hry⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hz) hp'' hip
    have huy := used_card_le_four_of_rdeg_ge_five hM hd hc hA (v := y) (by omega)
    have huz := used_card_le_four_of_rdeg_ge_five hM hd hc hA (v := z) hrz5
    have hrec := recolor_used_univ hA hmin (mem_nb.mp hyY) hp' hip
    have hfx_y : (univ : Finset I) \ used c A x ⊆ used c A y := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hyY)
      have hmem : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hfx_z : (univ : Finset I) \ used c A x ⊆ used c A z := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hz)
      have hmem : i ∈ used c A x ∪ used c A z := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hinter : (univ : Finset I) \ used c A x ⊆ used c A y ∩ used c A z :=
      subset_inter hfx_y hfx_z
    have hci := card_le_card hinter
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hci
    have hcu := card_union_add_card_inter (used c A y) (used c A z)
    rw [hrec, card_univ, Fintype.card_fin] at hcu
    omega
  exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩,
    he, hrz5, by omega, haz_pos, by omega⟩

lemma z_edge_common_color {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y₁ y₂ z₁ z₂ : V} {c₁ c₂ : I}
    (hrx : rdeg M A x = 6) (hrz₁ : 5 ≤ rdeg M A z₁) (hrz₂ : 5 ≤ rdeg M A z₂)
    (hy₁ : ({x, y₁} : B) ∈ remaining M A) (hy₂ : ({x, y₂} : B) ∈ remaining M A)
    (hp₁ : (({y₁, z₁} : B), c₁) ∈ A) (hp₂ : (({y₂, z₂} : B), c₂) ∈ A)
    (hc₁ : c₁ ∉ used c A x) (hc₂ : c₂ ∉ used c A x)
    (hzz : ({z₁, z₂} : B) ∈ remaining M A) :
    c₁ = c₂ ∧ (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 ∧
    used c A z₁ ∩ used c A z₂ = {c₁} ∧ ac A z₁ = 2 ∧ ac A z₂ = 2 ∧
    td M z₁ = 2 ∧ td M z₂ = 2 := by
  have hz₁z₂ := mem_pair_ne (mem_sdiff.mp hzz).1
  have hxz₁ : x ≠ z₁ := fun h => hc₁ (mem_union_right _ (mem_pc.mpr ⟨_, hp₁, by simp [h], rfl⟩))
  have hxz₂ : x ≠ z₂ := fun h => hc₂ (mem_union_right _ (mem_pc.mpr ⟨_, hp₂, by simp [h], rfl⟩))
  have hnx : x ∉ ({z₁, z₂} : B) := by simp [hxz₁, hxz₂]
  have hu₁ := used_card_le_four_of_rdeg_ge_five hM hd hc hA hrz₁
  have hu₂ := used_card_le_four_of_rdeg_ge_five hM hd hc hA hrz₂
  have hsp₁ := residual_split hA z₁; have hsp₂ := residual_split hA z₂
  have hd_le7 (z y : V) (col : I) (hrz : 5 ≤ rdeg M A z) (hy : ({x, y} : B) ∈ remaining M A)
      (hp : (({y, z} : B), col) ∈ A) (hcol : col ∉ used c A x) : pd M z ≤ 7 := by
    have hspz := residual_split hA z
    have hdz := hd z
    have hrz6 := rdeg_le_six hL hM hd hno6 hc hA hmin z
    by_contra! hgt7
    have hpd8 : pd M z = 8 := by omega
    by_cases h6 : rdeg M A z = 6
    · exact hno62 A hA hmin z h6 (by omega)
    · have h5 : rdeg M A z = 5 := by omega
      let D := insert (({x, y} : B), col) (A.erase (({y, z} : B), col))
      obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx h5 hy hp hcol
      change Valid c D at hD
      change phi M D = phi M A at hphi
      change rdeg M D z = 6 at hDz6
      change ac D z + 1 = ac A z at hDaz
      exact hno62 D hD (fun F hF => hphi.symm ▸ hmin F hF) z hDz6 (by omega)
  have hd₁ : pd M z₁ ≤ 7 := hd_le7 z₁ y₁ c₁ hrz₁ hy₁ hp₁ hc₁
  have hd₂ : pd M z₂ ≤ 7 := hd_le7 z₂ y₂ c₂ hrz₂ hy₂ hp₂ hc₂
  have ha₁_pos : 1 ≤ ac A z₁ := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp₁, by simp⟩⟩
  have ha₂_pos : 1 ≤ ac A z₂ := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp₂, by simp⟩⟩
  have hun : used c A z₁ ∪ used c A z₂ = univ := no_add hA hmin hzz
  have hc₁_mem : c₁ ∈ used c A z₁ := mem_union_right _ (mem_pc.mpr ⟨_, hp₁, by simp, rfl⟩)
  have hc₂_mem : c₂ ∈ used c A z₂ := mem_union_right _ (mem_pc.mpr ⟨_, hp₂, by simp, rfl⟩)
  have hsum_ge : 7 ≤ (used c A z₁).card + (used c A z₂).card := by
    have h := card_union_le (used c A z₁) (used c A z₂)
    rw [hun, card_univ, Fintype.card_fin] at h; exact h
  have hstep (u v y : V) (col : I)
      (hru : 5 ≤ rdeg M A u) (hrv : 5 ≤ rdeg M A v)
      (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
      (hy : ({x, y} : B) ∈ remaining M A) (hp : (({y, u} : B), col) ∈ A)
      (hcol : col ∉ used c A x) (huvE : ({u, v} : B) ∈ remaining M A) :
      rdeg M A u = 5 →
      (used c A u).card = 4 ∧ (used c A v).card = 4 ∧ used c A u ∩ used c A v = {col} := by
    intro hru5
    let D := insert (({x, y} : B), col) (A.erase (({y, u} : B), col))
    obtain ⟨hD, hphi, _, _, _, husedu, husedw, hkeep⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hru5 hy hp hcol
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change used c D u = (used c A u).erase col at husedu
    change ∀ w, w ≠ x → w ≠ u → used c D w = used c A w at husedw
    change ∀ e ∈ remaining M A, x ∉ e → e ∈ remaining M D at hkeep
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hphi.symm ▸ hmin E hE
    have hnx' : x ∉ ({u, v} : B) := by simp [hxu, hxv]
    have hunD := no_add hD hminD (hkeep _ huvE hnx')
    rw [husedu, husedw v hxv.symm huv.symm] at hunD
    have hcol_u : col ∈ used c A u := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    have hcu := used_card_le_four_of_rdeg_ge_five hM hd hc hA hru
    have hcv := used_card_le_four_of_rdeg_ge_five hM hd hc hA hrv
    have her : ((used c A u).erase col).card + 1 = (used c A u).card :=
      card_erase_add_one hcol_u
    have hci := card_union_add_card_inter ((used c A u).erase col) (used c A v)
    rw [hunD, card_univ, Fintype.card_fin] at hci
    have h4u : (used c A u).card = 4 := by omega
    have h4v : (used c A v).card = 4 := by omega
    have hdisj : (used c A u).erase col ∩ used c A v = ∅ := card_eq_zero.mp (by omega)
    have hcol_v : col ∈ used c A v := by
      have hmem : col ∈ (used c A u).erase col ∪ used c A v := by rw [hunD]; exact mem_univ col
      exact (mem_union.mp hmem).resolve_left (notMem_erase col _)
    have heq : used c A u ∩ used c A v = {col} := by
      ext j
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hju, hjv⟩
        by_contra hne
        exact notMem_empty j (hdisj ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hju⟩, hjv⟩)
      · rintro rfl; exact ⟨hcol_u, hcol_v⟩
    exact ⟨h4u, h4v, heq⟩
  have hrz₁5 : rdeg M A z₁ = 5 := by
    by_contra hne
    have hrz₁6 : rdeg M A z₁ = 6 := by omega
    have ha₁ : ac A z₁ = 1 := by omega
    have hbv₁ := d_bound hM z₁
    have h3 : (used c A z₁).card ≤ 3 := by rw [used_card hc hA]; omega
    have hrz₂5 : rdeg M A z₂ = 5 := by
      by_contra hne2
      have ha₂ : ac A z₂ = 1 := by omega
      have hbv₂ := d_bound hM z₂
      have h32 : (used c A z₂).card ≤ 3 := by rw [used_card hc hA]; omega
      omega
    have h := hstep z₂ z₁ y₂ c₂ hrz₂ hrz₁ hxz₂ hxz₁ hz₁z₂.symm hy₂ hp₂ hc₂
      (by rw [pair_comm]; exact hzz) hrz₂5
    omega
  obtain ⟨h4₁, h4₂, hint₁⟩ := hstep z₁ z₂ y₁ c₁ hrz₁ hrz₂ hxz₁ hxz₂ hz₁z₂ hy₁ hp₁ hc₁ hzz hrz₁5
  have hrz₂5 : rdeg M A z₂ = 5 := by
    by_contra hne
    have hbv₂ := d_bound hM z₂
    rw [used_card hc hA] at h4₂
    omega
  obtain ⟨_, _, hint₂⟩ := hstep z₂ z₁ y₂ c₂ hrz₂ hrz₁ hxz₂ hxz₁ hz₁z₂.symm hy₂ hp₂ hc₂
    (by rw [pair_comm]; exact hzz) hrz₂5
  rw [inter_comm] at hint₂
  have hc_eq : c₁ = c₂ := singleton_injective (hint₁.symm.trans hint₂)
  have hbv₁ := d_bound hM z₁; have hbv₂ := d_bound hM z₂
  rw [used_card hc hA] at h4₁ h4₂
  exact ⟨hc_eq, by rw [used_card hc hA]; omega, by rw [used_card hc hA]; omega,
    hint₁, by omega, by omega, by omega, by omega⟩

lemma lin_disj_pair_triple {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {T : ↑(Triples M)} {u v : V} (huv : u ≠ v) (hu : u ∈ T.1) (hv : v ∈ T.1) :
    ({u, v} : B) ∉ Pairs M := by
  intro hp
  have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
  have hne : ({u, v} : B) ≠ T.1 := by
    intro h; rw [← h, card_pair huv] at hT3; omega
  have hlin := QuadFrame.linear hL ({u, v} : B) (QuadCore.subset hM (mem_filter.mp hp).1)
    T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
  have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ T.1 := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
  have hc := card_le_card hsub
  rw [card_pair huv] at hc
  omega

lemma sdiff_union_sdiff_eq_sdiff_inter {α : Type*} [DecidableEq α] [Fintype α]
    (s t : Finset α) :
    ((univ : Finset α) \ s) ∪ ((univ : Finset α) \ t) = (univ : Finset α) \ (t ∩ s) := by
  ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · exact h h2
    · exact h h1
  · intro h
    by_cases hs : i ∈ s
    · exact Or.inr (fun ht => h ⟨ht, hs⟩)
    · exact Or.inl hs

set_option maxHeartbeats 800000 in
lemma step3_no_rdeg6_td2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax1 : ac A x = 1) (htx2 : td M x = 2) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hspx := residual_split hA x
  have hdx7 : pd M x = 7 := by omega
  have hqdx0 : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 := by
    have hq := d_bound_quad hM x; omega
  have hux3 : (used c A x).card = 3 := by rw [used_card hc hA, htx2, hax1]
  have hti2 : (ti (M := M) x).card = 2 := by rw [ti_card, htx2]
  obtain ⟨T₁, T₂, hT12, htiEq⟩ := card_eq_two.mp hti2
  have hT1m : T₁ ∈ ti (M := M) x := htiEq ▸ mem_insert_self T₁ {T₂}
  have hT2m : T₂ ∈ ti (M := M) x := htiEq ▸ mem_insert_of_mem (mem_singleton_self T₂)
  have hT1x : x ∈ T₁.1 := (mem_filter.mp hT1m).2
  have hT2x : x ∈ T₂.1 := (mem_filter.mp hT2m).2
  have hTcard3 (T : ↑(Triples M)) (hxT : x ∈ T.1) : T.1.card = 3 := by
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hne4 : T.1.card ≠ 4 := by
      intro h4'
      have hpos : 0 < (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
        card_pos.mpr ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, h4', hxT⟩⟩
      omega
    omega
  have hT1c : T₁.1.card = 3 := hTcard3 T₁ hT1x
  have hT2c : T₂.1.card = 3 := hTcard3 T₂ hT2x
  have hcT12 : c T₁ ≠ c T₂ := hc T₁ T₂ hT12 ⟨x, mem_inter.mpr ⟨hT1x, hT2x⟩⟩
  have hai1 : (ai A x).card = 1 := hax1
  obtain ⟨p₀, hp₀eq⟩ := card_eq_one.mp hai1
  have hp₀m : p₀ ∈ ai A x := hp₀eq ▸ mem_singleton_self p₀
  have hp₀A : p₀ ∈ A := (mem_filter.mp hp₀m).1
  have hxp₀ : x ∈ p₀.1 := (mem_filter.mp hp₀m).2
  obtain ⟨w₀, hw₀x, hp₀1⟩ := ends (pair2 (hA.1 p₀ hp₀A).1) hxp₀
  have hp₀A' : (({x, w₀} : B), p₀.2) ∈ A := by simpa [← hp₀1] using hp₀A
  set i₁ := c T₁; set i₂ := c T₂; set i₃ := p₀.2
  have hi3_ne1 : i₃ ≠ i₁ := by
    intro h; exact disjoint_left.mp ((hA.1 p₀ hp₀A).2 T₁ h.symm) hT1x hxp₀
  have hi3_ne2 : i₃ ≠ i₂ := by
    intro h; exact disjoint_left.mp ((hA.1 p₀ hp₀A).2 T₂ h.symm) hT2x hxp₀
  have husedx_eq : used c A x = {i₁, i₂, i₃} := by
    ext j; simp only [used, mem_union, mem_tc, mem_pc, mem_insert, mem_singleton]
    constructor
    · rintro (⟨T, hxT, rfl⟩ | ⟨q, hqA, hxq, rfl⟩)
      · have hTmem : T ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hxT⟩
        rcases (show T = T₁ ∨ T = T₂ by simpa using hTmem) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hqmem : q ∈ ({p₀} : Assign) := hp₀eq ▸ mem_filter.mpr ⟨hqA, hxq⟩
        rw [show q = p₀ by simpa using hqmem]; exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨T₁, hT1x, rfl⟩
      · exact Or.inl ⟨T₂, hT2x, rfl⟩
      · exact Or.inr ⟨p₀, hp₀A, hxp₀, rfl⟩
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by
    change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  -- R.card ≤ 8 via pigeonhole_triple_not_size3 + csz_pos_of_no6
  have hR_le8 : R.card ≤ 8 := by
    have hsumR : R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
      rw [show R = ((univ : Finset I) \ used c A x).biUnion (cblk c) from by
        ext b; simp [R, cblk]]
      rw [card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    by_cases h1 : csz c i₁ = 1
    · have hle : ∀ j ∈ (univ : Finset I) \ used c A x, csz c j ≤ 2 := by
        intro j hj
        have hjx : j ∉ tc c x := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h)
        exact pigeonhole_triple_not_size3 hc hbal hT1x hT1c h1 hjx
      calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
        _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum hle
        _ = ((univ : Finset I) \ used c A x).card * 2 := by simp
        _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
    · by_cases h2 : csz c i₂ = 1
      · have hle : ∀ j ∈ (univ : Finset I) \ used c A x, csz c j ≤ 2 := by
          intro j hj
          have hjx : j ∉ tc c x := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h)
          exact pigeonhole_triple_not_size3 hc hbal hT2x hT2c h2 hjx
        calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
          _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum hle
          _ = ((univ : Finset I) \ used c A x).card * 2 := by simp
          _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
      · have hp1 := csz_pos_of_no6 hc hno6 i₁
        have hp2 := csz_pos_of_no6 hc hno6 i₂
        have hp3 := csz_pos_of_no6 hc hno6 i₃
        have htot : (Triples M).card = ∑ j : I, csz c j := by
          rw [← card_attach]
          have hun : (Triples M).attach = (univ : Finset I).biUnion (cblk c) := by
            ext b; simp [cblk]
          rw [hun, card_biUnion (fun a _ b _ hab => by
            change Disjoint (cblk c a) (cblk c b)
            rw [disjoint_left]; intro T hTa hTb
            exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
          rfl
        have hsplit : ∑ j : I, csz c j =
            ∑ j ∈ used c A x, csz c j + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
          rw [← sum_sdiff (subset_univ (used c A x))]; ring
        have hu_sum : ∑ j ∈ used c A x, csz c j = csz c i₁ + csz c i₂ + csz c i₃ := by
          rw [husedx_eq, sum_insert (by simp [hcT12, hi3_ne1.symm]),
            sum_insert (by simp [hi3_ne2.symm]), sum_singleton]; ring
        have hlc := large_count hL hM
        omega
  -- Decompose W = {u₁, u₂, v₁, v₂, w₀}
  obtain ⟨u₁, u₂, hu12, hT1er⟩ := card_eq_two.mp (show (T₁.1.erase x).card = 2 by
    rw [card_erase_of_mem hT1x, hT1c])
  obtain ⟨v₁, v₂, hv12, hT2er⟩ := card_eq_two.mp (show (T₂.1.erase x).card = 2 by
    rw [card_erase_of_mem hT2x, hT2c])
  have hT1eq : T₁.1 = {x, u₁, u₂} := by
    rw [← insert_erase hT1x, hT1er]
  have hT2eq : T₂.1 = {x, v₁, v₂} := by
    rw [← insert_erase hT2x, hT2er]
  have hu1x : u₁ ≠ x := (mem_erase.mp (hT1er ▸ mem_insert_self u₁ {u₂})).1
  have hu2x : u₂ ≠ x := (mem_erase.mp (hT1er ▸ mem_insert_of_mem (mem_singleton_self u₂))).1
  have hv1x : v₁ ≠ x := (mem_erase.mp (hT2er ▸ mem_insert_self v₁ {v₂})).1
  have hv2x : v₂ ≠ x := (mem_erase.mp (hT2er ▸ mem_insert_of_mem (mem_singleton_self v₂))).1
  have hT12_inter : (T₁.1.erase x) ∩ (T₂.1.erase x) = ∅ := by
    ext w; simp only [mem_inter, mem_erase, notMem_empty, iff_false]
    rintro ⟨⟨hwx, hw1⟩, ⟨_, hw2⟩⟩
    have hlin := QuadFrame.linear hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
      T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT12 (Subtype.ext e))
    have hsub : ({x, w} : B) ⊆ T₁.1 ∩ T₂.1 := by
      intro a ha; rcases (show a = x ∨ a = w by simpa using ha) with rfl | rfl
      · exact mem_inter.mpr ⟨hT1x, hT2x⟩
      · exact mem_inter.mpr ⟨hw1, hw2⟩
    have hc := card_le_card hsub; rw [card_pair hwx.symm] at hc; omega
  have hw0_not_T1 : w₀ ∉ T₁.1 := fun hw =>
    lin_disj_pair_triple hL hM hw₀x.symm hT1x hw (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
  have hw0_not_T2 : w₀ ∉ T₂.1 := fun hw =>
    lin_disj_pair_triple hL hM hw₀x.symm hT2x hw (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
  have hu1W : u₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hu1x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hu1x.symm hT1x (by simp [hT1eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hu2W : u₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hu2x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hu2x.symm hT1x (by simp [hT1eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hv1W : v₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hv1x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hv1x.symm hT2x (by simp [hT2eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hv2W : v₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hv2x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hv2x.symm hT2x (by simp [hT2eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hw0W : w₀ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw₀x, false_or]
    intro h; exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨_, hp₀A', rfl⟩)⟩
  have hWeq : W = {u₁, u₂, v₁, v₂, w₀} := by
    have hsub : ({u₁, u₂, v₁, v₂, w₀} : B) ⊆ W := by
      intro z hz; rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hz) with
        rfl | rfl | rfl | rfl | rfl <;> assumption
    have hdisj (a : V) (ha1 : a ∈ ({u₁, u₂} : B)) (ha2 : a ∈ ({v₁, v₂} : B)) : False :=
      notMem_empty a (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ ha1, hT2er ▸ ha2⟩)
    have hcard5 : ({u₁, u₂, v₁, v₂, w₀} : B).card = 5 := by
      have hu1v1 : u₁ ≠ v₁ := fun e => hdisj u₁ (by simp) (by simp [e])
      have hu1v2 : u₁ ≠ v₂ := fun e => hdisj u₁ (by simp) (by simp [e])
      have hu2v1 : u₂ ≠ v₁ := fun e => hdisj u₂ (by simp) (by simp [e])
      have hu2v2 : u₂ ≠ v₂ := fun e => hdisj u₂ (by simp) (by simp [e])
      have hu1w : u₁ ≠ w₀ := fun e => hw0_not_T1 (by simp [hT1eq, ← e])
      have hu2w : u₂ ≠ w₀ := fun e => hw0_not_T1 (by simp [hT1eq, ← e])
      have hv1w : v₁ ≠ w₀ := fun e => hw0_not_T2 (by simp [hT2eq, ← e])
      have hv2w : v₂ ≠ w₀ := fun e => hw0_not_T2 (by simp [hT2eq, ← e])
      simp [card_insert_of_notMem, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2, hu1w, hu2w, hv1w, hv2w]
    exact (eq_of_subset_of_card_le hsub (by rw [hW, hcard5])).symm
  -- P structure and |P| ≥ 5
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_of_rdeg6 hL hM hd hno6 hc hno62 hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_ge5 : 5 ≤ P.card := by
    have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
    rw [hsumP, hux3, hY, show Nat.choose 6 2 = 15 by decide] at hmass
    change 48 ≤ 15 + 3 * R.card + 2 * P.card at hmass
    omega
  -- Z, pz, Z₂ setup
  let Z := P.biUnion (fun p => p.1 \ Y)
  let pz (z : V) : Assign := P.filter (fun p => z ∈ p.1)
  have hzW : Z ⊆ W := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hzW hz)).2 (mem_insert_of_mem h)
  have hpz_mem {p : Entry} (hp : p ∈ P) : ∃! z ∈ Z, z ∈ p.1 := by
    obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
    have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
    refine ⟨z, ⟨hzZ, by simp [he]⟩, fun w ⟨hwZ, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_left (fun e => hzY hwZ (e ▸ hy))
  have hpz_card_bounds (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ ac A z ≤ 2 ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, hdw, _, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    exact ⟨hpos, card_le_card hsub, haw2, hrw, hdw⟩
  have hpz_sum : P.card = ∑ z ∈ Z, (pz z).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      constructor
      · intro hp; obtain ⟨z, ⟨hzZ, hzp⟩, _⟩ := hpz_mem hp; exact ⟨z, hzZ, hp, hzp⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hun, card_biUnion (fun a ha b hb hab => by
      change Disjoint (pz a) (pz b); rw [disjoint_left]; intro p hpa hpb
      obtain ⟨z, _, huniq⟩ := hpz_mem (mem_filter.mp hpa).1
      exact hab ((huniq a ⟨ha, (mem_filter.mp hpa).2⟩).trans (huniq b ⟨hb, (mem_filter.mp hpb).2⟩).symm))]
  have hkw0 : (pz w₀).card ≤ 1 := by
    by_cases hw : w₀ ∈ Z
    · have hsub : insert (({x, w₀} : B), i₃) (pz w₀) ⊆ ai A w₀ := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hp₀A', by simp⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
      have hnot : (({x, w₀} : B), i₃) ∉ pz w₀ := fun h =>
        (mem_filter.mp (mem_filter.mp h).1).2.1 (by simp [husedx_eq])
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hle
      have := (hpz_card_bounds w₀ hw).2.2.1
      change (pz w₀).card + 1 ≤ ac A w₀ at hle; omega
    · have hemp : pz w₀ = ∅ := by
        ext p; simp only [pz, mem_filter, notMem_empty, iff_false, not_and]
        intro hp hw'
        have hwY : w₀ ∉ Y := fun h => (mem_sdiff.mp hw0W).2 (mem_insert_of_mem h)
        exact hw (mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hw', hwY⟩⟩)
      rw [hemp, card_empty]; omega
  let Z₂ := Z.filter (fun z => (pz z).card = 2)
  have hP_eq_Z : P.card = Z.card + Z₂.card := by
    rw [hpz_sum]
    have hsplit : ∑ z ∈ Z, (pz z).card = ∑ z ∈ Z, (1 + if (pz z).card = 2 then 1 else 0) := by
      refine sum_congr rfl fun z hz => ?_
      have hb := hpz_card_bounds z hz
      split_ifs <;> omega
    rw [hsplit, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole]
    simp [Z₂]
  -- Helper: any p ∈ pz z gives ({x, y} ∈ E, ({y, z}, p.2) ∈ A, p.2 ∉ used x)
  have hpz_info {z : V} {p : Entry} (hz : z ∈ Z) (hp : p ∈ pz z) :
      ∃ y ∈ Y, p.1 = {y, z} ∧ (({y, z} : B), p.2) ∈ A ∧ p.2 ∉ used c A x := by
    obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hpP
    have hzw : z = w := by
      rw [he] at hzp
      exact (show z = y ∨ z = w by simpa using hzp).resolve_left (fun e => hzY hz (e ▸ hy))
    subst hzw
    exact ⟨y, hy, he, by simpa [← he] using (mem_filter.mp hpP).1, (mem_filter.mp hpP).2.1⟩
  -- Key lemma: NO E-edge between Z₂ and Z
  have hZ2_no_edge {z z' : V} (hz : z ∈ Z₂) (hz' : z' ∈ Z) : ({z, z'} : B) ∉ E := by
    intro hzz
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp (mem_filter.mp hz).2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    obtain ⟨y₁, hy₁, _, hp₁A, hc₁⟩ := hpz_info hzZ hp₁
    obtain ⟨y₂, hy₂, _, hp₂A, hc₂⟩ := hpz_info hzZ hp₂
    obtain ⟨q, hq⟩ := card_pos.mp (hpz_card_bounds z' hz').1
    obtain ⟨yq, hyq, _, hqA, hcq⟩ := hpz_info hz' hq
    have hrz := (hpz_card_bounds z hzZ).2.2.2.1
    have hrz' := (hpz_card_bounds z' hz').2.2.2.1
    have h1 := (z_edge_common_color hL hM hd hno6 hc hno62 hA hmin hrx hrz hrz'
      (mem_nb.mp hy₁) (mem_nb.mp hyq) hp₁A hqA hc₁ hcq hzz).1
    have h2 := (z_edge_common_color hL hM hd hno6 hc hno62 hA hmin hrx hrz hrz'
      (mem_nb.mp hy₂) (mem_nb.mp hyq) hp₂A hqA hc₂ hcq hzz).1
    have hcol : p₁.2 = p₂.2 := h1.trans h2.symm
    have hdisj := (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
      p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).2 hcol
    exact disjoint_left.mp hdisj (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
  -- Properties of any z ∈ Z₂: Py z (2 Y-endpoints), all y ∈ (nb E z ∩ Y) ∪ Py z satisfy F(x) ∪ F(z) ⊆ used y
  have hZ2_props {z : V} (hz : z ∈ Z₂) :
      z ≠ w₀ ∧ ac A z = 2 ∧ rdeg M A z = 5 ∧ pd M z = 7 ∧ td M z ≤ 2 ∧
      (M.filter fun b => b.card = 4 ∧ z ∈ b).card = 0 ∧
      (∃ Py : B, Py ⊆ Y ∧ Disjoint Py (nb E z) ∧ Py.card = 2 ∧
        (∀ y ∈ Py, ({y, z} : B) ∈ Pairs M) ∧
        ∀ y ∈ (nb E z ∩ Y) ∪ Py,
          ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y) := by
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    have hcard2 : (pz z).card = 2 := (mem_filter.mp hz).2
    have hzw0 : z ≠ w₀ := fun e => by rw [e] at hcard2; omega
    have hb := hpz_card_bounds z hzZ
    have hrz6 := rdeg_le_six hL hM hd hno6 hc hA hmin z
    have hsp := residual_split hA z
    have hdz := hd z
    have hbq := d_bound_quad hM z
    have hac2 : ac A z = 2 := by omega
    have hrz5 : rdeg M A z = 5 := by
      by_contra hne
      exact hno62 A hA hmin z (by omega) hac2
    have hpd7 : pd M z = 7 := by omega
    have htd2 : td M z ≤ 2 := by omega
    have hqd0 : (M.filter fun b => b.card = 4 ∧ z ∈ b).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (M.filter fun b => b.card = 4 ∧ z ∈ b).card := by omega
      have htd1 : 1 ≤ td M z := by
        obtain ⟨b, hb'⟩ := card_pos.mp hpos
        obtain ⟨hbM, hb4, hzb⟩ := mem_filter.mp hb'
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hbM, by omega⟩, hzb⟩⟩
      -- if qd ≥ 1 then td = 1 and qd = 1, wait: 7 + 2*1 + 1 = 10 ≤ 11!
      -- Wait: if z ∈ T₁ or T₂ (which has size 3!), then z ALREADY has 1 size-3 triple!
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have htd2' : 2 ≤ td M z := by
        obtain ⟨Q, hQ⟩ := card_pos.mp hpos
        obtain ⟨hQM, hQ4, hzQ⟩ := mem_filter.mp hQ
        have hQT : Q ∈ (Triples M).filter (fun b => z ∈ b) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hQM, by omega⟩, hzQ⟩
        rcases hzT with h1 | h2
        · have hne' : Q ≠ T₁.1 := fun e => by rw [e, hT1c] at hQ4; omega
          have hsub : ({Q, T₁.1} : S) ⊆ (Triples M).filter (fun b => z ∈ b) := by
            intro b hb'; rcases (show b = Q ∨ b = T₁.1 by simpa using hb') with rfl | rfl
            · exact hQT
            · exact mem_filter.mpr ⟨T₁.2, h1⟩
          have hc' := card_le_card hsub; rw [card_pair hne'] at hc'; exact hc'
        · have hne' : Q ≠ T₂.1 := fun e => by rw [e, hT2c] at hQ4; omega
          have hsub : ({Q, T₂.1} : S) ⊆ (Triples M).filter (fun b => z ∈ b) := by
            intro b hb'; rcases (show b = Q ∨ b = T₂.1 by simpa using hb') with rfl | rfl
            · exact hQT
            · exact mem_filter.mpr ⟨T₂.2, h2⟩
          have hc' := card_le_card hsub; rw [card_pair hne'] at hc'; exact hc'
      omega
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp hcard2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    obtain ⟨y₁, hy₁, he₁, hp₁A, hc₁⟩ := hpz_info hzZ hp₁
    obtain ⟨y₂, hy₂, he₂, hp₂A, hc₂⟩ := hpz_info hzZ hp₂
    have hy12 : y₁ ≠ y₂ := fun e =>
      (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
        p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).1 (by rw [he₁, he₂, e])
    refine ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, {y₁, y₂}, ?_, ?_, card_pair hy12, ?_, ?_⟩
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl <;> assumption
    · rw [disjoint_left]; intro y hy hnb
      have hF := (mem_sdiff.mp (mem_nb.mp hnb)).2
      rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact hF (mem_image.mpr ⟨({y, z}, p₁.2), hp₁A, pair_comm y z⟩)
      · exact hF (mem_image.mpr ⟨({y, z}, p₂.2), hp₂A, pair_comm y z⟩)
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact (hA.1 _ hp₁A).1
      · exact (hA.1 _ hp₂A).1
    · intro y hy i hi
      rcases mem_union.mp hy with hyE | hyP
      · obtain ⟨hyEz, hyY⟩ := mem_inter.mp hyE
        rcases mem_union.mp hi with hix | hiz
        · have hun := no_add hA hmin (mem_nb.mp hyY)
          have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
        · have hun := no_add hA hmin (mem_nb.mp hyEz)
          have hm : i ∈ used c A z ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hiz).2
      · rcases (show y = y₁ ∨ y = y₂ by simpa using hyP) with rfl | rfl
        · rcases mem_union.mp hi with hix | hiz
          · have hun := no_add hA hmin (mem_nb.mp hy₁)
            have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
          · have hun := recolor_used_univ hA hmin (mem_nb.mp hy₁) hp₁A hc₁
            have hm : i ∈ used c A y ∪ used c A z := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiz).2
        · rcases mem_union.mp hi with hix | hiz
          · have hun := no_add hA hmin (mem_nb.mp hy₂)
            have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
          · have hun := recolor_used_univ hA hmin (mem_nb.mp hy₂) hp₂A hc₂
            have hm : i ∈ used c A y ∪ used c A z := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiz).2
  -- Cross-edge identity and upper bound from used_cover_stats
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]
    rw [pair_comm z y, and_comm]
  have hcovR : 24 ≤ (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) + P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (7 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, hux3, hY, sum_inter_incidence] at hcov
    exact hcov
  have hR_le_td (y : V) : (R.filter (fun b => y ∈ b.1)).card ≤ td M y := by
    rw [← ti_card]
    exact card_le_card fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  -- Helper: bound e_E(Z, Y) using a set S ⊆ Y of vertices with (used c A y).card ≥ k
  have hcross_bound (S : B) (hSY : S ⊆ Y) (k : ℕ) (hk : 4 ≤ k)
      (hS : ∀ y ∈ S, k ≤ (used c A y).card) :
      (∑ z ∈ Z, (nb E z ∩ Y).card) + (k - 4) * S.card ≤ 12 + P.card := by
    rw [hcross]
    have hsum_le : ∑ y ∈ Y, ((nb E y ∩ Z).card + (R.filter (fun b => y ∈ b.1)).card) ≤
        ∑ y ∈ Y, (6 - if y ∈ S then (k - 4) else 0) := by
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hr := hR_le_td y
      have h4 : 4 ≤ (used c A y).card := by
        have hsub : (univ : Finset I) \ used c A x ⊆ used c A y := by
          intro i hi
          have hun := hfull y hy
          have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3] at hle
        exact hle
      split_ifs with hyS
      · have hky := hS y hyS; omega
      · omega
    rw [sum_add_distrib] at hsum_le
    have hrhs : ∑ y ∈ Y, (6 - if y ∈ S then (k - 4) else 0) + (k - 4) * S.card = 36 := by
      have hpt (y : V) : (6 - if y ∈ S then (k - 4) else 0) + (if y ∈ S then (k - 4) else 0) = 6 := by
        split_ifs with hyS
        · have := hS y hyS; have := card_le_univ (used c A y); rw [Fintype.card_fin] at this; omega
        · omega
      have hs := sum_congr rfl fun y (_ : y ∈ Y) => hpt y
      rw [sum_add_distrib, sum_const, smul_eq_mul, hY] at hs
      have hSsum : ∑ y ∈ Y, (if y ∈ S then (k - 4) else 0) = (k - 4) * S.card := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSY, sum_const, smul_eq_mul, mul_comm]
      rw [hSsum] at hs; exact hs
    omega
  -- Split by Z.card ≤ 5
  have hZle5 : Z.card ≤ 5 := by rw [← hW]; exact card_le_card hzW
  have hZ2_le : Z₂.card ≤ Z.card := card_le_card (filter_subset _ _)
  have hZge3 : 3 ≤ Z.card := by omega
  interval_cases hZc : Z.card
  · -- Case Z.card = 3: Z₂.card ≥ 2
    have hZ2_ge2 : 2 ≤ Z₂.card := by omega
    have hWZ2 : (W \ Z).card = 2 := by rw [card_sdiff_of_subset hzW, hW, hZc]
    have hZ_no_edge (z z' : V) (hz : z ∈ Z) (hz' : z' ∈ Z) : ({z, z'} : B) ∉ E := by
      by_cases h1 : z ∈ Z₂
      · exact hZ2_no_edge h1 hz'
      · by_cases h2 : z' ∈ Z₂
        · intro he; rw [pair_comm] at he; exact hZ2_no_edge h2 hz he
        · intro he
          have hne := mem_pair_ne (mem_sdiff.mp he).1
          have hsub : Z₂ ⊆ (Z.erase z).erase z' := fun w hw =>
            mem_erase.mpr ⟨fun e => h2 (e ▸ hw), mem_erase.mpr ⟨fun e => h1 (e ▸ hw), (mem_filter.mp hw).1⟩⟩
          have hc' := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hz'⟩), card_erase_of_mem hz, hZc] at hc'
          omega
    have hdegY_ge3 (z : V) (hz : z ∈ Z) : 3 ≤ (nb E z ∩ Y).card := by
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2] at hsp
      have hsub : nb E z \ Y ⊆ W \ Z := by
        intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hz (mem_nb.mpr h)
        have hwZ : w ∉ Z := fun h => hZ_no_edge z w hz h (mem_nb.mp hwe)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
      have hle := card_le_card hsub; rw [hWZ2] at hle
      have hrz := (hpz_card_bounds z hz).2.2.2.1
      change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
      omega
    have he_ge9 : 9 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
      calc 9 = ∑ _z ∈ Z, 3 := by rw [sum_const, smul_eq_mul, hZc]
        _ ≤ _ := sum_le_sum hdegY_ge3
    -- Every z ∈ Z₂ has td M z = 2, 2nd triple T' with c T' ∈ used c A x, AND W \ Z ⊆ nb E z!
    have hZ2_exact (z : V) (hz : z ∈ Z₂) :
        W \ Z ⊆ nb E z ∧
        ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ ∧ T'.1.card = 3 ∧
          c T' ∈ used c A x ∧ (T'.1 ∩ Y).card = 1 := by
      have hzZ : z ∈ Z := (mem_filter.mp hz).1
      obtain ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, Py, hPyY, hPyD, hPy2, hPyM, hPyUsed⟩ := hZ2_props hz
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py :=
        disjoint_of_subset_left inter_subset_left hPyD.symm
      have hS_card : ((nb E z ∩ Y) ∪ Py).card = (nb E z ∩ Y).card + 2 := by
        rw [card_union_of_disjoint hS_disj, hPy2]
      have hS_ge5 : 5 ≤ ((nb E z ∩ Y) ∪ Py).card := by have := hdegY_ge3 z hzZ; omega
      have hne_6 : ¬ 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
        intro h6
        have hcb := hcross_bound ((nb E z ∩ Y) ∪ Py) hS_sub 6 (by omega) (fun y hy =>
          h6.trans (card_le_card (hPyUsed y hy)))
        have hP6 : P.card ≤ 6 := by omega
        omega
      -- Therefore |used c A z ∩ used c A x| ≥ 2!
      have huz_inter : 2 ≤ (used c A z ∩ used c A x).card := by
        have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
        rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hne_6
        omega
      -- Since both absorbed edges of z have colors in pz z (∉ used c A x), tc c z ∩ used c A x has size ≥ 2!
      have hpc_disj : Disjoint (pc A z) (used c A x) := by
        rw [disjoint_left]; intro i hi hix
        obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
        have hq_sub : pz z ⊆ ai A z := fun a ha =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
        have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [(mem_filter.mp hz).2]; exact hac2.le)
        have hqpz : q ∈ pz z := heq ▸ mem_filter.mpr ⟨hqA, hzq⟩
        exact (mem_filter.mp (mem_filter.mp hqpz).1).2.1 hix
      have htc_inter : used c A z ∩ used c A x ⊆ tc c z ∩ used c A x := by
        intro i hi; obtain ⟨huz, hux⟩ := mem_inter.mp hi
        rcases mem_union.mp huz with ht | hp
        · exact mem_inter.mpr ⟨ht, hux⟩
        · exact (disjoint_left.mp hpc_disj hp hux).elim
      have htc_ge2 : 2 ≤ (tc c z ∩ used c A x).card := huz_inter.trans (card_le_card htc_inter)
      have htd_eq2 : td M z = 2 := by
        have hle := card_le_card (inter_subset_left : tc c z ∩ used c A x ⊆ tc c z)
        rw [tc_card hc] at hle; omega
      have htc_sub : tc c z ⊆ used c A x := by
        have hle : (tc c z).card ≤ (tc c z ∩ used c A x).card := by rw [tc_card hc]; omega
        have heq := eq_of_subset_of_card_le inter_subset_left hle
        rw [← heq]; exact inter_subset_right
      -- Extract the 2nd triple T' through z (distinct from T₁ and T₂)
      have hti_z2 : (ti (M := M) z).card = 2 := by rw [ti_card, htd_eq2]
      obtain ⟨U₁, U₂, hU12, hUeq⟩ := card_eq_two.mp hti_z2
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have hT'ex : ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ := by
        have hU1m : U₁ ∈ ti (M := M) z := hUeq ▸ mem_insert_self U₁ {U₂}
        have hU2m : U₂ ∈ ti (M := M) z := hUeq ▸ mem_insert_of_mem (mem_singleton_self U₂)
        have hzU1 : z ∈ U₁.1 := (mem_filter.mp hU1m).2
        have hzU2 : z ∈ U₂.1 := (mem_filter.mp hU2m).2
        rcases hzT with hz1 | hz2
        · have hz2' : z ∉ T₂.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz1⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩⟩)
          have hT1in : T₁ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz1⟩
          rcases (show T₁ = U₁ ∨ T₁ = U₂ by simpa using hT1in) with rfl | rfl
          · exact ⟨U₂, hzU2, hU12.symm, fun e => hz2' (e ▸ hzU2)⟩
          · exact ⟨U₁, hzU1, hU12, fun e => hz2' (e ▸ hzU1)⟩
        · have hz1' : z ∉ T₁.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz2⟩⟩)
          have hT2in : T₂ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz2⟩
          rcases (show T₂ = U₁ ∨ T₂ = U₂ by simpa using hT2in) with rfl | rfl
          · exact ⟨U₂, hzU2, fun e => hz1' (e ▸ hzU2), hU12.symm⟩
          · exact ⟨U₁, hzU1, fun e => hz1' (e ▸ hzU1), hU12⟩
      obtain ⟨T', hzT', hT'1, hT'2⟩ := hT'ex
      have hT'3 : T'.1.card = 3 := by
        have h3 : 3 ≤ T'.1.card := (mem_filter.mp T'.2).2
        have h4 : T'.1.card ≤ 4 := QuadFrame.maxSize hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
        have hne4 : T'.1.card ≠ 4 := fun h4' => by
          have hpos : 0 < (M.filter fun b => b.card = 4 ∧ z ∈ b).card :=
            card_pos.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, h4', hzT'⟩⟩
          omega
        omega
      have hcT' : c T' ∈ used c A x := htc_sub (mem_tc.mpr ⟨T', hzT', rfl⟩)
      -- T' is disjoint from (nb E z ∩ Y) ∪ Py!
      have hT'disjS : Disjoint T'.1 ((nb E z ∩ Y) ∪ Py) := by
        rw [disjoint_left]; intro y hyT hyS
        have hyz : y ≠ z := fun e => by
          subst e
          rcases mem_union.mp hyS with h | h
          · exact hzY hzZ (mem_inter.mp h).2
          · exact hzY hzZ (hPyY h)
        rcases mem_union.mp hyS with hyE | hyP
        · exact lin_disj_pair_triple hL hM hyz.symm hzT' hyT (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).1
        · exact lin_disj_pair_triple hL hM hyz hyT hzT' (hPyM y hyP)
      have hT'Y_le1 : (T'.1 ∩ Y).card ≤ 1 := by
        have hsub : T'.1 ∩ Y ⊆ Y \ ((nb E z ∩ Y) ∪ Py) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_inter.mp hy).2, disjoint_left.mp hT'disjS (mem_inter.mp hy).1⟩
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset hS_sub, hY] at hle; omega
      -- T'.1 ∩ Y cannot be empty!
      have hT'Y_pos : 1 ≤ (T'.1 ∩ Y).card := by
        by_contra h0
        have hT'Y0 : T'.1 ∩ Y = ∅ := card_eq_zero.mp (by omega)
        have hxT' : x ∉ T'.1 := by
          intro hx'
          have hmem : T' ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hx'⟩
          rcases (show T' = T₁ ∨ T' = T₂ by simpa using hmem) with rfl | rfl
          · exact hT'1 rfl
          · exact hT'2 rfl
        have hT'er_sub : T'.1.erase z ⊆ W := by
          intro w hw; obtain ⟨hwz, hwT'⟩ := mem_erase.mp hw
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_insert, not_or]
          exact ⟨fun e => hxT' (e ▸ hwT'), fun hy => notMem_empty w (hT'Y0 ▸ mem_inter.mpr ⟨hwT', hy⟩)⟩
        have hT'er_card : (T'.1.erase z).card = 2 := by rw [card_erase_of_mem hzT', hT'3]
        -- Case split on z ∈ T₁ vs z ∈ T₂
        rcases hzT with hz1 | hz2
        · have hcT'_ne1 : c T' ≠ i₁ := hc T' T₁ hT'1 ⟨z, mem_inter.mpr ⟨hzT', hz1⟩⟩
          have hT'disj1 : Disjoint (T'.1.erase z) (T₁.1) := by
            rw [disjoint_left]; intro w hw1 hw2
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1) (fun e => hT'1 (Subtype.ext e))
            have hsub : ({z, w} : B) ⊆ T'.1 ∩ T₁.1 := by
              intro a ha; rcases (show a = z ∨ a = w by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hzT', hz1⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩
            have hc' := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          have hsub3 : T'.1.erase z ⊆ {v₁, v₂, w₀} := by
            intro w hw
            have hwW := hT'er_sub hw; rw [hWeq] at hwW
            rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hwW) with
              rfl | rfl | rfl | rfl | rfl
            · exact (disjoint_left.mp hT'disj1 hw (by simp [hT1eq])).elim
            · exact (disjoint_left.mp hT'disj1 hw (by simp [hT1eq])).elim
            · simp
            · simp
            · simp
          rcases (show c T' = i₂ ∨ c T' = i₃ by rw [husedx_eq] at hcT'; simp [hcT'_ne1] at hcT'; exact hcT') with h2 | h3
          · have hT'disj2 : Disjoint T'.1 T₂.1 := by
              rw [disjoint_left]; intro w hw1 hw2; exact hc T' T₂ hT'2 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ h2
            have hsub1 : T'.1.erase z ⊆ {w₀} := by
              intro w hw
              rcases (show w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · exact (disjoint_left.mp hT'disj2 (mem_erase.mp hw).2 (by simp [hT2eq])).elim
              · exact (disjoint_left.mp hT'disj2 (mem_erase.mp hw).2 (by simp [hT2eq])).elim
              · simp
            have := card_le_card hsub1; rw [hT'er_card, card_singleton] at this; omega
          · have hT'disj3 : w₀ ∉ T'.1 := fun hw => disjoint_left.mp ((hA.1 _ hp₀A').2 T' h3) hw (by simp)
            have hsub2 : T'.1.erase z ⊆ {v₁, v₂} := by
              intro w hw
              rcases (show w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · simp
              · simp
              · exact (hT'disj3 (mem_erase.mp hw).2).elim
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT'2 (Subtype.ext e))
            have hsubI : T'.1.erase z ⊆ T'.1 ∩ T₂.1 := fun w hw =>
              mem_inter.mpr ⟨(mem_erase.mp hw).2, by
                rcases (show w = v₁ ∨ w = v₂ by simpa using hsub2 hw) with rfl | rfl <;> simp [hT2eq]⟩
            have := card_le_card hsubI; rw [hT'er_card] at this; omega
        · have hcT'_ne2 : c T' ≠ i₂ := hc T' T₂ hT'2 ⟨z, mem_inter.mpr ⟨hzT', hz2⟩⟩
          have hT'disj2 : Disjoint (T'.1.erase z) (T₂.1) := by
            rw [disjoint_left]; intro w hw1 hw2
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT'2 (Subtype.ext e))
            have hsub : ({z, w} : B) ⊆ T'.1 ∩ T₂.1 := by
              intro a ha; rcases (show a = z ∨ a = w by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hzT', hz2⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩
            have hc' := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          have hsub3 : T'.1.erase z ⊆ {u₁, u₂, w₀} := by
            intro w hw
            have hwW := hT'er_sub hw; rw [hWeq] at hwW
            rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hwW) with
              rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact (disjoint_left.mp hT'disj2 hw (by simp [hT2eq])).elim
            · exact (disjoint_left.mp hT'disj2 hw (by simp [hT2eq])).elim
            · simp
          rcases (show c T' = i₁ ∨ c T' = i₃ by rw [husedx_eq] at hcT'; simp [hcT'_ne2] at hcT'; exact hcT') with h1 | h3
          · have hT'disj1 : Disjoint T'.1 T₁.1 := by
              rw [disjoint_left]; intro w hw1 hw2; exact hc T' T₁ hT'1 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ h1
            have hsub1 : T'.1.erase z ⊆ {w₀} := by
              intro w hw
              rcases (show w = u₁ ∨ w = u₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · exact (disjoint_left.mp hT'disj1 (mem_erase.mp hw).2 (by simp [hT1eq])).elim
              · exact (disjoint_left.mp hT'disj1 (mem_erase.mp hw).2 (by simp [hT1eq])).elim
              · simp
            have := card_le_card hsub1; rw [hT'er_card, card_singleton] at this; omega
          · have hT'disj3 : w₀ ∉ T'.1 := fun hw => disjoint_left.mp ((hA.1 _ hp₀A').2 T' h3) hw (by simp)
            have hsub2 : T'.1.erase z ⊆ {u₁, u₂} := by
              intro w hw
              rcases (show w = u₁ ∨ w = u₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · simp
              · simp
              · exact (hT'disj3 (mem_erase.mp hw).2).elim
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1) (fun e => hT'1 (Subtype.ext e))
            have hsubI : T'.1.erase z ⊆ T'.1 ∩ T₁.1 := fun w hw =>
              mem_inter.mpr ⟨(mem_erase.mp hw).2, by
                rcases (show w = u₁ ∨ w = u₂ by simpa using hsub2 hw) with rfl | rfl <;> simp [hT1eq]⟩
            have := card_le_card hsubI; rw [hT'er_card] at this; omega
      -- Since (T'.1 ∩ Y).card = 1, ((nb E z ∩ Y) ∪ Py).card ≤ 5, so (nb E z ∩ Y).card = 3, forcing W \ Z ⊆ nb E z!
      have hT'Y1 : (T'.1 ∩ Y).card = 1 := by omega
      have hdegY3 : (nb E z ∩ Y).card = 3 := by
        have hsub : T'.1 ∩ Y ⊆ Y \ ((nb E z ∩ Y) ∪ Py) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_inter.mp hy).2, disjoint_left.mp hT'disjS (mem_inter.mp hy).1⟩
        have hle := card_le_card hsub; rw [card_sdiff_of_subset hS_sub, hY, hT'Y1, hS_card] at hle
        have := hdegY_ge3 z hzZ; omega
      have hWZ_sub : W \ Z ⊆ nb E z := by
        have hsub : nb E z \ Y ⊆ W \ Z := by
          intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
          have hwZ : w ∉ Z := fun h => hZ_no_edge z w hzZ h (mem_nb.mp hwe)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
        have hsp := card_sdiff_add_card_inter (nb E z) Y
        rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
        have heq := eq_of_subset_of_card_le hsub (by rw [hWZ2]; omega)
        exact heq ▸ sdiff_subset
      exact ⟨hWZ_sub, T', hzT', hT'1, hT'2, hT'3, hcT', hT'Y1⟩
    -- Finish Z.card = 3! Every z ∈ Z₂ puts its twin in Z; hence Z₂ ⊆ T₁ or Z₂ ⊆ T₂
    have hZ2_twin {z : V} (hz : z ∈ Z₂) :
        (z ∈ T₁.1 → u₁ ∈ Z ∧ u₂ ∈ Z) ∧ (z ∈ T₂.1 → v₁ ∈ Z ∧ v₂ ∈ Z) := by
      have hWZ_sub := (hZ2_exact z hz).1
      have hno (a : V) (haW : a ∈ W) (hnoE : ({z, a} : B) ∉ E) : a ∈ Z := by
        by_contra haZ
        exact hnoE (mem_nb.mp (hWZ_sub (mem_sdiff.mpr ⟨haW, haZ⟩)))
      constructor
      · intro hz1
        refine ⟨hno u₁ hu1W fun he => ?_, hno u₂ hu2W fun he => ?_⟩
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz1 (by simp [hT1eq]) (mem_sdiff.mp he).1
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz1 (by simp [hT1eq]) (mem_sdiff.mp he).1
      · intro hz2
        refine ⟨hno v₁ hv1W fun he => ?_, hno v₂ hv2W fun he => ?_⟩
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz2 (by simp [hT2eq]) (mem_sdiff.mp he).1
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz2 (by simp [hT2eq]) (mem_sdiff.mp he).1
    have hZ2_sub_T : (Z₂ ⊆ {u₁, u₂}) ∨ (Z₂ ⊆ {v₁, v₂}) := by
      by_contra hnot
      rw [not_or, not_subset, not_subset] at hnot
      obtain ⟨⟨a, ha, ha_not⟩, ⟨b, hb, hb_not⟩⟩ := hnot
      have haW := hzW (mem_filter.mp ha).1; rw [hWeq] at haW
      have hbW := hzW (mem_filter.mp hb).1; rw [hWeq] at hbW
      have ha2 : a ∈ T₂.1 := by
        have haw0 := (hZ2_props ha).1
        rcases (show a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂ ∨ a = w₀ by simpa using haW) with
          rfl | rfl | rfl | rfl | rfl
        · exact (ha_not (by simp)).elim
        · exact (ha_not (by simp)).elim
        · simp [hT2eq]
        · simp [hT2eq]
        · exact (haw0 rfl).elim
      have hb1 : b ∈ T₁.1 := by
        have hbw0 := (hZ2_props hb).1
        rcases (show b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂ ∨ b = w₀ by simpa using hbW) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hT1eq]
        · simp [hT1eq]
        · exact (hb_not (by simp)).elim
        · exact (hb_not (by simp)).elim
        · exact (hbw0 rfl).elim
      obtain ⟨hu1Z, hu2Z⟩ := (hZ2_twin hb).1 hb1
      obtain ⟨hv1Z, hv2Z⟩ := (hZ2_twin ha).2 ha2
      have hsub4 : ({u₁, u₂, v₁, v₂} : B) ⊆ Z := by
        intro w hw; rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hw) with
          rfl | rfl | rfl | rfl <;> assumption
      have hdisj (w : V) (h1 : w ∈ ({u₁, u₂} : B)) (h2 : w ∈ ({v₁, v₂} : B)) : False :=
        notMem_empty w (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ h1, hT2er ▸ h2⟩)
      have hc4 : ({u₁, u₂, v₁, v₂} : B).card = 4 := by
        have hu1v1 : u₁ ≠ v₁ := fun e => hdisj u₁ (by simp) (by simp [e])
        have hu1v2 : u₁ ≠ v₂ := fun e => hdisj u₁ (by simp) (by simp [e])
        have hu2v1 : u₂ ≠ v₁ := fun e => hdisj u₂ (by simp) (by simp [e])
        have hu2v2 : u₂ ≠ v₂ := fun e => hdisj u₂ (by simp) (by simp [e])
        simp [card_insert_of_notMem, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2]
      have := card_le_card hsub4; omega
    -- Symmetric helper: if {a₁, a₂} = Z₂ inside T_a, both T'(a₁), T'(a₂) contain the 3rd point z₃ ∈ Z!
    have hkill_pair (a₁ a₂ : V) (Ta Tb : ↑(Triples M)) (ha12 : a₁ ≠ a₂)
        (hTa_eq : Ta.1 = {x, a₁, a₂}) (hTa_ne_Tb : Ta ≠ Tb)
        (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
        (ha1Z2 : a₁ ∈ Z₂) (ha2Z2 : a₂ ∈ Z₂) : False := by
      have ha1Z : a₁ ∈ Z := (mem_filter.mp ha1Z2).1
      have ha2Z : a₂ ∈ Z := (mem_filter.mp ha2Z2).1
      obtain ⟨z₃, hz3eq⟩ := card_eq_one.mp (show ((Z.erase a₁).erase a₂).card = 1 by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2Z⟩), card_erase_of_mem ha1Z, hZc])
      have hz3_mem : z₃ ∈ (Z.erase a₁).erase a₂ := hz3eq ▸ mem_singleton_self z₃
      have hz3a2 : z₃ ≠ a₂ := (mem_erase.mp hz3_mem).1
      have hz3a1 : z₃ ≠ a₁ := (mem_erase.mp (mem_erase.mp hz3_mem).2).1
      have hz3Z : z₃ ∈ Z := (mem_erase.mp (mem_erase.mp hz3_mem).2).2
      have hZeq3 : Z = {a₁, a₂, z₃} := by
        have hsub : ({a₁, a₂, z₃} : B) ⊆ Z := by
          intro w hw; rcases (show w = a₁ ∨ w = a₂ ∨ w = z₃ by simpa using hw) with rfl | rfl | rfl <;> assumption
        have hc3 : ({a₁, a₂, z₃} : B).card = 3 := by
          simp [card_insert_of_notMem, ha12, hz3a1.symm, hz3a2.symm]
        exact (eq_of_subset_of_card_le hsub (by rw [hZc, hc3])).symm
      obtain ⟨hWZ1, U₁, ha1U1, hU1_1, hU1_2, hU1_3, hcU1, hU1_Y⟩ := hZ2_exact a₁ ha1Z2
      obtain ⟨hWZ2, U₂, ha2U2, hU2_1, hU2_2, hU2_3, hcU2, hU2_Y⟩ := hZ2_exact a₂ ha2Z2
      have hz3_in (a : V) (haTa : a ∈ Ta.1) (U : ↑(Triples M)) (haU : a ∈ U.1)
          (hU1 : U ≠ T₁) (hU2 : U ≠ T₂) (hU3 : U.1.card = 3) (hUY : (U.1 ∩ Y).card = 1)
          (hWZ : W \ Z ⊆ nb E a) : z₃ ∈ U.1 := by
        have hUTa : U ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hS_card : ((U.1 \ {a}) \ (U.1 ∩ Y)).card = 1 := by
          have hsub : U.1 ∩ Y ⊆ U.1 \ {a} := fun w hw =>
            mem_sdiff.mpr ⟨(mem_inter.mp hw).1, by
              simp only [mem_singleton]; intro e; subst e
              have hwZ : w ∈ Z := by
                rcases (show w = x ∨ w = a₁ ∨ w = a₂ by simpa [hTa_eq] using haTa) with rfl | rfl | rfl
                · exact (hxY (mem_inter.mp hw).2).elim
                · exact ha1Z
                · exact ha2Z
              exact hzY hwZ (mem_inter.mp hw).2⟩
          rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (singleton_subset_iff.mpr haU),
            hU3, card_singleton, hUY]
        obtain ⟨w, hweq⟩ := card_eq_one.mp hS_card
        have hw_mem : w ∈ (U.1 \ {a}) \ (U.1 ∩ Y) := hweq ▸ mem_singleton_self w
        have hwU : w ∈ U.1 := (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).1
        have hwa : w ≠ a := by simpa using (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).2
        have hwY : w ∉ Y := fun hy => (mem_sdiff.mp hw_mem).2 (mem_inter.mpr ⟨hwU, hy⟩)
        have hwx : w ≠ x := fun e => by
          subst e
          have hmem : U ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hwU⟩
          rcases (show U = T₁ ∨ U = T₂ by simpa using hmem) with rfl | rfl
          · exact hU1 rfl
          · exact hU2 rfl
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        have hwZ : w ∈ Z := by
          by_contra hwZ'
          exact lin_disj_pair_triple hL hM hwa.symm haU hwU
            (mem_sdiff.mp (mem_nb.mp (hWZ (mem_sdiff.mpr ⟨hwW, hwZ'⟩)))).1
        have hw_not_Ta : w ∉ Ta.1 := fun hwTa => by
          have hlin := QuadFrame.linear hL U.1 (QuadCore.subset hM (mem_filter.mp U.2).1)
            Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hUTa (Subtype.ext e))
          have hsub : ({a, w} : B) ⊆ U.1 ∩ Ta.1 := by
            intro b hb; rcases (show b = a ∨ b = w by simpa using hb) with rfl | rfl
            · exact mem_inter.mpr ⟨haU, haTa⟩
            · exact mem_inter.mpr ⟨hwU, hwTa⟩
          have := card_le_card hsub; rw [card_pair hwa.symm] at this; omega
        rw [hZeq3] at hwZ
        rcases (show w = a₁ ∨ w = a₂ ∨ w = z₃ by simpa using hwZ) with rfl | rfl | rfl
        · exact (hw_not_Ta (by simp [hTa_eq])).elim
        · exact (hw_not_Ta (by simp [hTa_eq])).elim
        · exact hwU
      have hz3U1 : z₃ ∈ U₁.1 := hz3_in a₁ (by simp [hTa_eq]) U₁ ha1U1 hU1_1 hU1_2 hU1_3 hU1_Y hWZ1
      have hz3U2 : z₃ ∈ U₂.1 := hz3_in a₂ (by simp [hTa_eq]) U₂ ha2U2 hU2_1 hU2_2 hU2_3 hU2_Y hWZ2
      have hU12_ne : U₁ ≠ U₂ := by
        intro heq; subst heq
        have hU1Ta : U₁ ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hlin := QuadFrame.linear hL U₁.1 (QuadCore.subset hM (mem_filter.mp U₁.2).1)
          Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hU1Ta (Subtype.ext e))
        have hsub : ({a₁, a₂} : B) ⊆ U₁.1 ∩ Ta.1 := by
          intro b hb; rcases (show b = a₁ ∨ b = a₂ by simpa using hb) with rfl | rfl
          · exact mem_inter.mpr ⟨ha1U1, by simp [hTa_eq]⟩
          · exact mem_inter.mpr ⟨ha2U2, by simp [hTa_eq]⟩
        have := card_le_card hsub; rw [card_pair ha12] at this; omega
      have hcU12 : c U₁ ≠ c U₂ := hc U₁ U₂ hU12_ne ⟨z₃, mem_inter.mpr ⟨hz3U1, hz3U2⟩⟩
      have hcU1_ne : c U₁ ≠ c Ta := hc U₁ Ta (by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
        ⟨a₁, mem_inter.mpr ⟨ha1U1, by simp [hTa_eq]⟩⟩
      have hcU2_ne : c U₂ ≠ c Ta := hc U₂ Ta (by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
        ⟨a₂, mem_inter.mpr ⟨ha2U2, by simp [hTa_eq]⟩⟩
      have hU_in_2 (U : ↑(Triples M)) (hUx : c U ∈ used c A x) (hUn : c U ≠ c Ta) :
          c U = c Tb ∨ c U = i₃ := by
        rw [husedx_eq] at hUx
        rcases (show c U = i₁ ∨ c U = i₂ ∨ c U = i₃ by simpa using hUx) with h | h | h
        · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hUn h).elim
          · exact Or.inl h
        · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact (hUn h).elim
        · exact Or.inr h
      have hboth : (c U₁ = c Tb ∧ c U₂ = i₃) ∨ (c U₁ = i₃ ∧ c U₂ = c Tb) := by
        rcases hU_in_2 U₁ hcU1 hcU1_ne with h1 | h1 <;>
        rcases hU_in_2 U₂ hcU2 hcU2_ne with h2 | h2
        · exact (hcU12 (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (hcU12 (h1.trans h2.symm)).elim
      have hz3_case : z₃ ∈ Tb.1 ∨ z₃ = w₀ := by
        have hz3W := hzW hz3Z; rw [hWeq] at hz3W
        rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (show z₃ = u₁ ∨ z₃ = u₂ ∨ z₃ = v₁ ∨ z₃ = v₂ ∨ z₃ = w₀ by simpa using hz3W) with
            h | h | h | h | h
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT1eq]
            have hz3x : z₃ ≠ x := h ▸ hu1x
            simp [hz3x, hz3a1, hz3a2] at this
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT1eq]
            have hz3x : z₃ ≠ x := h ▸ hu2x
            simp [hz3x, hz3a1, hz3a2] at this
          · exact Or.inl (by rw [h]; simp [hT2eq])
          · exact Or.inl (by rw [h]; simp [hT2eq])
          · exact Or.inr h
        · rcases (show z₃ = u₁ ∨ z₃ = u₂ ∨ z₃ = v₁ ∨ z₃ = v₂ ∨ z₃ = w₀ by simpa using hz3W) with
            h | h | h | h | h
          · exact Or.inl (by rw [h]; simp [hT1eq])
          · exact Or.inl (by rw [h]; simp [hT1eq])
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT2eq]
            have hz3x : z₃ ≠ x := h ▸ hv1x
            simp [hz3x, hz3a1, hz3a2] at this
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT2eq]
            have hz3x : z₃ ≠ x := h ▸ hv2x
            simp [hz3x, hz3a1, hz3a2] at this
          · exact Or.inr h
      have hU1_ne_Tb : U₁ ≠ Tb := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hU2_ne_Tb : U₂ ≠ Tb := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rcases hz3_case with hz3Tb | rfl
      · rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hc U₁ Tb hU1_ne_Tb ⟨z₃, mem_inter.mpr ⟨hz3U1, hz3Tb⟩⟩ h1
        · exact hc U₂ Tb hU2_ne_Tb ⟨z₃, mem_inter.mpr ⟨hz3U2, hz3Tb⟩⟩ h2
      · rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact disjoint_left.mp ((hA.1 _ hp₀A').2 U₂ h2) hz3U2 (by simp)
        · exact disjoint_left.mp ((hA.1 _ hp₀A').2 U₁ h1) hz3U1 (by simp)
    rcases hZ2_sub_T with hsub1 | hsub2
    · have heq : Z₂ = {u₁, u₂} := eq_of_subset_of_card_le hsub1 (by rw [card_pair hu12]; omega)
      exact hkill_pair u₁ u₂ T₁ T₂ hu12 hT1eq hT12 (Or.inl ⟨rfl, rfl⟩)
        (heq ▸ by simp) (heq ▸ by simp)
    · have heq : Z₂ = {v₁, v₂} := eq_of_subset_of_card_le hsub2 (by rw [card_pair hv12]; omega)
      exact hkill_pair v₁ v₂ T₂ T₁ hv12 hT2eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (heq ▸ by simp) (heq ▸ by simp)
  · -- Case Z.card = 4: Z₂.card ≥ 1
    have hZ2_pos : 1 ≤ Z₂.card := by omega
    have hWZ1 : (W \ Z).card = 1 := by rw [card_sdiff_of_subset hzW, hW, hZc]
    obtain ⟨wstar, hwstar_eq⟩ := card_eq_one.mp hWZ1
    have hwstarW : wstar ∈ W := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).1
    have hwstarZ : wstar ∉ Z := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).2
    -- Prove ANY z ∈ Z₂ forces wstar ∈ nb E z, all 6 Y hit, td M z = 2,
    -- and T'(z) = {z} ∪ (Z \ T_a)!
    have hZ2_force (z : V) (hz : z ∈ Z₂) :
        wstar ∈ nb E z ∧ (nb E z ∩ Y).card = 4 ∧
        (∀ y ∈ Y, ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y) ∧
        td M z = 2 ∧
        (∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ ∧ T'.1.card = 3 ∧
          T'.1 \ {z} ⊆ Z) := by
      have hzZ : z ∈ Z := (mem_filter.mp hz).1
      obtain ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, Py, hPyY, hPyD, hPy2, hPyM, hPyUsed⟩ := hZ2_props hz
      have hsub_sdiff : nb E z \ Y ⊆ {wstar} := by
        intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
        have hwZ : w ∉ Z := fun h => hZ2_no_edge hz h (mem_nb.mp hwe)
        rw [← hwstar_eq]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
      have hS_card : ((nb E z ∩ Y) ∪ Py).card = (nb E z ∩ Y).card + 2 := by
        rw [card_union_of_disjoint hS_disj, hPy2]
      have hleY := card_le_card hS_sub
      have hle1 := card_le_card hsub_sdiff; rw [card_singleton] at hle1
      have hdegY4 : (nb E z ∩ Y).card = 4 := by omega
      have hnb1 : (nb E z \ Y).card = 1 := by omega
      have hwstar_nb : wstar ∈ nb E z := by
        have heq := eq_of_subset_of_card_le hsub_sdiff (by rw [card_singleton, hnb1])
        exact (mem_sdiff.mp (heq ▸ mem_singleton_self wstar)).1
      have hSY_eq : (nb E z ∩ Y) ∪ Py = Y := eq_of_subset_of_card_le hS_sub (by rw [hS_card, hdegY4, hY])
      have hallY : ∀ y ∈ Y, ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y :=
        fun y hy => hPyUsed y (by rw [hSY_eq]; exact hy)
      -- Show td M z = 2 (if td M z ≤ 1, then |F(x) ∪ F(z)| ≥ 6 on all 6 Y ⇒ e_E(Z, Y) ≤ P.card ≤ 8, while e_E(Z, Y) ≥ 10!)
      have htd_eq2 : td M z = 2 := by
        by_contra hne
        have htd1 : td M z ≤ 1 := by omega
        have huz3 : (used c A z).card ≤ 3 := by rw [used_card hc hA]; omega
        -- Since pc A z ⊆ univ \ used c A x (size 2), |used c A z ∩ used c A x| ≤ 1!
        have hpc_disj : Disjoint (pc A z) (used c A x) := by
          rw [disjoint_left]; intro i hi hix
          obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
          have hq_sub : pz z ⊆ ai A z := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [(mem_filter.mp hz).2]; exact hac2.le)
          have hq_mem : q ∈ pz z := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A z)
          exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
        have hinter_le1 : (used c A z ∩ used c A x).card ≤ 1 := by
          have hsub : used c A z ∩ used c A x ⊆ tc c z := fun i hi =>
            (mem_union.mp (mem_inter.mp hi).1).resolve_right
              (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
          exact (card_le_card hsub).trans (by rw [tc_card hc]; exact htd1)
        have h6 : 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
          have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
          rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hcb := hcross_bound Y (Subset.refl Y) 6 (by omega)
          (fun y hy => h6.trans (card_le_card (hallY y hy)))
        -- Lower bound e_E(Z, Y) ≥ 4 + 3 * 2 = 10: every w ∈ Z \ {z} avoids z (since z ∈ Z₂), so at most 3 non-Y nbrs!
        have he_ge10 : 10 ≤ ∑ w ∈ Z, (nb E w ∩ Y).card := by
          rw [← add_sum_erase Z _ hzZ, hdegY4]
          have hother : ∑ w ∈ Z.erase z, (nb E w ∩ Y).card ≥ 6 := by
            calc 6 = ∑ _w ∈ Z.erase z, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzZ, hZc]
              _ ≤ _ := sum_le_sum fun w hw => by
                have hwZ : w ∈ Z := (mem_erase.mp hw).2
                have hspw := card_sdiff_add_card_inter (nb E w) Y
                rw [nb_card hrem2] at hspw; change (nb E w \ Y).card + (nb E w ∩ Y).card = rdeg M A w at hspw
                have hsub : nb E w \ Y ⊆ (W.erase z).erase w := by
                  intro u hu; obtain ⟨hue, huY⟩ := mem_sdiff.mp hu
                  have hux : u ≠ x := fun e => by
                    subst e; have h := mem_nb.mp hue; rw [pair_comm] at h; exact hzY hwZ (mem_nb.mpr h)
                  have huW : u ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hux, huY]⟩
                  have huw : u ≠ w := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hue)).1).symm
                  have huz : u ≠ z := fun e => by
                    subst e; have h := mem_nb.mp hue; rw [pair_comm] at h; exact hZ2_no_edge hz hwZ h
                  exact mem_erase.mpr ⟨huw, mem_erase.mpr ⟨huz, huW⟩⟩
                have hle := card_le_card hsub
                rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1, hzW hwZ⟩),
                  card_erase_of_mem (hzW hzZ), hW] at hle
                have hrw := (hpz_card_bounds w hwZ).2.2.2.1
                omega
          omega
        have hP8 : P.card ≤ 8 := by omega
        omega
      -- Extract the 2nd triple T' through z
      have hti_z2 : (ti (M := M) z).card = 2 := by rw [ti_card, htd_eq2]
      obtain ⟨U₁, U₂, hU12, hUeq⟩ := card_eq_two.mp hti_z2
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have hT'ex : ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ := by
        have hU1m : U₁ ∈ ti (M := M) z := hUeq ▸ mem_insert_self U₁ {U₂}
        have hU2m : U₂ ∈ ti (M := M) z := hUeq ▸ mem_insert_of_mem (mem_singleton_self U₂)
        have hzU1 : z ∈ U₁.1 := (mem_filter.mp hU1m).2
        have hzU2 : z ∈ U₂.1 := (mem_filter.mp hU2m).2
        rcases hzT with hz1 | hz2
        · have hz2' : z ∉ T₂.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz1⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩⟩)
          have hT1in : T₁ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz1⟩
          rcases (show T₁ = U₁ ∨ T₁ = U₂ by simpa using hT1in) with rfl | rfl
          · exact ⟨U₂, hzU2, hU12.symm, fun e => hz2' (e ▸ hzU2)⟩
          · exact ⟨U₁, hzU1, hU12, fun e => hz2' (e ▸ hzU1)⟩
        · have hz1' : z ∉ T₁.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz2⟩⟩)
          have hT2in : T₂ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz2⟩
          rcases (show T₂ = U₁ ∨ T₂ = U₂ by simpa using hT2in) with rfl | rfl
          · exact ⟨U₂, hzU2, fun e => hz1' (e ▸ hzU2), hU12.symm⟩
          · exact ⟨U₁, hzU1, fun e => hz1' (e ▸ hzU1), hU12⟩
      obtain ⟨T', hzT', hT'1, hT'2⟩ := hT'ex
      have hT'3 : T'.1.card = 3 := by
        have h3 : 3 ≤ T'.1.card := (mem_filter.mp T'.2).2
        have h4 : T'.1.card ≤ 4 := QuadFrame.maxSize hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
        have hne4 : T'.1.card ≠ 4 := fun h4' => by
          have hpos : 0 < (M.filter fun b => b.card = 4 ∧ z ∈ b).card :=
            card_pos.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, h4', hzT'⟩⟩
          omega
        omega
      have hT'subZ : T'.1 \ {z} ⊆ Z := by
        intro w hw; obtain ⟨hwT', hwz⟩ := mem_sdiff.mp hw
        have hwz' : w ≠ z := by simpa using hwz
        have hwx : w ≠ x := fun e => by
          subst e
          have hmem : T' ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hwT'⟩
          rcases (show T' = T₁ ∨ T' = T₂ by simpa using hmem) with rfl | rfl
          · exact hT'1 rfl
          · exact hT'2 rfl
        have hwY : w ∉ Y := fun hy => by
          have hyS : w ∈ (nb E z ∩ Y) ∪ Py := hSY_eq.symm ▸ hy
          rcases mem_union.mp hyS with hyE | hyP
          · exact lin_disj_pair_triple hL hM hwz'.symm hzT' hwT' (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).1
          · exact lin_disj_pair_triple hL hM hwz' hwT' hzT' (hPyM w hyP)
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        by_contra hwZ
        have heq : w = wstar := by
          have : w ∈ W \ Z := mem_sdiff.mpr ⟨hwW, hwZ⟩
          rw [hwstar_eq] at this; exact mem_singleton.mp this
        subst heq
        exact lin_disj_pair_triple hL hM hwz'.symm hzT' hwT' (mem_sdiff.mp (mem_nb.mp hwstar_nb)).1
      exact ⟨hwstar_nb, hdegY4, hallY, htd_eq2, T', hzT', hT'1, hT'2, hT'3, hT'subZ⟩
    -- Pick zstar ∈ Z₂! Symmetric helper for zstar ∈ Ta (Ta ∈ {T₁, T₂})
    obtain ⟨zstar, hzstar⟩ := card_pos.mp hZ2_pos
    have hkill4 (a₁ a₂ b₁ b₂ : V) (Ta Tb : ↑(Triples M))
        (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
        (hTa_eq : Ta.1 = {x, a₁, a₂}) (hTb_eq : Tb.1 = {x, b₁, b₂})
        (hTa_ne_Tb : Ta ≠ Tb) (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
        (hW_ab : W = {a₁, a₂, b₁, b₂, w₀})
        (hdisj_ab : ∀ w, w ∈ ({a₁, a₂} : B) → w ∈ ({b₁, b₂} : B) → False)
        (hw0_not_a : w₀ ∉ Ta.1) (hw0_not_b : w₀ ∉ Tb.1)
        (ha1Z2 : a₁ ∈ Z₂) : False := by
      obtain ⟨hws_nb, ha1Y4, hallY, ha1_td2, T', ha1T', hT'1, hT'2, hT'3, hT'subZ⟩ := hZ2_force a₁ ha1Z2
      have ha1Z : a₁ ∈ Z := (mem_filter.mp ha1Z2).1
      have hT'Ta : T' ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hT'Tb : T' ≠ Tb := by rcases hTa_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      -- a₂ ∉ T' (linearity with Ta)
      have ha2_not_T' : a₂ ∉ T'.1 := fun h => by
        have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
          Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hT'Ta (Subtype.ext e))
        have hsub : ({a₁, a₂} : B) ⊆ T'.1 ∩ Ta.1 := by
          intro w hw; rcases (show w = a₁ ∨ w = a₂ by simpa using hw) with rfl | rfl
          · exact mem_inter.mpr ⟨ha1T', by simp [hTa_eq]⟩
          · exact mem_inter.mpr ⟨h, by simp [hTa_eq]⟩
        have := card_le_card hsub; rw [card_pair ha12] at this; omega
      -- wstar ≠ a₁ (a₁ ∈ Z), wstar ≠ a₂ (since {a₁, wstar} ∈ E while a₁, a₂ ∈ Ta)
      have hws_ne_a1 : wstar ≠ a₁ := fun e => hwstarZ (e ▸ ha1Z)
      have hws_ne_a2 : wstar ≠ a₂ := fun e =>
        lin_disj_pair_triple hL hM (T := Ta) ha12 (by simp [hTa_eq]) (by simp [hTa_eq])
          (e ▸ (mem_sdiff.mp (mem_nb.mp hws_nb)).1)
      -- wstar ≠ w₀ (else T' \ {a₁} = {b₁, b₂}, violating linearity with Tb!)
      have hws_ne_w0 : wstar ≠ w₀ := by
        intro hws0
        have hsub : T'.1 \ {a₁} ⊆ {b₁, b₂} := by
          intro w hw; have hwZ := hT'subZ hw; have hwW := hzW hwZ; rw [hW_ab] at hwW
          have hwa1 : w ≠ a₁ := by simpa using (mem_sdiff.mp hw).2
          have hwa2 : w ≠ a₂ := fun h => ha2_not_T' (h ▸ (mem_sdiff.mp hw).1)
          have hww0 : w ≠ w₀ := fun h => hwstarZ ((hws0.trans h.symm) ▸ hwZ)
          rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
            h | h | h | h | h
          · exact (hwa1 h).elim
          · exact (hwa2 h).elim
          · simp [h]
          · simp [h]
          · exact (hww0 h).elim
        have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
          Tb.1 (QuadCore.subset hM (mem_filter.mp Tb.2).1) (fun e => hT'Tb (Subtype.ext e))
        have hsubI : T'.1 \ {a₁} ⊆ T'.1 ∩ Tb.1 := fun w hw =>
          mem_inter.mpr ⟨(mem_sdiff.mp hw).1, by
            rcases (show w = b₁ ∨ w = b₂ by simpa using hsub hw) with rfl | rfl <;> simp [hTb_eq]⟩
        have := card_le_card hsubI
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha1T'), hT'3, card_singleton] at this
        omega
      -- So wstar ∈ {b₁, b₂}! Write b_in for the other one in {b₁, b₂}!
      have hws_b : wstar = b₁ ∨ wstar = b₂ := by
        have hw := hwstarW; rw [hW_ab] at hw
        rcases (show wstar = a₁ ∨ wstar = a₂ ∨ wstar = b₁ ∨ wstar = b₂ ∨ wstar = w₀ by simpa using hw) with
          rfl | rfl | rfl | rfl | rfl
        · exact (hws_ne_a1 rfl).elim
        · exact (hws_ne_a2 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hws_ne_w0 rfl).elim
      let bin := if wstar = b₁ then b₂ else b₁
      have hbin_Tb : bin ∈ Tb.1 := by dsimp only [bin]; split_ifs <;> simp [hTb_eq]
      have hws_Tb : wstar ∈ Tb.1 := by rcases hws_b with rfl | rfl <;> simp [hTb_eq]
      have hbin_ne_ws : bin ≠ wstar := by
        dsimp only [bin]; rcases hws_b with rfl | rfl
        · simp [hb12.symm]
        · simp [hb12, hb12.symm]
      have hZ_eq4 : Z = {a₁, a₂, bin, w₀} := by
        ext w; constructor
        · intro hwZ
          have hwW := hzW hwZ; rw [hW_ab] at hwW
          have hwws : w ≠ wstar := fun e => hwstarZ (e ▸ hwZ)
          dsimp only [bin]
          rcases hws_b with hws1 | hws2
          · rw [if_pos hws1]
            rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
              h | h | h | h | h
            · simp [h]
            · simp [h]
            · exact (hwws (h.trans hws1.symm)).elim
            · simp [h]
            · simp [h]
          · rw [if_neg (hws2 ▸ hb12.symm)]
            rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
              h | h | h | h | h
            · simp [h]
            · simp [h]
            · simp [h]
            · exact (hwws (h.trans hws2.symm)).elim
            · simp [h]
        · intro hw
          have hwW : w ∈ W := by
            rw [hW_ab]; dsimp only [bin] at hw; split_ifs at hw
            · rcases (show w = a₁ ∨ w = a₂ ∨ w = b₂ ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl <;> simp
            · rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl <;> simp
          have hwws : w ≠ wstar := by
            have ha1_not_b : a₁ ≠ wstar := hws_ne_a1.symm
            have ha2_not_b : a₂ ≠ wstar := hws_ne_a2.symm
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl
            · exact ha1_not_b
            · exact ha2_not_b
            · exact hbin_ne_ws
            · exact hws_ne_w0.symm
          by_contra hwZ
          have : w ∈ W \ Z := mem_sdiff.mpr ⟨hwW, hwZ⟩
          rw [hwstar_eq] at this; exact hwws (mem_singleton.mp this)
      -- T' \ {a₁} = {bin, w₀}!
      have hT'eq_bw : T'.1 \ {a₁} = {bin, w₀} := by
        have hsub : T'.1 \ {a₁} ⊆ {bin, w₀} := by
          intro w hw; have hwZ := hT'subZ hw; rw [hZ_eq4] at hwZ
          have hwa1 : w ≠ a₁ := by simpa using (mem_sdiff.mp hw).2
          have hwa2 : w ≠ a₂ := fun h => ha2_not_T' (h ▸ (mem_sdiff.mp hw).1)
          rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
          · exact (hwa1 rfl).elim
          · exact (hwa2 rfl).elim
          · simp
          · simp
        have hbin_ne_w0 : bin ≠ w₀ := fun e => hw0_not_b (e ▸ hbin_Tb)
        exact eq_of_subset_of_card_le hsub (by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha1T'), hT'3, card_singleton, card_pair hbin_ne_w0])
      have hbin_T' : bin ∈ T'.1 := (mem_sdiff.mp (hT'eq_bw ▸ mem_insert_self bin {w₀})).1
      have hw0_T' : w₀ ∈ T'.1 := (mem_sdiff.mp (hT'eq_bw ▸ mem_insert_of_mem (mem_singleton_self w₀))).1
      -- Show Z₂ = {a₁}, so P.card = 5!
      have hZ2_eq1 : Z₂ = {a₁} := by
        ext w; simp only [mem_singleton]; constructor
        · intro hwZ2
          have hwZ : w ∈ Z := (mem_filter.mp hwZ2).1; rw [hZ_eq4] at hwZ
          rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with hw1 | hw2 | hw3 | hw4
          · exact hw1
          · -- a₂ ∈ Z₂ ⇒ its 2nd triple T'' has T'' \ {a₂} = {bin, w₀}, sharing {bin, w₀} with T'!
            obtain ⟨_, _, _, _, T'', ha2T'', hT''1, hT''2, hT''3, hT''subZ⟩ := hZ2_force a₂ (hw2 ▸ hwZ2)
            have hT''Ta : T'' ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
            have ha1_not_T'' : a₁ ∉ T''.1 := fun h => by
              have hlin := QuadFrame.linear hL T''.1 (QuadCore.subset hM (mem_filter.mp T''.2).1)
                Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hT''Ta (Subtype.ext e))
              have hsub : ({a₁, a₂} : B) ⊆ T''.1 ∩ Ta.1 := by
                intro u hu; rcases (show u = a₁ ∨ u = a₂ by simpa using hu) with rfl | rfl
                · exact mem_inter.mpr ⟨h, by simp [hTa_eq]⟩
                · exact mem_inter.mpr ⟨ha2T'', by simp [hTa_eq]⟩
              have := card_le_card hsub; rw [card_pair ha12] at this; omega
            have hsub : T''.1 \ {a₂} ⊆ {bin, w₀} := by
              intro u hu; have huZ := hT''subZ hu; rw [hZ_eq4] at huZ
              have hua2 : u ≠ a₂ := by simpa using (mem_sdiff.mp hu).2
              have hua1 : u ≠ a₁ := fun e => ha1_not_T'' (e ▸ (mem_sdiff.mp hu).1)
              rcases (show u = a₁ ∨ u = a₂ ∨ u = bin ∨ u = w₀ by simpa using huZ) with h | h | h | h
              · exact (hua1 h).elim
              · exact (hua2 h).elim
              · simp [h]
              · simp [h]
            have hT''neT' : T'' ≠ T' := fun e => ha2_not_T' (e ▸ ha2T'')
            have hlin := QuadFrame.linear hL T''.1 (QuadCore.subset hM (mem_filter.mp T''.2).1)
              T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1) (fun e => hT''neT' (Subtype.ext e))
            have hsubI : T''.1 \ {a₂} ⊆ T''.1 ∩ T'.1 := fun u hu =>
              mem_inter.mpr ⟨(mem_sdiff.mp hu).1, by
                rcases (show u = bin ∨ u = w₀ by simpa using hsub hu) with h | h
                · exact h ▸ hbin_T'
                · exact h ▸ hw0_T'⟩
            have := card_le_card hsubI
            rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha2T''), hT''3, card_singleton] at this
            omega
          · -- bin ∈ Z₂ ⇒ wstar ∈ nb E bin, impossible since bin, wstar ∈ Tb!
            have hws_bin := (hZ2_force bin (hw3 ▸ hwZ2)).1
            exact (lin_disj_pair_triple hL hM hbin_ne_ws hbin_Tb hws_Tb
              (mem_sdiff.mp (mem_nb.mp hws_bin)).1).elim
          · exact ((hZ2_props (hw4 ▸ hwZ2)).1 rfl).elim
        · rintro rfl; exact ha1Z2
      have hP5 : P.card = 5 := by rw [hP_eq_Z, hZ2_eq1, card_singleton]
      -- All 6 y ∈ Y have |used c A y| ≥ 5 (since |used c A a₁ ∩ used c A x| ≤ 2, as pc(a₁) ∩ used(x) = ∅ and td(a₁) = 2!)
      have h5 : 5 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A a₁)).card := by
        have hpc_disj : Disjoint (pc A a₁) (used c A x) := by
          rw [disjoint_left]; intro i hi hix
          obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
          have hq_sub : pz a₁ ⊆ ai A a₁ := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          have heq : pz a₁ = ai A a₁ := eq_of_subset_of_card_le hq_sub
            (by rw [(mem_filter.mp ha1Z2).2]; exact (hZ2_props ha1Z2).2.1.le)
          have hq_mem : q ∈ pz a₁ := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A a₁)
          exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
        have hinter_le2 : (used c A a₁ ∩ used c A x).card ≤ 2 := by
          have hsub : used c A a₁ ∩ used c A x ⊆ tc c a₁ := fun i hi =>
            (mem_union.mp (mem_inter.mp hi).1).resolve_right
              (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
          exact (card_le_card hsub).trans (by rw [tc_card hc]; exact ha1_td2.le)
        have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A a₁)
        rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
        (fun y hy => h5.trans (card_le_card (hallY y hy)))
      rw [hY, hP5] at hcb -- gives ∑ z ∈ Z, (nb E z ∩ Y).card ≤ 11!
      -- Lower bound ∑ z ∈ Z, (nb E z ∩ Y).card ≥ 4 + 2 + 4 + 3 = 13!
      have ha1_ne_bin : a₁ ≠ bin := fun e => by
        have h := hdisj_ab a₁ (by simp) (by dsimp only [bin] at e; split_ifs at e <;> simp [e])
        exact h
      have ha2_ne_bin : a₂ ≠ bin := fun e => by
        have h := hdisj_ab a₂ (by simp) (by dsimp only [bin] at e; split_ifs at e <;> simp [e])
        exact h
      have ha1_ne_w0 : a₁ ≠ w₀ := fun e => hw0_not_a (e ▸ by simp [hTa_eq])
      have ha2_ne_w0 : a₂ ≠ w₀ := fun e => hw0_not_a (e ▸ by simp [hTa_eq])
      have hbin_ne_w0 : bin ≠ w₀ := fun e => hw0_not_b (e ▸ hbin_Tb)
      have hsum4 : ∑ z ∈ Z, (nb E z ∩ Y).card =
          (nb E a₁ ∩ Y).card + (nb E a₂ ∩ Y).card + (nb E bin ∩ Y).card + (nb E w₀ ∩ Y).card := by
        rw [hZ_eq4, sum_insert (by simp [ha12, ha1_ne_bin, ha1_ne_w0]),
          sum_insert (by simp [ha2_ne_bin, ha2_ne_w0]),
          sum_insert (by simp [hbin_ne_w0]), sum_singleton]; ring
      have hdeg_lb (z : V) (hz : z ∈ Z) (Sbad : B) (hsub : nb E z \ Y ⊆ Sbad) :
          5 - Sbad.card ≤ (nb E z ∩ Y).card := by
        have hsp := card_sdiff_add_card_inter (nb E z) Y
        rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
        have hle := card_le_card hsub
        have hrz := (hpz_card_bounds z hz).2.2.2.1
        omega
      have ha2Z : a₂ ∈ Z := by rw [hZ_eq4]; simp
      have hbinZ : bin ∈ Z := by rw [hZ_eq4]; simp
      have hw0Z : w₀ ∈ Z := by rw [hZ_eq4]; simp
      have ha2_ge2 : 2 ≤ (nb E a₂ ∩ Y).card := by
        have h := hdeg_lb a₂ ha2Z {bin, w₀, wstar} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [pair_comm] at h'; exact hzY ha2Z (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwa2 : w ≠ a₂ := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 ha2Z (by rw [pair_comm]; exact mem_nb.mp hwe)
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · exact (hwa2 rfl).elim
            · simp
            · simp
          · have : w = wstar := mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩)
            simp [this])
        have hc3 : ({bin, w₀, wstar} : B).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
        omega
      have hbin_ge4 : 4 ≤ (nb E bin ∩ Y).card := by
        have h := hdeg_lb bin hbinZ {a₂} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [pair_comm] at h'; exact hzY hbinZ (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwbin : w ≠ bin := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 hbinZ (by rw [pair_comm]; exact mem_nb.mp hwe)
          have hww0 : w ≠ w₀ := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_w0 hbin_T' hw0_T' (mem_sdiff.mp (mem_nb.mp hwe)).1
          have hwws : w ≠ wstar := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_ws hbin_Tb hws_Tb (mem_sdiff.mp (mem_nb.mp hwe)).1
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · simp
            · exact (hwbin rfl).elim
            · exact (hww0 rfl).elim
          · exact (hwws (mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩))).elim)
        rw [card_singleton] at h; omega
      have hw0_ge3 : 3 ≤ (nb E w₀ ∩ Y).card := by
        have h := hdeg_lb w₀ hw0Z {a₂, wstar} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [pair_comm] at h'; exact hzY hw0Z (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hww0 : w ≠ w₀ := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 hw0Z (by rw [pair_comm]; exact mem_nb.mp hwe)
          have hwbin : w ≠ bin := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_w0.symm hw0_T' hbin_T' (mem_sdiff.mp (mem_nb.mp hwe)).1
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · simp
            · exact (hwbin rfl).elim
            · exact (hww0 rfl).elim
          · have : w = wstar := mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩)
            simp [this])
        have hc2 : ({a₂, wstar} : B).card ≤ 2 := card_insert_le _ _
        omega
      omega
    have hdisj_uv : ∀ w, w ∈ ({u₁, u₂} : B) → w ∈ ({v₁, v₂} : B) → False :=
      fun w h1 h2 => notMem_empty w (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ h1, hT2er ▸ h2⟩)
    have hzsW := hzW (mem_filter.mp hzstar).1; rw [hWeq] at hzsW
    rcases (show zstar = u₁ ∨ zstar = u₂ ∨ zstar = v₁ ∨ zstar = v₂ ∨ zstar = w₀ by simpa using hzsW) with
      h | h | h | h | h
    · exact hkill4 u₁ u₂ v₁ v₂ T₁ T₂ hu12 hv12 hT1eq hT2eq hT12 (Or.inl ⟨rfl, rfl⟩)
        hWeq hdisj_uv hw0_not_T1 hw0_not_T2 (h ▸ hzstar)
    · exact hkill4 u₂ u₁ v₁ v₂ T₁ T₂ hu12.symm hv12
        (by rw [hT1eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        hT2eq hT12 (Or.inl ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w (by simpa [or_comm] using h1) h2)
        hw0_not_T1 hw0_not_T2 (h ▸ hzstar)
    · exact hkill4 v₁ v₂ u₁ u₂ T₂ T₁ hv12 hu12 hT2eq hT1eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w h2 h1)
        hw0_not_T2 hw0_not_T1 (h ▸ hzstar)
    · exact hkill4 v₂ v₁ u₁ u₂ T₂ T₁ hv12.symm hu12
        (by rw [hT2eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        hT1eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w h2 (by simpa [or_comm] using h1))
        hw0_not_T2 hw0_not_T1 (h ▸ hzstar)
    · exact (hZ2_props (h ▸ hzstar)).1 rfl
  · -- Case Z.card = 5: Z = W, Z₂ = ∅, P.card = 5!
    have hZW_eq : Z = W := eq_of_subset_of_card_le hzW (by rw [hW, hZc])
    have hZ2_empty : Z₂ = ∅ := by
      ext z; simp only [notMem_empty, iff_false]; intro hz
      obtain ⟨_, _, hrz5, _, _, _, Py, hPyY, hPyD, hPy2, _, _⟩ := hZ2_props hz
      have hsub : nb E z \ Y = ∅ := by
        ext w; simp only [mem_sdiff, notMem_empty, iff_false, not_and]
        intro hwe hwY
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (mem_filter.mp hz).1 (mem_nb.mpr h)
        have hwZ : w ∈ Z := hZW_eq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        exact hZ2_no_edge hz hwZ (mem_nb.mp hwe)
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2, hsub, card_empty, zero_add] at hsp
      change (nb E z ∩ Y).card = rdeg M A z at hsp
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
      have := card_le_card hS_sub
      rw [card_union_of_disjoint hS_disj, hPy2, hY] at this
      omega
    have hP5 : P.card = 5 := by rw [hP_eq_Z, hZ2_empty, card_empty]
    -- Every z ∈ W has unique p_z ∈ pz z
    have hpz1 (z : V) (hz : z ∈ W) : (pz z).card = 1 := by
      have hzZ : z ∈ Z := hZW_eq ▸ hz
      have hb := hpz_card_bounds z hzZ
      have hne2 : (pz z).card ≠ 2 := fun h2 => notMem_empty z (hZ2_empty ▸ mem_filter.mpr ⟨hzZ, h2⟩)
      omega
    have hex_pz (z : V) (hz : z ∈ W) :
        ∃ y ∈ Y, ∃ col : I, (({y, z} : B), col) ∈ A ∧ col ∉ used c A x := by
      obtain ⟨p, hp⟩ := card_pos.mp (by rw [hpz1 z hz]; omega)
      obtain ⟨y, hy, _, hpA, hcol⟩ := hpz_info (hZW_eq ▸ hz) hp
      exact ⟨y, hy, p.2, hpA, hcol⟩
    choose fy hfy fcol hfA hfcol using hex_pz
    -- Edge in H = E[W] forces equal fcol and complementary 3-subsets!
    have hH_edge {z₁ z₂ : V} (hz₁ : z₁ ∈ W) (hz₂ : z₂ ∈ W) (he : ({z₁, z₂} : B) ∈ E) :
        fcol z₁ hz₁ = fcol z₂ hz₂ ∧
        (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 ∧
        used c A z₁ ∩ used c A z₂ = {fcol z₁ hz₁} := by
      have hr₁ := (hpz_card_bounds z₁ (hZW_eq ▸ hz₁)).2.2.2.1
      have hr₂ := (hpz_card_bounds z₂ (hZW_eq ▸ hz₂)).2.2.2.1
      have h := z_edge_common_color hL hM hd hno6 hc hno62 hA hmin hrx hr₁ hr₂
        (mem_nb.mp (hfy z₁ hz₁)) (mem_nb.mp (hfy z₂ hz₂))
        (hfA z₁ hz₁) (hfA z₂ hz₂) (hfcol z₁ hz₁) (hfcol z₂ hz₂) he
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    -- H is triangle-free!
    have hH_tri {a b d : V} (ha : a ∈ W) (hb : b ∈ W) (hdW : d ∈ W)
        (hab : ({a, b} : B) ∈ E) (hbd : ({b, d} : B) ∈ E) (had : ({a, d} : B) ∈ E) : False := by
      obtain ⟨hc1, h4a, h4b, hiab⟩ := hH_edge ha hb hab
      obtain ⟨hc2, _, h4d, hibd⟩ := hH_edge hb hdW hbd
      obtain ⟨_, _, _, hiad⟩ := hH_edge ha hdW had
      set col := fcol a ha
      have hcol_a : col ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hfA a ha, by simp, rfl⟩)
      have hcol_b : col ∈ used c A b := by rw [hc1]; exact mem_union_right _ (mem_pc.mpr ⟨_, hfA b hb, by simp, rfl⟩)
      have hcol_d : col ∈ used c A d := by rw [hc1, hc2]; exact mem_union_right _ (mem_pc.mpr ⟨_, hfA d hdW, by simp, rfl⟩)
      let Sa := (used c A a).erase col
      let Sb := (used c A b).erase col
      let Sd := (used c A d).erase col
      have hca : Sa.card = 3 := by rw [card_erase_of_mem hcol_a, h4a]
      have hcb' : Sb.card = 3 := by rw [card_erase_of_mem hcol_b, h4b]
      have hcd : Sd.card = 3 := by rw [card_erase_of_mem hcol_d, h4d]
      have hd1 : Disjoint Sa Sb := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({col} : Finset I) := hiab ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (mem_singleton.mp hmem)
      have hd2 : Disjoint Sa Sd := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({col} : Finset I) := hiad ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (mem_singleton.mp hmem)
      have hd3 : Disjoint Sb Sd := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({fcol b hb} : Finset I) := hibd ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (hc1.trans (mem_singleton.mp hmem).symm).symm
      have htot := card_le_univ (Sa ∪ Sb ∪ Sd)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd2, hd3⟩),
        card_union_of_disjoint hd1, hca, hcb', hcd, Fintype.card_fin] at htot
      omega
    -- Upper bound: e_E(W, Y) ≤ 17, hence ∑_{z ∈ W} deg_H(z) ≥ 8!
    have heWY_le17 : ∑ z ∈ W, (nb E z ∩ Y).card ≤ 17 := by
      have hcb := hcross_bound ∅ (empty_subset Y) 4 (le_refl 4) (fun _ h => (notMem_empty _ h).elim)
      rw [hZW_eq, hP5, card_empty] at hcb; omega
    have hdegH_sum : 8 ≤ ∑ z ∈ W, (nb E z ∩ W).card := by
      have htot : ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) ≥ 25 := by
        calc 25 = ∑ _z ∈ W, 5 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ z ∈ W, rdeg M A z := sum_le_sum fun z hz => (hpz_card_bounds z (hZW_eq ▸ hz)).2.2.2.1
          _ = ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) := by
            refine sum_congr rfl fun z hz => ?_
            have hsp := card_sdiff_add_card_inter (nb E z) Y
            rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
            have heq : nb E z \ Y = nb E z ∩ W := by
              ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
              constructor
              · rintro ⟨hwe, hwY⟩
                have hwx : w ≠ x := fun e => by
                  subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (hZW_eq ▸ hz) (mem_nb.mpr h)
                exact ⟨hwe, hwx, hwY⟩
              · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
            rw [heq] at hsp; exact hsp.symm
      rw [sum_add_distrib] at htot; omega
    -- Pick a ∈ W with deg_H(a) ≥ 2
    have hex_a : ∃ a : V, ∃ ha : a ∈ W, 2 ≤ (nb E a ∩ W).card := by
      by_contra hno; push Not at hno
      have hle : ∑ z ∈ W, (nb E z ∩ W).card ≤ ∑ _z ∈ W, 1 :=
        sum_le_sum fun z hz => Nat.lt_succ_iff.mp (hno z hz)
      rw [sum_const, smul_eq_mul, hW] at hle; omega
    obtain ⟨a, haW, ha_deg2⟩ := hex_a
    set col := fcol a haW
    let K := W.filter (fun z => ∃ hz : z ∈ W, fcol z hz = col)
    have hK_sub : K ⊆ W := filter_subset _ _
    have hK_closed : ∀ z ∈ K, nb E z ∩ W ⊆ K := by
      intro z hz w hw
      obtain ⟨hzW', _, hcz⟩ := mem_filter.mp hz
      obtain ⟨hwe, hwW⟩ := mem_inter.mp hw
      exact mem_filter.mpr ⟨hwW, hwW, (hH_edge hzW' hwW (mem_nb.mp hwe)).1.symm.trans hcz⟩
    have haK : a ∈ K := mem_filter.mpr ⟨haW, haW, rfl⟩
    have hK_ge3 : 3 ≤ K.card := by
      have hsub : insert a (nb E a ∩ W) ⊆ K := insert_subset_iff.mpr ⟨haK, hK_closed a haK⟩
      have ha_not : a ∉ nb E a ∩ W := fun h => not_self_nb a (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1)
      have := card_le_card hsub; rw [card_insert_of_notMem ha_not] at this; omega
    have hK_le5 : K.card ≤ 5 := by rw [← hW]; exact card_le_card hK_sub
    by_cases hK5 : K.card = 5
    · -- Case 5A: ALL 5 vertices of W share color `col` ⇒ M_col covers 10 vertices ⇒ csz c col = 0!
      have hKW : K = W := eq_of_subset_of_card_le hK_sub (by rw [hW, hK5])
      have hcol_all : ∀ z (hz : z ∈ W), fcol z hz = col := fun z hz => by
        have : z ∈ K := hKW ▸ hz
        obtain ⟨_, hz', h⟩ := mem_filter.mp this; exact h
      -- The 5 endpoints fy z hz in Y are pairwise distinct (disjoint pairs in color col!)
      have hfy_inj : ∀ z₁ (h₁ : z₁ ∈ W) z₂ (h₂ : z₂ ∈ W), fy z₁ h₁ = fy z₂ h₂ → z₁ = z₂ := by
        intro z₁ h₁ z₂ h₂ heq
        by_contra hne
        have hp1 : (({fy z₁ h₁, z₁} : B), col) ∈ A := hcol_all z₁ h₁ ▸ hfA z₁ h₁
        have hp2 : (({fy z₂ h₂, z₂} : B), col) ∈ A := hcol_all z₂ h₂ ▸ hfA z₂ h₂
        have hpeq_ne : (({fy z₁ h₁, z₁} : B), col) ≠ (({fy z₂ h₂, z₂} : B), col) := fun e => by
          have hpair : ({fy z₁ h₁, z₁} : B) = {fy z₂ h₂, z₂} := congrArg Prod.fst e
          have hmem : z₁ ∈ ({fy z₂ h₂, z₂} : B) := hpair ▸ by simp
          rcases (show z₁ = fy z₂ h₂ ∨ z₁ = z₂ by simpa using hmem) with h | h
          · exact hzY (hZW_eq ▸ h₁) (h ▸ hfy z₂ h₂)
          · exact hne h
        exact disjoint_left.mp ((hA.2 _ hp1 _ hp2 hpeq_ne).2 rfl)
          (show fy z₁ h₁ ∈ ({fy z₁ h₁, z₁} : B) by simp)
          (show fy z₁ h₁ ∈ ({fy z₂ h₂, z₂} : B) by rw [heq]; simp)
      -- Pick a triple T ∈ cblk c col (exists by csz_pos_of_no6!)
      obtain ⟨T, hT⟩ := card_pos.mp (csz_pos_of_no6 hc hno6 col)
      have hcT : c T = col := (mem_filter.mp hT).2
      -- T is disjoint from {x} ∪ W ∪ (W.attach.image (fun z => fy z.1 z.2))!
      let Y5 := W.attach.image (fun z => fy z.1 z.2)
      have hY5_sub : Y5 ⊆ Y := fun y hy => by
        obtain ⟨z, _, rfl⟩ := mem_image.mp hy; exact hfy z.1 z.2
      have hY5_card : Y5.card = 5 := by
        rw [card_image_of_injective _ (fun a b h => Subtype.ext (hfy_inj a.1 a.2 b.1 b.2 h)), card_attach, hW]
      have hT_sub : T.1 ⊆ Y \ Y5 := by
        intro v hvT
        have hvx : v ≠ x := fun e => hfcol a haW (mem_union_left _ (mem_tc.mpr ⟨T, e ▸ hvT, hcT⟩))
        have hvW : v ∉ W := fun hvW =>
          disjoint_left.mp ((hA.1 _ (hcol_all v hvW ▸ hfA v hvW)).2 T hcT) hvT (by simp)
        have hvY : v ∈ Y := by
          by_contra hvY'
          exact hvW (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY']⟩)
        have hvY5 : v ∉ Y5 := fun hv => by
          obtain ⟨z, _, rfl⟩ := mem_image.mp hv
          exact disjoint_left.mp ((hA.1 _ (hcol_all z.1 z.2 ▸ hfA z.1 z.2)).2 T hcT) hvT (by simp)
        exact mem_sdiff.mpr ⟨hvY, hvY5⟩
      have hle := card_le_card hT_sub
      rw [card_sdiff_of_subset hY5_sub, hY, hY5_card] at hle
      have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      omega
    · -- Case 5B: 3 ≤ K.card ≤ 4!
      have hK_no_out : ∀ z ∈ W \ K, nb E z ∩ W ⊆ W \ K := by
        intro z hz w hw
        obtain ⟨hwe, hwW⟩ := mem_inter.mp hw
        refine mem_sdiff.mpr ⟨hwW, fun hwK => ?_⟩
        have hzK : z ∈ K := hK_closed w hwK (mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hwe), (mem_sdiff.mp hz).1⟩)
        exact (mem_sdiff.mp hz).2 hzK
      -- Every vertex in a triangle-free graph on m vertices has ∑ deg ≤ 2 * (m/2) * ((m+1)/2)
      -- Specifically if K.card = 3: sum over K ≤ 4, sum over W \ K (size 2) ≤ 2, total ≤ 6 < 8!
      have hK4 : K.card = 4 := by
        by_contra hne
        have hK3 : K.card = 3 := by omega
        have hWK2 : (W \ K).card = 2 := by rw [card_sdiff_of_subset hK_sub, hW, hK3]
        have hsum_WK : ∑ z ∈ W \ K, (nb E z ∩ W).card ≤ 2 := by
          calc ∑ z ∈ W \ K, (nb E z ∩ W).card
              ≤ ∑ _z ∈ W \ K, 1 := sum_le_sum fun z hz => by
                have hsub : nb E z ∩ W ⊆ (W \ K).erase z := fun w hw =>
                  mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_no_out z hz hw⟩
                have := card_le_card hsub; rw [card_erase_of_mem hz, hWK2] at this; exact this
            _ = 2 := by rw [sum_const, smul_eq_mul, hWK2, mul_one]
        have hsum_K : ∑ z ∈ K, (nb E z ∩ W).card ≤ 4 := by
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (nb E a ∩ W).card)
          have hsub : nb E a ∩ W ⊆ K.erase a := fun w hw =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_closed a haK hw⟩
          have ha_le2 : (nb E a ∩ W).card ≤ 2 := by
            have := card_le_card hsub; rw [card_erase_of_mem haK, hK3] at this; exact this
          have hKa_eq : nb E a ∩ W = K.erase a := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem haK, hK3]; omega)
          rw [← add_sum_erase K _ haK]
          have hother : ∑ z ∈ K.erase a, (nb E z ∩ W).card ≤ 2 := by
            calc _ ≤ ∑ _z ∈ K.erase a, 1 := sum_le_sum fun z hz => by
                  have hsubz : nb E z ∩ W ⊆ {a} := fun w hw => by
                    rw [mem_singleton]; by_contra hwa
                    have hwK : w ∈ K := hK_closed z (mem_erase.mp hz).2 hw
                    have hw_er : w ∈ K.erase a := mem_erase.mpr ⟨hwa, hwK⟩
                    have hza : ({a, z} : B) ∈ E := mem_nb.mp (mem_inter.mp (hKa_eq.symm ▸ hz)).1
                    have hwa' : ({a, w} : B) ∈ E := mem_nb.mp (mem_inter.mp (hKa_eq.symm ▸ hw_er)).1
                    exact hH_tri haW (hK_sub (mem_erase.mp hz).2) (hK_sub hwK) hza (mem_nb.mp (mem_inter.mp hw).1) hwa'
                  exact (card_le_card hsubz).trans (by simp)
              _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem haK, hK3, mul_one]
          omega
        have htot : ∑ z ∈ W, (nb E z ∩ W).card =
            ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
          rw [← sum_sdiff hK_sub]; ring
        omega
      -- K.card = 4, (W \ K).card = 1!
      have hWK1 : (W \ K).card = 1 := by rw [card_sdiff_of_subset hK_sub, hW, hK4]
      have hsum_WK0 : ∑ z ∈ W \ K, (nb E z ∩ W).card = 0 := by
        apply sum_eq_zero; intro z hz
        have hsub : nb E z ∩ W ⊆ (W \ K).erase z := fun w hw =>
          mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_no_out z hz hw⟩
        have := card_le_card hsub; rw [card_erase_of_mem hz, hWK1] at this; omega
      have hsum_K_ge8 : 8 ≤ ∑ z ∈ K, (nb E z ∩ W).card := by
        have htot : ∑ z ∈ W, (nb E z ∩ W).card =
            ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
          rw [← sum_sdiff hK_sub]; ring
        omega
      -- Pick b ∈ nb E a ∩ W! Notice K has size 4 and is triangle-free with ∑ deg ≥ 8, so every z ∈ K has deg = 2!
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (nb E a ∩ W).card)
      have hbW : b ∈ W := (mem_inter.mp hb).2
      have habE : ({a, b} : B) ∈ E := mem_nb.mp (mem_inter.mp hb).1
      have hdeg_le2 (z : V) (hzK : z ∈ K) : (nb E z ∩ W).card = 2 := by
        -- Actually in any 4-vertex triangle-free graph, if some vertex has deg 3 then its 3 nbrs are independent (deg ≤ 1 each), sum ≤ 3 + 3 = 6 < 8!
        have hle2_all : ∀ u ∈ K, (nb E u ∩ W).card ≤ 2 := by
          intro u huK
          by_contra hgt2
          have hu_sub : nb E u ∩ W ⊆ K.erase u := fun w hw =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_closed u huK hw⟩
          have hu3 : (nb E u ∩ W).card = 3 := by
            have := card_le_card hu_sub; rw [card_erase_of_mem huK, hK4] at this; omega
          have hu_eq : nb E u ∩ W = K.erase u := eq_of_subset_of_card_le hu_sub (by rw [card_erase_of_mem huK, hK4, hu3])
          have hsum_le6 : ∑ v ∈ K, (nb E v ∩ W).card ≤ 6 := by
            rw [← add_sum_erase K _ huK, hu3]
            have hother : ∑ v ∈ K.erase u, (nb E v ∩ W).card ≤ 3 := by
              calc _ ≤ ∑ _v ∈ K.erase u, 1 := sum_le_sum fun v hv => by
                    have hsubv : nb E v ∩ W ⊆ {u} := fun w hw => by
                      rw [mem_singleton]; by_contra hwu
                      have hwK : w ∈ K := hK_closed v (mem_erase.mp hv).2 hw
                      have huv : ({u, v} : B) ∈ E := mem_nb.mp (mem_inter.mp (hu_eq.symm ▸ hv)).1
                      have huw : ({u, w} : B) ∈ E := mem_nb.mp (mem_inter.mp (hu_eq.symm ▸ mem_erase.mpr ⟨hwu, hwK⟩)).1
                      exact hH_tri (hK_sub huK) (hK_sub (mem_erase.mp hv).2) (hK_sub hwK) huv (mem_nb.mp (mem_inter.mp hw).1) huw
                    exact (card_le_card hsubv).trans (by simp)
                _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem huK, hK4, mul_one]
            omega
          omega
        by_contra hne
        have hlt : (nb E z ∩ W).card ≤ 1 := by have := hle2_all z hzK; omega
        have hsum_lt : ∑ u ∈ K, (nb E u ∩ W).card ≤ 7 := by
          rw [← add_sum_erase K _ hzK]
          have hother : ∑ u ∈ K.erase z, (nb E u ∩ W).card ≤ 6 := by
            calc _ ≤ ∑ _u ∈ K.erase z, 2 := sum_le_sum fun u hu => hle2_all u (mem_erase.mp hu).2
              _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzK, hK4]
          omega
        omega
      -- Now {a, b} ∈ E(H) gives used(a) \ {col} and used(b) \ {col} complementary 3-subsets of Fin 7 \ {col}!
      obtain ⟨hcab, h4a, h4b, hiab⟩ := hH_edge haW hbW habE
      have hcol_a : col ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hfA a haW, by simp, rfl⟩)
      have hcol_b : col ∈ used c A b := by
        change fcol a haW ∈ used c A b; rw [hcab]
        exact mem_union_right _ (mem_pc.mpr ⟨_, hfA b hbW, by simp, rfl⟩)
      have hFa_card : ((univ : Finset I) \ used c A a).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4a]
      have hFb_card : ((univ : Finset I) \ used c A b).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4b]
      have hFa_eq : (univ : Finset I) \ used c A a = (used c A b).erase col := by
        apply eq_of_subset_of_card_le
        · intro i hi
          have hia : i ∉ used c A a := (mem_sdiff.mp hi).2
          have hun := no_add hA hmin habE
          have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
          exact mem_erase.mpr ⟨fun e => hia (e ▸ hcol_a), (mem_union.mp hm).resolve_left hia⟩
        · rw [card_erase_of_mem hcol_b, h4b, hFa_card]
      have hFb_eq : (univ : Finset I) \ used c A b = (used c A a).erase col := by
        apply eq_of_subset_of_card_le
        · intro i hi
          have hib : i ∉ used c A b := (mem_sdiff.mp hi).2
          have hun := no_add hA hmin habE
          have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
          exact mem_erase.mpr ⟨fun e => hib (e ▸ hcol_b), (mem_union.mp hm).resolve_right hib⟩
        · rw [card_erase_of_mem hcol_a, h4a, hFb_card]
      -- Since used c A x ⊆ (univ \ {col}) = F(a) ∪ F(b) has size 3, one of F(a) ∩ used x or F(b) ∩ used x has size ≥ 2!
      have hpart : used c A x ⊆ ((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) := by
        intro i hi
        have hic : i ≠ col := fun e => hfcol a haW (by change col ∈ used c A x; exact e ▸ hi)
        rw [hFa_eq, hFb_eq]
        have hun := no_add hA hmin habE
        have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
        rcases mem_union.mp hm with h | h
        · exact mem_union_right _ (mem_erase.mpr ⟨hic, h⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hic, h⟩)
      have hge2_ab : 2 ≤ (((univ : Finset I) \ used c A a) ∩ used c A x).card ∨
          2 ≤ (((univ : Finset I) \ used c A b) ∩ used c A x).card := by
        have hsub : used c A x ⊆ (((univ : Finset I) \ used c A a) ∩ used c A x) ∪
            (((univ : Finset I) \ used c A b) ∩ used c A x) := fun i hi => by
          rcases mem_union.mp (hpart hi) with h | h
          · exact mem_union_left _ (mem_inter.mpr ⟨h, hi⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨h, hi⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [hux3] at hle; omega
      -- Helper: if u ∈ K has 2 ≤ |(univ \ used u) ∩ used x|, then u hits ≥ 4 vertices of Y with |used y| ≥ 6 ⇒ contradiction!
      have hkill_u (u : V) (huK : u ∈ K)
          (h2 : 2 ≤ (((univ : Finset I) \ used c A u) ∩ used c A x).card) : False := by
        have huW : u ∈ W := hK_sub huK
        have hdegW2 : (nb E u ∩ W).card = 2 := hdeg_le2 u huK
        have hdegY_ge3 : 3 ≤ (nb E u ∩ Y).card := by
          have hsp := card_sdiff_add_card_inter (nb E u) Y
          rw [nb_card hrem2] at hsp; change (nb E u \ Y).card + (nb E u ∩ Y).card = rdeg M A u at hsp
          have heq : nb E u \ Y = nb E u ∩ W := by
            ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
            constructor
            · rintro ⟨hwe, hwY⟩
              have hwx : w ≠ x := fun e => by
                subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (hZW_eq ▸ huW) (mem_nb.mpr h)
              exact ⟨hwe, hwx, hwY⟩
            · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
          rw [heq] at hsp
          have hru := (hpz_card_bounds u (hZW_eq ▸ huW)).2.2.2.1; omega
        let Su := insert (fy u huW) (nb E u ∩ Y)
        have hfy_not : fy u huW ∉ nb E u ∩ Y := fun h =>
          (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).2
            (mem_image.mpr ⟨({fy u huW, u}, fcol u huW), hfA u huW, pair_comm (fy u huW) u⟩)
        have hSu_sub : Su ⊆ Y := insert_subset_iff.mpr ⟨hfy u huW, inter_subset_right⟩
        have hSu_ge4 : 4 ≤ Su.card := by rw [card_insert_of_notMem hfy_not]; omega
        have h6 : 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A u)).card := by
          have hdisj : Disjoint ((univ : Finset I) \ used c A x) (((univ : Finset I) \ used c A u) ∩ used c A x) := by
            rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
          have hsub : ((univ : Finset I) \ used c A x) ∪ (((univ : Finset I) \ used c A u) ∩ used c A x) ⊆
              ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A u) :=
            union_subset_union_right inter_subset_left
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_univ,
            Fintype.card_fin, hux3] at hle
          omega
        have hSu_used : ∀ y ∈ Su, 6 ≤ (used c A y).card := fun y hy => by
          refine h6.trans (card_le_card fun i hi => ?_)
          rcases mem_insert.mp hy with rfl | hyE
          · rcases mem_union.mp hi with hix | hiu
            · have hun := hfull (fy u huW) (hfy u huW)
              have hm : i ∈ used c A x ∪ used c A (fy u huW) := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
            · have hun := recolor_used_univ hA hmin (mem_nb.mp (hfy u huW)) (hfA u huW) (hfcol u huW)
              have hm : i ∈ used c A (fy u huW) ∪ used c A u := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiu).2
          · obtain ⟨hyEu, hyY⟩ := mem_inter.mp hyE
            rcases mem_union.mp hi with hix | hiu
            · have hun := hfull y hyY
              have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
            · have hun := no_add hA hmin (mem_nb.mp hyEu)
              have hm : i ∈ used c A u ∪ used c A y := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hiu).2
        have hcb := hcross_bound Su hSu_sub 6 (by omega) hSu_used
        rw [hZW_eq, hP5] at hcb -- gives ∑ z ∈ W, (nb E z ∩ Y).card + 2 * Su.card ≤ 17 ⇒ ≤ 9!
        -- Meanwhile ∑_{z ∈ W} deg_H(z) = 8, so ∑_{z ∈ W} (nb E z ∩ Y).card ≥ 25 - 8 = 17!
        have hsum_K8 : ∑ z ∈ K, (nb E z ∩ W).card = 8 := by
          calc ∑ z ∈ K, (nb E z ∩ W).card = ∑ _z ∈ K, 2 := sum_congr rfl fun z hz => hdeg_le2 z hz
            _ = 8 := by rw [sum_const, smul_eq_mul, hK4]
        have hsum_W8 : ∑ z ∈ W, (nb E z ∩ W).card = 8 := by
          have htot : ∑ z ∈ W, (nb E z ∩ W).card =
              ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
            rw [← sum_sdiff hK_sub]; ring
          omega
        have htot25 : 25 ≤ ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) := by
          calc 25 = ∑ _z ∈ W, 5 := by rw [sum_const, smul_eq_mul, hW]
            _ ≤ ∑ z ∈ W, rdeg M A z := sum_le_sum fun z hz => (hpz_card_bounds z (hZW_eq ▸ hz)).2.2.2.1
            _ = _ := by
              refine sum_congr rfl fun z hz => ?_
              have hsp := card_sdiff_add_card_inter (nb E z) Y
              rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
              have heq : nb E z \ Y = nb E z ∩ W := by
                ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
                constructor
                · rintro ⟨hwe, hwY⟩
                  have hwx : w ≠ x := fun e => by
                    subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (hZW_eq ▸ hz) (mem_nb.mpr h)
                  exact ⟨hwe, hwx, hwY⟩
                · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
              rw [heq] at hsp; exact hsp.symm
        rw [sum_add_distrib] at htot25
        omega
      rcases hge2_ab with h2a | h2b
      · exact hkill_u a haK h2a
      · exact hkill_u b (hK_closed a haK hb) h2b

lemma step2_no_rdeg6_td_le1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax1 : ac A x = 1) (htx1 : td M x ≤ 1) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hux_le2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_of_rdeg6 hL hM hd hno6 hc hno62 hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_ge5 : 5 ≤ P.card := by
    have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
    obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
    rw [hsumP, used_card hc hA, hax1, hY, show Nat.choose 6 2 = 15 by decide] at hmass
    change R.card + td M x ≤ 13 at hR
    change (7 - (td M x + 1)) * 6 * 2 ≤ 15 + 3 * R.card + 2 * P.card at hmass
    interval_cases td M x <;> omega
  let Z := P.biUnion (fun p => p.1 \ Y)
  have hzstep (z : V) (hz : z ∈ Z) :
      ∃ y ∈ Y, ∃ col : I, (({y, z} : B), col) ∈ A ∧ col ∉ used c A x ∧ z ∈ W ∧
        5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, hdw, haw1, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    exact ⟨y, hy, p.2, by simpa [← he] using (mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
      hw, hrw, hdw, haw1, haw2⟩
  have hzW : Z ⊆ W := fun z hz => (hzstep z hz).choose_spec.2.choose_spec.2.2.1
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hzW hz)).2 (mem_insert_of_mem h)
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  -- Z is independent in E via z_edge_common_color + step3_no_rdeg6_td2!
  have hZind (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z, w} : B) ∉ E := by
    intro hzw
    obtain ⟨yz, hyz, cz, hpz, hcz, _, hrz, hdz, _, _⟩ := hzstep z hz
    obtain ⟨yw, hyw, cw, hpw, hcw, _, hrw, _, _, _⟩ := hzstep w hw
    have hcomm := z_edge_common_color hL hM hd hno6 hc hno62 hA hmin hrx hrz hrw
      (mem_nb.mp hyz) (mem_nb.mp hyw) hpz hpw hcz hcw hzw
    have haz2 : ac A z = 2 := hcomm.2.2.2.2.1
    have htdz2 : td M z = 2 := hcomm.2.2.2.2.2.2.1
    have hspz := residual_split hA z
    have hrz6z := rdeg_le_six hL hM hd hno6 hc hA hmin z
    have hrz5 : rdeg M A z = 5 := by
      by_contra hne
      exact hno62 A hA hmin z (by omega) haz2
    let D := insert (({x, yz} : B), cz) (A.erase (({yz, z} : B), cz))
    obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hrz5 (mem_nb.mp hyz) hpz hcz
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change rdeg M D z = 6 at hDz6
    change ac D z + 1 = ac A z at hDaz
    exact step3_no_rdeg6_td2 hL hM hd hno6 hc hbal hno62 hD (fun F hF => hphi.symm ▸ hmin F hF)
      hDz6 (by omega) htdz2
  have hupper : P.card ≤ Z.card * 2 := by
    have hpZ : P ⊆ Z.biUnion (ai A) := by
      intro p hp
      obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
      exact mem_biUnion.mpr ⟨z, hzZ, mem_filter.mpr ⟨(mem_filter.mp hp).1, by simp [he]⟩⟩
    calc P.card ≤ (Z.biUnion (ai A)).card := card_le_card hpZ
      _ ≤ ∑ z ∈ Z, (ai A z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => (hzstep z hz).choose_spec.2.choose_spec.2.2.2.2.2.2
      _ = Z.card * 2 := by simp [smul_eq_mul]
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]; rw [pair_comm z y, and_comm]
  have hcrossLow : Z.card * Z.card ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hsp := card_sdiff_add_card_inter (nb E z) Y
    rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
    have hsub : nb E z \ Y ⊆ W \ Z := by
      intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
      have hwx : w ≠ x := fun e => by
        subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hz (mem_nb.mpr h)
      have hwZ : w ∉ Z := fun h => hZind z w hz h (mem_nb.mp hwe)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
    have hle := card_le_card hsub
    have hZle := card_le_card hzW
    rw [card_sdiff_of_subset hzW, hW] at hle
    have hrz := (hzstep z hz).choose_spec.2.choose_spec.2.2.2.1
    omega
  have hcrossUpper : (∑ y ∈ Y, (nb E y ∩ Z).card) ≤ P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (7 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, used_card hc hA, hax1, hY, sum_inter_incidence] at hcov
    have hs : (∑ y ∈ Y, (nb E y ∩ Z).card) +
        (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) ≤ ∑ _y ∈ Y, (4 + td M x) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hu := no_add_gt hc hA hmin (mem_nb.mp hy)
      rw [← used_card hc hA y] at hu
      have hr : (R.filter (fun b => y ∈ b.1)).card ≤ td M y := by
        rw [← ti_card]
        exact card_le_card fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩
      omega
    rw [sum_const, smul_eq_mul, hY] at hs
    interval_cases td M x <;> omega
  rw [hcross] at hcrossLow
  have hZle : Z.card ≤ 5 := by rw [← hW]; exact card_le_card hzW
  interval_cases Z.card <;> omega

lemma step4_no_rdeg6_ac0 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax0 : ac A x = 0) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hspx := residual_split hA x
  have hdx6 : pd M x = 6 := by omega
  have hbx := d_bound hM x
  have htx2 : td M x ≤ 2 := by omega
  have hux_le2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ ac A z = 1 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    obtain ⟨y, hy, z, hz, he, hrz, hdz, haz1, haz2⟩ :=
      p_endpoint_in_W_of_rdeg6 hL hM hd hno6 hc hno62 hA hmin hrx (by omega) hpA hip hne
    have haz_eq1 : ac A z = 1 := by
      by_contra hne1
      have haz_eq2 : ac A z = 2 := by omega
      have hspz := residual_split hA z
      have hrz6z := rdeg_le_six hL hM hd hno6 hc hA hmin z
      have hrz5 : rdeg M A z = 5 := by
        by_contra hne
        exact hno62 A hA hmin z (by omega) haz_eq2
      have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
      let D := insert (({x, y} : B), p.2) (A.erase (({y, z} : B), p.2))
      obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
        swap_tie_of_rdeg6_5 hA hrx hrz5 (mem_nb.mp hy) hp' hip
      change Valid c D at hD
      change phi M D = phi M A at hphi
      change rdeg M D z = 6 at hDz6
      change ac D z + 1 = ac A z at hDaz
      have hbz := d_bound hM z
      by_cases htd2 : td M z = 2
      · exact step3_no_rdeg6_td2 hL hM hd hno6 hc hbal hno62 hD (fun F hF => hphi.symm ▸ hmin F hF)
          hDz6 (by omega) htd2
      · exact step2_no_rdeg6_td_le1 hL hM hd hno6 hc hbal hno62 hD (fun F hF => hphi.symm ▸ hmin F hF)
          hDz6 (by omega) (by omega)
    exact ⟨y, hy, z, hz, he, haz_eq1⟩
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hstep p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_le5 : P.card ≤ 5 := by
    rw [← hW]
    choose fy hfy fz hfz hfe hfaz using hstep
    refine card_le_card_of_injOn (fun p => if h : p ∈ P then fz p h else x) ?_ ?_
    · intro p hp; have hp' : p ∈ P := mem_coe.mp hp; simp only [hp', dite_true]; exact hfz p hp'
    · intro p hp q hq heq
      have hp' : p ∈ P := mem_coe.mp hp; have hq' : q ∈ P := mem_coe.mp hq
      simp only [hp', hq', dite_true] at heq
      have h1 : p ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hp').1, by simp [hfe p hp']⟩
      have h2 : q ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hq').1, by rw [heq]; simp [hfe q hq']⟩
      exact card_le_one.mp (show (ai A (fz p hp')).card ≤ 1 by rw [← ac, hfaz p hp']) p h1 q h2
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
  rw [hsumP, used_card hc hA, hax0, add_zero, hY, show Nat.choose 6 2 = 15 by decide] at hmass
  interval_cases td M x <;> omega

theorem rdeg_le_five {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hno62 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 2 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 5 := by
  by_contra! hgt
  have hle6 := rdeg_le_six hL hM hd hno6 hc hA hmin x
  have hrx6 : rdeg M A x = 6 := by omega
  have hspx := residual_split hA x
  have hdx := hd x
  have hbx := d_bound hM x
  by_cases hax0 : ac A x = 0
  · exact step4_no_rdeg6_ac0 hL hM hd hno6 hc hbal hno62 hA hmin hrx6 hax0
  · by_cases hax1 : ac A x = 1
    · by_cases htd2 : td M x = 2
      · exact step3_no_rdeg6_td2 hL hM hd hno6 hc hbal hno62 hA hmin hrx6 hax1 htd2
      · exact step2_no_rdeg6_td_le1 hL hM hd hno6 hc hbal hno62 hA hmin hrx6 hax1 (by omega)
    · exact hno62 A hA hmin x hrx6 (by omega)


private def S5 (M : S) (A : Assign) : B := univ.filter fun v => rdeg M A v = 5

private def e5 (M : S) (A : Assign) : ℕ := ((remaining M A).filter fun e => e ⊆ S5 M A).card

private def phi2 (M : S) (A : Assign) : ℕ := 1000 * phi M A + e5 M A

lemma e5_lt_1000 (M : S) (A : Assign) : e5 M A < 1000 := by
  have hsub : (remaining M A).filter (fun e => e ⊆ S5 M A) ⊆ (univ : B).powersetCard 2 := by
    intro e he
    have hrem := (mem_filter.mp he).1
    have hp := (mem_sdiff.mp hrem).1
    exact mem_powersetCard.mpr ⟨subset_univ e, pair2 hp⟩
  have hle : e5 M A ≤ ((univ : B).powersetCard 2).card := card_le_card hsub
  have h66 : ((univ : B).powersetCard 2).card = 66 := by decide
  omega

lemma exists_min_phi2 {M : S} (c : Paint M 7) :
    ∃ A, Valid c A ∧ ∀ D, Valid c D → phi2 M A ≤ phi2 M D := by
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image cand (phi2 M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  exact ⟨A, (hm _).mp hA, fun D hD => hmin D ((hm _).mpr hD)⟩

lemma phi_le_of_phi2_le {M : S} {A D : Assign} (h : phi2 M A ≤ phi2 M D) :
    phi M A ≤ phi M D := by
  unfold phi2 at h
  have hA := e5_lt_1000 M A
  have hD := e5_lt_1000 M D
  omega

lemma e5_le_of_phi2_le {M : S} {A D : Assign} (h : phi2 M A ≤ phi2 M D)
    (heq : phi M A = phi M D) : e5 M A ≤ e5 M D := by
  unfold phi2 at h
  omega

lemma rdeg_add_used_le_nine {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + (used c A v).card ≤ 9 := by
  have h1 := d_bound hM v
  have h2 := hd v
  have h3 := residual_split hA v
  have h4 := used_card hc hA v
  omega

lemma ac_ge_of_rdeg_used {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    2 * (used c A v).card + rdeg M A v ≤ 11 + ac A v := by
  have h1 := d_bound hM v
  have h3 := residual_split hA v
  have h4 := used_card hc hA v
  omega

lemma rdeg_add_ac_le_eight {M : S} (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + ac A v ≤ 8 := by
  have h2 := hd v
  have h3 := residual_split hA v
  omega

lemma inter_used_add_rdeg_le_eleven {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u v : V} (huv : ({u, v} : B) ∈ remaining M A) :
    (used c A u ∩ used c A v).card + rdeg M A u + rdeg M A v ≤ 11 := by
  have hna := no_add hA hmin huv
  have hun : (used c A u ∪ used c A v).card = 7 := by rw [hna, card_univ, Fintype.card_fin]
  have hci := card_union_add_card_inter (used c A u) (used c A v)
  have hu := rdeg_add_used_le_nine hM hd hc hA u
  have hv := rdeg_add_used_le_nine hM hd hc hA v
  omega

lemma no_two_add_after_drop {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {v w u z : V} {i : I}
    (hp : (({v, w} : B), i) ∈ A)
    (hvu : ({v, u} : B) ∈ remaining M A)
    (hiu : i ∉ used c A u)
    (hwz : ({w, z} : B) ∈ remaining M A)
    (hzu : z ≠ u) :
    i ∈ used c A z := by
  by_contra hiz
  have hvuP : ({v, u} : B) ∈ Pairs M := (mem_sdiff.mp hvu).1
  have hvuN : ({v, u} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hvu).2
  have hwzP : ({w, z} : B) ∈ Pairs M := (mem_sdiff.mp hwz).1
  have hwzN : ({w, z} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hwz).2
  have hvwP : ({v, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hvw : v ≠ w := mem_pair_ne hvwP
  have hvu_ne : v ≠ u := mem_pair_ne hvuP
  have hwz_ne : w ≠ z := mem_pair_ne hwzP
  have huw : u ≠ w := by
    intro h; subst h
    exact hvuN (mem_image.mpr ⟨_, hp, rfl⟩)
  have hzv : z ≠ v := by
    intro h; subst h
    exact hwzN (mem_image.mpr ⟨_, hp, pair_comm z w⟩)
  let p : Entry := ({v, w}, i)
  let q : Entry := ({v, u}, i)
  let r : Entry := ({w, z}, i)
  have hA1 : Valid c (insert q (A.erase p)) := by
    have hvuP' : ({u, v} : B) ∈ Pairs M := by simpa [pair_comm] using hvuP
    have hvuN' : ({u, v} : B) ∉ A.image Prod.fst := by simpa [pair_comm] using hvuN
    have hv1 := swap_valid hA hp hiu hvuP' hvuN'
    simpa [q, p, pair_comm] using hv1
  have hrN : ({w, z} : B) ∉ (insert q (A.erase p)).image Prod.fst := by
    intro hmem
    obtain ⟨e, he, hef⟩ := mem_image.mp hmem
    rcases mem_insert.mp he with rfl | he'
    · dsimp only [q] at hef; have hw_in : w ∈ ({v, u} : B) := by rw [hef]; simp
      simp [hvw.symm, huw.symm] at hw_in
    · exact hwzN (mem_image.mpr ⟨e, mem_of_mem_erase he', hef⟩)
  have hfree : ∀ x ∈ ({w, z} : B), i ∉ used c (insert q (A.erase p)) x := by
    intro x hx hi
    have hxw_or_z : x = w ∨ x = z := by simpa using hx
    rcases mem_union.mp hi with ht | hpc
    · rcases hxw_or_z with rfl | rfl
      · exact erase_free hA hp (by simp) (mem_union_left _ ht)
      · exact hiz (mem_union_left _ ht)
    · obtain ⟨e, he, hxe, hei⟩ := mem_pc.mp hpc
      rcases mem_insert.mp he with rfl | he'
      · rcases hxw_or_z with rfl | rfl
        · simp [q, hvw.symm, huw.symm] at hxe
        · simp [q, hzv, hzu] at hxe
      · rcases hxw_or_z with rfl | rfl
        · exact erase_free hA hp (by simp) (mem_union_right _ (mem_pc.mpr ⟨e, he', hxe, hei⟩))
        · exact hiz (mem_union_right _ (mem_pc.mpr ⟨e, mem_of_mem_erase he', hxe, hei⟩))
  let D := insert r (insert q (A.erase p))
  have hDv : Valid c D := valid_ins hA1 hwzP hrN hfree
  have hq_not : q ∉ A.erase p := fun h => hvuN (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  have hr_not : r ∉ insert q (A.erase p) := fun h => hrN (mem_image.mpr ⟨r, h, rfl⟩)
  have hac_eq : ∀ x : V, ac D x = ac A x + (if x = u then 1 else 0) + (if x = z then 1 else 0) := by
    intro x
    have h1 := erase_card_inc hp x
    have h2 := insert_card_inc hq_not x
    have h3 := insert_card_inc hr_not x
    change ac (insert r (insert q (A.erase p))) x = _
    rw [h3, h2]
    by_cases hxv : x = v
    · subst hxv; simp [p, q, r, hvw, hvu_ne, hzv.symm] at h1 ⊢; omega
    · by_cases hxw : x = w
      · subst hxw; simp [p, q, r, hvw.symm, huw.symm, hwz_ne] at h1 ⊢; omega
      · by_cases hxu : x = u
        · subst hxu; simp [p, q, r, hvu_ne.symm, huw, hzu.symm] at h1 ⊢; omega
        · by_cases hxz : x = z
          · subst hxz; simp [p, q, r, hzv, hwz_ne.symm, hzu] at h1 ⊢; omega
          · simp [p, q, r, hxv, hxw, hxu, hxz] at h1 ⊢; omega
  have hr_le : ∀ x : V, rdeg M D x ≤ rdeg M A x := by
    intro x
    have hA_sp := residual_split hA x
    have hD_sp := residual_split hDv x
    have hax := hac_eq x
    omega
  have hr_u : rdeg M D u + 1 = rdeg M A u := by
    have hA_sp := residual_split hA u
    have hD_sp := residual_split hDv u
    have hax := hac_eq u
    simp [hzu.symm] at hax
    omega
  have hru_pos : 0 < rdeg M A u := by
    unfold rdeg PairDegree
    exact card_pos.mpr ⟨{v, u}, mem_filter.mpr ⟨hvu, by simp⟩⟩
  have hphi_lt : phi M D < phi M A := by
    unfold phi
    refine sum_lt_sum (fun x _ => Nat.mul_le_mul (hr_le x) (hr_le x)) ?_
    refine ⟨u, mem_univ u, ?_⟩
    nlinarith
  have hle := hmin D hDv
  omega

lemma mem_remaining_swap {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {v w u : V} {i : I} (hp : (({v, w} : B), i) ∈ A) (hvu : ({v, u} : B) ∈ remaining M A) :
    let D := insert (({v, u} : B), i) (A.erase (({v, w} : B), i))
    remaining M D = insert ({v, w} : B) ((remaining M A).erase ({v, u} : B)) := by
  intro D
  have hvwP : ({v, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hvuP : ({v, u} : B) ∈ Pairs M := (mem_sdiff.mp hvu).1
  have hvuN : ({v, u} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hvu).2
  have hfr : ({v, w} : B) ∉ (A.erase (({v, w} : B), i)).image Prod.fst := fresh_erase hA hp
  have hne_e : ({v, w} : B) ≠ ({v, u} : B) := by
    intro h; exact hvuN (mem_image.mpr ⟨_, hp, h⟩)
  ext e
  simp only [remaining, D, mem_sdiff, mem_insert, mem_erase, mem_image]
  constructor
  · rintro ⟨heP, heD⟩
    by_cases hew : e = {v, w}
    · exact Or.inl hew
    · right
      refine ⟨fun h => heD ⟨({v, u}, i), Or.inl rfl, h.symm⟩, heP, ?_⟩
      rintro ⟨q, hqA, rfl⟩
      have hqp : q ≠ ({v, w}, i) := fun h => hew (by simp [h])
      exact heD ⟨q, Or.inr ⟨hqp, hqA⟩, rfl⟩
  · rintro (rfl | ⟨heu, heP, heA⟩)
    · refine ⟨hvwP, ?_⟩
      rintro ⟨q, hq, hqe⟩
      rcases hq with rfl | hq'
      · exact hne_e hqe.symm
      · exact hfr (mem_image.mpr ⟨q, mem_erase.mpr hq', hqe⟩)
    · refine ⟨heP, ?_⟩
      rintro ⟨q, hq, hqe⟩
      rcases hq with rfl | hq'
      · exact heu hqe.symm
      · exact heA ⟨q, hq'.2, hqe⟩

lemma phi2_swap_54 {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (_hr5 : ∀ x, rdeg M A x ≤ 5)
    {v w u : V} {i : I}
    (hp : (({v, w} : B), i) ∈ A)
    (hvu : ({v, u} : B) ∈ remaining M A)
    (hiu : i ∉ used c A u)
    (hru : rdeg M A u = 5)
    (hrw : rdeg M A w ≤ 4) :
    let D := insert (({v, u} : B), i) (A.erase (({v, w} : B), i))
    rdeg M A w = 4 ∧ Valid c D ∧ phi M D = phi M A ∧
      (∀ x, rdeg M D x = if x = u then 4 else if x = w then 5 else rdeg M A x) ∧
      e5 M D + (nb (remaining M A) u ∩ S5 M A).card =
        e5 M A + (((nb (remaining M A) w ∩ S5 M A).erase u).card + if rdeg M A v = 5 then 1 else 0) := by
  intro D
  have hmin : ∀ E, Valid c E → phi M A ≤ phi M E := fun E hE => phi_le_of_phi2_le (hmin2 E hE)
  have hvuP : ({v, u} : B) ∈ Pairs M := (mem_sdiff.mp hvu).1
  have hvuN : ({v, u} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hvu).2
  have hvwP : ({v, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hvw : v ≠ w := mem_pair_ne hvwP
  have hvu_ne : v ≠ u := mem_pair_ne hvuP
  have huw : u ≠ w := by
    intro h; subst h; exact hvuN (mem_image.mpr ⟨_, hp, rfl⟩)
  have hvu' : ({u, v} : B) ∈ remaining M A := by simpa [pair_comm] using hvu
  have hge := (swap_rdeg_ge hA hmin hvu' hp hiu).2
  have hrw4 : rdeg M A w = 4 := by omega
  have hsr := swap_rdeg hA hvu_ne.symm huw hvw hp hiu hvu'
  have hDv : Valid c D := by simpa [D, pair_comm] using hsr.1
  have hsr' : rdeg M D u + 1 = rdeg M A u ∧ rdeg M D w = rdeg M A w + 1 ∧
      ∀ x, x ≠ u → x ≠ w → rdeg M D x = rdeg M A x := by
    simpa [D, pair_comm] using hsr.2
  have hrD : ∀ x, rdeg M D x = if x = u then 4 else if x = w then 5 else rdeg M A x := by
    intro x
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact hsr'.2.2 x h1 h2
  have hphi_eq : phi M D = phi M A := by
    have hpe := phi_swap_eq (M := M) (A := A) (D := D) huw hsr'.2.2
    have hruD : rdeg M D u = 4 := by rw [hrD u]; simp
    have hrwD : rdeg M D w = 5 := by rw [hrD w]; simp [huw.symm]
    rw [hru, hrw4, hruD, hrwD] at hpe
    omega
  -- Now prove the exact e5 identity!
  have hremD := mem_remaining_swap hA hp hvu
  change remaining M D = _ at hremD
  have hS5D : S5 M D = insert w ((S5 M A).erase u) := by
    ext x
    simp only [S5, mem_filter, mem_univ, true_and, mem_insert, mem_erase, hrD x]
    by_cases hxu : x = u
    · subst hxu; simp [huw]
    · by_cases hxw : x = w
      · subst hxw; simp [hxu]
      · simp [hxu, hxw]
  let EA := (remaining M A).filter fun e => e ⊆ S5 M A
  let ED := (remaining M D).filter fun e => e ⊆ S5 M D
  let E0 := EA.filter fun e => u ∉ e
  let Erem := EA.filter fun e => u ∈ e
  let Eadd := ED.filter fun e => w ∈ e
  have hEA_part : EA.card = E0.card + Erem.card := by
    rw [add_comm]
    exact (card_filter_add_card_filter_not (s := EA) (p := fun e => u ∈ e)).symm
  have hED_part : ED.card = (ED.filter fun e => w ∉ e).card + Eadd.card := by
    rw [add_comm]
    exact (card_filter_add_card_filter_not (s := ED) (p := fun e => w ∈ e)).symm
  have hw_not_S5A : w ∉ S5 M A := by simp [S5, hrw4]
  have hu_not_S5D : u ∉ S5 M D := by rw [hS5D]; simp [huw]
  have hE0_eq : ED.filter (fun e => w ∉ e) = E0 := by
    ext e
    simp only [ED, E0, EA, mem_filter, hremD, hS5D, mem_insert, mem_erase]
    constructor
    · rintro ⟨⟨(rfl | ⟨_, heR⟩), heS⟩, hwn⟩
      · exact (hwn (by simp)).elim
      · refine ⟨⟨heR, ?_⟩, ?_⟩
        · intro x hxe
          have hx := heS hxe
          rcases mem_insert.mp hx with rfl | hx'
          · exact (hwn hxe).elim
          · exact (mem_erase.mp hx').2
        · intro hue
          have hx := heS hue
          rcases mem_insert.mp hx with h | hx'
          · exact huw h
          · exact (mem_erase.mp hx').1 rfl
    · rintro ⟨⟨heR, heS⟩, hun⟩
      have hwn : w ∉ e := fun h => hw_not_S5A (heS h)
      have hne_vu : e ≠ {v, u} := fun h => hun (h ▸ by simp)
      refine ⟨⟨Or.inr ⟨hne_vu, heR⟩, ?_⟩, hwn⟩
      intro x hxe
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hun (h ▸ hxe), heS hxe⟩)
  have hErem_card : Erem.card = (nb (remaining M A) u ∩ S5 M A).card := by
    refine card_bij (fun e he => Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)
      have heR := (mem_filter.mp (mem_filter.mp he).1).1
      have heS := (mem_filter.mp (mem_filter.mp he).1).2
      rw [hspec.2] at heR heS
      exact mem_inter.mpr ⟨mem_nb.mpr heR, heS (by simp)⟩
    · intro e1 he1 e2 he2 heq
      have h1 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he1).1).1).1) (mem_filter.mp he1).2)
      have h2 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he2).1).1).1) (mem_filter.mp he2).2)
      rw [h1.2, h2.2, heq]
    · intro y hy
      obtain ⟨hyR, hyS⟩ := mem_inter.mp hy
      have huS : u ∈ S5 M A := by simp [S5, hru]
      have heErem : ({u, y} : B) ∈ Erem := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp hyR, ?_⟩, by simp⟩
        intro z hz
        rcases (show z = u ∨ z = y by simpa using hz) with rfl | rfl
        · exact huS
        · exact hyS
      refine ⟨{u, y}, heErem, ?_⟩
      have hsp := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heErem).1).1).1) (mem_filter.mp heErem).2)
      have hy_in : y ∈ ({u, Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heErem).1).1).1) (mem_filter.mp heErem).2)} : B) :=
        hsp.2 ▸ (by simp)
      have hyu : y ≠ u := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hyR)).1).symm
      exact Eq.symm ((show y = u ∨ y = _ by simpa using hy_in).resolve_left hyu)
  have hEadd_card : Eadd.card = ((nb (remaining M A) w ∩ S5 M A).erase u).card +
      if rdeg M A v = 5 then 1 else 0 := by
    let T := (nb (remaining M A) w ∩ S5 M A).erase u
    let T' := if rdeg M A v = 5 then insert v T else T
    have hv_not_T : v ∉ T := by
      intro hvT
      have hvwR : ({w, v} : B) ∈ remaining M A := mem_nb.mp (mem_inter.mp (mem_erase.mp hvT).2).1
      exact (mem_sdiff.mp hvwR).2 (mem_image.mpr ⟨_, hp, pair_comm v w⟩)
    have hT'_card : T'.card = T.card + if rdeg M A v = 5 then 1 else 0 := by
      unfold T'
      split_ifs
      · rw [card_insert_of_notMem hv_not_T]
      · omega
    rw [← hT'_card]
    refine card_bij (fun e he => Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)
      let y := Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)
      have hyw : y ≠ w := hspec.1
      have he_eq : e = {w, y} := hspec.2
      have heRD := (mem_filter.mp (mem_filter.mp he).1).1
      have heSD := (mem_filter.mp (mem_filter.mp he).1).2
      rw [he_eq] at heRD heSD
      have hySD : y ∈ S5 M D := heSD (by simp)
      rw [hS5D] at hySD
      have hyu : y ≠ u := (mem_erase.mp ((mem_insert.mp hySD).resolve_left hyw)).1
      have hyS5A : y ∈ S5 M A := (mem_erase.mp ((mem_insert.mp hySD).resolve_left hyw)).2
      rw [hremD] at heRD
      rcases mem_insert.mp heRD with hvw_eq | heRA
      · have hyv : y = v := by
          have hv_in : v ∈ ({w, y} : B) := hvw_eq ▸ (by simp)
          exact ((show v = w ∨ v = y by simpa using hv_in).resolve_left hvw).symm
        have hrv5 : rdeg M A v = 5 := by rw [← hyv]; exact (mem_filter.mp hyS5A).2
        change y ∈ T'
        rw [hyv]; simp [T', hrv5]
      · have hyT : y ∈ T := mem_erase.mpr ⟨hyu, mem_inter.mpr ⟨mem_nb.mpr (mem_erase.mp heRA).2, hyS5A⟩⟩
        unfold T'
        split_ifs
        · exact mem_insert_of_mem hyT
        · exact hyT
    · intro e1 he1 e2 he2 heq
      have h1 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he1).1).1).1) (mem_filter.mp he1).2)
      have h2 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he2).1).1).1) (mem_filter.mp he2).2)
      rw [h1.2, h2.2, heq]
    · intro y hy
      have hwSD : w ∈ S5 M D := by rw [hS5D]; simp
      have hy_props : ({w, y} : B) ∈ remaining M D ∧ y ∈ S5 M D := by
        unfold T' at hy
        split_ifs at hy with hrv5
        · rcases mem_insert.mp hy with rfl | hyT
          · refine ⟨?_, ?_⟩
            · rw [hremD]; exact mem_insert.mpr (Or.inl (pair_comm w y))
            · rw [hS5D]; exact mem_insert_of_mem (mem_erase.mpr ⟨hvu_ne, by simp [S5, hrv5]⟩)
          · obtain ⟨hyu, hyI⟩ := mem_erase.mp hyT
            obtain ⟨hyR, hyS⟩ := mem_inter.mp hyI
            refine ⟨?_, ?_⟩
            · rw [hremD]
              refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_nb.mp hyR⟩)
              intro h; have hw_in : w ∈ ({v, u} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at hw_in
            · rw [hS5D]; exact mem_insert_of_mem (mem_erase.mpr ⟨hyu, hyS⟩)
        · obtain ⟨hyu, hyI⟩ := mem_erase.mp hy
          obtain ⟨hyR, hyS⟩ := mem_inter.mp hyI
          refine ⟨?_, ?_⟩
          · rw [hremD]
            refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_nb.mp hyR⟩)
            intro h; have hw_in : w ∈ ({v, u} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at hw_in
          · rw [hS5D]; exact mem_insert_of_mem (mem_erase.mpr ⟨hyu, hyS⟩)
      have heEadd : ({w, y} : B) ∈ Eadd := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy_props.1, ?_⟩, by simp⟩
        intro z hz
        rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl
        · exact hwSD
        · exact hy_props.2
      refine ⟨{w, y}, heEadd, ?_⟩
      have hsp := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heEadd).1).1).1) (mem_filter.mp heEadd).2)
      have hy_in : y ∈ ({w, Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heEadd).1).1).1) (mem_filter.mp heEadd).2)} : B) :=
        hsp.2 ▸ (by simp)
      have hyw : y ≠ w := (mem_pair_ne (mem_sdiff.mp hy_props.1).1).symm
      exact Eq.symm ((show y = w ∨ y = _ by simpa using hy_in).resolve_left hyw)
  refine ⟨hrw4, hDv, hphi_eq, hrD, ?_⟩
  change ED.card + _ = EA.card + _
  rw [hED_part, hE0_eq, hEA_part, hErem_card, hEadd_card]
  omega

-- ============================================================
-- Pure cycle-impossibility proofs in S5: C_3, C_5, C_>=8, C_7, C_6
-- ============================================================

lemma free_card_ge_three_of_rdeg5 {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hv : rdeg M A v = 5) :
    3 ≤ ((univ : Finset I) \ used c A v).card := by
  have hle := rdeg_add_used_le_nine hM hd hc hA v
  have hs := card_sdiff_of_subset (subset_univ (used c A v))
  have h7 : (univ : Finset I).card = 7 := by simp
  omega

lemma free_disj_of_rem {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u v : V} (huv : ({u, v} : B) ∈ remaining M A) :
    Disjoint ((univ : Finset I) \ used c A u) ((univ : Finset I) \ used c A v) := by
  rw [disjoint_left]
  intro i hiu hiv
  have hna := no_add hA hmin huv
  have him : i ∈ used c A u ∪ used c A v := hna ▸ mem_univ i
  rcases mem_union.mp him with h | h
  · exact (mem_sdiff.mp hiu).2 h
  · exact (mem_sdiff.mp hiv).2 h

lemma no_c3 {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u v w : V} (hu : rdeg M A u = 5) (hv : rdeg M A v = 5) (hw : rdeg M A w = 5)
    (huv : ({u, v} : B) ∈ remaining M A) (hvw : ({v, w} : B) ∈ remaining M A)
    (huw : ({u, w} : B) ∈ remaining M A) : False := by
  let Fu := (univ : Finset I) \ used c A u
  let Fv := (univ : Finset I) \ used c A v
  let Fw := (univ : Finset I) \ used c A w
  have hduv := free_disj_of_rem hA hmin huv
  have hdvw := free_disj_of_rem hA hmin hvw
  have hduw := free_disj_of_rem hA hmin huw
  have hc1 := free_card_ge_three_of_rdeg5 hM hd hc hA hu
  have hc2 := free_card_ge_three_of_rdeg5 hM hd hc hA hv
  have hc3 := free_card_ge_three_of_rdeg5 hM hd hc hA hw
  have hd_u_vw : Disjoint Fu (Fv ∪ Fw) := disjoint_union_right.mpr ⟨hduv, hduw⟩
  have hsum : (Fu ∪ (Fv ∪ Fw)).card = Fu.card + Fv.card + Fw.card := by
    rw [card_union_of_disjoint hd_u_vw, card_union_of_disjoint hdvw, add_assoc]
  have hle7 : (Fu ∪ (Fv ∪ Fw)).card ≤ 7 := by
    calc _ ≤ (univ : Finset I).card := card_le_card (subset_univ _)
      _ = 7 := by simp
  dsimp only [Fu, Fv, Fw] at hsum hle7
  omega

/-- A chordless cycle of length `m` in `S5 M A`. -/
private def IsChordlessCycle (M : S) (A : Assign) (m : ℕ) (f : Fin m → V) : Prop :=
  3 ≤ m ∧ Function.Injective f ∧
  (∀ k : Fin m, rdeg M A (f k) = 5) ∧
  (∀ j k : Fin m, ({f j, f k} : B) ∈ remaining M A ↔
    (j.val + 1) % m = k.val ∨ (k.val + 1) % m = j.val)

lemma no_c5 {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {f : Fin 5 → V} (hC : IsChordlessCycle M A 5 f) : False := by
  obtain ⟨_, _, hr5, hadj⟩ := hC
  let F : Fin 5 → Finset I := fun k => (univ : Finset I) \ used c A (f k)
  have hge3 : ∀ k : Fin 5, 3 ≤ (F k).card := fun k => free_card_ge_three_of_rdeg5 hM hd hc hA (hr5 k)
  have hsum_lo : 15 ≤ ∑ k : Fin 5, (F k).card := by
    calc 15 = ∑ _k : Fin 5, 3 := by decide
      _ ≤ ∑ k : Fin 5, (F k).card := sum_le_sum fun k _ => hge3 k
  have hswap : ∑ k : Fin 5, (F k).card = ∑ i : I, ((univ : Finset (Fin 5)).filter fun k => i ∈ F k).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_filter]
    congr 1; ext i; simp
  have hle2 : ∀ i : I, ((univ : Finset (Fin 5)).filter fun k => i ∈ F k).card ≤ 2 := by
    intro i
    let S_i := (univ : Finset (Fin 5)).filter fun k => i ∈ F k
    have hind : ∀ j ∈ S_i, ∀ k ∈ S_i, (j.val + 1) % 5 ≠ k.val := by
      intro j hj k hk hjk
      have he : ({f j, f k} : B) ∈ remaining M A := (hadj j k).mpr (Or.inl hjk)
      exact disjoint_left.mp (free_disj_of_rem hA hmin he) (mem_filter.mp hj).2 (mem_filter.mp hk).2
    have hsub : S_i.card ≤ 2 := by
      -- Any subset of Fin 5 with no consecutive mod-5 elements has card <= 2
      have hall : ∀ T : Finset (Fin 5), (∀ j ∈ T, ∀ k ∈ T, (j.val + 1) % 5 ≠ k.val) → T.card ≤ 2 := by
        decide
      exact hall S_i hind
    exact hsub
  have hsum_hi : ∑ i : I, ((univ : Finset (Fin 5)).filter fun k => i ∈ F k).card ≤ 14 := by
    calc _ ≤ ∑ _i : I, 2 := sum_le_sum fun i _ => hle2 i
      _ = 14 := by decide
  rw [hswap] at hsum_lo
  omega

lemma rem_deg_in_cycle {M : S} {A : Assign} {m : ℕ} {f : Fin m → V}
    (hC : IsChordlessCycle M A m f) (k : Fin m) :
    (nb (remaining M A) (f k) ∩ univ.image f).card = 2 := by
  obtain ⟨hm3, hinj, _, hadj⟩ := hC
  let k1 : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let k2 : Fin m := ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne : f k1 ≠ f k2 := by
    intro h
    have heq := hinj h
    have hv : k1.val = k2.val := congrArg Fin.val heq
    simp only [k1, k2] at hv
    have hk := k.isLt
    have h1 : (k.val + 1) % m = if k.val + 1 < m then k.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : k.val + 1 = m := by omega
        rw [this, Nat.mod_self]
    have h2 : (k.val + m - 1) % m = if k.val = 0 then m - 1 else k.val - 1 := by
      split_ifs with hz
      · rw [hz]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · have : k.val + m - 1 = (k.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv
    split_ifs at hv <;> omega
  have heq : nb (remaining M A) (f k) ∩ univ.image f = {f k1, f k2} := by
    ext x
    simp only [mem_inter, mem_nb, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr, j, rfl⟩
      rcases (hadj k j).mp hr with h1 | h2
      · left; congr 1; exact Fin.ext h1.symm
      · right; congr 1; apply Fin.ext
        have hj := j.isLt; have hk := k.isLt
        simp only [k2]
        by_cases hj' : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj'] at h2
          have : k.val + m - 1 = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj_eq : j.val = m - 1 := by omega
          have hk0 : k.val = 0 := by
            have : j.val + 1 = m := by omega
            rw [this, Nat.mod_self] at h2; omega
          rw [hk0, hj_eq]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    · rintro (rfl | rfl)
      · exact ⟨(hadj k k1).mpr (Or.inl rfl), k1, rfl⟩
      · refine ⟨(hadj k k2).mpr (Or.inr ?_), k2, rfl⟩
        have hk := k.isLt
        simp only [k2]
        by_cases hk0 : k.val = 0
        · rw [hk0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
        · have : k.val + m - 1 = (k.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show k.val - 1 < m by omega), show k.val - 1 + 1 = k.val by omega,
            Nat.mod_eq_of_lt hk]
  rw [heq, card_pair hne]

lemma cycle_out_edges_eq {M : S} {A : Assign} {m : ℕ} {f : Fin m → V}
    (hC : IsChordlessCycle M A m f) :
    let C := (univ : Finset (Fin m)).image f
    let W := (univ : B) \ C
    ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 3 * m := by
  intro C W
  have hinj := hC.2.1; have hr5 := hC.2.2.1
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hswap : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card =
      ∑ v ∈ C, (nb (remaining M A) v ∩ W).card := by
    trans ∑ w ∈ W, ∑ v ∈ C, if ({w, v} : B) ∈ remaining M A then 1 else 0
    · refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_nb, and_comm]
    · rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_nb, pair_comm, and_comm]
  rw [hswap]
  have hcardC : C.card = m := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have h3 : ∀ v ∈ C, (nb (remaining M A) v ∩ W).card = 3 := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := mem_image.mp hv
    have htot : (nb (remaining M A) (f k)).card = 5 := by
      rw [nb_card hrem2, ← rdeg, hr5 k]
    have hdisj : Disjoint (nb (remaining M A) (f k) ∩ C) (nb (remaining M A) (f k) ∩ W) := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
    have hun : (nb (remaining M A) (f k) ∩ C) ∪ (nb (remaining M A) (f k) ∩ W) =
        nb (remaining M A) (f k) := by
      ext x; simp [W]; tauto
    have hadd := card_union_of_disjoint hdisj
    rw [hun, htot, rem_deg_in_cycle hC k] at hadd
    omega
  rw [sum_congr rfl h3, sum_const, hcardC, smul_eq_mul, mul_comm]

lemma no_cge8 {L M : S} (_hM : QuadCore L M) (_hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (_hc : Proper c) {A : Assign} (_hA : Valid c A)
    (hr5_all : ∀ v, rdeg M A v ≤ 5)
    {m : ℕ} {f : Fin m → V} (hC : IsChordlessCycle M A m f) (hm8 : 8 ≤ m) : False := by
  let C := (univ : Finset (Fin m)).image f
  let W := (univ : B) \ C
  have hsum := cycle_out_edges_eq hC
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hcardC : C.card = m := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
  have hcardW : W.card = 12 - m := by
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h
    omega
  have hle : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 5 * W.card := by
    calc _ ≤ ∑ _w ∈ W, 5 := by
          refine sum_le_sum fun w _ => ?_
          have h1 : (nb (remaining M A) w ∩ C).card ≤ (nb (remaining M A) w).card :=
            card_le_card inter_subset_left
          rw [nb_card hrem2] at h1
          exact h1.trans (hr5_all w)
      _ = 5 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 3 * m at hsum
  omega


lemma exists_chordless_cycle_of_min_deg_ge_two {M : S} {A : Assign}
    (X : B) (hXS : X ⊆ S5 M A) (hXne : X.Nonempty)
    (hdeg : ∀ x ∈ X, 2 ≤ ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ X).card) :
    ∃ (m : ℕ) (f : Fin m → V), IsChordlessCycle M A m f := by
  -- First show a cycle (length >= 3, distinct vertices, consecutive edges in remaining M A) exists in X!
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hdeg_nb : ∀ x ∈ X, 2 ≤ (nb (remaining M A) x ∩ X).card := by
    intro x hx
    have h1 := hdeg x hx
    have heq : (nb (remaining M A) x ∩ X).card = ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ X).card := by
      refine card_bij (fun y _ => ({x, y} : B)) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyR, hyX⟩ := mem_inter.mp hy
        refine mem_filter.mpr ⟨mem_nb.mp hyR, by simp, ?_⟩
        intro z hz; rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl <;> assumption
      · intro y hy z _ heq
        have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1).symm
        have hy_in : y ∈ ({x, z} : B) := heq ▸ (by simp)
        exact (show y = x ∨ y = z by simpa using hy_in).resolve_left hyx
      · intro e he
        obtain ⟨heR, hxe, heX⟩ := mem_filter.mp he
        obtain ⟨y, _, rfl⟩ := ends (hrem2 e heR) hxe
        exact ⟨y, mem_inter.mpr ⟨mem_nb.mpr heR, heX (by simp)⟩, rfl⟩
    omega
  -- A simple path in X is a nodup nonempty list of vertices in X with consecutive edges in remaining M A
  let IsPath (L : List V) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ X) ∧
    ∀ (i : Nat) (hi : i + 1 < L.length), ({L[i], L[i + 1]} : B) ∈ remaining M A
  have hex_path : ∃ L, IsPath L := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨[x], by simp [IsPath, hx]⟩
  -- Every simple path has length <= 12
  have hlen_le : ∀ L, IsPath L → L.length ≤ 12 := by
    intro L hL
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.2.1).symm
      _ ≤ (univ : B).card := card_le_card (subset_univ _)
      _ = 12 := by simp
  -- Pick a path of maximum length
  have hex_max : ∃ L, IsPath L ∧ ∀ L', IsPath L' → L'.length ≤ L.length := by
    let P (n : ℕ) := ∃ L, IsPath L ∧ L.length = n
    obtain ⟨L0, hL0⟩ := hex_path
    have hbd : ∀ n, P n → n ≤ 12 := fun n ⟨L, hL, hn⟩ => hn ▸ hlen_le L hL
    -- Use Nat.find on (12 - n) or Finset.exists_max_image on Fin 13!
    let S_n := (univ : Finset (Fin 13)).filter fun n => P n.val
    have hne : S_n.Nonempty := ⟨⟨L0.length, Nat.lt_succ_of_le (hlen_le L0 hL0)⟩,
      mem_filter.mpr ⟨mem_univ _, L0, hL0, rfl⟩⟩
    obtain ⟨nmax, hnmax, hmax⟩ := exists_max_image S_n Fin.val hne
    obtain ⟨L, hL, hLn⟩ := (mem_filter.mp hnmax).2
    refine ⟨L, hL, fun L' hL' => ?_⟩
    have hm : ⟨L'.length, Nat.lt_succ_of_le (hlen_le L' hL')⟩ ∈ S_n :=
      mem_filter.mpr ⟨mem_univ _, L', hL', rfl⟩
    have hle_m := hmax _ hm
    dsimp only at hle_m
    omega
  obtain ⟨L, hL, hLmax⟩ := hex_max
  -- Every X-neighbor of the head of L must already be in L!
  have hneL : L ≠ [] := hL.1
  let h0 := L.head hneL
  have hh0X : h0 ∈ X := hL.2.2.1 h0 (List.head_mem hneL)
  have hnb_in_L : ∀ y ∈ nb (remaining M A) h0 ∩ X, y ∈ L := by
    intro y hy
    by_contra hyL
    have hyP : IsPath (y :: L) := by
      refine ⟨by simp, List.nodup_cons.mpr ⟨hyL, hL.2.1⟩, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (mem_inter.mp hy).2
        · exact hL.2.2.1 z hz'
      · intro i hi
        cases i with
        | zero =>
          have h0_eq : L[0]'(List.length_pos_iff.mpr hneL) = h0 := by cases L with | nil => contradiction | cons a as => rfl
          simpa [h0_eq, pair_comm] using mem_nb.mp (mem_inter.mp hy).1
        | succ i =>
          exact hL.2.2.2 i (by simpa using hi)
    have := hLmax (y :: L) hyP
    simp at this
  -- Since h0 has >= 2 neighbors in X, at least one neighbor y is at index j >= 2 in L!
  have hex_cycle : ∃ (m : ℕ) (g : Fin m → V), 3 ≤ m ∧ Function.Injective g ∧ (∀ k, g k ∈ X) ∧
      ∀ k : Fin m, ({g k, g ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩} : B) ∈ remaining M A := by
    have h2 := hdeg_nb h0 hh0X
    -- If L.length <= 2, h0 can have at most 1 neighbor in L (since h0 not in nb h0), contradiction!
    have hlen3 : 3 ≤ L.length := by
      by_contra hlt
      have hsub : nb (remaining M A) h0 ∩ X ⊆ L.toFinset.erase h0 := by
        intro y hy
        refine mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (hnb_in_L y hy)⟩
        exact (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1).symm
      have hc := card_le_card hsub
      have h1 : (L.toFinset.erase h0).card + 1 = L.toFinset.card :=
        card_erase_add_one (List.mem_toFinset.mpr (List.head_mem hneL))
      have h2' : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL.2.1
      omega
    -- Pick y ∈ (nb h0 ∩ X) \ {L[1]}!
    have hex_y : ∃ y ∈ nb (remaining M A) h0 ∩ X, y ≠ L[1]'(by omega) := by
      by_contra! hall
      have hsub : nb (remaining M A) h0 ∩ X ⊆ {L[1]'(by omega)} := fun y hy =>
        mem_singleton.mpr (hall y hy)
      have := card_le_card hsub
      simp at this; omega
    obtain ⟨y, hy, hy1⟩ := hex_y
    have hyL : y ∈ L := hnb_in_L y hy
    obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hyL
    have hj0 : j ≠ 0 := by
      intro h; subst h
      have h0_eq : L[0]'(List.length_pos_iff.mpr hneL) = h0 := by cases L with | nil => contradiction | cons a as => rfl
      rw [h0_eq] at hy
      exact (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1) rfl
    have hj1 : j ≠ 1 := fun h => hy1 (by congr 1)
    have hj2 : 2 ≤ j := by omega
    refine ⟨j + 1, fun k => L[k.val]'(by omega), by omega, ?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.ext (List.Nodup.getElem_inj_iff hL.2.1 |>.mp hab)
    · intro k; exact hL.2.2.1 _ (List.getElem_mem _)
    · intro k
      by_cases hkl : k.val < j
      · have hmod : (k.val + 1) % (j + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        exact hL.2.2.2 k.val (by omega)
      · have hkj : k.val = j := by omega
        simp only [hkj, Nat.mod_self]
        have h0_eq : L[0]'(List.length_pos_iff.mpr hneL) = h0 := by cases L with | nil => contradiction | cons a as => rfl
        rw [h0_eq, pair_comm]
        exact mem_nb.mp (mem_inter.mp hy).1
  -- Now pick a cycle of MINIMUM length m! It must be chordless!
  let HasCyc (m : ℕ) := 3 ≤ m ∧ ∃ g : Fin m → V, Function.Injective g ∧ (∀ k, g k ∈ X) ∧
    ∀ k : Fin m, ({g k, g ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩} : B) ∈ remaining M A
  have hex_m : ∃ m, HasCyc m := by
    obtain ⟨m, g, hm, hg1, hg2, hg3⟩ := hex_cycle
    exact ⟨m, hm, g, hg1, hg2, hg3⟩
  let m := Nat.find hex_m
  have hm_spec : HasCyc m := Nat.find_spec hex_m
  have hm_min : ∀ m', m' < m → ¬ HasCyc m' := fun m' hlt => Nat.find_min hex_m hlt
  obtain ⟨hm3, g, hginj, hgX, hgE⟩ := hm_spec
  refine ⟨m, g, hm3, hginj, fun k => (mem_filter.mp (hXS (hgX k))).2, ?_⟩
  intro j k
  constructor
  · intro hjk
    by_contra hnot
    push Not at hnot
    -- Build a strictly shorter cycle using the chord {g j, g k}!
    have hjne : j ≠ k := fun h => by subst h; exact mem_pair_ne (mem_sdiff.mp hjk).1 rfl
    -- Let d = (k - j) mod m; since not adjacent and j ≠ k, 2 ≤ d ≤ m - 2!
    let d := (k.val + m - j.val) % m
    have hd_eq : d = if j.val ≤ k.val then k.val - j.val else k.val + m - j.val := by
      have hj := j.isLt; have hk := k.isLt
      split_ifs with hle
      · change (k.val + m - j.val) % m = _
        have : k.val + m - j.val = (k.val - j.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hmod_step : ∀ x : Fin m, (x.val + 1) % m = if x.val + 1 < m then x.val + 1 else 0 := by
      intro x; have hx := x.isLt
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : x.val + 1 = m := by omega
        rw [this, Nat.mod_self]
    have hnot1 := hnot.1; have hnot2 := hnot.2
    rw [hmod_step j] at hnot1; rw [hmod_step k] at hnot2
    have hd_lo : 2 ≤ d := by
      have hj := j.isLt; have hk := k.isLt
      have hjk_ne : j.val ≠ k.val := fun h => hjne (Fin.ext h)
      split_ifs at hd_eq hnot1 hnot2 <;> omega
    have hd_hi : d ≤ m - 2 := by
      have hj := j.isLt; have hk := k.isLt
      split_ifs at hd_eq hnot1 hnot2 <;> omega
    -- Cycle of length d + 1 < m: g(j), g(j+1), ..., g(j+d) = g(k)!
    have hlt_m : d + 1 < m := by omega
    apply hm_min (d + 1) hlt_m
    refine ⟨by omega, fun t => g ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_⟩
    · intro a b hab
      have heq : (j.val + a.val) % m = (j.val + b.val) % m := congrArg Fin.val (hginj hab)
      have ha := a.isLt; have hb := b.isLt; have hj := j.isLt
      apply Fin.ext
      have hmod_sub : ∀ x : ℕ, x < m → m ≤ j.val + x → (j.val + x) % m = j.val + x - m := by
        intro x hx hge
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      by_cases hja : j.val + a.val < m <;> by_cases hjb : j.val + b.val < m
      · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] at heq; omega
      · rw [Nat.mod_eq_of_lt hja, hmod_sub b.val (by omega) (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt hjb, hmod_sub a.val (by omega) (by omega)] at heq; omega
      · rw [hmod_sub a.val (by omega) (by omega), hmod_sub b.val (by omega) (by omega)] at heq; omega
    · intro t; exact hgX _
    · intro t
      by_cases htd : t.val < d
      · have hmod1 : (t.val + 1) % (d + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1]
        have hstep := hgE ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩
        have heq_idx : ((j.val + t.val) % m + 1) % m = (j.val + (t.val + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa [heq_idx] using hstep
      · have hteq : t.val = d := by omega
        simp only [hteq, Nat.mod_self, add_zero, Nat.mod_eq_of_lt j.isLt]
        have hk_eq : (⟨(j.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k := by
          apply Fin.ext; simp only [d]
          have := j.isLt; have := k.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j.val + (k.val + m - j.val) = k.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        rw [hk_eq, pair_comm]
        exact hjk
  · rintro (h1 | h2)
    · have hk : k = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hk]; exact hgE j
    · have hj : j = ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
      rw [hj, pair_comm]; exact hgE k


theorem canAbsorb_of_no_62_c4_c6_c7 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    (h7 : ∃ c : Paint M 7, Proper c)
    (hno62 : ∀ (c : Paint M 7), Proper c →
      (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) →
      ∀ v, rdeg M A v = 6 → ac A v = 2 → False)
    (hnoC4 : ∀ (c : Paint M 7), Proper c →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      (∀ v, rdeg M A v ≤ 5) → ∀ f : Fin 4 → V, ¬ IsChordlessCycle M A 4 f)
    (hnoC67 : ∀ (c : Paint M 7), Proper c →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) →
      (∀ f : Fin 6 → V, ¬ IsChordlessCycle M A 6 f) ∧
      (∀ f : Fin 7 → V, ¬ IsChordlessCycle M A 7 f)) :
    CanAbsorb M := by
  obtain ⟨c, hc, hbal⟩ := exists_balanced_paint h7
  obtain ⟨A, hA, hmin2⟩ := exists_min_phi2 c
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  have hr5 : ∀ v, rdeg M A v ≤ 5 := fun v => rdeg_le_five hL hM hd hno6 hc hbal (hno62 c hc hbal) hA hmin v
  let N : I → S := fun i => (A.filter fun p => p.2 = i).image Prod.fst
  have hbiU : univ.biUnion N = A.image Prod.fst := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, N, mem_image, mem_filter]
    constructor
    · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩
  have hdeg_eq : ∀ v : V, ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = rdeg M A v := by
    intro v
    rw [hbiU]
    unfold rdeg PairDegree remaining Pairs
    congr 1; ext e; simp [and_assoc, and_left_comm, and_comm]
  refine ⟨7, by omega, c, N, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).1
  · intro i e he f hf hef
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hf
    have hpq : p ≠ q := fun h => hef (congrArg Prod.fst h)
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro T e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).2 T (mem_filter.mp hp).2.symm
  · intro v
    rw [hdeg_eq v]
    have := hr5 v; omega
  · intro X hXS hXne
    by_contra! hdeg
    have hXS5 : X ⊆ S5 M A := by
      intro v hv
      have h1 := (mem_filter.mp (hXS hv)).2
      rw [hdeg_eq v] at h1
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    have hdeg2 : ∀ x ∈ X, 2 ≤ ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ X).card := by
      intro x hx
      have h1 := hdeg x hx
      rw [hbiU] at h1
      exact h1
    obtain ⟨m, f, hC⟩ := exists_chordless_cycle_of_min_deg_ge_two X hXS5 hXne hdeg2
    by_cases hm8 : 8 ≤ m
    · exact no_cge8 hM hd hc hA hr5 hC hm8
    · have hm3 := hC.1
      interval_cases m
      · exact no_c3 hM hd hc hA hmin (hC.2.2.1 0) (hC.2.2.1 1) (hC.2.2.1 2)
          ((hC.2.2.2 0 1).mpr (Or.inl rfl)) ((hC.2.2.2 1 2).mpr (Or.inl rfl))
          ((hC.2.2.2 0 2).mpr (Or.inr rfl))
      · exact hnoC4 c hc A hA hmin2 hr5 f hC
      · exact no_c5 hM hd hc hA hmin hC
      · exact (hnoC67 c hc A hA hmin).1 f hC
      · exact (hnoC67 c hc A hA hmin).2 f hC

end E19H4Absorb7Pd8

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (L M : E19H4Absorb7Pd8.S), QuadFrame L → QuadCore L M →
    (∀ v, E19H4Absorb7Pd8.pd M v ≤ 8) →
    (¬ ∃ c6 : E19H4Absorb7Pd8.Paint M 6, E19H4Absorb7Pd8.Proper c6) →
    ∀ (c : E19H4Absorb7Pd8.Paint M 7), E19H4Absorb7Pd8.Proper c →
    (∀ c' : E19H4Absorb7Pd8.Paint M 7, E19H4Absorb7Pd8.Proper c' →
      E19H4Absorb7Pd8.balScore c ≤ E19H4Absorb7Pd8.balScore c') →
    ∀ (A : E19H4Absorb7Pd8.Assign), E19H4Absorb7Pd8.Valid c A →
    (∀ D, E19H4Absorb7Pd8.Valid c D → E19H4Absorb7Pd8.phi M A ≤ E19H4Absorb7Pd8.phi M D) →
    ∀ v, E19H4Absorb7Pd8.rdeg M A v = 6 → E19H4Absorb7Pd8.ac A v = 2 → False

def H2 : Prop :=
  ∀ (L M : E19H4Absorb7Pd8.S), QuadCore L M → (∀ v, E19H4Absorb7Pd8.pd M v ≤ 8) →
    ∀ (c : E19H4Absorb7Pd8.Paint M 7), E19H4Absorb7Pd8.Proper c →
    ∀ (A : E19H4Absorb7Pd8.Assign), E19H4Absorb7Pd8.Valid c A →
    (∀ D, E19H4Absorb7Pd8.Valid c D → E19H4Absorb7Pd8.phi2 M A ≤ E19H4Absorb7Pd8.phi2 M D) →
    (∀ v, E19H4Absorb7Pd8.rdeg M A v ≤ 5) →
    ∀ f : Fin 4 → E19H4Absorb7Pd8.V, ¬ E19H4Absorb7Pd8.IsChordlessCycle M A 4 f

def H3 : Prop :=
  ∀ (L M : E19H4Absorb7Pd8.S), QuadCore L M → (∀ v, E19H4Absorb7Pd8.pd M v ≤ 8) →
    ∀ (c : E19H4Absorb7Pd8.Paint M 7), E19H4Absorb7Pd8.Proper c →
    ∀ (A : E19H4Absorb7Pd8.Assign), E19H4Absorb7Pd8.Valid c A →
    (∀ D, E19H4Absorb7Pd8.Valid c D → E19H4Absorb7Pd8.phi M A ≤ E19H4Absorb7Pd8.phi M D) →
    (∀ f : Fin 6 → E19H4Absorb7Pd8.V, ¬ E19H4Absorb7Pd8.IsChordlessCycle M A 6 f) ∧
    (∀ f : Fin 7 → E19H4Absorb7Pd8.V, ¬ E19H4Absorb7Pd8.IsChordlessCycle M A 7 f)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 L M hL hM hd hno6 ⟨cL, hcL⟩
  have hpd8 : ∀ v, E19H4Absorb7Pd8.pd M v ≤ 8 := fun v => by
    have h := hd v
    have heq : E19H4Absorb7Pd8.pd M v = pairDegree M v := by
      unfold E19H4Absorb7Pd8.pd E19H4Absorb7Pd8.PairDegree E19H4Absorb7Pd8.Pairs
      congr 1; ext e; simp [Finset.mem_filter, and_assoc]
    omega
  have h7M : ∃ c : E19H4Absorb7Pd8.Paint M 7, E19H4Absorb7Pd8.Proper c := by
    let inc (b : E19H4Absorb7Pd8.Triples M) : large L :=
      ⟨b.1, Finset.mem_filter.mpr ⟨QuadCore.subset hM (Finset.mem_filter.mp b.2).1, (Finset.mem_filter.mp b.2).2⟩⟩
    exact ⟨fun b => cL (inc b), fun a b hab hmeet => hcL (inc a) (inc b)
      (fun he => hab (Subtype.ext (congrArg (fun z : large L => z.val) he))) hmeet⟩
  have hno6M : ¬ ∃ c6 : E19H4Absorb7Pd8.Paint M 6, E19H4Absorb7Pd8.Proper c6 := by
    rintro ⟨c6, hc6⟩
    exact hno6 ⟨c6, hc6⟩
  exact (QuadCore.noAbsorption hM
    (E19H4Absorb7Pd8.canAbsorb_of_no_62_c4_c6_c7 hL hM hpd8 hno6M h7M
      (h1 L M hL hM hpd8 hno6M) (h2 L M hM hpd8) (h3 L M hM hpd8))).elim

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
