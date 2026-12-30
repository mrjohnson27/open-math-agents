import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-! Balanced seven-color absorption with quadratic residual-degree potential. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19H4Absorb7Pd9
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


private def IsChordlessCycle (M : S) (A : Assign) (m : ℕ) (f : Fin m → V) : Prop :=
  3 ≤ m ∧ Function.Injective f ∧
  (∀ k : Fin m, rdeg M A (f k) = 5) ∧
  (∀ j k : Fin m, ({f j, f k} : B) ∈ remaining M A ↔
    (j.val + 1) % m = k.val ∨ (k.val + 1) % m = j.val)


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


lemma no_cge8 {L M : S} (_hM : QuadCore L M)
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



private def cover {M : S} (c : Paint M 7) (i : I) : B :=
  (cblk c i).biUnion Subtype.val

lemma mem_cover_iff {M : S} {c : Paint M 7} {x : V} {i : I} :
    x ∈ cover c i ↔ i ∈ tc c x := by
  simp [cover, cblk, mem_tc, and_comm]

lemma pd_le_nine {L M : S} (hM : QuadCore L M) (v : V) : pd M v ≤ 9 := by
  have h := QuadCore.upper hM v
  have heq : pd M v = pairDegree M v := by
    unfold pd PairDegree Pairs
    congr 1; ext e; simp [Finset.mem_filter, and_assoc]
  omega

lemma rdeg_add_used_le_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + (used c A v).card ≤ 10 := by
  have h1 := residual_split hA v
  have h2 := pd_le_nine hM v
  have h3 := d_bound hM v
  rw [used_card hc hA]
  omega

lemma rdeg_add_used_le_of_pd {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} {d : ℕ} (hpd : pd M v ≤ d) (hd : 8 ≤ d ∧ d ≤ 9) :
    rdeg M A v + (used c A v).card ≤ d + 1 := by
  have h1 := residual_split hA v
  have h3 := d_bound hM v
  rw [used_card hc hA]
  omega

lemma free_card_ge_two_of_rdeg5 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hv : rdeg M A v = 5) :
    2 ≤ ((univ : Finset I) \ used c A v).card := by
  have hle := rdeg_add_used_le_ten hM hc hA v
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

lemma free_card_ge_three_of_rdeg5_pd8 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hv : rdeg M A v = 5) (hd : pd M v ≤ 8) :
    3 ≤ ((univ : Finset I) \ used c A v).card := by
  have hle := rdeg_add_used_le_of_pd hM hc hA hd ⟨le_rfl, by omega⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

lemma k7_color_adj_of_no6 {M : S} {c : Paint M 7} (hc : Proper c)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) (i j : I) (hij : i ≠ j) :
    (cover c i ∩ cover c j).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hdisj : Disjoint (cover c i) (cover c j) := disjoint_iff_inter_eq_empty.mpr h
  let c' : Paint M 7 := fun T => if c T = j then i else c T
  have hc' : Proper c' := by
    intro A B hAB hmeet hEq
    dsimp only [c'] at hEq
    split_ifs at hEq with hA hB hB
    · exact hc A B hAB hmeet (hA.trans hB.symm)
    · obtain ⟨v, hv⟩ := hmeet
      exact disjoint_left.mp hdisj
        (mem_cover_iff.mpr (mem_tc.mpr ⟨B, (mem_inter.mp hv).2, hEq.symm⟩))
        (mem_cover_iff.mpr (mem_tc.mpr ⟨A, (mem_inter.mp hv).1, hA⟩))
    · obtain ⟨v, hv⟩ := hmeet
      exact disjoint_left.mp hdisj
        (mem_cover_iff.mpr (mem_tc.mpr ⟨A, (mem_inter.mp hv).1, hEq⟩))
        (mem_cover_iff.mpr (mem_tc.mpr ⟨B, (mem_inter.mp hv).2, hB⟩))
    · exact hc A B hAB hmeet hEq
  have hzero : csz c' j = 0 := by
    rw [csz, cblk, card_eq_zero, filter_eq_empty_iff]
    intro T _ hT
    dsimp only [c'] at hT
    split_ifs at hT with hTj
    · exact hij hT
    · exact hTj hT
  have hpos := csz_pos_of_no6 hc' hno6 j
  omega

theorem false_of_rdeg_and_cycles {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (h9 : ∃ x : V, pd M x = 9) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    (h7 : ∃ c : Paint M 7, Proper c)
    (hnoGe6 : ∀ (c : Paint M 7), Proper c →
      (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
      (∀ i : I, 1 ≤ csz c i) →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      ∀ x : V, 6 ≤ rdeg M A x → False)
    (hnoC3 : ∀ (c : Paint M 7), Proper c →
      (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
      (∀ i : I, 1 ≤ csz c i) →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      (∀ v, rdeg M A v ≤ 5) → ∀ f : Fin 3 → V, ¬ IsChordlessCycle M A 3 f)
    (hnoC4 : ∀ (c : Paint M 7), Proper c →
      (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
      (∀ i : I, 1 ≤ csz c i) →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      (∀ v, rdeg M A v ≤ 5) → ∀ f : Fin 4 → V, ¬ IsChordlessCycle M A 4 f)
    (hnoC567 : ∀ (c : Paint M 7), Proper c →
      (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
      (∀ i : I, 1 ≤ csz c i) →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      (∀ v, rdeg M A v ≤ 5) →
      (∀ f : Fin 5 → V, ¬ IsChordlessCycle M A 5 f) ∧
      (∀ f : Fin 6 → V, ¬ IsChordlessCycle M A 6 f) ∧
      (∀ f : Fin 7 → V, ¬ IsChordlessCycle M A 7 f)) :
    False := by
  let _ := hL; let _ := h9
  obtain ⟨c, hc, hbal⟩ := exists_balanced_paint h7
  have hpos : ∀ i : I, 1 ≤ csz c i := csz_pos_of_no6 hc hno6
  obtain ⟨A, hA, hmin2⟩ := exists_min_phi2 c
  have hr5 : ∀ v, rdeg M A v ≤ 5 := by
    intro v
    by_contra! hgt
    exact hnoGe6 c hc hbal hpos A hA hmin2 v hgt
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
  apply QuadCore.noAbsorption hM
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
    · exact no_cge8 hM hc hA hr5 hC hm8
    · have hm3 := hC.1
      interval_cases m
      · exact hnoC3 c hc hbal hpos A hA hmin2 hr5 f hC
      · exact hnoC4 c hc hbal hpos A hA hmin2 hr5 f hC
      · exact (hnoC567 c hc hbal hpos A hA hmin2 hr5).1 f hC
      · exact (hnoC567 c hc hbal hpos A hA hmin2 hr5).2.1 f hC
      · exact (hnoC567 c hc hbal hpos A hA hmin2 hr5).2.2 f hC

end E19H4Absorb7Pd9

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ (L M : E19H4Absorb7Pd9.S), QuadFrame L → QuadCore L M →
    (∃ x : E19H4Absorb7Pd9.V, E19H4Absorb7Pd9.pd M x = 9) →
    (¬ ∃ c6 : E19H4Absorb7Pd9.Paint M 6, E19H4Absorb7Pd9.Proper c6) →
    ∀ (c : E19H4Absorb7Pd9.Paint M 7), E19H4Absorb7Pd9.Proper c →
    (∀ c' : E19H4Absorb7Pd9.Paint M 7, E19H4Absorb7Pd9.Proper c' →
      E19H4Absorb7Pd9.balScore c ≤ E19H4Absorb7Pd9.balScore c') →
    (∀ i : E19H4Absorb7Pd9.I, 1 ≤ E19H4Absorb7Pd9.csz c i) →
    ∀ (A : E19H4Absorb7Pd9.Assign), E19H4Absorb7Pd9.Valid c A →
    (∀ D, E19H4Absorb7Pd9.Valid c D → E19H4Absorb7Pd9.phi2 M A ≤ E19H4Absorb7Pd9.phi2 M D) →
    ∀ x : E19H4Absorb7Pd9.V, 6 ≤ E19H4Absorb7Pd9.rdeg M A x → False

def H2 : Prop :=
  ∀ (L M : E19H4Absorb7Pd9.S), QuadFrame L → QuadCore L M →
    (∃ x : E19H4Absorb7Pd9.V, E19H4Absorb7Pd9.pd M x = 9) →
    (¬ ∃ c6 : E19H4Absorb7Pd9.Paint M 6, E19H4Absorb7Pd9.Proper c6) →
    ∀ (c : E19H4Absorb7Pd9.Paint M 7), E19H4Absorb7Pd9.Proper c →
    (∀ c' : E19H4Absorb7Pd9.Paint M 7, E19H4Absorb7Pd9.Proper c' →
      E19H4Absorb7Pd9.balScore c ≤ E19H4Absorb7Pd9.balScore c') →
    (∀ i : E19H4Absorb7Pd9.I, 1 ≤ E19H4Absorb7Pd9.csz c i) →
    ∀ (A : E19H4Absorb7Pd9.Assign), E19H4Absorb7Pd9.Valid c A →
    (∀ D, E19H4Absorb7Pd9.Valid c D → E19H4Absorb7Pd9.phi2 M A ≤ E19H4Absorb7Pd9.phi2 M D) →
    (∀ v, E19H4Absorb7Pd9.rdeg M A v ≤ 5) →
    ∀ f : Fin 3 → E19H4Absorb7Pd9.V, ¬ E19H4Absorb7Pd9.IsChordlessCycle M A 3 f

def H3 : Prop :=
  ∀ (L M : E19H4Absorb7Pd9.S), QuadFrame L → QuadCore L M →
    (∃ x : E19H4Absorb7Pd9.V, E19H4Absorb7Pd9.pd M x = 9) →
    (¬ ∃ c6 : E19H4Absorb7Pd9.Paint M 6, E19H4Absorb7Pd9.Proper c6) →
    ∀ (c : E19H4Absorb7Pd9.Paint M 7), E19H4Absorb7Pd9.Proper c →
    (∀ c' : E19H4Absorb7Pd9.Paint M 7, E19H4Absorb7Pd9.Proper c' →
      E19H4Absorb7Pd9.balScore c ≤ E19H4Absorb7Pd9.balScore c') →
    (∀ i : E19H4Absorb7Pd9.I, 1 ≤ E19H4Absorb7Pd9.csz c i) →
    ∀ (A : E19H4Absorb7Pd9.Assign), E19H4Absorb7Pd9.Valid c A →
    (∀ D, E19H4Absorb7Pd9.Valid c D → E19H4Absorb7Pd9.phi2 M A ≤ E19H4Absorb7Pd9.phi2 M D) →
    (∀ v, E19H4Absorb7Pd9.rdeg M A v ≤ 5) →
    ∀ f : Fin 4 → E19H4Absorb7Pd9.V, ¬ E19H4Absorb7Pd9.IsChordlessCycle M A 4 f

def H4 : Prop :=
  ∀ (L M : E19H4Absorb7Pd9.S), QuadFrame L → QuadCore L M →
    (∃ x : E19H4Absorb7Pd9.V, E19H4Absorb7Pd9.pd M x = 9) →
    (¬ ∃ c6 : E19H4Absorb7Pd9.Paint M 6, E19H4Absorb7Pd9.Proper c6) →
    ∀ (c : E19H4Absorb7Pd9.Paint M 7), E19H4Absorb7Pd9.Proper c →
    (∀ c' : E19H4Absorb7Pd9.Paint M 7, E19H4Absorb7Pd9.Proper c' →
      E19H4Absorb7Pd9.balScore c ≤ E19H4Absorb7Pd9.balScore c') →
    (∀ i : E19H4Absorb7Pd9.I, 1 ≤ E19H4Absorb7Pd9.csz c i) →
    ∀ (A : E19H4Absorb7Pd9.Assign), E19H4Absorb7Pd9.Valid c A →
    (∀ D, E19H4Absorb7Pd9.Valid c D → E19H4Absorb7Pd9.phi2 M A ≤ E19H4Absorb7Pd9.phi2 M D) →
    (∀ v, E19H4Absorb7Pd9.rdeg M A v ≤ 5) →
    (∀ f : Fin 5 → E19H4Absorb7Pd9.V, ¬ E19H4Absorb7Pd9.IsChordlessCycle M A 5 f) ∧
    (∀ f : Fin 6 → E19H4Absorb7Pd9.V, ¬ E19H4Absorb7Pd9.IsChordlessCycle M A 6 f) ∧
    (∀ f : Fin 7 → E19H4Absorb7Pd9.V, ¬ E19H4Absorb7Pd9.IsChordlessCycle M A 7 f)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 L M hL hM ⟨x, hx⟩ hno6 ⟨cL, hcL⟩
  have h9 : ∃ v : E19H4Absorb7Pd9.V, E19H4Absorb7Pd9.pd M v = 9 := by
    refine ⟨x, ?_⟩
    have heq : E19H4Absorb7Pd9.pd M x = pairDegree M x := by
      unfold E19H4Absorb7Pd9.pd E19H4Absorb7Pd9.PairDegree E19H4Absorb7Pd9.Pairs
      congr 1; ext e; simp [Finset.mem_filter, and_assoc]
    omega
  have h7M : ∃ c : E19H4Absorb7Pd9.Paint M 7, E19H4Absorb7Pd9.Proper c := by
    let inc (b : E19H4Absorb7Pd9.Triples M) : large L :=
      ⟨b.1, Finset.mem_filter.mpr ⟨QuadCore.subset hM (Finset.mem_filter.mp b.2).1, (Finset.mem_filter.mp b.2).2⟩⟩
    exact ⟨fun b => cL (inc b), fun a b hab hmeet => hcL (inc a) (inc b)
      (fun he => hab (Subtype.ext (congrArg (fun z : large L => z.val) he))) hmeet⟩
  have hno6M : ¬ ∃ c6 : E19H4Absorb7Pd9.Paint M 6, E19H4Absorb7Pd9.Proper c6 := by
    rintro ⟨c6, hc6⟩
    exact hno6 ⟨c6, hc6⟩
  exact (E19H4Absorb7Pd9.false_of_rdeg_and_cycles hL hM h9 hno6M h7M
    (h1 L M hL hM h9 hno6M) (h2 L M hL hM h9 hno6M) (h3 L M hL hM h9 hno6M)
    (h4 L M hL hM h9 hno6M)).elim

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
