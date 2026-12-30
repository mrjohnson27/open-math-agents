import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-! Six-color absorption with balanced coloring and quadratic residual potential for max pair degree at most eight. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19H4H1Color6
open Finset E19QuadTight
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 6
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

private def Valid {M : S} (c : Paint M 6) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 6) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 6) (A : Assign) (x : V) := tc c x ∪ pc A x
private def remaining (M : S) (A : Assign) : S := Pairs M \ A.image Prod.fst
private def rdeg (M : S) (A : Assign) (x : V) : ℕ := PairDegree (remaining M A) x
private def phi (M : S) (A : Assign) : ℕ := ∑ v : V, rdeg M A v * rdeg M A v
private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private def cblk {M : S} (c : Paint M 6) (i : I) := (Triples M).attach.filter fun T => c T = i
private def csz {M : S} (c : Paint M 6) (i : I) : ℕ := (cblk c i).card
private def balScore {M : S} (c : Paint M 6) : ℕ := ∑ i : I, csz c i * csz c i

private lemma mem_tc {M : S} {c : Paint M 6} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma tc_card {M : S} {c : Paint M 6} (hc : Proper c) (x : V) :
    (tc c x).card = td M x := by
  rw [tc, card_image_of_injOn, ti_card]
  intro a ha b hb he
  by_contra hn
  exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he

private lemma used_card {M : S} {c : Paint M 6} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht := tc_card hc x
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

private lemma valid_sub {M : S} {c : Paint M 6} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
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

private lemma used_sub {M : S} {c : Paint M 6} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) : p.2 ∉ used c (A.erase p) x := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨T, hxT, hTp⟩ := mem_tc.mp h
    exact disjoint_left.mp ((hA.1 p hp).2 T hTp) hxT hx
  · obtain ⟨q, hq, hxq, hqp⟩ := mem_pc.mp h
    obtain ⟨hne, hqA⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hqA p hp hne).2 hqp) hxq hx

private lemma fresh_erase {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro h
  obtain ⟨q, hq, hqp⟩ := mem_image.mp h
  obtain ⟨hne, hqA⟩ := mem_erase.mp hq
  exact (hA.2 q hqA p hp hne).1 hqp

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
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

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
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

private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x, y} : B) = {y, x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x, y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x, y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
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

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h; have := (mem_filter.mp (mem_nb.mp h)).2; simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x, y} : B) ∈ Pairs M) : x ≠ y := by
  intro he; subst y; exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma d_bound {L M : S} (hC : QuadCore L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma d_bound_quad {L M : S} (hC : QuadCore L M) (x : V) :
    pd M x + 2 * td M x + (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have hq : (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ quadDegree L x :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma residual_split {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A) (x : V) :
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

private lemma rdeg_add_used_le_nine {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) (x : V) :
    rdeg M A x + (used c A x).card ≤ 9 := by
  have hsp := residual_split hA x
  have hdx := hd x
  have hbx := d_bound hM x
  rw [used_card hc hA]
  omega

private lemma large_count {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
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

private lemma large_quad_budget {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    2 * (Triples M).card + 3 * (M.filter fun b => b.card = 4).card ≤ 30 := by
  have hb := QuadFrame.budget hL
  have hb' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert hb using 2
  have h1 : (Triples M).card ≤ (large L).card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have h2 : (M.filter fun b => b.card = 4).card ≤ (L.filter fun b => b.card = 4).card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  omega

private lemma lin_disj_pair_triple {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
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

-- ============================================================
-- Section 1: Balanced 6-coloring
-- ============================================================

private lemma exists_balanced_paint {M : S} (h6 : ∃ c : Paint M 6, Proper c) :
    ∃ c : Paint M 6, Proper c ∧ ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c' := by
  classical
  let G := (univ : Finset (Paint M 6)).filter Proper
  have hne : G.Nonempty := by
    obtain ⟨c, hc⟩ := h6
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  obtain ⟨c, hcG, hmin⟩ := exists_min_image G balScore hne
  exact ⟨c, (mem_filter.mp hcG).2, fun c' hc' => hmin c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)⟩

private lemma balScore_recolor {M : S} (c : Paint M 6) (T : ↑(Triples M)) (j : I)
    (hji : j ≠ c T) :
    let c' : Paint M 6 := Function.update c T j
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

private lemma rebalance_one {M : S} {c : Paint M 6} (hc : Proper c)
    (hmin : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {j : I} (hgap : csz c j + 2 ≤ csz c (c T)) :
    ∃ U ∈ cblk c j, (T.1 ∩ U.1).Nonempty := by
  by_contra! hdisj
  have hji : j ≠ c T := by intro h; rw [h] at hgap; omega
  let c' : Paint M 6 := Function.update c T j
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

private lemma csz_le_one_of_zero {M : S} {c : Paint M 6} (hc : Proper c)
    (hmin : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {i₀ : I} (h0 : csz c i₀ = 0) (j : I) : csz c j ≤ 1 := by
  by_contra! hge2
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (cblk c j).card by change 0 < csz c j; omega)
  have hcT : c T = j := (mem_filter.mp hT).2
  obtain ⟨U, hU, _⟩ := rebalance_one hc hmin (T := T) (j := i₀) (by rw [hcT, h0]; omega)
  have hpos : 0 < csz c i₀ := card_pos.mpr ⟨U, hU⟩
  omega

private lemma pigeonhole_triple_not_size3 {M : S} {c : Paint M 6} (hc : Proper c)
    (hmin : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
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

private lemma exists_min_phi {M : S} (c : Paint M 6) :
    ∃ A : Assign, Valid c A ∧ ∀ D : Assign, Valid c D → phi M A ≤ phi M D := by
  classical
  have hex : ∃ n : ℕ, ∃ A : Assign, Valid c A ∧ phi M A = n :=
    ⟨phi M ∅, ∅, ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨A, hA, hm⟩ := Nat.find_spec hex
  refine ⟨A, hA, fun D hD => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨D, hD, rfl⟩

private lemma rdeg_ins_of_valid {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (hfresh : e ∉ A.image Prod.fst)
    (hins : Valid c (insert (e, i) A)) (v : V) :
    rdeg M (insert (e, i) A) v + (if v ∈ e then 1 else 0) = rdeg M A v := by
  have hp : (e, i) ∉ A := fun h => hfresh (mem_image.mpr ⟨(e, i), h, rfl⟩)
  have h1 := residual_split hins v
  have h2 := residual_split hA v
  have h3 := insert_card_inc hp v
  dsimp only at h3
  omega

private lemma no_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    used c A x ∪ used c A y = univ := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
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

private lemma no_add_gt {M : S} {c : Paint M 6} {A : Assign} (_hc : Proper c) (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    6 ≤ (used c A x).card + (used c A y).card := by
  have hun := no_add hA hmin he
  have hle := card_union_le (used c A x) (used c A y)
  rw [hun, card_univ, Fintype.card_fin] at hle
  exact hle

private lemma swap_valid {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ Pairs M) (hfresh : ({x, y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x, y} : B), i) (A.erase (({y, z} : B), i))) := by
  have hR : Valid c (A.erase (({y, z} : B), i)) := valid_sub hA (erase_subset _ _)
  refine valid_ins hR he (fun h => hfresh (image_subset_image (erase_subset _ _) h)) ?_
  intro v hv
  rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
  · exact fun h => hix (used_sub (erase_subset _ _) v h)
  · exact erase_free hA hp (by simp)

private lemma swap_rdeg {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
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

private lemma phi_swap_eq {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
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

private lemma swap_rdeg_ge {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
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

private lemma recolor_and_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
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

private lemma recolor_used_univ {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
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
-- Section 3: Unconditional no_tight_six_edge for pd ≤ 8
-- ============================================================

set_option maxHeartbeats 1200000 in
private lemma no_tight_six_edge {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 y0 : V} (he0 : ({x0, y0} : B) ∈ remaining M A)
    (hx6 : 6 ≤ rdeg M A x0) (hy6 : 6 ≤ rdeg M A y0) : False := by
  have hstep_tight {D : Assign} (hD : Valid c D) (hDphi : phi M D = phi M A)
      {u v : V} (huvE : ({u, v} : B) ∈ remaining M D)
      (hru : rdeg M D u = 6) (hrv : rdeg M D v = 6)
      (Pa Pb : Finset I) (hPa : used c D v = Pa) (hPb : used c D u = Pb)
      (hdisj : Disjoint Pa Pb) (hPbc : Pb.card = 3) :
      ∃ w i, (({v, w} : B), i) ∈ D ∧ i ∈ Pa ∧ i ∉ Pb ∧ w ≠ u ∧ w ≠ v ∧
        rdeg M D w = 5 ∧ used c D w = insert i Pb ∧
        let D' := insert (({u, v} : B), i) (D.erase (({v, w} : B), i))
        Valid c D' ∧ phi M D' = phi M A ∧
        ({v, w} : B) ∈ remaining M D' ∧
        rdeg M D' u = 5 ∧ rdeg M D' v = 6 ∧ rdeg M D' w = 6 ∧
        used c D' v = Pa ∧ used c D' w = Pb ∧ used c D' u = insert i Pb ∧
        (∀ z, z ≠ u → z ≠ w → rdeg M D' z = rdeg M D z) ∧
        (∀ z, z ≠ u → z ≠ w → used c D' z = used c D z) := by
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hDphi.symm ▸ hmin E hE
    have hav_pos : 0 < ac D v := by
      have hsp := residual_split hD v
      have hbv := d_bound hM v
      have huv3 : (used c D v).card = 3 := by
        have h9 := rdeg_add_used_le_nine hM hd hc hD v
        have h6 := no_add_gt hc hD hminD huvE
        rw [hPb, hPbc] at h6; omega
      rw [used_card hc hD] at huv3
      omega
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai D v).card from hav_pos)
    obtain ⟨hpD, hvp⟩ := mem_filter.mp hp
    obtain ⟨w, hwv, hpe⟩ := ends (pair2 (hD.1 p hpD).1) hvp
    have hvwD : (({v, w} : B), p.2) ∈ D := by simpa [← hpe] using hpD
    have hiPa : p.2 ∈ Pa := hPa ▸ mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
    have hiPb : p.2 ∉ Pb := disjoint_left.mp hdisj hiPa
    have hwu : w ≠ u := fun h => by
      subst h; exact (mem_sdiff.mp huvE).2 (mem_image.mpr ⟨_, hvwD, pair_comm _ _⟩)
    have hPbw : Pb ⊆ used c D w := by
      intro j hj
      have hun := recolor_used_univ hD hminD huvE hvwD (hPb.symm ▸ hiPb)
      have hm : j ∈ used c D v ∪ used c D w := by rw [hun]; exact mem_univ j
      exact (mem_union.mp hm).resolve_left (hPa.symm ▸ disjoint_right.mp hdisj hj)
    have hiw : p.2 ∈ used c D w := mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
    have hsubw : insert p.2 Pb ⊆ used c D w := insert_subset_iff.mpr ⟨hiw, hPbw⟩
    have h4w : 4 ≤ (used c D w).card := by
      have h := card_le_card hsubw; rw [card_insert_of_notMem hiPb, hPbc] at h; exact h
    obtain ⟨_, hrw_ge⟩ := swap_rdeg_ge hD hminD huvE hvwD (hPb.symm ▸ hiPb)
    have h9w := rdeg_add_used_le_nine hM hd hc hD w
    have hrw5 : rdeg M D w = 5 := by omega
    have huw4 : (used c D w).card = 4 := by omega
    have husedw : used c D w = insert p.2 Pb :=
      (eq_of_subset_of_card_le hsubw (by rw [card_insert_of_notMem hiPb, hPbc, huw4])).symm
    have huv : u ≠ v := mem_pair_ne (mem_sdiff.mp huvE).1
    let D' := insert (({u, v} : B), p.2) (D.erase (({v, w} : B), p.2))
    obtain ⟨hD', hD'u, hD'w, hD'r⟩ := swap_rdeg hD huv hwu.symm hwv.symm hvwD (hPb.symm ▸ hiPb) huvE
    change Valid c D' at hD'
    change rdeg M D' u + 1 = rdeg M D u at hD'u
    change rdeg M D' w = rdeg M D w + 1 at hD'w
    change ∀ z, z ≠ u → z ≠ w → rdeg M D' z = rdeg M D z at hD'r
    have hD'phi : phi M D' = phi M A := by
      have h := phi_swap_eq hwu.symm hD'r
      have h5 : rdeg M D' u = 5 := by omega
      have h6 : rdeg M D' w = 6 := by omega
      rw [hru, hrw5, h5, h6] at h
      omega
    have hrem_vw : ({v, w} : B) ∈ remaining M D' := by
      refine mem_sdiff.mpr ⟨(hD.1 _ hvwD).1, fun h => ?_⟩
      obtain ⟨q, hq, hqe⟩ := mem_image.mp h
      rcases mem_insert.mp hq with rfl | hq
      · change ({u, v} : B) = {v, w} at hqe
        have hwm : w ∈ ({u, v} : B) := hqe ▸ (by simp : w ∈ ({v, w} : B))
        exact (show w = u ∨ w = v by simpa using hwm).elim hwu hwv
      · exact fresh_erase hD hvwD (mem_image.mpr ⟨q, hq, hqe⟩)
    have hused_other : ∀ z, z ≠ u → z ≠ w → used c D' z = used c D z := by
      intro z hzu hzw
      ext j; simp only [used, mem_union, mem_pc]
      constructor
      · rintro (ht | ⟨q, hq, hzq, hqj⟩)
        · exact Or.inl ht
        · rcases mem_insert.mp hq with rfl | hq
          · have hzv : z = v := (show z = u ∨ z = v by simpa using hzq).resolve_left hzu
            subst z; exact Or.inr ⟨_, hvwD, by simp, hqj⟩
          · exact Or.inr ⟨q, erase_subset _ _ hq, hzq, hqj⟩
      · rintro (ht | ⟨q, hq, hzq, hqj⟩)
        · exact Or.inl ht
        · by_cases hqeq : q = (({v, w} : B), p.2)
          · subst q
            have hzv : z = v := (show z = v ∨ z = w by simpa using hzq).resolve_right hzw
            subst z; exact Or.inr ⟨_, mem_insert_self _ _, by simp, hqj⟩
          · exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hqeq, hq⟩), hzq, hqj⟩
    have hused_v' : used c D' v = Pa := (hused_other v huv.symm hwv.symm).trans hPa
    have hused_u' : used c D' u = insert p.2 Pb := by
      ext j; simp only [used, mem_union, mem_pc, mem_insert]
      constructor
      · rintro (ht | ⟨q, hq, huq, hqj⟩)
        · exact Or.inr (hPb ▸ mem_union_left _ ht)
        · rcases mem_insert.mp hq with rfl | hq
          · exact Or.inl hqj.symm
          · exact Or.inr (hPb ▸ mem_union_right _ (mem_pc.mpr ⟨q, erase_subset _ _ hq, huq, hqj⟩))
      · rintro (rfl | hj)
        · exact Or.inr ⟨_, mem_insert_self _ _, by simp, rfl⟩
        · rw [← hPb] at hj
          rcases mem_union.mp hj with ht | hp'
          · exact Or.inl ht
          · obtain ⟨q, hq, huq, hqj⟩ := mem_pc.mp hp'
            have hqne : q ≠ (({v, w} : B), p.2) := fun eq => by
              subst eq; exact (show u = v ∨ u = w by simpa using huq).elim huv hwu.symm
            exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hqne, hq⟩), huq, hqj⟩
    have hused_w' : used c D' w = Pb := by
      have hsub : used c D' w ⊆ Pb := by
        intro j hj
        have hjw : j ∈ used c D w := by
          rcases mem_union.mp hj with ht | hp'
          · exact mem_union_left _ ht
          · obtain ⟨q, hq, hwq, hqj⟩ := mem_pc.mp hp'
            rcases mem_insert.mp hq with rfl | hq
            · exact ((show w = u ∨ w = v by simpa using hwq).elim hwu hwv).elim
            · exact mem_union_right _ (mem_pc.mpr ⟨q, erase_subset _ _ hq, hwq, hqj⟩)
        rw [husedw, mem_insert] at hjw
        rcases hjw with rfl | hjPb
        · exfalso
          rcases mem_union.mp hj with ht | hp'
          · exact erase_free hD hvwD (by simp) (mem_union_left _ ht)
          · obtain ⟨q, hq, hwq, hqj⟩ := mem_pc.mp hp'
            rcases mem_insert.mp hq with rfl | hq
            · exact ((show w = u ∨ w = v by simpa using hwq).elim hwu hwv).elim
            · exact erase_free hD hvwD (by simp) (mem_union_right _ (mem_pc.mpr ⟨q, hq, hwq, hqj⟩))
        · exact hjPb
      have hD'acw : ac D' w + 1 = ac D w := by
        have h1 := residual_split hD' w; have h2 := residual_split hD w; omega
      have hD'uw3 : (used c D' w).card = 3 := by
        rw [used_card hc hD']; rw [used_card hc hD] at huw4; omega
      exact eq_of_subset_of_card_le hsub (by rw [hPbc, hD'uw3])
    exact ⟨w, p.2, hvwD, hiPa, hiPb, hwu, hwv, hrw5, husedw, hD', hD'phi, hrem_vw,
      by change rdeg M D' u = 5; omega, (hD'r v huv.symm hwv.symm).trans hrv,
      by change rdeg M D' w = 6; omega,
      hused_v', hused_w', hused_u', hD'r, hused_other⟩
  -- Initial setup at (x0, y0)
  have h9x := rdeg_add_used_le_nine hM hd hc hA x0
  have h9y := rdeg_add_used_le_nine hM hd hc hA y0
  have h6xy := no_add_gt hc hA hmin he0
  have hrx0 : rdeg M A x0 = 6 := by omega
  have hry0 : rdeg M A y0 = 6 := by omega
  let P0 := used c A x0
  let P1 := used c A y0
  have hP0c : P0.card = 3 := by change (used c A x0).card = 3; omega
  have hP1c : P1.card = 3 := by change (used c A y0).card = 3; omega
  have hdisj01 : Disjoint P0 P1 := by
    have hci := card_union_add_card_inter P0 P1
    rw [no_add hA hmin he0, card_univ, Fintype.card_fin] at hci
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hxy0 : x0 ≠ y0 := mem_pair_ne (mem_sdiff.mp he0).1
  -- Inductive path invariant: grow visited set S of size k + 2!
  let Inv (k : ℕ) : Prop :=
    ∃ (D : Assign) (u v : V) (S : B) (Pa Pb : Finset I),
      Valid c D ∧ phi M D = phi M A ∧
      ({u, v} : B) ∈ remaining M D ∧
      rdeg M D u = 6 ∧ rdeg M D v = 6 ∧
      used c D v = Pa ∧ used c D u = Pb ∧
      Disjoint Pa Pb ∧ Pa.card = 3 ∧ Pb.card = 3 ∧
      S.card = k + 2 ∧ u ∈ S ∧ v ∈ S ∧
      ∀ s ∈ S, s ≠ u → s ≠ v →
        ∃ j z, z ∈ S ∧ z ≠ v ∧ (({s, z} : B), j) ∈ D ∧
          ((j ∈ Pa ∧ used c D s = insert j Pb) ∨ (j ∈ Pb ∧ used c D s = insert j Pa))
  have hbase : Inv 0 := by
    refine ⟨A, x0, y0, {x0, y0}, P1, P0, hA, rfl, he0, hrx0, hry0, rfl, rfl,
      hdisj01.symm, hP1c, hP0c, card_pair hxy0, by simp, by simp, ?_⟩
    intro s hs hsu hsv
    exact ((show s = x0 ∨ s = y0 by simpa using hs).elim hsu hsv).elim
  have hnext (k : ℕ) (hk : Inv k) : Inv (k + 1) := by
    obtain ⟨D, u, v, S, Pa, Pb, hD, hDphi, huvE, hru, hrv, hPa, hPb, hdisj, hPac, hPbc,
      hSc, huS, hvS, hInv⟩ := hk
    obtain ⟨w, i, hvwD, hiPa, hiPb, hwu, hwv, hrw5, husedw,
      hD', hD'phi, hrem_vw, hD'u, hD'v, hD'w, hD'uv, hD'uw, hD'uu, hD'r, hD'uoth⟩ :=
      hstep_tight hD hDphi huvE hru hrv Pa Pb hPa hPb hdisj hPbc
    have hwS : w ∉ S := by
      intro hmem
      obtain ⟨j, z, _, hzv, hwzD, hcase⟩ := hInv w hmem hwu hwv
      rcases hcase with ⟨hjPa, hws⟩ | ⟨hjPb, hws⟩
      · have heq : insert i Pb = insert j Pb := husedw.symm.trans hws
        have hij : i = j := by
          have him : i ∈ insert j Pb := heq ▸ mem_insert_self i Pb
          exact (mem_insert.mp him).resolve_right hiPb
        subst hij
        have hpeq : (({v, w} : B), i) = (({w, z} : B), i) := by
          by_contra hne
          exact disjoint_left.mp ((hD.2 _ hvwD _ hwzD hne).2 rfl)
            (show w ∈ ({v, w} : B) by simp) (show w ∈ ({w, z} : B) by simp)
        have hfeq : ({v, w} : B) = {w, z} := congrArg Prod.fst hpeq
        have hzm : z ∈ ({v, w} : B) := hfeq ▸ (by simp : z ∈ ({w, z} : B))
        have hzw : z ≠ w := (mem_pair_ne (hD.1 _ hwzD).1).symm
        exact hzv ((show z = v ∨ z = w by simpa using hzm).resolve_right hzw)
      · have h1 : (used c D w ∩ Pb).card = 3 := by
          rw [husedw, show insert i Pb ∩ Pb = Pb from inter_eq_right.mpr (subset_insert i Pb), hPbc]
        have h2 : (used c D w ∩ Pb).card = 1 := by
          have heq : insert j Pa ∩ Pb = {j} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | hxPa, hxPb⟩
              · rfl
              · exact (disjoint_left.mp hdisj hxPa hxPb).elim
            · rintro rfl; exact ⟨Or.inl rfl, hjPb⟩
          rw [hws, heq, card_singleton]
        omega
    let D' := insert (({u, v} : B), i) (D.erase (({v, w} : B), i))
    refine ⟨D', v, w, insert w S, Pb, Pa, hD', hD'phi, hrem_vw, hD'v, hD'w,
      hD'uw, hD'uv, hdisj.symm, hPbc, hPac,
      by rw [card_insert_of_notMem hwS, hSc], mem_insert_of_mem hvS, mem_insert_self w S, ?_⟩
    intro s hs hsv hsw
    have hsS : s ∈ S := (mem_insert.mp hs).resolve_left hsw
    by_cases hsu : s = u
    · subst hsu
      exact ⟨i, v, mem_insert_of_mem hvS, hwv.symm, mem_insert_self _ _, Or.inr ⟨hiPa, hD'uu⟩⟩
    · obtain ⟨j, z, hzS, _, hszD, hcase⟩ := hInv s hsS hsu hsv
      have hzw : z ≠ w := fun e => hwS (e ▸ hzS)
      have hne_vw : (({s, z} : B), j) ≠ (({v, w} : B), i) := fun e => by
        have hfeq : ({s, z} : B) = {v, w} := congrArg Prod.fst e
        have hwm : w ∈ ({s, z} : B) := hfeq.symm ▸ (by simp : w ∈ ({v, w} : B))
        exact (show w = s ∨ w = z by simpa using hwm).elim hsw.symm hzw.symm
      have hszD' : (({s, z} : B), j) ∈ D' :=
        mem_insert_of_mem (mem_erase.mpr ⟨hne_vw, hszD⟩)
      have hus : used c D' s = used c D s := hD'uoth s hsu hsw
      refine ⟨j, z, mem_insert_of_mem hzS, hzw, hszD', ?_⟩
      rw [hus]
      exact hcase.symm
  have h11 : Inv 11 :=
    hnext 10 (hnext 9 (hnext 8 (hnext 7 (hnext 6 (hnext 5 (hnext 4 (hnext 3 (hnext 2 (hnext 1 (hnext 0 hbase))))))))))
  obtain ⟨_, _, _, S, _, _, _, _, _, _, _, _, _, _, _, _, hSc, _⟩ := h11
  have hle : S.card ≤ 12 := (card_le_univ S).trans (by simp)
  omega

-- ============================================================
-- Section 4: Mass counting & rdeg ≤ 6 for max_pd ≤ 8, k = 6
-- ============================================================

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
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

private lemma sum_choose_two_inter_le {H : Finset B} (hlin : Linear H) (Y : B) :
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

private lemma sum_inter_incidence {α : Type*} [DecidableEq α] (A : Finset α) (f : α → B) (Y : B) :
    ∑ a ∈ A, (f a ∩ Y).card = ∑ y ∈ Y, (A.filter (fun a => y ∈ f a)).card := by
  calc
    _ = ∑ a ∈ A, ∑ y ∈ Y, (if y ∈ f a then 1 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_comm]; simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_boole _ _

private lemma used_cover_stats {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {A : Assign}
    (x : V) (Y : B) (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    R.card + td M x ≤ 13 ∧
    (∑ b ∈ R, (b.1 ∩ Y).card.choose 2) ≤ Y.card.choose 2 ∧
    (6 - (used c A x).card) * Y.card ≤
      (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  classical
  let F := (univ : Finset I) \ used c A x
  let T := (Triples M).attach
  let R := T.filter fun b => c b ∈ F
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  have hF : F.card = 6 - (used c A x).card := by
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
  have hl' : (6 - (used c A x).card) * Y.card ≤
      ∑ b ∈ (Triples M).attach.filter (fun b => c b ∉ used c A x), (b.1 ∩ Y).card +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
    rw [← hF, ← hEq]; exact hl
  exact ⟨hEq ▸ hR, hEq ▸ hmass, hl'⟩

private lemma used_cover_mass_R {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {A : Assign}
    (x : V) (Y : B) (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    (6 - (used c A x).card) * Y.card * 2 ≤ Y.card.choose 2 + 3 * R.card +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  obtain ⟨_, hmass, hl⟩ := used_cover_stats hL hM x Y hfull
  have hlin (b : ↑(Triples M)) : 2 * z b ≤ (z b).choose 2 + 3 := by
    have hb : z b ≤ 4 := (card_le_card inter_subset_left).trans
      (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
    interval_cases z b <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlin b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
  have hmul := Nat.mul_le_mul_right 2 hl
  rw [Nat.add_mul] at hmul
  dsimp only [R, z] at htot
  omega

private lemma deg_E_add_td_le {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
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

private lemma rdeg_le_seven {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 7 := by
  by_contra! hgt
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hsp := residual_split hA x
  have hdx := hd x
  have hrx8 : rdeg M A x = 8 := by omega
  have hax0 : ac A x = 0 := by omega
  have hbx := d_bound hM x
  let Y := nb (remaining M A) x
  let W := (univ : B) \ insert x Y
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 8 := by change (nb (remaining M A) x).card = 8; rw [nb_card hrem2]; exact hrx8
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ ac A z = 1 := by
    obtain ⟨hpA, hip, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
    obtain ⟨z, _, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
    have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
    have hspz := residual_split hA z
    have hdz := hd z
    have haz1 : ac A z = 1 := by omega
    have hzY : z ∉ Y := by
      intro hz
      have h6 := no_add_gt hc hA hmin (mem_nb.mp hz)
      have h9x := rdeg_add_used_le_nine hM hd hc hA x
      have h9z := rdeg_add_used_le_nine hM hd hc hA z
      omega
    exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, haz1⟩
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
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hstep p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_le3 : P.card ≤ 3 := by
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
  have hmass := used_cover_mass_R hL hM x Y hfull
  obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
  rw [hsum, used_card hc hA, hax0, add_zero, hY, show Nat.choose 8 2 = 28 by decide] at hmass
  have htd : td M x ≤ 1 := by omega
  interval_cases td M x <;> omega

private lemma sum_csz_eq {M : S} (c : Paint M 6) :
    (Triples M).card = ∑ j : I, csz c j := by
  rw [← card_attach]
  have hun : (Triples M).attach = (univ : Finset I).biUnion (cblk c) := by
    ext b; simp [cblk]
  rw [hun, card_biUnion (fun a _ b _ hab => by
    change Disjoint (cblk c a) (cblk c b)
    rw [disjoint_left]; intro T hTa hTb
    exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
  rfl

private lemma card_R_eq_sum_csz {M : S} (c : Paint M 6) (A : Assign) (x : V) :
    ((Triples M).attach.filter (fun b => c b ∉ used c A x)).card =
      ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
  have heq : (Triples M).attach.filter (fun b => c b ∉ used c A x) =
      ((univ : Finset I) \ used c A x).biUnion (cblk c) := by
    ext b; simp [cblk]
  rw [heq, card_biUnion (fun a _ b _ hab => by
    change Disjoint (cblk c a) (cblk c b)
    rw [disjoint_left]; intro T hTa hTb
    exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
  rfl

private lemma sdiff_union_sdiff_eq_sdiff_inter {α : Type*} [DecidableEq α] [Fintype α]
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

/-- If 12 large blocks outside `Tx` cover `∑ y ∈ Y, td M y ≥ 28` on a 7-set `Y` with one block
hitting `Y` only once, then every pair of `Y` is covered by those blocks (so no pair of `M` lies inside `Y`),
contradicting any color `col` used on `≥ 6` of `Y` with `≤ 2` block-incidences on `Y` and `≤ 2` valid external endpoints. -/
private lemma no_all_pairs_Y_covered {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {Y : B} (hY : Y.card = 7)
    {Tx b₁ : ↑(Triples M)} (hTx_disjY : Disjoint Tx.1 Y)
    (hm13 : (Triples M).card = 13) (hb₁_ne : b₁ ≠ Tx) (hb₁Y1 : (b₁.1 ∩ Y).card = 1)
    (hsum28 : 28 ≤ ∑ y ∈ Y, td M y)
    {col : I} {S₂ : B} (hS₂Y : S₂ ⊆ Y) (hS₂6 : 6 ≤ S₂.card)
    (hS₂_col : ∀ y ∈ S₂, col ∈ used c A y)
    (hblkY : ((cblk c col).biUnion (fun T => T.1 ∩ Y)).card ≤ 2)
    {Bok : B} (hBok2 : Bok.card ≤ 2)
    (hBok_ext : ∀ p ∈ A, p.2 = col → ∀ y ∈ p.1, y ∈ Y → ∀ v ∈ p.1, v ≠ y → v ∉ Y → v ∈ Bok) :
    False := by
  let K := (Triples M).attach.erase Tx
  have hK12 : K.card = 12 := by rw [card_erase_of_mem (mem_attach _ _), card_attach, hm13]
  have hb₁K : b₁ ∈ K := mem_erase.mpr ⟨hb₁_ne, mem_attach _ _⟩
  have htdY_eq : ∑ y ∈ Y, td M y = ∑ b ∈ K, (b.1 ∩ Y).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y hy => ?_
    rw [← ti_card]; congr 1; ext b
    simp only [ti, K, mem_filter, mem_attach, mem_erase, true_and, and_true]
    exact ⟨fun hyb => ⟨fun e => disjoint_left.mp hTx_disjY (e ▸ hyb) hy, hyb⟩, fun h => h.2⟩
  have hpt (b : ↑(Triples M)) :
      2 * (b.1 ∩ Y).card + (if b = b₁ then 1 else 0) ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
    split_ifs with hb
    · rw [hb, hb₁Y1]; decide
    · have h4 : (b.1 ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
        (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
      interval_cases (b.1 ∩ Y).card <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ K) => hpt b)
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' K b₁, if_pos hb₁K,
    sum_add_distrib, sum_const, smul_eq_mul, hK12] at htot
  have h21 : 21 ≤ ∑ b ∈ K, (b.1 ∩ Y).card.choose 2 := by omega
  -- Therefore NO pair e ∈ Pairs M can satisfy e ⊆ Y!
  have hno_pair_Y (e : B) (heP : e ∈ Pairs M) (heY : e ⊆ Y) : False := by
    let H : S := insert e (K.image Subtype.val)
    have hH_sub : H ⊆ M := fun b hb => by
      rcases mem_insert.mp hb with rfl | hbK
      · exact (mem_filter.mp heP).1
      · obtain ⟨t, _, rfl⟩ := mem_image.mp hbK; exact (mem_filter.mp t.2).1
    have hlinH : Linear H := fun a ha b hb hab =>
      QuadFrame.linear hL a (QuadCore.subset hM (hH_sub ha)) b (QuadCore.subset hM (hH_sub hb)) hab
    have hmass := sum_choose_two_inter_le hlinH Y
    rw [hY, show Nat.choose 7 2 = 21 by decide] at hmass
    have he_not : e ∉ K.image Subtype.val := fun h => by
      obtain ⟨t, _, ht⟩ := mem_image.mp h
      have h3 : 3 ≤ t.1.card := (mem_filter.mp t.2).2
      have h2 : e.card = 2 := pair2 heP
      rw [ht] at h3; omega
    have hsumH : ∑ b ∈ H, (b ∩ Y).card.choose 2 =
        (e ∩ Y).card.choose 2 + ∑ b ∈ K, (b.1 ∩ Y).card.choose 2 := by
      rw [sum_insert he_not, sum_image (fun a _ b _ h => Subtype.ext h)]
    rw [hsumH, inter_eq_left.mpr heY, pair2 heP, show Nat.choose 2 2 = 1 by decide] at hmass
    omega
  -- Now every y ∈ S₂ \ biUnion (size ≥ 4) has an absorbed pair of color col to a distinct vertex in Bok (size ≤ 2)!
  let Tcov := (cblk c col).biUnion (fun T => T.1 ∩ Y)
  have hrem_ge4 : 4 ≤ (S₂ \ Tcov).card := by
    have hsp := card_sdiff_add_card_inter S₂ Tcov
    have hle : (S₂ ∩ Tcov).card ≤ 2 := (card_le_card inter_subset_right).trans hblkY
    omega
  have hmatch (y : V) (hy : y ∈ S₂ \ Tcov) :
      ∃ v ∈ Bok, (({y, v} : B), col) ∈ A := by
    obtain ⟨hyS, hyNot⟩ := mem_sdiff.mp hy
    have hcy := hS₂_col y hyS
    rcases mem_union.mp hcy with ht | hp
    · obtain ⟨T, hyT, hcT⟩ := mem_tc.mp ht
      exact (hyNot (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hcT⟩,
        mem_inter.mpr ⟨hyT, hS₂Y hyS⟩⟩)).elim
    · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp
      obtain ⟨v, hvy, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hvY : v ∉ Y := fun hvY =>
        hno_pair_Y p.1 (hA.1 p hpA).1 (fun w hw => by
          rw [hpe] at hw; rcases (show w = y ∨ w = v by simpa using hw) with rfl | rfl
          · exact hS₂Y hyS
          · exact hvY)
      have hvBok : v ∈ Bok := hBok_ext p hpA hpc y hyp (hS₂Y hyS) v (by simp [hpe]) hvy hvY
      exact ⟨v, hvBok, by rcases p with ⟨p1, p2⟩; dsimp only at hpe hpc; rw [← hpe, ← hpc]; exact hpA⟩
  choose f hfBok hfA using hmatch
  have hle2 : (S₂ \ Tcov).card ≤ Bok.card := by
    refine card_le_card_of_injOn (fun y => if h : y ∈ S₂ \ Tcov then f y h else 0) ?_ ?_
    · intro y hy; have hy' : y ∈ S₂ \ Tcov := mem_coe.mp hy; simp only [hy', dite_true]; exact hfBok y hy'
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ∈ S₂ \ Tcov := mem_coe.mp hy₁; have h2 : y₂ ∈ S₂ \ Tcov := mem_coe.mp hy₂
      simp only [h1, h2, dite_true] at heq
      by_contra hne
      have hpne : (({y₁, f y₁ h1} : B), col) ≠ (({y₂, f y₂ h2} : B), col) := fun e => by
        have hfeq : ({y₁, f y₁ h1} : B) = {y₂, f y₂ h2} := congrArg Prod.fst e
        have h1m : y₁ ∈ ({y₂, f y₂ h2} : B) := hfeq ▸ by simp
        rcases (show y₁ = y₂ ∨ y₁ = f y₂ h2 by simpa using h1m) with h | h
        · exact hne h
        · have hy₁Y : y₁ ∈ Y := hS₂Y (mem_sdiff.mp h1).1
          have hpair : ({y₂, f y₂ h2} : B) ⊆ Y := fun w hw => by
            rcases (show w = y₂ ∨ w = f y₂ h2 by simpa using hw) with rfl | rfl
            · exact hS₂Y (mem_sdiff.mp h2).1
            · exact h ▸ hy₁Y
          exact hno_pair_Y _ (hA.1 _ (hfA y₂ h2)).1 hpair
      exact disjoint_left.mp ((hA.2 _ (hfA y₁ h1) _ (hfA y₂ h2) hpne).2 rfl)
        (show f y₁ h1 ∈ ({y₁, f y₁ h1} : B) by simp) (show f y₁ h1 ∈ ({y₂, f y₂ h2} : B) by rw [heq]; simp)
  omega

/-- If 10 large blocks `R` cover `∑ y ∈ Y, |R_y| ≥ 25` on a 7-set `Y`, then `20 ≤ ∑ b ∈ R, C(|b ∩ Y|, 2)`,
so at most ONE pair of `Pairs M` lies inside `Y`. Therefore no color `col` used on `S₂ ⊆ Y` (`|S₂| ≥ 6`)
can satisfy `|((cblk c col).biUnion (· ∩ Y))| + |Bok| ≤ 3`. -/
private lemma no_almost_all_pairs_Y_covered {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {Y : B} (hY : Y.card = 7)
    {R : Finset ↑(Triples M)} (hR10 : R.card = 10)
    (hsum25 : 25 ≤ ∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card)
    {col : I} {S₂ : B} (hS₂Y : S₂ ⊆ Y) (hS₂6 : 6 ≤ S₂.card)
    (hS₂_col : ∀ y ∈ S₂, col ∈ used c A y)
    {Bok : B}
    (hcov_bok : ((cblk c col).biUnion (fun T => T.1 ∩ Y)).card + Bok.card ≤ 3)
    (hBok_ext : ∀ p ∈ A, p.2 = col → ∀ y ∈ p.1, y ∈ Y → ∀ v ∈ p.1, v ≠ y → v ∉ Y → v ∈ Bok) :
    False := by
  have hsumR_eq : ∑ b ∈ R, (b.1 ∩ Y).card = ∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card :=
    sum_inter_incidence R Subtype.val Y
  have hpt (b : ↑(Triples M)) :
      2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
    have h4 : (b.1 ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
      (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
    interval_cases (b.1 ∩ Y).card <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hpt b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hR10] at htot
  have h20 : 20 ≤ ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 := by omega
  -- At most ONE pair e ∈ Pairs M can satisfy e ⊆ Y!
  have hat_most_one (e₁ e₂ : B) (h1 : e₁ ∈ Pairs M) (h1Y : e₁ ⊆ Y)
      (h2 : e₂ ∈ Pairs M) (h2Y : e₂ ⊆ Y) : e₁ = e₂ := by
    by_contra hne
    let H : S := insert e₁ (insert e₂ (R.image Subtype.val))
    have hH_sub : H ⊆ M := fun b hb => by
      rcases mem_insert.mp hb with rfl | hb2
      · exact (mem_filter.mp h1).1
      · rcases mem_insert.mp hb2 with rfl | hbR
        · exact (mem_filter.mp h2).1
        · obtain ⟨t, _, rfl⟩ := mem_image.mp hbR; exact (mem_filter.mp t.2).1
    have hlinH : Linear H := fun a ha b hb hab =>
      QuadFrame.linear hL a (QuadCore.subset hM (hH_sub ha)) b (QuadCore.subset hM (hH_sub hb)) hab
    have hmass := sum_choose_two_inter_le hlinH Y
    rw [hY, show Nat.choose 7 2 = 21 by decide] at hmass
    have hnotR (e : B) (he : e ∈ Pairs M) : e ∉ R.image Subtype.val := fun h => by
      obtain ⟨t, _, ht⟩ := mem_image.mp h
      have h3 : 3 ≤ t.1.card := (mem_filter.mp t.2).2
      have h2c : e.card = 2 := pair2 he
      rw [ht] at h3; omega
    have h1_not : e₁ ∉ insert e₂ (R.image Subtype.val) := fun h => by
      rcases mem_insert.mp h with rfl | hR
      · exact hne rfl
      · exact hnotR e₁ h1 hR
    have hsumH : ∑ b ∈ H, (b ∩ Y).card.choose 2 =
        (e₁ ∩ Y).card.choose 2 + ((e₂ ∩ Y).card.choose 2 + ∑ b ∈ R, (b.1 ∩ Y).card.choose 2) := by
      rw [sum_insert h1_not, sum_insert (hnotR e₂ h2), sum_image (fun a _ b _ h => Subtype.ext h)]
    rw [hsumH, inter_eq_left.mpr h1Y, inter_eq_left.mpr h2Y, pair2 h1, pair2 h2,
      show Nat.choose 2 2 = 1 by decide] at hmass
    omega
  let Tcov := (cblk c col).biUnion (fun T => T.1 ∩ Y)
  let Rem := S₂ \ Tcov
  let RemExt := Rem.filter (fun y => ∃ p ∈ A, p.2 = col ∧ y ∈ p.1 ∧ ∃ v ∈ p.1, v ≠ y ∧ v ∉ Y)
  let RemIn := Rem \ RemExt
  -- Every y ∈ Rem has a unique pair p ∈ A with p.2 = col and y ∈ p.1.
  have hrem_pair (y : V) (hy : y ∈ Rem) :
      ∃ p ∈ A, p.2 = col ∧ y ∈ p.1 := by
    obtain ⟨hyS, hyNot⟩ := mem_sdiff.mp hy
    rcases mem_union.mp (hS₂_col y hyS) with ht | hp
    · obtain ⟨T, hyT, hcT⟩ := mem_tc.mp ht
      exact (hyNot (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hcT⟩,
        mem_inter.mpr ⟨hyT, hS₂Y hyS⟩⟩)).elim
    · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp
      exact ⟨p, hpA, hpc, hyp⟩
  have hExt_le : RemExt.card ≤ Bok.card := by
    have hmatch (y : V) (hy : y ∈ RemExt) : ∃ v ∈ Bok, (({y, v} : B), col) ∈ A := by
      obtain ⟨hyR, p, hpA, hpc, hyp, v, hvp, hvy, hvY⟩ := mem_filter.mp hy
      have hyY : y ∈ Y := hS₂Y (mem_sdiff.mp hyR).1
      have hpe : p.1 = {y, v} := by
        obtain ⟨w, hwy, hw⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        rw [hw] at hvp
        have hvw : v = w := (show v = y ∨ v = w by simpa using hvp).resolve_left hvy
        rw [hw, hvw]
      refine ⟨v, hBok_ext p hpA hpc y hyp hyY v hvp hvy hvY, ?_⟩
      rcases p with ⟨p1, p2⟩; dsimp only at hpe hpc; rw [← hpe, ← hpc]; exact hpA
    choose f hfBok hfA using hmatch
    refine card_le_card_of_injOn (fun y => if h : y ∈ RemExt then f y h else 0) ?_ ?_
    · intro y hy; have hy' : y ∈ RemExt := mem_coe.mp hy; simp only [hy', dite_true]; exact hfBok y hy'
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ∈ RemExt := mem_coe.mp hy₁; have h2 : y₂ ∈ RemExt := mem_coe.mp hy₂
      simp only [h1, h2, dite_true] at heq
      by_contra hne
      have hpne : (({y₁, f y₁ h1} : B), col) ≠ (({y₂, f y₂ h2} : B), col) := fun e => by
        have hfeq : ({y₁, f y₁ h1} : B) = {y₂, f y₂ h2} := congrArg Prod.fst e
        have h1m : y₁ ∈ ({y₂, f y₂ h2} : B) := hfeq ▸ by simp
        rcases (show y₁ = y₂ ∨ y₁ = f y₂ h2 by simpa using h1m) with h | h
        · exact hne h
        · have hy₁Y : y₁ ∈ Y := hS₂Y (mem_sdiff.mp (mem_filter.mp h1).1).1
          have hfv : f y₂ h2 ∉ Y := by
            obtain ⟨_, p, hpA, hpc, hyp, v, hvp, hvy, hvY⟩ := mem_filter.mp h2
            have hpeq : (({y₂, f y₂ h2} : B), col) = p := by
              by_contra hpn; exact disjoint_left.mp ((hA.2 _ (hfA y₂ h2) p hpA hpn).2 hpc.symm) (by simp) hyp
            have hfv_in : f y₂ h2 ∈ p.1 := hpeq ▸ by simp
            have hne2 : f y₂ h2 ≠ y₂ := fun e2 => by
              have h2c : ({y₂, f y₂ h2} : B).card = 2 := pair2 (hA.1 _ (hfA y₂ h2)).1
              rw [e2] at h2c; simp at h2c
            have hpe : p.1 = {y₂, v} := by
              obtain ⟨w, hwy, hw⟩ := ends (pair2 (hA.1 p hpA).1) hyp
              rw [hw] at hvp
              have hvw : v = w := (show v = y₂ ∨ v = w by simpa using hvp).resolve_left hvy
              rw [hw, hvw]
            rw [hpe] at hfv_in
            have heqv : f y₂ h2 = v := (show f y₂ h2 = y₂ ∨ f y₂ h2 = v by simpa using hfv_in).resolve_left hne2
            exact heqv ▸ hvY
          exact hfv (h ▸ hy₁Y)
      exact disjoint_left.mp ((hA.2 _ (hfA y₁ h1) _ (hfA y₂ h2) hpne).2 rfl)
        (show f y₁ h1 ∈ ({y₁, f y₁ h1} : B) by simp) (by rw [heq]; simp)
  have hIn_le2 : RemIn.card ≤ 2 := by
    by_cases hne : RemIn.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      obtain ⟨p₀, hp₀A, hp₀c, hy₀p⟩ := hrem_pair y₀ (mem_sdiff.mp hy₀).1
      have hp₀Y : p₀.1 ⊆ Y := fun w hw => by
        by_cases hwy : w = y₀
        · exact hwy ▸ hS₂Y (mem_sdiff.mp (mem_sdiff.mp hy₀).1).1
        · by_contra hwY
          exact (mem_sdiff.mp hy₀).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy₀).1, p₀, hp₀A, hp₀c, hy₀p, w, hw, hwy, hwY⟩)
      have hsub : RemIn ⊆ p₀.1 := fun y hy => by
        obtain ⟨p, hpA, hpc, hyp⟩ := hrem_pair y (mem_sdiff.mp hy).1
        have hpY : p.1 ⊆ Y := fun w hw => by
          by_cases hwy : w = y
          · exact hwy ▸ hS₂Y (mem_sdiff.mp (mem_sdiff.mp hy).1).1
          · by_contra hwY
            exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, p, hpA, hpc, hyp, w, hw, hwy, hwY⟩)
        have heq := hat_most_one p.1 p₀.1 (hA.1 p hpA).1 hpY (hA.1 p₀ hp₀A).1 hp₀Y
        exact heq ▸ hyp
      exact (card_le_card hsub).trans (pair2 (hA.1 p₀ hp₀A).1).le
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hsp1 := card_sdiff_add_card_inter S₂ Tcov
  have hsp2 := card_sdiff_add_card_eq_card (filter_subset (fun y => ∃ p ∈ A, p.2 = col ∧ y ∈ p.1 ∧ ∃ v ∈ p.1, v ≠ y ∧ v ∉ Y) Rem)
  have hle_cov : (S₂ ∩ Tcov).card ≤ Tcov.card := card_le_card inter_subset_right
  change RemIn.card + RemExt.card = Rem.card at hsp2
  change Rem.card + (S₂ ∩ Tcov).card = S₂.card at hsp1
  change Tcov.card + Bok.card ≤ 3 at hcov_bok
  omega

set_option maxHeartbeats 4000000 in
private lemma rdeg_le_six {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 6 := by
  by_contra! hgt
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hle7 := rdeg_le_seven hL hM hd hc hA hmin x
  have hrx7 : rdeg M A x = 7 := by omega
  have hspx := residual_split hA x
  have hdx := hd x
  have hbx := d_bound hM x
  have h9x := rdeg_add_used_le_nine hM hd hc hA x
  have hux_le2 : (used c A x).card ≤ 2 := by omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 7 := by change (nb E x).card = 7; rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 4 := by
    change ((univ : B) \ insert x Y).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  -- Every p ∈ P has p.1 = {y, z} with y ∈ Y, z ∈ W, 6 ≤ rdeg z ≤ 7, 1 ≤ ac z ≤ 2
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 6 ≤ rdeg M A z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
    obtain ⟨z, _, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
    have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
    have hspz := residual_split hA z
    have hdz := hd z
    have h9z := rdeg_add_used_le_nine hM hd hc hA z
    have hzY : z ∉ Y := fun hz => by
      have h6 := no_add_gt hc hA hmin (mem_nb.mp hz)
      omega
    exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, by omega, haz_pos, by omega⟩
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
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  have hpz_mem {p : Entry} (hp : p ∈ P) : ∃! z ∈ Z, z ∈ p.1 := by
    obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
    have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
    refine ⟨z, ⟨hzZ, by simp [he]⟩, fun w ⟨hwZ, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_left (fun e => hzY hwZ (e ▸ hy))
  have hpz_bounds (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ ac A z ≤ 2 ∧ 6 ≤ rdeg M A z := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, _, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    exact ⟨hpos, card_le_card hsub, haw2, hrw⟩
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
  -- Z is independent in E (by no_tight_six_edge!)
  have hZind (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z, w} : B) ∉ E := fun hzw =>
    no_tight_six_edge hM hd hc hA hmin hzw (hpz_bounds z hz).2.2.2 (hpz_bounds w hw).2.2.2
  -- For every z ∈ Z, (nb E z ∩ Y).card ≥ 2 + Z.card
  have hdegY_lb (z : V) (hz : z ∈ Z) : 2 + Z.card ≤ (nb E z ∩ Y).card := by
    have hsp := card_sdiff_add_card_inter (nb E z) Y
    rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
    have hsub : nb E z \ Y ⊆ W \ Z := by
      intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
      have hwx : w ≠ x := fun e => by
        subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hz (mem_nb.mpr h)
      have hwZ : w ∉ Z := fun h => hZind z w hz h (mem_nb.mp hwe)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hzW, hW] at hle
    have hrz := (hpz_bounds z hz).2.2.2
    have hZ4 : Z.card ≤ 4 := by rw [← hW]; exact card_le_card hzW
    omega
  -- Helper for z ∈ Z with (pz z).card = 2: Py z (2 Y-endpoints), td M z ≤ 1, all y ∈ (nb E z ∩ Y) ∪ Py have F(x) ∪ F(z) ⊆ used y
  have hpz2_props {z : V} (hz : z ∈ Z) (hp2 : (pz z).card = 2) :
      ac A z = 2 ∧ rdeg M A z = 6 ∧ pd M z = 8 ∧ td M z ≤ 1 ∧
      (∃ Py : B, Py ⊆ Y ∧ Disjoint Py (nb E z) ∧ Py.card = 2 ∧
        (∀ y ∈ (nb E z ∩ Y) ∪ Py,
          ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y)) := by
    have hb := hpz_bounds z hz
    have hspz := residual_split hA z
    have hdz := hd z
    have hbz := d_bound hM z
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp hp2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    have hinfo (p : Entry) (hp : p ∈ pz z) :
        ∃ y ∈ Y, p.1 = {y, z} ∧ (({y, z} : B), p.2) ∈ A ∧ p.2 ∉ used c A x := by
      obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
      obtain ⟨y, hy, w, _, he, _⟩ := hblock p hpP
      have hzw : z = w := by
        rw [he] at hzp
        exact (show z = y ∨ z = w by simpa using hzp).resolve_left (fun e => hzY hz (e ▸ hy))
      subst hzw
      exact ⟨y, hy, he, by simpa [← he] using (mem_filter.mp hpP).1, (mem_filter.mp hpP).2.1⟩
    obtain ⟨y₁, hy₁, he₁, hp₁A, hc₁⟩ := hinfo p₁ hp₁
    obtain ⟨y₂, hy₂, he₂, hp₂A, hc₂⟩ := hinfo p₂ hp₂
    have hy12 : y₁ ≠ y₂ := fun e =>
      (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
        p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).1 (by rw [he₁, he₂, e])
    refine ⟨by omega, by omega, by omega, by omega, {y₁, y₂}, ?_, ?_, card_pair hy12, ?_⟩
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl <;> assumption
    · rw [disjoint_left]; intro y hy hnb
      have hF := (mem_sdiff.mp (mem_nb.mp hnb)).2
      rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact hF (mem_image.mpr ⟨({y, z}, p₁.2), hp₁A, pair_comm y z⟩)
      · exact hF (mem_image.mpr ⟨({y, z}, p₂.2), hp₂A, pair_comm y z⟩)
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
  -- Also if z ∈ Z has (pz z).card = 2, then |used z ∩ used x| ≤ td z ≤ 1, so |(univ\used x) ∪ (univ\used z)| ≥ 5!
  have hpz2_five {z : V} (hz : z ∈ Z) (hp2 : (pz z).card = 2) :
      5 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
    obtain ⟨hac2, _, _, htd1, _⟩ := hpz2_props hz hp2
    have hpc_disj : Disjoint (pc A z) (used c A x) := by
      rw [disjoint_left]; intro i hi hix
      obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
      have hq_sub : pz z ⊆ ai A z := fun a ha =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
      have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [hp2]; exact hac2.le)
      have hq_mem : q ∈ pz z := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A z)
      exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
    have hinter_le1 : (used c A z ∩ used c A x).card ≤ 1 := by
      have hsub : used c A z ∩ used c A x ⊆ tc c z := fun i hi =>
        (mem_union.mp (mem_inter.mp hi).1).resolve_right
          (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
      exact (card_le_card hsub).trans (by rw [tc_card hc]; exact htd1)
    have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
    rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  -- If (pz z).card = 2 then Z.card ≤ 3, hence ALWAYS P.card ≤ 6!
  have hZ_le3_of_pz2 {z : V} (hz : z ∈ Z) (hp2 : (pz z).card = 2) : Z.card ≤ 3 := by
    obtain ⟨_, _, _, _, Py, hPyY, hPyD, hPy2, _⟩ := hpz2_props hz hp2
    have hsub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
    have hdisj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hPy2, hY] at hle
    have hlb := hdegY_lb z hz
    omega
  have hZle4 : Z.card ≤ 4 := by rw [← hW]; exact card_le_card hzW
  have hP_le6 : P.card ≤ 6 := by
    by_cases hZ4 : Z.card = 4
    · have hall1 : ∀ z ∈ Z, (pz z).card ≤ 1 := by
        intro z hz
        have hb := hpz_bounds z hz
        by_contra! hgt1
        have hp2 : (pz z).card = 2 := by omega
        have := hZ_le3_of_pz2 hz hp2; omega
      calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
        _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum hall1
        _ = 4 := by rw [sum_const, smul_eq_mul, hZ4, mul_one]
        _ ≤ 6 := by omega
    · calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
        _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
        _ = Z.card * 2 := by simp [smul_eq_mul]
        _ ≤ 6 := by omega
  -- Eliminate |used x| ≤ 1 immediately!
  have hux_eq2 : (used c A x).card = 2 := by
    by_contra hne
    have hux_le1 : (used c A x).card ≤ 1 := by omega
    have hmass := used_cover_mass_R hL hM x Y hfull
    obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
    rw [hsumP, hY, show Nat.choose 7 2 = 21 by decide] at hmass
    change (6 - (used c A x).card) * 7 * 2 ≤ 21 + 3 * R.card + 2 * P.card at hmass
    change R.card + td M x ≤ 13 at hR
    by_cases h0 : (used c A x).card = 0
    · rw [h0] at hmass; omega
    · have h1 : (used c A x).card = 1 := by omega
      rw [h1] at hmass
      by_cases htd1 : td M x = 1
      · omega
      · -- td M x = 0, ac A x = 1: used x = {j0}
        have hax1 : ac A x = 1 := by rw [used_card hc hA] at h1; omega
        obtain ⟨j₀, hj₀eq⟩ := card_eq_one.mp h1
        have hR12 : R.card ≤ 12 := by
          rw [show R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j from card_R_eq_sum_csz c A x]
          by_cases hc0 : csz c j₀ = 0
          · calc ∑ j ∈ (univ : Finset I) \ used c A x, csz c j
                ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 1 := sum_le_sum fun j _ => csz_le_one_of_zero hc hbal hc0 j
              _ = ((univ : Finset I) \ used c A x).card := by simp
              _ ≤ 12 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h1]; omega
          · have htot := sum_csz_eq c
            have hlc := large_count hL hM
            have hsplit : ∑ j : I, csz c j =
                csz c j₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
              rw [← sum_sdiff (subset_univ (used c A x)), hj₀eq, sum_singleton]; ring
            omega
        omega
  -- Now (used c A x).card = 2! Every i ∈ used x must have csz c i ≥ 1 (else R.card ≤ 4 ⇒ 56 ≤ 21 + 12 + 12 = 45!)
  have hcsz_pos_used : ∀ i ∈ used c A x, 1 ≤ csz c i := by
    intro i hi
    by_contra! h0
    have hi0 : csz c i = 0 := by omega
    have hR_le4 : R.card ≤ 4 := by
      rw [show R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j from card_R_eq_sum_csz c A x]
      calc ∑ j ∈ (univ : Finset I) \ used c A x, csz c j
          ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 1 := sum_le_sum fun j _ => csz_le_one_of_zero hc hbal hi0 j
        _ = ((univ : Finset I) \ used c A x).card := by simp
        _ = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux_eq2]
    have hmass := used_cover_mass_R hL hM x Y hfull
    rw [hsumP, hux_eq2, hY, show Nat.choose 7 2 = 21 by decide] at hmass
    change 56 ≤ 21 + 3 * R.card + 2 * P.card at hmass
    omega
  -- Cross-edge identity & general hcross_bound with U = Triples M \ R (and sU = ∑_{b ∈ U} |b ∩ Y|)
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]; rw [pair_comm z y, and_comm]
  let U := (Triples M).attach.filter (fun b => c b ∈ used c A x)
  have htd_split (y : V) :
      (R.filter (fun b => y ∈ b.1)).card + (U.filter (fun b => y ∈ b.1)).card = td M y := by
    rw [← ti_card]
    have hdisj : Disjoint (R.filter (fun b => y ∈ b.1)) (U.filter (fun b => y ∈ b.1)) :=
      disjoint_left.mpr fun b hb1 hb2 =>
        (mem_filter.mp (mem_filter.mp hb1).1).2 (mem_filter.mp (mem_filter.mp hb2).1).2
    have hun : R.filter (fun b => y ∈ b.1) ∪ U.filter (fun b => y ∈ b.1) = ti (M := M) y := by
      ext b; simp only [mem_union, mem_filter, R, U, ti, mem_attach, true_and]; tauto
    rw [← card_union_of_disjoint hdisj, hun]
  have hcovR : 28 ≤ (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) + P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (6 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, hux_eq2, hY, sum_inter_incidence] at hcov
    exact hcov
  have husedY_ge4 (y : V) (hy : y ∈ Y) : 4 ≤ (used c A y).card := by
    have hsub : (univ : Finset I) \ used c A x ⊆ used c A y := fun i hi => by
      have hun := hfull y hy
      have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux_eq2] at hle
    exact hle
  have hcross_bound (S' : B) (hSY : S' ⊆ Y) (k : ℕ) (hk : 4 ≤ k)
      (hS : ∀ y ∈ S', k ≤ (used c A y).card) :
      (∑ z ∈ Z, (nb E z ∩ Y).card) + (∑ b ∈ U, (b.1 ∩ Y).card) + (k - 4) * S'.card ≤ 14 + P.card := by
    rw [hcross, show ∑ b ∈ U, (b.1 ∩ Y).card = ∑ y ∈ Y, (U.filter (fun b => y ∈ b.1)).card from
      sum_inter_incidence U Subtype.val Y]
    have hsum_le : ∑ y ∈ Y, ((nb E y ∩ Z).card + (R.filter (fun b => y ∈ b.1)).card +
        (U.filter (fun b => y ∈ b.1)).card) ≤
        ∑ y ∈ Y, (6 - if y ∈ S' then (k - 4) else 0) := by
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hsp := htd_split y
      have h4 := husedY_ge4 y hy
      split_ifs with hyS
      · have hky := hS y hyS; omega
      · omega
    rw [sum_add_distrib, sum_add_distrib] at hsum_le
    have hrhs : ∑ y ∈ Y, (6 - if y ∈ S' then (k - 4) else 0) + (k - 4) * S'.card = 42 := by
      have hpt (y : V) : (6 - if y ∈ S' then (k - 4) else 0) + (if y ∈ S' then (k - 4) else 0) = 6 := by
        split_ifs with hyS
        · have := hS y hyS; have := card_le_univ (used c A y); rw [Fintype.card_fin] at this; omega
        · omega
      have hs := sum_congr rfl fun y (_ : y ∈ Y) => hpt y
      rw [sum_add_distrib, sum_const, smul_eq_mul, hY] at hs
      have hSsum : ∑ y ∈ Y, (if y ∈ S' then (k - 4) else 0) = (k - 4) * S'.card := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSY, sum_const, smul_eq_mul, mul_comm]
      rw [hSsum] at hs; exact hs
    omega
  -- Z.card = 4 is immediately dead by hcross_bound (e_E ≥ 24 > 14 + 4)!
  have hZle3 : Z.card ≤ 3 := by
    by_contra hgt3
    have hZ4 : Z.card = 4 := by omega
    have he24 : 24 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
      calc 24 = ∑ _z ∈ Z, 6 := by rw [sum_const, smul_eq_mul, hZ4]
        _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
    have hcb := hcross_bound ∅ (empty_subset Y) 4 (le_refl 4) (fun _ h => (notMem_empty _ h).elim)
    have hP4 : P.card ≤ 4 := by
      calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
        _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by
            have hb := hpz_bounds z hz
            by_contra! hgt1
            have := hZ_le3_of_pz2 hz (by omega); omega
        _ = 4 := by rw [sum_const, smul_eq_mul, hZ4, mul_one]
    omega
  -- Now split on ac A x = 0 (td = 2, pd = 7) vs ac A x = 1 (td = 1, pd = 8)!
  have hmassR := used_cover_mass_R hL hM x Y hfull
  rw [hsumP, hux_eq2, hY, show Nat.choose 7 2 = 21 by decide] at hmassR
  change 56 ≤ 21 + 3 * R.card + 2 * P.card at hmassR
  by_cases hax0 : ac A x = 0
  · -- Subcase C1: ac A x = 0, td M x = 2, pd M x = 7, T₁ = {x, u₁, u₂}, T₂ = {x, v₁, v₂}
    have htx2 : td M x = 2 := by rw [used_card hc hA] at hux_eq2; omega
    have hdx7 : pd M x = 7 := by omega
    have hqdx0 : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 := by
      have hq := d_bound_quad hM x; omega
    obtain ⟨T₁, T₂, hT12, htiEq⟩ := card_eq_two.mp (show (ti (M := M) x).card = 2 by rw [ti_card, htx2])
    have hT1m : T₁ ∈ ti (M := M) x := htiEq ▸ mem_insert_self T₁ {T₂}
    have hT2m : T₂ ∈ ti (M := M) x := htiEq ▸ mem_insert_of_mem (mem_singleton_self T₂)
    have hT1x : x ∈ T₁.1 := (mem_filter.mp hT1m).2
    have hT2x : x ∈ T₂.1 := (mem_filter.mp hT2m).2
    have hT3 (T : ↑(Triples M)) (hxT : x ∈ T.1) : T.1.card = 3 := by
      have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
      have hne4 : T.1.card ≠ 4 := fun h4' => by
        have hpos : 0 < (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
          card_pos.mpr ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, h4', hxT⟩⟩
        omega
      omega
    have hT1c : T₁.1.card = 3 := hT3 T₁ hT1x
    have hT2c : T₂.1.card = 3 := hT3 T₂ hT2x
    set i₁ := c T₁; set i₂ := c T₂
    have hi12 : i₁ ≠ i₂ := hc T₁ T₂ hT12 ⟨x, mem_inter.mpr ⟨hT1x, hT2x⟩⟩
    have husedx_eq : used c A x = {i₁, i₂} := by
      have hsub : ({i₁, i₂} : Finset I) ⊆ used c A x := by
        intro j hj; rcases (show j = i₁ ∨ j = i₂ by simpa using hj) with rfl | rfl
        · exact mem_union_left _ (mem_tc.mpr ⟨T₁, hT1x, rfl⟩)
        · exact mem_union_left _ (mem_tc.mpr ⟨T₂, hT2x, rfl⟩)
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hi12, hux_eq2])).symm
    -- R.card ≤ 9 (and if csz i₁ = 1 or csz i₂ = 1 then R.card ≤ 8)!
    have hR_le9 : R.card ≤ 9 ∧ (R.card = 9 → 2 ≤ csz c i₁ ∧ 2 ≤ csz c i₂) := by
      have hsumR := card_R_eq_sum_csz c A x
      change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
      have h12 : csz c i₁ = 1 ∨ csz c i₂ = 1 → R.card ≤ 8 := by
        rintro (h1 | h2)
        · calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
            _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum fun j hj =>
                pigeonhole_triple_not_size3 hc hbal hT1x hT1c h1 (fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h))
            _ = 8 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux_eq2]
        · calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
            _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum fun j hj =>
                pigeonhole_triple_not_size3 hc hbal hT2x hT2c h2 (fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h))
            _ = 8 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux_eq2]
      have hp1 := hcsz_pos_used i₁ (by simp [husedx_eq])
      have hp2 := hcsz_pos_used i₂ (by simp [husedx_eq])
      by_cases h1 : csz c i₁ = 1
      · have := h12 (Or.inl h1); omega
      · by_cases h2 : csz c i₂ = 1
        · have := h12 (Or.inr h2); omega
        · have htot := sum_csz_eq c
          have hlc := large_count hL hM
          have hsplit : ∑ j : I, csz c j =
              csz c i₁ + csz c i₂ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
            rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hi12]; ring
          omega
    have hP_ge4 : 4 ≤ P.card := by omega
    have hZ_ge2 : 2 ≤ Z.card := by
      have hle : P.card ≤ Z.card * 2 := by
        calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
          _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
          _ = Z.card * 2 := by simp [smul_eq_mul]
      omega
    -- Decompose W = {u₁, u₂, v₁, v₂}
    obtain ⟨u₁, u₂, hu12, hT1er⟩ := card_eq_two.mp (show (T₁.1.erase x).card = 2 by rw [card_erase_of_mem hT1x, hT1c])
    obtain ⟨v₁, v₂, hv12, hT2er⟩ := card_eq_two.mp (show (T₂.1.erase x).card = 2 by rw [card_erase_of_mem hT2x, hT2c])
    have hT1eq : T₁.1 = {x, u₁, u₂} := by rw [← insert_erase hT1x, hT1er]
    have hT2eq : T₂.1 = {x, v₁, v₂} := by rw [← insert_erase hT2x, hT2er]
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
      have hc' := card_le_card hsub; rw [card_pair hwx.symm] at hc'; omega
    have hmemW (w : V) (hwx : w ≠ x) (T : ↑(Triples M)) (hxT : x ∈ T.1) (hwT : w ∈ T.1) : w ∈ W :=
      mem_sdiff.mpr ⟨mem_univ _, by
        simp only [mem_insert, hwx, false_or]
        intro h; exact lin_disj_pair_triple hL hM hwx.symm hxT hwT (mem_sdiff.mp (mem_nb.mp h)).1⟩
    have hu1W : u₁ ∈ W := hmemW u₁ hu1x T₁ hT1x (by simp [hT1eq])
    have hu2W : u₂ ∈ W := hmemW u₂ hu2x T₁ hT1x (by simp [hT1eq])
    have hv1W : v₁ ∈ W := hmemW v₁ hv1x T₂ hT2x (by simp [hT2eq])
    have hv2W : v₂ ∈ W := hmemW v₂ hv2x T₂ hT2x (by simp [hT2eq])
    have hdisj_uv (a : V) (ha1 : a ∈ ({u₁, u₂} : B)) (ha2 : a ∈ ({v₁, v₂} : B)) : False :=
      notMem_empty a (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ ha1, hT2er ▸ ha2⟩)
    have hWeq : W = {u₁, u₂, v₁, v₂} := by
      have hsub : ({u₁, u₂, v₁, v₂} : B) ⊆ W := by
        intro z hz; rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ by simpa using hz) with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({u₁, u₂, v₁, v₂} : B).card = 4 := by
        have h1 : u₁ ≠ v₁ := fun e => hdisj_uv u₁ (by simp) (by simp [e])
        have h2 : u₁ ≠ v₂ := fun e => hdisj_uv u₁ (by simp) (by simp [e])
        have h3 : u₂ ≠ v₁ := fun e => hdisj_uv u₂ (by simp) (by simp [e])
        have h4 : u₂ ≠ v₂ := fun e => hdisj_uv u₂ (by simp) (by simp [e])
        simp [card_insert_of_notMem, hu12, hv12, h1, h2, h3, h4]
      exact (eq_of_subset_of_card_le hsub (by rw [hW, hc4])).symm
    -- Split Z.card = 3 vs Z.card = 2!
    by_cases hZ3 : Z.card = 3
    · -- Z.card = 3, |P| ≥ 4 ⇒ ∃ z2 ∈ Z with (pz z2).card = 2; also the unique w* ∈ W \ Z has a twin in Z with |nb E twin ∩ Y| ≥ 6!
      obtain ⟨z₂, hz₂Z, hz₂p2⟩ : ∃ z ∈ Z, (pz z).card = 2 := by
        by_contra! hall
        have hle : P.card ≤ 3 := by
          calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
            _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hpz_bounds z hz; have := hall z hz; omega
            _ = 3 := by rw [sum_const, smul_eq_mul, hZ3, mul_one]
        omega
      obtain ⟨_, _, _, _, Py2, hPy2Y, hPy2D, hPy2c, hPy2U⟩ := hpz2_props hz₂Z hz₂p2
      have hS2_eq : (nb E z₂ ∩ Y) ∪ Py2 = Y := by
        have hsub : (nb E z₂ ∩ Y) ∪ Py2 ⊆ Y := union_subset inter_subset_right hPy2Y
        have hdisj : Disjoint (nb E z₂ ∩ Y) Py2 := disjoint_of_subset_left inter_subset_left hPy2D.symm
        have hlb := hdegY_lb z₂ hz₂Z
        exact eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj, hPy2c, hY]; omega)
      have h5 := hpz2_five hz₂Z hz₂p2
      have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
        (fun y hy => h5.trans (card_le_card (hPy2U y (hS2_eq.symm ▸ hy))))
      rw [hY] at hcb -- e_E(Z, Y) + sU + 7 ≤ 14 + P.card ≤ 20 ⇒ e_E(Z, Y) ≤ 13!
      have he15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
        calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
          _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
      omega
    · -- Z.card = 2: P.card = 4, R.card = 9, csz i₁ ≥ 2, csz i₂ ≥ 2, both z ∈ Z have (pz z).card = 2!
      have hZ2 : Z.card = 2 := by omega
      have hP4 : P.card = 4 := by
        have hle : P.card ≤ 4 := by
          calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
            _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
            _ = 4 := by rw [sum_const, smul_eq_mul, hZ2]
        omega
      have hR9 : R.card = 9 := by omega
      obtain ⟨hcsz1_ge2, hcsz2_ge2⟩ := hR_le9.2 hR9
      obtain ⟨a, b, hab, hZeq⟩ := card_eq_two.mp hZ2
      have haZ : a ∈ Z := hZeq ▸ mem_insert_self a {b}
      have hbZ : b ∈ Z := hZeq ▸ mem_insert_of_mem (mem_singleton_self b)
      have hpz_both : (pz a).card = 2 ∧ (pz b).card = 2 := by
        have hs := hpz_sum; rw [hZeq, sum_pair hab] at hs
        have h1 := hpz_bounds a haZ; have h2 := hpz_bounds b hbZ; omega
      obtain ⟨haca, hra, hpda, htda, Pya, hPyaY, hPyaD, hPyac, hPyaU⟩ := hpz2_props haZ hpz_both.1
      obtain ⟨hacb, hrb, hpdb, htdb, Pyb, hPybY, hPybD, hPybc, hPybU⟩ := hpz2_props hbZ hpz_both.2
      -- Helper: if Z = {z₁, z₂} hits BOTH T₁ \ {x} and T₂ \ {x}, then ALL 7 of Y have |used y| = 6 ⇒ e_E ≤ 4 while e_E ≥ 10!
      have hkill_cross (z₁ z₂ : V) (h12 : z₁ ≠ z₂) (hZe : Z = {z₁, z₂})
          (hz1T1 : z₁ ∈ T₁.1) (hz2T2 : z₂ ∈ T₂.1) : False := by
        have hz1Z : z₁ ∈ Z := hZe ▸ mem_insert_self z₁ {z₂}
        have hz2Z : z₂ ∈ Z := hZe ▸ mem_insert_of_mem (mem_singleton_self z₂)
        have h1p2 : (pz z₁).card = 2 := by
          rcases (show z₁ = a ∨ z₁ = b by simpa [hZeq] using hz1Z) with rfl | rfl
          · exact hpz_both.1
          · exact hpz_both.2
        have h2p2 : (pz z₂).card = 2 := by
          rcases (show z₂ = a ∨ z₂ = b by simpa [hZeq] using hz2Z) with rfl | rfl
          · exact hpz_both.1
          · exact hpz_both.2
        obtain ⟨hac1, hr1, _, htd1, Py1, hPy1Y, hPy1D, hPy1c, hPy1U⟩ := hpz2_props hz1Z h1p2
        obtain ⟨hac2, hr2, _, htd2, Py2, hPy2Y, hPy2D, hPy2c, hPy2U⟩ := hpz2_props hz2Z h2p2
        -- z₁ avoids its twin in T₁ \ {x} (which is in W \ Z), so |nb E z₁ \ Y| ≤ 1, |nb E z₁ ∩ Y| ≥ 5!
        have hdeg_ge5 (z : V) (hzZ : z ∈ Z) (T : ↑(Triples M)) (hTc : T.1.card = 3) (hxT : x ∈ T.1)
            (hzT : z ∈ T.1) (hother_notZ : ∀ w ∈ T.1, w ≠ x → w ≠ z → w ∉ Z) :
            5 ≤ (nb E z ∩ Y).card := by
          have hzx : z ≠ x := fun e => hxZ (e ▸ hzZ)
          obtain ⟨tw, htweq⟩ := card_eq_one.mp (show ((T.1.erase x).erase z).card = 1 by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hzx, hzT⟩), card_erase_of_mem hxT, hTc])
          have htw_mem := htweq ▸ mem_singleton_self tw
          have htwz : tw ≠ z := (mem_erase.mp htw_mem).1
          have htwx : tw ≠ x := (mem_erase.mp (mem_erase.mp htw_mem).2).1
          have htwT : tw ∈ T.1 := (mem_erase.mp (mem_erase.mp htw_mem).2).2
          have htwW : tw ∈ W := hmemW tw htwx T hxT htwT
          have htwZ : tw ∉ Z := hother_notZ tw htwT htwx htwz
          have hsub : nb E z \ Y ⊆ (W \ Z).erase tw := fun w hw => by
            obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
            have hwx : w ≠ x := fun e => by
              subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
            have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
            have hwZ : w ∉ Z := fun h => hZind z w hzZ h (mem_nb.mp hwe)
            have hwtw : w ≠ tw := fun e =>
              lin_disj_pair_triple hL hM htwz.symm hzT htwT (e ▸ (mem_sdiff.mp (mem_nb.mp hwe)).1)
            exact mem_erase.mpr ⟨hwtw, mem_sdiff.mpr ⟨hwW, hwZ⟩⟩
          have hsp := card_sdiff_add_card_inter (nb E z) Y
          rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨htwW, htwZ⟩), card_sdiff_of_subset hzW, hW, hZ2] at hle
          have hrz := (hpz_bounds z hzZ).2.2.2
          omega
        have hz2_not_T1 : z₂ ∉ T₁.1 := fun h => by
          have hz2x : z₂ ≠ x := fun e => hxZ (e ▸ hz2Z)
          exact notMem_empty z₂ (hT12_inter ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hz2x, h⟩, mem_erase.mpr ⟨hz2x, hz2T2⟩⟩)
        have hz1_not_T2 : z₁ ∉ T₂.1 := fun h => by
          have hz1x : z₁ ≠ x := fun e => hxZ (e ▸ hz1Z)
          exact notMem_empty z₁ (hT12_inter ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hz1x, hz1T1⟩, mem_erase.mpr ⟨hz1x, h⟩⟩)
        have hd1 := hdeg_ge5 z₁ hz1Z T₁ hT1c hT1x hz1T1 (fun w hwT1 _ hwz1 hwZ => by
          rcases (show w = z₁ ∨ w = z₂ by simpa [hZe] using hwZ) with rfl | rfl
          · exact hwz1 rfl
          · exact hz2_not_T1 hwT1)
        have hd2 := hdeg_ge5 z₂ hz2Z T₂ hT2c hT2x hz2T2 (fun w hwT2 _ hwz2 hwZ => by
          rcases (show w = z₁ ∨ w = z₂ by simpa [hZe] using hwZ) with rfl | rfl
          · exact hz1_not_T2 hwT2
          · exact hwz2 rfl)
        have hS1_eq : (nb E z₁ ∩ Y) ∪ Py1 = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPy1Y)
          (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy1D.symm), hPy1c, hY]; omega)
        have hS2_eq : (nb E z₂ ∩ Y) ∪ Py2 = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPy2Y)
          (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy2D.symm), hPy2c, hY]; omega)
        -- i₂ ∉ used z₁ (since tc z₁ = {i₁}, pc z₁ ⊆ F) and i₁ ∉ used z₂!
        have hi2_not_z1 : i₂ ∉ used c A z₁ := by
          have htc1 : tc c z₁ = {i₁} := (eq_of_subset_of_card_le
            (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨T₁, hz1T1, rfl⟩)
            (by rw [tc_card hc, card_singleton]; exact htd1)).symm
          have hpc_disj : Disjoint (pc A z₁) (used c A x) := by
            rw [disjoint_left]; intro j hj hjx
            obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
            have heq : pz z₁ = ai A z₁ := eq_of_subset_of_card_le
              (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
              (by rw [h1p2]; exact hac1.le)
            have hqm : q ∈ pz z₁ := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
            exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
          intro hm; rcases mem_union.mp hm with ht | hp
          · rw [htc1, mem_singleton] at ht; exact hi12 ht.symm
          · exact disjoint_left.mp hpc_disj hp (by simp [husedx_eq])
        have hi1_not_z2 : i₁ ∉ used c A z₂ := by
          have htc2 : tc c z₂ = {i₂} := (eq_of_subset_of_card_le
            (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨T₂, hz2T2, rfl⟩)
            (by rw [tc_card hc, card_singleton]; exact htd2)).symm
          have hpc_disj : Disjoint (pc A z₂) (used c A x) := by
            rw [disjoint_left]; intro j hj hjx
            obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
            have heq : pz z₂ = ai A z₂ := eq_of_subset_of_card_le
              (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
              (by rw [h2p2]; exact hac2.le)
            have hqm : q ∈ pz z₂ := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
            exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
          intro hm; rcases mem_union.mp hm with ht | hp
          · rw [htc2, mem_singleton] at ht; exact hi12 ht
          · exact disjoint_left.mp hpc_disj hp (by simp [husedx_eq])
        have hall6 : ∀ y ∈ Y, 6 ≤ (used c A y).card := fun y hy => by
          have huniv : used c A y = univ := eq_univ_of_forall fun j => by
            by_cases hj1 : j = i₁
            · subst j; exact hPy2U y (hS2_eq.symm ▸ hy) (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hi1_not_z2⟩))
            · by_cases hj2 : j = i₂
              · subst j; exact hPy1U y (hS1_eq.symm ▸ hy) (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hi2_not_z1⟩))
              · exact hPy1U y (hS1_eq.symm ▸ hy) (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, by simp [husedx_eq, hj1, hj2]⟩))
          rw [huniv, card_univ, Fintype.card_fin]
        have hcb := hcross_bound Y (Subset.refl Y) 6 (by omega) hall6
        rw [hZe, sum_pair h12, hY] at hcb; omega
      -- Helper: if Z = {a₁, a₂} = Ta \ {x}, then Tb' (2nd block of c Tb) ⊆ Y (hits Y in ≥ 3) and Ta' hits Y in ≥ 2 ⇒ sU ≥ 5 ⇒ 8 + 5 + 6 = 19 > 18!
      have hkill_same (Ta Tb : ↑(Triples M)) (hTaTb : Ta ≠ Tb)
          (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
          (hZ_sub_Ta : Z ⊆ Ta.1) : False := by
        have haTa : a ∈ Ta.1 := hZ_sub_Ta haZ
        have hbTa : b ∈ Ta.1 := hZ_sub_Ta hbZ
        have hcsz_a : 2 ≤ csz c (c Ta) := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcsz_b : 2 ≤ csz c (c Tb) := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hTa_in : Ta ∈ cblk c (c Ta) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        have hTb_in : Tb ∈ cblk c (c Tb) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        obtain ⟨Ta', hTa'm⟩ := card_pos.mp (show 0 < ((cblk c (c Ta)).erase Ta).card by
          rw [card_erase_of_mem hTa_in]; change 0 < csz c (c Ta) - 1; omega)
        obtain ⟨Tb', hTb'm⟩ := card_pos.mp (show 0 < ((cblk c (c Tb)).erase Tb).card by
          rw [card_erase_of_mem hTb_in]; change 0 < csz c (c Tb) - 1; omega)
        have hTa'_ne : Ta' ≠ Ta := (mem_erase.mp hTa'm).1
        have hcTa' : c Ta' = c Ta := (mem_filter.mp (mem_erase.mp hTa'm).2).2
        have hTb'_ne : Tb' ≠ Tb := (mem_erase.mp hTb'm).1
        have hcTb' : c Tb' = c Tb := (mem_filter.mp (mem_erase.mp hTb'm).2).2
        have hTa'U : Ta' ∈ U := mem_filter.mpr ⟨mem_attach _ _, by
          rw [hcTa']; rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [husedx_eq, i₁, i₂]⟩
        have hTb'U : Tb' ∈ U := mem_filter.mpr ⟨mem_attach _ _, by
          rw [hcTb']; rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [husedx_eq, i₁, i₂]⟩
        have hTa'neTb' : Ta' ≠ Tb' := fun e => by
          have : c Ta = c Tb := hcTa'.symm.trans (e ▸ hcTb')
          rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi12 this
          · exact hi12 this.symm
        -- Ta' is disjoint from Ta = {x, a, b}, and |Ta' ∩ Tb| ≤ 1 (linearity!), so |Ta' ∩ Y| ≥ 2!
        have hTa'_Y : 2 ≤ (Ta'.1 ∩ Y).card := by
          have hdisj_Ta : Disjoint Ta'.1 Ta.1 := by
            rw [disjoint_left]; intro w hw1 hw2
            exact hc Ta' Ta hTa'_ne ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ hcTa'
          have hsub : Ta'.1 \ Y ⊆ Ta'.1 ∩ Tb.1 := fun w hw => by
            obtain ⟨hwTa', hwY⟩ := mem_sdiff.mp hw
            have hwx : w ≠ x := fun e => disjoint_left.mp hdisj_Ta hwTa' (e ▸ by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
            rw [hWeq] at hwW
            refine mem_inter.mpr ⟨hwTa', ?_⟩
            rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hwW) with rfl | rfl | rfl | rfl
              · exact (disjoint_left.mp hdisj_Ta hwTa' (by simp [hT1eq])).elim
              · exact (disjoint_left.mp hdisj_Ta hwTa' (by simp [hT1eq])).elim
              · simp [hT2eq]
              · simp [hT2eq]
            · rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hwW) with rfl | rfl | rfl | rfl
              · simp [hT1eq]
              · simp [hT1eq]
              · exact (disjoint_left.mp hdisj_Ta hwTa' (by simp [hT2eq])).elim
              · exact (disjoint_left.mp hdisj_Ta hwTa' (by simp [hT2eq])).elim
          have hTa'neTb : Ta' ≠ Tb := fun e => by
            have : c Ta = c Tb := hcTa'.symm.trans (e ▸ rfl)
            rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hi12 this
            · exact hi12 this.symm
          have hlin := QuadFrame.linear hL Ta'.1 (QuadCore.subset hM (mem_filter.mp Ta'.2).1)
            Tb.1 (QuadCore.subset hM (mem_filter.mp Tb.2).1) (fun e => hTa'neTb (Subtype.ext e))
          have hsp := card_sdiff_add_card_inter Ta'.1 Y
          have h3 : 3 ≤ Ta'.1.card := (mem_filter.mp Ta'.2).2
          have hle := (card_le_card hsub).trans hlin
          omega
        -- Tb' is disjoint from Tb (same color), and avoids a, b (since td a ≤ 1, td b ≤ 1 and a, b ∈ Ta ≠ Tb'!) ⇒ Tb' ⊆ Y, |Tb' ∩ Y| ≥ 3!
        have hTb'_Y : 3 ≤ (Tb'.1 ∩ Y).card := by
          have hdisj_Tb : Disjoint Tb'.1 Tb.1 := by
            rw [disjoint_left]; intro w hw1 hw2
            exact hc Tb' Tb hTb'_ne ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ hcTb'
          have hTb'neTa : Tb' ≠ Ta := fun e => by
            have : c Tb = c Ta := hcTb'.symm.trans (e ▸ rfl)
            rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hi12 this.symm
            · exact hi12 this
          have hnot_z (z : V) (hzTa : z ∈ Ta.1) (htdz : td M z ≤ 1) : z ∉ Tb'.1 := fun hzTb' => by
            have hsub : ({Ta, Tb'} : Finset ↑(Triples M)) ⊆ ti (M := M) z := fun t ht => by
              rcases (show t = Ta ∨ t = Tb' by simpa using ht) with rfl | rfl
              · exact mem_filter.mpr ⟨mem_attach _ _, hzTa⟩
              · exact mem_filter.mpr ⟨mem_attach _ _, hzTb'⟩
            have h2 := card_le_card hsub; rw [card_pair hTb'neTa.symm, ti_card] at h2; omega
          have hsub : Tb'.1 ⊆ Y := fun w hw => by
            by_contra hwY
            have hwx : w ≠ x := fun e => disjoint_left.mp hdisj_Tb hw (e ▸ by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
            have hwTa : w ∈ Ta.1 := by
              rw [hWeq] at hwW
              rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hwW) with rfl | rfl | rfl | rfl
                · simp [hT1eq]
                · simp [hT1eq]
                · exact (disjoint_left.mp hdisj_Tb hw (by simp [hT2eq])).elim
                · exact (disjoint_left.mp hdisj_Tb hw (by simp [hT2eq])).elim
              · rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hwW) with rfl | rfl | rfl | rfl
                · exact (disjoint_left.mp hdisj_Tb hw (by simp [hT1eq])).elim
                · exact (disjoint_left.mp hdisj_Tb hw (by simp [hT1eq])).elim
                · simp [hT2eq]
                · simp [hT2eq]
            have hTa_eq3 : Ta.1 = {x, a, b} := by
              have hax : a ≠ x := fun e => hxZ (e ▸ haZ)
              have hbx' : b ≠ x := fun e => hxZ (e ▸ hbZ)
              have hsub3 : ({x, a, b} : B) ⊆ Ta.1 := fun t ht => by
                rcases (show t = x ∨ t = a ∨ t = b by simpa using ht) with rfl | rfl | rfl
                · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                · exact haTa
                · exact hbTa
              have hTc : Ta.1.card = 3 := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              exact (eq_of_subset_of_card_le hsub3 (by rw [hTc]; simp [card_insert_of_notMem, hax.symm, hbx'.symm, hab])).symm
            rw [hTa_eq3] at hwTa
            rcases (show w = x ∨ w = a ∨ w = b by simpa using hwTa) with rfl | rfl | rfl
            · exact hwx rfl
            · exact hnot_z w haTa htda hw
            · exact hnot_z w hbTa htdb hw
          rw [inter_eq_left.mpr hsub]; exact (mem_filter.mp Tb'.2).2
        have hsU5 : 5 ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
          have hsub : ({Ta', Tb'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
            rcases (show t = Ta' ∨ t = Tb' by simpa using ht) with rfl | rfl <;> assumption
          calc 5 ≤ (Ta'.1 ∩ Y).card + (Tb'.1 ∩ Y).card := by omega
            _ = ∑ b ∈ ({Ta', Tb'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTa'neTb']
            _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have hSa_ge6 : 6 ≤ ((nb E a ∩ Y) ∪ Pya).card := by
          rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPyaD.symm), hPyac]
          have := hdegY_lb a haZ; omega
        have h5 := hpz2_five haZ hpz_both.1
        have hcb := hcross_bound ((nb E a ∩ Y) ∪ Pya) (union_subset inter_subset_right hPyaY) 5 (by omega)
          (fun y hy => h5.trans (card_le_card (hPyaU y hy)))
        have he8 : 8 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
          rw [hZeq, sum_pair hab]; have := hdegY_lb a haZ; have := hdegY_lb b hbZ; omega
        omega
      -- Dispatch on which blocks a, b belong to!
      have ha_in : a ∈ T₁.1 ∨ a ∈ T₂.1 := by
        have hw := hzW haZ; rw [hWeq] at hw
        rcases (show a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂ by simpa using hw) with rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
      have hb_in : b ∈ T₁.1 ∨ b ∈ T₂.1 := by
        have hw := hzW hbZ; rw [hWeq] at hw
        rcases (show b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂ by simpa using hw) with rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
      rcases ha_in with ha1 | ha2 <;> rcases hb_in with hb1 | hb2
      · exact hkill_same T₁ T₂ hT12 (Or.inl ⟨rfl, rfl⟩) (by
          intro z hz; rcases (show z = a ∨ z = b by simpa [hZeq] using hz) with rfl | rfl <;> assumption)
      · exact hkill_cross a b hab hZeq ha1 hb2
      · exact hkill_cross b a hab.symm (by rw [hZeq]; exact pair_comm a b) hb1 ha2
      · exact hkill_same T₂ T₁ hT12.symm (Or.inr ⟨rfl, rfl⟩) (by
          intro z hz; rcases (show z = a ∨ z = b by simpa [hZeq] using hz) with rfl | rfl <;> assumption)
  · -- Subcase C2: ac A x = 1, td M x = 1, pd M x = 8!
    have hax1 : ac A x = 1 := by omega
    have htx1 : td M x = 1 := by rw [used_card hc hA] at hux_eq2; omega
    have hdx8 : pd M x = 8 := by omega
    obtain ⟨p₀, hp₀eq⟩ := card_eq_one.mp (show (ai A x).card = 1 from hax1)
    have hp₀m : p₀ ∈ ai A x := hp₀eq ▸ mem_singleton_self p₀
    have hp₀A : p₀ ∈ A := (mem_filter.mp hp₀m).1
    have hxp₀ : x ∈ p₀.1 := (mem_filter.mp hp₀m).2
    obtain ⟨w₀, hw₀x, hp₀1⟩ := ends (pair2 (hA.1 p₀ hp₀A).1) hxp₀
    have hp₀A' : (({x, w₀} : B), p₀.2) ∈ A := by simpa [← hp₀1] using hp₀A
    obtain ⟨Tx, hTxeq⟩ := card_eq_one.mp (show (ti (M := M) x).card = 1 by rw [ti_card, htx1])
    have hTxm : Tx ∈ ti (M := M) x := hTxeq ▸ mem_singleton_self Tx
    have hTxx : x ∈ Tx.1 := (mem_filter.mp hTxm).2
    set j₀ := p₀.2; set i₀ := c Tx
    have hj0i0 : j₀ ≠ i₀ := fun h => disjoint_left.mp ((hA.1 p₀ hp₀A).2 Tx h.symm) hTxx hxp₀
    have husedx_eq : used c A x = {j₀, i₀} := by
      have hsub : ({j₀, i₀} : Finset I) ⊆ used c A x := by
        intro j hj; rcases (show j = j₀ ∨ j = i₀ by simpa using hj) with rfl | rfl
        · exact mem_union_right _ (mem_pc.mpr ⟨p₀, hp₀A, hxp₀, rfl⟩)
        · exact mem_union_left _ (mem_tc.mpr ⟨Tx, hTxx, rfl⟩)
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hj0i0, hux_eq2])).symm
    have hw0W : w₀ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
      simp only [mem_insert, hw₀x, false_or]
      intro h; exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨_, hp₀A', rfl⟩)⟩
    have hw0_not_Tx : w₀ ∉ Tx.1 := fun h =>
      lin_disj_pair_triple hL hM hw₀x.symm hTxx h (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
    have hTx_subW : Tx.1.erase x ⊆ W.erase w₀ := fun u hu => by
      obtain ⟨hux, huTx⟩ := mem_erase.mp hu
      have huw0 : u ≠ w₀ := fun e => hw0_not_Tx (e ▸ huTx)
      have huW : u ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
        simp only [mem_insert, hux, false_or]
        intro h; exact lin_disj_pair_triple hL hM hux.symm hTxx huTx (mem_sdiff.mp (mem_nb.mp h)).1⟩
      exact mem_erase.mpr ⟨huw0, huW⟩
    -- (pz w₀).card ≤ 1 because ({x, w₀}, j₀) ∈ ai A w₀ has j₀ ∈ used x!
    have hpzw0_le1 : (pz w₀).card ≤ 1 := by
      by_cases hw : w₀ ∈ Z
      · have hsub : insert (({x, w₀} : B), j₀) (pz w₀) ⊆ ai A w₀ := fun q hq => by
          rcases mem_insert.mp hq with rfl | hq
          · exact mem_filter.mpr ⟨hp₀A', by simp⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hnot : (({x, w₀} : B), j₀) ∉ pz w₀ := fun h =>
          (mem_filter.mp (mem_filter.mp h).1).2.1 (by simp [husedx_eq])
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle
        have := (hpz_bounds w₀ hw).2.2.1; change (pz w₀).card + 1 ≤ ac A w₀ at hle; omega
      · have hemp : pz w₀ = ∅ := by
          ext p; simp only [pz, mem_filter, notMem_empty, iff_false, not_and]
          intro hp hwp
          have hwY : w₀ ∉ Y := fun h => (mem_sdiff.mp hw0W).2 (mem_insert_of_mem h)
          exact hw (mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hwp, hwY⟩⟩)
        rw [hemp, card_empty]; omega
    -- Obtain a block T₀ of color j₀ (since csz j₀ ≥ 1)!
    have hcsz_j0 : 1 ≤ csz c j₀ := hcsz_pos_used j₀ (by simp [husedx_eq])
    have hcsz_i0 : 1 ≤ csz c i₀ := hcsz_pos_used i₀ (by simp [husedx_eq])
    obtain ⟨T₀, hT₀m⟩ := card_pos.mp (show 0 < (cblk c j₀).card from hcsz_j0)
    have hcT₀ : c T₀ = j₀ := (mem_filter.mp hT₀m).2
    have hT₀_disj : Disjoint T₀.1 {x, w₀} := (hA.1 _ hp₀A').2 T₀ hcT₀
    have hT₀_ne_Tx : T₀ ≠ Tx := fun e => hj0i0 (hcT₀.symm.trans (e ▸ rfl))
    have hT₀U : T₀ ∈ U := mem_filter.mpr ⟨mem_attach _ _, by rw [hcT₀]; simp [husedx_eq]⟩
    -- Split by Tx.1.card = 4 vs Tx.1.card = 3!
    have hTx_34 : Tx.1.card = 3 ∨ Tx.1.card = 4 := by
      have h3 : 3 ≤ Tx.1.card := (mem_filter.mp Tx.2).2
      have h4 : Tx.1.card ≤ 4 := QuadFrame.maxSize hL Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1)
      omega
    rcases hTx_34 with hTx3 | hTx4
    · -- Case |Tx| = 3: Tx = {x, u₁, u₂}, W = {w₀, u₁, u₂, u₃}
      obtain ⟨u₁, u₂, hu12, hTxer⟩ := card_eq_two.mp (show (Tx.1.erase x).card = 2 by rw [card_erase_of_mem hTxx, hTx3])
      have hTxeq3 : Tx.1 = {x, u₁, u₂} := by rw [← insert_erase hTxx, hTxer]
      have hu1W : u₁ ∈ W := (mem_erase.mp (hTx_subW (hTxer ▸ mem_insert_self u₁ {u₂}))).2
      have hu2W : u₂ ∈ W := (mem_erase.mp (hTx_subW (hTxer ▸ mem_insert_of_mem (mem_singleton_self u₂)))).2
      have hu1w0 : u₁ ≠ w₀ := (mem_erase.mp (hTx_subW (hTxer ▸ mem_insert_self u₁ {u₂}))).1
      have hu2w0 : u₂ ≠ w₀ := (mem_erase.mp (hTx_subW (hTxer ▸ mem_insert_of_mem (mem_singleton_self u₂)))).1
      obtain ⟨u₃, hu3eq⟩ := card_eq_one.mp (show (((W.erase w₀).erase u₁).erase u₂).card = 1 by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, mem_erase.mpr ⟨hu2w0, hu2W⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hu1w0, hu1W⟩), card_erase_of_mem hw0W, hW])
      have hu3m := hu3eq ▸ mem_singleton_self u₃
      have hu3u2 : u₃ ≠ u₂ := (mem_erase.mp hu3m).1
      have hu3u1 : u₃ ≠ u₁ := (mem_erase.mp (mem_erase.mp hu3m).2).1
      have hu3w0 : u₃ ≠ w₀ := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu3m).2).2).1
      have hu3W : u₃ ∈ W := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu3m).2).2).2
      have hWeq : W = {w₀, u₁, u₂, u₃} := by
        have hsub : ({w₀, u₁, u₂, u₃} : B) ⊆ W := fun z hz => by
          rcases (show z = w₀ ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ by simpa using hz) with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({w₀, u₁, u₂, u₃} : B).card = 4 := by
          simp [card_insert_of_notMem, hu1w0.symm, hu2w0.symm, hu3w0.symm, hu12, hu3u1.symm, hu3u2.symm]
        exact (eq_of_subset_of_card_le hsub (by rw [hW, hc4])).symm
      -- R.card ≤ 10 (if csz i₀ = 1 then R.card ≤ 8; else csz i₀ ≥ 2, csz j₀ ≥ 1 ⇒ R.card ≤ 10)!
      have hR_le10 : R.card ≤ 10 ∧ (9 ≤ R.card → 2 ≤ csz c i₀) := by
        have hsumR := card_R_eq_sum_csz c A x
        change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
        by_cases h1 : csz c i₀ = 1
        · have hle8 : R.card ≤ 8 := by
            calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
              _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum fun j hj =>
                  pigeonhole_triple_not_size3 hc hbal hTxx hTx3 h1 (fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h))
              _ = 8 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux_eq2]
          omega
        · have htot := sum_csz_eq c
          have hlc := large_count hL hM
          have hsplit : ∑ j : I, csz c j =
              csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
            rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
          omega
      -- |T₀ ∩ Y| ≥ 1 (since T₀ avoids x, w₀ and |T₀ ∩ {u₁, u₂}| ≤ 1)!
      have hT₀_Y1 : 1 ≤ (T₀.1 ∩ Y).card := by
        have hlin := QuadFrame.linear hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
          Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT₀_ne_Tx (Subtype.ext e))
        have hsub : T₀.1 \ Y ⊆ (T₀.1 ∩ Tx.1) ∪ {u₃} := fun w hw => by
          obtain ⟨hwT0, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT0 (by simp [e])
          have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT0 (by simp [e])
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          rw [hWeq] at hwW
          rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
          · exact (hww0 rfl).elim
          · exact mem_union_left _ (mem_inter.mpr ⟨hwT0, by simp [hTxeq3]⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hwT0, by simp [hTxeq3]⟩)
          · exact mem_union_right _ (mem_singleton_self _)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_singleton] at hle
        have hsp := card_sdiff_add_card_inter T₀.1 Y
        have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2
        omega
      -- Subcase R.card ≤ 8 ⇒ P.card ≥ 6 ⇒ Z.card = 3, P.card = 6, Z = {u₁, u₂, u₃}, e_E ≥ 15 while hcross_bound gives e_E ≤ 12!
      by_cases hR8 : R.card ≤ 8
      · have hP6 : P.card = 6 := by omega
        have hZ3 : Z.card = 3 := by
          have hle : P.card ≤ Z.card * 2 := by
            calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
              _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
              _ = Z.card * 2 := by simp [smul_eq_mul]
          omega
        obtain ⟨z₂, hz₂Z, hz₂p2⟩ : ∃ z ∈ Z, (pz z).card = 2 := by
          by_contra! hall
          have hle : P.card ≤ 3 := by
            calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
              _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hpz_bounds z hz; have := hall z hz; omega
              _ = 3 := by rw [sum_const, smul_eq_mul, hZ3, mul_one]
          omega
        obtain ⟨_, _, _, _, Py2, hPy2Y, hPy2D, hPy2c, hPy2U⟩ := hpz2_props hz₂Z hz₂p2
        have hS2_eq : (nb E z₂ ∩ Y) ∪ Py2 = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPy2Y)
          (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy2D.symm), hPy2c, hY]
              have := hdegY_lb z₂ hz₂Z; omega)
        have h5 := hpz2_five hz₂Z hz₂p2
        have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
          (fun y hy => h5.trans (card_le_card (hPy2U y (hS2_eq.symm ▸ hy))))
        have hsU1 : 1 ≤ ∑ b ∈ U, (b.1 ∩ Y).card :=
          hT₀_Y1.trans (single_le_sum (f := fun b : ↑(Triples M) => (b.1 ∩ Y).card) (fun _ _ => Nat.zero_le _) hT₀U)
        have he15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
          calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
            _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
        rw [hY] at hcb; omega
      · -- R.card ∈ {9, 10}: csz i₀ ≥ 2, so 2nd block Tx' of color i₀ exists, disjoint from Tx = {x, u₁, u₂}!
        have hR9 : 9 ≤ R.card := by omega
        have hcsz_i0_2 : 2 ≤ csz c i₀ := hR_le10.2 hR9
        have hTx_in : Tx ∈ cblk c i₀ := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        obtain ⟨Tx', hTx'm⟩ := card_pos.mp (show 0 < ((cblk c i₀).erase Tx).card by
          rw [card_erase_of_mem hTx_in]; change 0 < csz c i₀ - 1; omega)
        have hTx'_ne : Tx' ≠ Tx := (mem_erase.mp hTx'm).1
        have hcTx' : c Tx' = i₀ := (mem_filter.mp (mem_erase.mp hTx'm).2).2
        have hTx'U : Tx' ∈ U := mem_filter.mpr ⟨mem_attach _ _, by rw [hcTx']; simp [husedx_eq]⟩
        have hTx'_ne_T₀ : Tx' ≠ T₀ := fun e => hj0i0 (hcT₀.symm.trans (e ▸ hcTx'))
        have hTx'_disj : Disjoint Tx'.1 Tx.1 := disjoint_left.mpr fun w hw1 hw2 =>
          hc Tx' Tx hTx'_ne ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ hcTx'
        have hTx'_Y1 : 1 ≤ (Tx'.1 ∩ Y).card := by
          have hsub : Tx'.1 \ Y ⊆ {w₀, u₃} := fun w hw => by
            obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
            have hwx : w ≠ x := fun e => disjoint_left.mp hTx'_disj hwT (e ▸ hTxx)
            have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
            rw [hWeq] at hwW
            rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
            · simp
            · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
            · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
            · simp
          have hle := (card_le_card hsub).trans (card_insert_le _ _)
          rw [card_singleton] at hle
          have hsp := card_sdiff_add_card_inter Tx'.1 Y
          have h3 : 3 ≤ Tx'.1.card := (mem_filter.mp Tx'.2).2
          omega
        have hsU2 : 2 ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
          have hsub : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
            rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl <;> assumption
          calc 2 ≤ (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card := by omega
            _ = ∑ b ∈ ({T₀, Tx'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTx'_ne_T₀.symm]
            _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have hP_ge3 : 3 ≤ P.card := by omega
        have hZ_ge2 : 2 ≤ Z.card := by
          have hle : P.card ≤ Z.card * 2 := by
            calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
              _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
              _ = Z.card * 2 := by simp [smul_eq_mul]
          omega
        by_cases hZ3 : Z.card = 3
        · -- Z.card = 3: if ∃ z with pz = 2 then e_E ≥ 15 while hcross_bound gives e_E ≤ 11;
          -- else pz = 1 for all 3 (P.card = 3): e_E ≥ 15, sU ≥ 2, so hcross_bound gives ALL y ∈ Y have |used y| = 4 ⇒ sU = 0!
          by_cases hex2 : ∃ z ∈ Z, (pz z).card = 2
          · obtain ⟨z₂, hz₂Z, hz₂p2⟩ := hex2
            obtain ⟨_, _, _, _, Py2, hPy2Y, hPy2D, hPy2c, hPy2U⟩ := hpz2_props hz₂Z hz₂p2
            have hS2_eq : (nb E z₂ ∩ Y) ∪ Py2 = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPy2Y)
              (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy2D.symm), hPy2c, hY]
                  have := hdegY_lb z₂ hz₂Z; omega)
            have h5 := hpz2_five hz₂Z hz₂p2
            have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
              (fun y hy => h5.trans (card_le_card (hPy2U y (hS2_eq.symm ▸ hy))))
            have he15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
              calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
                _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
            rw [hY] at hcb; omega
          · push Not at hex2
            have hP3 : P.card = 3 := by
              have hle : P.card ≤ 3 := by
                calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
                  _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hpz_bounds z hz; have := hex2 z hz; omega
                  _ = 3 := by rw [sum_const, smul_eq_mul, hZ3, mul_one]
              omega
            -- Pick y₀ ∈ T₀.1 ∩ Y: then j₀ ∈ tc c y₀ ⊆ used c A y₀, so |used c A y₀| ≥ 5!
            obtain ⟨y₀, hy₀⟩ := card_pos.mp hT₀_Y1
            obtain ⟨hy₀T, hy₀Y⟩ := mem_inter.mp hy₀
            have hy₀5 : 5 ≤ (used c A y₀).card := by
              have hsub : insert j₀ ((univ : Finset I) \ used c A x) ⊆ used c A y₀ := by
                intro j hj; rcases mem_insert.mp hj with rfl | hjF
                · exact mem_union_left _ (mem_tc.mpr ⟨T₀, hy₀T, hcT₀⟩)
                · have hun := hfull y₀ hy₀Y
                  have hm : j ∈ used c A x ∪ used c A y₀ := by rw [hun]; exact mem_univ j
                  exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hjF).2
              have hj₀not : j₀ ∉ (univ : Finset I) \ used c A x := fun h =>
                (mem_sdiff.mp h).2 (by simp [husedx_eq])
              have hle := card_le_card hsub
              rw [card_insert_of_notMem hj₀not, card_sdiff_of_subset (subset_univ _), card_univ,
                Fintype.card_fin, hux_eq2] at hle
              exact hle
            have hcb := hcross_bound {y₀} (singleton_subset_iff.mpr hy₀Y) 5 (by omega)
              (fun y hy => by rw [mem_singleton.mp hy]; exact hy₀5)
            have he15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
              calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
                _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
            rw [card_singleton] at hcb; omega
        · -- Z.card = 2, P.card ∈ {3, 4}, R.card ∈ {9, 10}!
          have hZ2 : Z.card = 2 := by omega
          obtain ⟨a, b, hab, hZeq⟩ := card_eq_two.mp hZ2
          have haZ : a ∈ Z := hZeq ▸ mem_insert_self a {b}
          have hbZ : b ∈ Z := hZeq ▸ mem_insert_of_mem (mem_singleton_self b)
          -- Helper: if u ∈ Z ∩ {u₁, u₂} and its twin is NOT in Z, then |nb E u ∩ Y| ≥ 5!
          have hdeg_twin_out (u tw : V) (huZ : u ∈ Z) (htwW : tw ∈ W) (htwZ : tw ∉ Z)
              (hutw : u ≠ tw) (huTx : u ∈ Tx.1) (htwTx : tw ∈ Tx.1) : 5 ≤ (nb E u ∩ Y).card := by
            have hsub : nb E u \ Y ⊆ (W \ Z).erase tw := fun w hw => by
              obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
              have hwx : w ≠ x := fun e => by
                subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY huZ (mem_nb.mpr h)
              have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
              have hwZ : w ∉ Z := fun h => hZind u w huZ h (mem_nb.mp hwe)
              have hwtw : w ≠ tw := fun e =>
                lin_disj_pair_triple hL hM hutw huTx htwTx (e ▸ (mem_sdiff.mp (mem_nb.mp hwe)).1)
              exact mem_erase.mpr ⟨hwtw, mem_sdiff.mpr ⟨hwW, hwZ⟩⟩
            have hsp := card_sdiff_add_card_inter (nb E u) Y
            rw [nb_card hrem2] at hsp; change (nb E u \ Y).card + (nb E u ∩ Y).card = rdeg M A u at hsp
            have hle := card_le_card hsub
            rw [card_erase_of_mem (mem_sdiff.mpr ⟨htwW, htwZ⟩), card_sdiff_of_subset hzW, hW, hZ2] at hle
            have hru := (hpz_bounds u huZ).2.2.2
            omega
          -- Case split on Z = {u₁, u₂}, Z = {w₀, u₃}, or Z hits exactly one of {u₁, u₂}!
          by_cases hZ_u12 : Z = {u₁, u₂}
          · -- Z = {u₁, u₂}: P.card = 4, R.card = 9, both u₁, u₂ have td = 1 (only Tx)!
            -- ALL m_M - 1 blocks other than Tx lie inside V9 = univ \ {x, u₁, u₂} (9 vertices, 36 pairs)!
            have hu1Z : u₁ ∈ Z := hZ_u12 ▸ mem_insert_self u₁ {u₂}
            have hu2Z : u₂ ∈ Z := hZ_u12 ▸ mem_insert_of_mem (mem_singleton_self u₂)
            have hP4 : P.card = 4 := by
              have hle : P.card ≤ 4 := by
                calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
                  _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
                  _ = 4 := by rw [sum_const, smul_eq_mul, hZ2]
              by_contra hne
              have hP3 : P.card = 3 := by omega
              -- If P.card = 3, then R.card = 10, one of u₁, u₂ has pz = 2 (hits ≥ 6 of Y with |used| ≥ 5),
              -- and T₀ avoids u₁ or u₂? Wait: for P.card = 3, e_E ≥ 8, sU ≥ 2, |S| ≥ 6 ⇒ 8 + 2 + 6 = 16 ≤ 14 + 3 = 17!
              -- Wait: if P.card = 3 and R.card = 10, then m_M = 13 (csz i₀ ≥ 2, csz j₀ ≥ 1)!
              -- AND at least one of u₁, u₂ (say z₂) has pz = 2 ⇒ td z₂ = 1, so z₂ ∉ T₀!
              -- Wait: check if the other one has pz = 1: still R.card = 10 ⇒ R_Y_sum ≥ 25,
              -- while 2 * R_Y_sum ≤ 21 + 3 * 10 = 51 ⇒ R_Y_sum = 25!
              -- Even simpler: let z₂ ∈ {u₁, u₂} have pz = 2; its twin has pd ≥ 7, so td ≤ 2!
              -- Actually let's handle P.card = 3 right here via ∑ td(v) ≥ 3 * 13 = 39!
              obtain ⟨z₂, z₁, h12, hZe, hz₂p2⟩ : ∃ z₂ z₁, z₂ ≠ z₁ ∧ Z = {z₂, z₁} ∧ (pz z₂).card = 2 := by
                have hs := hpz_sum; rw [hZ_u12, sum_pair hu12] at hs
                have h1 := hpz_bounds u₁ hu1Z; have h2 := hpz_bounds u₂ hu2Z
                by_cases h : (pz u₁).card = 2
                · exact ⟨u₁, u₂, hu12, hZ_u12, h⟩
                · exact ⟨u₂, u₁, hu12.symm, by rw [hZ_u12, pair_comm], by omega⟩
              have hz₂Z : z₂ ∈ Z := hZe ▸ mem_insert_self z₂ {z₁}
              have hz₁Z : z₁ ∈ Z := hZe ▸ mem_insert_of_mem (mem_singleton_self z₁)
              obtain ⟨hacz2, hrz2, _, htdz2, Py2, hPy2Y, hPy2D, hPy2c, hPy2U⟩ := hpz2_props hz₂Z hz₂p2
              have hS2_ge6 : 6 ≤ ((nb E z₂ ∩ Y) ∪ Py2).card := by
                rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy2D.symm), hPy2c]
                have := hdegY_lb z₂ hz₂Z; omega
              have h5 := hpz2_five hz₂Z hz₂p2
              have hcb := hcross_bound ((nb E z₂ ∩ Y) ∪ Py2) (union_subset inter_subset_right hPy2Y) 5 (by omega)
                (fun y hy => h5.trans (card_le_card (hPy2U y hy)))
              have he8 : 8 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
                rw [hZe, sum_pair h12]; have := hdegY_lb z₂ hz₂Z; have := hdegY_lb z₁ hz₁Z; omega
              -- hcb gives e_E + sU + 6 ≤ 14 + 3 = 17 ⇒ e_E = 8, sU ≤ 3!
              -- And z₂ ∈ Tx, td z₂ = 1 ⇒ z₂ ∉ T₀!
              -- Wait: if z₁ ∈ T₀ then T₀ ∩ Tx = {z₁}, and if z₁ ∉ T₀ then T₀ ⊆ Y ∪ {u₃} ⇒ |T₀ ∩ Y| ≥ 2!
              -- Wait: in BOTH cases |T₀ ∩ Y| + |Tx' ∩ Y| ≤ 3, AND R.card = 10 ⇒ m_M = 13!
              have hR10 : R.card = 10 := by omega
              have hm13 : (Triples M).card = 13 := by
                have htot := sum_csz_eq c; have hlc := large_count hL hM
                have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                omega
              -- Clean proof via `no_almost_all_pairs_Y_covered`!
              -- hcb gives sU ≤ 3; since |Tx' ∩ Y| ≥ 1, |T₀ ∩ Y| ≤ 2!
              -- Meanwhile csz j₀ = 1, z₂ ∈ Tx with td z₂ = 1 ⇒ z₂ ∉ T₀ and j₀ ∉ used z₂!
              -- So T₀ \ Y ⊆ (W.erase w₀).erase z₂ (size 2), and Bok := ((W.erase w₀).erase z₂) \ T₀
              -- satisfies |T₀ ∩ Y| + |Bok| ≤ 3, contradicting |S₂| ≥ 6 with ≤ 1 pair of Pairs M inside Y!
              have hcj0_1 : csz c j₀ = 1 := by
                have htot := sum_csz_eq c; have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                omega
              have hT₀_Y_le2 : (T₀.1 ∩ Y).card ≤ 2 := by
                have hsub : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
                  rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl <;> assumption
                have hsU_ge : (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                  calc (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card
                      = ∑ b ∈ ({T₀, Tx'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTx'_ne_T₀.symm]
                    _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
                omega
              have hz2Tx : z₂ ∈ Tx.1 := by
                have : z₂ ∈ ({u₁, u₂} : B) := hZ_u12 ▸ hz₂Z
                rcases (show z₂ = u₁ ∨ z₂ = u₂ by simpa using this) with rfl | rfl <;> simp [hTxeq3]
              have hz2_not_T₀ : z₂ ∉ T₀.1 := fun h => by
                have hsub : ({Tx, T₀} : Finset ↑(Triples M)) ⊆ ti (M := M) z₂ := fun t ht => by
                  rcases (show t = Tx ∨ t = T₀ by simpa using ht) with rfl | rfl
                  · exact mem_filter.mpr ⟨mem_attach _ _, hz2Tx⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h⟩
                have h2 := card_le_card hsub; rw [card_pair hT₀_ne_Tx.symm, ti_card] at h2; omega
              have hj0_not_z2 : j₀ ∉ used c A z₂ := by
                have htc : tc c z₂ = {i₀} := (eq_of_subset_of_card_le
                  (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨Tx, hz2Tx, rfl⟩)
                  (by rw [tc_card hc, card_singleton]; exact htdz2)).symm
                have hpc_disj : Disjoint (pc A z₂) (used c A x) := by
                  rw [disjoint_left]; intro j hj hjx
                  obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
                  have heq : pz z₂ = ai A z₂ := eq_of_subset_of_card_le
                    (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
                    (by rw [hz₂p2]; exact hacz2.le)
                  have hqm : q ∈ pz z₂ := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
                  exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
                intro hm; rcases mem_union.mp hm with ht | hp
                · rw [htc, mem_singleton] at ht; exact hj0i0 ht
                · exact disjoint_left.mp hpc_disj hp (by simp [husedx_eq])
              have hzw0 : z₂ ≠ w₀ := fun e => by rw [e] at hz₂p2; omega
              let W2 : B := (W.erase w₀).erase z₂
              have hW2_card : W2.card = 2 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hzw0, hzW hz₂Z⟩), card_erase_of_mem hw0W, hW]
              have hT₀_out_sub : T₀.1 \ Y ⊆ W2 := fun w hw => by
                obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                have hwz2 : w ≠ z₂ := fun e => hz2_not_T₀ (e ▸ hwT)
                exact mem_erase.mpr ⟨hwz2, mem_erase.mpr ⟨hww0, mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩⟩⟩
              have hT₀_inter_W2 : W2 \ T₀.1 = W2 \ (T₀.1 \ Y) := by
                ext w; simp only [mem_sdiff, W2, mem_erase]
                constructor
                · rintro ⟨hw, hnot⟩; exact ⟨hw, fun h => hnot h.1⟩
                · rintro ⟨hw, hnot⟩
                  refine ⟨hw, fun hwT => hnot ⟨hwT, fun hwY => (mem_sdiff.mp hw.2.2).2 (mem_insert_of_mem hwY)⟩⟩
              have hcov_bok : ((cblk c j₀).biUnion (fun T => T.1 ∩ Y)).card + (W2 \ T₀.1).card ≤ 3 := by
                have heq : cblk c j₀ = {T₀} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hT₀m)
                  (by rw [card_singleton]; change csz c j₀ ≤ 1; omega)).symm
                rw [heq, singleton_biUnion, hT₀_inter_W2, card_sdiff_of_subset hT₀_out_sub, hW2_card]
                have hsp := card_sdiff_add_card_inter T₀.1 Y
                have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2
                omega
              exact no_almost_all_pairs_Y_covered hL hM hA hY hR10 (by omega)
                (union_subset inter_subset_right hPy2Y) hS2_ge6
                (fun y hy => hPy2U y hy (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hj0_not_z2⟩)))
                hcov_bok
                (fun p hpA hpj y hyp hyY v hvp hvy hvY => by
                  have hvx : v ≠ x := fun e => by
                    subst v
                    have hpeq : p = (({x, w₀} : B), j₀) := by
                      by_contra hne; exact disjoint_left.mp ((hA.2 p hpA _ hp₀A' hne).2 hpj) hvp (by simp)
                    have hy_in : y ∈ ({x, w₀} : B) := by rw [hpeq] at hyp; exact hyp
                    rcases (show y = x ∨ y = w₀ by simpa using hy_in) with rfl | rfl
                    · exact hxY hyY
                    · exact (mem_sdiff.mp hw0W).2 (mem_insert_of_mem hyY)
                  have hvw0 : v ≠ w₀ := fun e => by
                    subst v
                    have hpeq : p = (({x, w₀} : B), j₀) := by
                      by_contra hne; exact disjoint_left.mp ((hA.2 p hpA _ hp₀A' hne).2 hpj) hvp (by simp)
                    have hy_in : y ∈ ({x, w₀} : B) := by rw [hpeq] at hyp; exact hyp
                    rcases (show y = x ∨ y = w₀ by simpa using hy_in) with rfl | rfl
                    · exact hxY hyY
                    · exact (mem_sdiff.mp hw0W).2 (mem_insert_of_mem hyY)
                  have hvz2 : v ≠ z₂ := fun e => hj0_not_z2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpj⟩))
                  have hvT0 : v ∉ T₀.1 := fun hvT =>
                    disjoint_left.mp ((hA.1 p hpA).2 T₀ (hcT₀.trans hpj.symm)) hvT hvp
                  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz2, mem_erase.mpr ⟨hvw0,
                    mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩, hvT0⟩)
            -- Now P.card = 4, Z = {u₁, u₂}, both u₁, u₂ have pz = 2 ⇒ td u₁ = 1, td u₂ = 1!
            have hpz12 : (pz u₁).card = 2 ∧ (pz u₂).card = 2 := by
              have hs := hpz_sum; rw [hZ_u12, sum_pair hu12] at hs
              have h1 := hpz_bounds u₁ hu1Z; have h2 := hpz_bounds u₂ hu2Z; omega
            obtain ⟨hacu1, hru1, _, htdu1, Py1, hPy1Y, hPy1D, hPy1c, hPy1U⟩ := hpz2_props hu1Z hpz12.1
            obtain ⟨_, _, _, htdu2, _⟩ := hpz2_props hu2Z hpz12.2
            -- ALL blocks in K = (Triples M).attach.erase Tx are subsets of V9 = Y ∪ {w₀, u₃} (size 9)!
            let V9 : B := (univ : B) \ {x, u₁, u₂}
            let K := (Triples M).attach.erase Tx
            have hV9_card : V9.card = 9 := by
              have hsub : ({x, u₁, u₂} : B) ⊆ univ := subset_univ _
              have hu1x : u₁ ≠ x := fun e => hxZ (e ▸ hu1Z)
              have hu2x : u₂ ≠ x := fun e => hxZ (e ▸ hu2Z)
              rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin]
              simp [card_insert_of_notMem, hu1x.symm, hu2x.symm, hu12]
            have hK_sub_V9 : ∀ b ∈ K, b.1 ⊆ V9 := by
              intro b hb w hw
              have hbne : b ≠ Tx := (mem_erase.mp hb).1
              refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
              · subst w
                have hmem : b ∈ ({Tx} : Finset ↑(Triples M)) := hTxeq ▸ mem_filter.mpr ⟨mem_attach _ _, hw⟩
                exact hbne (mem_singleton.mp hmem)
              · subst w
                have hsub : ({Tx, b} : Finset ↑(Triples M)) ⊆ ti (M := M) u₁ := fun t ht => by
                  rcases (show t = Tx ∨ t = b by simpa using ht) with rfl | rfl
                  · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hTxeq3]; simp⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, hw⟩
                have h2 := card_le_card hsub; rw [card_pair hbne.symm, ti_card] at h2; omega
              · subst w
                have hsub : ({Tx, b} : Finset ↑(Triples M)) ⊆ ti (M := M) u₂ := fun t ht => by
                  rcases (show t = Tx ∨ t = b by simpa using ht) with rfl | rfl
                  · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hTxeq3]; simp⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, hw⟩
                have h2 := card_le_card hsub; rw [card_pair hbne.symm, ti_card] at h2; omega
            -- Total pairs in V9: ∑_{b ∈ K} b.1.card.choose 2 ≤ 36 (by linearity)!
            -- In fact for ANY set A0 of color-j₀ absorbed pairs inside V9:
            -- ∑_{b ∈ K} b.1.card.choose 2 + A0.card ≤ 36!
            have hV9_eq : V9 = insert w₀ (insert u₃ Y) := by
              ext v; simp only [V9, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
              constructor
              · rintro ⟨hvx, hvu1, hvu2⟩
                by_cases hvY : v ∈ Y
                · exact Or.inr (Or.inr hvY)
                · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
                  rw [hWeq] at hvW
                  rcases (show v = w₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ by simpa using hvW) with rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact (hvu1 rfl).elim
                  · exact (hvu2 rfl).elim
                  · exact Or.inr (Or.inl rfl)
              · rintro (rfl | rfl | hvY)
                · exact ⟨hw₀x, hu1w0.symm, hu2w0.symm⟩
                · exact ⟨fun e => hxW (e ▸ hu3W), hu3u1, hu3u2⟩
                · exact ⟨fun e => hxY (e ▸ hvY), fun e => hzY hu1Z (e ▸ hvY), fun e => hzY hu2Z (e ▸ hvY)⟩
            -- Check csz j₀ ≥ 2 vs csz j₀ = 1!
            by_cases hcj0_2 : 2 ≤ csz c j₀
            · -- csz j₀ ≥ 2, csz i₀ ≥ 2, R.card ≥ 9 ⇒ m_M = 13, K.card = 12, q_K = 0, EVERY v ∈ V9 has td M v = 4!
              have hK12 : K.card = 12 := by
                have htot := sum_csz_eq c; have hlc := large_count hL hM
                have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                rw [card_erase_of_mem (mem_attach _ _), card_attach]; omega
              have hK_size3 : ∀ b ∈ K, b.1.card = 3 := by
                have hlin : Linear (Triples M) := fun a ha b hb hab =>
                  QuadFrame.linear hL a (QuadCore.subset hM (mem_filter.mp ha).1)
                    b (QuadCore.subset hM (mem_filter.mp hb).1) hab
                have hmass := sum_choose_two_inter_le hlin V9
                rw [hV9_card, show Nat.choose 9 2 = 36 by decide] at hmass
                have hsub := sum_le_sum_of_subset_of_nonneg (erase_subset Tx (Triples M).attach)
                  (fun b _ _ => Nat.zero_le ((b.1 ∩ V9).card.choose 2))
                rw [sum_attach (Triples M) (fun b : B => (b ∩ V9).card.choose 2)] at hsub
                have hK36 : ∑ b ∈ K, b.1.card.choose 2 ≤ 36 := by
                  have heq : ∑ b ∈ K, b.1.card.choose 2 = ∑ b ∈ K, (b.1 ∩ V9).card.choose 2 :=
                    sum_congr rfl fun b hb => by rw [inter_eq_left.mpr (hK_sub_V9 b hb)]
                  rw [heq]; exact hsub.trans hmass
                intro b hb
                have h3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
                have h4 : b.1.card ≤ 4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
                by_contra hne3
                have hb4 : b.1.card = 4 := by omega
                have hge39 : 39 ≤ ∑ t ∈ K, t.1.card.choose 2 := by
                  rw [← add_sum_erase K _ hb, hb4, show Nat.choose 4 2 = 6 by decide]
                  have hother : 33 ≤ ∑ t ∈ K.erase b, t.1.card.choose 2 := by
                    calc 33 = ∑ _t ∈ K.erase b, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hb, hK12]
                      _ ≤ ∑ t ∈ K.erase b, t.1.card.choose 2 := sum_le_sum fun t ht => by
                          have h3t : 3 ≤ t.1.card := (mem_filter.mp t.2).2
                          have h4t : t.1.card ≤ 4 := QuadFrame.maxSize hL t.1 (QuadCore.subset hM (mem_filter.mp t.2).1)
                          interval_cases t.1.card <;> decide
                  omega
                omega
              -- Every v ∈ V9 has td M v = 4 (sum of td over V9 = 36, and for every v ∈ V9, each triple on v uses 2 of its 8 neighbors in V9 ⇒ td M v ≤ 4)!
              have htd_le4 (v : V) (hv : v ∈ V9) : td M v ≤ 4 := by
                have hdisj : ((ti (M := M) v) : Set ↑(Triples M)).PairwiseDisjoint (fun b => b.1.erase v) := by
                  intro b1 hb1 b2 hb2 hne
                  exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
                    have hlin := QuadFrame.linear hL b1.1 (QuadCore.subset hM (mem_filter.mp b1.2).1)
                      b2.1 (QuadCore.subset hM (mem_filter.mp b2.2).1) (fun e => hne (Subtype.ext e))
                    have hsub : ({v, w} : B) ⊆ b1.1 ∩ b2.1 := fun t ht => by
                      rcases (show t = v ∨ t = w by simpa using ht) with rfl | rfl
                      · exact mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩
                      · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
                    have hc2 := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc2; omega
                have hsub : (ti (M := M) v).biUnion (fun b => b.1.erase v) ⊆ V9.erase v := fun w hw => by
                  obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
                  have hbne : b ≠ Tx := fun e => by
                    subst b
                    have hvTx : v ∈ Tx.1 := (mem_filter.mp hb).2
                    rw [hTxeq3] at hvTx; simp [V9] at hv; simp only [mem_insert, mem_singleton] at hvTx; tauto
                  exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, hK_sub_V9 b (mem_erase.mpr ⟨hbne, mem_attach _ _⟩) (mem_erase.mp hwb).2⟩
                have hle := card_le_card hsub
                rw [card_biUnion hdisj, card_erase_of_mem hv, hV9_card] at hle
                have h2td : 2 * td M v ≤ ∑ b ∈ ti (M := M) v, (b.1.erase v).card := by
                  calc 2 * td M v = ∑ _b ∈ ti (M := M) v, 2 := by rw [sum_const, smul_eq_mul, ti_card]; ring
                    _ ≤ _ := sum_le_sum fun b hb => by
                        rw [card_erase_of_mem (mem_filter.mp hb).2]
                        have : 3 ≤ b.1.card := (mem_filter.mp b.2).2; omega
                omega
              have hsum_tdV9 : ∑ v ∈ V9, td M v = 36 := by
                have heq : ∑ v ∈ V9, td M v = ∑ b ∈ K, b.1.card := by
                  have h := sum_inter_incidence K Subtype.val V9
                  have hl : ∑ b ∈ K, (b.1 ∩ V9).card = ∑ b ∈ K, b.1.card :=
                    sum_congr rfl fun b hb => by rw [inter_eq_left.mpr (hK_sub_V9 b hb)]
                  rw [hl] at h; rw [h]
                  refine sum_congr rfl fun v hv => ?_
                  rw [← ti_card]; congr 1; ext b
                  simp only [ti, K, mem_filter, mem_attach, mem_erase, true_and, and_true]
                  constructor
                  · intro hvb; exact ⟨fun e => by subst b; rw [hTxeq3] at hvb; simp [V9] at hv; simp only [mem_insert, mem_singleton] at hvb; tauto, hvb⟩
                  · rintro ⟨_, hvb⟩; exact hvb
                rw [heq]
                calc ∑ b ∈ K, b.1.card = ∑ _b ∈ K, 3 := sum_congr rfl fun b hb => hK_size3 b hb
                  _ = 36 := by rw [sum_const, smul_eq_mul, hK12]
              have htd_eq4 (v : V) (hv : v ∈ V9) : td M v = 4 := by
                by_contra hne
                have hlt : td M v ≤ 3 := by have := htd_le4 v hv; omega
                have hs : ∑ w ∈ V9, td M w ≤ 35 := by
                  rw [← add_sum_erase V9 _ hv]
                  have ho : ∑ w ∈ V9.erase v, td M w ≤ 32 := by
                    calc _ ≤ ∑ _w ∈ V9.erase v, 4 := sum_le_sum fun w hw => htd_le4 w (mem_erase.mp hw).2
                      _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hV9_card]
                  omega
                omega
              -- w₀ has td = 4, avoids j₀ (since ({x, w₀}, j₀) ∈ A) and has ≤ 1 block of i₀ ⇒ ≥ 3 blocks of R!
              -- u₃ has td = 4, has ≤ 1 block of j₀ and ≤ 1 of i₀ ⇒ ≥ 2 blocks of R!
              -- So ∑_{b ∈ R} |b ∩ {w₀, u₃}| ≥ 5, while ∑_{b ∈ R} |b| = 3 * R.card = 27 ⇒ ∑_{b ∈ R} |b ∩ Y| ≤ 22 < 24!
              have hR9 : R.card = 9 := by
                have htot := sum_csz_eq c; have hlc := large_count hL hM
                have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                omega
              have hw0_R3 : 3 ≤ (R.filter (fun b => w₀ ∈ b.1)).card := by
                have hsp := htd_split w₀
                have htd4 := htd_eq4 w₀ (by rw [hV9_eq]; simp)
                have hU1 : (U.filter (fun b => w₀ ∈ b.1)).card ≤ 1 := by
                  have hsub : (U.filter (fun b => w₀ ∈ b.1)).image c ⊆ {i₀} := fun j hj => by
                    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
                    obtain ⟨hbU, hw0b⟩ := mem_filter.mp hb
                    have hbc := (mem_filter.mp hbU).2; rw [husedx_eq] at hbc
                    rcases (show c b = j₀ ∨ c b = i₀ by simpa using hbc) with h | h
                    · exact (disjoint_left.mp ((hA.1 _ hp₀A').2 b h) hw0b (by simp)).elim
                    · simp [h]
                  have hinj : Set.InjOn c (U.filter (fun b => w₀ ∈ b.1)) := fun b1 hb1 b2 hb2 heq => by
                    by_contra hne
                    exact hc b1 b2 hne ⟨w₀, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ heq
                  rw [← card_image_of_injOn hinj]
                  exact (card_le_card hsub).trans (by simp)
                omega
              have hu3_R2 : 2 ≤ (R.filter (fun b => u₃ ∈ b.1)).card := by
                have hsp := htd_split u₃
                have htd4 := htd_eq4 u₃ (by rw [hV9_eq]; simp)
                have hU2 : (U.filter (fun b => u₃ ∈ b.1)).card ≤ 2 := by
                  have hsub : (U.filter (fun b => u₃ ∈ b.1)).image c ⊆ used c A x := fun j hj => by
                    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
                    exact (mem_filter.mp (mem_filter.mp hb).1).2
                  have hinj : Set.InjOn c (U.filter (fun b => u₃ ∈ b.1)) := fun b1 hb1 b2 hb2 heq => by
                    by_contra hne
                    exact hc b1 b2 hne ⟨u₃, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ heq
                  rw [← card_image_of_injOn hinj]
                  exact (card_le_card hsub).trans (by rw [hux_eq2])
                omega
              have hR_sum27 : (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) +
                  (R.filter (fun b => w₀ ∈ b.1)).card + (R.filter (fun b => u₃ ∈ b.1)).card = 27 := by
                have hsubK : R ⊆ K := fun b hb => mem_erase.mpr ⟨fun e => by
                  subst b; exact (mem_filter.mp hb).2 (by rw [husedx_eq]; exact mem_insert_of_mem (mem_singleton_self i₀)), mem_attach _ _⟩
                have h1 : ∑ b ∈ R, (b.1 ∩ V9).card = 27 := by
                  calc ∑ b ∈ R, (b.1 ∩ V9).card = ∑ b ∈ R, b.1.card :=
                        sum_congr rfl fun b hb => by rw [inter_eq_left.mpr (hK_sub_V9 b (hsubK hb))]
                    _ = ∑ _b ∈ R, 3 := sum_congr rfl fun b hb => hK_size3 b (hsubK hb)
                    _ = 27 := by rw [sum_const, smul_eq_mul, hR9]
                rw [sum_inter_incidence, hV9_eq] at h1
                have hw0Y : w₀ ∉ Y := fun h => (mem_sdiff.mp hw0W).2 (mem_insert_of_mem h)
                have hu3Y : u₃ ∉ Y := fun h => (mem_sdiff.mp hu3W).2 (mem_insert_of_mem h)
                rw [sum_insert (by simp [hu3w0.symm, hw0Y]), sum_insert hu3Y] at h1
                omega
              omega
            · -- csz j₀ = 1! Use color-j₀ absorbed pairs inside V9 (from u₁ forcing j₀ ∈ used y on S₁ of size ≥ 6)!
              have hcj0_1 : csz c j₀ = 1 := by omega
              -- j₀ ∉ used c A u₁ and j₀ ∉ used c A u₂ (since td ≤ 1 ⇒ tc = {i₀}, and pc ⊆ F!)
              have hj0_not_u (u : V) (huZ : u ∈ Z) (huTx : u ∈ Tx.1) (hp2 : (pz u).card = 2) :
                  j₀ ∉ used c A u := by
                obtain ⟨hacu, _, _, htdu, _⟩ := hpz2_props huZ hp2
                have htc : tc c u = {i₀} := (eq_of_subset_of_card_le
                  (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨Tx, huTx, rfl⟩)
                  (by rw [tc_card hc, card_singleton]; exact htdu)).symm
                have hpc_disj : Disjoint (pc A u) (used c A x) := by
                  rw [disjoint_left]; intro j hj hjx
                  obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
                  have heq : pz u = ai A u := eq_of_subset_of_card_le
                    (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
                    (by rw [hp2]; exact hacu.le)
                  have hqm : q ∈ pz u := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
                  exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
                intro hm; rcases mem_union.mp hm with ht | hp
                · rw [htc, mem_singleton] at ht; exact hj0i0 ht
                · exact disjoint_left.mp hpc_disj hp (by simp [husedx_eq])
              have hj0_not_u1 : j₀ ∉ used c A u₁ := hj0_not_u u₁ hu1Z (by simp [hTxeq3]) hpz12.1
              have hj0_not_u2 : j₀ ∉ used c A u₂ := hj0_not_u u₂ hu2Z (by simp [hTxeq3]) hpz12.2
              let S₁ := (nb E u₁ ∩ Y) ∪ Py1
              have hS₁_sub : S₁ ⊆ Y := union_subset inter_subset_right hPy1Y
              have hS₁_ge6 : 6 ≤ S₁.card := by
                rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy1D.symm), hPy1c]
                have := hdegY_lb u₁ hu1Z; omega
              have hS₁_j0 : ∀ y ∈ S₁, j₀ ∈ used c A y := fun y hy =>
                hPy1U y hy (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hj0_not_u1⟩))
              -- Every y ∈ S₁ \ T₀.1 must be covered by an absorbed pair p ∈ A of color j₀ with p.1 ⊆ V9!
              let A0 := A.filter (fun p => p.2 = j₀ ∧ p.1 ⊆ V9)
              have hA0_cover : S₁ \ T₀.1 ⊆ A0.biUnion Prod.fst := by
                intro y hy
                obtain ⟨hyS1, hyT0⟩ := mem_sdiff.mp hy
                have hj0y := hS₁_j0 y hyS1
                rcases mem_union.mp hj0y with ht | hp
                · obtain ⟨T, hyT, hcT⟩ := mem_tc.mp ht
                  have hTeq : T = T₀ := card_le_one.mp (show (cblk c j₀).card ≤ 1 by rw [← csz, hcj0_1])
                    T (mem_filter.mpr ⟨mem_attach _ _, hcT⟩) T₀ hT₀m
                  exact (hyT0 (hTeq ▸ hyT)).elim
                · obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp hp
                  have hpV9 : p.1 ⊆ V9 := fun w hwp => by
                    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
                    simp only [mem_insert, mem_singleton, not_or]
                    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
                    · subst w
                      have hpeq : p = (({x, w₀} : B), j₀) := by
                        by_contra hne
                        exact disjoint_left.mp ((hA.2 p hpA _ hp₀A' hne).2 hpj) hwp (by simp)
                      have hy_in : y ∈ ({x, w₀} : B) := by rw [hpeq] at hyp; exact hyp
                      have hyY : y ∈ Y := hS₁_sub hyS1
                      rcases (show y = x ∨ y = w₀ by simpa using hy_in) with rfl | rfl
                      · exact hxY hyY
                      · exact (mem_sdiff.mp hw0W).2 (mem_insert_of_mem hyY)
                    · subst e; exact hj0_not_u1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hpj⟩))
                    · subst e; exact hj0_not_u2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hpj⟩))
                  exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpj, hpV9⟩, hyp⟩
              have h2A0 : (S₁ \ T₀.1).card ≤ 2 * A0.card := by
                calc (S₁ \ T₀.1).card ≤ (A0.biUnion Prod.fst).card := card_le_card hA0_cover
                  _ ≤ ∑ p ∈ A0, p.1.card := card_biUnion_le
                  _ = ∑ _p ∈ A0, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
                  _ = 2 * A0.card := by rw [sum_const, smul_eq_mul]; ring
              -- Linearity on V9: ∑_{b ∈ K} b.1.card.choose 2 + A0.card ≤ 36!
              have hV9_pairs : (∑ b ∈ K, b.1.card.choose 2) + A0.card ≤ 36 := by
                let H : S := K.image Subtype.val ∪ A0.image Prod.fst
                have hH_sub : H ⊆ M := fun b hb => by
                  rcases mem_union.mp hb with hbK | hbA
                  · obtain ⟨t, _, rfl⟩ := mem_image.mp hbK; exact (mem_filter.mp t.2).1
                  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hbA; exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1
                have hlinH : Linear H := fun e he f hf hef =>
                  QuadFrame.linear hL e (QuadCore.subset hM (hH_sub he)) f (QuadCore.subset hM (hH_sub hf)) hef
                have hmass := sum_choose_two_inter_le hlinH V9
                rw [hV9_card, show Nat.choose 9 2 = 36 by decide] at hmass
                have hdisjH : Disjoint (K.image Subtype.val) (A0.image Prod.fst) := by
                  rw [disjoint_left]; intro b hbK hbA
                  obtain ⟨t, _, rfl⟩ := mem_image.mp hbK
                  obtain ⟨p, hp, heq⟩ := mem_image.mp hbA
                  have h3 : 3 ≤ t.1.card := (mem_filter.mp t.2).2
                  have h2 : p.1.card = 2 := pair2 (hA.1 p (mem_filter.mp hp).1).1
                  rw [heq] at h2; omega
                rw [sum_union hdisjH] at hmass
                have hK_eq : ∑ b ∈ K.image Subtype.val, (b ∩ V9).card.choose 2 = ∑ b ∈ K, b.1.card.choose 2 := by
                  rw [sum_image (fun a _ b _ h => Subtype.ext h)]
                  exact sum_congr rfl fun b hb => by rw [inter_eq_left.mpr (hK_sub_V9 b hb)]
                have hA0_eq : ∑ b ∈ A0.image Prod.fst, (b ∩ V9).card.choose 2 = A0.card := by
                  rw [sum_image (fun p hp q hq heq => by
                    by_contra hne
                    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq)]
                  calc ∑ p ∈ A0, (p.1 ∩ V9).card.choose 2
                      = ∑ _p ∈ A0, 1 := sum_congr rfl fun p hp => by
                          rw [inter_eq_left.mpr (mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp hp).1).1]; decide
                    _ = A0.card := by simp
                rw [hK_eq, hA0_eq] at hmass; exact hmass
              -- Also K.card ≥ 11 (since R.card ≥ 9, csz i₀ ≥ 2, csz j₀ = 1 ⇒ (Triples M).card ≥ 12)!
              have hK_ge11 : 11 ≤ K.card := by
                have htot := sum_csz_eq c; have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                rw [card_erase_of_mem (mem_attach _ _), card_attach]; omega
              -- Count quads in K: ∑_{b ∈ K} b.1.card.choose 2 = 3 * K.card + 3 * (K.filter (b.1.card = 4)).card!
              have hK_choose : ∑ b ∈ K, b.1.card.choose 2 =
                  3 * K.card + 3 * (K.filter (fun b => b.1.card = 4)).card := by
                have hpt (b : ↑(Triples M)) : b.1.card.choose 2 = 3 + if b.1.card = 4 then 3 else 0 := by
                  have h3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
                  have h4 : b.1.card ≤ 4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
                  interval_cases b.1.card <;> decide
                calc ∑ b ∈ K, b.1.card.choose 2
                    = ∑ b ∈ K, (3 + if b.1.card = 4 then 3 else 0) := sum_congr rfl fun b _ => hpt b
                  _ = 3 * K.card + 3 * (K.filter (fun b => b.1.card = 4)).card := by
                      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
              -- Since (S₁ \ T₀.1).card ≥ 6 - T₀.1.card:
              -- If T₀.1.card = 4: qK ≥ 1, A0.card ≥ 1 ⇒ 3*11 + 3*1 + 1 = 37 > 36!
              -- If T₀.1.card = 3: A0.card ≥ 2 ⇒ 3*K.card + 3*qK + 2 ≤ 36 ⇒ K.card = 11 AND qK = 0!
              have hS1_diff : 6 - T₀.1.card ≤ (S₁ \ T₀.1).card := by
                have h := card_sdiff_add_card_inter S₁ T₀.1
                have hle : (S₁ ∩ T₀.1).card ≤ T₀.1.card := card_le_card inter_subset_right
                omega
              have hT0_34 : T₀.1.card = 3 ∨ T₀.1.card = 4 := by
                have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2
                have h4 : T₀.1.card ≤ 4 := QuadFrame.maxSize hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
                omega
              have hT0_3 : T₀.1.card = 3 := by
                rcases hT0_34 with h3 | h4
                · exact h3
                · exfalso
                  have hq1 : 1 ≤ (K.filter (fun b => b.1.card = 4)).card :=
                    card_pos.mpr ⟨T₀, mem_filter.mpr ⟨mem_erase.mpr ⟨hT₀_ne_Tx, mem_attach _ _⟩, h4⟩⟩
                  omega
              have hA0_ge2 : 2 ≤ A0.card := by omega
              have hK11 : K.card = 11 := by omega
              have hqK0 : (K.filter (fun b => b.1.card = 4)).card = 0 := by omega
              have hK_all3 : ∀ b ∈ K, b.1.card = 3 := fun b hb => by
                have h3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
                have h4 : b.1.card ≤ 4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
                have hne4 : b.1.card ≠ 4 := fun h4' => by
                  have : 0 < (K.filter (fun b => b.1.card = 4)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, h4'⟩⟩; omega
                omega
              have hR9 : R.card = 9 := by
                have htot := sum_csz_eq c; have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                rw [card_erase_of_mem (mem_attach _ _), card_attach] at hK11; omega
              have hcsz_i0_eq2 : csz c i₀ = 2 := by
                have htot := sum_csz_eq c; have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                rw [card_erase_of_mem (mem_attach _ _), card_attach] at hK11; omega
              -- Now K = R ∪ {T₀, Tx'} (size 11, all size 3)!
              -- ∑_{b ∈ R} |b ∩ {w₀, u₃}| = 27 - ∑_{b ∈ R} |b ∩ Y| ≤ 27 - 24 = 3!
              -- And ∑_{b ∈ K} |b ∩ Y| = 33 - ∑_{b ∈ K} |b ∩ {w₀, u₃}|!
              have hR_subK : R ⊆ K := fun b hb => mem_erase.mpr ⟨fun e => by
                subst b; exact (mem_filter.mp hb).2 (by rw [husedx_eq]; exact mem_insert_of_mem (mem_singleton_self i₀)), mem_attach _ _⟩
              have hK_eq_union : K = R ∪ {T₀, Tx'} := by
                have hsub : R ∪ {T₀, Tx'} ⊆ K := union_subset hR_subK (fun b hb => by
                  rcases (show b = T₀ ∨ b = Tx' by simpa using hb) with rfl | rfl
                  · exact mem_erase.mpr ⟨hT₀_ne_Tx, mem_attach _ _⟩
                  · exact mem_erase.mpr ⟨hTx'_ne, mem_attach _ _⟩)
                have hdisj : Disjoint R {T₀, Tx'} := disjoint_left.mpr fun b hbR hb2 => by
                  have hnot := (mem_filter.mp hbR).2
                  rcases (show b = T₀ ∨ b = Tx' by simpa using hb2) with rfl | rfl
                  · exact hnot (by rw [hcT₀]; simp [husedx_eq])
                  · exact hnot (by rw [hcTx']; simp [husedx_eq])
                exact (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj, card_pair hTx'_ne_T₀.symm, hR9, hK11])).symm
              have hR_sumY : 24 ≤ ∑ b ∈ R, (b.1 ∩ Y).card := by
                rw [sum_inter_incidence]; omega
              have hR_out_le3 : ∑ b ∈ R, (b.1 ∩ ({w₀, u₃} : B)).card ≤ 3 := by
                have hsplit_b (b : ↑(Triples M)) (hb : b ∈ K) :
                    (b.1 ∩ Y).card + (b.1 ∩ ({w₀, u₃} : B)).card = 3 := by
                  have hdisj : Disjoint (b.1 ∩ Y) (b.1 ∩ ({w₀, u₃} : B)) := disjoint_left.mpr fun v h1 h2 => by
                    have hvY := (mem_inter.mp h1).2
                    rcases (show v = w₀ ∨ v = u₃ by simpa using (mem_inter.mp h2).2) with rfl | rfl
                    · exact (mem_sdiff.mp hw0W).2 (mem_insert_of_mem hvY)
                    · exact (mem_sdiff.mp hu3W).2 (mem_insert_of_mem hvY)
                  have hun : (b.1 ∩ Y) ∪ (b.1 ∩ ({w₀, u₃} : B)) = b.1 := by
                    ext v; simp only [mem_union, mem_inter, mem_insert, mem_singleton]
                    constructor
                    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                    · intro hv
                      have hv9 := hK_sub_V9 b hb hv; rw [hV9_eq] at hv9
                      rcases (show v = w₀ ∨ v = u₃ ∨ v ∈ Y by simpa using hv9) with rfl | rfl | hvY
                      · exact Or.inr ⟨hv, Or.inl rfl⟩
                      · exact Or.inr ⟨hv, Or.inr rfl⟩
                      · exact Or.inl ⟨hv, hvY⟩
                  rw [← card_union_of_disjoint hdisj, hun, hK_all3 b hb]
                have hs := sum_congr rfl fun b (hb : b ∈ R) => hsplit_b b (hR_subK hb)
                rw [sum_add_distrib, sum_const, smul_eq_mul, hR9] at hs; omega
              -- Split on |Tx' ∩ Y| = 1 vs ≥ 2!
              have hT0_Y_ge2 : 2 ≤ (T₀.1 ∩ Y).card := by
                have hsub : T₀.1 \ Y ⊆ {u₃} := fun w hw => by
                  obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                  have hw9 := hK_sub_V9 T₀ (mem_erase.mpr ⟨hT₀_ne_Tx, mem_attach _ _⟩) hwT
                  rw [hV9_eq] at hw9
                  have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                  rcases (show w = w₀ ∨ w = u₃ ∨ w ∈ Y by simpa using hw9) with rfl | rfl | hwY'
                  · exact (hww0 rfl).elim
                  · simp
                  · exact (hwY hwY').elim
                have hle := card_le_card hsub; rw [card_singleton] at hle
                have hsp := card_sdiff_add_card_inter T₀.1 Y
                omega
              -- Linearity on K ∩ Y: 2 * ∑_{b ∈ K} |b ∩ Y| + (if |Tx' ∩ Y| = 1 then 2 else 0) ≤ 21 + 3 * 11 = 54!
              have hlinK : Linear (Triples M) := fun a ha b hb hab =>
                QuadFrame.linear hL a (QuadCore.subset hM (mem_filter.mp ha).1)
                  b (QuadCore.subset hM (mem_filter.mp hb).1) hab
              have hmassK : ∑ b ∈ K, (b.1 ∩ Y).card.choose 2 ≤ 21 := by
                have h1 := sum_choose_two_inter_le hlinK Y
                rw [hY, show Nat.choose 7 2 = 21 by decide] at h1
                have h2 := sum_le_sum_of_subset_of_nonneg (erase_subset Tx (Triples M).attach)
                  (fun b _ _ => Nat.zero_le ((b.1 ∩ Y).card.choose 2))
                rw [sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)] at h2
                exact h2.trans h1
              have hK_Y_sum : ∑ b ∈ K, (b.1 ∩ Y).card =
                  (∑ b ∈ R, (b.1 ∩ Y).card) + (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card := by
                have hdisj : Disjoint R {T₀, Tx'} := disjoint_left.mpr fun b hbR hb2 => by
                  have hnot := (mem_filter.mp hbR).2
                  rcases (show b = T₀ ∨ b = Tx' by simpa using hb2) with rfl | rfl
                  · exact hnot (by rw [hcT₀]; simp [husedx_eq])
                  · exact hnot (by rw [hcTx']; simp [husedx_eq])
                rw [hK_eq_union, sum_union hdisj, sum_pair hTx'_ne_T₀.symm]; ring
              by_cases hTx'1 : (Tx'.1 ∩ Y).card = 1
              · -- |Tx' ∩ Y| = 1 ⇒ slack 2 in 2*z ≤ z.choose 2 + 3 ⇒ ∑_{b ∈ K} |b ∩ Y| ≤ 26,
                -- while ∑_{b ∈ R} |b ∩ Y| ≥ 24, |T₀ ∩ Y| ≥ 2, |Tx' ∩ Y| = 1 ⇒ sum ≥ 27!
                have hTx'K : Tx' ∈ K := mem_erase.mpr ⟨hTx'_ne, mem_attach _ _⟩
                have hpt (b : ↑(Triples M)) :
                    2 * (b.1 ∩ Y).card + (if b = Tx' then 1 else 0) ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
                  split_ifs with hb
                  · rw [hb, hTx'1]; decide
                  · have h4 : (b.1 ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
                      (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
                    interval_cases (b.1 ∩ Y).card <;> decide
                have htot := sum_le_sum (fun b (_ : b ∈ K) => hpt b)
                rw [sum_add_distrib, ← mul_sum, sum_ite_eq' K Tx', if_pos hTx'K,
                  sum_add_distrib, sum_const, smul_eq_mul, hK11] at htot
                omega
              · -- |Tx' ∩ Y| ≥ 2 ⇒ ∑_{b ∈ K} |b ∩ Y| ≥ 24 + 2 + 2 = 28, while 2 * ∑ ≤ 21 + 33 = 54 ⇒ ∑ ≤ 27!
                have hpt (b : ↑(Triples M)) :
                    2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
                  have h4 : (b.1 ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
                    (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
                  interval_cases (b.1 ∩ Y).card <;> decide
                have htot := sum_le_sum (fun b (_ : b ∈ K) => hpt b)
                rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hK11] at htot
                omega
          · -- Z ≠ {u₁, u₂}! Split on Z = {w₀, u₃} vs Z hits exactly one of {u₁, u₂}!
            by_cases hZ_w0u3 : Z = {w₀, u₃}
            · -- Z = {w₀, u₃}: pz w₀ ≤ 1, P.card ≥ 3 ⇒ P.card = 3, pz w₀ = 1, pz u₃ = 2, R.card = 10, m_M = 13!
              have hw0Z : w₀ ∈ Z := hZ_w0u3 ▸ mem_insert_self w₀ {u₃}
              have hu3Z : u₃ ∈ Z := hZ_w0u3 ▸ mem_insert_of_mem (mem_singleton_self u₃)
              have hP3 : P.card = 3 := by
                have hs := hpz_sum; rw [hZ_w0u3, sum_pair hu3w0.symm] at hs
                have h1 := hpz_bounds w₀ hw0Z; have h2 := hpz_bounds u₃ hu3Z; omega
              have hu3p2 : (pz u₃).card = 2 := by
                have hs := hpz_sum; rw [hZ_w0u3, sum_pair hu3w0.symm] at hs
                have h1 := hpz_bounds w₀ hw0Z; have h2 := hpz_bounds u₃ hu3Z; omega
              have hw0p1 : (pz w₀).card = 1 := by
                have hs := hpz_sum; rw [hZ_w0u3, sum_pair hu3w0.symm] at hs; omega
              have hR10 : R.card = 10 := by omega
              have hm13 : (Triples M).card = 13 := by
                have htot := sum_csz_eq c; have hlc := large_count hL hM
                have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                omega
              obtain ⟨hacu3, hru3, _, htdu3, Py3, hPy3Y, hPy3D, hPy3c, hPy3U⟩ := hpz2_props hu3Z hu3p2
              -- Since td u₃ ≤ 1, at least ONE of T₀, Tx' avoids u₃ ⇒ its intersection with Y has size ≥ 2 ⇒ sU ≥ 3!
              have hsU3 : 3 ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                have hnot_both : ¬ (u₃ ∈ T₀.1 ∧ u₃ ∈ Tx'.1) := fun ⟨h1, h2⟩ => by
                  have hsub : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ ti (M := M) u₃ := fun t ht => by
                    rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl
                    · exact mem_filter.mpr ⟨mem_attach _ _, h1⟩
                    · exact mem_filter.mpr ⟨mem_attach _ _, h2⟩
                  have h2c := card_le_card hsub; rw [card_pair hTx'_ne_T₀.symm, ti_card] at h2c; omega
                have hsubU : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
                  rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl <;> assumption
                have hge : (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                  calc (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card
                      = ∑ b ∈ ({T₀, Tx'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTx'_ne_T₀.symm]
                    _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsubU (fun _ _ _ => Nat.zero_le _)
                by_cases hu3T0 : u₃ ∈ T₀.1
                · have hu3_not_Tx' : u₃ ∉ Tx'.1 := fun h => hnot_both ⟨hu3T0, h⟩
                  have hTx'_Y2 : 2 ≤ (Tx'.1 ∩ Y).card := by
                    have hsub : Tx'.1 \ Y ⊆ {w₀} := fun w hw => by
                      obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                      have hwx : w ≠ x := fun e => disjoint_left.mp hTx'_disj hwT (e ▸ hTxx)
                      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                      rw [hWeq] at hwW
                      rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                      · simp
                      · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
                      · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
                      · exact (hu3_not_Tx' hwT).elim
                    have hle := card_le_card hsub; rw [card_singleton] at hle
                    have hsp := card_sdiff_add_card_inter Tx'.1 Y
                    have h3 : 3 ≤ Tx'.1.card := (mem_filter.mp Tx'.2).2; omega
                  omega
                · have hT0_Y2 : 2 ≤ (T₀.1 ∩ Y).card := by
                    have hlin := QuadFrame.linear hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
                      Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT₀_ne_Tx (Subtype.ext e))
                    have hsub : T₀.1 \ Y ⊆ T₀.1 ∩ Tx.1 := fun w hw => by
                      obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                      have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                      have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                      rw [hWeq] at hwW
                      rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                      · exact (hww0 rfl).elim
                      · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                      · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                      · exact (hu3T0 hwT).elim
                    have hle := (card_le_card hsub).trans hlin
                    have hsp := card_sdiff_add_card_inter T₀.1 Y
                    have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2; omega
                  omega
              -- hcross_bound with S₃ = (nb E u₃ ∩ Y) ∪ Py3 (size ≥ 6, k = 5):
              -- e_E + sU + |S₃| ≤ 14 + 3 = 17 ⇒ e_E = 8, sU = 3, |S₃| = 6!
              have hS3_ge6 : 6 ≤ ((nb E u₃ ∩ Y) ∪ Py3).card := by
                rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy3D.symm), hPy3c]
                have := hdegY_lb u₃ hu3Z; omega
              have h5 := hpz2_five hu3Z hu3p2
              have hcb := hcross_bound ((nb E u₃ ∩ Y) ∪ Py3) (union_subset inter_subset_right hPy3Y) 5 (by omega)
                (fun y hy => h5.trans (card_le_card (hPy3U y hy)))
              have he8 : 8 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
                rw [hZ_w0u3, sum_pair hu3w0.symm]; have := hdegY_lb w₀ hw0Z; have := hdegY_lb u₃ hu3Z; omega
              -- Tight: sU = 3, ∑_{y ∈ Y} td M y ≥ 28, csz j₀ = 1, csz i₀ = 2!
              have hsum_tdY_ge28 : 28 ≤ ∑ y ∈ Y, td M y := by
                have hs : ∑ y ∈ Y, td M y = (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) +
                    ∑ b ∈ U, (b.1 ∩ Y).card := by
                  rw [sum_inter_incidence, ← sum_add_distrib]
                  exact sum_congr rfl fun y _ => (htd_split y).symm
                omega
              have hcj0_ci0 : csz c j₀ = 1 ∧ csz c i₀ = 2 := by
                have htot := sum_csz_eq c; have hsumR := card_R_eq_sum_csz c A x
                change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
                have hsplit : ∑ j : I, csz c j =
                    csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
                  rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
                omega
              have hsubU2 : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
                rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl <;> assumption
              have hle3 : (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card ≤ 3 := by
                have hge : (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                  calc (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card
                      = ∑ b ∈ ({T₀, Tx'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTx'_ne_T₀.symm]
                    _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsubU2 (fun _ _ _ => Nat.zero_le _)
                omega
              have hTx_disjY : Disjoint Tx.1 Y := disjoint_left.mpr fun v hvTx hvY => by
                by_cases hvx : v = x
                · exact hxY (hvx ▸ hvY)
                · exact (mem_sdiff.mp (mem_erase.mp (hTx_subW (mem_erase.mpr ⟨hvx, hvTx⟩))).2).2 (mem_insert_of_mem hvY)
              have hpc_disj_u3 : Disjoint (pc A u₃) (used c A x) := by
                rw [disjoint_left]; intro j hj hjx
                obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
                have heq : pz u₃ = ai A u₃ := eq_of_subset_of_card_le
                  (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
                  (by rw [hu3p2]; exact hacu3.le)
                have hqm : q ∈ pz u₃ := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
                exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
              by_cases hu3T0 : u₃ ∈ T₀.1
              · -- u₃ ∈ T₀ ⇒ tc u₃ = {j₀}, so i₀ ∉ used u₃! And u₃ ∉ Tx' ⇒ |Tx' ∩ Y| = 2, |T₀ ∩ Y| = 1!
                have hi0_not_u3 : i₀ ∉ used c A u₃ := by
                  have htc : tc c u₃ = {j₀} := (eq_of_subset_of_card_le
                    (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨T₀, hu3T0, hcT₀⟩)
                    (by rw [tc_card hc, card_singleton]; exact htdu3)).symm
                  intro hm; rcases mem_union.mp hm with ht | hp
                  · rw [htc, mem_singleton] at ht; exact hj0i0 ht.symm
                  · exact disjoint_left.mp hpc_disj_u3 hp (by simp [husedx_eq])
                have hT0_Y1 : (T₀.1 ∩ Y).card = 1 ∧ (Tx'.1 ∩ Y).card = 2 := by
                  have hu3_not_Tx' : u₃ ∉ Tx'.1 := fun h => by
                    have hsub : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ ti (M := M) u₃ := fun t ht => by
                      rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl
                      · exact mem_filter.mpr ⟨mem_attach _ _, hu3T0⟩
                      · exact mem_filter.mpr ⟨mem_attach _ _, h⟩
                    have h2c := card_le_card hsub; rw [card_pair hTx'_ne_T₀.symm, ti_card] at h2c; omega
                  have hTx'_Y2 : 2 ≤ (Tx'.1 ∩ Y).card := by
                    have hsub : Tx'.1 \ Y ⊆ {w₀} := fun w hw => by
                      obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                      have hwx : w ≠ x := fun e => disjoint_left.mp hTx'_disj hwT (e ▸ hTxx)
                      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                      rw [hWeq] at hwW
                      rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                      · simp
                      · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
                      · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
                      · exact (hu3_not_Tx' hwT).elim
                    have hle := card_le_card hsub; rw [card_singleton] at hle
                    have hsp := card_sdiff_add_card_inter Tx'.1 Y
                    have h3 : 3 ≤ Tx'.1.card := (mem_filter.mp Tx'.2).2; omega
                  omega
                have hblkY_i0 : ((cblk c i₀).biUnion (fun T => T.1 ∩ Y)).card ≤ 2 := by
                  have heq : cblk c i₀ = {Tx, Tx'} := (eq_of_subset_of_card_le (fun t ht => by
                    rcases (show t = Tx ∨ t = Tx' by simpa using ht) with rfl | rfl
                    · exact hTx_in
                    · exact mem_filter.mpr ⟨mem_attach _ _, hcTx'⟩)
                    (by rw [card_pair hTx'_ne.symm]; change csz c i₀ ≤ 2; omega)).symm
                  rw [heq, biUnion_insert, singleton_biUnion, disjoint_iff_inter_eq_empty.mp hTx_disjY, empty_union]
                  omega
                exact no_all_pairs_Y_covered hL hM hA hY hTx_disjY hm13 hT₀_ne_Tx hT0_Y1.1 hsum_tdY_ge28
                  (union_subset inter_subset_right hPy3Y) hS3_ge6
                  (fun y hy => hPy3U y hy (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hi0_not_u3⟩)))
                  hblkY_i0 (Bok := {w₀}) (by rw [card_singleton]; omega)
                  (fun p hpA hpi _ _ _ v hvp _ hvY => by
                    rw [mem_singleton]
                    have hvx : v ≠ x := fun e => disjoint_left.mp ((hA.1 p hpA).2 Tx (hpi ▸ rfl)) hTxx (e ▸ hvp)
                    have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
                    rw [hWeq] at hvW
                    rcases (show v = w₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ by simpa using hvW) with rfl | rfl | rfl | rfl
                    · rfl
                    · exact (disjoint_left.mp ((hA.1 p hpA).2 Tx (hpi ▸ rfl)) (by simp [hTxeq3]) hvp).elim
                    · exact (disjoint_left.mp ((hA.1 p hpA).2 Tx (hpi ▸ rfl)) (by simp [hTxeq3]) hvp).elim
                    · exact (hi0_not_u3 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hvp, hpi⟩))).elim)
              · -- u₃ ∉ T₀ ⇒ j₀ ∉ used u₃ (since csz j₀ = 1!), |T₀ ∩ Y| = 2, |Tx' ∩ Y| = 1!
                have hj0_not_u3 : j₀ ∉ used c A u₃ := by
                  intro hm; rcases mem_union.mp hm with ht | hp
                  · obtain ⟨T, hu3T, hcT⟩ := mem_tc.mp ht
                    have hTeq : T = T₀ := card_le_one.mp (show (cblk c j₀).card ≤ 1 by rw [← csz]; omega)
                      T (mem_filter.mpr ⟨mem_attach _ _, hcT⟩) T₀ hT₀m
                    exact hu3T0 (hTeq ▸ hu3T)
                  · exact disjoint_left.mp hpc_disj_u3 hp (by simp [husedx_eq])
                have hTx'_Y1' : (Tx'.1 ∩ Y).card = 1 ∧ (T₀.1 ∩ Y).card = 2 := by
                  have hT0_Y2 : 2 ≤ (T₀.1 ∩ Y).card := by
                    have hlin := QuadFrame.linear hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
                      Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT₀_ne_Tx (Subtype.ext e))
                    have hsub : T₀.1 \ Y ⊆ T₀.1 ∩ Tx.1 := fun w hw => by
                      obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                      have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                      have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                      rw [hWeq] at hwW
                      rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                      · exact (hww0 rfl).elim
                      · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                      · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                      · exact (hu3T0 hwT).elim
                    have hle := (card_le_card hsub).trans hlin
                    have hsp := card_sdiff_add_card_inter T₀.1 Y
                    have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2; omega
                  omega
                have hblkY_j0 : ((cblk c j₀).biUnion (fun T => T.1 ∩ Y)).card ≤ 2 := by
                  have heq : cblk c j₀ = {T₀} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hT₀m)
                    (by rw [card_singleton]; change csz c j₀ ≤ 1; omega)).symm
                  rw [heq, singleton_biUnion]; omega
                exact no_all_pairs_Y_covered hL hM hA hY hTx_disjY hm13 hTx'_ne hTx'_Y1'.1 hsum_tdY_ge28
                  (union_subset inter_subset_right hPy3Y) hS3_ge6
                  (fun y hy => hPy3U y hy (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hj0_not_u3⟩)))
                  hblkY_j0 (Bok := {u₁, u₂}) (by rw [card_pair hu12])
                  (fun p hpA hpj y hyp hyY v hvp _ hvY => by
                    have hvx : v ≠ x := fun e => by
                      subst v
                      have hpeq : p = (({x, w₀} : B), j₀) := by
                        by_contra hne; exact disjoint_left.mp ((hA.2 p hpA _ hp₀A' hne).2 hpj) hvp (by simp)
                      have hy_in : y ∈ ({x, w₀} : B) := by rw [hpeq] at hyp; exact hyp
                      rcases (show y = x ∨ y = w₀ by simpa using hy_in) with rfl | rfl
                      · exact hxY hyY
                      · exact (mem_sdiff.mp hw0W).2 (mem_insert_of_mem hyY)
                    have hvw0 : v ≠ w₀ := fun e => by
                      subst v
                      have hpeq : p = (({x, w₀} : B), j₀) := by
                        by_contra hne; exact disjoint_left.mp ((hA.2 p hpA _ hp₀A' hne).2 hpj) hvp (by simp)
                      have hy_in : y ∈ ({x, w₀} : B) := by rw [hpeq] at hyp; exact hyp
                      rcases (show y = x ∨ y = w₀ by simpa using hy_in) with rfl | rfl
                      · exact hxY hyY
                      · exact (mem_sdiff.mp hw0W).2 (mem_insert_of_mem hyY)
                    have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
                    rw [hWeq] at hvW
                    rcases (show v = w₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ by simpa using hvW) with rfl | rfl | rfl | rfl
                    · exact (hvw0 rfl).elim
                    · simp
                    · simp
                    · exact (hj0_not_u3 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hvp, hpj⟩))).elim)
            · -- Z hits EXACTLY ONE of {u₁, u₂} (call it u_in, twin u_out ∉ Z) and ONE of {w₀, u₃} (call it v_in)!
              obtain ⟨u_in, u_out, v_in, huio, huinTx, huoutTx, huoutW, huoutZ, huinZ, hvinZ, hvin_ne, hZ_eq_uv, hvin_cases⟩ :
                  ∃ u_in u_out v_in, u_in ≠ u_out ∧ u_in ∈ Tx.1 ∧ u_out ∈ Tx.1 ∧
                    u_out ∈ W ∧ u_out ∉ Z ∧ u_in ∈ Z ∧ v_in ∈ Z ∧ u_in ≠ v_in ∧
                    Z = {u_in, v_in} ∧ (v_in = w₀ ∨ v_in = u₃) := by
                have hu_or : (u₁ ∈ Z ∧ u₂ ∉ Z) ∨ (u₂ ∈ Z ∧ u₁ ∉ Z) := by
                  by_cases h1 : u₁ ∈ Z <;> by_cases h2 : u₂ ∈ Z
                  · exfalso; apply hZ_u12
                    have hsub : ({u₁, u₂} : B) ⊆ Z := fun t ht => by
                      rcases (show t = u₁ ∨ t = u₂ by simpa using ht) with rfl | rfl <;> assumption
                    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hu12, hZ2])).symm
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h2, h1⟩
                  · exfalso; apply hZ_w0u3
                    have hsub : Z ⊆ {w₀, u₃} := fun t ht => by
                      have htW := hzW ht; rw [hWeq] at htW
                      rcases (show t = w₀ ∨ t = u₁ ∨ t = u₂ ∨ t = u₃ by simpa using htW) with rfl | rfl | rfl | rfl
                      · simp
                      · exact (h1 ht).elim
                      · exact (h2 ht).elim
                      · simp
                    exact eq_of_subset_of_card_le hsub (by rw [card_pair hu3w0.symm, hZ2])
                rcases hu_or with ⟨hu1Z, hu2nZ⟩ | ⟨hu2Z, hu1nZ⟩
                · obtain ⟨v, hveq⟩ := card_eq_one.mp (show (Z.erase u₁).card = 1 by rw [card_erase_of_mem hu1Z, hZ2])
                  have hvm := hveq ▸ mem_singleton_self v
                  have hvu1 : v ≠ u₁ := (mem_erase.mp hvm).1
                  have hvZ : v ∈ Z := (mem_erase.mp hvm).2
                  have hvW := hzW hvZ; rw [hWeq] at hvW
                  have hvc : v = w₀ ∨ v = u₃ := by
                    rcases (show v = w₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ by simpa using hvW) with rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact (hvu1 rfl).elim
                    · exact (hu2nZ hvZ).elim
                    · exact Or.inr rfl
                  exact ⟨u₁, u₂, v, hu12, by simp [hTxeq3], by simp [hTxeq3], hu2W, hu2nZ, hu1Z, hvZ, hvu1.symm,
                    by rw [← insert_erase hu1Z, hveq], hvc⟩
                · obtain ⟨v, hveq⟩ := card_eq_one.mp (show (Z.erase u₂).card = 1 by rw [card_erase_of_mem hu2Z, hZ2])
                  have hvm := hveq ▸ mem_singleton_self v
                  have hvu2 : v ≠ u₂ := (mem_erase.mp hvm).1
                  have hvZ : v ∈ Z := (mem_erase.mp hvm).2
                  have hvW := hzW hvZ; rw [hWeq] at hvW
                  have hvc : v = w₀ ∨ v = u₃ := by
                    rcases (show v = w₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ by simpa using hvW) with rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact (hu1nZ hvZ).elim
                    · exact (hvu2 rfl).elim
                    · exact Or.inr rfl
                  exact ⟨u₂, u₁, v, hu12.symm, by simp [hTxeq3], by simp [hTxeq3], hu1W, hu1nZ, hu2Z, hvZ, hvu2.symm,
                    by rw [← insert_erase hu2Z, hveq], hvc⟩
              have huin_deg5 : 5 ≤ (nb E u_in ∩ Y).card :=
                hdeg_twin_out u_in u_out huinZ huoutW huoutZ huio huinTx huoutTx
              have hvin_deg4 : 4 ≤ (nb E v_in ∩ Y).card := by have := hdegY_lb v_in hvinZ; omega
              have he9 : 9 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
                rw [hZ_eq_uv, sum_pair hvin_ne]; omega
              -- Split on v_in = w₀ vs v_in = u₃!
              rcases hvin_cases with hv_w0 | hv_u3
              · subst v_in
                -- v_in = w₀: pz w₀ ≤ 1, P.card ≥ 3 ⇒ P.card = 3, pz u_in = 2 ⇒ |S(u_in)| = 5 + 2 = 7 ⇒ 9 + 2 + 7 = 18 > 14 + 3 = 17!
                have hP3 : P.card = 3 := by
                  have hs := hpz_sum; rw [hZ_eq_uv, sum_pair hvin_ne] at hs
                  have h1 := hpz_bounds u_in huinZ; have h2 := hpz_bounds w₀ hvinZ; omega
                have huin_p2 : (pz u_in).card = 2 := by
                  have hs := hpz_sum; rw [hZ_eq_uv, sum_pair hvin_ne] at hs
                  have h1 := hpz_bounds u_in huinZ; have h2 := hpz_bounds w₀ hvinZ; omega
                obtain ⟨_, _, _, _, Py_in, hPyY, hPyD, hPyc, hPyU⟩ := hpz2_props huinZ huin_p2
                have hS_eq : (nb E u_in ∩ Y) ∪ Py_in = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPyY)
                  (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPyD.symm), hPyc, hY]; omega)
                have h5 := hpz2_five huinZ huin_p2
                have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
                  (fun y hy => h5.trans (card_le_card (hPyU y (hS_eq.symm ▸ hy))))
                rw [hY] at hcb; omega
              · subst v_in
                -- v_in = u₃: P.card ∈ {3, 4}!
                -- If pz u_in = 2: |S(u_in)| = 7, k = 5 ⇒ hcb gives e_E + sU + 7 ≤ 14 + P.card!
                --   If P.card = 3: 9 + 2 + 7 = 18 > 17, dead!
                --   If P.card = 4: pz u₃ = 2 too! td u₃ ≤ 1:
                --     If u₃ ∈ Tx' then u₃ ∉ T₀ ⇒ |T₀ ∩ Y| ≥ 2 ⇒ sU ≥ 3 ⇒ 9 + 3 + 7 = 19 > 18!
                --     If u₃ ∉ Tx' then i₀ ∉ used u₃ ⇒ u₃ puts i₀ on ≥ 6 vertices of Y while u_in puts j₀ on all 7 of Y ⇒ ≥ 6 vertices of Y have |used y| = 6!
                -- If pz u_in = 1: then pz u₃ = 2 and P.card = 3 ⇒ |S(u₃)| ≥ 6, k = 5 ⇒ 9 + 2 + 6 = 17 ≤ 17, AND sU ≥ 3 (as in w₀, u₃ case: td u₃ ≤ 1 ⇒ one of T₀, Tx' avoids u₃ ⇒ ≥ 2 in Y!) ⇒ 9 + 3 + 6 = 18 > 17!
                by_cases huin_p2 : (pz u_in).card = 2
                · obtain ⟨hacin, _, _, htdin, Py_in, hPyY, hPyD, hPyc, hPyU⟩ := hpz2_props huinZ huin_p2
                  have hS_eq : (nb E u_in ∩ Y) ∪ Py_in = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPyY)
                    (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPyD.symm), hPyc, hY]; omega)
                  have h5 := hpz2_five huinZ huin_p2
                  have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
                    (fun y hy => h5.trans (card_le_card (hPyU y (hS_eq.symm ▸ hy))))
                  rw [hY] at hcb
                  have hP4 : P.card = 4 := by
                    have hle : P.card ≤ 4 := by
                      rw [hpz_sum, hZ_eq_uv, sum_pair hvin_ne]
                      have h1 := hpz_bounds u_in huinZ; have h2 := hpz_bounds u₃ hvinZ; omega
                    omega
                  have hu3_p2 : (pz u₃).card = 2 := by
                    have hs := hpz_sum; rw [hZ_eq_uv, sum_pair hvin_ne] at hs; omega
                  obtain ⟨hacu3, _, _, htdu3, Py3, hPy3Y, hPy3D, hPy3c, hPy3U⟩ := hpz2_props hvinZ hu3_p2
                  -- Either u₃ ∉ T₀ (⇒ |T₀ ∩ Y| ≥ 2 ⇒ sU ≥ 3 ⇒ 9 + 3 + 7 = 19 > 18!) or u₃ ∈ T₀ (⇒ u₃ ∉ Tx' ⇒ i₀ ∉ used u₃ ⇒ |used y| = 6 on S₃ of size ≥ 6)!
                  by_cases hu3T0 : u₃ ∈ T₀.1
                  · -- u₃ ∈ T₀ and td u₃ ≤ 1 ⇒ tc u₃ = {j₀}, so i₀ ∉ used u₃!
                    -- Meanwhile u_in ∈ Tx and td u_in ≤ 1 ⇒ tc u_in = {i₀}, so j₀ ∉ used u_in!
                    have hj0_not_in : j₀ ∉ used c A u_in := by
                      have htc : tc c u_in = {i₀} := (eq_of_subset_of_card_le
                        (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨Tx, huinTx, rfl⟩)
                        (by rw [tc_card hc, card_singleton]; exact htdin)).symm
                      have hpc_disj : Disjoint (pc A u_in) (used c A x) := by
                        rw [disjoint_left]; intro j hj hjx
                        obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
                        have heq : pz u_in = ai A u_in := eq_of_subset_of_card_le
                          (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
                          (by rw [huin_p2]; exact hacin.le)
                        have hqm : q ∈ pz u_in := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
                        exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
                      intro hm; rcases mem_union.mp hm with ht | hp
                      · rw [htc, mem_singleton] at ht; exact hj0i0 ht
                      · exact disjoint_left.mp hpc_disj hp (by simp [husedx_eq])
                    have hi0_not_u3 : i₀ ∉ used c A u₃ := by
                      have htc : tc c u₃ = {j₀} := (eq_of_subset_of_card_le
                        (by rw [singleton_subset_iff]; exact mem_tc.mpr ⟨T₀, hu3T0, hcT₀⟩)
                        (by rw [tc_card hc, card_singleton]; exact htdu3)).symm
                      have hpc_disj : Disjoint (pc A u₃) (used c A x) := by
                        rw [disjoint_left]; intro j hj hjx
                        obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hj
                        have heq : pz u₃ = ai A u₃ := eq_of_subset_of_card_le
                          (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
                          (by rw [hu3_p2]; exact hacu3.le)
                        have hqm : q ∈ pz u₃ := by rw [heq]; exact mem_filter.mpr ⟨hqA, hzq⟩
                        exact (mem_filter.mp (mem_filter.mp hqm).1).2.1 hjx
                      intro hm; rcases mem_union.mp hm with ht | hp
                      · rw [htc, mem_singleton] at ht; exact hj0i0 ht.symm
                      · exact disjoint_left.mp hpc_disj hp (by simp [husedx_eq])
                    set S₃ := (nb E u₃ ∩ Y) ∪ Py3
                    have hS3_sub : S₃ ⊆ Y := union_subset inter_subset_right hPy3Y
                    have hS3_ge6 : 6 ≤ S₃.card := by
                      change 6 ≤ ((nb E u₃ ∩ Y) ∪ Py3).card
                      rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy3D.symm), hPy3c]; omega
                    have hS3_6 : ∀ y ∈ S₃, 6 ≤ (used c A y).card := fun y hy => by
                      have huniv : used c A y = univ := eq_univ_of_forall fun j => by
                        by_cases hj : j = j₀
                        · subst j; exact hPyU y (hS_eq.symm ▸ hS3_sub hy) (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hj0_not_in⟩))
                        · by_cases hi : j = i₀
                          · subst j; exact hPy3U y hy (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hi0_not_u3⟩))
                          · exact hPy3U y hy (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, by simp [husedx_eq, hj, hi]⟩))
                      rw [huniv, card_univ, Fintype.card_fin]
                    have hcb6 := hcross_bound S₃ hS3_sub 6 (by omega) hS3_6
                    omega
                  · -- u₃ ∉ T₀ ⇒ |T₀ ∩ Y| ≥ 2 ⇒ sU ≥ 3 ⇒ 9 + 3 + 7 = 19 > 18!
                    have hT0_Y2 : 2 ≤ (T₀.1 ∩ Y).card := by
                      have hlin := QuadFrame.linear hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
                        Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT₀_ne_Tx (Subtype.ext e))
                      have hsub : T₀.1 \ Y ⊆ T₀.1 ∩ Tx.1 := fun w hw => by
                        obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                        have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                        have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                        rw [hWeq] at hwW
                        rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                        · exact (hww0 rfl).elim
                        · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                        · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                        · exact (hu3T0 hwT).elim
                      have hle := (card_le_card hsub).trans hlin
                      have hsp := card_sdiff_add_card_inter T₀.1 Y
                      have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2; omega
                    have hsU3 : 3 ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                      have hsubU : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
                        rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl <;> assumption
                      calc 3 ≤ (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card := by omega
                        _ = ∑ b ∈ ({T₀, Tx'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTx'_ne_T₀.symm]
                        _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsubU (fun _ _ _ => Nat.zero_le _)
                    omega
                · -- pz u_in = 1 ⇒ P.card = 3, pz u₃ = 2 ⇒ td u₃ ≤ 1 ⇒ sU ≥ 3 ⇒ 9 + 3 + 6 = 18 > 14 + 3 = 17!
                  have hP3 : P.card = 3 := by
                    have hs := hpz_sum; rw [hZ_eq_uv, sum_pair hvin_ne] at hs
                    have h1 := hpz_bounds u_in huinZ; have h2 := hpz_bounds u₃ hvinZ; omega
                  have hu3_p2 : (pz u₃).card = 2 := by
                    have hs := hpz_sum; rw [hZ_eq_uv, sum_pair hvin_ne] at hs
                    have h1 := hpz_bounds u_in huinZ; have h2 := hpz_bounds u₃ hvinZ; omega
                  obtain ⟨_, _, _, htdu3, Py3, hPy3Y, hPy3D, hPy3c, hPy3U⟩ := hpz2_props hvinZ hu3_p2
                  have hS3_ge6 : 6 ≤ ((nb E u₃ ∩ Y) ∪ Py3).card := by
                    rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPy3D.symm), hPy3c]; omega
                  have h5 := hpz2_five hvinZ hu3_p2
                  have hcb := hcross_bound ((nb E u₃ ∩ Y) ∪ Py3) (union_subset inter_subset_right hPy3Y) 5 (by omega)
                    (fun y hy => h5.trans (card_le_card (hPy3U y hy)))
                  have hsU3 : 3 ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                    have hnot_both : ¬ (u₃ ∈ T₀.1 ∧ u₃ ∈ Tx'.1) := fun ⟨h1, h2⟩ => by
                      have hsub : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ ti (M := M) u₃ := fun t ht => by
                        rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl
                        · exact mem_filter.mpr ⟨mem_attach _ _, h1⟩
                        · exact mem_filter.mpr ⟨mem_attach _ _, h2⟩
                      have h2c := card_le_card hsub; rw [card_pair hTx'_ne_T₀.symm, ti_card] at h2c; omega
                    have hsubU : ({T₀, Tx'} : Finset ↑(Triples M)) ⊆ U := fun t ht => by
                      rcases (show t = T₀ ∨ t = Tx' by simpa using ht) with rfl | rfl <;> assumption
                    have hge : (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card ≤ ∑ b ∈ U, (b.1 ∩ Y).card := by
                      calc (T₀.1 ∩ Y).card + (Tx'.1 ∩ Y).card
                          = ∑ b ∈ ({T₀, Tx'} : Finset ↑(Triples M)), (b.1 ∩ Y).card := by rw [sum_pair hTx'_ne_T₀.symm]
                        _ ≤ ∑ b ∈ U, (b.1 ∩ Y).card := sum_le_sum_of_subset_of_nonneg hsubU (fun _ _ _ => Nat.zero_le _)
                    by_cases hu3T0 : u₃ ∈ T₀.1
                    · have hu3_not_Tx' : u₃ ∉ Tx'.1 := fun h => hnot_both ⟨hu3T0, h⟩
                      have hTx'_Y2 : 2 ≤ (Tx'.1 ∩ Y).card := by
                        have hsub : Tx'.1 \ Y ⊆ {w₀} := fun w hw => by
                          obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                          have hwx : w ≠ x := fun e => disjoint_left.mp hTx'_disj hwT (e ▸ hTxx)
                          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                          rw [hWeq] at hwW
                          rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                          · simp
                          · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
                          · exact (disjoint_left.mp hTx'_disj hwT (by simp [hTxeq3])).elim
                          · exact (hu3_not_Tx' hwT).elim
                        have hle := card_le_card hsub; rw [card_singleton] at hle
                        have hsp := card_sdiff_add_card_inter Tx'.1 Y
                        have h3 : 3 ≤ Tx'.1.card := (mem_filter.mp Tx'.2).2; omega
                      omega
                    · have hT0_Y2 : 2 ≤ (T₀.1 ∩ Y).card := by
                        have hlin := QuadFrame.linear hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
                          Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT₀_ne_Tx (Subtype.ext e))
                        have hsub : T₀.1 \ Y ⊆ T₀.1 ∩ Tx.1 := fun w hw => by
                          obtain ⟨hwT, hwY⟩ := mem_sdiff.mp hw
                          have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                          have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT (by simp [e])
                          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
                          rw [hWeq] at hwW
                          rcases (show w = w₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ by simpa using hwW) with rfl | rfl | rfl | rfl
                          · exact (hww0 rfl).elim
                          · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                          · exact mem_inter.mpr ⟨hwT, by simp [hTxeq3]⟩
                          · exact (hu3T0 hwT).elim
                        have hle := (card_le_card hsub).trans hlin
                        have hsp := card_sdiff_add_card_inter T₀.1 Y
                        have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2; omega
                      omega
                  omega
    · -- Case |Tx| = 4: Tx.erase x = W.erase w₀ (size 3)!
      have hTx_eq_Ww0 : Tx.1.erase x = W.erase w₀ :=
        eq_of_subset_of_card_le hTx_subW (by rw [card_erase_of_mem hw0W, hW, card_erase_of_mem hTxx, hTx4])
      -- |T₀ ∩ Y| ≥ 2 (since T₀ avoids x, w₀ and |T₀ ∩ (W \ {w₀})| = |T₀ ∩ Tx| ≤ 1)!
      have hT₀_Y2 : 2 ≤ (T₀.1 ∩ Y).card := by
        have hlin := QuadFrame.linear hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
          Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT₀_ne_Tx (Subtype.ext e))
        have hsub : T₀.1 \ Y ⊆ T₀.1 ∩ Tx.1 := fun w hw => by
          obtain ⟨hwT0, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => disjoint_left.mp hT₀_disj hwT0 (by simp [e])
          have hww0 : w ≠ w₀ := fun e => disjoint_left.mp hT₀_disj hwT0 (by simp [e])
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwTx : w ∈ Tx.1 := (mem_erase.mp (hTx_eq_Ww0.symm ▸ mem_erase.mpr ⟨hww0, hwW⟩)).2
          exact mem_inter.mpr ⟨hwT0, hwTx⟩
        have hle := (card_le_card hsub).trans hlin
        have hsp := card_sdiff_add_card_inter T₀.1 Y
        have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2
        omega
      have hsU2 : 2 ≤ ∑ b ∈ U, (b.1 ∩ Y).card :=
        hT₀_Y2.trans (single_le_sum (f := fun b : ↑(Triples M) => (b.1 ∩ Y).card) (fun _ _ => Nat.zero_le _) hT₀U)
      -- First kill R.card = 11!
      have hR_le10 : R.card ≤ 10 := by
        have hsumR := card_R_eq_sum_csz c A x
        change R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j at hsumR
        have htot := sum_csz_eq c; have hlc := large_count hL hM
        have hsplit : ∑ j : I, csz c j =
            csz c j₀ + csz c i₀ + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
          rw [← sum_sdiff (subset_univ (used c A x)), husedx_eq, sum_pair hj0i0]; ring
        by_contra! hgt10
        have hR11 : R.card = 11 := by omega
        have hm13 : (Triples M).card = 13 := by omega
        have hcj1 : csz c j₀ = 1 := by omega
        have hci1 : csz c i₀ = 1 := by omega
        -- Since m = 13 and Tx is a quad, q_M = 1, so ALL other blocks (including T₀ and all of R) have size 3!
        have hqM1 : (M.filter fun b => b.card = 4).card = 1 := by
          have hb := large_quad_budget hL hM
          have hpos : 1 ≤ (M.filter fun b => b.card = 4).card :=
            card_pos.mpr ⟨Tx.1, mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, hTx4⟩⟩
          omega
        have hT0_c3 : T₀.1.card = 3 := by
          have h3 : 3 ≤ T₀.1.card := (mem_filter.mp T₀.2).2
          have h4 : T₀.1.card ≤ 4 := QuadFrame.maxSize hL T₀.1 (QuadCore.subset hM (mem_filter.mp T₀.2).1)
          have hne4 : T₀.1.card ≠ 4 := fun h4' => by
            have hsub : ({Tx.1, T₀.1} : S) ⊆ M.filter fun b => b.card = 4 := fun b hb => by
              rcases (show b = Tx.1 ∨ b = T₀.1 by simpa using hb) with rfl | rfl
              · exact mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, hTx4⟩
              · exact mem_filter.mpr ⟨(mem_filter.mp T₀.2).1, h4'⟩
            have h2 := card_le_card hsub; rw [card_pair (fun e => hT₀_ne_Tx (Subtype.ext e).symm)] at h2; omega
          omega
        -- Every j ∈ F has csz j ≤ 3 (since every block of a size ≥ 3 color meets Tx \ {x} of size 3!)
        let F := (univ : Finset I) \ used c A x
        have hFc : F.card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux_eq2]
        have hcsz_le3 (j : I) (hj : j ∈ F) : csz c j ≤ 3 := by
          by_contra! hge4
          have hmeet (T : ↑(Triples M)) (hT : T ∈ cblk c j) : (T.1 ∩ (Tx.1.erase x)).Nonempty := by
            have hcT : c T = j := (mem_filter.mp hT).2
            obtain ⟨W', hW', hTW⟩ := rebalance_one hc hbal (T := T) (j := i₀) (by rw [hcT, hci1]; omega)
            have hW'eq : W' = Tx := card_le_one.mp (show (cblk c i₀).card ≤ 1 by rw [← csz, hci1])
              W' hW' Tx (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
            subst hW'eq
            obtain ⟨v, hv⟩ := hTW
            have hvx : v ≠ x := fun e => (mem_sdiff.mp hj).2 (mem_union_left _ (mem_tc.mpr ⟨T, e ▸ (mem_inter.mp hv).1, hcT⟩))
            exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_erase.mpr ⟨hvx, (mem_inter.mp hv).2⟩⟩⟩
          choose f hf using hmeet
          have hle : (cblk c j).card ≤ (Tx.1.erase x).card := by
            refine card_le_card_of_injOn (fun T => if h : T ∈ cblk c j then f T h else x) ?_ ?_
            · intro T hT; have hT' : T ∈ cblk c j := mem_coe.mp hT; simp only [hT', dite_true]; exact (mem_inter.mp (hf T hT')).2
            · intro T hT U hU heq
              have hT' : T ∈ cblk c j := mem_coe.mp hT; have hU' : U ∈ cblk c j := mem_coe.mp hU
              simp only [hT', hU', dite_true] at heq
              by_contra hne
              exact hc T U hne ⟨f T hT', mem_inter.mpr ⟨(mem_inter.mp (hf T hT')).1, heq ▸ (mem_inter.mp (hf U hU')).1⟩⟩
                ((mem_filter.mp hT').2.trans (mem_filter.mp hU').2.symm)
          rw [card_erase_of_mem hTxx, hTx4] at hle; change csz c j ≤ 3 at hle; omega
        -- Since ∑_{j ∈ F} csz j = 11 and |F| = 4 and each ≤ 3, at least 3 colors in F have csz = 3!
        let F3 := F.filter (fun j => csz c j = 3)
        have hF3_card : 3 ≤ F3.card := by
          have hs : ∑ j ∈ F, csz c j ≤ ∑ j ∈ F, (2 + if csz c j = 3 then 1 else 0) :=
            sum_le_sum fun j hj => by have := hcsz_le3 j hj; split_ifs <;> omega
          rw [sum_add_distrib, sum_const, smul_eq_mul, hFc, sum_boole] at hs
          have hFsum : ∑ j ∈ F, csz c j = 11 := by change ∑ j ∈ (univ : Finset I) \ used c A x, csz c j = 11; omega
          rw [hFsum] at hs; change 11 ≤ 4 * 2 + F3.card at hs; omega
        -- EVERY j ∈ F3 has its 3 blocks covering ALL 3 vertices of Tx \ {x} AND ALL 3 vertices of T₀!
        have hF3_cover_Tx (j : I) (hj : j ∈ F3) : Tx.1.erase x ⊆ (cblk c j).biUnion Subtype.val := by
          have hjF : j ∈ F := (mem_filter.mp hj).1
          have hj3 : csz c j = 3 := (mem_filter.mp hj).2
          have hmeet (T : ↑(Triples M)) (hT : T ∈ cblk c j) : (T.1 ∩ (Tx.1.erase x)).Nonempty := by
            have hcT : c T = j := (mem_filter.mp hT).2
            obtain ⟨W', hW', hTW⟩ := rebalance_one hc hbal (T := T) (j := i₀) (by rw [hcT, hci1, hj3])
            have hW'eq : W' = Tx := card_le_one.mp (show (cblk c i₀).card ≤ 1 by rw [← csz, hci1])
              W' hW' Tx (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
            subst hW'eq
            obtain ⟨v, hv⟩ := hTW
            have hvx : v ≠ x := fun e => (mem_sdiff.mp hjF).2 (mem_union_left _ (mem_tc.mpr ⟨T, e ▸ (mem_inter.mp hv).1, hcT⟩))
            exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_erase.mpr ⟨hvx, (mem_inter.mp hv).2⟩⟩⟩
          choose f hf using hmeet
          have him_eq : (cblk c j).attach.image (fun T => f T.1 T.2) = Tx.1.erase x := by
            apply eq_of_subset_of_card_le
            · intro v hv; obtain ⟨T, _, rfl⟩ := mem_image.mp hv; exact (mem_inter.mp (hf T.1 T.2)).2
            · rw [card_image_of_injective _ (fun T U heq => by
                by_contra hne
                have hne' : T.1 ≠ U.1 := fun e => hne (Subtype.ext e)
                exact hc T.1 U.1 hne' ⟨f T.1 T.2, mem_inter.mpr ⟨(mem_inter.mp (hf T.1 T.2)).1, heq ▸ (mem_inter.mp (hf U.1 U.2)).1⟩⟩
                  ((mem_filter.mp T.2).2.trans (mem_filter.mp U.2).2.symm)),
                card_attach, card_erase_of_mem hTxx, hTx4]; exact hj3.ge
          intro v hv
          rw [← him_eq] at hv; obtain ⟨T, _, rfl⟩ := mem_image.mp hv
          exact mem_biUnion.mpr ⟨T.1, T.2, (mem_inter.mp (hf T.1 T.2)).1⟩
        -- So EVERY u ∈ Tx \ {x} lies in Tx PLUS at least 3 blocks from F3 ⇒ td M u ≥ 4 ⇒ pd M u ≤ 2!
        have hu_pd_le2 (u : V) (hu : u ∈ Tx.1.erase x) : pd M u ≤ 2 := by
          have hsub : insert i₀ F3 ⊆ tc c u := fun j hj => by
            rcases mem_insert.mp hj with rfl | hj3
            · exact mem_tc.mpr ⟨Tx, (mem_erase.mp hu).2, rfl⟩
            · obtain ⟨T, hT, huT⟩ := mem_biUnion.mp (hF3_cover_Tx j hj3 hu)
              exact mem_tc.mpr ⟨T, huT, (mem_filter.mp hT).2⟩
          have hi0_not : i₀ ∉ F3 := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (by simp [husedx_eq])
          have htd4 : 4 ≤ td M u := by
            have h := card_le_card hsub; rw [card_insert_of_notMem hi0_not, tc_card hc] at h; omega
          have hq1 : 1 ≤ (M.filter fun b => b.card = 4 ∧ u ∈ b).card :=
            card_pos.mpr ⟨Tx.1, mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, hTx4, (mem_erase.mp hu).2⟩⟩
          have hbq := d_bound_quad hM u
          omega
        -- Therefore NO u ∈ Tx \ {x} can be in Z (since z ∈ Z has rdeg ≥ 6 ⇒ pd ≥ 7)!
        -- Hence Z ⊆ {w₀}, so P.card ≤ (pz w₀).card ≤ 1!
        -- Wait: what if |P| = 1? For R.card = 11, 56 ≤ 21 + 33 + 2 * 1 = 56 IS TIGHT!
        -- So ALSO prove |P| ≥ 2 (or 4)! Specifically, EVERY j ∈ F3 covers Tx \ {x} (3 vertices outside Y!),
        -- AND EVERY block of j ∈ F3 has size 3! So each j ∈ F3 covers AT MOST 3 * 2 = 6 vertices of Y (misses ≥ 1 of Y)!
        -- Hence EACH of the 3 colors in F3 needs ≥ 1 pair in P ⇒ P.card ≥ 3!
        have hZ_sub_w0 : Z ⊆ {w₀} := fun z hz => by
          rw [mem_singleton]; by_contra hzw0
          have hzTx : z ∈ Tx.1.erase x := hTx_eq_Ww0.symm ▸ mem_erase.mpr ⟨hzw0, hzW hz⟩
          have hpd2 := hu_pd_le2 z hzTx
          have hspz := residual_split hA z; have hrz6 := (hpz_bounds z hz).2.2.2; omega
        have hP_le1 : P.card ≤ 1 := by
          calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
            _ ≤ ∑ z ∈ ({w₀} : B), (pz z).card := sum_le_sum_of_subset_of_nonneg hZ_sub_w0 (fun _ _ _ => Nat.zero_le _)
            _ = (pz w₀).card := sum_singleton _ _
            _ ≤ 1 := hpzw0_le1
        have hP_ge3 : 3 ≤ P.card := by
          have hmiss (j : I) (hj : j ∈ F3) : 1 ≤ (P.filter (fun p => p.2 = j)).card := by
            have hjF : j ∈ F := (mem_filter.mp hj).1
            have hj3 : csz c j = 3 := (mem_filter.mp hj).2
            -- Each block T ∈ cblk c j has size 3 and meets Tx \ {x} (disjoint from Y!), so |T ∩ Y| ≤ 2!
            have hcovY : ((cblk c j).biUnion (fun T => T.1 ∩ Y)).card ≤ 6 := by
              calc ((cblk c j).biUnion (fun T => T.1 ∩ Y)).card
                  ≤ ∑ T ∈ cblk c j, (T.1 ∩ Y).card := card_biUnion_le
                _ ≤ ∑ _T ∈ cblk c j, 2 := sum_le_sum fun T hT => by
                    have hTne : T ≠ Tx := fun e => (mem_sdiff.mp hjF).2 (by rw [← (mem_filter.mp hT).2, e, husedx_eq]; exact mem_insert_of_mem (mem_singleton_self i₀))
                    have hT3 : T.1.card = 3 := by
                      have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
                      have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
                      have hne4 : T.1.card ≠ 4 := fun h4' => by
                        have hsub : ({Tx.1, T.1} : S) ⊆ M.filter fun b => b.card = 4 := fun b hb => by
                          rcases (show b = Tx.1 ∨ b = T.1 by simpa using hb) with rfl | rfl
                          · exact mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, hTx4⟩
                          · exact mem_filter.mpr ⟨(mem_filter.mp T.2).1, h4'⟩
                        have h2 := card_le_card hsub; rw [card_pair (fun e => hTne (Subtype.ext e).symm)] at h2; omega
                      omega
                    -- T meets Tx \ {x} at some u ∉ Y!
                    obtain ⟨W', hW', hTW⟩ := rebalance_one hc hbal (T := T) (j := i₀) (by rw [(mem_filter.mp hT).2, hci1, hj3])
                    have hW'eq : W' = Tx := card_le_one.mp (show (cblk c i₀).card ≤ 1 by rw [← csz, hci1])
                      W' hW' Tx (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
                    subst W'
                    obtain ⟨u, hu⟩ := hTW
                    have huT : u ∈ T.1 := (mem_inter.mp hu).1
                    have huTx : u ∈ Tx.1 := (mem_inter.mp hu).2
                    have huY : u ∉ Y := fun hy => by
                      by_cases hux : u = x
                      · exact hxY (hux ▸ hy)
                      · exact (mem_sdiff.mp (mem_erase.mp (hTx_subW (mem_erase.mpr ⟨hux, huTx⟩))).2).2 (mem_insert_of_mem hy)
                    have hsub : T.1 ∩ Y ⊆ T.1.erase u := fun v hv =>
                      mem_erase.mpr ⟨fun e => huY (e ▸ (mem_inter.mp hv).2), (mem_inter.mp hv).1⟩
                    have := card_le_card hsub; rw [card_erase_of_mem huT, hT3] at this; exact this
                _ = 6 := by rw [sum_const, smul_eq_mul]; change csz c j * 2 = 6; omega
            obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Y \ (cblk c j).biUnion (fun T => T.1 ∩ Y)).card by
              have := card_sdiff_add_card_inter Y ((cblk c j).biUnion (fun T => T.1 ∩ Y))
              have hle : (Y ∩ (cblk c j).biUnion (fun T => T.1 ∩ Y)).card ≤ 6 :=
                (card_le_card inter_subset_right).trans hcovY
              omega)
            obtain ⟨hyY, hynot⟩ := mem_sdiff.mp hy
            have hjy : j ∈ used c A y := by
              have hun := hfull y hyY
              have hm : j ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ j
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hjF).2
            rcases mem_union.mp hjy with ht | hp
            · obtain ⟨T, hyT, hcT⟩ := mem_tc.mp ht
              exact (hynot (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hcT⟩, mem_inter.mpr ⟨hyT, hyY⟩⟩)).elim
            · obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp hp
              exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpj ▸ (mem_sdiff.mp hjF).2, ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩⟩, hpj⟩⟩
          have hdisj : (F3 : Set I).PairwiseDisjoint (fun j => P.filter (fun p => p.2 = j)) := fun a _ b _ hab =>
            disjoint_left.mpr fun p ha hb => hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
          calc 3 ≤ F3.card := hF3_card
            _ = ∑ _j ∈ F3, 1 := by simp
            _ ≤ ∑ j ∈ F3, (P.filter (fun p => p.2 = j)).card := sum_le_sum hmiss
            _ = (F3.biUnion (fun j => P.filter (fun p => p.2 = j))).card := (card_biUnion hdisj).symm
            _ ≤ P.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
        omega
      -- Now R.card ≤ 10 ⇒ P.card ≥ 3 ⇒ Z.card ∈ {2, 3}!
      -- For EVERY u ∈ Z ∩ (Tx \ {x}): u avoids ALL other vertices of Tx \ {x} (by linearity with Tx!),
      -- so nb E u \ Y ⊆ {w₀} ⇒ |nb E u ∩ Y| ≥ 5 (and if w₀ ∈ Z then |nb E u ∩ Y| ≥ 6)!
      have hP_ge3 : 3 ≤ P.card := by omega
      have hZ_ge2 : 2 ≤ Z.card := by
        have hle : P.card ≤ Z.card * 2 := by
          calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
            _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
            _ = Z.card * 2 := by simp [smul_eq_mul]
        omega
      have hu_deg5 (u : V) (huZ : u ∈ Z) (huw0 : u ≠ w₀) :
          (nb E u \ Y ⊆ {w₀}) ∧ 5 ≤ (nb E u ∩ Y).card := by
        have huTx : u ∈ Tx.1 := (mem_erase.mp (hTx_eq_Ww0.symm ▸ mem_erase.mpr ⟨huw0, hzW huZ⟩)).2
        have hsub : nb E u \ Y ⊆ {w₀} := fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY huZ (mem_nb.mpr h)
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          rw [mem_singleton]; by_contra hww0
          have hwTx : w ∈ Tx.1 := (mem_erase.mp (hTx_eq_Ww0.symm ▸ mem_erase.mpr ⟨hww0, hwW⟩)).2
          exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1) huTx hwTx
            (mem_sdiff.mp (mem_nb.mp hwe)).1
        have hsp := card_sdiff_add_card_inter (nb E u) Y
        rw [nb_card hrem2] at hsp; change (nb E u \ Y).card + (nb E u ∩ Y).card = rdeg M A u at hsp
        have hle := card_le_card hsub; rw [card_singleton] at hle
        have hru := (hpz_bounds u huZ).2.2.2
        exact ⟨hsub, by omega⟩
      -- If ∃ u ∈ Z with (pz u).card = 2: u ≠ w₀ (since pz w₀ ≤ 1), so |nb E u ∩ Y| ≥ 5 ⇒ |(nb E u ∩ Y) ∪ Py| = 7 = |Y|!
      -- Then hcross_bound gives e_E + sU + 7 ≤ 14 + P.card ⇒ e_E ≤ 5 + P.card!
      -- Check:
      --   Z.card = 2: P.card ≤ 4 (≤ 3 if w₀ ∈ Z):
      --     if w₀ ∉ Z: e_E ≥ 5 + 5 = 10 > 5 + 4 = 9!
      --     if w₀ ∈ Z: u ∈ Z \ {w₀} has nb E u \ Y ⊆ {w₀} and w₀ ∈ Z (independent!) ⇒ |nb E u ∩ Y| ≥ 6 ⇒ 6 + 2 = 8 > 7!
      --   Z.card = 3: e_E ≥ 15!
      --     if ∃ z with pz = 2: 15 ≤ e_E ≤ 5 + P.card ≤ 11, dead!
      --     if pz = 1 for all 3 (P.card = 3): y₀ ∈ T₀ ∩ Y has |used y₀| ≥ 5 ⇒ 15 + 2 + 1 = 18 > 14 + 3 = 17!
      by_cases hex2 : ∃ z ∈ Z, (pz z).card = 2
      · obtain ⟨u, huZ, hup2⟩ := hex2
        have huw0 : u ≠ w₀ := fun e => by rw [e] at hup2; omega
        obtain ⟨hsub_w0, hu5⟩ := hu_deg5 u huZ huw0
        obtain ⟨_, _, _, _, Py, hPyY, hPyD, hPyc, hPyU⟩ := hpz2_props huZ hup2
        have hS_eq : (nb E u ∩ Y) ∪ Py = Y := eq_of_subset_of_card_le (union_subset inter_subset_right hPyY)
          (by rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPyD.symm), hPyc, hY]; omega)
        have h5 := hpz2_five huZ hup2
        have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
          (fun y hy => h5.trans (card_le_card (hPyU y (hS_eq.symm ▸ hy))))
        rw [hY] at hcb
        by_cases hZ3 : Z.card = 3
        · have he15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
            calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
              _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
          omega
        · have hZ2 : Z.card = 2 := by omega
          by_cases hw0Z : w₀ ∈ Z
          · -- u avoids w₀ too (since Z is independent!), so |nb E u ∩ Y| ≥ 6 ⇒ 6 + 2 = 8 > 7!
            have hemp : nb E u \ Y = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
              have hww0 : w = w₀ := mem_singleton.mp (hsub_w0 hw)
              subst hww0
              exact hZind u w huZ hw0Z (mem_nb.mp (mem_sdiff.mp hw).1)
            have hsp := card_sdiff_add_card_inter (nb E u) Y
            rw [hemp, card_empty, zero_add, nb_card hrem2] at hsp
            have hru := (hpz_bounds u huZ).2.2.2
            have hle : ((nb E u ∩ Y) ∪ Py).card ≤ Y.card :=
              card_le_card (union_subset inter_subset_right hPyY)
            rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left hPyD.symm), hPyc, hY] at hle
            change (nb E u ∩ Y).card = rdeg M A u at hsp; omega
          · -- w₀ ∉ Z, Z.card = 2: both z ∈ Z have |nb E z ∩ Y| ≥ 5 ⇒ e_E ≥ 10, while P.card ≤ 4 ⇒ e_E ≤ 9!
            have he10 : 10 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
              calc 10 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ2]
                _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => (hu_deg5 z hz (fun e => hw0Z (e ▸ hz))).2
            have hP4 : P.card ≤ 4 := by
              calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
                _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by have := hpz_bounds z hz; omega
                _ = 4 := by rw [sum_const, smul_eq_mul, hZ2]
            omega
      · push Not at hex2
        have hP_leZ : P.card ≤ Z.card := by
          calc P.card = ∑ z ∈ Z, (pz z).card := hpz_sum
            _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hpz_bounds z hz; have := hex2 z hz; omega
            _ = Z.card := by simp
        have hZ3 : Z.card = 3 := by omega
        have hP3 : P.card = 3 := by omega
        obtain ⟨y₀, hy₀⟩ := card_pos.mp (by omega : 0 < (T₀.1 ∩ Y).card)
        obtain ⟨hy₀T, hy₀Y⟩ := mem_inter.mp hy₀
        have hy₀5 : 5 ≤ (used c A y₀).card := by
          have hsub : insert j₀ ((univ : Finset I) \ used c A x) ⊆ used c A y₀ := fun j hj => by
            rcases mem_insert.mp hj with rfl | hjF
            · exact mem_union_left _ (mem_tc.mpr ⟨T₀, hy₀T, hcT₀⟩)
            · have hun := hfull y₀ hy₀Y
              have hm : j ∈ used c A x ∪ used c A y₀ := by rw [hun]; exact mem_univ j
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hjF).2
          have hj₀not : j₀ ∉ (univ : Finset I) \ used c A x := fun h =>
            (mem_sdiff.mp h).2 (by simp [husedx_eq])
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hj₀not, card_sdiff_of_subset (subset_univ _), card_univ,
            Fintype.card_fin, hux_eq2] at hle
          exact hle
        have hcb := hcross_bound {y₀} (singleton_subset_iff.mpr hy₀Y) 5 (by omega)
          (fun y hy => by rw [mem_singleton.mp hy]; exact hy₀5)
        have he15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
          calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
            _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum fun z hz => by have := hdegY_lb z hz; omega
        rw [card_singleton] at hcb; omega

-- ============================================================
-- Section 5: Close H1 via CanAbsorb
-- ============================================================

private lemma absorbed_eq (A : Assign) :
    (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e; simp only [mem_biUnion, mem_univ, true_and, classes, mem_image, mem_filter]
  constructor
  · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩

private lemma class_mem {A : Assign} {i : I} {e : B} :
    e ∈ classes A i ↔ (e, i) ∈ A := by
  simp only [classes, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a, j⟩, ⟨hA, rfl⟩, rfl⟩; exact hA
  · intro hA; exact ⟨(e, i), ⟨hA, rfl⟩, rfl⟩

theorem of_six_colors_pd8 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 8) (h6 : ∃ c : Paint M 6, Proper c) :
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  classical
  have heq (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have hd' (v : V) : pd M v ≤ 8 := heq v ▸ hd v
  obtain ⟨c, hc, hbal⟩ := exists_balanced_paint h6
  obtain ⟨A, hA, hmin⟩ := exists_min_phi c
  exfalso
  apply QuadCore.noAbsorption hM
  have hrdeg_eq (v : V) :
      ((M.filter (fun e : Block => e.card = 2 ∧ v ∈ e)) \ univ.biUnion (classes A)).card =
        rdeg M A v := by
    rw [absorbed_eq]
    congr 1; ext e
    simp only [Pairs, remaining, mem_sdiff, mem_filter]
    tauto
  refine ⟨6, by decide, c, classes A, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he; exact (hA.1 (e, i) (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 (e, i) (class_mem.mp he) (f, i) (class_mem.mp hf)
      (fun eq => hn (congrArg Prod.fst eq))).2 rfl
  · intro T e he; exact (hA.1 (e, c T) (class_mem.mp he)).2 T rfl
  · intro v; rw [hrdeg_eq]; have := rdeg_le_six hL hM hd' hc hbal hA hmin v; omega
  · intro W hW hne
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, hv, ?_⟩
    rw [absorbed_eq]
    have hemp : ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heR, hve, heW⟩ := mem_filter.mp he
      obtain ⟨w, _, rfl⟩ := ends (pair2 (mem_sdiff.mp heR).1) hve
      have hrv : 6 ≤ rdeg M A v := by
        have h := (mem_filter.mp (hW hv)).2; rw [hrdeg_eq] at h; omega
      have hrw : 6 ≤ rdeg M A w := by
        have h := (mem_filter.mp (hW (heW (show w ∈ ({v, w} : B) by simp)))).2; rw [hrdeg_eq] at h; omega
      exact no_tight_six_edge hM hd' hc hA hmin heR hrv hrw
    change ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card ≤ 1
    rw [hemp, card_empty]; decide

end E19H4H1Color6

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro L M hL hM hd h6
  exact E19H4H1Color6.of_six_colors_pd8 hL hM hd h6
