import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-! Partial lemmas for the degree-seven quad-frame leaf. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19QuadSevenAbsorption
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

private lemma mem_tc {M : S} {c : Paint M 6} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma used_card {M : S} {c : Paint M 6} {A : Assign} (hc : Proper c)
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

private lemma valid_sub {M : S} {c : Paint M 6} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e,i) A) := by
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

private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x,y} : B) = {y,x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x,y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x,y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x,y} : B)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y
      simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x,z} : B) := heq ▸ (by simp : y ∈ ({x,y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h
  have := (mem_filter.mp (mem_nb.mp h)).2
  simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x,y} : B) ∈ Pairs M) : x ≠ y := by
  intro he
  subst y
  exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma d_bound {L M : S} (hC : QuadCore L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma used_sub {M : S} {c : Paint M 6} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

private lemma fresh_erase {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro hi
  obtain ⟨q,hq,he⟩ := mem_image.mp hi
  exact (hA.2 q (mem_erase.mp hq).2 p hp (mem_erase.mp hq).1).1 he

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  change ((A.erase p).filter _).card + _ = _
  rw [filter_erase]
  split_ifs with hx
  · have h := card_erase_add_one (mem_filter.mpr ⟨hp, hx⟩ : p ∈ ai A x)
    exact h
  · change ((ai A x).erase p).card + 0 = (ai A x).card
    rw [erase_eq_of_notMem (show p ∉ ai A x by simp [ai, hx]), add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + (if x ∈ p.1 then 1 else 0) := by
  unfold ac ai
  rw [filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
  · rw [add_zero]

/-- The first absorbed pair gains two points. The second gains one. -/
private def value (n : ℕ) := if n = 0 then 0 else if n = 1 then 2 else 3
private def weight (M : S) (A : Assign) (x : V) := if pd M x = 7 then value (ac A x) else 0
private def score (M : S) (A : Assign) := ∑ x : V, weight M A x

private lemma value_mono : Monotone value := by
  intro i j hij
  unfold value
  split_ifs <;> omega

private lemma best {M : S} (c : Paint M 6) :
    ∃ A, Valid c A ∧ (∀ D, Valid c D → score M D ≤ score M A) ∧
      (∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) := by
  classical
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image cand (score M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  let wins := cand.filter fun A => score M A = score M D
  obtain ⟨A, hA, hcard⟩ := exists_max_image wins card ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  have ha := (mem_filter.mp hA).2
  exact ⟨A, (hm _).mp (mem_filter.mp hA).1,
    fun E hE => ha ▸ hmax E ((hm _).mpr hE),
    fun E hE hs => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hs.trans ha⟩)⟩

private lemma no_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmax : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    (used c A x ∪ used c A y) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let p : Entry := ({x,y},i)
  have hp : p ∉ A := fun h => hf (mem_image.mpr ⟨p, h, rfl⟩)
  have hv : Valid c (insert p A) := valid_ins hA he hf (by
    intro z hz hj
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact hi (mem_union_left _ hj)
    · exact hi (mem_union_right _ hj))
  have hle : score M A ≤ score M (insert p A) := by
    apply sum_le_sum
    intro z _
    unfold weight
    split_ifs
    · apply value_mono
      rw [insert_card_inc hp]
      omega
    · rfl
  have hn := hcard _ hv (le_antisymm (hmax _ hv) hle)
  rw [card_insert_of_notMem hp] at hn
  omega

private lemma no_add_gt {M : S} {c : Paint M 6} {A : Assign}
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    6 ≤ (used c A x).card + (used c A y).card := by
  have := card_union_le (used c A x) (used c A y)
  rw [hfull x y he hf, card_univ, Fintype.card_fin] at this
  exact this


private lemma swap_counts {A : Assign} {x y z : V} {i : I}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y,z} : B),i) ∈ A) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    D.card = A.card ∧ ac D x = ac A x + 1 ∧ ac D z + 1 = ac A z ∧
      ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
  let p : Entry := ({y,z},i)
  let q : Entry := ({x,y},i)
  have hq : q ∉ A.erase p := fun h => hf (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  change (insert q (A.erase p)).card = _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [card_insert_of_notMem hq, card_erase_add_one hp], ?_, ?_, ?_⟩
  · have h := erase_card_inc hp x
    rw [insert_card_inc hq]
    simp [hxy, hxz] at h
    simpa [q, hxy, h]
  · have h := erase_card_inc hp z
    rw [insert_card_inc hq]
    simpa [p, q, hxz.symm, hyz.symm] using h
  · intro w hwx hwz
    rw [insert_card_inc hq]
    simpa [p, q, hwx, hwz] using erase_card_inc hp w

private lemma score_swap {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hs : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) :
    score M D + weight M A x + weight M A z =
      score M A + weight M D x + weight M D z := by
  let R := ((univ : B).erase x).erase z
  have hz : z ∈ (univ : B).erase x := mem_erase.mpr ⟨hxz.symm, mem_univ _⟩
  have split (C : Assign) : (∑ v ∈ R, weight M C v) + weight M C z + weight M C x = score M C := by
    unfold score
    rw [show (∑ v ∈ R, weight M C v) + weight M C z = ∑ v ∈ (univ : B).erase x, weight M C v
      from sum_erase_add _ _ hz, sum_erase_add _ _ (mem_univ x)]
  have he : ∑ v ∈ R, weight M D v = ∑ v ∈ R, weight M A v := by
    apply sum_congr rfl
    intro w hw
    simp [weight, hs w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1]
  have h₁ := split A
  have h₂ := split D
  omega

private lemma swap_valid {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y,z} : B),i) ∈ A) (hn : i ∉ used c A x)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x,y} : B),i) (A.erase (({y,z} : B),i))) := by
  refine valid_ins (valid_sub hA (erase_subset _ _)) he
    (fun h => hf (image_subset_image (erase_subset _ _) h)) ?_
  intro w hw
  rcases (show w = x ∨ w = y by simpa using hw) with hwx | hwy
  · subst w
    exact fun h => hn (used_sub (erase_subset (({y,z} : B),i) A) x h)
  · subst w
    exact erase_free hA hp (by simp)


private lemma unused_pair {A : Assign} {x : V} (hx : ac A x = 0) {e : B} (he : x ∈ e) :
    e ∉ A.image Prod.fst := by
  rintro hh
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
  exact (Nat.ne_of_gt (card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩)) hx

private lemma single_eq {A : Assign} {z : V} (hz : ac A z = 1)
    {p q : Entry} (hp : p ∈ A) (hq : q ∈ A) (hzp : z ∈ p.1) (hzq : z ∈ q.1) : p = q := by
  obtain ⟨s, hs⟩ := card_eq_one.mp hz
  have eq (r : Entry) (hr : r ∈ A) (hzr : z ∈ r.1) : r = s :=
    mem_singleton.mp (hs ▸ (mem_filter.mpr ⟨hr,hzr⟩ : r ∈ ai A z))
  exact (eq p hp hzp).trans (eq q hq hzq).symm

private lemma high_single_of_miss {M : S} {A D : Assign} {x z : V}
    (hxz : x ≠ z) (hdx : pd M x = 7) (hx : ac A x = 0)
    (hxd : ac D x = ac A x + 1) (hzd : ac D z + 1 = ac A z)
    (hs : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) (hle : score M D ≤ score M A) :
    pd M z = 7 ∧ ac A z = 1 ∧ score M D = score M A := by
  have hh := score_swap (M := M) hxz hs
  unfold weight at hh
  rw [if_pos hdx, if_pos hdx, hx, hxd, hx] at hh
  simp only [value, Nat.reduceEqDiff, if_false, if_true, Nat.zero_add] at hh
  by_cases hd : pd M z = 7
  · rw [if_pos hd, if_pos hd] at hh
    split_ifs at hh <;> omega
  · simp [hd] at hh
    omega

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (g : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => g a = i), w a =
      ∑ a ∈ K.filter (fun a => g a ∈ F), w a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [eq_comm (a := g a)]
  rw [sum_ite_eq']

/-- Two triples per color can account for at most two neighbors plus their internal pairs. -/
private lemma sum_choose_two_inter_le {H : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    (U : Finset (Fin 12)) :
    ∑ b ∈ H, (b ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Fin 12)))
      (fun b => (b ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    have hpa' := Finset.mem_powersetCard.mp hpa
    have hpb' := Finset.mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hpa'.1 hx)).1, (Finset.mem_inter.mp (hpb'.1 hx)).1⟩
    have h2 : 2 ≤ (a ∩ b).card := hpa'.2 ▸ Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hsubU : H.biUnion (fun b => (b ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
    have hpb' := Finset.mem_powersetCard.mp hpb
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => (Finset.mem_inter.mp (hpb'.1 hx)).2, hpb'.2⟩
  calc ∑ b ∈ H, (b ∩ U).card.choose 2
      = ∑ b ∈ H, ((b ∩ U).powersetCard 2).card := by
        refine Finset.sum_congr rfl fun b _ => (Finset.card_powersetCard 2 (b ∩ U)).symm
    _ = (H.biUnion fun b => (b ∩ U).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.powersetCard 2).card := Finset.card_le_card hsubU
    _ = U.card.choose 2 := Finset.card_powersetCard 2 U

private def remaining (M : S) (A : Assign) := Pairs M \ A.image Prod.fst

private lemma residual_split {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A) (x : V) :
    PairDegree (remaining M A) x + ac A x = pd M x := by
  let F := (Pairs M).filter fun e => x ∈ e
  have he : F ∩ A.image Prod.fst = (ai A x).image Prod.fst := by
    ext e
    constructor
    · rintro h
      obtain ⟨hF,himg⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp himg
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_filter.mp hF).2⟩,rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have ⟨ha,hxp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hA.1 p ha).1,hxp⟩,mem_image.mpr ⟨p,ha,rfl⟩⟩
  have hc : (F ∩ A.image Prod.fst).card = ac A x := by
    rw [he]
    exact (card_image_of_injOn (by
      intro p hp q hq heq
      by_contra hne
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq)).trans rfl
  have hres : F \ A.image Prod.fst = (remaining M A).filter (fun e => x ∈ e) := by
    ext e
    simp only [F, remaining, mem_sdiff, mem_filter]
    tauto
  have h := card_sdiff_add_card_inter F (A.image Prod.fst)
  rw [hc, hres] at h
  exact h



private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private lemma class_mem {A : Assign} {i : I} {e : B} : e ∈ classes A i ↔ (e,i) ∈ A := by
  constructor
  · intro he
    obtain ⟨⟨a,j⟩,hp,hpe⟩ := mem_image.mp he
    have hpi := (mem_filter.mp hp).2
    cases hpe
    cases hpi
    exact (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma absorbed_eq (A : Assign) : (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨(e,i),class_mem.mp hi,rfl⟩
  · intro h
    obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,class_mem.mpr ha⟩


private lemma large_count {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (Triples M).card ≤ 13 := by
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle := card_le_card hsub
  obtain ⟨Q,hQL,hQ⟩ := QuadFrame.hasQuad hL
  have hpos : 0 < (L.filter fun b : B => b.card = 4).card :=
    card_pos.mpr ⟨Q,mem_filter.mpr ⟨hQL,hQ⟩⟩
  have h : 2 * (large L).card + 3 * (L.filter fun b : B => b.card = 4).card ≤ 30 := QuadFrame.budget hL
  omega

private lemma used_cover_mass {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} (h7 : pd M x = 7) (h0 : ac A x = 0)
    (hfull : ∀ y ∈ nb (Pairs M) x, used c A x ∪ used c A y = univ) :
    24 ≤ 11 * td M x +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ nb (Pairs M) x).card := by
  let Y := nb (Pairs M) x
  let F := (univ : Finset I) \ used c A x
  let T := (Triples M).attach
  let R := T.filter (fun b => c b ∈ F)
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  have hY : Y.card = 7 := (nb_card (fun _ => pair2) x).trans h7
  have ht : td M x ≤ 2 := by have h := d_bound hM x; omega
  have hF : F.card + td M x = 6 := by
    simpa only [F, card_univ, Fintype.card_fin, used_card hc hA, h0, add_zero] using
      card_sdiff_add_card_eq_card (subset_univ (used c A x))
  have hR : R.card + td M x ≤ 13 := by
    let Tx := ti (M := M) x
    have hd : Disjoint R Tx := disjoint_left.mpr fun a ha hb =>
      (mem_sdiff.mp (mem_filter.mp ha).2).2
        (mem_union_left _ (mem_tc.mpr ⟨a,(mem_filter.mp hb).2,rfl⟩))
    have hs : R ∪ Tx ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have h := (card_le_card hs).trans (by simpa only [T, card_attach] using large_count hL hM)
    rw [card_union_of_disjoint hd, show Tx.card = td M x from ti_card x] at h
    exact h
  have hcov (i : I) (hi : i ∈ F) :
      7 ≤ (∑ b ∈ T.filter (fun b => c b = i), z b) +
        ∑ p ∈ A.filter (fun p => p.2 = i), (p.1 ∩ Y).card := by
    have hsub : Y ⊆ ((T.filter fun b => c b = i).biUnion (fun b => b.1 ∩ Y)) ∪
        ((A.filter fun p => p.2 = i).biUnion (fun p => p.1 ∩ Y)) := by
      intro y hy
      have hiu : i ∈ used c A x ∪ used c A y := hfull y hy ▸ mem_univ _
      have hiy := (mem_union.mp hiu).resolve_left (mem_sdiff.mp hi).2
      rcases mem_union.mp hiy with h | h
      · obtain ⟨b,hyb,hbi⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_attach _ _,hbi⟩,
          mem_inter.mpr ⟨hyb,hy⟩⟩)
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hpi⟩,
          mem_inter.mpr ⟨hyp,hy⟩⟩)
    exact hY ▸ (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have hl := sum_le_sum hcov
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_group_colors T F c z,
    sum_group_colors A F Prod.snd (fun p => (p.1 ∩ Y).card)] at hl
  have hFilt : A.filter (fun p => p.2 ∈ F) = A.filter (fun p => p.2 ∉ used c A x) := by
    ext p
    simp [F]
  rw [hFilt] at hl
  change F.card * 7 ≤ (∑ b ∈ R, z b) +
    ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hl
  have hmass : ∑ b ∈ R, (z b).choose 2 ≤ 21 := by
    have hlin : Linear (Triples M) :=
      fun a ha b hb hab => QuadFrame.linear hL a
        (QuadCore.subset hM (mem_filter.mp ha).1) b (QuadCore.subset hM (mem_filter.mp hb).1) hab
    have h := sum_choose_two_inter_le hlin Y
    rw [hY, show Nat.choose 7 2 = 21 by decide] at h
    have hs := sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => c b ∈ F) T)
      (fun b _ _ => Nat.zero_le ((z b).choose 2))
    have heq : ∑ b ∈ T, (z b).choose 2 =
        ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 :=
      sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)
    exact hs.trans (heq.symm ▸ h)
  have hlin (b : ↑(Triples M)) : 2 * z b ≤ (z b).choose 2 + 3 := by
    have hb : z b ≤ 7 := (card_le_card inter_subset_right).trans_eq hY
    interval_cases z b <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlin b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
  change 24 ≤ 11 * td M x + 2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card
  omega

private lemma used_cover_count {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} (h7 : pd M x = 7) (h0 : ac A x = 0)
    (hfull : ∀ y ∈ nb (Pairs M) x, used c A x ∪ used c A y = univ) :
    ∃ p ∈ A, p.2 ∉ used c A x ∧ (p.1 ∩ nb (Pairs M) x).Nonempty := by
  have h := used_cover_mass hL hM hc hA h7 h0 hfull
  have hb := d_bound hM x
  by_contra! hn
  have hzero : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
      (p.1 ∩ nb (Pairs M) x).card) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [hn p (mem_filter.mp hp).1 (mem_filter.mp hp).2, card_empty]
  omega

/-- A seven-edge star has a pair that can share one of its six large-block colors. -/
theorem available_pair {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {x : V} (h7 : pairDegree M x = 7) :
    ∃ e ∈ Pairs M, x ∈ e ∧ ∃ i : I, ∀ a, c a = i → Disjoint a.1 e := by
  classical
  have heq : pd M x = pairDegree M x := by simp only [pd, Pairs, PairDegree, filter_filter]
  have hA : Valid c (∅ : Assign) := by simp [Valid]
  have h0 : ac (∅ : Assign) x = 0 := by simp [ac, ai]
  by_contra! hnone
  have hfull (y : V) (hy : y ∈ nb (Pairs M) x) :
      used c ∅ x ∪ used c ∅ y = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨a,hai,hdis⟩ := hnone {x,y} (mem_nb.mp hy) (by simp) i
    obtain ⟨v,hva,hvp⟩ := not_disjoint_iff.mp hdis
    rcases (show v = x ∨ v = y by simpa using hvp) with rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_tc.mpr ⟨a,hva,hai⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_tc.mpr ⟨a,hva,hai⟩))
  obtain ⟨p,hp,_,_⟩ := used_cover_count hL hM hc hA (heq.trans h7) h0 hfull
  exact notMem_empty _ hp

private lemma free_of_compatible {M : S} {c : Paint M 6} {e : B} {i : I}
    (h : ∀ a, c a = i → Disjoint a.1 e) :
    ∀ v ∈ e, i ∉ used c ∅ v := by
  intro v hv hi
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨a,hva,hac⟩ := mem_tc.mp hi
    exact disjoint_left.mp (h a hac) hva hv
  · simp [pc, ai] at hi

private lemma maximal_extension {M : S} {c : Paint M 6} {D : Assign} (hD : Valid c D) :
    ∃ A, D ⊆ A ∧ Valid c A ∧
      ∀ x y : V, ({x,y} : B) ∈ remaining M A → used c A x ∪ used c A y = univ := by
  classical
  let choices := ((Pairs M).product (univ : Finset I)).powerset.filter
    fun A => D ⊆ A ∧ Valid c A
  have hmem (A : Assign) : A ∈ choices ↔ D ⊆ A ∧ Valid c A := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · rintro ⟨hDA,hA⟩
      exact mem_filter.mpr ⟨mem_powerset.mpr (fun p hp =>
        mem_product.mpr ⟨(hA.1 p hp).1,mem_univ _⟩),hDA,hA⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image choices card ⟨D,(hmem D).mpr ⟨Subset.rfl,hD⟩⟩
  obtain ⟨hDA,hval⟩ := (hmem A).mp hA
  refine ⟨A,hDA,hval,fun x y he => ?_⟩
  apply eq_univ_of_forall
  intro i
  by_contra hi
  obtain ⟨he,hf⟩ := mem_sdiff.mp he
  let p : Entry := ({x,y},i)
  have hp : p ∉ A := fun h => hf (mem_image.mpr ⟨p,h,rfl⟩)
  have hv := valid_ins hval he hf (i := i) (by
    intro v hv hiv
    rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
    · exact hi (mem_union_left _ hiv)
    · exact hi (mem_union_right _ hiv))
  have hle := hmax (insert p A) ((hmem _).mpr ⟨hDA.trans (subset_insert _ _),hv⟩)
  rw [card_insert_of_notMem hp] at hle
  omega

private lemma residual_edge_palettes {L M : S} (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ remaining M A → used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A)
    (hx : 6 ≤ PairDegree (remaining M A) x) (hy : 6 ≤ PairDegree (remaining M A) y) :
    pd M x = 7 ∧ pd M y = 7 ∧ td M x = 2 ∧ td M y = 2 ∧
      Disjoint (used c A x) (used c A y) := by
  have hm := card_union_le (used c A x) (used c A y)
  rw [hfull x y he, card_univ, Fintype.card_fin, used_card hc hA, used_card hc hA] at hm
  have hbx := d_bound hM x
  have hby := d_bound hM y
  have hsx := residual_split hA x
  have hsy := residual_split hA y
  have hdx := hd x
  have hdy := hd y
  have hsum : td M x + ac A x + (td M y + ac A y) = 6 := by omega
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  have hi := card_union_add_card_inter (used c A x) (used c A y)
  rw [hfull x y he,card_univ,Fintype.card_fin,used_card hc hA,used_card hc hA,hsum] at hi
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
 
private lemma finish_absorption {L M : S} (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ remaining M A → used c A x ∪ used c A y = univ)
    (hhit : ∀ v, pd M v = 7 → 0 < ac A v)
    (hforest : ∀ W : B, W ⊆ univ.filter (fun v => pd M v = 7) →
      (∀ v ∈ W, 6 ≤ PairDegree (remaining M A) v) → W.Nonempty →
      ∃ x ∈ W, ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1) :
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  exfalso
  apply QuadCore.noAbsorption hM
  have heq (v : V) :
      ((M.filter (fun e : Block => e.card = 2 ∧ v ∈ e)) \ univ.biUnion (classes A)).card =
        PairDegree (remaining M A) v := by
    rw [absorbed_eq]
    congr 1
    ext e
    simp only [Pairs, remaining, mem_sdiff, mem_filter]
    tauto
  refine ⟨6,by decide,c,classes A,hc,?_,?_,?_,?_,?_⟩
  · intro i e he
    exact (hA.1 (e,i) (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 (e,i) (class_mem.mp he) (f,i) (class_mem.mp hf)
      (fun eq => hn (congrArg Prod.fst eq))).2 rfl
  · intro T e he
    exact (hA.1 (e,c T) (class_mem.mp he)).2 T rfl
  · intro v
    rw [heq]
    have h := residual_split hA v
    have hv := hd v
    by_cases hd7 : pd M v = 7
    · have := hhit v hd7
      omega
    · omega
  · intro W hW hne
    have htight (v : V) (hv : v ∈ W) : PairDegree (remaining M A) v = 6 := by
      have h := (mem_filter.mp (hW hv)).2
      rw [heq] at h
      omega
    let U := W.filter fun v => pd M v = 7
    rw [absorbed_eq]
    by_cases hU : W ⊆ U
    · obtain ⟨v,hv,hle⟩ := hforest W (by
        intro x hx
        have ht := (mem_filter.mp (hU hx)).2
        exact mem_filter.mpr ⟨mem_univ _,ht⟩) (fun v hv => (htight v hv).ge) hne
      exact ⟨v,hv,hle⟩
    · obtain ⟨v,hv,hvU⟩ := not_subset.mp hU
      have hv7 : pd M v ≠ 7 := fun h => hvU (mem_filter.mpr ⟨hv,h⟩)
      refine ⟨v,hv,?_⟩
      have hemp : ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,hve,heW⟩ := mem_filter.mp he
        obtain ⟨w,_,rfl⟩ := ends (pair2 (mem_sdiff.mp he).1) hve
        exact hv7 (residual_edge_palettes hM hd hc hA hfull he
          (htight v hv).ge (htight w (heW (by simp))).ge).1
      change ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card ≤ 1
      rw [hemp,card_empty]
      decide

/-- With six large-block colors, a unique degree-seven point can always be absorbed. -/
theorem of_unique_seven {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 7) {c : Paint M 6} (hc : Proper c)
    (x : V) (hx : pairDegree M x = 7)
    (hu : ∀ y : V, pairDegree M y = 7 → y = x) :
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  classical
  obtain ⟨e,he,hxe,i,hi⟩ := available_pair hL hM hc hx
  have hv : Valid c (insert (e,i) ∅) :=
    valid_ins (by simp [Valid]) he (by simp) (free_of_compatible hi)
  obtain ⟨A,hsub,hA,hfull⟩ := maximal_extension hv
  have heA : (e,i) ∈ A := hsub (mem_insert_self _ _)
  have hxA : 0 < ac A x := card_pos.mpr ⟨(e,i),mem_filter.mpr ⟨heA,hxe⟩⟩
  have heq (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  refine finish_absorption hM (fun v => heq v ▸ hd v) hc hA hfull
    (fun v hv => (hu v ((heq v).symm ▸ hv)) ▸ hxA) ?_
  intro W hW _ hn
  obtain ⟨v,hv⟩ := hn
  have hsingle : W ⊆ {x} := fun y hy =>
    mem_singleton.mpr (hu y ((heq y).symm ▸ (mem_filter.mp (hW hy)).2))
  refine ⟨v,hv,?_⟩
  have hzero : ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,_,hW'⟩ := mem_filter.mp he
    have hcard := card_le_card (hW'.trans hsingle)
    rw [card_singleton, pair2 (mem_sdiff.mp he).1] at hcard
    omega
  simp [hzero]

/-- Two adjacent degree-seven points can share the same absorbed pair. -/
theorem of_adjacent_sevens {L M : S} (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 7) {c : Paint M 6} (hc : Proper c)
    (x y : V) (hx : pairDegree M x = 7) (hy : pairDegree M y = 7)
    (he : ({x,y} : B) ∈ Pairs M) (hu : ∀ z : V, pairDegree M z = 7 → z ∈ ({x,y} : B)) :
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  classical
  have heq (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have hbound (v : V) (hv : v ∈ ({x,y} : B)) : (used c ∅ v).card ≤ 2 := by
    have h := d_bound hM v
    rw [heq] at h
    rw [used_card hc (by simp [Valid]), show ac (∅ : Assign) v = 0 by simp [ac,ai]]
    rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl <;> omega
  have hcard : (used c ∅ x ∪ used c ∅ y).card < (univ : Finset I).card := by
    have h := card_union_le (used c ∅ x) (used c ∅ y)
    have h1 := hbound x (by simp)
    have h2 := hbound y (by simp)
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hv : Valid c (insert (({x,y} : B),i) ∅) :=
    valid_ins (by simp [Valid]) he (by simp) (by
      intro v hv hiv
      rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
      · exact hi (mem_union_left _ hiv)
      · exact hi (mem_union_right _ hiv))
  obtain ⟨A,hsub,hA,hfull⟩ := maximal_extension hv
  have heA : (({x,y} : B),i) ∈ A := hsub (mem_insert_self _ _)
  refine finish_absorption hM (fun v => heq v ▸ hd v) hc hA hfull (fun v hv =>
    card_pos.mpr ⟨_,mem_filter.mpr ⟨heA,hu v ((heq v).symm ▸ hv)⟩⟩) ?_
  intro W hW _ hn
  obtain ⟨v,hv⟩ := hn
  have hWsub : W ⊆ ({x,y} : B) := fun v hv => hu v
    ((heq v).symm ▸ (mem_filter.mp (hW hv)).2)
  have hsize := pair2 he
  have hzero : ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,_,hW'⟩ := mem_filter.mp he
    obtain ⟨heP,heA'⟩ := mem_sdiff.mp he
    have heq' : e = {x,y} := eq_of_subset_of_card_le (hW'.trans hWsub) (by rw [hsize,pair2 heP])
    exact heA' (mem_image.mpr ⟨_,heA,heq'.symm⟩)
  exact ⟨v,hv,by simp [hzero]⟩


private lemma high_has_hit_of_small_large_degree {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hx : pd M x = 7) (htx : td M x ≤ 1) :
    0 < ac A x := by
  by_contra! h0
  have hx0 : ac A x = 0 := by omega
  let Y := nb (Pairs M) x
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 7 := (nb_card (fun _ => pair2) x).trans hx
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hm hcard (mem_nb.mp hy) (unused_pair hx0 (by simp))
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ insert x Y, p.1 = {y,z} ∧ ac A z = 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hyp,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,hyz,he⟩ := ends (pair2 (hA.1 p ha).1) hyp
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    have hxy := mem_pair_ne (mem_nb.mp hyY)
    have hxz : x ≠ z := by
      intro h
      exact unused_pair hx0 (show x ∈ p.1 by simp [he,h]) (mem_image.mpr ⟨p,ha,rfl⟩)
    have hpair : ({x,y} : B) ∈ Pairs M := mem_nb.mp hyY
    have hf := unused_pair (e := {x,y}) hx0 (by simp)
    let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
    have hD : Valid c D := swap_valid hA hp' hi hpair hf
    obtain ⟨_,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz.symm hp' hf
    obtain ⟨hz7,hz1,_⟩ := high_single_of_miss hxz hx hx0 hDx hDz hrest (hm D hD)
    have hnz : z ∉ Y := by
      intro hz
      have h := no_add_gt (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz)
        (unused_pair hx0 (by simp))
      rw [used_card hc hA, used_card hc hA, hx0,hz1] at h
      have hb := d_bound hM z
      omega
    exact ⟨y,hyY,z,by simp [hxz.symm,hnz],he,hz1⟩
  have hsize (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,he,_⟩ := hstep p hp
    have hzY : z ∉ Y := fun h => hz (mem_insert_of_mem h)
    have heq : p.1 ∩ Y = {y} := by ext v; simp [he,hy,hzY]
    simp [heq]
  have hmass := used_cover_mass hL hM hc hA hx hx0 hfull
  have hsum : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter,filter_filter]
      _ = P.card := by rw [sum_congr rfl hsize]; simp
  change 24 ≤ 11 * td M x +
    2 * (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) at hmass
  rw [hsum] at hmass
  have hcardP : P.card ≤ 4 := by
    let out := (univ : B) \ insert x Y
    have hcardOut : out.card = 4 := by
      rw [show out.card = _ from card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin,card_insert_of_notMem (not_self_nb x),hY]
    rw [← hcardOut]
    apply card_le_card_of_injOn (fun p => if hp : p ∈ P then (hstep p hp).choose_spec.2.choose else x)
    · intro p hp
      change p ∈ P at hp
      have hs := (hstep p hp).choose_spec.2.choose_spec
      change (if h : p ∈ P then _ else x) ∈ out
      rw [dif_pos hp]
      exact mem_sdiff.mpr ⟨mem_univ _,hs.1⟩
    · intro p hp q hq heq
      change p ∈ P at hp
      change q ∈ P at hq
      dsimp only at heq
      rw [dif_pos hp,dif_pos hq] at heq
      have hai := (hstep p hp).choose_spec.2.choose_spec
      have haq := (hstep q hq).choose_spec.2.choose_spec
      apply single_eq hai.2.2 (mem_filter.mp hp).1 (mem_filter.mp hq).1
      · let z : V := (hstep p hp).choose_spec.2.choose
        have hz : z ∈ ({(hstep p hp).choose,z} : B) := mem_insert_of_mem (mem_singleton_self z)
        exact Eq.mpr (congrArg (fun e : B => z ∈ e) hai.2.1) hz
      · let z : V := (hstep q hq).choose_spec.2.choose
        have hz : z ∈ ({(hstep q hq).choose,z} : B) := mem_insert_of_mem (mem_singleton_self z)
        exact Eq.mpr (congrArg (fun w : V => w ∈ q.1) heq)
          (Eq.mpr (congrArg (fun e : B => z ∈ e) haq.2.1) hz)
  omega

/-- Six large-block colors suffice when each degree-seven point meets at most one large block. -/
theorem of_small_large_degree_at_sevens {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 7) {c : Paint M 6} (hc : Proper c)
    (ht : ∀ v, pairDegree M v = 7 → largeDegree M v ≤ 1) :
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  classical
  have heq (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have heq' (v : V) : td M v = largeDegree M v := by simp only [td, Triples, PairDegree, filter_filter]
  have hd' (v : V) : pd M v ≤ 7 := heq v ▸ hd v
  obtain ⟨A,hA,hm,hcard⟩ := best c
  have hfull (x y : V) (he : ({x,y} : B) ∈ remaining M A) :
      used c A x ∪ used c A y = univ := no_add hA hm hcard (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  refine finish_absorption hM hd' hc hA hfull
    (fun v hv => high_has_hit_of_small_large_degree hL hM hc hA hm hcard hv
      (heq' v ▸ ht _ ((heq v).symm ▸ hv))) ?_
  intro W hW hlt hn
  obtain ⟨v,hv⟩ := hn
  have hempty : ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,hve,heW⟩ := mem_filter.mp he
    obtain ⟨w,_,rfl⟩ := ends (pair2 (mem_sdiff.mp he).1) hve
    have hw : w ∈ W := heW (by simp)
    have h1 := heq' v ▸ ht v ((heq v).symm ▸ (mem_filter.mp (hW hv)).2)
    have h2 := heq' w ▸ ht w ((heq w).symm ▸ (mem_filter.mp (hW hw)).2)
    have h3 := card_union_le (used c A v) (used c A w)
    rw [hfull v w he,card_univ,Fintype.card_fin,used_card hc hA,used_card hc hA] at h3
    have h4 := residual_split hA v
    have h5 := residual_split hA w
    have h6 := hlt v hv
    have h7 := hlt w hw
    have h8 := hd' v
    have h9 := hd' w
    omega
  exact ⟨v,hv,by simp [hempty]⟩

end E19QuadSevenAbsorption


namespace E19QuadSevenGeometry

open Finset E19QuadTight
open scoped Classical

private abbrev star (L : Space) (x : Point) := L.filter fun b => 3 ≤ b.card ∧ x ∈ b

private theorem triple_at_seven {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    {x : Point} (h7 : pairDegree M x = 7) (h2 : largeDegree L x = 2) :
    ∀ b ∈ star L x, b.card = 3 := by
  have hb := QuadCore.vertexBudget hM x
  have hq : quadDegree L x = 0 := by omega
  intro b hb'
  obtain ⟨hbL,hb3,hxb⟩ := mem_filter.mp hb'
  have hb4 := QuadFrame.maxSize hL b hbL
  by_contra! hn
  have h4 : b.card = 4 := by omega
  have hpos : 0 < quadDegree L x := card_pos.mpr ⟨b,mem_filter.mpr ⟨hbL,h4,hxb⟩⟩
  omega

/-- When the point lies on two triples, all seven pairs through it in the frame lie in the core. -/
theorem full_pair_star {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    {x : Point} (h7 : pairDegree M x = 7) (h2 : largeDegree L x = 2) :
    (L.filter fun b => b.card = 2 ∧ x ∈ b) = (M.filter fun b => b.card = 2 ∧ x ∈ b) := by
  have hsub := filter_subset_filter (fun b : Block => b.card = 2 ∧ x ∈ b) (QuadCore.subset hM)
  have hle : pairDegree M x ≤ pairDegree L x := card_le_card hsub
  have hbudget := QuadFrame.vertexBudget hL x
  have hcard : pairDegree L x ≤ pairDegree M x := by omega
  exact (eq_of_subset_of_card_le hsub hcard).symm

private theorem missing_pair_is_triple {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    {x y : Point} (h7 : pairDegree M x = 7) (h2 : largeDegree L x = 2)
    (hxy : x ≠ y) (hn : ({x,y} : Block) ∉ M) :
    ∃ b ∈ star L x, y ∈ b := by
  obtain ⟨b,hb,hxb,hyb⟩ := QuadFrame.cover hL x y hxy
  have hsize := QuadFrame.minSize hL b hb
  have h3 : 3 ≤ b.card := by
    by_contra! hlt
    have h2' : b.card = 2 := by omega
    have hsub : ({x,y} : Block) ⊆ b := by
      intro v hv
      rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl <;> assumption
    have hb' : b = {x,y} := (eq_of_subset_of_card_le hsub (by rw [h2',card_pair hxy])).symm
    have hm : b ∈ M.filter (fun b : Block => b.card = 2 ∧ x ∈ b) :=
      full_pair_star hL hM h7 h2 ▸ mem_filter.mpr ⟨hb,h2',hxb⟩
    exact hn (hb' ▸ (mem_filter.mp hm).1)
  exact ⟨b,mem_filter.mpr ⟨hb,h3,hxb⟩,hyb⟩

private theorem two_triples_for_three {L : Space} {x : Point} {Y : Block}
    (h2 : largeDegree L x = 2) (hY : 3 ≤ Y.card)
    (hc : ∀ y ∈ Y, ∃ b ∈ star L x, y ∈ b) :
    ∃ b ∈ star L x, ∃ y ∈ Y, ∃ z ∈ Y, y ≠ z ∧ y ∈ b ∧ z ∈ b := by
  classical
  by_contra! h
  have hcard : Y.card ≤ (star L x).card := by
    let pick (y : Point) : Block := if hy : y ∈ Y then (hc y hy).choose else ∅
    apply card_le_card_of_injOn pick
    · intro y hy
      change y ∈ Y at hy
      simpa [pick,hy] using (hc y hy).choose_spec.1
    · intro y hy z hz he
      change y ∈ Y at hy
      change z ∈ Y at hz
      change pick y = pick z at he
      rw [show pick y = (hc y hy).choose by simp [pick,hy],
        show pick z = (hc z hz).choose by simp [pick,hz]] at he
      by_contra hn
      have hz' : z ∈ (hc y hy).choose :=
        Eq.mpr (congrArg (fun b : Block => z ∈ b) he) (hc z hz).choose_spec.2
      exact h _ (hc y hy).choose_spec.1 y hy z hz hn (hc y hy).choose_spec.2 hz'
  change Y.card ≤ largeDegree L x at hcard
  omega

/-- Four degree-seven points with two large blocks each cannot be independent in the pair graph. -/
theorem independent_saturated_sevens {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    (U : Block) (hdeg : ∀ x ∈ U, pairDegree M x = 7 ∧ largeDegree L x = 2)
    (hind : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ({x,y} : Block) ∉ M) :
    U.card ≤ 3 := by
  classical
  by_contra! hU
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hxc : 3 ≤ (U.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨b,hb,y,hy,z,hz,hyz,hyb,hzb⟩ := two_triples_for_three (hdeg x hx).2 hxc
    (fun y hy => missing_pair_is_triple hL hM (hdeg x hx).1 (hdeg x hx).2
      (mem_erase.mp hy).1.symm (hind x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm))
  have hxb := (mem_filter.mp hb).2.2
  have hby : b ⊆ U := by
    have hB : ({x,y,z} : Block) ⊆ b := by
      intro t ht
      rcases (show t = x ∨ t = y ∨ t = z by simpa using ht) with rfl | rfl | rfl <;> assumption
    have hcard : b.card ≤ ({x,y,z} : Block).card := by
      rw [triple_at_seven hL hM (hdeg x hx).1 (hdeg x hx).2 b hb,
        card_insert_of_notMem (by simp [(mem_erase.mp hy).1.symm,(mem_erase.mp hz).1.symm]),
        card_pair hyz]
    rw [← eq_of_subset_of_card_le hB hcard]
    intro t ht
    rcases (show t = x ∨ t = y ∨ t = z by simpa using ht) with rfl | rfl | rfl
    · exact hx
    · exact (mem_erase.mp hy).2
    · exact (mem_erase.mp hz).2
  have hb3 := triple_at_seven hL hM (hdeg x hx).1 (hdeg x hx).2 b hb
  obtain ⟨w,hw,hwb⟩ := exists_mem_notMem_of_card_lt_card (show b.card < U.card by omega)
  obtain ⟨d,hd,u,hu,v,hv,huv,hud,hvd⟩ := two_triples_for_three (hdeg w hw).2 hb3.ge
    (fun u hu => missing_pair_is_triple hL hM (hdeg w hw).1 (hdeg w hw).2
      (fun he => hwb (he ▸ hu)) (hind w hw u (hby hu) (fun he => hwb (he ▸ hu))))
  have hdb : d ≠ b := fun he => hwb (he ▸ (mem_filter.mp hd).2.2)
  have hlin := QuadFrame.linear hL d (mem_filter.mp hd).1 b (mem_filter.mp hb).1 hdb
  have hsub : ({u,v} : Block) ⊆ d ∩ b := by
    intro t ht
    rcases (show t = u ∨ t = v by simpa using ht) with rfl | rfl
    · exact mem_inter.mpr ⟨hud,hu⟩
    · exact mem_inter.mpr ⟨hvd,hv⟩
  have h := card_le_card hsub
  rw [card_pair huv] at h
  omega

end E19QuadSevenGeometry



namespace E19QuadSevenAbsorption

open Finset
open scoped Classical

/-- At a maximum assignment, an unhit point has at most two absorbed pairs blocking its free colors. -/
theorem blockers_at_most_two {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hx : pd M x = 7) (hx0 : ac A x = 0) :
    (A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ nb (Pairs M) x).Nonempty)).card ≤ 2 := by
  classical
  let Y := nb (Pairs M) x
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hpd (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have htd (v : V) : td M v ≤ largeDegree L v := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have htwo {v : V} {D : Assign} (hD : Valid c D)
      (hscore : score M D = score M A) (hsize : D.card = A.card)
      (hdv : pd M v = 7) (hzero : ac D v = 0) :
      largeDegree L v = 2 := by
    have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hscore.symm ▸ hm E hE
    have hc' (E : Assign) (hE : Valid c E) (hs : score M E = score M D) : E.card ≤ D.card :=
      hsize.symm ▸ hcard E hE (hs.trans hscore)
    have hl := htd v
    have hb := QuadCore.vertexBudget hM v
    have hv := hpd v
    by_contra! hn
    have hsmall : td M v ≤ 1 := by omega
    exact (Nat.ne_of_gt (high_has_hit_of_small_large_degree hL hM hc hD hm' hc' hdv hsmall)) hzero
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ z ∉ insert x Y, z ∈ p.1 ∧ pd M z = 7 ∧ ac A z = 1 ∧
        ∃ D : Assign, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          ac D z = 0 ∧ ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hyp,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,hyz,he⟩ := ends (pair2 (hA.1 p ha).1) hyp
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    have hxy := mem_pair_ne (mem_nb.mp hyY)
    have hxz : x ≠ z := by
      intro h
      exact unused_pair hx0 (show x ∈ p.1 by simp [he,h]) (mem_image.mpr ⟨p,ha,rfl⟩)
    have hpair : ({x,y} : B) ∈ Pairs M := mem_nb.mp hyY
    have hf := unused_pair (e := {x,y}) hx0 (by simp)
    let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
    have hD : Valid c D := swap_valid hA hp' hi hpair hf
    obtain ⟨hsize,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz.symm hp' hf
    obtain ⟨hz7,hz1,hscore⟩ := high_single_of_miss hxz hx hx0 hDx hDz hrest (hm D hD)
    have hnz : z ∉ Y := by
      intro hz
      have h := no_add_gt (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz)
        (unused_pair hx0 (by simp))
      rw [used_card hc hA,used_card hc hA,hx0,hz1] at h
      have hb := d_bound hM z
      have hb' := d_bound hM x
      omega
    refine ⟨z,by simp [hxz.symm,hnz],by simp [he],hz7,hz1,D,hD,hscore,hsize,?_,hrest⟩
    change ac D z + 1 = ac A z at hDz
    omega
  let pick (p : Entry) : V := if hp : p ∈ P then (hstep p hp).choose else x
  let Z := P.image pick
  have hzprop (z : V) (hz : z ∈ Z) : z ∉ insert x Y ∧ pd M z = 7 ∧ ac A z = 1 ∧
      ∃ D : Assign, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
        ac D z = 0 ∧ ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    simpa [pick,hp] using
      (⟨(hstep p hp).choose_spec.1,(hstep p hp).choose_spec.2.2⟩ :
        (hstep p hp).choose ∉ insert x Y ∧ pd M (hstep p hp).choose = 7 ∧
          ac A (hstep p hp).choose = 1 ∧ ∃ D : Assign,
          Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧ ac D (hstep p hp).choose = 0 ∧
            ∀ w, w ≠ x → w ≠ (hstep p hp).choose → ac D w = ac A w)
  have hZcard : Z.card = P.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    change p ∈ P at hp
    change q ∈ P at hq
    have hpq : (hstep p hp).choose = (hstep q hq).choose := by simpa [pick,hp,hq] using he
    have hpp := (hstep p hp).choose_spec
    have hqq := (hstep q hq).choose_spec
    exact single_eq hpp.2.2.2.1 (mem_filter.mp hp).1 (mem_filter.mp hq).1
      hpp.2.1 (Eq.mpr (congrArg (fun z : V => z ∈ q.1) hpq) hqq.2.1)
  have hxZ : x ∉ Z := fun hxZ => (hzprop _ hxZ).1 (mem_insert_self _ _)
  have hzind (v w : V) (hv : v ∈ Z) (hw : w ∈ Z) (hn : v ≠ w) :
      ({v,w} : B) ∉ M := by
    intro he
    have hf : ({v,w} : B) ∈ Pairs M := mem_filter.mpr ⟨he,card_pair hn⟩
    obtain ⟨_,hv7,_,D,hD,hscore,hsize,hv0,hrest⟩ := hzprop v hv
    obtain ⟨hwout,hw7,hw1,_⟩ := hzprop w hw
    have hnx : w ≠ x := fun h => hwout (mem_insert.mpr (Or.inl h))
    have h := no_add_gt (fun _ _ => no_add hD
      (fun E hE => hscore.symm ▸ hm E hE)
      (fun E hE heq => hsize.symm ▸ hcard E hE (heq.trans hscore))) hf
      (unused_pair hv0 (by simp))
    rw [used_card hc hD,used_card hc hD,hv0,hrest w hnx hn.symm,hw1] at h
    have hb := d_bound hM v
    have hb' := d_bound hM w
    omega
  have hxind (z : V) (hz : z ∈ Z) (hn : x ≠ z) : ({x,z} : B) ∉ M := by
    intro he
    exact (hzprop z hz).1 (mem_insert_of_mem (mem_nb.mpr (mem_filter.mpr ⟨he,card_pair hn⟩)))
  have hcap : (insert x Z).card ≤ 3 := by
    apply E19QuadSevenGeometry.independent_saturated_sevens hL hM
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨(hpd _).symm ▸ hx, htwo hA rfl rfl hx hx0⟩
      · obtain ⟨_,hv7,_,D,hD,hs,hn,h0,_⟩ := hzprop v hv
        exact ⟨(hpd v).symm ▸ hv7, htwo hD hs hn hv7 h0⟩
    · intro v hv w hw hn
      rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hw with rfl | hw
      · exact (hn rfl).elim
      · exact hxind _ hw hn
      · rw [pair_comm]
        exact hxind _ hv hn.symm
      · exact hzind _ _ hv hw hn
  rw [card_insert_of_notMem hxZ,hZcard] at hcap
  change P.card ≤ 2
  omega

/-- Auxiliary: if `Triples M` has size ≤ 13 and `L` has a quad, sum of block sizes ≤ 41. -/
private lemma sum_triples_card_le {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    ∑ b ∈ Triples M, b.card ≤ 41 := by
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle : ∑ b ∈ Triples M, b.card ≤ ∑ b ∈ large L, b.card :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hqeq : (large L).filter (fun b : B => b.card = 4) = L.filter (fun b : B => b.card = 4) := by
    ext b; simp only [large, mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨⟨h1, by omega⟩, h4⟩⟩
  have hsum : ∑ b ∈ large L, b.card = 3 * (large L).card + (L.filter fun b : B => b.card = 4).card := by
    calc ∑ b ∈ large L, b.card
        = ∑ b ∈ large L, (3 + if b.card = 4 then 1 else 0) := by
          apply sum_congr rfl; intro b hb
          have h3 := (mem_filter.mp hb).2
          have h4 := QuadFrame.maxSize hL b (mem_filter.mp hb).1
          interval_cases b.card <;> decide
      _ = 3 * (large L).card + (L.filter fun b : B => b.card = 4).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, hqeq]
          rfl
  obtain ⟨Q, hQL, hQ⟩ := QuadFrame.hasQuad hL
  have hqpos : 1 ≤ (L.filter fun b : B => b.card = 4).card :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ⟩⟩
  have hbud : 2 * (large L).card + 3 * (L.filter fun b : B => b.card = 4).card ≤ 30 :=
    QuadFrame.budget hL
  omega

private def supportColor {M : S} (c : Paint M 6) (i : I) : B :=
  ((Triples M).attach.filter fun b => c b = i).biUnion Subtype.val

private lemma mem_supportColor {M : S} {c : Paint M 6} {i : I} {v : V} :
    v ∈ supportColor c i ↔ i ∈ tc c v := by
  simp only [supportColor, mem_biUnion, mem_filter, mem_attach, true_and, mem_tc]
  exact ⟨fun ⟨T, hTi, hvT⟩ => ⟨T, hvT, hTi⟩, fun ⟨T, hvT, hTi⟩ => ⟨T, hTi, hvT⟩⟩

private lemma sum_supportColor_eq {M : S} {c : Paint M 6} (hc : Proper c) :
    ∑ i : I, (supportColor c i).card = ∑ b ∈ Triples M, b.card := by
  have h1 : ∀ i : I, (supportColor c i).card =
      ∑ b ∈ (Triples M).attach.filter (fun b => c b = i), b.1.card := by
    intro i
    apply card_biUnion
    intro a ha b hb hab
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne
    have hnon : (a.1 ∩ b.1).Nonempty := nonempty_iff_ne_empty.mpr hne
    exact hc a b hab hnon ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  calc ∑ i : I, (supportColor c i).card
      = ∑ i : I, ∑ b ∈ (Triples M).attach.filter (fun b => c b = i), b.1.card :=
        sum_congr rfl fun i _ => h1 i
    _ = ∑ b ∈ (Triples M).attach.filter (fun b => c b ∈ (univ : Finset I)), b.1.card :=
        sum_group_colors (Triples M).attach univ c (fun b => b.1.card)
    _ = ∑ b ∈ (Triples M).attach, b.1.card := by simp
    _ = ∑ b ∈ Triples M, b.card := sum_attach (Triples M) (fun b : B => b.card)

private def colorCost {M : S} (c : Paint M 6) (i : I) : ℕ :=
  ∑ b ∈ (Triples M).attach.filter (fun b => c b = i), (if b.1.card = 4 then 5 else 2)

private lemma sum_colorCost_le {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) (c : Paint M 6) :
    ∑ i : I, colorCost c i ≤ 30 := by
  have h1 : ∑ i : I, colorCost c i = ∑ b ∈ Triples M, (if b.card = 4 then 5 else 2) := by
    calc ∑ i : I, colorCost c i
        = ∑ b ∈ (Triples M).attach.filter (fun b => c b ∈ (univ : Finset I)),
            (if b.1.card = 4 then 5 else 2) :=
          sum_group_colors (Triples M).attach univ c (fun b => if b.1.card = 4 then 5 else 2)
      _ = ∑ b ∈ (Triples M).attach, (if b.1.card = 4 then 5 else 2) := by simp
      _ = ∑ b ∈ Triples M, (if b.card = 4 then 5 else 2) :=
          sum_attach (Triples M) (fun b : B => if b.card = 4 then 5 else 2)
  rw [h1]
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle : ∑ b ∈ Triples M, (if b.card = 4 then 5 else 2) ≤
      ∑ b ∈ large L, (if b.card = 4 then 5 else 2) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hqeq : (large L).filter (fun b : B => b.card = 4) = L.filter (fun b : B => b.card = 4) := by
    ext b; simp only [large, mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨⟨h1, by omega⟩, h4⟩⟩
  have hsum : ∑ b ∈ large L, (if b.card = 4 then 5 else 2) =
      2 * (large L).card + 3 * (L.filter fun b : B => b.card = 4).card := by
    calc ∑ b ∈ large L, (if b.card = 4 then 5 else 2)
        = ∑ b ∈ large L, (2 + if b.card = 4 then 3 else 0) :=
          sum_congr rfl fun b _ => by split_ifs <;> rfl
      _ = 2 * (large L).card + 3 * (L.filter fun b : B => b.card = 4).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
          have : ∑ b ∈ large L, (if b.card = 4 then 3 else 0) =
              3 * ((large L).filter fun b : B => b.card = 4).card := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
          rw [this, hqeq]
  have hbud : 2 * (large L).card + 3 * (L.filter fun b : B => b.card = 4).card ≤ 30 :=
    QuadFrame.budget hL
  omega

private lemma cost_ge_of_subset_support {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (i : I) (K : Finset ↑(Triples M))
    (_hK : K ⊆ (Triples M).attach.filter fun b => c b = i) :
    let cov := (K.biUnion Subtype.val).card
    (4 ≤ cov → 4 ≤ ∑ b ∈ K, (if b.1.card = 4 then 5 else 2)) ∧
    (7 ≤ cov → 6 ≤ ∑ b ∈ K, (if b.1.card = 4 then 5 else 2)) := by
  have hcov : (K.biUnion Subtype.val).card ≤ ∑ b ∈ K, (if b.1.card = 4 then 4 else 3) := by
    calc (K.biUnion Subtype.val).card
        ≤ ∑ b ∈ K, b.1.card := card_biUnion_le
      _ ≤ ∑ b ∈ K, (if b.1.card = 4 then 4 else 3) := by
          apply sum_le_sum; intro b _
          have h4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
          split_ifs <;> omega
  let q := (K.filter fun b => b.1.card = 4).card
  let m := K.card
  have hqm : q ≤ m := card_le_card (filter_subset _ _)
  have hsz : ∑ b ∈ K, (if b.1.card = 4 then 4 else 3) = 3 * m + q := by
    calc ∑ b ∈ K, (if b.1.card = 4 then 4 else 3)
        = ∑ b ∈ K, (3 + if b.1.card = 4 then 1 else 0) :=
          sum_congr rfl fun b _ => by split_ifs <;> rfl
      _ = 3 * m + q := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole]; rfl
  have hcost : ∑ b ∈ K, (if b.1.card = 4 then 5 else 2) = 2 * m + 3 * q := by
    calc ∑ b ∈ K, (if b.1.card = 4 then 5 else 2)
        = ∑ b ∈ K, (2 + if b.1.card = 4 then 3 else 0) :=
          sum_congr rfl fun b _ => by split_ifs <;> rfl
      _ = 2 * m + 3 * q := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
          have : ∑ b ∈ K, (if b.1.card = 4 then 3 else 0) = 3 * q := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
          rw [this]
  have hcov' : (K.biUnion Subtype.val).card ≤ 3 * m + q := hcov.trans_eq hsz
  rw [hcost]
  clear hcov hsz hcost
  constructor
  · intro h
    by_cases hm : m ≤ 2
    · interval_cases m <;> omega
    · omega
  · intro h
    by_cases hm : m ≤ 2
    · interval_cases m <;> omega
    · omega

set_option maxHeartbeats 800000 in
/-- At an optimal assignment, an unhit degree-seven point cannot have `P.card = 1`. -/
private lemma blockers_ne_one {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hx : pd M x = 7) (hx0 : ac A x = 0) :
    (A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ nb (Pairs M) x).Nonempty)).card ≠ 1 := by
  intro hone
  let Y := nb (Pairs M) x
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 7 := (nb_card (fun _ => pair2) x).trans hx
  have hpd (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have htd (v : V) : td M v ≤ largeDegree L v := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have htx2 : td M x = 2 := by
    have hb := d_bound hM x
    by_contra hne
    have h1 : td M x ≤ 1 := by omega
    exact (Nat.ne_of_gt (high_has_hit_of_small_large_degree hL hM hc hA hm hcard hx h1)) hx0
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hm hcard (mem_nb.mp hy) (unused_pair hx0 (by simp))
  obtain ⟨p0, hp0⟩ := card_eq_one.mp hone
  have hp0eq : P = {p0} := hp0
  have hp0m : p0 ∈ P := hp0eq ▸ mem_singleton_self p0
  obtain ⟨hp0A, hp0i, y0, hy0⟩ := mem_filter.mp hp0m
  obtain ⟨hy0p, hy0Y⟩ := mem_inter.mp hy0
  obtain ⟨z, hy0z, hp0e⟩ := ends (pair2 (hA.1 p0 hp0A).1) hy0p
  have hp0' : (({y0, z} : B), p0.2) ∈ A := by simpa [← hp0e] using hp0A
  have hxy0 := mem_pair_ne (mem_nb.mp hy0Y)
  have hxz : x ≠ z := by
    intro h; exact unused_pair hx0 (show x ∈ p0.1 by simp [hp0e, h]) (mem_image.mpr ⟨p0, hp0A, rfl⟩)
  let D := insert (({x, y0} : B), p0.2) (A.erase (({y0, z} : B), p0.2))
  have hD : Valid c D := swap_valid hA hp0' hp0i (mem_nb.mp hy0Y) (unused_pair hx0 (by simp))
  obtain ⟨hDcard, hDx, hDz, hDrest⟩ := swap_counts hxy0 hxz hy0z.symm hp0' (unused_pair hx0 (by simp))
  obtain ⟨hz7, hz1, hDscore⟩ := high_single_of_miss hxz hx hx0 hDx hDz hDrest (hm D hD)
  have hz0 : ac D z = 0 := by change ac D z + 1 = ac A z at hDz; omega
  have hzY : z ∉ Y := by
    intro hz
    have h := no_add_gt (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz) (unused_pair hx0 (by simp))
    rw [used_card hc hA, used_card hc hA, hx0, hz1] at h
    have hb := d_bound hM z
    omega
  have htz2 : td M z = 2 := by
    have hb := d_bound hM z
    by_contra hne
    have h1 : td M z ≤ 1 := by omega
    exact (Nat.ne_of_gt (high_has_hit_of_small_large_degree hL hM hc hD
      (fun E hE => hDscore.symm ▸ hm E hE)
      (fun E hE hs => hDcard.symm ▸ hcard E hE (hs.trans hDscore)) hz7 h1)) hz0
  -- Re-run the cover-mass equality at x to extract: (1) every block of tc c x hits x, (2) no pair of M inside Y.
  let F := (univ : Finset I) \ used c A x
  let T := (Triples M).attach
  let R := T.filter (fun b => c b ∈ F)
  let Tx := ti (M := M) x
  have hF : F.card = 4 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    change F.card + (used c A x).card = _ at h
    rw [card_univ, Fintype.card_fin, used_card hc hA, hx0, htx2] at h; omega
  have hPsum : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = 1 := by
    calc ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card
        = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
            (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
          apply sum_congr rfl; intro p _; split_ifs with h
          · rfl
          · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = (p0.1 ∩ Y).card := by rw [hp0eq, sum_singleton]
      _ = 1 := by
          have : p0.1 ∩ Y = {y0} := by ext w; simp [hp0e, hy0Y, hzY]
          rw [this, card_singleton]
  have hcov_sum : 28 ≤ (∑ b ∈ R, (b.1 ∩ Y).card) + 1 := by
    have hcov (i : I) (hi : i ∈ F) :
        7 ≤ (∑ b ∈ T.filter (fun b => c b = i), (b.1 ∩ Y).card) +
          ∑ p ∈ A.filter (fun p => p.2 = i), (p.1 ∩ Y).card := by
      have hsub : Y ⊆ ((T.filter fun b => c b = i).biUnion (fun b => b.1 ∩ Y)) ∪
          ((A.filter fun p => p.2 = i).biUnion (fun p => p.1 ∩ Y)) := by
        intro y hy
        have hiy := (mem_union.mp (hfull y hy ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
        rcases mem_union.mp hiy with h | h
        · obtain ⟨b, hyb, hbi⟩ := mem_tc.mp h
          exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hbi⟩,
            mem_inter.mpr ⟨hyb, hy⟩⟩)
        · obtain ⟨p, hp, hyp, hpi⟩ := mem_pc.mp h
          exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hpi⟩,
            mem_inter.mpr ⟨hyp, hy⟩⟩)
      exact hY ▸ (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
    have hl := sum_le_sum hcov
    rw [sum_const, smul_eq_mul, hF, sum_add_distrib, sum_group_colors T F c (fun b => (b.1 ∩ Y).card),
      sum_group_colors A F Prod.snd (fun p => (p.1 ∩ Y).card)] at hl
    have hFilt : A.filter (fun p => p.2 ∈ F) = A.filter (fun p => p.2 ∉ used c A x) := by
      ext p; simp [F]
    rw [hFilt, hPsum] at hl
    exact hl
  have hRTx_disj : Disjoint R Tx := disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp (mem_filter.mp ha).2).2
      (mem_union_left _ (mem_tc.mpr ⟨a, (mem_filter.mp hb).2, rfl⟩))
  have hR_le : R.card ≤ 11 := by
    have hs : R ∪ Tx ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have h := (card_le_card hs).trans (by simpa only [T, card_attach] using large_count hL hM)
    rw [card_union_of_disjoint hRTx_disj, show Tx.card = td M x from ti_card x, htx2] at h
    omega
  have hlinM : Linear (Triples M) := fun a ha b hb hab =>
    QuadFrame.linear hL a (QuadCore.subset hM (mem_filter.mp ha).1) b
      (QuadCore.subset hM (mem_filter.mp hb).1) hab
  have hchoose_le : ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 ≤ 21 := by
    have h := sum_choose_two_inter_le hlinM Y
    rw [hY, show Nat.choose 7 2 = 21 by decide] at h
    have hs : ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 ≤ ∑ b ∈ T, (b.1 ∩ Y).card.choose 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => c b ∈ F) T)
        (fun _ _ _ => Nat.zero_le _)
    have heq : ∑ b ∈ T, (b.1 ∩ Y).card.choose 2 = ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 :=
      sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)
    exact hs.trans (heq.symm ▸ h)
  have h2z : 2 * ∑ b ∈ R, (b.1 ∩ Y).card ≤ (∑ b ∈ R, (b.1 ∩ Y).card.choose 2) + 3 * R.card := by
    calc 2 * ∑ b ∈ R, (b.1 ∩ Y).card
        = ∑ b ∈ R, 2 * (b.1 ∩ Y).card := mul_sum _ _ _
      _ ≤ ∑ b ∈ R, ((b.1 ∩ Y).card.choose 2 + 3) := by
          apply sum_le_sum; intro b _
          have hb : (b.1 ∩ Y).card ≤ 7 := (card_le_card inter_subset_right).trans_eq hY
          interval_cases (b.1 ∩ Y).card <;> decide
      _ = (∑ b ∈ R, (b.1 ∩ Y).card.choose 2) + 3 * R.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hR_eq : R.card = 11 := by omega
  have hchoose_eq : ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 = 21 := by omega
  -- Consequence 1: R ∪ Tx = T, so any large block of M with color in tc c x must contain x!
  have hRTx_eq : R ∪ Tx = T := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    change T.card ≤ (R ∪ Tx).card
    rw [card_union_of_disjoint hRTx_disj, hR_eq, show Tx.card = td M x from ti_card x, htx2]
    simpa only [T, card_attach] using large_count hL hM
  -- Consequence 2: no pair of M lies inside Y!
  have hno_inner : ∀ u ∈ Y, ∀ v ∈ Y, ({u, v} : B) ∉ Pairs M := by
    intro u hu v hv heP
    have huv := mem_pair_ne heP
    let U := R.biUnion fun b => (b.1 ∩ Y).powersetCard 2
    have hdisjU : Set.PairwiseDisjoint (R : Set ↑(Triples M))
        (fun b => (b.1 ∩ Y).powersetCard 2) := by
      intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      intro e hea heb
      have ha' := mem_powersetCard.mp hea
      have hb' := mem_powersetCard.mp heb
      have hsub : e ⊆ a.1 ∩ b.1 := fun w hw =>
        mem_inter.mpr ⟨(mem_inter.mp (ha'.1 hw)).1, (mem_inter.mp (hb'.1 hw)).1⟩
      have h2 : 2 ≤ (a.1 ∩ b.1).card := ha'.2 ▸ card_le_card hsub
      have hne : a.1 ≠ b.1 := fun eq => hab (Subtype.ext eq)
      have hl := hlinM a.1 a.2 b.1 b.2 hne
      omega
    have hUcard : U.card = 21 := by
      rw [card_biUnion hdisjU]
      calc ∑ b ∈ R, ((b.1 ∩ Y).powersetCard 2).card
          = ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 := sum_congr rfl fun b _ => card_powersetCard 2 _
        _ = 21 := hchoose_eq
    have hUsub : U ⊆ Y.powersetCard 2 := by
      intro e he
      obtain ⟨b, _, hbe⟩ := mem_biUnion.mp he
      have hb' := mem_powersetCard.mp hbe
      exact mem_powersetCard.mpr ⟨fun w hw => (mem_inter.mp (hb'.1 hw)).2, hb'.2⟩
    have hUeq : U = Y.powersetCard 2 :=
      eq_of_subset_of_card_le hUsub (by rw [hUcard, card_powersetCard, hY]; decide)
    have hmemU : ({u, v} : B) ∈ U := hUeq.symm ▸ mem_powersetCard.mpr ⟨by
      intro w hw; rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl <;> assumption,
      card_pair huv⟩
    obtain ⟨b, _, hbe⟩ := mem_biUnion.mp hmemU
    have hsub : ({u, v} : B) ⊆ b.1 ∩ ({u, v} : B) := fun w hw =>
      mem_inter.mpr ⟨(mem_inter.mp ((mem_powersetCard.mp hbe).1 hw)).1, hw⟩
    have hne : b.1 ≠ {u, v} := fun eq => by
      have h3 := (mem_filter.mp b.2).2
      rw [eq, card_pair huv] at h3; omega
    have hl := QuadFrame.linear hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
      {u, v} (QuadCore.subset hM (mem_filter.mp heP).1) hne
    have h2 : 2 ≤ (b.1 ∩ {u, v}).card := (card_pair huv) ▸ card_le_card hsub
    omega
  -- Now look at x's two triples: at least one triple T2 ∈ Tx does NOT contain z!
  have hTx2 : Tx.card = 2 := (ti_card x).trans htx2
  obtain ⟨T1, T2, hT12, hTxeq⟩ := card_eq_two.mp hTx2
  have hT1m : T1 ∈ Tx := hTxeq ▸ mem_insert_self _ _
  have hT2m : T2 ∈ Tx := hTxeq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hnot_both : ¬ (z ∈ T1.1 ∧ z ∈ T2.1) := by
    rintro ⟨hz1', hz2'⟩
    have hsub : ({x, z} : B) ⊆ T1.1 ∩ T2.1 := fun w hw => by
      rcases (show w = x ∨ w = z by simpa using hw) with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp hT1m).2, (mem_filter.mp hT2m).2⟩
      · exact mem_inter.mpr ⟨hz1', hz2'⟩
    have hl := hlinM T1.1 T1.2 T2.1 T2.2 (fun eq => hT12 (Subtype.ext eq))
    have h2 : 2 ≤ (T1.1 ∩ T2.1).card := (card_pair hxz) ▸ card_le_card hsub
    omega
  -- Pick Tstar ∈ Tx with z ∉ Tstar.1, and let iStar = c Tstar.
  obtain ⟨Tstar, hTstar, hzNot⟩ : ∃ Tstar ∈ Tx, z ∉ Tstar.1 := by
    by_cases h : z ∈ T1.1
    · exact ⟨T2, hT2m, fun h2 => hnot_both ⟨h, h2⟩⟩
    · exact ⟨T1, hT1m, h⟩
  let iStar := c Tstar
  -- iStar is NOT in tc c z, and NOT in tc c y for any y ∈ Y!
  have hiStar_only : ∀ b : ↑(Triples M), c b = iStar → b = Tstar := by
    intro b hbi
    have hbnotR : b ∉ R := by
      intro hbR
      have hiF : iStar ∈ F := hbi ▸ (mem_filter.mp hbR).2
      exact (mem_sdiff.mp hiF).2 (mem_union_left _ (mem_tc.mpr ⟨Tstar, (mem_filter.mp hTstar).2, rfl⟩))
    have hbTx : b ∈ Tx := (mem_union.mp (hRTx_eq.symm ▸ mem_attach _ b)).resolve_left hbnotR
    by_contra hne
    exact hc b Tstar hne ⟨x, mem_inter.mpr ⟨(mem_filter.mp hbTx).2, (mem_filter.mp hTstar).2⟩⟩ hbi
  have hiStar_not_z : iStar ∉ used c D z := by
    intro h
    rcases mem_union.mp h with ht | hp
    · obtain ⟨b, hzb, hbi⟩ := mem_tc.mp ht
      exact hzNot (hiStar_only b hbi ▸ hzb)
    · obtain ⟨p, hpD, hzp, _⟩ := mem_pc.mp hp
      exact (Nat.ne_of_gt (card_pos.mpr ⟨p, mem_filter.mpr ⟨hpD, hzp⟩⟩)) hz0
  have hiStar_not_Y : ∀ y ∈ Y, iStar ∉ tc c y := by
    intro y hy ht
    obtain ⟨b, hyb, hbi⟩ := mem_tc.mp ht
    have hby : y ∈ Tstar.1 := hiStar_only b hbi ▸ hyb
    have hsub : ({x, y} : B) ⊆ Tstar.1 ∩ {x, y} := fun w hw => by
      rcases (show w = x ∨ w = y by simpa using hw) with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp hTstar).2, by simp⟩
      · exact mem_inter.mpr ⟨hby, by simp⟩
    have hne : Tstar.1 ≠ {x, y} := fun eq => by
      have h3 := (mem_filter.mp Tstar.2).2
      rw [eq, card_pair (mem_pair_ne (mem_nb.mp hy))] at h3; omega
    have hl := QuadFrame.linear hL Tstar.1 (QuadCore.subset hM (mem_filter.mp Tstar.2).1)
      {x, y} (QuadCore.subset hM (mem_filter.mp (mem_nb.mp hy)).1) hne
    have h2 : 2 ≤ (Tstar.1 ∩ {x, y}).card := (card_pair (mem_pair_ne (mem_nb.mp hy))) ▸ card_le_card hsub
    omega
  -- Now z has at least 4 neighbors in Y! (Since |nb z| = 7 and |univ \ insert z Y| = 4, wait: x ∉ nb z and z ∉ nb z, so |nb z \ Y| ≤ 3!)
  have hxY : x ∉ Y := not_self_nb x
  let Yz := nb (Pairs M) z ∩ Y
  have hYz_ge : 4 ≤ Yz.card := by
    have hsub : nb (Pairs M) z \ Y ⊆ (univ : B) \ insert x (insert z Y) := by
      intro w hw
      obtain ⟨hwz, hwY⟩ := mem_sdiff.mp hw
      have hwx : w ≠ x := by
        rintro rfl
        have hzx := mem_nb.mp hwz
        rw [pair_comm] at hzx
        exact hzY (mem_nb.mpr hzx)
      have hwz' : w ≠ z := fun h => not_self_nb z (h ▸ hwz)
      exact mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwz', hwY]⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem (by simp [hxz, hxY]),
      card_insert_of_notMem hzY, hY] at hle
    have hsp := card_sdiff_add_card_inter (nb (Pairs M) z) Y
    rw [(nb_card (fun _ => pair2) z).trans hz7] at hsp
    change (nb (Pairs M) z \ Y).card + Yz.card = 7 at hsp
    omega
  -- Every y ∈ Yz needs an absorbed pair of color iStar in D! Its other endpoint must lie in W \ {z} (size ≤ 3)!
  have hmatch : ∀ y ∈ Yz, ∃ w ∈ (univ : B) \ insert x (insert z Y), (({y, w} : B), iStar) ∈ D := by
    intro y hy
    have hynz : y ∈ nb (Pairs M) z := (mem_inter.mp hy).1
    have hyY : y ∈ Y := (mem_inter.mp hy).2
    have hfullD := no_add hD (fun E hE => hDscore.symm ▸ hm E hE)
      (fun E hE hs => hDcard.symm ▸ hcard E hE (hs.trans hDscore))
      (mem_nb.mp hynz) (unused_pair hz0 (by simp))
    have hiy := (mem_union.mp (hfullD ▸ mem_univ iStar)).resolve_left hiStar_not_z
    have hipy := (mem_union.mp hiy).resolve_left (hiStar_not_Y y hyY)
    obtain ⟨p, hpD, hyp, hpi⟩ := mem_pc.mp hipy
    obtain ⟨w, hwy, hpe⟩ := ends (pair2 (hD.1 p hpD).1) hyp
    have hpw : (({y, w} : B), iStar) ∈ D := by
      have hp_eq : p = (({y, w} : B), iStar) := Prod.ext hpe hpi
      exact hp_eq ▸ hpD
    have hwY : w ∉ Y := fun hwY => hno_inner y hyY w hwY (hpe ▸ (hD.1 p hpD).1)
    have hwx : w ≠ x := by
      rintro rfl
      exact disjoint_left.mp ((hD.1 _ hpw).2 Tstar rfl) (mem_filter.mp hTstar).2 (by simp)
    have hwz : w ≠ z := by
      rintro rfl
      exact (Nat.ne_of_gt (card_pos.mpr ⟨_, mem_filter.mpr ⟨hpw, by simp⟩⟩)) hz0
    exact ⟨w, mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwz, hwY]⟩, hpw⟩
  -- Inject Yz into (univ \ insert x (insert z Y)) (size 3) via the unique iStar-partner!
  have hcard_le : Yz.card ≤ ((univ : B) \ insert x (insert z Y)).card := by
    apply card_le_card_of_injOn (fun y => if hy : y ∈ Yz then (hmatch y hy).choose else x)
    · intro y hy; change y ∈ Yz at hy; simpa [hy] using (hmatch y hy).choose_spec.1
    · intro y₁ hy₁ y₂ hy₂ heq
      change y₁ ∈ Yz at hy₁; change y₂ ∈ Yz at hy₂
      dsimp only at heq; rw [dif_pos hy₁, dif_pos hy₂] at heq
      set w₁ := (hmatch y₁ hy₁).choose
      set w₂ := (hmatch y₂ hy₂).choose
      have h1 : (({y₁, w₁} : B), iStar) ∈ D := (hmatch y₁ hy₁).choose_spec.2
      have h2 : (({y₂, w₂} : B), iStar) ∈ D := (hmatch y₂ hy₂).choose_spec.2
      rw [← heq] at h2
      by_contra hne
      have hpne : (({y₁, w₁} : B), iStar) ≠ (({y₂, w₁} : B), iStar) := by
        intro eq
        have hf : ({y₁, w₁} : B) = {y₂, w₁} := congrArg Prod.fst eq
        have hy1m : y₁ ∈ ({y₂, w₁} : B) := hf ▸ (by simp : y₁ ∈ ({y₁, w₁} : B))
        have hw1Y : w₁ ∉ Y := fun h =>
          (mem_sdiff.mp (hmatch y₁ hy₁).choose_spec.1).2 (mem_insert_of_mem (mem_insert_of_mem h))
        exact (show y₁ = y₂ ∨ y₁ = w₁ by simpa using hy1m).elim hne
          (fun h => hw1Y (h ▸ (mem_inter.mp hy₁).2))
      exact disjoint_left.mp ((hD.2 _ h1 _ h2 hpne).2 rfl) (by simp : w₁ ∈ ({y₁, w₁} : B)) (by simp)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem (by simp [hxz, hxY]),
    card_insert_of_notMem hzY, hY] at hcard_le
  omega

/-- Helper: if a point has `pd M v = 7` and `largeDegree L v = 2`, its 2 large blocks in L lie in M and are triples. -/
private lemma star_eq_triples {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {v : V} (hv7 : pd M v = 7) (hv0 : ac A v = 0) :
    td M v = 2 ∧ largeDegree L v = 2 ∧ quadDegree L v = 0 ∧
      (Triples M).filter (fun b => v ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) ∧
      ∀ b ∈ Triples M, v ∈ b → b.card = 3 := by
  have hpd : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have htd_le : td M v ≤ largeDegree L v := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have hvb := QuadCore.vertexBudget hM v
  have htv2 : td M v = 2 := by
    by_contra hne
    have h1 : td M v ≤ 1 := by omega
    exact (Nat.ne_of_gt (high_has_hit_of_small_large_degree hL hM hc hA hm hcard hv7 h1)) hv0
  have hlv2 : largeDegree L v = 2 := by omega
  have hqv0 : quadDegree L v = 0 := by omega
  have hsub : (Triples M).filter (fun b => v ∈ b) ⊆ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) := by
    intro b hb
    obtain ⟨hbT, hvb'⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp hbT).1, (mem_filter.mp hbT).2, hvb'⟩
  have heq : (Triples M).filter (fun b => v ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) :=
    eq_of_subset_of_card_le hsub (by change largeDegree L v ≤ td M v; omega)
  refine ⟨htv2, hlv2, hqv0, heq, fun b hb hvb' => ?_⟩
  have hbL := QuadCore.subset hM (mem_filter.mp hb).1
  have h3 := (mem_filter.mp hb).2
  have h4 := QuadFrame.maxSize hL b hbL
  by_contra hne3
  have h4' : b.card = 4 := by omega
  have hpos : 0 < quadDegree L v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4', hvb'⟩⟩
  omega

/-- Helper: holes of an unhit degree-seven point `v` in an optimal assignment `D` have size ≤ 2. -/
private lemma unhit_holes {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {D : Assign} (hD : Valid c D)
    (hm : ∀ E, Valid c E → score M E ≤ score M D)
    (hcard : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
    {v : V} (hv7 : pd M v = 7) (hv0 : ac D v = 0) :
    ∃ H : Finset (V × I), H.card ≤ 2 ∧
      ∀ u ∈ nb (Pairs M) v, ∀ i : I, i ∉ tc c v → u ∉ supportColor c i → (u, i) ∈ H := by
  let Y := nb (Pairs M) v
  let P := D.filter (fun p => p.2 ∉ used c D v ∧ (p.1 ∩ Y).Nonempty)
  have hP2 : P.card ≤ 2 := blockers_at_most_two hL hM hc hD hm hcard hv7 hv0
  have hstep (p : Entry) (hp : p ∈ P) : ∃ y ∈ Y, p.1 ∩ Y = {y} := by
    obtain ⟨hpD, hip, y, hy⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, hyz, hpe⟩ := ends (pair2 (hD.1 p hpD).1) hyp
    have hp' : (({y, z} : B), p.2) ∈ D := by simpa [← hpe] using hpD
    have hvy := mem_pair_ne (mem_nb.mp hyY)
    have hvz : v ≠ z := by
      intro h; exact unused_pair hv0 (show v ∈ p.1 by simp [hpe, h]) (mem_image.mpr ⟨p, hpD, rfl⟩)
    let E := insert (({v, y} : B), p.2) (D.erase (({y, z} : B), p.2))
    have hE : Valid c E := swap_valid hD hp' hip (mem_nb.mp hyY) (unused_pair hv0 (by simp))
    obtain ⟨_, hEv, hEz, hErest⟩ := swap_counts hvy hvz hyz.symm hp' (unused_pair hv0 (by simp))
    obtain ⟨_, hz1, _⟩ := high_single_of_miss hvz hv7 hv0 hEv hEz hErest (hm E hE)
    have hnz : z ∉ Y := by
      intro hz
      have h := no_add_gt (fun _ _ => no_add hD hm hcard) (mem_nb.mp hz) (unused_pair hv0 (by simp))
      rw [used_card hc hD, used_card hc hD, hv0, hz1] at h
      have hb := d_bound hM z; have hb' := d_bound hM v; omega
    exact ⟨y, hyY, by ext w; simp [hpe, hyY, hnz]⟩
  let H : Finset (V × I) := P.image fun p =>
    (if hp : p ∈ P then (hstep p hp).choose else v, p.2)
  refine ⟨H, card_image_le.trans hP2, fun u hu i hi huS => ?_⟩
  have hiu : i ∉ used c D v := by
    intro h
    rcases mem_union.mp h with ht | hp
    · exact hi ht
    · obtain ⟨p, hpD, hvp, _⟩ := mem_pc.mp hp
      exact (Nat.ne_of_gt (card_pos.mpr ⟨p, mem_filter.mpr ⟨hpD, hvp⟩⟩)) hv0
  have hfull := no_add hD hm hcard (mem_nb.mp hu) (unused_pair hv0 (by simp))
  have hiu' := (mem_union.mp (hfull ▸ mem_univ i)).resolve_left hiu
  have hipu := (mem_union.mp hiu').resolve_left (fun ht => huS (mem_supportColor.mpr ht))
  obtain ⟨p, hpD, hup, hpi⟩ := mem_pc.mp hipu
  have hpP : p ∈ P := mem_filter.mpr ⟨hpD, hpi.symm ▸ hiu, ⟨u, mem_inter.mpr ⟨hup, hu⟩⟩⟩
  have hpick : (hstep p hpP).choose = u := by
    have h := (hstep p hpP).choose_spec.2
    have huin : u ∈ ({(hstep p hpP).choose} : B) := h ▸ mem_inter.mpr ⟨hup, hu⟩
    exact (mem_singleton.mp huin).symm
  exact mem_image.mpr ⟨p, hpP, by simp [hpP, hpick, hpi]⟩

/-- Helper: every point outside the two triples at a degree-seven unhit vertex is a pair neighbor. -/
private lemma mem_nb_of_not_in_triples {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {v u : V} (hv7 : pd M v = 7) (hlv2 : largeDegree L v = 2) (huv : v ≠ u)
    (hnot : ∀ b ∈ Triples M, v ∈ b → u ∉ b)
    (heq : (Triples M).filter (fun b => v ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ v ∈ b)) :
    u ∈ nb (Pairs M) v := by
  have hpd : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have hfull := E19QuadSevenGeometry.full_pair_star hL hM (hpd.symm ▸ hv7) hlv2
  obtain ⟨b, hbL, hvb, hub⟩ := QuadFrame.cover hL v u huv
  have h2 := QuadFrame.minSize hL b hbL
  by_cases h3 : 3 ≤ b.card
  · have hbM : b ∈ (Triples M).filter (fun a => v ∈ a) :=
      heq.symm ▸ mem_filter.mpr ⟨hbL, h3, hvb⟩
    exact (hnot b (mem_filter.mp hbM).1 (mem_filter.mp hbM).2 hub).elim
  · have hb2 : b.card = 2 := by omega
    have hsub : ({v, u} : B) ⊆ b := fun w hw => by
      rcases (show w = v ∨ w = u by simpa using hw) with rfl | rfl <;> assumption
    have hbeq : b = {v, u} := (eq_of_subset_of_card_le hsub (by rw [hb2, card_pair huv])).symm
    have hbM : b ∈ M.filter (fun a => a.card = 2 ∧ v ∈ a) :=
      hfull ▸ mem_filter.mpr ⟨hbL, hb2, hvb⟩
    exact mem_nb.mpr (mem_filter.mpr ⟨hbeq ▸ (mem_filter.mp hbM).1, card_pair huv⟩)

private lemma other_triple_of_td2 {M : S} {v : V} (htv : td M v = 2)
    (Ta : ↑(Triples M)) (hvTa : v ∈ Ta.1) :
    ∃ Tb : ↑(Triples M), v ∈ Tb.1 ∧ Tb ≠ Ta ∧ ti (M := M) v = {Ta, Tb} := by
  have hti2 : (ti (M := M) v).card = 2 := (ti_card v).trans htv
  obtain ⟨U1, U2, hU12, hUeq⟩ := card_eq_two.mp hti2
  have hU1v : v ∈ U1.1 := (mem_filter.mp (show U1 ∈ ti (M := M) v by rw [hUeq]; simp)).2
  have hU2v : v ∈ U2.1 := (mem_filter.mp (show U2 ∈ ti (M := M) v by rw [hUeq]; simp)).2
  have hTa_in : Ta ∈ ti (M := M) v := mem_filter.mpr ⟨mem_attach _ _, hvTa⟩
  rw [hUeq, mem_insert, mem_singleton] at hTa_in
  rcases hTa_in with rfl | rfl
  · exact ⟨U2, hU2v, hU12.symm, hUeq⟩
  · exact ⟨U1, hU1v, hU12, by rw [hUeq, Finset.pair_comm]⟩

set_option maxHeartbeats 1200000 in
private lemma common_triple_absurd {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {x z1 z2 : V} (hxz1 : x ≠ z1) (hxz2 : x ≠ z2) (hz1z2 : z1 ≠ z2)
    (hx : pd M x = 7) (hz1_7 : pd M z1 = 7) (hz2_7 : pd M z2 = 7)
    (htx2 : td M x = 2) (hlx2 : largeDegree L x = 2)
    (hstarx : (Triples M).filter (fun b => x ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ x ∈ b))
    (h3x : ∀ b ∈ Triples M, x ∈ b → b.card = 3)
    (htz1 : td M z1 = 2) (hlz1 : largeDegree L z1 = 2)
    (hstarz1 : (Triples M).filter (fun b => z1 ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ z1 ∈ b))
    (h3z1 : ∀ b ∈ Triples M, z1 ∈ b → b.card = 3)
    (htz2 : td M z2 = 2) (hlz2 : largeDegree L z2 = 2)
    (hstarz2 : (Triples M).filter (fun b => z2 ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ z2 ∈ b))
    (h3z2 : ∀ b ∈ Triples M, z2 ∈ b → b.card = 3)
    (T1 : ↑(Triples M)) (hxT1 : x ∈ T1.1) (hz1T1 : z1 ∈ T1.1) (hz2T1 : z2 ∈ T1.1)
    (Hx Hz1 Hz2 : Finset (V × I))
    (hHx2 : Hx.card ≤ 2) (hHz1_2 : Hz1.card ≤ 2) (hHz2_2 : Hz2.card ≤ 2)
    (hHx : ∀ u ∈ nb (Pairs M) x, ∀ i ∉ tc c x, u ∉ supportColor c i → (u, i) ∈ Hx)
    (hHz1 : ∀ u ∈ nb (Pairs M) z1, ∀ i ∉ tc c z1, u ∉ supportColor c i → (u, i) ∈ Hz1)
    (hHz2 : ∀ u ∈ nb (Pairs M) z2, ∀ i ∉ tc c z2, u ∉ supportColor c i → (u, i) ∈ Hz2) :
    False := by
  have hT1_3 : T1.1.card = 3 := h3x T1.1 T1.2 hxT1
  obtain ⟨Tx', hxTx', hTx'ne, hTix⟩ := other_triple_of_td2 htx2 T1 hxT1
  obtain ⟨Tz1', hz1Tz1', hTz1'ne, hTiz1⟩ := other_triple_of_td2 htz1 T1 hz1T1
  obtain ⟨Tz2', hz2Tz2', hTz2'ne, hTiz2⟩ := other_triple_of_td2 htz2 T1 hz2T1
  let c0 := c T1
  let a0 := c Tx'; let a1 := c Tz1'; let a2 := c Tz2'
  have ha0 : a0 ≠ c0 := hc Tx' T1 hTx'ne ⟨x, mem_inter.mpr ⟨hxTx', hxT1⟩⟩
  have ha1 : a1 ≠ c0 := hc Tz1' T1 hTz1'ne ⟨z1, mem_inter.mpr ⟨hz1Tz1', hz1T1⟩⟩
  have ha2 : a2 ≠ c0 := hc Tz2' T1 hTz2'ne ⟨z2, mem_inter.mpr ⟨hz2Tz2', hz2T1⟩⟩
  let S2 := Tx'.1.erase x
  let S3 := Tz1'.1.erase z1
  let S4 := Tz2'.1.erase z2
  let V9 := (univ : B) \ T1.1
  have hV9 : V9.card = 9 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT1_3]
  have hS2_sub : S2 ⊆ V9 := fun w hw => by
    obtain ⟨hwx, hwTx'⟩ := mem_erase.mp hw
    refine mem_sdiff.mpr ⟨mem_univ _, fun hwT1 => ?_⟩
    have hsub : ({x, w} : B) ⊆ Tx'.1 ∩ T1.1 := fun u hu => by
      rcases (show u = x ∨ u = w by simpa using hu) with rfl | rfl
      · exact mem_inter.mpr ⟨hxTx', hxT1⟩
      · exact mem_inter.mpr ⟨hwTx', hwT1⟩
    have hl := QuadFrame.linear hL Tx'.1 (QuadCore.subset hM (mem_filter.mp Tx'.2).1)
      T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1) (fun eq => hTx'ne (Subtype.ext eq))
    have h2 := (card_pair hwx.symm) ▸ card_le_card hsub; omega
  have hS3_sub : S3 ⊆ V9 := fun w hw => by
    obtain ⟨hwz, hwT⟩ := mem_erase.mp hw
    refine mem_sdiff.mpr ⟨mem_univ _, fun hwT1 => ?_⟩
    have hsub : ({z1, w} : B) ⊆ Tz1'.1 ∩ T1.1 := fun u hu => by
      rcases (show u = z1 ∨ u = w by simpa using hu) with rfl | rfl
      · exact mem_inter.mpr ⟨hz1Tz1', hz1T1⟩
      · exact mem_inter.mpr ⟨hwT, hwT1⟩
    have hl := QuadFrame.linear hL Tz1'.1 (QuadCore.subset hM (mem_filter.mp Tz1'.2).1)
      T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1) (fun eq => hTz1'ne (Subtype.ext eq))
    have h2 := (card_pair hwz.symm) ▸ card_le_card hsub; omega
  have hS4_sub : S4 ⊆ V9 := fun w hw => by
    obtain ⟨hwz, hwT⟩ := mem_erase.mp hw
    refine mem_sdiff.mpr ⟨mem_univ _, fun hwT1 => ?_⟩
    have hsub : ({z2, w} : B) ⊆ Tz2'.1 ∩ T1.1 := fun u hu => by
      rcases (show u = z2 ∨ u = w by simpa using hu) with rfl | rfl
      · exact mem_inter.mpr ⟨hz2Tz2', hz2T1⟩
      · exact mem_inter.mpr ⟨hwT, hwT1⟩
    have hl := QuadFrame.linear hL Tz2'.1 (QuadCore.subset hM (mem_filter.mp Tz2'.2).1)
      T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1) (fun eq => hTz2'ne (Subtype.ext eq))
    have h2 := (card_pair hwz.symm) ▸ card_le_card hsub; omega
  have hS2c : S2.card = 2 := by rw [card_erase_of_mem hxTx', h3x Tx'.1 Tx'.2 hxTx']
  have hS3c : S3.card = 2 := by rw [card_erase_of_mem hz1Tz1', h3z1 Tz1'.1 Tz1'.2 hz1Tz1']
  have hS4c : S4.card = 2 := by rw [card_erase_of_mem hz2Tz2', h3z2 Tz2'.1 Tz2'.2 hz2Tz2']
  have hne_Txz1 : Tx' ≠ Tz1' := fun eq => by
    have hz1m : z1 ∈ Tx'.1 := eq ▸ hz1Tz1'
    exact (mem_sdiff.mp (hS2_sub (mem_erase.mpr ⟨hxz1.symm, hz1m⟩))).2 hz1T1
  have hne_Txz2 : Tx' ≠ Tz2' := fun eq => by
    have hz2m : z2 ∈ Tx'.1 := eq ▸ hz2Tz2'
    exact (mem_sdiff.mp (hS2_sub (mem_erase.mpr ⟨hxz2.symm, hz2m⟩))).2 hz2T1
  have hne_Tz1z2 : Tz1' ≠ Tz2' := fun eq => by
    have hz2m : z2 ∈ Tz1'.1 := eq ▸ hz2Tz2'
    exact (mem_sdiff.mp (hS3_sub (mem_erase.mpr ⟨hz1z2.symm, hz2m⟩))).2 hz2T1
  have hinter23 : (S2 ∩ S3).card ≤ 1 :=
    (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans
      (QuadFrame.linear hL Tx'.1 (QuadCore.subset hM (mem_filter.mp Tx'.2).1)
        Tz1'.1 (QuadCore.subset hM (mem_filter.mp Tz1'.2).1) (fun eq => hne_Txz1 (Subtype.ext eq)))
  have hinter24 : (S2 ∩ S4).card ≤ 1 :=
    (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans
      (QuadFrame.linear hL Tx'.1 (QuadCore.subset hM (mem_filter.mp Tx'.2).1)
        Tz2'.1 (QuadCore.subset hM (mem_filter.mp Tz2'.2).1) (fun eq => hne_Txz2 (Subtype.ext eq)))
  have hinter34 : (S3 ∩ S4).card ≤ 1 :=
    (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans
      (QuadFrame.linear hL Tz1'.1 (QuadCore.subset hM (mem_filter.mp Tz1'.2).1)
        Tz2'.1 (QuadCore.subset hM (mem_filter.mp Tz2'.2).1) (fun eq => hne_Tz1z2 (Subtype.ext eq)))
  have hdisj23 : a0 = a1 → Disjoint S2 S3 := fun eq => disjoint_left.mpr fun w h2 h3 =>
    hc Tx' Tz1' hne_Txz1 ⟨w, mem_inter.mpr ⟨mem_of_mem_erase h2, mem_of_mem_erase h3⟩⟩ eq
  have hdisj24 : a0 = a2 → Disjoint S2 S4 := fun eq => disjoint_left.mpr fun w h2 h4 =>
    hc Tx' Tz2' hne_Txz2 ⟨w, mem_inter.mpr ⟨mem_of_mem_erase h2, mem_of_mem_erase h4⟩⟩ eq
  have hdisj34 : a1 = a2 → Disjoint S3 S4 := fun eq => disjoint_left.mpr fun w h3 h4 =>
    hc Tz1' Tz2' hne_Tz1z2 ⟨w, mem_inter.mpr ⟨mem_of_mem_erase h3, mem_of_mem_erase h4⟩⟩ eq
  have hnb_x (w : V) (hw : w ∈ V9) (hns : w ∉ S2) : w ∈ nb (Pairs M) x := by
    have hwT1 := (mem_sdiff.mp hw).2
    have hxw : x ≠ w := fun eq => hwT1 (eq ▸ hxT1)
    apply mem_nb_of_not_in_triples hL hM hx hlx2 hxw _ hstarx
    intro b hb hxb hwb
    have hbm : (⟨b, hb⟩ : ↑(Triples M)) ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxb⟩
    rw [hTix, mem_insert, mem_singleton] at hbm
    rcases hbm with h | h
    · exact hwT1 (congrArg Subtype.val h ▸ hwb)
    · exact hns (mem_erase.mpr ⟨hxw.symm, congrArg Subtype.val h ▸ hwb⟩)
  have hnb_z1 (w : V) (hw : w ∈ V9) (hns : w ∉ S3) : w ∈ nb (Pairs M) z1 := by
    have hwT1 := (mem_sdiff.mp hw).2
    have hzw : z1 ≠ w := fun eq => hwT1 (eq ▸ hz1T1)
    apply mem_nb_of_not_in_triples hL hM hz1_7 hlz1 hzw _ hstarz1
    intro b hb hzb hwb
    have hbm : (⟨b, hb⟩ : ↑(Triples M)) ∈ ti (M := M) z1 := mem_filter.mpr ⟨mem_attach _ _, hzb⟩
    rw [hTiz1, mem_insert, mem_singleton] at hbm
    rcases hbm with h | h
    · exact hwT1 (congrArg Subtype.val h ▸ hwb)
    · exact hns (mem_erase.mpr ⟨hzw.symm, congrArg Subtype.val h ▸ hwb⟩)
  have hnb_z2 (w : V) (hw : w ∈ V9) (hns : w ∉ S4) : w ∈ nb (Pairs M) z2 := by
    have hwT1 := (mem_sdiff.mp hw).2
    have hzw : z2 ≠ w := fun eq => hwT1 (eq ▸ hz2T1)
    apply mem_nb_of_not_in_triples hL hM hz2_7 hlz2 hzw _ hstarz2
    intro b hb hzb hwb
    have hbm : (⟨b, hb⟩ : ↑(Triples M)) ∈ ti (M := M) z2 := mem_filter.mpr ⟨mem_attach _ _, hzb⟩
    rw [hTiz2, mem_insert, mem_singleton] at hbm
    rcases hbm with h | h
    · exact hwT1 (congrArg Subtype.val h ▸ hwb)
    · exact hns (mem_erase.mpr ⟨hzw.symm, congrArg Subtype.val h ▸ hwb⟩)
  have htc_x : tc c x = {c0, a0} := by simp [tc, hTix, c0, a0]
  have htc_z1 : tc c z1 = {c0, a1} := by simp [tc, hTiz1, c0, a1]
  have htc_z2 : tc c z2 = {c0, a2} := by simp [tc, hTiz2, c0, a2]
  let Hall := Hx ∪ (Hz1 ∪ Hz2)
  have hHall : Hall.card ≤ 6 :=
    (card_union_le _ _).trans ((Nat.add_le_add_left (card_union_le _ _) _).trans (by omega))
  let Fcol (i : I) : B :=
    if i = c0 then T1.1
    else (if i = a0 then Tx'.1 else V9 \ S2) ∪
         ((if i = a1 then Tz1'.1 else V9 \ S3) ∪
          (if i = a2 then Tz2'.1 else V9 \ S4))
  have hF_sub (i : I) : Fcol i ⊆ supportColor c i ∪ (Hall.filter fun p => p.2 = i).image Prod.fst := by
    intro w hw
    by_cases hi0 : i = c0
    · subst i
      simp only [Fcol, if_pos rfl] at hw
      exact mem_union_left _ (mem_supportColor.mpr (mem_tc.mpr ⟨T1, hw, rfl⟩))
    · simp only [Fcol, if_neg hi0] at hw
      by_cases hwS : w ∈ supportColor c i
      · exact mem_union_left _ hwS
      · apply mem_union_right
        have hmemH : (w, i) ∈ Hall := by
          rcases mem_union.mp hw with h | h
          · split_ifs at h with hia
            · exact (hwS (mem_supportColor.mpr (mem_tc.mpr ⟨Tx', h, hia.symm⟩))).elim
            · have h1 := mem_sdiff.mp h
              exact mem_union_left _ (hHx w (hnb_x w h1.1 h1.2) i (by simp [htc_x, hi0, hia]) hwS)
          · rcases mem_union.mp h with h | h
            · split_ifs at h with hia
              · exact (hwS (mem_supportColor.mpr (mem_tc.mpr ⟨Tz1', h, hia.symm⟩))).elim
              · have h1 := mem_sdiff.mp h
                exact mem_union_right _ (mem_union_left _
                  (hHz1 w (hnb_z1 w h1.1 h1.2) i (by simp [htc_z1, hi0, hia]) hwS))
            · split_ifs at h with hia
              · exact (hwS (mem_supportColor.mpr (mem_tc.mpr ⟨Tz2', h, hia.symm⟩))).elim
              · have h1 := mem_sdiff.mp h
                exact mem_union_right _ (mem_union_right _
                  (hHz2 w (hnb_z2 w h1.1 h1.2) i (by simp [htc_z2, hi0, hia]) hwS))
        exact mem_image.mpr ⟨(w, i), mem_filter.mpr ⟨hmemH, rfl⟩, rfl⟩
  have hcard_other (i : I) (hi0 : i ≠ c0) :
      (i ∉ ({a0, a1, a2} : Finset I) →
        (S2 ∩ S3 ∩ S4 = ∅ → 9 ≤ (Fcol i).card) ∧ 8 ≤ (Fcol i).card) ∧
      (i ∈ ({a0, a1, a2} : Finset I) →
        9 ≤ (Fcol i).card ∧
        ((S2 ∩ S3 ∩ S4).Nonempty → 10 ≤ (Fcol i).card)) := by
    have hxV9 : x ∉ V9 := fun h => (mem_sdiff.mp h).2 hxT1
    have hz1V9 : z1 ∉ V9 := fun h => (mem_sdiff.mp h).2 hz1T1
    have hz2V9 : z2 ∉ V9 := fun h => (mem_sdiff.mp h).2 hz2T1
    constructor
    · intro hnot
      have h0 : i ≠ a0 := fun h => hnot (by simp [h])
      have h1 : i ≠ a1 := fun h => hnot (by simp [h])
      have h2 : i ≠ a2 := fun h => hnot (by simp [h])
      have hFeq : Fcol i = V9 \ (S2 ∩ S3 ∩ S4) := by
        ext w; simp only [Fcol, if_neg hi0, if_neg h0, if_neg h1, if_neg h2,
          mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hV, h⟩ | ⟨hV, h⟩ | ⟨hV, h⟩)
          · exact ⟨hV, fun ⟨⟨h2', _⟩, _⟩ => h h2'⟩
          · exact ⟨hV, fun ⟨⟨_, h3'⟩, _⟩ => h h3'⟩
          · exact ⟨hV, fun ⟨_, h4'⟩ => h h4'⟩
        · rintro ⟨hV, h⟩
          by_cases h2' : w ∈ S2
          · by_cases h3' : w ∈ S3
            · exact Or.inr (Or.inr ⟨hV, fun h4' => h ⟨⟨h2', h3'⟩, h4'⟩⟩)
            · exact Or.inr (Or.inl ⟨hV, h3'⟩)
          · exact Or.inl ⟨hV, h2'⟩
      rw [hFeq, card_sdiff_of_subset (inter_subset_left.trans (inter_subset_left.trans hS2_sub)), hV9]
      have hle1 : (S2 ∩ S3 ∩ S4).card ≤ 1 := (card_le_card inter_subset_left).trans hinter23
      constructor
      · intro hemp; rw [hemp, card_empty]
      · omega
    · intro hmem
      have hne_all (hne : (S2 ∩ S3 ∩ S4).Nonempty) : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 := by
        obtain ⟨w, hw⟩ := hne
        have h2 := (mem_inter.mp (mem_inter.mp hw).1).1
        have h3 := (mem_inter.mp (mem_inter.mp hw).1).2
        have h4 := (mem_inter.mp hw).2
        exact ⟨fun eq => disjoint_left.mp (hdisj23 eq) h2 h3,
               fun eq => disjoint_left.mp (hdisj24 eq) h2 h4,
               fun eq => disjoint_left.mp (hdisj34 eq) h3 h4⟩
      by_cases h0 : i = a0 <;> by_cases h1 : i = a1 <;> by_cases h2 : i = a2
      · have hd1 : Disjoint Tx'.1 Tz1'.1 := disjoint_left.mpr fun w ha hb =>
          hc Tx' Tz1' hne_Txz1 ⟨w, mem_inter.mpr ⟨ha, hb⟩⟩ (h0.symm.trans h1)
        have hd2 : Disjoint Tx'.1 Tz2'.1 := disjoint_left.mpr fun w ha hb =>
          hc Tx' Tz2' hne_Txz2 ⟨w, mem_inter.mpr ⟨ha, hb⟩⟩ (h0.symm.trans h2)
        have hd3 : Disjoint Tz1'.1 Tz2'.1 := disjoint_left.mpr fun w ha hb =>
          hc Tz1' Tz2' hne_Tz1z2 ⟨w, mem_inter.mpr ⟨ha, hb⟩⟩ (h1.symm.trans h2)
        have hFeq : Fcol i = Tx'.1 ∪ (Tz1'.1 ∪ Tz2'.1) := by
          simp only [Fcol, if_neg hi0, if_pos h0, if_pos h1, if_pos h2]
        rw [hFeq, card_union_of_disjoint (disjoint_union_right.mpr ⟨hd1, hd2⟩),
          card_union_of_disjoint hd3, h3x _ Tx'.2 hxTx', h3z1 _ Tz1'.2 hz1Tz1', h3z2 _ Tz2'.2 hz2Tz2']
        exact ⟨by decide, fun hne => ((hne_all hne).1 (h0.symm.trans h1)).elim⟩
      · have hsub : insert x (insert z1 (V9 \ (S4 \ (S2 ∪ S3)))) ⊆ Fcol i := by
          intro w hw
          simp only [Fcol, if_neg hi0, if_pos h0, if_pos h1, if_neg h2, mem_union]
          rcases mem_insert.mp hw with rfl | hw
          · exact Or.inl hxTx'
          · rcases mem_insert.mp hw with rfl | hw
            · exact Or.inr (Or.inl hz1Tz1')
            · obtain ⟨hwV, hwn⟩ := mem_sdiff.mp hw
              by_cases hw4 : w ∈ S4
              · have h23 : w ∈ S2 ∪ S3 := by by_contra hc'; exact hwn (mem_sdiff.mpr ⟨hw4, hc'⟩)
                rcases mem_union.mp h23 with h2' | h3'
                · exact Or.inl (mem_of_mem_erase h2')
                · exact Or.inr (Or.inl (mem_of_mem_erase h3'))
              · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hwV, hw4⟩))
        have hcard : 9 ≤ (insert x (insert z1 (V9 \ (S4 \ (S2 ∪ S3))))).card := by
          rw [card_insert_of_notMem (by simp [hxz1, hxV9]),
            card_insert_of_notMem (fun h => hz1V9 (mem_sdiff.mp h).1),
            card_sdiff_of_subset (sdiff_subset.trans hS4_sub), hV9]
          have hle2 : (S4 \ (S2 ∪ S3)).card ≤ 2 := (card_le_card sdiff_subset).trans (by omega)
          omega
        exact ⟨hcard.trans (card_le_card hsub), fun hne => ((hne_all hne).1 (h0.symm.trans h1)).elim⟩
      · have hsub : insert x (insert z2 (V9 \ (S3 \ (S2 ∪ S4)))) ⊆ Fcol i := by
          intro w hw
          simp only [Fcol, if_neg hi0, if_pos h0, if_neg h1, if_pos h2, mem_union]
          rcases mem_insert.mp hw with rfl | hw
          · exact Or.inl hxTx'
          · rcases mem_insert.mp hw with rfl | hw
            · exact Or.inr (Or.inr hz2Tz2')
            · obtain ⟨hwV, hwn⟩ := mem_sdiff.mp hw
              by_cases hw3 : w ∈ S3
              · have h24 : w ∈ S2 ∪ S4 := by by_contra hc'; exact hwn (mem_sdiff.mpr ⟨hw3, hc'⟩)
                rcases mem_union.mp h24 with h2' | h4'
                · exact Or.inl (mem_of_mem_erase h2')
                · exact Or.inr (Or.inr (mem_of_mem_erase h4'))
              · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hwV, hw3⟩))
        have hcard : 9 ≤ (insert x (insert z2 (V9 \ (S3 \ (S2 ∪ S4))))).card := by
          rw [card_insert_of_notMem (by simp [hxz2, hxV9]),
            card_insert_of_notMem (fun h => hz2V9 (mem_sdiff.mp h).1),
            card_sdiff_of_subset (sdiff_subset.trans hS3_sub), hV9]
          have hle2 : (S3 \ (S2 ∪ S4)).card ≤ 2 := (card_le_card sdiff_subset).trans (by omega)
          omega
        exact ⟨hcard.trans (card_le_card hsub), fun hne => ((hne_all hne).2.1 (h0.symm.trans h2)).elim⟩
      · have hsub : insert x (V9 \ ((S3 ∩ S4) \ S2)) ⊆ Fcol i := by
          intro w hw
          simp only [Fcol, if_neg hi0, if_pos h0, if_neg h1, if_neg h2, mem_union]
          rcases mem_insert.mp hw with rfl | hw
          · exact Or.inl hxTx'
          · obtain ⟨hwV, hwn⟩ := mem_sdiff.mp hw
            by_cases hw3 : w ∈ S3
            · by_cases hw4 : w ∈ S4
              · have hw2 : w ∈ S2 := by
                  by_contra h2'; exact hwn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw3, hw4⟩, h2'⟩)
                exact Or.inl (mem_of_mem_erase hw2)
              · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hwV, hw4⟩))
            · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hwV, hw3⟩))
        have hcard : (insert x (V9 \ ((S3 ∩ S4) \ S2))).card = 10 - ((S3 ∩ S4) \ S2).card := by
          rw [card_insert_of_notMem (fun h => hxV9 (mem_sdiff.mp h).1),
            card_sdiff_of_subset (sdiff_subset.trans (inter_subset_left.trans hS3_sub)), hV9]
          have : ((S3 ∩ S4) \ S2).card ≤ 1 := (card_le_card sdiff_subset).trans hinter34
          omega
        have hle1 : ((S3 ∩ S4) \ S2).card ≤ 1 := (card_le_card sdiff_subset).trans hinter34
        refine ⟨by have := card_le_card hsub; omega, fun hne => ?_⟩
        obtain ⟨u, hu⟩ := hne
        have hu34 : u ∈ S3 ∩ S4 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hu).1).2, (mem_inter.mp hu).2⟩
        have hu2 : u ∈ S2 := (mem_inter.mp (mem_inter.mp hu).1).1
        have h34eq : S3 ∩ S4 = {u} := by
          have hc1 : (S3 ∩ S4).card = 1 := le_antisymm hinter34 (card_pos.mpr ⟨u, hu34⟩)
          obtain ⟨v, hv⟩ := card_eq_one.mp hc1
          have : u = v := mem_singleton.mp (hv ▸ hu34)
          exact this ▸ hv
        have hemp : (S3 ∩ S4) \ S2 = ∅ := by
          rw [h34eq]; ext w; simp only [mem_sdiff, mem_singleton, notMem_empty, iff_false, not_and, not_not]
          rintro rfl; exact hu2
        have := card_le_card hsub; rw [hcard, hemp, card_empty] at this; exact this
      · have hsub : insert z1 (insert z2 (V9 \ (S2 \ (S3 ∪ S4)))) ⊆ Fcol i := by
          intro w hw
          simp only [Fcol, if_neg hi0, if_neg h0, if_pos h1, if_pos h2, mem_union]
          rcases mem_insert.mp hw with rfl | hw
          · exact Or.inr (Or.inl hz1Tz1')
          · rcases mem_insert.mp hw with rfl | hw
            · exact Or.inr (Or.inr hz2Tz2')
            · obtain ⟨hwV, hwn⟩ := mem_sdiff.mp hw
              by_cases hw2 : w ∈ S2
              · have h34 : w ∈ S3 ∪ S4 := by by_contra hc'; exact hwn (mem_sdiff.mpr ⟨hw2, hc'⟩)
                rcases mem_union.mp h34 with h3' | h4'
                · exact Or.inr (Or.inl (mem_of_mem_erase h3'))
                · exact Or.inr (Or.inr (mem_of_mem_erase h4'))
              · exact Or.inl (mem_sdiff.mpr ⟨hwV, hw2⟩)
        have hcard : 9 ≤ (insert z1 (insert z2 (V9 \ (S2 \ (S3 ∪ S4))))).card := by
          rw [card_insert_of_notMem (by simp [hz1z2, hz1V9]),
            card_insert_of_notMem (fun h => hz2V9 (mem_sdiff.mp h).1),
            card_sdiff_of_subset (sdiff_subset.trans hS2_sub), hV9]
          have hle2 : (S2 \ (S3 ∪ S4)).card ≤ 2 := (card_le_card sdiff_subset).trans (by omega)
          omega
        exact ⟨hcard.trans (card_le_card hsub), fun hne => ((hne_all hne).2.2 (h1.symm.trans h2)).elim⟩
      · have hsub : insert z1 (V9 \ ((S2 ∩ S4) \ S3)) ⊆ Fcol i := by
          intro w hw
          simp only [Fcol, if_neg hi0, if_neg h0, if_pos h1, if_neg h2, mem_union]
          rcases mem_insert.mp hw with rfl | hw
          · exact Or.inr (Or.inl hz1Tz1')
          · obtain ⟨hwV, hwn⟩ := mem_sdiff.mp hw
            by_cases hw2 : w ∈ S2
            · by_cases hw4 : w ∈ S4
              · have hw3 : w ∈ S3 := by
                  by_contra h3'; exact hwn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw2, hw4⟩, h3'⟩)
                exact Or.inr (Or.inl (mem_of_mem_erase hw3))
              · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hwV, hw4⟩))
            · exact Or.inl (mem_sdiff.mpr ⟨hwV, hw2⟩)
        have hcard : (insert z1 (V9 \ ((S2 ∩ S4) \ S3))).card = 10 - ((S2 ∩ S4) \ S3).card := by
          rw [card_insert_of_notMem (fun h => hz1V9 (mem_sdiff.mp h).1),
            card_sdiff_of_subset (sdiff_subset.trans (inter_subset_left.trans hS2_sub)), hV9]
          have : ((S2 ∩ S4) \ S3).card ≤ 1 := (card_le_card sdiff_subset).trans hinter24
          omega
        have hle1 : ((S2 ∩ S4) \ S3).card ≤ 1 := (card_le_card sdiff_subset).trans hinter24
        refine ⟨by have := card_le_card hsub; omega, fun hne => ?_⟩
        obtain ⟨u, hu⟩ := hne
        have hu24 : u ∈ S2 ∩ S4 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hu).1).1, (mem_inter.mp hu).2⟩
        have hu3 : u ∈ S3 := (mem_inter.mp (mem_inter.mp hu).1).2
        have h24eq : S2 ∩ S4 = {u} := by
          have hc1 : (S2 ∩ S4).card = 1 := le_antisymm hinter24 (card_pos.mpr ⟨u, hu24⟩)
          obtain ⟨v, hv⟩ := card_eq_one.mp hc1
          have : u = v := mem_singleton.mp (hv ▸ hu24)
          exact this ▸ hv
        have hemp : (S2 ∩ S4) \ S3 = ∅ := by
          rw [h24eq]; ext w; simp only [mem_sdiff, mem_singleton, notMem_empty, iff_false, not_and, not_not]
          rintro rfl; exact hu3
        have := card_le_card hsub; rw [hcard, hemp, card_empty] at this; exact this
      · have hsub : insert z2 (V9 \ ((S2 ∩ S3) \ S4)) ⊆ Fcol i := by
          intro w hw
          simp only [Fcol, if_neg hi0, if_neg h0, if_neg h1, if_pos h2, mem_union]
          rcases mem_insert.mp hw with rfl | hw
          · exact Or.inr (Or.inr hz2Tz2')
          · obtain ⟨hwV, hwn⟩ := mem_sdiff.mp hw
            by_cases hw2 : w ∈ S2
            · by_cases hw3 : w ∈ S3
              · have hw4 : w ∈ S4 := by
                  by_contra h4'; exact hwn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw2, hw3⟩, h4'⟩)
                exact Or.inr (Or.inr (mem_of_mem_erase hw4))
              · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hwV, hw3⟩))
            · exact Or.inl (mem_sdiff.mpr ⟨hwV, hw2⟩)
        have hcard : (insert z2 (V9 \ ((S2 ∩ S3) \ S4))).card = 10 - ((S2 ∩ S3) \ S4).card := by
          rw [card_insert_of_notMem (fun h => hz2V9 (mem_sdiff.mp h).1),
            card_sdiff_of_subset (sdiff_subset.trans (inter_subset_left.trans hS2_sub)), hV9]
          have : ((S2 ∩ S3) \ S4).card ≤ 1 := (card_le_card sdiff_subset).trans hinter23
          omega
        have hle1 : ((S2 ∩ S3) \ S4).card ≤ 1 := (card_le_card sdiff_subset).trans hinter23
        refine ⟨by have := card_le_card hsub; omega, fun hne => ?_⟩
        obtain ⟨u, hu⟩ := hne
        have hu23 : u ∈ S2 ∩ S3 := (mem_inter.mp hu).1
        have hu4 : u ∈ S4 := (mem_inter.mp hu).2
        have h23eq : S2 ∩ S3 = {u} := by
          have hc1 : (S2 ∩ S3).card = 1 := le_antisymm hinter23 (card_pos.mpr ⟨u, hu23⟩)
          obtain ⟨v, hv⟩ := card_eq_one.mp hc1
          have : u = v := mem_singleton.mp (hv ▸ hu23)
          exact this ▸ hv
        have hemp : (S2 ∩ S3) \ S4 = ∅ := by
          rw [h23eq]; ext w; simp only [mem_sdiff, mem_singleton, notMem_empty, iff_false, not_and, not_not]
          rintro rfl; exact hu4
        have := card_le_card hsub; rw [hcard, hemp, card_empty] at this; exact this
      · exfalso; simp [h0, h1, h2] at hmem
  have hF_sum : 48 ≤ ∑ i : I, (Fcol i).card := by
    have hc0_card : (Fcol c0).card = 3 := by simp [Fcol, hT1_3]
    rw [← add_sum_erase _ _ (mem_univ c0), hc0_card]
    by_cases hne : (S2 ∩ S3 ∩ S4).Nonempty
    · obtain ⟨w, hw⟩ := hne
      have h2 := (mem_inter.mp (mem_inter.mp hw).1).1
      have h3 := (mem_inter.mp (mem_inter.mp hw).1).2
      have h4 := (mem_inter.mp hw).2
      have h01 : a0 ≠ a1 := fun eq => disjoint_left.mp (hdisj23 eq) h2 h3
      have h02 : a0 ≠ a2 := fun eq => disjoint_left.mp (hdisj24 eq) h2 h4
      have h12 : a1 ≠ a2 := fun eq => disjoint_left.mp (hdisj34 eq) h3 h4
      let Aset : Finset I := {a0, a1, a2}
      have hAsub : Aset ⊆ (univ : Finset I).erase c0 := fun i hi => by
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rcases (show i = a0 ∨ i = a1 ∨ i = a2 by simpa [Aset] using hi) with rfl | rfl | rfl <;> assumption
      have hAcard : Aset.card = 3 := by
        rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
      have hsplit : ∑ i ∈ (univ : Finset I).erase c0, (Fcol i).card =
          (∑ i ∈ ((univ : Finset I).erase c0) \ Aset, (Fcol i).card) +
          ∑ i ∈ Aset, (Fcol i).card := (sum_sdiff hAsub).symm
      have hA30 : 30 ≤ ∑ i ∈ Aset, (Fcol i).card := by
        calc 30 = ∑ _i ∈ Aset, 10 := by rw [sum_const, smul_eq_mul, hAcard]
          _ ≤ _ := sum_le_sum fun i hi =>
              ((hcard_other i (mem_erase.mp (hAsub hi)).1).2 hi).2 ⟨w, hw⟩
      have hR16 : 16 ≤ ∑ i ∈ ((univ : Finset I).erase c0) \ Aset, (Fcol i).card := by
        have hrc : (((univ : Finset I).erase c0) \ Aset).card = 2 := by
          rw [card_sdiff_of_subset hAsub, card_erase_of_mem (mem_univ c0), card_univ,
            Fintype.card_fin, hAcard]
        calc 16 = ∑ _i ∈ ((univ : Finset I).erase c0) \ Aset, 8 := by rw [sum_const, smul_eq_mul, hrc]
          _ ≤ _ := sum_le_sum fun i hi =>
              ((hcard_other i (mem_erase.mp (mem_sdiff.mp hi).1).1).1 (mem_sdiff.mp hi).2).2
      have h46 : 46 ≤ ∑ i ∈ (univ : Finset I).erase c0, (Fcol i).card := by
        rw [hsplit]; exact Nat.add_le_add hR16 hA30
      exact (show 48 ≤ 3 + 46 by decide).trans (Nat.add_le_add_left h46 3)
    · have hemp : S2 ∩ S3 ∩ S4 = ∅ := not_nonempty_iff_eq_empty.mp hne
      have h1 : 45 ≤ ∑ i ∈ (univ : Finset I).erase c0, (Fcol i).card := by
        have hrc : ((univ : Finset I).erase c0).card = 5 := by
          rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
        calc 45 = ∑ _i ∈ (univ : Finset I).erase c0, 9 := by rw [sum_const, smul_eq_mul, hrc]
          _ ≤ _ := sum_le_sum fun i hi => by
              have hi0 := (mem_erase.mp hi).1
              by_cases hm' : i ∈ ({a0, a1, a2} : Finset I)
              · exact ((hcard_other i hi0).2 hm').1
              · exact ((hcard_other i hi0).1 hm').1 hemp
      exact Nat.add_le_add_left h1 3
  have hbound : ∑ i : I, (Fcol i).card ≤
      (∑ i : I, (supportColor c i).card) + ∑ i : I, (Hall.filter fun p => p.2 = i).card := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro i _
    exact (card_le_card (hF_sub i)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hHall_sum : ∑ i : I, (Hall.filter fun p => p.2 = i).card = Hall.card := by
    have h := sum_group_colors Hall (univ : Finset I) Prod.snd (fun _ => (1 : ℕ))
    simpa only [sum_const, smul_eq_mul, mul_one, mem_univ, filter_true] using h
  rw [sum_supportColor_eq hc, hHall_sum] at hbound
  have h41 := sum_triples_card_le hL hM
  omega

set_option maxHeartbeats 800000 in
private lemma distinct_triples_absurd {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {x z1 z2 : V} (hxz1 : x ≠ z1) (hxz2 : x ≠ z2)
    (hx : pd M x = 7) (hz1_7 : pd M z1 = 7) (hz2_7 : pd M z2 = 7)
    (htx2 : td M x = 2) (hlx2 : largeDegree L x = 2)
    (hstarx : (Triples M).filter (fun b => x ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ x ∈ b))
    (h3x : ∀ b ∈ Triples M, x ∈ b → b.card = 3)
    (htz1 : td M z1 = 2) (hlz1 : largeDegree L z1 = 2)
    (hstarz1 : (Triples M).filter (fun b => z1 ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ z1 ∈ b))
    (h3z1 : ∀ b ∈ Triples M, z1 ∈ b → b.card = 3)
    (htz2 : td M z2 = 2) (hlz2 : largeDegree L z2 = 2)
    (hstarz2 : (Triples M).filter (fun b => z2 ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ z2 ∈ b))
    (T1 T2 T3 : ↑(Triples M)) (hsame : T1 ≠ T2)
    (hxT1 : x ∈ T1.1) (hz1T1 : z1 ∈ T1.1)
    (hxT2 : x ∈ T2.1) (hz2T2 : z2 ∈ T2.1)
    (hz1T3 : z1 ∈ T3.1) (hz2T3 : z2 ∈ T3.1)
    (Hx Hz1 Hz2 : Finset (V × I))
    (hHx2 : Hx.card ≤ 2) (hHz1_2 : Hz1.card ≤ 2) (hHz2_2 : Hz2.card ≤ 2)
    (hHx : ∀ u ∈ nb (Pairs M) x, ∀ i ∉ tc c x, u ∉ supportColor c i → (u, i) ∈ Hx)
    (hHz1 : ∀ u ∈ nb (Pairs M) z1, ∀ i ∉ tc c z1, u ∉ supportColor c i → (u, i) ∈ Hz1)
    (hHz2 : ∀ u ∈ nb (Pairs M) z2, ∀ i ∉ tc c z2, u ∉ supportColor c i → (u, i) ∈ Hz2) :
    False := by
  let Y := nb (Pairs M) x
  have hY : Y.card = 7 := (nb_card (fun _ => pair2) x).trans hx
  have hT13 : T1 ≠ T3 := fun eq => by
    have hz2m : z2 ∈ T1.1 := eq ▸ hz2T3
    have hsub : ({x, z2} : B) ⊆ T1.1 ∩ T2.1 := fun w hw => by
      rcases (show w = x ∨ w = z2 by simpa using hw) with rfl | rfl
      · exact mem_inter.mpr ⟨hxT1, hxT2⟩
      · exact mem_inter.mpr ⟨hz2m, hz2T2⟩
    have hl := QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
      T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) (fun e => hsame (Subtype.ext e))
    have h2 := (card_pair hxz2) ▸ card_le_card hsub; omega
  have hT23 : T2 ≠ T3 := fun eq => by
    have hz1m : z1 ∈ T2.1 := eq ▸ hz1T3
    have hsub : ({x, z1} : B) ⊆ T1.1 ∩ T2.1 := fun w hw => by
      rcases (show w = x ∨ w = z1 by simpa using hw) with rfl | rfl
      · exact mem_inter.mpr ⟨hxT1, hxT2⟩
      · exact mem_inter.mpr ⟨hz1T1, hz1m⟩
    have hl := QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
      T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) (fun e => hsame (Subtype.ext e))
    have h2 := (card_pair hxz1) ▸ card_le_card hsub; omega
  have hTix : ti (M := M) x = {T1, T2} := by
    have hti2 : (ti (M := M) x).card = 2 := (ti_card x).trans htx2
    have hsub : ({T1, T2} : Finset ↑(Triples M)) ⊆ ti (M := M) x := fun a ha => by
      rcases (show a = T1 ∨ a = T2 by simpa using ha) with rfl | rfl <;>
        exact mem_filter.mpr ⟨mem_attach _ _, by assumption⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hti2, card_pair hsame])).symm
  have hTiz1 : ti (M := M) z1 = {T1, T3} := by
    have hti2 : (ti (M := M) z1).card = 2 := (ti_card z1).trans htz1
    have hsub : ({T1, T3} : Finset ↑(Triples M)) ⊆ ti (M := M) z1 := fun a ha => by
      rcases (show a = T1 ∨ a = T3 by simpa using ha) with rfl | rfl <;>
        exact mem_filter.mpr ⟨mem_attach _ _, by assumption⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hti2, card_pair hT13])).symm
  have hTiz2 : ti (M := M) z2 = {T2, T3} := by
    have hti2 : (ti (M := M) z2).card = 2 := (ti_card z2).trans htz2
    have hsub : ({T2, T3} : Finset ↑(Triples M)) ⊆ ti (M := M) z2 := fun a ha => by
      rcases (show a = T2 ∨ a = T3 by simpa using ha) with rfl | rfl <;>
        exact mem_filter.mpr ⟨mem_attach _ _, by assumption⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hti2, card_pair hT23])).symm
  let c0 := c T1; let c1 := c T2; let c2 := c T3
  have hc01 : c0 ≠ c1 := hc T1 T2 hsame ⟨x, mem_inter.mpr ⟨hxT1, hxT2⟩⟩
  have hc02 : c0 ≠ c2 := hc T1 T3 hT13 ⟨z1, mem_inter.mpr ⟨hz1T1, hz1T3⟩⟩
  have hc12 : c1 ≠ c2 := hc T2 T3 hT23 ⟨z2, mem_inter.mpr ⟨hz2T2, hz2T3⟩⟩
  have htc_x : tc c x = {c0, c1} := by simp [tc, hTix, c0, c1]
  have htc_z1 : tc c z1 = {c0, c2} := by simp [tc, hTiz1, c0, c2]
  have htc_z2 : tc c z2 = {c1, c2} := by simp [tc, hTiz2, c1, c2]
  have hT1_3 := h3x T1.1 T1.2 hxT1
  have hT2_3 := h3x T2.1 T2.2 hxT2
  have hT3_3 := h3z1 T3.1 T3.2 hz1T3
  have hU6_le : (T1.1 ∪ (T2.1 ∪ T3.1)).card ≤ 6 := by
    have h1 : (T2.1 ∪ T3.1).card ≤ 5 := by
      have h := card_union_add_card_inter T2.1 T3.1
      have hi : 1 ≤ (T2.1 ∩ T3.1).card := card_pos.mpr ⟨z2, mem_inter.mpr ⟨hz2T2, hz2T3⟩⟩
      omega
    have h2 := card_union_add_card_inter T1.1 (T2.1 ∪ T3.1)
    have hi : 2 ≤ (T1.1 ∩ (T2.1 ∪ T3.1)).card := by
      have hs : ({x, z1} : B) ⊆ T1.1 ∩ (T2.1 ∪ T3.1) := fun w hw => by
        rcases (show w = x ∨ w = z1 by simpa using hw) with rfl | rfl
        · exact mem_inter.mpr ⟨hxT1, mem_union_left _ hxT2⟩
        · exact mem_inter.mpr ⟨hz1T1, mem_union_right _ hz1T3⟩
      exact (card_pair hxz1) ▸ card_le_card hs
    omega
  let Y6 := (univ : B) \ (T1.1 ∪ (T2.1 ∪ T3.1))
  have hY6 : 6 ≤ Y6.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hY6_nbx (w : V) (hw : w ∈ Y6) : w ∈ nb (Pairs M) x := by
    have hnot := (mem_sdiff.mp hw).2
    have hxw : x ≠ w := fun e => hnot (mem_union_left _ (e ▸ hxT1))
    apply mem_nb_of_not_in_triples hL hM hx hlx2 hxw _ hstarx
    intro b hb hxb hwb
    have hbm : (⟨b, hb⟩ : ↑(Triples M)) ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxb⟩
    rw [hTix, mem_insert, mem_singleton] at hbm
    rcases hbm with h | h
    · exact hnot (mem_union_left _ (congrArg Subtype.val h ▸ hwb))
    · exact hnot (mem_union_right _ (mem_union_left _ (congrArg Subtype.val h ▸ hwb)))
  have hY6_nbz1 (w : V) (hw : w ∈ Y6) : w ∈ nb (Pairs M) z1 := by
    have hnot := (mem_sdiff.mp hw).2
    have hzw : z1 ≠ w := fun e => hnot (mem_union_left _ (e ▸ hz1T1))
    apply mem_nb_of_not_in_triples hL hM hz1_7 hlz1 hzw _ hstarz1
    intro b hb hzb hwb
    have hbm : (⟨b, hb⟩ : ↑(Triples M)) ∈ ti (M := M) z1 := mem_filter.mpr ⟨mem_attach _ _, hzb⟩
    rw [hTiz1, mem_insert, mem_singleton] at hbm
    rcases hbm with h | h
    · exact hnot (mem_union_left _ (congrArg Subtype.val h ▸ hwb))
    · exact hnot (mem_union_right _ (mem_union_right _ (congrArg Subtype.val h ▸ hwb)))
  have hY6_nbz2 (w : V) (hw : w ∈ Y6) : w ∈ nb (Pairs M) z2 := by
    have hnot := (mem_sdiff.mp hw).2
    have hzw : z2 ≠ w := fun e => hnot (mem_union_right _ (mem_union_left _ (e ▸ hz2T2)))
    apply mem_nb_of_not_in_triples hL hM hz2_7 hlz2 hzw _ hstarz2
    intro b hb hzb hwb
    have hbm : (⟨b, hb⟩ : ↑(Triples M)) ∈ ti (M := M) z2 := mem_filter.mpr ⟨mem_attach _ _, hzb⟩
    rw [hTiz2, mem_insert, mem_singleton] at hbm
    rcases hbm with h | h
    · exact hnot (mem_union_right _ (mem_union_left _ (congrArg Subtype.val h ▸ hwb)))
    · exact hnot (mem_union_right _ (mem_union_right _ (congrArg Subtype.val h ▸ hwb)))
  have hcost_tri (Ti : ↑(Triples M)) (hTi3 : Ti.1.card = 3) (hdisjY : Disjoint Ti.1 Y6)
      (H : Finset (V × I)) (hH2 : H.card ≤ 2)
      (hcovY : ∀ w ∈ Y6, w ∉ supportColor c (c Ti) → (w, c Ti) ∈ H) :
      6 ≤ colorCost c (c Ti) := by
    let col := (Triples M).attach.filter fun b => c b = c Ti
    have hTim : Ti ∈ col := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
    let rest := col.erase Ti
    have hsubY : Y6 \ H.image Prod.fst ⊆ rest.biUnion Subtype.val := by
      intro w hw
      obtain ⟨hwY, hwnH⟩ := mem_sdiff.mp hw
      have hwS : w ∈ supportColor c (c Ti) := by
        by_contra hns
        exact hwnH (mem_image.mpr ⟨(w, c Ti), hcovY w hwY hns, rfl⟩)
      obtain ⟨b, hbcol, hwb⟩ := mem_biUnion.mp hwS
      have hbne : b ≠ Ti := fun eq => disjoint_left.mp hdisjY (eq ▸ hwb) hwY
      exact mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hbne, hbcol⟩, hwb⟩
    have h4 : 4 ≤ (rest.biUnion Subtype.val).card := by
      have h1 := card_le_card hsubY
      have h2 := card_sdiff_add_card_inter Y6 (H.image Prod.fst)
      have h3 : (Y6 ∩ H.image Prod.fst).card ≤ 2 :=
        (card_le_card inter_subset_right).trans (card_image_le.trans hH2)
      omega
    have hrest4 := (cost_ge_of_subset_support hL hM (c Ti) rest (erase_subset _ _)).1 h4
    have hsplit := sum_erase_add col (fun b => if b.1.card = 4 then 5 else 2) hTim
    change (∑ b ∈ rest, _) + (if Ti.1.card = 4 then 5 else 2) = colorCost c (c Ti) at hsplit
    rw [hTi3] at hsplit; simp only [Nat.reduceEqDiff, if_false] at hsplit
    omega
  have hcost_c0 : 6 ≤ colorCost c c0 :=
    hcost_tri T1 hT1_3 (disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_union_left _ h1))
      Hz2 hHz2_2 (fun w hw hns => hHz2 w (hY6_nbz2 w hw) c0 (by simp [htc_z2, hc01, hc02]) hns)
  have hcost_c1 : 6 ≤ colorCost c c1 :=
    hcost_tri T2 hT2_3
      (disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_union_right _ (mem_union_left _ h1)))
      Hz1 hHz1_2 (fun w hw hns => hHz1 w (hY6_nbz1 w hw) c1 (by simp [htc_z1, hc01.symm, hc12]) hns)
  have hcost_c2 : 6 ≤ colorCost c c2 :=
    hcost_tri T3 hT3_3
      (disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_union_right _ (mem_union_right _ h1)))
      Hx hHx2 (fun w hw hns => hHx w (hY6_nbx w hw) c2 (by simp [htc_x, hc02.symm, hc12.symm]) hns)
  let C3 : Finset I := {c0, c1, c2}
  have hC3 : C3.card = 3 := by rw [card_insert_of_notMem (by simp [hc01, hc02]), card_pair hc12]
  let O3 : Finset I := univ \ C3
  have hO3 : O3.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hC3]
  have hcost_O3_ge4 (i : I) (hi : i ∈ O3) : 4 ≤ colorCost c i := by
    have hiC := (mem_sdiff.mp hi).2
    have h0 : i ≠ c0 := fun e => hiC (by simp [C3, e])
    have h1 : i ≠ c1 := fun e => hiC (by simp [C3, e])
    have hsubY : Y \ Hx.image Prod.fst ⊆ supportColor c i := fun w hw => by
      obtain ⟨hwY, hwn⟩ := mem_sdiff.mp hw
      by_contra hns
      exact hwn (mem_image.mpr ⟨(w, i), hHx w hwY i (by simp [htc_x, h0, h1]) hns, rfl⟩)
    have h5 : 4 ≤ (supportColor c i).card := by
      have h1' := card_le_card hsubY
      have h2' := card_sdiff_add_card_inter Y (Hx.image Prod.fst)
      have h3' : (Y ∩ Hx.image Prod.fst).card ≤ 2 :=
        (card_le_card inter_subset_right).trans (card_image_le.trans hHx2)
      omega
    exact (cost_ge_of_subset_support hL hM i _ Subset.rfl).1 h5
  obtain ⟨iBest, hiBestO, hiBestNot⟩ : ∃ i ∈ O3, i ∉ Hx.image Prod.snd := by
    apply exists_mem_notMem_of_card_lt_card
    exact (card_image_le.trans hHx2).trans_lt (by omega)
  have hcost_best : 6 ≤ colorCost c iBest := by
    have hiC := (mem_sdiff.mp hiBestO).2
    have h0 : iBest ≠ c0 := fun e => hiC (by simp [C3, e])
    have h1 : iBest ≠ c1 := fun e => hiC (by simp [C3, e])
    have hsubY : Y ⊆ supportColor c iBest := fun w hw => by
      by_contra hns
      exact hiBestNot (mem_image.mpr ⟨(w, iBest), hHx w hw iBest (by simp [htc_x, h0, h1]) hns, rfl⟩)
    exact (cost_ge_of_subset_support hL hM iBest _ Subset.rfl).2 (hY ▸ card_le_card hsubY)
  have hsumO3 : 14 ≤ ∑ i ∈ O3, colorCost c i := by
    rw [← sum_erase_add _ _ hiBestO]
    have hrest : 8 ≤ ∑ i ∈ O3.erase iBest, colorCost c i := by
      have hc' : (O3.erase iBest).card = 2 := by rw [card_erase_of_mem hiBestO, hO3]
      calc 8 = ∑ _i ∈ O3.erase iBest, 4 := by rw [sum_const, smul_eq_mul, hc']
        _ ≤ _ := sum_le_sum fun i hi => hcost_O3_ge4 i (mem_of_mem_erase hi)
    omega
  have hsumC3 : 18 ≤ ∑ i ∈ C3, colorCost c i := by
    rw [show C3 = insert c0 (insert c1 {c2}) from rfl,
      sum_insert (by simp [hc01, hc02]), sum_insert (by simp [hc12]), sum_singleton]
    omega
  have htot : ∑ i : I, colorCost c i = (∑ i ∈ O3, colorCost c i) + ∑ i ∈ C3, colorCost c i :=
    (sum_sdiff (subset_univ C3) (f := colorCost c)).symm
  have h30 := sum_colorCost_le hL hM c
  omega

set_option maxHeartbeats 800000 in
/-- At an optimal assignment for six large-block colors, every degree-seven point is hit. -/
private lemma all_sevens_hit {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hx : pd M x = 7) : 0 < ac A x := by
  by_contra! h0
  have hx0 : ac A x = 0 := by omega
  let Y := nb (Pairs M) x
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 7 := (nb_card (fun _ => pair2) x).trans hx
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hm hcard (mem_nb.mp hy) (unused_pair hx0 (by simp))
  have hPge1 : 1 ≤ P.card := by
    obtain ⟨p, hpA, hpi, hne⟩ := used_cover_count hL hM hc hA hx hx0 hfull
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hpi, hne⟩⟩
  have hPle2 : P.card ≤ 2 := blockers_at_most_two hL hM hc hA hm hcard hx hx0
  have hPne1 : P.card ≠ 1 := blockers_ne_one hL hM hc hA hm hcard hx hx0
  have hP2 : P.card = 2 := by omega
  -- Extract the two blockers p1, p2 and their distinct outside endpoints z1, z2.
  obtain ⟨p1, p2, hp12, hPeq⟩ := card_eq_two.mp hP2
  have hp1m : p1 ∈ P := hPeq ▸ mem_insert_self _ _
  have hp2m : p2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_singleton_self _)
  have extract (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ insert x Y, p.1 = {y, z} ∧ pd M z = 7 ∧ ac A z = 1 ∧
        ∃ D : Assign, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          ac D z = 0 ∧ ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    obtain ⟨hpA, hpi, y, hy⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, hyz, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← hpe] using hpA
    have hxy := mem_pair_ne (mem_nb.mp hyY)
    have hxz : x ≠ z := by
      intro h; exact unused_pair hx0 (show x ∈ p.1 by simp [hpe, h]) (mem_image.mpr ⟨p, hpA, rfl⟩)
    let D := insert (({x, y} : B), p.2) (A.erase (({y, z} : B), p.2))
    have hD : Valid c D := swap_valid hA hp' hpi (mem_nb.mp hyY) (unused_pair hx0 (by simp))
    obtain ⟨hDc, hDx, hDz, hDr⟩ := swap_counts hxy hxz hyz.symm hp' (unused_pair hx0 (by simp))
    obtain ⟨hz7, hz1, hDs⟩ := high_single_of_miss hxz hx hx0 hDx hDz hDr (hm D hD)
    have hnz : z ∉ Y := by
      intro hz
      have h := no_add_gt (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz) (unused_pair hx0 (by simp))
      rw [used_card hc hA, used_card hc hA, hx0, hz1] at h
      have hb := d_bound hM z; have hb' := d_bound hM x; omega
    exact ⟨y, hyY, z, by simp [hxz.symm, hnz], hpe, hz7, hz1, D, hD, hDs, hDc,
      by change ac D z + 1 = ac A z at hDz; omega, hDr⟩
  obtain ⟨y1, hy1Y, z1, hz1out, hp1e, hz1_7, hz1_1, D1, hD1, hD1s, hD1c, hD1z, hD1r⟩ := extract p1 hp1m
  obtain ⟨y2, hy2Y, z2, hz2out, hp2e, hz2_7, hz2_1, D2, hD2, hD2s, hD2c, hD2z, hD2r⟩ := extract p2 hp2m
  have hxz1 : x ≠ z1 := fun h => hz1out (h ▸ mem_insert_self _ _)
  have hxz2 : x ≠ z2 := fun h => hz2out (h ▸ mem_insert_self _ _)
  have hz1z2 : z1 ≠ z2 := by
    intro h; subst h
    exact hp12 (single_eq hz1_1 (mem_filter.mp hp1m).1 (mem_filter.mp hp2m).1
      (by simp [hp1e]) (by simp [hp2e]))
  have hm1 (E : Assign) (hE : Valid c E) : score M E ≤ score M D1 := hD1s.symm ▸ hm E hE
  have hc1 (E : Assign) (hE : Valid c E) (hs : score M E = score M D1) : E.card ≤ D1.card :=
    hD1c.symm ▸ hcard E hE (hs.trans hD1s)
  have hm2 (E : Assign) (hE : Valid c E) : score M E ≤ score M D2 := hD2s.symm ▸ hm E hE
  have hc2 (E : Assign) (hE : Valid c E) (hs : score M E = score M D2) : E.card ≤ D2.card :=
    hD2c.symm ▸ hcard E hE (hs.trans hD2s)
  -- Star info at x, z1, z2: each has exactly 2 triples in M (= in L).
  obtain ⟨htx2, hlx2, _, hstarx, h3x⟩ := star_eq_triples hL hM hc hA hm hcard hx hx0
  obtain ⟨htz1, hlz1, _, hstarz1, h3z1⟩ := star_eq_triples hL hM hc hD1 hm1 hc1 hz1_7 hD1z
  obtain ⟨htz2, hlz2, _, hstarz2, h3z2⟩ := star_eq_triples hL hM hc hD2 hm2 hc2 hz2_7 hD2z
  -- {x, z1, z2} is independent in M!
  have hnxz1 : ({x, z1} : B) ∉ M := fun h => hz1out (mem_insert_of_mem (mem_nb.mpr (mem_filter.mpr ⟨h, card_pair hxz1⟩)))
  have hnxz2 : ({x, z2} : B) ∉ M := fun h => hz2out (mem_insert_of_mem (mem_nb.mpr (mem_filter.mpr ⟨h, card_pair hxz2⟩)))
  have hnz1z2 : ({z1, z2} : B) ∉ M := by
    intro h
    have hf : ({z1, z2} : B) ∈ Pairs M := mem_filter.mpr ⟨h, card_pair hz1z2⟩
    have hno := no_add_gt (fun _ _ => no_add hD1 hm1 hc1) hf (unused_pair hD1z (by simp))
    rw [used_card hc hD1, used_card hc hD1, hD1z, hD1r z2 hxz2.symm hz1z2.symm] at hno
    omega
  -- Every missing pair in {x, z1, z2} is covered by a triple in Triples M!
  have cov_triple {u v : V} (hu7 : pd M u = 7) (hlu2 : largeDegree L u = 2)
      (hstar : (Triples M).filter (fun b => u ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ u ∈ b))
      (huv : u ≠ v) (hno : ({u, v} : B) ∉ M) :
      ∃ T : ↑(Triples M), u ∈ T.1 ∧ v ∈ T.1 := by
    have hpd : pd M u = pairDegree M u := by simp only [pd, Pairs, PairDegree, filter_filter]
    have hfull' := E19QuadSevenGeometry.full_pair_star hL hM (hpd.symm ▸ hu7) hlu2
    obtain ⟨b, hbL, hub, hvb⟩ := QuadFrame.cover hL u v huv
    have h2 := QuadFrame.minSize hL b hbL
    have h3 : 3 ≤ b.card := by
      by_contra hlt
      have hb2 : b.card = 2 := by omega
      have hsub : ({u, v} : B) ⊆ b := fun w hw => by
        rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl <;> assumption
      have hbeq : b = {u, v} := (eq_of_subset_of_card_le hsub (by rw [hb2, card_pair huv])).symm
      have hbM : b ∈ M.filter (fun a => a.card = 2 ∧ u ∈ a) :=
        hfull' ▸ mem_filter.mpr ⟨hbL, hb2, hub⟩
      exact hno (hbeq ▸ (mem_filter.mp hbM).1)
    have hbT : b ∈ (Triples M).filter (fun a => u ∈ a) := hstar.symm ▸ mem_filter.mpr ⟨hbL, h3, hub⟩
    exact ⟨⟨b, (mem_filter.mp hbT).1⟩, hub, hvb⟩
  obtain ⟨T1, hxT1, hz1T1⟩ := cov_triple hx hlx2 hstarx hxz1 hnxz1
  obtain ⟨T2, hxT2, hz2T2⟩ := cov_triple hx hlx2 hstarx hxz2 hnxz2
  obtain ⟨T3, hz1T3, hz2T3⟩ := cov_triple hz1_7 hlz1 hstarz1 hz1z2 hnz1z2
  -- Extract the hole sets Hx, Hz1, Hz2 of size ≤ 2 each!
  obtain ⟨Hx, hHx2, hHx⟩ := unhit_holes hL hM hc hA hm hcard hx hx0
  obtain ⟨Hz1, hHz1_2, hHz1⟩ := unhit_holes hL hM hc hD1 hm1 hc1 hz1_7 hD1z
  obtain ⟨Hz2, hHz2_2, hHz2⟩ := unhit_holes hL hM hc hD2 hm2 hc2 hz2_7 hD2z
  by_cases hsame : T1 = T2
  · exact common_triple_absurd hL hM hc hxz1 hxz2 hz1z2 hx hz1_7 hz2_7
      htx2 hlx2 hstarx h3x htz1 hlz1 hstarz1 h3z1 htz2 hlz2 hstarz2 h3z2
      T1 hxT1 hz1T1 (hsame ▸ hz2T2) Hx Hz1 Hz2 hHx2 hHz1_2 hHz2_2 hHx hHz1 hHz2
  · exact distinct_triples_absurd hL hM hc hxz1 hxz2 hx hz1_7 hz2_7
      htx2 hlx2 hstarx h3x htz1 hlz1 hstarz1 h3z1 htz2 hlz2 hstarz2
      T1 T2 T3 hsame hxT1 hz1T1 hxT2 hz2T2 hz1T3 hz2T3
      Hx Hz1 Hz2 hHx2 hHz1_2 hHz2_2 hHx hHz1 hHz2

set_option maxHeartbeats 800000 in
/-- Recoloring an absorbed pair and adding a tight residual edge strictly increases the score. -/
private lemma recolor_tight_and_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {u v w : V} (hdu : pd M u = 7) (hdv : pd M v = 7)
    (hau : ac A u = 1) (hav : ac A v = 1) {i j : I}
    (hp : (({v, w} : B), i) ∈ A) (hiu : i ∉ used c A u)
    (hjv : j ∉ used c A v) (hjw : j ∉ used c A w)
    (he : ({u, v} : B) ∈ Pairs M) (hf : ({u, v} : B) ∉ A.image Prod.fst) : False := by
  let p : Entry := ({v, w}, i)
  let q : Entry := ({v, w}, j)
  let R := A.erase p
  let C := insert q R
  have hij : i ≠ j := fun eq => hjv (mem_union_right _ (mem_pc.mpr ⟨p, hp, by simp [p], eq⟩))
  have hR : Valid c R := valid_sub hA (erase_subset _ _)
  have hC : Valid c C := valid_ins hR (hA.1 p hp).1 (fresh_erase hA hp) (by
    intro z hz h
    have hu := used_sub (erase_subset p A) z h
    rcases (show z = v ∨ z = w by simpa [p] using hz) with rfl | rfl
    · exact hjv hu
    · exact hjw hu)
  have hq : q ∉ R := fun h => fresh_erase hA hp (mem_image.mpr ⟨q, h, rfl⟩)
  have heq (z : V) : ac C z = ac A z := by
    have h1 := insert_card_inc hq z
    have h2 := erase_card_inc hp z
    change ac C z = ac R z + _ at h1
    change ac R z + _ = ac A z at h2
    rw [h1]; exact h2
  have hfC : ({u, v} : B) ∉ C.image Prod.fst := by
    rintro h; obtain ⟨a, ha, hae⟩ := mem_image.mp h
    rcases mem_insert.mp ha with rfl | ha
    · exact hf (mem_image.mpr ⟨p, hp, hae⟩)
    · exact hf (mem_image.mpr ⟨a, erase_subset _ _ ha, hae⟩)
  have hfree (z : V) (hz : z ∈ ({u, v} : B)) : i ∉ used c C z := by
    rintro hiz
    have old : i ∈ used c R z := by
      rcases mem_union.mp hiz with ht | hpz
      · exact mem_union_left _ ht
      · obtain ⟨a, ha, hza, hai⟩ := mem_pc.mp hpz
        rcases mem_insert.mp ha with rfl | ha
        · exact (hij hai.symm).elim
        · exact mem_union_right _ (mem_pc.mpr ⟨a, ha, hza, hai⟩)
    rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl
    · exact hiu (used_sub (erase_subset p A) z old)
    · exact erase_free hA hp (by simp) old
  let D := insert (({u, v} : B), i) C
  have hD : Valid c D := valid_ins hC he hfC hfree
  have hnew (z : V) : ac D z = ac A z + if z ∈ ({u, v} : B) then 1 else 0 := by
    rw [show ac D z = _ from insert_card_inc (fun h => hfC (mem_image.mpr ⟨_, h, rfl⟩)) z, heq z]
  have hle (z : V) : weight M A z ≤ weight M D z := by
    unfold weight; split_ifs
    · apply value_mono; rw [hnew]; omega
    · rfl
  have hlt : weight M A u < weight M D u := by
    simp [weight, hdu, hnew, hau, value]
  exact (Nat.not_lt_of_ge (hm D hD)) (sum_lt_sum (fun z _ => hle z) ⟨u, mem_univ _, hlt⟩)

set_option maxHeartbeats 1600000 in
/-- Alternating path proof: at an optimal assignment with all degree-seven points hit, no two tight-6 vertices are adjacent. -/
private lemma no_tight_six_edge {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 7)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (hall : ∀ v, pd M v = 7 → 0 < ac A v)
    {x0 y0 : V} (he0 : ({x0, y0} : B) ∈ remaining M A)
    (hx6 : 6 ≤ PairDegree (remaining M A) x0) (hy6 : 6 ≤ PairDegree (remaining M A) y0) :
    False := by
  have hfullA (a b : V) (he : ({a, b} : B) ∈ remaining M A) : used c A a ∪ used c A b = univ :=
    no_add hA hm hcard (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  obtain ⟨hx7, hy7, htx2, hty2, hdisj0⟩ := residual_edge_palettes hM hd hc hA hfullA he0 hx6 hy6
  have hax1 : ac A x0 = 1 := by
    have := residual_split hA x0; have := hall x0 hx7; omega
  have hay1 : ac A y0 = 1 := by
    have := residual_split hA y0; have := hall y0 hy7; omega
  have hxy0 : x0 ≠ y0 := mem_pair_ne (mem_sdiff.mp he0).1
  let P0 := used c A x0
  let P1 := used c A y0
  have hP0c : P0.card = 3 := by rw [used_card hc hA, htx2, hax1]
  have hP1c : P1.card = 3 := by rw [used_card hc hA, hty2, hay1]
  have hP01u : P0 ∪ P1 = univ := hfullA x0 y0 he0
  -- One step from k = 0 to get the anchor edge ({y0, x0}, i1) in D1.
  have hstep_tight {D : Assign} (hD : Valid c D)
      (hDs : score M D = score M A) (hDc : D.card = A.card)
      {u v : V} (huvE : ({u, v} : B) ∈ remaining M D)
      (hu7 : pd M u = 7) (hv7 : pd M v = 7) (hau : ac D u = 1) (hav : ac D v = 1)
      (Pa Pb : Finset I) (hPa : used c D v = Pa) (hPb : used c D u = Pb)
      (hdisj : Disjoint Pa Pb) (huni : Pa ∪ Pb = univ) (hPbc : Pb.card = 3) :
      ∃ w i, (({v, w} : B), i) ∈ D ∧ i ∈ Pa ∧ i ∉ Pb ∧ w ≠ u ∧ w ≠ v ∧
        pd M w = 7 ∧ td M w = 2 ∧ ac D w = 2 ∧ used c D w = insert i Pb ∧
        let D' := insert (({u, v} : B), i) (D.erase (({v, w} : B), i))
        Valid c D' ∧ score M D' = score M A ∧ D'.card = A.card ∧
        ({v, w} : B) ∈ remaining M D' ∧ ac D' v = 1 ∧ ac D' w = 1 ∧
        used c D' v = Pa ∧ used c D' w = Pb ∧ used c D' u = insert i Pb ∧
        (∀ z, z ≠ u → z ≠ w → ac D' z = ac D z) ∧
        (∀ z, z ≠ u → z ≠ w → used c D' z = used c D z) := by
    have hmD (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hDs.symm ▸ hm E hE
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai D v).card by change 0 < ac D v; omega)
    obtain ⟨hpD, hvp⟩ := mem_filter.mp hp
    obtain ⟨w, hwv, hpe⟩ := ends (pair2 (hD.1 p hpD).1) hvp
    have hvwD : (({v, w} : B), p.2) ∈ D := by simpa [← hpe] using hpD
    have hiPa : p.2 ∈ Pa := hPa ▸ mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
    have hiPb : p.2 ∉ Pb := disjoint_left.mp hdisj hiPa
    have hwu : w ≠ u := by
      intro h; subst h
      exact (mem_sdiff.mp huvE).2 (mem_image.mpr ⟨_, hvwD, pair_comm _ _⟩)
    have hPbw : Pb ⊆ used c D w := by
      intro j hj
      by_contra hjn
      have hjv : j ∉ used c D v := hPa.symm ▸ disjoint_right.mp hdisj hj
      exact recolor_tight_and_add hD hmD hu7 hv7 hau hav hvwD (hPb.symm ▸ hiPb) hjv hjn
        (mem_sdiff.mp huvE).1 (mem_sdiff.mp huvE).2
    have hiw : p.2 ∈ used c D w := mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
    have hsubw : insert p.2 Pb ⊆ used c D w := insert_subset_iff.mpr ⟨hiw, hPbw⟩
    have h4w : 4 ≤ (used c D w).card := by
      have h := card_le_card hsubw; rw [card_insert_of_notMem hiPb, hPbc] at h; exact h
    set D' := insert (({u, v} : B), p.2) (D.erase (({v, w} : B), p.2))
    have hD' : Valid c D' := swap_valid hD hvwD (hPb.symm ▸ hiPb)
      (mem_sdiff.mp huvE).1 (mem_sdiff.mp huvE).2
    have huv : u ≠ v := mem_pair_ne (mem_sdiff.mp huvE).1
    obtain ⟨hD'c, hD'u, hD'w, hD'r⟩ :=
      swap_counts huv hwu.symm hwv.symm hvwD (mem_sdiff.mp huvE).2
    change D'.card = D.card at hD'c
    change ac D' u = ac D u + 1 at hD'u
    change ac D' w + 1 = ac D w at hD'w
    change ∀ z, z ≠ u → z ≠ w → ac D' z = ac D z at hD'r
    have hsc := score_swap (M := M) hwu.symm hD'r
    have hle := hmD D' hD'
    have hdw7 : pd M w = 7 ∧ ac D w ≤ 2 ∧ score M D' = score M D := by
      unfold weight at hsc
      rw [if_pos hu7, if_pos hu7, hau, hD'u, hau] at hsc
      simp only [value, Nat.reduceEqDiff, if_false, if_true, Nat.reduceAdd] at hsc
      by_cases hw7 : pd M w = 7
      · rw [if_pos hw7, if_pos hw7] at hsc
        have hdw_ge2 : 2 ≤ ac D w := by
          have huc := used_card hc hD (x := w)
          have hbw := d_bound hM w
          omega
        split_ifs at hsc <;> omega
      · simp [hw7] at hsc; omega
    have htdw2 : td M w = 2 ∧ ac D w = 2 := by
      rw [used_card hc hD] at h4w
      have hbw := d_bound hM w; omega
    have husedw : used c D w = insert p.2 Pb :=
      (eq_of_subset_of_card_le hsubw (by rw [card_insert_of_notMem hiPb, hPbc, used_card hc hD, htdw2.1, htdw2.2])).symm
    have hrem_vw : ({v, w} : B) ∈ remaining M D' := by
      refine mem_sdiff.mpr ⟨(hD.1 _ hvwD).1, fun h => ?_⟩
      obtain ⟨q, hq, hqe⟩ := mem_image.mp h
      rcases mem_insert.mp hq with rfl | hq
      · change ({u, v} : B) = {v, w} at hqe
        have hwm : w ∈ ({u, v} : B) := hqe ▸ (by simp : w ∈ ({v, w} : B))
        exact (show w = u ∨ w = v by simpa using hwm).elim hwu hwv
      · exact fresh_erase hD hvwD (mem_image.mpr ⟨q, hq, hqe⟩)
    -- Compute used c D' at v, w, u, and z ∉ {u, w}:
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
      exact eq_of_subset_of_card_le hsub
        (by rw [used_card hc hD', htdw2.1, hPbc]; change ac D' w + 1 = ac D w at hD'w; omega)
    exact ⟨w, p.2, hvwD, hiPa, hiPb, hwu, hwv, hdw7.1, htdw2.1, htdw2.2, husedw,
      hD', hdw7.2.2.trans hDs, hD'c.trans hDc, hrem_vw,
      (hD'r v huv.symm hwv.symm).trans hav,
      by change ac D' w = 1; have := htdw2.2; omega,
      hused_v', hused_w', hused_u', hD'r, hused_other⟩
  -- Apply step 0 → 1 to get (z1, i1, D1)!
  obtain ⟨z1, i1, _, hi1P0, hi1P1, hz1y0, hz1x0, hz1_7, htz1_2, _, _,
    hD1, hD1s, hD1c, hrem1, hax1', haz1', hux1, huz1, huy1, _, _⟩ :=
    hstep_tight hA rfl rfl (pair_comm x0 y0 ▸ he0) hy7 hx7 hay1 hax1 P0 P1 rfl rfl hdisj0 hP01u hP1c
  -- Prove by induction on k that for every k : ℕ we have a valid chain of size k + 3!
  let Inv (k : ℕ) : Prop :=
    ∃ (D : Assign) (u v : V) (S : B),
      Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
      ({u, v} : B) ∈ remaining M D ∧
      S.card = k + 3 ∧ y0 ∈ S ∧ x0 ∈ S ∧ u ∈ S ∧ v ∈ S ∧ v ≠ y0 ∧ v ≠ x0 ∧
      pd M u = 7 ∧ pd M v = 7 ∧ ac D u = 1 ∧ ac D v = 1 ∧
      (({y0, x0} : B), i1) ∈ D ∧ used c D y0 = insert i1 P1 ∧
      (k % 2 = 0 → used c D u = P0 ∧ used c D v = P1) ∧
      (k % 2 = 1 → used c D u = P1 ∧ used c D v = P0) ∧
      (∀ s ∈ S, s ≠ y0 → s ≠ v → ∀ p ∈ D, s ∈ p.1 → p.1 ⊆ S.erase v)
  have hbase : Inv 0 := by
    refine ⟨_, x0, z1, {y0, x0, z1}, hD1, hD1s, hD1c, hrem1, ?_, by simp, by simp, by simp, by simp,
      hz1y0, hz1x0, hx7, hz1_7, hax1', haz1', mem_insert_self _ _, huy1,
      fun _ => ⟨hux1, huz1⟩, fun h => by omega, ?_⟩
    · rw [card_insert_of_notMem (by simp [hxy0.symm, hz1y0.symm]), card_pair hz1x0.symm]
    · intro s hs hsy hsv p hpD hsp
      have hsx : s = x0 := by
        rcases (show s = y0 ∨ s = x0 ∨ s = z1 by simpa using hs) with rfl | rfl | rfl
        · exact (hsy rfl).elim
        · rfl
        · exact (hsv rfl).elim
      subst s
      have hpeq : p = (({y0, x0} : B), i1) :=
        single_eq hax1' hpD (mem_insert_self _ _) hsp (by simp)
      rw [hpeq]
      intro t ht
      rcases (show t = y0 ∨ t = x0 by simpa using ht) with rfl | rfl
      · exact mem_erase.mpr ⟨hz1y0.symm, by simp⟩
      · exact mem_erase.mpr ⟨hz1x0.symm, by simp⟩
  have hnext : ∀ k, Inv k → Inv (k + 1) := by
    intro k ⟨D, u, v, S, hD, hDs, hDc, huvE, hSc, hyS, hxS, huS, hvS, hvy, hvx,
      hu7, hv7, hau, hav, hyxD, huy, heven, hodd, hI1⟩
    -- Determine Pa = used c D v and Pb = used c D u based on parity of k:
    let Pa := if k % 2 = 0 then P1 else P0
    let Pb := if k % 2 = 0 then P0 else P1
    have hPa : used c D v = Pa := by
      dsimp only [Pa]; split_ifs with hk
      · exact (heven hk).2
      · exact (hodd (by omega)).2
    have hPb : used c D u = Pb := by
      dsimp only [Pb]; split_ifs with hk
      · exact (heven hk).1
      · exact (hodd (by omega)).1
    have hdisj : Disjoint Pa Pb := by
      dsimp only [Pa, Pb]; split_ifs
      · exact hdisj0.symm
      · exact hdisj0
    have huni : Pa ∪ Pb = univ := by
      dsimp only [Pa, Pb]; split_ifs
      · rw [union_comm]; exact hP01u
      · exact hP01u
    have hPbc : Pb.card = 3 := by dsimp only [Pb]; split_ifs <;> assumption
    obtain ⟨w, i, hvwD, hiPa, hiPb, hwu, hwv, hw7, _, _, husedw,
      hD', hD's, hD'c, hrem', hav', haw', huv', huw', _, _, hused_oth⟩ :=
      hstep_tight hD hDs hDc huvE hu7 hv7 hau hav Pa Pb hPa hPb hdisj huni hPbc
    -- Show w ∉ S!
    have hwS : w ∉ S := by
      intro hmem
      by_cases hwy : w = y0
      · subst w
        -- Check parity of k!
        by_cases hk : k % 2 = 0
        · -- Pa = P1, Pb = P0! So P0 ⊆ used c D y0 = insert i1 P1, impossible since |P0| = 3 and P0 ∩ P1 = ∅!
          have hsub : P0 ⊆ insert i1 P1 := by
            rw [← huy, husedw]; simp only [Pb, if_pos hk]; exact subset_insert _ _
          have hsub' : P0 ⊆ {i1} := fun j hj => by
            rcases mem_insert.mp (hsub hj) with rfl | hj1
            · exact mem_singleton_self _
            · exact (disjoint_left.mp hdisj0 hj hj1).elim
          have hc' := card_le_card hsub'; rw [hP0c, card_singleton] at hc'; omega
        · -- Pa = P0, Pb = P1! So i ∈ P0 and i ∈ used c D y0 = insert i1 P1 ⇒ i = i1!
          have hiP0 : i ∈ P0 := by simpa only [Pa, if_neg hk] using hiPa
          have hi_in : i ∈ insert i1 P1 := huy ▸ mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
          have hii1 : i = i1 := (mem_insert.mp hi_in).resolve_right (disjoint_left.mp hdisj0 hiP0)
          subst i
          -- Now both ({v, y0}, i1) and ({y0, x0}, i1) are in D and share y0, so {v, y0} = {y0, x0} ⇒ v = x0!
          have heqD : (({v, y0} : B), i1) = (({y0, x0} : B), i1) := by
            by_contra hne
            exact disjoint_left.mp ((hD.2 _ hvwD _ hyxD hne).2 rfl) (by simp : y0 ∈ ({v, y0} : B)) (by simp)
          have hfeq : ({v, y0} : B) = {y0, x0} := congrArg Prod.fst heqD
          have hvm : v ∈ ({y0, x0} : B) := hfeq ▸ (by simp : v ∈ ({v, y0} : B))
          exact (show v = y0 ∨ v = x0 by simpa using hvm).elim hvy hvx
      · -- w ∈ S, w ≠ y0, w ≠ v: contradicts hI1!
        have hsub := hI1 w hmem hwy hwv _ hvwD (by simp)
        exact (mem_erase.mp (hsub (by simp : v ∈ ({v, w} : B)))).1 rfl
    have hwy0 : w ≠ y0 := fun h => hwS (h ▸ hyS)
    have hwx0 : w ≠ x0 := fun h => hwS (h ▸ hxS)
    -- Show ({y0, x0}, i1) ∈ D' and used c D' y0 = insert i1 P1!
    have hyxD' : (({y0, x0} : B), i1) ∈ insert (({u, v} : B), i) (D.erase (({v, w} : B), i)) := by
      apply mem_insert_of_mem; refine mem_erase.mpr ⟨fun eq => ?_, hyxD⟩
      have hfeq : ({y0, x0} : B) = {v, w} := congrArg Prod.fst eq
      have hvm : v ∈ ({y0, x0} : B) := hfeq.symm ▸ (by simp : v ∈ ({v, w} : B))
      exact (show v = y0 ∨ v = x0 by simpa using hvm).elim hvy hvx
    have huy' : used c (insert (({u, v} : B), i) (D.erase (({v, w} : B), i))) y0 = insert i1 P1 := by
      by_cases huy0 : u = y0
      · -- u = y0 is impossible for k ≥ 0? Wait: what if u = y0? Wait: at k=0, u=x0 ≠ y0; for k≥1, u = z_k ≠ y0!
        -- Actually check: u has ac D u = 1, whereas y0 has used c D y0 = insert i1 P1 (size 4), so |used c D u| = 3 ≠ 4!
        exfalso
        have h3 : (used c D y0).card = 3 := by rw [← huy0, hPb, hPbc]
        rw [huy, card_insert_of_notMem hi1P1, hP1c] at h3; omega
      · exact (hused_oth y0 (Ne.symm huy0) hwy0.symm).trans huy
    refine ⟨_, v, w, insert w S, hD', hD's, hD'c, hrem',
      by rw [card_insert_of_notMem hwS, hSc],
      mem_insert_of_mem hyS, mem_insert_of_mem hxS, mem_insert_of_mem hvS, mem_insert_self _ _,
      hwy0, hwx0, hv7, hw7, hav', haw', hyxD', huy', ?_, ?_, ?_⟩
    · intro hk1
      have hk : ¬ (k % 2 = 0) := by omega
      exact ⟨by simpa only [Pa, if_neg hk] using huv', by simpa only [Pb, if_neg hk] using huw'⟩
    · intro hk1
      have hk : k % 2 = 0 := by omega
      exact ⟨by simpa only [Pa, if_pos hk] using huv', by simpa only [Pb, if_pos hk] using huw'⟩
    · intro s hs hsy hsw p hpD' hsp
      have hsS : s ∈ S := (mem_insert.mp hs).resolve_left hsw
      rcases mem_insert.mp hpD' with rfl | hpD
      · intro t ht
        have htS : t ∈ S := by
          rcases (show t = u ∨ t = v by simpa using ht) with rfl | rfl <;> assumption
        exact mem_erase.mpr ⟨fun h => hwS (h ▸ htS), mem_insert_of_mem htS⟩
      · have hpD' := mem_of_mem_erase hpD
        by_cases hsv : s = v
        · subst s
          have hpeq := single_eq hav hpD' hvwD hsp (by simp)
          exact ((mem_erase.mp hpD).1 hpeq).elim
        · have hsub := hI1 s hsS hsy hsv p hpD' hsp
          intro t ht
          have htS : t ∈ S := mem_of_mem_erase (hsub ht)
          exact mem_erase.mpr ⟨fun h => hwS (h ▸ htS), mem_insert_of_mem htS⟩
  have h10 : Inv 10 :=
    hnext 9 (hnext 8 (hnext 7 (hnext 6 (hnext 5 (hnext 4 (hnext 3 (hnext 2 (hnext 1 (hnext 0 hbase)))))))))
  obtain ⟨_, _, _, S, _, _, _, _, hSc, _⟩ := h10
  have hle : S.card ≤ 12 := (card_le_univ S).trans (by simp)
  omega

/-- Complete six-color absorption: any proper 6-coloring of `large M` closes the degree-seven leaf. -/
theorem of_six_colors {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 7) {c : Paint M 6} (hc : Proper c) :
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  classical
  have heq (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  have hd' (v : V) : pd M v ≤ 7 := heq v ▸ hd v
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hfull (x y : V) (he : ({x, y} : B) ∈ remaining M A) :
      used c A x ∪ used c A y = univ := no_add hA hm hcard (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  have hall (v : V) (hv : pd M v = 7) : 0 < ac A v := all_sevens_hit hL hM hc hA hm hcard hv
  refine finish_absorption hM hd' hc hA hfull hall ?_
  intro W _ hlt hn
  obtain ⟨v, hv⟩ := hn
  refine ⟨v, hv, ?_⟩
  have hemp : ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heR, hve, heW⟩ := mem_filter.mp he
    obtain ⟨w, _, rfl⟩ := ends (pair2 (mem_sdiff.mp heR).1) hve
    exact no_tight_six_edge hM hd' hc hA hm hcard hall heR (hlt v hv) (hlt w (heW (by simp)))
  simp [hemp]

end E19QuadSevenAbsorption

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro L M hL hM hd _ h6
  obtain ⟨c, hc⟩ := h6
  exact E19QuadSevenAbsorption.of_six_colors hL hM hd hc
