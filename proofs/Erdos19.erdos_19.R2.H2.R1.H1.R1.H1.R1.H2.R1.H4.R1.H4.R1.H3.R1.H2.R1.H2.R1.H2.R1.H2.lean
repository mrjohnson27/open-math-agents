import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

namespace E19SevenPairedAbsorption

open Finset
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

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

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

private lemma mem_tc {M : S} {c : Paint M 7} {x : V} {i : I} :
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

private lemma used_card {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c)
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

private lemma valid_sub {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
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

private lemma used_sub {M : S} {c : Paint M 7} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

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

private lemma Ldegree {L M : S} (hC : Core L M) (x : V) : pd L x + 2 * td M x = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L (Core.size hC) (Core.linear hC) (Core.cover hC) x
  have ht : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ x ∈ b), (a.card - 1) =
      2 * td M x := by
    change _ = 2 * ((Triples M).filter fun b => x ∈ b).card
    have hTm : Triples M = Triples L := Core.triples hC
    rw [hTm, show (Triples L).filter (fun b => x ∈ b) =
      L.filter (fun b => 3 ≤ b.card ∧ x ∈ b) by ext b; simp [Triples, and_assoc]]
    rw [← mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    have := (mem_filter.mp ha).2.1
    have := (Core.maxSize hC) a (mem_filter.mp ha).1
    omega
  rw [ht] at h
  change ((Pairs L).filter fun b => x ∈ b).card + 2 * td M x = 11
  simpa only [Pairs, filter_filter, and_assoc] using h

private lemma d_bound {L M : S} (hC : Core L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have hh := Ldegree hC x
  have hd : pd M x ≤ pd L x := card_le_card
    (filter_subset_filter _ (filter_subset_filter _ (Core.subset hC)))
  omega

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

private lemma swap_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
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


private def remaining (M : S) (A : Assign) := Pairs M \ A.image Prod.fst

private lemma residual_split {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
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


private abbrev rd (M : S) (A : Assign) (x : V) := PairDegree (remaining M A) x

private def weight (M : S) (A : Assign) (x : V) := 49 - rd M A x ^ 2
private def score (M : S) (A : Assign) := ∑ x : V, weight M A x

private lemma best {M : S} (c : Paint M 7) :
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

private lemma no_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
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
    have h₁ := residual_split hA z
    have h₂ := residual_split hv z
    have h₃ := insert_card_inc hp z
    have hle : rd M (insert p A) z ≤ rd M A z := by
      change rd M A z + ac A z = pd M z at h₁
      change rd M (insert p A) z + ac (insert p A) z = pd M z at h₂
      omega
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left hle 2) _
  have hn := hcard _ hv (le_antisymm (hmax _ hv) hle)
  rw [card_insert_of_notMem hp] at hn
  omega

private lemma no_add_gt {M : S} {c : Paint M 7} {A : Assign}
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    7 ≤ (used c A x).card + (used c A y).card := by
  have := card_union_le (used c A x) (used c A y)
  rw [hfull x y he hf, card_univ, Fintype.card_fin] at this
  exact this


private lemma score_swap {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hs : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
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
private lemma color_count {L M : S} {A : Assign} {c : Paint M 7} (hC : Core L M)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (Y : B) (hY : Y.card ≤ 7) (F : Finset I)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    Y.card * F.card ≤ 2 * F.card + Y.card.choose 2 +
      ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : Y.card ≤
      2 + (∑ a ∈ T.filter (fun a => c a = i), f a) +
        ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hbound :=
      (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    have ht : ∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card ≤
        2 + ∑ a ∈ T.filter (fun a => c a = i), f a := by
      calc
        _ ≤ ∑ a ∈ T.filter (fun a => c a = i), (1 + f a) := by
          apply sum_le_sum
          intro a ha
          have h := card_le_card (inter_subset_right : a.1 ∩ Y ⊆ Y)
          have h := h.trans hY
          unfold f
          interval_cases (a.1 ∩ Y).card <;> decide
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          exact Nat.add_le_add_right (hpaired i) _
    change Y.card ≤ (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 = i), w p at hbound
    omega
  have sum := sum_le_sum hc
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, sum_group_colors, sum_group_colors] at sum
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    (Core.linear hC) a ((Core.subset hC) (mem_filter.mp ha).1) b ((Core.subset hC) (mem_filter.mp hb).1) hn
  have hmass := E19H4R1Analytic.sum_choose_two_inter_le hlin Y
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ Y.card.choose 2 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change F.card * Y.card ≤ F.card * 2 + _ + _ at sum
  rw [Nat.mul_comm F.card Y.card, Nat.mul_comm F.card 2] at sum
  exact sum.trans (by dsimp [w]; omega)

private lemma sum_inter_incidences {α : Type*} (P : Finset α) (Y : B) (f : α → B) :
    ∑ p ∈ P, (f p ∩ Y).card = ∑ y ∈ Y, (P.filter fun p => y ∈ f p).card := by
  simp only [card_filter]
  have heq (p : α) : (f p ∩ Y).card = ∑ y ∈ Y, if y ∈ f p then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y; simp [and_comm]
  simp only [heq, sum_comm (s := P) (t := Y)]

private lemma cross_count {E : S} (Y Z : B) :
    ∑ z ∈ Z, ((nb E z) ∩ Y).card =
      ∑ y ∈ Y, ((nb E y) ∩ Z).card := by
  rw [sum_inter_incidences]
  apply sum_congr rfl
  intro y _
  congr 1
  ext z
  simp [mem_nb, pair_comm y z, and_comm]

/-- An uncovered degree-five point would force five distinct singly covered points outside its neighborhood. Their cross pairs exceed the local degree budget. -/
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

private lemma load_bound {L M : S} (_hC : Core L M) (hload : ∀ x, pd M x + td M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A) (x : V) :
    (used c A x).card + rd M A x ≤ 8 := by
  rw [used_card hc hA]
  have h₁ := residual_split hA x
  have h₃ := hload x
  change rd M A x + ac A x = pd M x at h₁
  omega

private lemma edge_bound {L M : S} (hC : Core L M) (hload : ∀ x, pd M x + td M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A) : rd M A x + rd M A y ≤ 9 := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp he
  have := no_add_gt hfull hp hf
  have := load_bound hC hload hc hA x
  have := load_bound hC hload hc hA y
  omega

private lemma swap_residual {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hx : ac D x = ac A x + 1) (hz : ac D z + 1 = ac A z)
    (hr : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) :
    rd M D x + 1 = rd M A x ∧ rd M D z = rd M A z + 1 ∧
      ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w := by
  have hs (w : V) (hw : Valid c D) : rd M D w + ac D w = rd M A w + ac A w :=
    (residual_split hw w).trans (residual_split hA w).symm
  refine ⟨?_,?_,?_⟩
  · have := hs x hD
    omega
  · have := hs z hD
    omega
  · intro w hwx hwz
    have := hr w hwx hwz
    have := hs w hD
    omega

private lemma score_transfer {M : S} {c : Paint M 7} {A D : Assign}
    (h7 : ∀ w, pd M w ≤ 7) (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hxz : x ≠ z) (hx : rd M D x + 1 = rd M A x)
    (hz : rd M D z = rd M A z + 1)
    (hr : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    (score M D ≤ score M A → rd M A x ≤ rd M A z + 1) ∧
      (rd M A x = rd M A z + 1 → score M D = score M A) := by
  have hcap (G : Assign) (hG : Valid c G) (w : V) : rd M G w ^ 2 ≤ 49 := by
    have h : rd M G w + ac G w = pd M w := residual_split hG w
    exact Nat.pow_le_pow_left (show rd M G w ≤ 7 by have := h7 w; omega) _
  have h := score_swap (M := M) hxz hr
  simp only [weight] at h
  have h₁ := hcap A hA x
  have h₂ := hcap A hA z
  have h₃ := hcap D hD x
  have h₄ := hcap D hD z
  have ha : rd M A x ^ 2 = rd M D x ^ 2 + 2 * rd M D x + 1 := by rw [← hx]; ring
  have hb : rd M D z ^ 2 = rd M A z ^ 2 + 2 * rd M A z + 1 := by rw [hz]; ring
  exact ⟨by omega, by omega⟩

set_option maxHeartbeats 1600000 in
private lemma degree_five_bound {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    (hload : ∀ x, pd M x + td M x ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYlo : 6 ≤ Y.card := by omega
  have hYhi : Y.card ≤ 7 := by
    have h : rd M A x + ac A x = pd M x := residual_split hA x
    have := h7 x
    omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hloadx := load_bound hC hload hc hA x
    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [heq]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro h
      exact hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp [h],rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDcard,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine ⟨hxz.symm, ?_, hdeg, fun heq => ⟨D, hD, ht.2 heq, hDcard, hzD, hrD, ?_⟩⟩
    · intro hz
      have := edge_bound hC hload hc hA (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz)
      omega
    · intro w hw
      obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨hwM, ?_⟩
      intro hwD
      obtain ⟨p,hpD,hpeq⟩ := mem_image.mp hwD
      rcases mem_insert.mp hpD with rfl | hrem
      · change ({x,y} : B) = {z,w} at hpeq
        have : z ∈ ({x,y} : B) := hpeq.symm ▸ (by simp : z ∈ ({z,w} : B))
        exact (show z = x ∨ z = y by simpa using this).elim hxz.symm hyz.symm
      · exact hwF (mem_image.mpr ⟨p,mem_of_mem_erase hrem,hpeq⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧ p.1 = {y,z} ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hye,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,_,he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    obtain ⟨hzx,hzY,hdeg,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y,hyY,z,hzY,hzx,he,hdeg⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,_,_,he,_⟩ := hends p hp
    have hz' := (mem_sdiff.mp hzp).1
    rw [he] at hz'
    have hzw := (show z = y ∨ z = w by simpa using hz').resolve_left
      (fun h => (mem_sdiff.mp hzp).2 (h ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← he] using ha)
  have hr (p : Entry) (hp : p ∈ P) :
      (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p hp
    have h₁ : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have h₂ : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [h₁,h₂]
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl (fun p hp => (hr p hp).1)]; simp
  have hP : 5 ≤ P.card := by
    have hcnt := color_count hC hpaired Y hYhi F hcover
    rw [hsumP] at hcnt
    rcases (show Y.card = 6 ∨ Y.card = 7 by omega) with he | he
    · rw [he, show Nat.choose 6 2 = 15 by decide] at hcnt
      omega
    · rw [he, show Nat.choose 7 2 = 21 by decide] at hcnt
      have hloadx := load_bound hC hload hc hA x
      have heF : F.card = 7 - (used c A x).card := by
        simp [F, card_sdiff_of_subset (subset_univ _)]
      omega
  have hPcap : P.card ≤ 2 * Z.card := by
    have hsum : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
      rw [← sum_inter_incidences P Z Prod.fst]
      rw [show (∑ p ∈ P, (p.1 ∩ Z).card) = ∑ _p ∈ P, 1 from ?_]
      · simp
      apply sum_congr rfl
      intro p hp
      have heq : p.1 ∩ Z = p.1 \ Y := by
        ext z
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩
        · intro h
          exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p,hp,h⟩⟩
      rw [heq]
      exact (hr p hp).2
    rw [hsum, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hres : rd M A z + ac A z = pd M z := residual_split hA z
    have hdeg := (hZinfo z hz).2.2.1
    have := h7 z
    omega
  have hZlo : 3 ≤ Z.card := by omega
  have hZno (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z,w} : B) ∉ remaining M A := by
    intro he
    have hn := mem_pair_ne (mem_sdiff.mp he).1
    have hzo := hZinfo z hz
    have hwo := hZinfo w hw
    by_cases hzd : rd M A x = rd M A z + 1
    · obtain ⟨D,hD,hscore,hDc,hDz,hrest,hkeep⟩ := hzo.2.2.2 hzd
      have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hscore.symm ▸ hm E hE
      have hc' (E : Assign) (hE : Valid c E) (hs : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hs.trans hscore)
      have hb := edge_bound hC hload hc hD (fun _ _ => no_add hD hm' hc') (hkeep w he)
      have hwD := hrest w hwo.1 hn.symm
      have := hwo.2.2.1
      omega
    · have hb := edge_bound hC hload hc hA (fun _ _ => no_add hA hm hcard) he
      have := hzo.2.2.1
      have := hwo.2.2.1
      omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY
    (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hO : O.card ≤ 2 := by
    have hsize : (insert x (Y ∪ Z)).card + O.card = 12 := by
      dsimp [O]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h := card_le_univ (insert x (Y ∪ Z))
      rw [Fintype.card_fin] at h
      omega
    rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ] at hsize
    omega
  have hrYZ : 3 * Z.card ≤ ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hwYZ
      · have he := mem_nb.mp hwR
        rw [pair_comm] at he
        exact (hZinfo z hz).2.1 (mem_nb.mpr he)
      · exact (mem_union.mp hwYZ).elim hwY (fun hwZ => hZno z w hz hwZ (mem_nb.mp hwR))
    have h₁ := (card_le_card hsub).trans hO
    have h₂ := card_sdiff_add_card_inter R Y
    have h₃ := (hZinfo z hz).2.2.1
    change 3 ≤ (R ∩ Y).card
    omega
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image
      (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1
      rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard : P.card ≤ G.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard.trans ?_
    refine card_biUnion_le.trans (sum_le_sum (fun y _ => ?_))
    refine card_image_le.trans (le_of_eq ?_)
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    have heq (y : V) : ((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card +
        ((nb (remaining M A) y) ∩ Z).card = ((nb (Pairs M) y) ∩ Z).card :=
      Nat.sub_add_cancel (hle y)
    calc
      _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
          (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => heq y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]
      exact (mem_sdiff.mp (mem_nb.mp hy)).1
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum,
    smul_eq_mul, smul_eq_mul] at hbb
  omega

/-- A paired seven-color palette yields a seed when the pair degree is at most seven
and the combined pair and triple degree is at most eight. -/
theorem certificate_of_paired_seven_small_load {L M : S} (hC : Core L M)
    (h7 : ∀ x, pd M x ≤ 7) (hload : ∀ x, pd M x + td M x ≤ 8)
    (c : Paint M 7) (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) :
    ∃ N : Fin 7 → S, Seed M c N := by
  obtain ⟨A,hA,hm,hcard⟩ := best c
  refine ⟨classes A,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he
    exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf)
      (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he
    exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr
    intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj)
      (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]
    exact degree_five_bound hC h7 hload hc hpaired hA hm hcard x
  · intro W hW hn
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,hx,?_⟩
    change W ⊆ (univ.filter fun v => PairDegree (Pairs M \
      (univ : Finset I).biUnion (classes A)) v = 5) at hW
    change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
      7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
    rw [absorbed_eq] at hW ⊢
    have hem : ((remaining M A).filter (fun e =>
        7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5)))).filter
        (fun e => x ∈ e ∧ e ⊆ W) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨⟨heR,heload⟩,_,heW⟩ := (mem_filter.mp he).imp mem_filter.mp id
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp heR).1)
      have hu : rd M A u = 5 := (mem_filter.mp (hW (heW (by simp)))).2
      have hv : rd M A v = 5 := (mem_filter.mp (hW (heW (by simp)))).2
      have hsu : rd M A u + ac A u = pd M u := residual_split hA u
      have hsv : rd M A v + ac A v = pd M v := residual_split hA v
      have hbu := load_bound hC hload hc hA u
      have hbv := load_bound hC hload hc hA v
      rw [used_card hc hA, hu] at hbu
      rw [used_card hc hA, hv] at hbv
      rw [sum_insert (by simp [huv]),sum_singleton] at heload
      omega
    dsimp only [remaining] at hem
    rw [hem,card_empty]
    decide

private lemma load_bound_nine {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A) (x : V) :
    (used c A x).card + rd M A x ≤ 9 := by
  rw [used_card hc hA]
  have h₁ := residual_split hA x
  have h₂ := d_bound hC x
  have h₃ := h7 x
  change rd M A x + ac A x = pd M x at h₁
  omega

private lemma edge_bound_nine {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A) : rd M A x + rd M A y ≤ 11 := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp he
  have := no_add_gt hfull hp hf
  have := load_bound_nine hC h7 hc hA x
  have := load_bound_nine hC h7 hc hA y
  omega

set_option maxHeartbeats 1600000 in
private lemma degree_six_bound {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 6 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYlo : 7 ≤ Y.card := by omega
  have hYhi : Y.card ≤ 7 := by
    have h : rd M A x + ac A x = pd M x := residual_split hA x
    have := h7 x
    omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hloadx := load_bound_nine hC h7 hc hA x
    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [heq]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro h
      exact hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp [h],rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDcard,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine ⟨hxz.symm, ?_, hdeg, fun heq => ⟨D, hD, ht.2 heq, hDcard, hzD, hrD, ?_⟩⟩
    · intro hz
      have := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz)
      omega
    · intro w hw
      obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨hwM, ?_⟩
      intro hwD
      obtain ⟨p,hpD,hpeq⟩ := mem_image.mp hwD
      rcases mem_insert.mp hpD with rfl | hrem
      · change ({x,y} : B) = {z,w} at hpeq
        have : z ∈ ({x,y} : B) := hpeq.symm ▸ (by simp : z ∈ ({z,w} : B))
        exact (show z = x ∨ z = y by simpa using this).elim hxz.symm hyz.symm
      · exact hwF (mem_image.mpr ⟨p,mem_of_mem_erase hrem,hpeq⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧ p.1 = {y,z} ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hye,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,_,he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    obtain ⟨hzx,hzY,hdeg,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y,hyY,z,hzY,hzx,he,hdeg⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,_,_,he,_⟩ := hends p hp
    have hz' := (mem_sdiff.mp hzp).1
    rw [he] at hz'
    have hzw := (show z = y ∨ z = w by simpa using hz').resolve_left
      (fun h => (mem_sdiff.mp hzp).2 (h ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← he] using ha)
  have hr (p : Entry) (hp : p ∈ P) :
      (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p hp
    have h₁ : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have h₂ : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [h₁,h₂]
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl (fun p hp => (hr p hp).1)]; simp
  have hP : 4 ≤ P.card := by
    have hcnt := color_count hC hpaired Y hYhi F hcover
    rw [hsumP, show Y.card = 7 by omega, show Nat.choose 7 2 = 21 by decide] at hcnt
    omega
  have hPcap : P.card ≤ Z.card := by
    have hsum : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
      rw [← sum_inter_incidences P Z Prod.fst]
      rw [show (∑ p ∈ P, (p.1 ∩ Z).card) = ∑ _p ∈ P, 1 from ?_]
      · simp
      apply sum_congr rfl
      intro p hp
      have heq : p.1 ∩ Z = p.1 \ Y := by
        ext z
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩
        · intro h
          exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p,hp,h⟩⟩
      rw [heq]
      exact (hr p hp).2
    rw [hsum, show Z.card = ∑ _z ∈ Z, 1 by simp]
    apply sum_le_sum
    intro z hz
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hres : rd M A z + ac A z = pd M z := residual_split hA z
    have hdeg := (hZinfo z hz).2.2.1
    have := h7 z
    omega
  have hZlo : 4 ≤ Z.card := by omega
  have hZno (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z,w} : B) ∉ remaining M A := by
    intro he
    have hb := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) he
    have hz' := (hZinfo z hz).2.2.1
    have hw' := (hZinfo w hw).2.2.1
    omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY
    (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hO : O.card ≤ 0 := by
    have hsize : (insert x (Y ∪ Z)).card + O.card = 12 := by
      dsimp [O]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h := card_le_univ (insert x (Y ∪ Z))
      rw [Fintype.card_fin] at h
      omega
    rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ] at hsize
    omega
  have hrYZ : 6 * Z.card ≤ ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hwYZ
      · have he := mem_nb.mp hwR
        rw [pair_comm] at he
        exact (hZinfo z hz).2.1 (mem_nb.mpr he)
      · exact (mem_union.mp hwYZ).elim hwY (fun hwZ => hZno z w hz hwZ (mem_nb.mp hwR))
    have h₁ := (card_le_card hsub).trans hO
    have h₂ := card_sdiff_add_card_inter R Y
    have h₃ := (hZinfo z hz).2.2.1
    change 6 ≤ (R ∩ Y).card
    omega
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image
      (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1
      rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard : P.card ≤ G.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard.trans ?_
    refine card_biUnion_le.trans (sum_le_sum (fun y _ => ?_))
    refine card_image_le.trans (le_of_eq ?_)
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    have heq (y : V) : ((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card +
        ((nb (remaining M A) y) ∩ Z).card = ((nb (Pairs M) y) ∩ Z).card :=
      Nat.sub_add_cancel (hle y)
    calc
      _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
          (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => heq y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]
      exact (mem_sdiff.mp (mem_nb.mp hy)).1
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum,
    smul_eq_mul, smul_eq_mul] at hbb
  omega

private lemma color_count_sharp {L M : S} {A : Assign} {c : Paint M 7} (hC : Core L M)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (Y : B) (F : Finset I)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    2 * (Y.card * F.card) ≤ 6 * F.card + Y.card.choose 2 +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : 2 * Y.card ≤
      6 + (∑ a ∈ T.filter (fun a => c a = i), f a) +
        2 * ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hbound :=
      (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    have ht : 2 * (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) ≤
        6 + ∑ a ∈ T.filter (fun a => c a = i), f a := by
      rw [mul_sum]
      calc
        _ ≤ ∑ a ∈ T.filter (fun a => c a = i), (3 + f a) := by
          apply sum_le_sum
          intro a _
          have ha := Core.maxSize hC a.1 (Core.subset hC (mem_filter.mp a.2).1)
          have h := (card_le_card (inter_subset_left : a.1 ∩ Y ⊆ a.1)).trans ha
          unfold f
          interval_cases (a.1 ∩ Y).card <;> decide
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          have hb := hpaired i
          change (T.filter fun a => c a = i).card ≤ 2 at hb
          omega
    change Y.card ≤ (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 = i), w p at hbound
    omega
  have sum := sum_le_sum hc
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, ← mul_sum, sum_group_colors, sum_group_colors] at sum
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    (Core.linear hC) a ((Core.subset hC) (mem_filter.mp ha).1) b ((Core.subset hC) (mem_filter.mp hb).1) hn
  have hmass := E19H4R1Analytic.sum_choose_two_inter_le hlin Y
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ Y.card.choose 2 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change 2 * (F.card * Y.card) ≤ F.card * 6 + _ + _ at sum
  rw [Nat.mul_comm F.card Y.card, Nat.mul_comm F.card 6] at sum
  exact sum.trans (by dsimp [w]; omega)


set_option maxHeartbeats 1600000 in
private lemma degree_five_at_low_load {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) (hxload : pd M x + td M x ≤ 8) : rd M A x ≤ 5 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYlo : 6 ≤ Y.card := by omega
  have hYhi : Y.card ≤ 7 := by
    have h : rd M A x + ac A x = pd M x := residual_split hA x
    have := h7 x
    omega
  have hYeq : Y.card = 6 := by
    have := degree_six_bound hC h7 hc hpaired hA hm hcard x
    omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hs : rd M A x + ac A x = pd M x := residual_split hA x
    have hloadx := hxload

    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)], used_card hc hA]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [heq]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro h
      exact hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp [h],rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDcard,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine ⟨hxz.symm, ?_, hdeg, fun heq => ⟨D, hD, ht.2 heq, hDcard, hzD, hrD, ?_⟩⟩
    · intro hz
      obtain ⟨hzM,hzf⟩ := mem_sdiff.mp (mem_nb.mp hz)
      have hcov := no_add_gt (fun _ _ => no_add hA hm hcard) hzM hzf
      rw [used_card hc hA] at hcov
      have hs : rd M A x + ac A x = pd M x := residual_split hA x
      have hzbound := load_bound_nine hC h7 hc hA z
      omega
    · intro w hw
      obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨hwM, ?_⟩
      intro hwD
      obtain ⟨p,hpD,hpeq⟩ := mem_image.mp hwD
      rcases mem_insert.mp hpD with rfl | hrem
      · change ({x,y} : B) = {z,w} at hpeq
        have : z ∈ ({x,y} : B) := hpeq.symm ▸ (by simp : z ∈ ({z,w} : B))
        exact (show z = x ∨ z = y by simpa using this).elim hxz.symm hyz.symm
      · exact hwF (mem_image.mpr ⟨p,mem_of_mem_erase hrem,hpeq⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧ p.1 = {y,z} ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hye,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,_,he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    obtain ⟨hzx,hzY,hdeg,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y,hyY,z,hzY,hzx,he,hdeg⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,_,_,he,_⟩ := hends p hp
    have hz' := (mem_sdiff.mp hzp).1
    rw [he] at hz'
    have hzw := (show z = y ∨ z = w by simpa using hz').resolve_left
      (fun h => (mem_sdiff.mp hzp).2 (h ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← he] using ha)
  have hr (p : Entry) (hp : p ∈ P) :
      (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p hp
    have h₁ : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have h₂ : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [h₁,h₂]
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl (fun p hp => (hr p hp).1)]; simp
  have hP : 8 ≤ P.card := by
    have hcnt := color_count_sharp hC hpaired Y F hcover
    rw [hsumP, hYeq, show Nat.choose 6 2 = 15 by decide] at hcnt
    omega
  have count_eq : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    rw [← sum_inter_incidences P Z Prod.fst]
    rw [show (∑ p ∈ P, (p.1 ∩ Z).card) = ∑ _p ∈ P, 1 from ?_]
    · simp
    apply sum_congr rfl
    intro p hp
    have heq : p.1 ∩ Z = p.1 \ Y := by
      ext z
      constructor
      · intro h
        exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩
      · intro h
        exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p,hp,h⟩⟩
    rw [heq]
    exact (hr p hp).2
  have cap_z (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 2 := by
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hres : rd M A z + ac A z = pd M z := residual_split hA z
    have hdeg := (hZinfo z hz).2.2.1
    have := h7 z
    omega
  have hPcap : P.card ≤ 2 * Z.card := by
    rw [count_eq, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum cap_z
  have hZlo : 4 ≤ Z.card := by omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY
    (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hsize : (insert x (Y ∪ Z)).card + O.card = 12 := by
    dsimp [O]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h := card_le_univ (insert x (Y ∪ Z))
    rw [Fintype.card_fin] at h
    omega
  rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ, hYeq] at hsize
  have hO : O.card ≤ 1 := by omega
  let Z₁ := Z.filter fun z => (P.filter fun p => z ∈ p.1).card ≤ 1
  have hZ₁ : Z₁.card ≤ 2 := by
    have hsub : Z₁ ⊆ Z := filter_subset _ _
    have hcardZ := card_sdiff_add_card_eq_card hsub
    let f := fun z => (P.filter fun p => z ∈ p.1).card
    have hleft : ∑ z ∈ Z₁, f z ≤ Z₁.card := by
      rw [show Z₁.card = ∑ _z ∈ Z₁, 1 by simp]
      exact sum_le_sum fun _ hz => (mem_filter.mp hz).2
    have hright : ∑ z ∈ Z \ Z₁, f z ≤ 2 * (Z \ Z₁).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun z hz => cap_z z (mem_sdiff.mp hz).1
    have hn : (∑ z ∈ Z \ Z₁, f z) + (∑ z ∈ Z₁, f z) = P.card := by
      rw [sum_sdiff hsub]
      exact count_eq.symm
    omega
  have edge_color (z w : V) (hz : z ∈ Z) (hw : w ∈ Z)
      (hzw : ({z,w} : B) ∈ remaining M A) :
      ∃ i ∈ used c A z ∩ used c A w,
        ∀ p ∈ P, z ∈ p.1 → p.2 = i := by
    have hn := mem_pair_ne (mem_sdiff.mp hzw).1
    have hzx := (hZinfo z hz).1
    have hwx := (hZinfo w hw).1
    have hzdeg := (hZinfo z hz).2.2.1
    have hwdeg := (hZinfo w hw).2.2.1
    have hz6 := degree_six_bound hC h7 hc hpaired hA hm hcard z
    have hw6 := degree_six_bound hC h7 hc hpaired hA hm hcard w
    have hN := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) hzw
    have no_six (a b : V) (ha : a ∈ Z) (hb : b ∈ Z)
        (he : ({a,b} : B) ∈ remaining M A) : rd M A a ≤ 5 := by
      by_contra! hab
      have he' := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) he
      have hb' := (hZinfo b hb).2.2.1
      obtain ⟨D,hD,hs,hDc,hDb,hrest,hkeep⟩ := (hZinfo b hb).2.2.2 (by omega)
      have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
      have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hh.trans hs)
      rw [pair_comm] at he
      have heD := edge_bound_nine hC h7 hc hD (fun _ _ => no_add hD hDmax hDcard) (hkeep a he)
      have hane := mem_pair_ne (mem_sdiff.mp he).1
      have hd := hrest a (hZinfo a ha).1 hane.symm
      omega
    have hz5 := no_six z w hz hw hzw
    have hw5 := no_six w z hw hz (by rwa [pair_comm])
    have swap (p : Entry) (hp : p ∈ P) (hzp : z ∈ p.1) :
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          ({z,w} : B) ∈ remaining M D ∧
          rd M D z = rd M A z + 1 ∧ rd M D w = rd M A w ∧
          (∀ i, i ≠ p.2 → i ∈ used c A z → i ∈ used c D z) ∧
          used c A w ⊆ used c D w := by
      obtain ⟨y,hy,t,htY,_,heq,_⟩ := hends p hp
      have hzt : z = t := by
        have hh : z ∈ ({y,t} : B) := heq ▸ hzp
        exact (show z = y ∨ z = t by simpa using hh).resolve_left
          (fun eq => (hZinfo z hz).2.1 (eq.symm ▸ hy))
      subst t
      obtain ⟨hpA,hpF,_⟩ := mem_filter.mp hp
      have hpA' : (({y,z} : B),p.2) ∈ A := by simpa [← heq] using hpA
      obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
      have hxy := mem_pair_ne he
      have hyz := mem_pair_ne (hA.1 _ hpA').1
      let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
      have hD : Valid c D := swap_valid hA hpA' (hFx _ hpF) he hf
      obtain ⟨hDc,hDx,hDz,hr⟩ := swap_counts hxy hzx.symm hyz hpA' hf
      obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hr
      have ht := score_transfer h7 hA hD hzx.symm hxD hzD hrD
      have hzfin : rd M A x = rd M A z + 1 := by
        have hy' := hN
        omega
      -- A transfer can only raise the degree at the vertex that loses a pair.
      refine ⟨D,hD,ht.2 hzfin,hDc,?_,hzD,hrD w hwx hn.symm,?_,?_⟩
      · obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hzw
        refine mem_sdiff.mpr ⟨hwM, ?_⟩
        rintro hh
        obtain ⟨q,hq,heq⟩ := mem_image.mp hh
        rcases mem_insert.mp hq with rfl | hq
        · change ({x,y} : B) = {z,w} at heq
          have : z ∈ ({x,y} : B) := heq.symm ▸ (by simp : z ∈ ({z,w} : B))
          exact (show z = x ∨ z = y by simpa using this).elim hzx hyz.symm
        · exact hwF (mem_image.mpr ⟨q,mem_of_mem_erase hq,heq⟩)
      · intro i hni hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ hi
        · obtain ⟨q,hq,hzq,hqi⟩ := mem_pc.mp hi
          have hqp : q ≠ (({y,z} : B),p.2) := by
            intro hh
            have hsnd : q.2 = ((({y,z} : B),p.2) : Entry).2 := congrArg Prod.snd hh
            exact hni (hqi.symm.trans hsnd)
          exact mem_union_right _ (mem_pc.mpr ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨hqp,hq⟩),
            hzq,hqi⟩)
      · intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ hi
        · obtain ⟨q,hq,hwq,hqi⟩ := mem_pc.mp hi
          by_cases hqp : q = (({y,z} : B),p.2)
          · have hwy : w = y := by
              rw [hqp] at hwq
              exact (show w = y ∨ w = z by simpa using hwq).resolve_right hn.symm
            exact mem_union_right _ (mem_pc.mpr ⟨_,mem_insert_self _ _,by simp [hwy],
              (congrArg Prod.snd hqp).symm.trans hqi⟩)
          · exact mem_union_right _ (mem_pc.mpr ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨hqp,hq⟩),
              hwq,hqi⟩)
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨D,hD,hs,hDc,hzwD,hzD,hwD,_,_⟩ := swap p hp (mem_sdiff.mp hzp).1
    have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
    have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hh.trans hs)
    have hb := edge_bound_nine hC h7 hc hD (fun _ _ => no_add hD hDmax hDcard) hzwD
    have huz := load_bound_nine hC h7 hc hD z
    have huw := load_bound_nine hC h7 hc hD w
    obtain ⟨hpM,hfM⟩ := mem_sdiff.mp hzwD
    have hu := no_add_gt (fun _ _ => no_add hD hDmax hDcard) hpM hfM
    have hzold : (used c A z).card = 4 := by
      rw [used_card hc hA]
      simp only [used_card hc hD] at hu huz huw
      have hsz : rd M A z + ac A z = pd M z := residual_split hA z
      have hsz' : rd M D z + ac D z = pd M z := residual_split hD z
      omega
    have hwold : (used c A w).card = 4 := by
      rw [used_card hc hA]
      simp only [used_card hc hD] at hu huz huw
      have hsw : rd M A w + ac A w = pd M w := residual_split hA w
      have hsw' : rd M D w + ac D w = pd M w := residual_split hD w
      omega
    obtain ⟨i,hi⟩ : (used c A z ∩ used c A w).Nonempty := by
      by_contra! h
      have hdis := disjoint_iff_inter_eq_empty.mpr h
      have bound := card_le_univ (used c A z ∪ used c A w)
      rw [card_union_of_disjoint hdis,hzold,hwold,Fintype.card_fin] at bound
      omega
    refine ⟨i,hi,fun q hq hzq => ?_⟩
    by_contra hineq
    obtain ⟨D,hD,hs,hDc,hzwD,hzD,hwD,huz,huw⟩ := swap q hq hzq
    have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
    have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hh.trans hs)
    obtain ⟨hpM,hfM⟩ := mem_sdiff.mp hzwD
    have hcover := no_add hD hDmax hDcard hpM hfM
    have hDsz := load_bound_nine hC h7 hc hD z
    have hDsw := load_bound_nine hC h7 hc hD w
    have hinter : i ∈ used c D z ∩ used c D w := mem_inter.mpr
      ⟨huz i (fun hh => hineq hh.symm) (mem_inter.mp hi).1,huw (mem_inter.mp hi).2⟩
    have hcnt := card_union_add_card_inter (used c D z) (used c D w)
    rw [hcover,card_univ,Fintype.card_fin] at hcnt
    have hi' := card_pos.mpr ⟨i,hinter⟩
    omega
  have low_of_edge (z w : V) (hz : z ∈ Z) (hw : w ∈ Z)
      (he : ({z,w} : B) ∈ remaining M A) : z ∈ Z₁ := by
    obtain ⟨i,_,h⟩ := edge_color z w hz hw he
    refine mem_filter.mpr ⟨hz, Finset.card_le_one.mpr ?_⟩
    intro p hp q hq
    obtain ⟨hpP,hpz⟩ := mem_filter.mp hp
    obtain ⟨hqP,hqz⟩ := mem_filter.mp hq
    by_contra hpq
    exact disjoint_left.mp ((hA.2 _ (mem_filter.mp hpP).1 _ (mem_filter.mp hqP).1 hpq).2
      ((h p hpP hpz).trans (h q hqP hqz).symm)) hpz hqz
  have hrYZ : 3 * Z.card ≤ ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O ∪ (Z₁.erase z) := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      by_cases hwO : w ∈ O
      · exact mem_union_left _ hwO
      · apply mem_union_right
        have hh : w ∈ insert x (Y ∪ Z) := by
          by_contra hneg
          exact hwO (mem_sdiff.mpr ⟨mem_univ _, hneg⟩)
        rcases mem_insert.mp hh with rfl | hh
        · have he := mem_nb.mp hwR
          rw [pair_comm] at he
          exact ((hZinfo z hz).2.1 (mem_nb.mpr he)).elim
        · have hwZ := (mem_union.mp hh).resolve_left hwY
          have hwe := mem_nb.mp hwR
          have hne := mem_pair_ne (mem_sdiff.mp hwe).1
          rw [pair_comm] at hwe
          exact mem_erase.mpr ⟨hne.symm,low_of_edge w z hwZ hz hwe⟩
    have hdiff : (R \ Y).card ≤ 2 := by
      by_cases hz₁ : z ∈ Z₁
      · have hu := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hz₁] at hu
        omega
      · have hsub' : R \ Y ⊆ O := by
          intro w hw
          rcases mem_union.mp (hsub hw) with h | h
          · exact h
          · exact (hz₁ (low_of_edge z w hz (mem_filter.mp (mem_of_mem_erase h)).1
              (mem_nb.mp (mem_sdiff.mp hw).1))).elim
        exact (card_le_card hsub').trans (by omega)
    have h₂ := card_sdiff_add_card_inter R Y
    have h₃ := (hZinfo z hz).2.2.1
    change 3 ≤ (R ∩ Y).card
    omega
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image
      (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1
      rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard : P.card ≤ G.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard.trans ?_
    refine card_biUnion_le.trans (sum_le_sum (fun y _ => ?_))
    refine card_image_le.trans (le_of_eq ?_)
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    have heq (y : V) : ((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card +
        ((nb (remaining M A) y) ∩ Z).card = ((nb (Pairs M) y) ∩ Z).card :=
      Nat.sub_add_cancel (hle y)
    calc
      _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
          (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => heq y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]
      exact (mem_sdiff.mp (mem_nb.mp hy)).1
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum,
    smul_eq_mul, smul_eq_mul] at hbb
  omega


private abbrev high (M : S) : B := univ.filter fun x => 9 ≤ pd M x + td M x

private lemma degree_five_of_one_high {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    (hone : (high M).card ≤ 1) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6 := degree_six_bound hC h7 hc hpaired hA hm hcard x
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h7 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
    omega
  have hF : 4 ≤ F.card := by
    have ha := load_bound_nine hC h7 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have covers (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have h := no_add hA hm hcard he hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (mem_sdiff.mp hi).2
  have hbound := color_count_sharp hC hpaired Y F covers
  rw [hY, show Nat.choose 6 2 = 15 by decide] at hbound
  have hs : 0 < ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by omega
  obtain ⟨p,hp,hpos⟩ : ∃ p ∈ A.filter (fun p => p.2 ∈ F), 0 < (p.1 ∩ Y).card := by
    by_contra! hn
    have heq : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = 0 :=
      sum_eq_zero fun p hp => Nat.eq_zero_of_le_zero (hn p hp)
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  obtain ⟨hyp,hyY⟩ := mem_inter.mp hy
  obtain ⟨hpA,hpc⟩ := mem_filter.mp hp
  obtain ⟨z,hyz,hep⟩ := ends (pair2 (hA.1 _ hpA).1) hyp
  have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← hep] using hpA
  have hi := (mem_sdiff.mp hpc).2
  have hxz : x ≠ z := fun hh =>
    hi (mem_union_right _ (mem_pc.mpr ⟨p,hpA,by simp [hep,hh],rfl⟩))
  obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hyY)
  let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
  have hD : Valid c D := swap_valid hA hp' hi he hf
  obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts (mem_pair_ne he) hxz hyz.symm hp' hf
  obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
  have ht := score_transfer h7 hA hD hxz hxD hzD hrD
  have hdeg := ht.1 (hm _ hD)
  have hz : z ∈ high M := by
    by_cases hab : 6 ≤ rd M A z
    · exact high_of_six hA hm hcard hab
    · have heq : score M D = score M A := ht.2 (by omega)
      have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := heq.symm ▸ hm E hE
      have hc' (E : Assign) (hE : Valid c E) (h : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (h.trans heq)
      exact high_of_six hD hm' hc' (by omega)
  exact hxz (Finset.card_le_one.mp hone x hx z hz)

/-- A residual degree-six vertex requires at least three other load-nine
vertices. Charge each covered neighbor incidence to the opposite endpoint
of its assigned pair. -/
private lemma degree_five_of_three_high {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    (hthree : (high M).card ≤ 3) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6 := degree_six_bound hC h7 hc hpaired hA hm hcard x
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h7 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  let Z := (high M).filter fun z => z ≠ x ∧ 5 ≤ rd M A z
  let P := A.filter fun p => p.2 ∈ F
  have hY : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
    omega
  have hF : 4 ≤ F.card := by
    have ha := load_bound_nine hC h7 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]] 
    omega
  have covers (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have h := no_add hA hm hcard he hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (mem_sdiff.mp hi).2
  have hbound := color_count_sharp hC hpaired Y F covers
  rw [hY, show Nat.choose 6 2 = 15 by decide] at hbound
  change _ ≤ 6 * F.card + 15 + 2 * ∑ p ∈ P, (p.1 ∩ Y).card at hbound
  have hmove (y z : V) (hy : y ∈ Y) (i : I) (hp : (({y,z} : B),i) ∈ P) : z ∈ Z := by
    obtain ⟨hpA,hpc⟩ := mem_filter.mp hp
    have hi := (mem_sdiff.mp hpc).2
    have hxz : x ≠ z := fun hh =>
      hi (mem_union_right _ (mem_pc.mpr ⟨_,hpA,by simp [hh],rfl⟩))
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hpA hi he hf
    obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts (mem_pair_ne he) hxz
      (mem_pair_ne (hA.1 _ hpA).1) hpA hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine mem_filter.mpr ⟨?_,hxz.symm,by omega⟩
    by_cases hab : 6 ≤ rd M A z
    · exact high_of_six hA hm hcard hab
    · have heq : score M D = score M A := ht.2 (by omega)
      have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := heq.symm ▸ hm E hE
      have hc' (E : Assign) (hE : Valid c E) (h : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (h.trans heq)
      exact high_of_six hD hm' hc' (by omega)
  have hcross : ∑ p ∈ P, (p.1 ∩ Y).card ≤ ∑ p ∈ P, (p.1 ∩ Z).card := by
    apply sum_le_sum
    intro p hp
    obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (pair2 (hA.1 p (mem_filter.mp hp).1).1)
    have huvP : (({u,v} : B),p.2) ∈ P := by simpa only [← he, Prod.eta] using hp
    have hvuP : (({v,u} : B),p.2) ∈ P := by rwa [pair_comm]
    have hu : u ∈ Y → v ∈ Z := fun h => hmove u v h p.2 huvP
    have hv : v ∈ Y → u ∈ Z := fun h => hmove v u h p.2 hvuP
    rw [he]
    by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
    · simp [huY,hvY,hu huY,hv hvY]
    · have hsub : ({v} : B) ⊆ {u,v} ∩ Z := by simp [hu huY]
      have hle := card_le_card hsub
      simpa [huY,hvY,huv] using hle
    · have hsub : ({u} : B) ⊆ {u,v} ∩ Z := by simp [hv hvY]
      have hle := card_le_card hsub
      simpa [huY,hvY,huv] using hle
    · simp [huY,hvY]
  rw [sum_inter_incidences P Z Prod.fst] at hcross
  have hcardZ : Z.card ≤ 2 := by
    have hs : Z ⊆ (high M).erase x := fun z hz => by
      obtain ⟨hzH,hzx,_⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨hzx,hzH⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hx] at h
    omega
  have hcap : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 2 * Z.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hsplit := residual_split hA z
    change rd M A z + ac A z = pd M z at hsplit
    have hr := (mem_filter.mp hz).2.2
    have := h7 z
    omega
  omega

/-- The original pair graph bounds the hard graph for any residual assignment
with degree at most five. -/
def SevenPotentialForest (M : S) : Prop :=
  ∀ W : B, W.Nonempty →
    ∃ x ∈ W, (((Pairs M).filter fun e => 17 ≤ ∑ v ∈ e, (pd M v + td M v)).filter
      fun e => x ∈ e ∧ e ⊆ W).card ≤ 1

theorem certificate_of_paired_seven_three_high {L M : S} (hC : Core L M)
    (h7 : ∀ x, pd M x ≤ 7) (hthree : (high M).card ≤ 3)
    (hforest : SevenPotentialForest M) (c : Paint M 7) (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) :
    ∃ N : Fin 7 → S, Seed M c N := by
  obtain ⟨A,hA,hm,hcard⟩ := best c
  refine ⟨classes A,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he
    exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf)
      (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he
    exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr
    intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj)
      (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]
    exact degree_five_of_three_high hC h7 hthree hc hpaired hA hm hcard x
  · intro W hW hne
    obtain ⟨x,hxW,hx⟩ := hforest W hne
    refine ⟨x,hxW,?_⟩
    change W ⊆ (univ.filter fun v => PairDegree (Pairs M \
      (univ : Finset I).biUnion (classes A)) v = 5) at hW
    change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
      7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
    rw [absorbed_eq] at hW ⊢
    apply (card_le_card (t := ((Pairs M).filter fun e =>
      17 ≤ ∑ v ∈ e, (pd M v + td M v)).filter fun e => x ∈ e ∧ e ⊆ W) ?_).trans hx
    intro e he
    obtain ⟨⟨her,hel⟩,hxe,heW⟩ := (mem_filter.mp he).imp mem_filter.mp id
    have heM := (mem_sdiff.mp her).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heM,?_⟩,hxe,heW⟩
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pair2 heM)
    have hu : rd M A u = 5 := (mem_filter.mp (hW (heW (by simp)))).2
    have hv : rd M A v = 5 := (mem_filter.mp (hW (heW (by simp)))).2
    have hsu : rd M A u + ac A u = pd M u := residual_split hA u
    have hsv : rd M A v + ac A v = pd M v := residual_split hA v
    rw [sum_insert (by simp [huv]),sum_singleton] at hel ⊢
    omega

/-- A paired seven-color palette gives a full certificate if at most one point
has combined pair and triple degree nine. -/
theorem certificate_of_paired_seven_one_high {L M : S} (hC : Core L M)
    (h7 : ∀ x, pd M x ≤ 7) (hone : (high M).card ≤ 1)
    (c : Paint M 7) (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) :
    ∃ N : Fin 7 → S, Seed M c N := by
  obtain ⟨A,hA,hm,hcard⟩ := best c
  refine ⟨classes A,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he
    exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf)
      (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he
    exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr
    intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj)
      (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]
    exact degree_five_of_one_high hC h7 hone hc hpaired hA hm hcard x
  · intro W hW hne
    change W ⊆ (univ.filter fun v => PairDegree (Pairs M \
      (univ : Finset I).biUnion (classes A)) v = 5) at hW
    simp only [absorbed_eq] at hW
    let E := (remaining M A).filter fun e => 7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))
    have hard (e : B) (he : e ∈ E) (hsub : e ⊆ W) : (e ∩ high M).Nonempty := by
      obtain ⟨her,hel⟩ := mem_filter.mp he
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp her).1)
      have hu : rd M A u = 5 := (mem_filter.mp (hW (hsub (by simp)))).2
      have hv : rd M A v = 5 := (mem_filter.mp (hW (hsub (by simp)))).2
      have hsu : rd M A u + ac A u = pd M u := residual_split hA u
      have hsv : rd M A v + ac A v = pd M v := residual_split hA v
      rw [sum_insert (by simp [huv]),sum_singleton] at hel
      by_contra h
      have hu' : u ∉ high M := fun hp => h ⟨u,mem_inter.mpr ⟨by simp,hp⟩⟩
      have hv' : v ∉ high M := fun hp => h ⟨v,mem_inter.mpr ⟨by simp,hp⟩⟩
      simp only [high, mem_filter, mem_univ, true_and] at hu' hv'
      omega
    by_cases hlow : (W \ high M).Nonempty
    · obtain ⟨x,hx⟩ := hlow
      obtain ⟨hxW,hxlo⟩ := mem_sdiff.mp hx
      refine ⟨x,hxW,?_⟩
      change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
        7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      rw [absorbed_eq]
      change (E.filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      apply Finset.card_le_one.mpr
      intro e he f hf
      obtain ⟨heE,hxe,heW⟩ := mem_filter.mp he
      obtain ⟨hfE,hxf,hfW⟩ := mem_filter.mp hf
      obtain ⟨a,ha⟩ := hard e heE heW
      obtain ⟨b,hb⟩ := hard f hfE hfW
      have hab := Finset.card_le_one.mp hone a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
      subst b
      have hxa : x ≠ a := fun h => hxlo (h.symm ▸ (mem_inter.mp ha).2)
      have he2 := pair2 (mem_sdiff.mp (mem_filter.mp heE).1).1
      have hf2 := pair2 (mem_sdiff.mp (mem_filter.mp hfE).1).1
      have hea : ({x,a} : B) = e := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hxe,singleton_subset_iff.mpr (mem_inter.mp ha).1⟩)
        (by rw [card_pair hxa,he2])
      have hfa : ({x,a} : B) = f := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hxf,singleton_subset_iff.mpr (mem_inter.mp hb).1⟩)
        (by rw [card_pair hxa,hf2])
      exact hea.symm.trans hfa
    · obtain ⟨x,hxW⟩ := hne
      refine ⟨x,hxW,?_⟩
      have hW' : W ⊆ high M := fun _ ha => by
        by_contra hh
        exact hlow ⟨_,mem_sdiff.mpr ⟨ha,hh⟩⟩
      change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
        7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      rw [absorbed_eq]
      change (E.filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      have hem : (E.filter fun e => x ∈ e ∧ e ⊆ W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heE,_,heW⟩ := mem_filter.mp he
        have htwo := pair2 (mem_sdiff.mp (mem_filter.mp heE).1).1
        have := card_le_card (heW.trans hW')
        omega
      rw [hem,card_empty]
      decide
end E19SevenPairedAbsorption



/-! Close H2.R1.H2.R1.H2.R1.H2: any (3, 2^6) 7-coloring with v9 in color 0 yields a
MatchCertificate for a 15-triple core with max pair degree at most 7. -/

namespace E19T15Cert

open Finset
open scoped Classical

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples
  Core.full Core.degreeNine Core.noFive Compatible Compatible.mk Absorbed Seed Seed.mk
  MatchCertificate Load HardEdges Tight ForestOn
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

open E19SevenPairedAbsorption

private abbrev V := E19SevenPairedAbsorption.V
private abbrev B := E19SevenPairedAbsorption.B
private abbrev S := E19SevenPairedAbsorption.S
private abbrev Pairs := E19SevenPairedAbsorption.Pairs
private abbrev Triples := E19SevenPairedAbsorption.Triples
private abbrev PairDegree := E19SevenPairedAbsorption.PairDegree
private abbrev Paint := E19SevenPairedAbsorption.Paint
private abbrev Proper := @E19SevenPairedAbsorption.Proper
private abbrev Linear := E19SevenPairedAbsorption.Linear

private lemma rd_add_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := residual_split hA x

private lemma td_pos_of_full {L M : S} (hC : Core L M) (v : V) : 1 ≤ td M v := by
  have hfull : (Triples M).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have htr : Triples M = Triples L := Core.triples hC
    rw [htr, Core.full hC, card_univ, Fintype.card_fin]
  have hv : v ∈ (Triples M).biUnion id := hfull.symm ▸ mem_univ v
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩

private lemma td_le_5 {L M : S} (hC : Core L M) (v : V) : td M v ≤ 5 := by
  have := d_bound hC v; omega

private lemma h3_triples {L M : S} (hC : Core L M) : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
  have hge := (mem_filter.mp ha).2
  have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
  omega

private lemma hlin_triples {L M : S} (hC : Core L M) : Linear (Triples M) := fun a ha b hb =>
  Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)

private lemma sum_td_all {L M : S} (hC : Core L M) : ∑ v : V, td M v = 3 * (Triples M).card := by
  have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, card_filter]; rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3_triples hC a ha]
    _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma swap_rd_le7 {M : S} (h7 : ∀ v, pd M v ≤ 7) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    rd M A x ≤ rd M A z + 1 := by
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy : x ≠ y := mem_pair_ne heP
  have hyz : y ≠ z := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
  have hD : Valid c D := swap_valid hA hp hix heP heN
  obtain ⟨_, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp heN
  obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
  exact (score_transfer h7 hA hD hxz hxD hzD hrD).1 (hm D hD)

private lemma recolor_no_common_free7 {M : S} (h7 : ∀ v, pd M v ≤ 7) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  by_contra hne
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := used c A y ∪ used c A z) (t := (univ : Finset I))
    (lt_of_le_of_ne (card_le_univ _) (fun h => hne (eq_of_subset_of_card_le (subset_univ _) (by omega))))
  have hjy : j ∉ used c A y := fun h => hj (mem_union_left _ h)
  have hjz : j ∉ used c A z := fun h => hj (mem_union_right _ h)
  have hji : j ≠ i := fun h => hjy (h ▸ mem_union_right _ (mem_pc.mpr ⟨({y, z}, i), hp, by simp, rfl⟩))
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  let A1 := A.erase ({y, z}, i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnot_yz : ({y, z} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    obtain ⟨hqne, hqA⟩ := mem_erase.mp hq
    exact (hA.2 q hqA ({y, z}, i) hp hqne).1 hq1
  let A2 := insert (({y, z} : B), j) A1
  have hA2 : Valid c A2 :=
    valid_ins hA1 (hA.1 _ hp).1 hnot_yz fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact fun h => hjy (used_sub (erase_subset _ _) w h)
      · exact fun h => hjz (used_sub (erase_subset _ _) w h)
  have hnot_xy : ({x, y} : B) ∉ A2.image Prod.fst := by
    intro h; rw [image_insert] at h
    rcases mem_insert.mp h with heq | h1
    · exact heN (mem_image.mpr ⟨({y, z}, i), hp, heq.symm⟩)
    · obtain ⟨q, hq, hq1⟩ := mem_image.mp h1
      exact heN (mem_image.mpr ⟨q, (mem_erase.mp hq).2, hq1⟩)
  have hi_not_A2 (w : V) (hw1 : i ∉ used c A1 w) : i ∉ used c A2 w := by
    intro hu
    rcases mem_union.mp hu with ht | hq
    · exact hw1 (mem_union_left _ ht)
    · obtain ⟨q, hq, hqw, hqi⟩ := mem_pc.mp hq
      rcases mem_insert.mp hq with rfl | hq1
      · exact hji hqi
      · exact hw1 (mem_union_right _ (mem_pc.mpr ⟨q, hq1, hqw, hqi⟩))
  let A3 := insert (({x, y} : B), i) A2
  have hA3 : Valid c A3 :=
    valid_ins hA2 heP hnot_xy fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hi_not_A2 w fun h => hix (used_sub (erase_subset _ _) w h)
      · exact hi_not_A2 w (erase_free hA hp (by simp))
  have himg : A3.image Prod.fst = insert {x, y} (A.image Prod.fst) := by
    ext e; simp only [A3, A2, A1, image_insert, mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨q, ⟨_, hqA⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨({y, z}, i), hp, rfl⟩
      · exact Or.inr ⟨q, hqA, rfl⟩
    · rintro (rfl | ⟨q, hqA, rfl⟩)
      · exact Or.inl rfl
      · by_cases hqp : q = ({y, z}, i)
        · subst hqp; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, ⟨hqp, hqA⟩, rfl⟩)
  have hrem : remaining M A3 = (remaining M A).erase {x, y} := by
    ext e; simp only [remaining, himg, mem_sdiff, mem_insert, mem_erase]; tauto
  have hrd (w : V) : rd M A3 w = if w = x ∨ w = y then rd M A w - 1 else rd M A w := by
    change PairDegree (remaining M A3) w = _
    rw [hrem]
    by_cases hw : w = x ∨ w = y
    · rw [if_pos hw]
      have hmem : ({x, y} : B) ∈ (remaining M A).filter (w ∈ ·) :=
        mem_filter.mpr ⟨he, by rcases hw with rfl | rfl <;> simp⟩
      have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
          ((remaining M A).filter (w ∈ ·)).erase {x, y} := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      change (((remaining M A).erase {x, y}).filter (w ∈ ·)).card = ((remaining M A).filter (w ∈ ·)).card - 1
      rw [heq, card_erase_of_mem hmem]
    · rw [if_neg hw]
      have hnot : w ∉ ({x, y} : B) := by simp [hw]
      have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
          (remaining M A).filter (w ∈ ·) := by
        ext e; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hnot (h ▸ h2), h1⟩, h2⟩⟩
      change (((remaining M A).erase {x, y}).filter (w ∈ ·)).card = ((remaining M A).filter (w ∈ ·)).card
      rw [heq]
  have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrd_le7 (w : V) : rd M A w ≤ 7 := by have := rd_add_ac hA w; have := h7 w; omega
  have hsc : score M A < score M A3 := by
    unfold score weight
    refine sum_lt_sum (fun w _ => ?_) ⟨x, mem_univ x, ?_⟩
    · rw [hrd w]; split_ifs with h
      · have hsq : (rd M A w - 1) ^ 2 ≤ rd M A w ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        omega
      · exact le_rfl
    · rw [hrd x, if_pos (Or.inl rfl)]
      have h7x := hrd_le7 x
      have hsq : (rd M A x - 1) ^ 2 < rd M A x ^ 2 :=
        Nat.pow_lt_pow_left (by omega : rd M A x - 1 < rd M A x) (by decide)
      have h49 : rd M A x ^ 2 ≤ 49 := by nlinarith
      omega
  have := hm A3 hA3
  omega

/-- Universal pair-counting inequality for any subset TF of linear triples and any vertex set Y. -/
private lemma pair_inc_bound {L M : S} (hC : Core L M)
    (TF : Finset ↑(Triples M)) (Y : B) :
    2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + (Y.card).choose 2 ∧
    (2 * ∑ T ∈ TF, (T.1 ∩ Y).card = 3 * TF.card + (Y.card).choose 2 →
      TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2) := by
  have hdisj : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ Y).powersetCard 2 := by
    intro T1 _ T2 _ h12
    rw [Function.onFun, disjoint_left]; intro e he1 he2
    have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
    have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left)
    have hc := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h)))
    omega
  have hsub : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) ⊆ Y.powersetCard 2 :=
    biUnion_subset.mpr fun _ _ e he => by
      have h := mem_powersetCard.mp he; exact mem_powersetCard.mpr ⟨h.1.trans inter_subset_right, h.2⟩
  have hcov : ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card ≤ (Y.card).choose 2 := by
    rw [← card_biUnion hdisj, ← card_powersetCard]; exact card_le_card hsub
  have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ Y).card ≤ 3 + ((T.1 ∩ Y).powersetCard 2).card := by
    rw [card_powersetCard]
    have hle3 : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
    interval_cases (T.1 ∩ Y).card <;> decide
  have hsum : 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
    rw [mul_sum]
    calc ∑ T ∈ TF, 2 * (T.1 ∩ Y).card
        ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ Y).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
      _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  refine ⟨by omega, fun heq => eq_of_subset_of_card_le hsub (by rw [card_biUnion hdisj, card_powersetCard]; omega)⟩

/-- In a 15-triple core, at most 3 vertices have triple degree ≤ 2 (and hence |high M| ≤ 2). -/
private lemma low_td_le3 {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h15 : (Triples M).card = 15) (v9 : V) (hv9 : td M v9 = 1) :
    (univ.filter fun v : V => td M v ≤ 2).card ≤ 3 ∧ (high M).card ≤ 2 := by
  let S2 := univ.filter fun v : V => td M v ≤ 2
  have hS2_le3 : S2.card ≤ 3 := by
    by_contra! hgt3
    obtain ⟨S4, hS4_sub, hS4_4⟩ := exists_subset_card_eq (by omega : 4 ≤ S2.card)
    let R := (univ : B) \ S4
    have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS4_4]
    have hsum_S4 : ∑ v ∈ S4, td M v ≤ 8 := by
      calc _ ≤ ∑ _v ∈ S4, 2 := sum_le_sum fun v hv => (mem_filter.mp (hS4_sub hv)).2
        _ = 8 := by rw [sum_const, smul_eq_mul, hS4_4]
    have htot := sum_td_all hC; rw [h15] at htot
    have hsp : ∑ v ∈ R, td M v + ∑ v ∈ S4, td M v = ∑ v : V, td M v := sum_sdiff (subset_univ S4)
    have hsum_R : 37 ≤ ∑ v ∈ R, td M v := by omega
    have hinc_eq : ∑ T ∈ (Triples M).attach, (T.1 ∩ R).card = ∑ v ∈ R, td M v := by
      have h1 : ∑ T ∈ (Triples M).attach, (T.1 ∩ R).card = ∑ t ∈ Triples M, (t ∩ R).card :=
        sum_bij (fun T _ => T.1) (fun T _ => T.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun t ht => ⟨⟨t, ht⟩, mem_attach _ _, rfl⟩) (fun _ _ => rfl)
      rw [h1]
      have h2 (t : B) : (t ∩ R).card = (R.filter (· ∈ t)).card := by congr 1; ext v; simp [and_comm]
      simp only [h2, card_filter]; rw [Finset.sum_comm]
    have hbd := (pair_inc_bound hC (Triples M).attach R).1
    rw [hinc_eq, card_attach, h15, hR8] at hbd
    have h82 : (8 : ℕ).choose 2 = 28 := by decide
    omega
  have hv9_nh : v9 ∉ high M := fun h => by have := (mem_filter.mp h).2; have := h7 v9; omega
  have hsub : insert v9 (high M) ⊆ S2 := insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩,
    fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; have := h7 x; have := d_bound hC x; omega⟩⟩
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hv9_nh] at hc
  exact ⟨hS2_le3, by omega⟩

/-- Helper: count of edges of Pairs M inside S3 and between S3 and univ \ S3. -/
private lemma pair_degree_cut {M : S} (S3 : B) :
    let R := (univ : B) \ S3
    let E_in := (Pairs M).filter fun e => e ⊆ S3
    let E_cross := (Pairs M).filter fun e => (e ∩ S3).Nonempty ∧ (e ∩ R).Nonempty
    let E_R := (Pairs M).filter fun e => e ⊆ R
    (∑ w ∈ S3, pd M w = 2 * E_in.card + E_cross.card) ∧
    (∑ v ∈ R, pd M v = E_cross.card + 2 * E_R.card) := by
  intro R E_in E_cross E_R
  have hsum (U : B) : ∑ w ∈ U, pd M w = ∑ e ∈ Pairs M, (e ∩ U).card := by
    have h1 (e : B) : (e ∩ U).card = (U.filter (· ∈ e)).card := by congr 1; ext w; simp [and_comm]
    simp only [pd, card_filter]; rw [Finset.sum_comm]
    refine sum_congr rfl fun e _ => by rw [← card_filter, ← h1]
  have hpart : Pairs M = E_in ∪ E_cross ∪ E_R := by
    ext e; simp only [E_in, E_cross, E_R, R, mem_union, mem_filter]
    constructor
    · intro he
      by_cases h1 : e ⊆ S3
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · by_cases h2 : e ⊆ univ \ S3
        · exact Or.inr ⟨he, h2⟩
        · obtain ⟨u, hu1, hu2⟩ := not_subset.mp h1
          obtain ⟨v, hv1, hv2⟩ := not_subset.mp h2
          have hvS : v ∈ S3 := by by_contra h; exact hv2 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          exact Or.inl (Or.inr ⟨he, ⟨v, mem_inter.mpr ⟨hv1, hvS⟩⟩, ⟨u, mem_inter.mpr ⟨hu1, mem_sdiff.mpr ⟨mem_univ _, hu2⟩⟩⟩⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint E_in E_cross := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨w, hw⟩ := (mem_filter.mp h2).2.2
    exact (mem_sdiff.mp (mem_inter.mp hw).2).2 ((mem_filter.mp h1).2 (mem_inter.mp hw).1)
  have hd2 : Disjoint (E_in ∪ E_cross) E_R := disjoint_union_left.mpr
    ⟨disjoint_left.mpr fun e h1 h2 => by
       obtain ⟨w, hw⟩ := card_pos.mp (by rw [pair2 (mem_filter.mp h1).1]; decide : 0 < e.card)
       exact (mem_sdiff.mp ((mem_filter.mp h2).2 hw)).2 ((mem_filter.mp h1).2 hw),
     disjoint_left.mpr fun e h1 h2 => by
       obtain ⟨w, hw⟩ := (mem_filter.mp h1).2.1
       exact (mem_sdiff.mp ((mem_filter.mp h2).2 (mem_inter.mp hw).1)).2 (mem_inter.mp hw).2⟩
  have hcross1 (e : B) (he : e ∈ E_cross) : (e ∩ S3).card = 1 ∧ (e ∩ R).card = 1 := by
    have hsp : (e ∩ S3).card + (e ∩ R).card = 2 := by
      have hd : Disjoint (e ∩ S3) (e ∩ R) := disjoint_left.mpr fun w h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hu : (e ∩ S3) ∪ (e ∩ R) = e := by ext w; simp only [R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hu, pair2 (mem_filter.mp he).1]
    have h1 := card_pos.mpr (mem_filter.mp he).2.1
    have h2 := card_pos.mpr (mem_filter.mp he).2.2
    omega
  constructor
  · rw [hsum S3, hpart, sum_union hd2, sum_union hd1]
    have s1 : ∑ e ∈ E_in, (e ∩ S3).card = 2 * E_in.card := by
      calc _ = ∑ _e ∈ E_in, 2 := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2, pair2 (mem_filter.mp he).1]
        _ = 2 * E_in.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ e ∈ E_cross, (e ∩ S3).card = E_cross.card := by
      calc _ = ∑ _e ∈ E_cross, 1 := sum_congr rfl fun e he => (hcross1 e he).1
        _ = E_cross.card := by simp
    have s3 : ∑ e ∈ E_R, (e ∩ S3).card = 0 := sum_eq_zero fun e he => card_eq_zero.mpr <|
      eq_empty_iff_forall_notMem.mpr fun w hw => (mem_sdiff.mp ((mem_filter.mp he).2 (mem_inter.mp hw).1)).2 (mem_inter.mp hw).2
    rw [s1, s2, s3, add_zero]
  · rw [hsum R, hpart, sum_union hd2, sum_union hd1]
    have s1 : ∑ e ∈ E_in, (e ∩ R).card = 0 := sum_eq_zero fun e he => card_eq_zero.mpr <|
      eq_empty_iff_forall_notMem.mpr fun w hw => (mem_sdiff.mp (mem_inter.mp hw).2).2 ((mem_filter.mp he).2 (mem_inter.mp hw).1)
    have s2 : ∑ e ∈ E_cross, (e ∩ R).card = E_cross.card := by
      calc _ = ∑ _e ∈ E_cross, 1 := sum_congr rfl fun e he => (hcross1 e he).2
        _ = E_cross.card := by simp
    have s3 : ∑ e ∈ E_R, (e ∩ R).card = 2 * E_R.card := by
      calc _ = ∑ _e ∈ E_R, 2 := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2, pair2 (mem_filter.mp he).1]
        _ = 2 * E_R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [s1, s2, s3, zero_add]

set_option maxHeartbeats 1600000 in
/-- Main theorem: any (3, 2^6) 7-coloring with v9 in color 0 closes |Triples M| = 15. -/
theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro L M hC _ h7 _ h15 c v9 hc hv9 hv90 hc0 hcrest
  change ∀ v, pd M v ≤ 7 at h7
  change (Triples M).card = 15 at h15
  change td M v9 = 1 at hv9
  change ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 at hc0
  change ∀ i : I, i ≠ 0 → ((Triples M).attach.filter fun T => c T = i).card ≤ 2 at hcrest
  obtain ⟨hS2_le3, hhi_le2⟩ := low_td_le3 hC h7 h15 v9 hv9
  let S2 := univ.filter fun v : V => td M v ≤ 2
  change S2.card ≤ 3 at hS2_le3
  have hv9_nh : v9 ∉ high M := fun h => by have := (mem_filter.mp h).2; have := h7 v9; omega
  have hhi_prop (x : V) (hx : x ∈ high M) : td M x = 2 ∧ pd M x = 7 := by
    have := (mem_filter.mp hx).2; have := h7 x; have := d_bound hC x; omega
  obtain ⟨A, hA, hm, hcard⟩ := best c
  -- PART 1: ∀ x, rd M A x ≤ 5!
  have hdeg5 : ∀ x, rd M A x ≤ 5 := by
    intro x
    by_contra! hgt5
    have hrx_le7 : rd M A x ≤ 7 := by have := rd_add_ac hA x; have := h7 x; omega
    let Fx := (univ : Finset I) \ used c A x
    let Y := nb (remaining M A) x
    have hY_card : Y.card = rd M A x := nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x
    have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
    have hFx_card : Fx.card + (used c A x).card = 7 := by
      dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_le_univ (used c A x); rw [Fintype.card_fin] at this; omega
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    let TF := (Triples M).attach.filter fun T => c T ∈ Fx
    have hinc : Y.card * Fx.card ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
      have hpt (y : V) (hy : y ∈ Y) :
          Fx.card ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
        have hcov : Fx ⊆ ((TF.filter fun T => y ∈ T.1).image c) ∪ ((P.filter fun p => y ∈ p.1).image Prod.snd) := by
          intro i hi
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy)
          have hu := no_add hA hm hcard heP heN
          have hiy : i ∈ used c A y := (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          rcases mem_union.mp hiy with ht | hp
          · obtain ⟨T, hyT, hTi⟩ := mem_tc.mp ht
            exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hyT⟩, hTi⟩)
          · obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hp
            exact mem_union_right _ (mem_image.mpr ⟨p,
              mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hi, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩)
        exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      have hsum := sum_le_sum hpt
      rw [sum_const, smul_eq_mul, sum_add_distrib] at hsum
      have hsw1 : ∑ y ∈ Y, (TF.filter fun T => y ∈ T.1).card = ∑ T ∈ TF, (T.1 ∩ Y).card := by
        simp only [card_filter]; rw [Finset.sum_comm]
        refine sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
      have hsw2 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = ∑ p ∈ P, (p.1 ∩ Y).card := by
        simp only [card_filter]; rw [Finset.sum_comm]
        refine sum_congr rfl fun p _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hsw1, hsw2] at hsum; exact hsum
    -- Upper bound on TF.card: ≤ 2 * Fx.card + (if 0 ∈ Fx then 1 else 0)!
    have hTF_card : TF.card ≤ 2 * Fx.card + (if (0 : I) ∈ Fx then 1 else 0) := by
      have hby : TF.card = ∑ i ∈ Fx, ((Triples M).attach.filter fun T => c T = i).card := by
        have hu : TF = Fx.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
          ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
          exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
        rw [hu, card_biUnion]
        intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
        exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hby]
      by_cases h0 : (0 : I) ∈ Fx
      · rw [if_pos h0, ← add_sum_erase _ _ h0]
        have hrest : ∑ i ∈ Fx.erase 0, ((Triples M).attach.filter fun T => c T = i).card ≤ 2 * (Fx.erase 0).card := by
          calc _ ≤ ∑ _i ∈ Fx.erase 0, 2 := sum_le_sum fun i hi => hcrest i (mem_erase.mp hi).1
            _ = 2 * (Fx.erase 0).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h0c : ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 := hc0
        rw [card_erase_of_mem h0] at hrest
        have hpos : 1 ≤ Fx.card := card_pos.mpr ⟨0, h0⟩
        omega
      · rw [if_neg h0, add_zero]
        calc _ ≤ ∑ _i ∈ Fx, 2 := sum_le_sum fun i hi => hcrest i (fun h => h0 (h ▸ hi))
          _ = 2 * Fx.card := by rw [sum_const, smul_eq_mul, mul_comm]
    -- No edge of P has BOTH endpoints in Y!
    have hP_no_inY (p : Entry) (hp : p ∈ P) (y1 y2 : V) (hp1 : p.1 = {y1, y2})
        (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) : False := by
      obtain ⟨hpA, hiFx, _⟩ := mem_filter.mp hp
      have hp_pair : (({y1, y2} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
      have hp_pair' : (({y2, y1} : B), p.2) ∈ A := by rwa [pair_comm]
      have hry1 : 5 ≤ rd M A y1 := by have := swap_rd_le7 h7 hA hm (mem_nb.mp hy2) hp_pair' (mem_sdiff.mp hiFx).2; omega
      have hry2 : 5 ≤ rd M A y2 := by have := swap_rd_le7 h7 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiFx).2; omega
      have hrec := recolor_no_common_free7 h7 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiFx).2
      have hFx_y1 : Fx ⊆ used c A y1 := fun j hj => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy1)
        exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
      have hFx_y2 : Fx ⊆ used c A y2 := fun j hj => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy2)
        exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
      have hFx_ge4 : 4 ≤ Fx.card := by have := load_bound_nine hC h7 hc hA x; omega
      have hint4 : 4 ≤ (used c A y1 ∩ used c A y2).card := hFx_ge4.trans (card_le_card (subset_inter hFx_y1 hFx_y2))
      have hun := card_union_add_card_inter (used c A y1) (used c A y2)
      rw [hrec, card_univ, Fintype.card_fin] at hun
      have hly1 := load_bound_nine hC h7 hc hA y1; have hly2 := load_bound_nine hC h7 hc hA y2; omega
    -- Subcase A: rd M A x = 7!
    by_cases hrx7 : rd M A x = 7
    · have hFx_ge5 : 5 ≤ Fx.card := by
        have := rd_add_ac hA x; have := h7 x; have := d_bound hC x; have := used_card hc hA x; omega
      have hTF_le : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 6 * Fx.card + 1 := by
        have hby : ∑ T ∈ TF, (T.1 ∩ Y).card = ∑ i ∈ Fx, ∑ T ∈ (Triples M).attach.filter (fun T => c T = i), (T.1 ∩ Y).card := by
          rw [← sum_biUnion]
          · congr 1; ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
            exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
          · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
            exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [hby]
        by_cases h0 : (0 : I) ∈ Fx
        · rw [← add_sum_erase _ _ h0]
          have h0le7 : ∑ T ∈ (Triples M).attach.filter (fun T => c T = 0), (T.1 ∩ Y).card ≤ 7 := by
            have hdj : (((Triples M).attach.filter fun T => c T = 0) : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ Y := by
              intro T1 h1 T2 h2 h12; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
              exact hc T1 T2 h12 ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩⟩
                ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
            rw [← card_biUnion hdj]; exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (by omega)
          have hrest : ∑ i ∈ Fx.erase 0, ∑ T ∈ (Triples M).attach.filter (fun T => c T = i), (T.1 ∩ Y).card ≤ 6 * (Fx.erase 0).card := by
            calc _ ≤ ∑ _i ∈ Fx.erase 0, 6 := sum_le_sum fun i hi => by
                    calc _ ≤ ∑ _T ∈ (Triples M).attach.filter (fun T => c T = i), 3 := sum_le_sum fun T _ =>
                            (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
                      _ = 3 * ((Triples M).attach.filter (fun T => c T = i)).card := by rw [sum_const, smul_eq_mul, mul_comm]
                      _ ≤ 6 := by have := hcrest i (mem_erase.mp hi).1; omega
              _ = 6 * (Fx.erase 0).card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [card_erase_of_mem h0] at hrest; have hpos : 1 ≤ Fx.card := card_pos.mpr ⟨0, h0⟩; omega
        · calc _ ≤ ∑ _i ∈ Fx, 6 := sum_le_sum fun i hi => by
                  calc _ ≤ ∑ _T ∈ (Triples M).attach.filter (fun T => c T = i), 3 := sum_le_sum fun T _ =>
                          (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
                    _ = 3 * ((Triples M).attach.filter (fun T => c T = i)).card := by rw [sum_const, smul_eq_mul, mul_comm]
                    _ ≤ 6 := by have := hcrest i (fun h => h0 (h ▸ hi)); omega
            _ = 6 * Fx.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 6 * Fx.card + 1 := Nat.le_succ _
      have hP_le2 : ∑ p ∈ P, (p.1 ∩ Y).card ≤ 2 := by
        have hxS2 : x ∈ S2 := mem_filter.mpr ⟨mem_univ _, by have := rd_add_ac hA x; have := d_bound hC x; omega⟩
        let Hout := (S2.erase x) \ Y
        have hP_pt (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card ≤ (p.1 ∩ Hout).card := by
          obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hp
          obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
          obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
          have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrz6 : 6 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
          have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩⟩
          have hzS2 : z ∈ S2 := mem_filter.mpr ⟨mem_univ _, by have := rd_add_ac hA z; have := d_bound hC z; omega⟩
          have hzx : z ≠ x := fun h => (mem_sdiff.mp hiFx).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hp1, h]; simp, rfl⟩))
          have hz_nY : z ∉ Y := fun hzY => hP_no_inY p hp y z hp1 hyY hzY
          have h1 : (p.1 ∩ Y).card = 1 := by
            have heq : p.1 ∩ Y = {y} := by
              ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_nY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
            rw [heq, card_singleton]
          have hge1 : 1 ≤ (p.1 ∩ Hout).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨by rw [hp1]; simp, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzS2⟩, hz_nY⟩⟩⟩
          omega
        calc ∑ p ∈ P, (p.1 ∩ Y).card
            ≤ ∑ p ∈ P, (p.1 ∩ Hout).card := sum_le_sum hP_pt
          _ = ∑ z ∈ Hout, (P.filter fun p => z ∈ p.1).card := by
                have h2 (p : Entry) : (p.1 ∩ Hout).card = (Hout.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
                simp only [h2, card_filter]; rw [Finset.sum_comm]
          _ ≤ ∑ _z ∈ Hout, 1 := sum_le_sum fun z hz => by
                by_cases hpos : (P.filter fun p => z ∈ p.1).Nonempty
                · obtain ⟨p, hp⟩ := hpos
                  obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp (mem_filter.mp hp).1
                  obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
                  have hzp := (mem_filter.mp hp).2
                  have hzy : z ≠ y := fun h => (mem_sdiff.mp hz).2 (h ▸ hyY)
                  have hpyz : p.1 = {y, z} := (eq_of_subset_of_card_le
                    (insert_subset_iff.mpr ⟨hyp, singleton_subset_iff.mpr hzp⟩)
                    (by rw [card_pair hzy.symm, pair2 (hA.1 p hpA).1])).symm
                  have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hpyz ⊢; rwa [← hpyz]
                  have hrz6 : 6 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
                  have hle : (P.filter fun q => z ∈ q.1).card ≤ ac A z :=
                    card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
                  have := rd_add_ac hA z; have := h7 z; omega
                · rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]; omega
          _ = Hout.card := by simp
          _ ≤ (S2.erase x).card := card_le_card sdiff_subset
          _ ≤ 2 := by rw [card_erase_of_mem hxS2]; omega
      rw [hY_card, hrx7] at hinc; omega
    -- Subcase B: rd M A x = 6!
    · have hrx6 : rd M A x = 6 := by omega
      have hY6 : Y.card = 6 := by omega
      have hxS2 : x ∈ S2 := mem_filter.mpr ⟨mem_univ _, by have := rd_add_ac hA x; have := d_bound hC x; omega⟩
      let Z_out := (S2.erase x) \ Y
      have hZout_le2 : Z_out.card ≤ 2 := by
        have h1 : Z_out.card ≤ (S2.erase x).card := card_le_card sdiff_subset
        rw [card_erase_of_mem hxS2] at h1; omega
      -- Every p ∈ P has (p.1 ∩ Y).card = 1 and its other endpoint in Z_out with rd ≥ 5 (ac ≤ 2)!
      have hP_struct (p : Entry) (hp : p ∈ P) :
          (p.1 ∩ Y).card = 1 ∧ ∃ y ∈ Y, ∃ z ∈ Z_out, p.1 = {y, z} ∧ 5 ≤ rd M A z ∧ 1 ≤ ac A z := by
        obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hp
        obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
        obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
        have hrz5 : 5 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
        have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩⟩
        have hzS2 : z ∈ S2 := mem_filter.mpr ⟨mem_univ _, by have := rd_add_ac hA z; have := d_bound hC z; omega⟩
        have hzx : z ≠ x := fun h => (mem_sdiff.mp hiFx).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hp1, h]; simp, rfl⟩))
        have hz_nY : z ∉ Y := fun hzY => hP_no_inY p hp y z hp1 hyY hzY
        have hzZ : z ∈ Z_out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzS2⟩, hz_nY⟩
        have h1 : (p.1 ∩ Y).card = 1 := by
          have heq : p.1 ∩ Y = {y} := by
            ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_nY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
          rw [heq, card_singleton]
        exact ⟨h1, y, hyY, z, hzZ, hp1, hrz5, hacz1⟩
      have hP_sum_eq : ∑ p ∈ P, (p.1 ∩ Y).card = P.card := by
        calc _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => (hP_struct p hp).1
          _ = P.card := by simp
      have hP_le_Zout : P.card = ∑ z ∈ Z_out, (P.filter fun p => z ∈ p.1).card := by
        have h1 : P.card = ∑ p ∈ P, (p.1 ∩ Z_out).card := by
          calc P.card = ∑ _p ∈ P, 1 := by simp
            _ = ∑ p ∈ P, (p.1 ∩ Z_out).card := sum_congr rfl fun p hp => by
                  obtain ⟨_, y, hyY, z, hzZ, hp1, _, _⟩ := hP_struct p hp
                  have heq : p.1 ∩ Z_out = {z} := by
                    ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
                    exact ⟨fun ⟨h, hwZ⟩ => h.resolve_left (fun h' => (mem_sdiff.mp hwZ).2 (h' ▸ hyY)), fun h => ⟨Or.inr h, h ▸ hzZ⟩⟩
                  rw [heq, card_singleton]
        rw [h1]
        have h2 (p : Entry) : (p.1 ∩ Z_out).card = (Z_out.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
        simp only [h2, card_filter]; rw [Finset.sum_comm]
      have hPz_le2 (z : V) (hz : z ∈ Z_out) : (P.filter fun p => z ∈ p.1).card ≤ 2 ∧
          ((P.filter fun p => z ∈ p.1).Nonempty → 5 ≤ rd M A z ∧ (P.filter fun p => z ∈ p.1).card ≤ ac A z) := by
        have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
          card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
        by_cases hpos : (P.filter fun p => z ∈ p.1).Nonempty
        · obtain ⟨p, hp⟩ := hpos
          obtain ⟨_, y, hyY, z', _, hp1, hrz5, _⟩ := hP_struct p (mem_filter.mp hp).1
          have hzz' : z = z' := by
            have hzp := (mem_filter.mp hp).2; rw [hp1] at hzp
            exact (mem_insert.mp hzp).resolve_left (fun h => (mem_sdiff.mp hz).2 (h ▸ hyY)) |> mem_singleton.mp
          rw [← hzz'] at hrz5
          have := rd_add_ac hA z; have := h7 z
          exact ⟨by omega, fun _ => ⟨hrz5, hle_ac⟩⟩
        · refine ⟨?_, fun h => (hpos h).elim⟩
          rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]; omega
      have hP_le : P.card ≤ 2 * Z_out.card := by
        rw [hP_le_Zout]
        calc _ ≤ ∑ _z ∈ Z_out, 2 := sum_le_sum fun z hz => (hPz_le2 z hz).1
          _ = 2 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hTF_pair := pair_inc_bound hC TF Y
      have h62 : (6 : ℕ).choose 2 = 15 := by decide
      rw [hY6, h62] at hTF_pair
      have hTF_p : 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + 15 := hTF_pair.1
      have hFx_ge4 : 4 ≤ Fx.card := by have := load_bound_nine hC h7 hc hA x; omega
      have hFx_le6 : Fx.card ≤ 6 := by have := td_pos_of_full hC x; have := used_card hc hA x; omega
      rw [hY6, hP_sum_eq] at hinc
      have hif_le1 : (if (0 : I) ∈ Fx then 1 else 0) ≤ 1 := by split_ifs <;> omega
      -- Eliminate Fx.card ≥ 5, 0 ∉ Fx, or Z_out.card ≤ 1 in one line!
      by_cases hFx5 : 5 ≤ Fx.card
      · omega
      · have hFx4 : Fx.card = 4 := by omega
        by_cases h0Fx : (0 : I) ∈ Fx
        · rw [if_pos h0Fx] at hTF_card
          by_cases hZ2 : Z_out.card = 2
          · -- The ONLY tight case: Fx.card = 4, 0 ∈ Fx, Z_out.card = 2, P.card ∈ {3, 4}, ∑ TF ≤ 21!
            have hux3 : (used c A x).card = 3 := by omega
            have hxh : x ∈ high M := mem_filter.mpr ⟨mem_univ _, by have := used_card hc hA x; have := rd_add_ac hA x; omega⟩
            have hx_nv9 : x ≠ v9 := fun h => hv9_nh (h ▸ hxh)
            have hv9_S2 : v9 ∈ S2 := mem_filter.mpr ⟨mem_univ _, by omega⟩
            have hS2_3 : S2.card = 3 := by
              have h1 : Z_out.card ≤ (S2.erase x).card := card_le_card sdiff_subset
              rw [card_erase_of_mem hxS2] at h1; omega
            have hZout_eq : Z_out = S2.erase x := eq_of_subset_of_card_le sdiff_subset (by rw [card_erase_of_mem hxS2, hS2_3, hZ2])
            have hv9_Z : v9 ∈ Z_out := hZout_eq.symm ▸ mem_erase.mpr ⟨hx_nv9.symm, hv9_S2⟩
            obtain ⟨u, hu_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hv9_Z, hZ2] : (Z_out.erase v9).card = 1)
            have hu_er : u ∈ Z_out.erase v9 := hu_eq.symm ▸ mem_singleton_self u
            have hu_nv9 : u ≠ v9 := (mem_erase.mp hu_er).1
            have hu_Z : u ∈ Z_out := (mem_erase.mp hu_er).2
            have hu_nx : u ≠ x := (mem_erase.mp (hZout_eq ▸ hu_Z)).1
            have hu_S2 : u ∈ S2 := (mem_erase.mp (hZout_eq ▸ hu_Z)).2
            have hZ_pair : Z_out = {v9, u} := (eq_of_subset_of_card_le
              (by simp [insert_subset_iff, hv9_Z, hu_Z]) (by rw [card_pair hu_nv9.symm, hZ2])).symm
            have hS2_eq : S2 = {x, v9, u} := (eq_of_subset_of_card_le
              (by simp [insert_subset_iff, hxS2, hv9_S2, hu_S2])
              (by rw [card_insert_of_notMem (by simp [hx_nv9, hu_nx.symm]), card_pair hu_nv9.symm, hS2_3])).symm
            have hP_split : P.card = (P.filter fun p => v9 ∈ p.1).card + (P.filter fun p => u ∈ p.1).card := by
              rw [hP_le_Zout, hZ_pair, sum_pair hu_nv9.symm]
            have hP_ge3 : 3 ≤ P.card := by omega
            have hPv9_le2 := (hPz_le2 v9 hv9_Z).1
            have hPu_le2 := (hPz_le2 u hu_Z).1
            have hPv9_pos : (P.filter fun p => v9 ∈ p.1).Nonempty := card_pos.mp (by omega)
            have hPu_pos : (P.filter fun p => u ∈ p.1).Nonempty := card_pos.mp (by omega)
            have hrv9_5 := ((hPz_le2 v9 hv9_Z).2 hPv9_pos).1
            have hacv9_ge := ((hPz_le2 v9 hv9_Z).2 hPv9_pos).2
            have hru_5 := ((hPz_le2 u hu_Z).2 hPu_pos).1
            have hacu_ge := ((hPz_le2 u hu_Z).2 hPu_pos).2
            -- Set R9 := univ \ S2 (size 9): ∑_{v ∈ R9} td v ≥ 40, so ∑_{v ∈ R9} pd v ≤ 19!
            let R9 := (univ : B) \ S2
            have hR9_card : R9.card = 9 := by dsimp [R9]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS2_3]
            have hY_sub_R9 : Y ⊆ R9 := fun y hy => mem_sdiff.mpr ⟨mem_univ _, fun hyS => by
              rw [hS2_eq] at hyS; simp only [mem_insert, mem_singleton] at hyS
              rcases hyS with rfl | rfl | rfl
              · exact hxY hy
              · exact (mem_sdiff.mp hv9_Z).2 hy
              · exact (mem_sdiff.mp hu_Z).2 hy⟩
            have htd_S2 : ∑ w ∈ S2, td M w = 3 + td M u := by
              rw [hS2_eq, sum_insert (by simp [hx_nv9, hu_nx.symm]), sum_pair hu_nv9.symm, (hhi_prop x hxh).1, hv9]; omega
            have htd_u_le2 : td M u ≤ 2 := (mem_filter.mp hu_S2).2
            have htd_R9 : ∑ v ∈ R9, td M v + (3 + td M u) = 45 := by
              have hsp : ∑ v ∈ R9, td M v + ∑ w ∈ S2, td M w = ∑ v : V, td M v := sum_sdiff (subset_univ S2)
              rw [sum_td_all hC, h15, htd_S2] at hsp; exact hsp
            have hpd_R9_le : ∑ v ∈ R9, pd M v + 2 * ∑ v ∈ R9, td M v ≤ 99 := by
              rw [mul_sum, ← sum_add_distrib]
              calc _ ≤ ∑ _v ∈ R9, 11 := sum_le_sum fun v _ => d_bound hC v
                _ = 99 := by rw [sum_const, smul_eq_mul, hR9_card]
            -- Cut at S2 = {x, v9, u}: E_in has ≤ 2 edges (since x has ac A x = 1 and nb(rem) x = Y ⊆ R9)!
            obtain ⟨hcut_S2, hcut_R9⟩ := pair_degree_cut (M := M) S2
            let E_in := (Pairs M).filter fun e => e ⊆ S2
            let E_cross := (Pairs M).filter fun e => (e ∩ S2).Nonempty ∧ (e ∩ R9).Nonempty
            let E_R9 := (Pairs M).filter fun e => e ⊆ R9
            have hacx1 : ac A x = 1 := by have := (hhi_prop x hxh).2; have := rd_add_ac hA x; omega
            have hEin_x_le1 : (E_in.filter (x ∈ ·)).card ≤ 1 := by
              have hsub : E_in.filter (x ∈ ·) ⊆ (ai A x).image Prod.fst := fun e he => by
                have heP := (mem_filter.mp (mem_filter.mp he).1).1
                have heS2 := (mem_filter.mp (mem_filter.mp he).1).2
                have hxe := (mem_filter.mp he).2
                obtain ⟨w, hxw, rfl⟩ := ends (pair2 heP) hxe
                have hw_nY : w ∉ Y := fun hwY => (mem_sdiff.mp (hY_sub_R9 hwY)).2 (heS2 (by simp))
                have hnot_rem : ({x, w} : B) ∉ remaining M A := fun hr => hw_nY (mem_nb.mpr hr)
                have himg : ({x, w} : B) ∈ A.image Prod.fst := by by_contra h; exact hnot_rem (mem_sdiff.mpr ⟨heP, h⟩)
                obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
                exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩, hqf⟩
              exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hacx1))
            have hEin_nx_le1 : (E_in.filter (x ∉ ·)).card ≤ 1 := card_le_one.mpr fun e1 h1 e2 h2 => by
              have heq_e (e : B) (he : e ∈ E_in.filter (x ∉ ·)) : e = {v9, u} := by
                have heS := (mem_filter.mp (mem_filter.mp he).1).2
                have hnx := (mem_filter.mp he).2
                have hsub : e ⊆ {v9, u} := fun w hw => by
                  have hwS := heS hw; rw [hS2_eq] at hwS
                  exact (mem_insert.mp hwS).resolve_left (fun h => hnx (h ▸ hw))
                exact eq_of_subset_of_card_le hsub (by rw [card_pair hu_nv9.symm, pair2 (mem_filter.mp (mem_filter.mp he).1).1])
              rw [heq_e e1 h1, heq_e e2 h2]
            have hEin_le2 : E_in.card ≤ 2 := by
              have := card_filter_add_card_filter_not (s := E_in) (p := fun e => x ∈ e); omega
            have hpd_S2_eq : ∑ w ∈ S2, pd M w = 7 + pd M v9 + pd M u := by
              rw [hS2_eq, sum_insert (by simp [hx_nv9, hu_nx.symm]), sum_pair hu_nv9.symm, (hhi_prop x hxh).2]; omega
            -- Pick p1 = ({y1, v9}, i1) ∈ P_v9!
            obtain ⟨p1, hp1⟩ := hPv9_pos
            obtain ⟨_, y1, hy1Y, z1, _, hp1_eq, _, _⟩ := hP_struct p1 (mem_filter.mp hp1).1
            have hz1_eq : z1 = v9 := by
              have h := (mem_filter.mp hp1).2; rw [hp1_eq] at h
              exact ((mem_insert.mp h).resolve_left (fun h' => (mem_sdiff.mp hv9_Z).2 (h' ▸ hy1Y)) |> mem_singleton.mp).symm
            rw [hz1_eq] at hp1_eq
            have hp1A : p1 ∈ A := (mem_filter.mp (mem_filter.mp hp1).1).1
            have hp1Fx : p1.2 ∈ Fx := (mem_filter.mp (mem_filter.mp hp1).1).2.1
            have hp1_pair : (({y1, v9} : B), p1.2) ∈ A := by rcases p1 with ⟨e, i⟩; dsimp at hp1_eq ⊢; rwa [← hp1_eq]
            have hrec1 := recolor_no_common_free7 h7 hA hm (mem_nb.mp hy1Y) hp1_pair (mem_sdiff.mp hp1Fx).2
            have hFx_y1 : Fx ⊆ used c A y1 := fun j hj => by
              obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy1Y)
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
            have htc_v9_sub : tc c v9 ⊆ Fx := fun j hj => by
              obtain ⟨T, hv9T, hTj⟩ := mem_tc.mp hj
              rw [← hTj, hv90 T hv9T]; exact h0Fx
            have hy1_R9 : y1 ∈ R9 := hY_sub_R9 hy1Y
            have htd_y1_ge3 : 3 ≤ td M y1 := by
              by_contra! hlt; exact (mem_sdiff.mp hy1_R9).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
            -- Split on whether used c A v9 ⊆ Fx!
            by_cases hv9_sub : used c A v9 ⊆ Fx
            · -- Then used c A y1 = univ (size 7) -> td y1 = 3, pd y1 = 5 -> ≥ 2 edges of E_R9 -> ∑_{R9} pd ≥ 16 + 4 = 20 > 19!
              have hy1_full : used c A y1 = univ := by
                rw [← union_eq_left.mpr (hv9_sub.trans hFx_y1), hrec1]
              have hy1_u7 : (used c A y1).card = 7 := by rw [hy1_full, card_univ, Fintype.card_fin]
              have hy1_rd_pos : 1 ≤ rd M A y1 := card_pos.mpr ⟨{x, y1}, mem_filter.mpr ⟨mem_nb.mp hy1Y, by simp⟩⟩
              have hy1_lb := load_bound_nine hC h7 hc hA y1
              have hy1_uc := used_card hc hA y1; have hy1_rac := rd_add_ac hA y1; have hy1_db := d_bound hC y1
              have hy1_pd5 : pd M y1 = 5 := by omega
              have hER9_ge2 : 2 ≤ E_R9.card := by
                have hsub : ((nb (Pairs M) y1) \ S2).image (fun w => ({y1, w} : B)) ⊆ E_R9 := fun e he => by
                  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                  refine mem_filter.mpr ⟨mem_nb.mp (mem_sdiff.mp hw).1, ?_⟩
                  exact insert_subset_iff.mpr ⟨hy1_R9, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)⟩
                have hinj : Set.InjOn (fun w => ({y1, w} : B)) (((nb (Pairs M) y1) \ S2 : B) : Set V) := fun w1 hw1 w2 hw2 heq => by
                  dsimp only at heq
                  have hne1 : w1 ≠ y1 := (mem_pair_ne (mem_nb.mp (mem_sdiff.mp hw1).1)).symm
                  have h1in : w1 ∈ ({y1, w2} : B) := by rw [← heq]; simp
                  exact mem_singleton.mp ((mem_insert.mp h1in).resolve_left hne1)
                have hc' := card_le_card hsub
                rw [card_image_of_injOn hinj] at hc'
                have hsd := card_sdiff_add_card_inter (nb (Pairs M) y1) S2
                have hle3 : ((nb (Pairs M) y1) ∩ S2).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS2_3)
                have hnb : (nb (Pairs M) y1).card = pd M y1 := nb_card (E := Pairs M) (fun _ he => pair2 he) y1
                omega
              have hpd_v9 : 6 ≤ pd M v9 := by have := rd_add_ac hA v9; omega
              have hpd_u : 6 ≤ pd M u := by have := rd_add_ac hA u; omega
              have hpd_sum20 : 20 ≤ ∑ w ∈ S2, pd M w := by
                have := rd_add_ac hA v9; have := rd_add_ac hA u; omega
              change ∑ w ∈ S2, pd M w = 2 * E_in.card + E_cross.card at hcut_S2
              change ∑ v ∈ R9, pd M v = E_cross.card + 2 * E_R9.card at hcut_R9
              omega
            · -- ¬ (used c A v9 ⊆ Fx): v9 has an absorbed edge q0 with color j0 ∉ Fx!
              -- Thus ac A v9 = 2, |P_v9| = 1, |P_u| = 2, P.card = 3, ∑ TF = 21, pd v9 = 7, pd u = 7!
              obtain ⟨j0, hj0_v9, hj0_nFx⟩ := not_subset.mp hv9_sub
              have hj0_pc : j0 ∈ pc A v9 := (mem_union.mp hj0_v9).resolve_left (fun h => hj0_nFx (htc_v9_sub h))
              obtain ⟨q0, hq0A, hv9_q0, hq0_j0⟩ := mem_pc.mp hj0_pc
              have hq0_nP : q0 ∉ P.filter (fun p => v9 ∈ p.1) := fun h => hj0_nFx (hq0_j0 ▸ (mem_filter.mp (mem_filter.mp h).1).2.1)
              have hacv9_ge2 : (P.filter fun p => v9 ∈ p.1).card + 1 ≤ ac A v9 := by
                have hsub : insert q0 (P.filter fun p => v9 ∈ p.1) ⊆ ai A v9 := insert_subset_iff.mpr
                  ⟨mem_filter.mpr ⟨hq0A, hv9_q0⟩, fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩⟩
                have hc' := card_le_card hsub; rwa [card_insert_of_notMem hq0_nP] at hc'
              have hPv9_1 : (P.filter fun p => v9 ∈ p.1).card = 1 := by have := rd_add_ac hA v9; have := h7 v9; omega
              have hPu_2 : (P.filter fun p => u ∈ p.1).card = 2 := by omega
              have hacv9_2 : ac A v9 = 2 := by have := rd_add_ac hA v9; have := h7 v9; omega
              have hacu_2 : ac A u = 2 := by have := rd_add_ac hA u; have := h7 u; omega
              have hpd_v9_7 : pd M v9 = 7 := by have := rd_add_ac hA v9; have := h7 v9; omega
              have hpd_u_7 : pd M u = 7 := by have := rd_add_ac hA u; have := h7 u; omega
              have hTF_eq21 : ∑ T ∈ TF, (T.1 ∩ Y).card = 21 := by omega
              have hTF_9 : TF.card = 9 := by omega
              have hY_cov : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2 :=
                hTF_pair.2 (by rw [hTF_eq21, hTF_9])
              -- Every y ∈ Y has (TF.filter (fun T => y ∈ T.1)).card ≥ 3 (covers 5 pairs in Y, ≤ 2 per triple)!
              have hTF_deg3 (y : V) (hy : y ∈ Y) : 3 ≤ (TF.filter fun T => y ∈ T.1).card := by
                have hcov_y : Y.erase y ⊆ (TF.filter fun T => y ∈ T.1).biUnion fun T => (T.1 ∩ Y).erase y := fun w hw => by
                  have hwy : w ≠ y := (mem_erase.mp hw).1; have hwY := (mem_erase.mp hw).2
                  have hp_in : ({y, w} : B) ∈ TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) :=
                    hY_cov.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hy, hwY], card_pair hwy.symm⟩
                  obtain ⟨T, hT, hpT⟩ := mem_biUnion.mp hp_in
                  have hsub := (mem_powersetCard.mp hpT).1
                  exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, (mem_inter.mp (hsub (by simp))).1⟩,
                    mem_erase.mpr ⟨hwy, hsub (by simp)⟩⟩
                have hle := (card_le_card hcov_y).trans card_biUnion_le
                have hle2 : ∑ T ∈ TF.filter (fun T => y ∈ T.1), ((T.1 ∩ Y).erase y).card ≤ 2 * (TF.filter fun T => y ∈ T.1).card := by
                  calc _ ≤ ∑ _T ∈ TF.filter (fun T => y ∈ T.1), 2 := sum_le_sum fun T hT => by
                          have h1 : ((T.1 ∩ Y).erase y).card ≤ (T.1.erase y).card := card_le_card (erase_subset_erase y inter_subset_left)
                          rw [card_erase_of_mem (mem_filter.mp hT).2, h3_triples hC T.1 T.2] at h1; exact h1
                    _ = 2 * (TF.filter fun T => y ∈ T.1).card := by rw [sum_const, smul_eq_mul, mul_comm]
                rw [card_erase_of_mem hy, hY6] at hle; omega
              -- Count colors in used c A v9 (size 3): 0 ∈ Fx, p1.2 ∈ Fx, j0 ∉ Fx -> (used c A v9 \ Fx).card ≤ 1!
              have hv9_u3 : (used c A v9).card = 3 := by rw [used_card hc hA v9, hv9, hacv9_2]
              have hv9_out1 : (used c A v9 \ Fx).card ≤ 1 := by
                have h2in : ({(0 : I), p1.2} : Finset I) ⊆ used c A v9 ∩ Fx := by
                  have h0_v9 : (0 : I) ∈ used c A v9 := by
                    obtain ⟨t0, ht0⟩ := card_pos.mp (by change 0 < td M v9; omega : 0 < ((Triples M).filter (v9 ∈ ·)).card)
                    exact mem_union_left _ (mem_tc.mpr ⟨⟨t0, (mem_filter.mp ht0).1⟩, (mem_filter.mp ht0).2, hv90 _ (mem_filter.mp ht0).2⟩)
                  have hp1_v9 : p1.2 ∈ used c A v9 := mem_union_right _ (mem_pc.mpr ⟨_, hp1_pair, by simp, rfl⟩)
                  simp [insert_subset_iff, h0_v9, h0Fx, hp1_v9, hp1Fx]
                have h0_ne_p1 : (0 : I) ≠ p1.2 := fun h => by
                  obtain ⟨t0, ht0⟩ := card_pos.mp (by change 0 < td M v9; omega : 0 < ((Triples M).filter (v9 ∈ ·)).card)
                  have hdj := (hA.1 _ hp1_pair).2 ⟨t0, (mem_filter.mp ht0).1⟩ ((hv90 _ (mem_filter.mp ht0).2).trans h)
                  exact disjoint_left.mp hdj (mem_filter.mp ht0).2 (by simp)
                have hge2 : 2 ≤ (used c A v9 ∩ Fx).card := by
                  have := card_le_card h2in; rwa [card_pair h0_ne_p1] at this
                have := card_sdiff_add_card_inter (used c A v9) Fx; omega
              -- Therefore (used c A y1).card ≥ 6!
              have hy1_u6 : 6 ≤ (used c A y1).card := by
                have hsub : (univ : Finset I) \ (used c A v9 \ Fx) ⊆ used c A y1 := fun j hj => by
                  have hnot : ¬ (j ∈ used c A v9 ∧ j ∉ Fx) := by simpa [mem_sdiff] using (mem_sdiff.mp hj).2
                  by_cases hjFx : j ∈ Fx
                  · exact hFx_y1 hjFx
                  · exact (mem_union.mp (hrec1.symm ▸ mem_univ j)).resolve_right (fun h => hnot ⟨h, hjFx⟩)
                have hc' := card_le_card hsub
                rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hc'; omega
              have hy1_rd_pos : 1 ≤ rd M A y1 := card_pos.mpr ⟨{x, y1}, mem_filter.mpr ⟨mem_nb.mp hy1Y, by simp⟩⟩
              have hy1_uc := used_card hc hA y1; have hy1_rac := rd_add_ac hA y1; have hy1_db := d_bound hC y1
              change ∑ w ∈ S2, pd M w = 2 * E_in.card + E_cross.card at hcut_S2
              change ∑ v ∈ R9, pd M v = E_cross.card + 2 * E_R9.card at hcut_R9
              -- Check td M y1 = 3 vs td M y1 = 4!
              by_cases htdy1_3 : td M y1 = 3
              · -- td y1 = 3 -> ac y1 ≥ 3, pd y1 ∈ {4, 5}!
                have hy1_ER9 : pd M y1 - 3 ≤ E_R9.card := by
                  have hsub : ((nb (Pairs M) y1) \ S2).image (fun w => ({y1, w} : B)) ⊆ E_R9 := fun e he => by
                    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                    refine mem_filter.mpr ⟨mem_nb.mp (mem_sdiff.mp hw).1, ?_⟩
                    exact insert_subset_iff.mpr ⟨hy1_R9, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)⟩
                  have hinj : Set.InjOn (fun w => ({y1, w} : B)) (((nb (Pairs M) y1) \ S2 : B) : Set V) := fun w1 hw1 w2 hw2 heq => by
                    dsimp only at heq
                    have hne1 : w1 ≠ y1 := (mem_pair_ne (mem_nb.mp (mem_sdiff.mp hw1).1)).symm
                    have h1in : w1 ∈ ({y1, w2} : B) := by rw [← heq]; simp
                    exact mem_singleton.mp ((mem_insert.mp h1in).resolve_left hne1)
                  have hc' := card_le_card hsub; rw [card_image_of_injOn hinj] at hc'
                  have hsd := card_sdiff_add_card_inter (nb (Pairs M) y1) S2
                  have hle3 : ((nb (Pairs M) y1) ∩ S2).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS2_3)
                  have hnb : (nb (Pairs M) y1).card = pd M y1 := nb_card (E := Pairs M) (fun _ he => pair2 he) y1
                  omega
                by_cases hpd5 : pd M y1 = 5
                · omega
                · -- pd y1 = 4 -> pd y1 + 2 * td y1 = 10 -> ∑_{R9} pd ≤ 18, contradicting 17 + 2 = 19!
                  have hpd_R9_le18 : ∑ v ∈ R9, pd M v + 2 * ∑ v ∈ R9, td M v ≤ 98 := by
                    rw [mul_sum, ← sum_add_distrib, ← add_sum_erase _ _ hy1_R9]
                    have hrest : ∑ v ∈ R9.erase y1, (pd M v + 2 * td M v) ≤ 88 := by
                      calc _ ≤ ∑ _v ∈ R9.erase y1, 11 := sum_le_sum fun v _ => d_bound hC v
                        _ = 88 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hy1_R9, hR9_card]
                    omega
                  omega
              · -- td M y1 = 4, ac A y1 = 2, rd M A y1 = 1, pd M y1 = 3!
                have htdy1_4 : td M y1 = 4 := by omega
                have hacy1_2 : ac A y1 = 2 := by omega
                have hrdy1_1 : rd M A y1 = 1 := by omega
                have hpdy1_3 : pd M y1 = 3 := by omega
                -- Prove {u, y1} ∉ Pairs M!
                have hnot_uy1 : ({u, y1} : B) ∉ Pairs M := fun huy1P => by
                  by_cases hrem : ({u, y1} : B) ∈ remaining M A
                  · have hsub : ({x, u} : B) ⊆ nb (remaining M A) y1 :=
                      insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hy1Y),
                        singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hrem))⟩
                    have h := card_le_card hsub
                    rw [card_pair hu_nx.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y1] at h
                    change 2 ≤ rd M A y1 at h; omega
                  · have himg : ({u, y1} : B) ∈ A.image Prod.fst := by
                      by_contra h; exact hrem (mem_sdiff.mpr ⟨huy1P, h⟩)
                    obtain ⟨qu, hquA, hqu_fst⟩ := mem_image.mp himg
                    -- Could qu.2 ∈ Fx? NO, because y1 ALREADY uses 3 triples in TF (colors ⊆ Fx \ {p1.2}) + p1.2!
                    have hqu_nFx : qu.2 ∉ Fx := fun hquFx => by
                      have hne_p1 : qu ≠ p1 := fun h => by
                        have : u ∈ ({y1, v9} : B) := by rw [← hp1_eq, ← h, hqu_fst]; simp
                        rcases mem_insert.mp this with h' | h'
                        · exact (mem_sdiff.mp hu_Z).2 (h' ▸ hy1Y)
                        · exact hu_nv9 (mem_singleton.mp h')
                      have hqu_ne_p1c : qu.2 ≠ p1.2 := fun heq =>
                        disjoint_left.mp ((hA.2 qu hquA p1 hp1A hne_p1).2 heq)
                          (by rw [hqu_fst]; simp : y1 ∈ qu.1) (by rw [hp1_eq]; simp : y1 ∈ p1.1)
                      have hsub_c : ((TF.filter fun T => y1 ∈ T.1).image c) ⊆ (Fx.erase p1.2).erase qu.2 := fun j hj => by
                        obtain ⟨T, hT, rfl⟩ := mem_image.mp hj
                        have hTF_T := (mem_filter.mp hT).1; have hy1T := (mem_filter.mp hT).2
                        refine mem_erase.mpr ⟨fun h => disjoint_left.mp ((hA.1 qu hquA).2 T h) hy1T (by rw [hqu_fst]; simp),
                          mem_erase.mpr ⟨fun h => disjoint_left.mp ((hA.1 p1 hp1A).2 T h) hy1T (by rw [hp1_eq]; simp),
                            (mem_filter.mp hTF_T).2⟩⟩
                      have hinj_c : Set.InjOn c ((TF.filter fun T => y1 ∈ T.1 : Finset _) : Set _) := fun T1 h1 T2 h2 heq => by
                        by_contra hne
                        exact hc T1 T2 hne ⟨y1, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
                      have hc' := card_le_card hsub_c
                      rw [card_image_of_injOn hinj_c, card_erase_of_mem (mem_erase.mpr ⟨hqu_ne_p1c, hquFx⟩),
                          card_erase_of_mem hp1Fx, hFx4] at hc'
                      have h3 := hTF_deg3 y1 hy1Y; omega
                    -- Since qu.2 ∉ Fx, qu ∉ P_u (size 2), so ac A u ≥ 3, contradicting ac A u = 2!
                    have hqu_nPu : qu ∉ P.filter (fun p => u ∈ p.1) := fun h => hqu_nFx (mem_filter.mp (mem_filter.mp h).1).2.1
                    have hsub_u : insert qu (P.filter fun p => u ∈ p.1) ⊆ ai A u := insert_subset_iff.mpr
                      ⟨mem_filter.mpr ⟨hquA, by rw [hqu_fst]; simp⟩, fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩⟩
                    have hc' := card_le_card hsub_u; rw [card_insert_of_notMem hqu_nPu, hPu_2] at hc'
                    change 3 ≤ ac A u at hc'; omega
                -- Hence y1 has ≥ 1 edge in E_R9!
                have hER9_ge1 : 1 ≤ E_R9.card := by
                  have hsub : ((nb (Pairs M) y1) \ ({x, v9} : B)).image (fun w => ({y1, w} : B)) ⊆ E_R9 := fun e he => by
                    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                    have hwP := mem_nb.mp (mem_sdiff.mp hw).1
                    have hwn2 := (mem_sdiff.mp hw).2
                    have hw_R9 : w ∈ R9 := mem_sdiff.mpr ⟨mem_univ _, fun hwS => by
                      rw [hS2_eq] at hwS; simp only [mem_insert, mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · exact hwn2 (by simp)
                      · exact hwn2 (by simp)
                      · exact hnot_uy1 (by rw [pair_comm]; exact hwP)⟩
                    exact mem_filter.mpr ⟨hwP, insert_subset_iff.mpr ⟨hy1_R9, singleton_subset_iff.mpr hw_R9⟩⟩
                  have hpos : 0 < ((nb (Pairs M) y1) \ ({x, v9} : B)).card := by
                    have hsd := card_sdiff_add_card_inter (nb (Pairs M) y1) {x, v9}
                    have hle2 : ((nb (Pairs M) y1) ∩ {x, v9}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
                    have hnb : (nb (Pairs M) y1).card = pd M y1 := nb_card (E := Pairs M) (fun _ he => pair2 he) y1
                    omega
                  obtain ⟨w, hw⟩ := card_pos.mp hpos
                  exact card_pos.mpr ⟨{y1, w}, hsub (mem_image.mpr ⟨w, hw, rfl⟩)⟩
                -- Exact equality 19 = 19 forces E_R9.card = 1, E_in.card = 2, td u = 2, and ∀ v ∈ R9, pd v + 2 * td v = 11!
                have hER9_1 : E_R9.card = 1 := by omega
                have hEin_2 : E_in.card = 2 := by omega
                have hEin_x1 : (E_in.filter (x ∈ ·)).card = 1 := by
                  have := card_filter_add_card_filter_not (s := E_in) (p := fun e => x ∈ e); omega
                have hdb_eq (v : V) (hv : v ∈ R9) : pd M v + 2 * td M v = 11 := by
                  by_contra hne
                  have hlt : pd M v + 2 * td M v ≤ 10 := by have := d_bound hC v; omega
                  have hle98 : ∑ w ∈ R9, pd M w + 2 * ∑ w ∈ R9, td M w ≤ 98 := by
                    rw [mul_sum, ← sum_add_distrib, ← add_sum_erase _ _ hv]
                    have hrest : ∑ w ∈ R9.erase v, (pd M w + 2 * td M w) ≤ 88 := by
                      calc _ ≤ ∑ _w ∈ R9.erase v, 11 := sum_le_sum fun w _ => d_bound hC w
                        _ = 88 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hR9_card]
                    exact Nat.add_le_add hlt hrest
                  omega
                -- Extract the unique edge eR ∈ E_R9 (must contain y1, so has ONLY ONE other endpoint yR!)
                obtain ⟨eR, heR_eq⟩ := card_eq_one.mp hER9_1
                have heR_mem : eR ∈ E_R9 := heR_eq.symm ▸ mem_singleton_self eR
                have hy1_eR : y1 ∈ eR := by
                  have hpos : 0 < ((nb (Pairs M) y1) \ ({x, v9} : B)).card := by
                    have hsd := card_sdiff_add_card_inter (nb (Pairs M) y1) {x, v9}
                    have hle2 : ((nb (Pairs M) y1) ∩ {x, v9}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
                    have hnb : (nb (Pairs M) y1).card = pd M y1 := nb_card (E := Pairs M) (fun _ he => pair2 he) y1
                    omega
                  obtain ⟨w, hw⟩ := card_pos.mp hpos
                  have hwP := mem_nb.mp (mem_sdiff.mp hw).1
                  have hw_R9 : w ∈ R9 := mem_sdiff.mpr ⟨mem_univ _, fun hwS => by
                    rw [hS2_eq] at hwS; simp only [mem_insert, mem_singleton] at hwS
                    rcases hwS with rfl | rfl | rfl
                    · exact (mem_sdiff.mp hw).2 (by simp)
                    · exact (mem_sdiff.mp hw).2 (by simp)
                    · exact hnot_uy1 (by rw [pair_comm]; exact hwP)⟩
                  have hmem : ({y1, w} : B) ∈ E_R9 := mem_filter.mpr ⟨hwP, insert_subset_iff.mpr ⟨hy1_R9, singleton_subset_iff.mpr hw_R9⟩⟩
                  rw [heR_eq] at hmem; rw [← mem_singleton.mp hmem]; simp
                -- Pick the 2 edges of P_u: endpoints y2, y3 ∈ Y \ {y1}, at least one avoids eR!
                obtain ⟨pu1, pu2, hpu12, hPu_eq⟩ := card_eq_two.mp hPu_2
                have hpu1_m : pu1 ∈ P.filter (fun p => u ∈ p.1) := hPu_eq.symm ▸ by simp
                have hpu2_m : pu2 ∈ P.filter (fun p => u ∈ p.1) := hPu_eq.symm ▸ by simp
                obtain ⟨_, y2, hy2Y, z2, _, hpu1_eq, _, _⟩ := hP_struct pu1 (mem_filter.mp hpu1_m).1
                obtain ⟨_, y3, hy3Y, z3, _, hpu2_eq, _, _⟩ := hP_struct pu2 (mem_filter.mp hpu2_m).1
                have hz2_eq : z2 = u := by
                  have hm1 : u ∈ ({y2, z2} : B) := by rw [← hpu1_eq]; exact (mem_filter.mp hpu1_m).2
                  exact (mem_singleton.mp ((mem_insert.mp hm1).resolve_left (fun h => (mem_sdiff.mp hu_Z).2 (h ▸ hy2Y)))).symm
                have hz3_eq : z3 = u := by
                  have hm2 : u ∈ ({y3, z3} : B) := by rw [← hpu2_eq]; exact (mem_filter.mp hpu2_m).2
                  exact (mem_singleton.mp ((mem_insert.mp hm2).resolve_left (fun h => (mem_sdiff.mp hu_Z).2 (h ▸ hy3Y)))).symm
                rw [hz2_eq] at hpu1_eq; rw [hz3_eq] at hpu2_eq
                have hy23 : y2 ≠ y3 := fun h => (hA.2 pu1 (mem_filter.mp (mem_filter.mp hpu1_m).1).1 pu2 (mem_filter.mp (mem_filter.mp hpu2_m).1).1 hpu12).1
                  (hpu1_eq.trans (h ▸ hpu2_eq.symm))
                have hy2_ny1 : y2 ≠ y1 := fun h => hnot_uy1 (by rw [pair_comm, ← h, ← hpu1_eq]; exact (hA.1 pu1 (mem_filter.mp (mem_filter.mp hpu1_m).1).1).1)
                have hy3_ny1 : y3 ≠ y1 := fun h => hnot_uy1 (by rw [pair_comm, ← h, ← hpu2_eq]; exact (hA.1 pu2 (mem_filter.mp (mem_filter.mp hpu2_m).1).1).1)
                -- Since y1 ∈ eR and eR.card = 2, eR cannot contain BOTH y2 and y3!
                have hex_ys : ∃ ys ∈ Y, ys ≠ y1 ∧ ys ∉ eR ∧ ({ys, u} : B) ∈ A.image Prod.fst := by
                  by_cases h2 : y2 ∉ eR
                  · exact ⟨y2, hy2Y, hy2_ny1, h2, mem_image.mpr ⟨pu1, (mem_filter.mp (mem_filter.mp hpu1_m).1).1, hpu1_eq⟩⟩
                  · push Not at h2
                    have h3 : y3 ∉ eR := fun h3in => by
                      have hsub : ({y1, y2, y3} : B) ⊆ eR := by simp [insert_subset_iff, hy1_eR, h2, h3in]
                      have hc' := card_le_card hsub
                      rw [card_insert_of_notMem (by simp [hy2_ny1.symm, hy3_ny1.symm]), card_pair hy23, pair2 (mem_filter.mp heR_mem).1] at hc'; omega
                    exact ⟨y3, hy3Y, hy3_ny1, h3, mem_image.mpr ⟨pu2, (mem_filter.mp (mem_filter.mp hpu2_m).1).1, hpu2_eq⟩⟩
                obtain ⟨ys, hysY, hys_ny1, hys_neR, hys_u_img⟩ := hex_ys
                have hys_R9 : ys ∈ R9 := hY_sub_R9 hysY
                -- ys has ZERO edges inside R9 (since ys ∉ eR and E_R9 = {eR}), so pd M ys ≤ 3!
                have hys_nb_sub : nb (Pairs M) ys ⊆ S2 := fun w hw => by
                  by_contra hnot
                  have hmem : ({ys, w} : B) ∈ E_R9 := mem_filter.mpr ⟨mem_nb.mp hw,
                    insert_subset_iff.mpr ⟨hys_R9, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)⟩⟩
                  rw [heR_eq] at hmem; exact hys_neR (mem_singleton.mp hmem ▸ by simp)
                have hys_pd_le3 : pd M ys ≤ 3 := by
                  have h := card_le_card hys_nb_sub; rwa [nb_card (E := Pairs M) (fun _ he => pair2 he) ys, hS2_3] at h
                -- Also ys has {x, ys} ∈ rem and {ys, u} ∈ A, so pd M ys ≥ 2; with pd + 2*td = 11 -> pd ys = 3, td ys = 4!
                have hys_rd1 : 1 ≤ rd M A ys := card_pos.mpr ⟨{x, ys}, mem_filter.mpr ⟨mem_nb.mp hysY, by simp⟩⟩
                have hys_ac1 : 1 ≤ ac A ys := by
                  obtain ⟨q, hqA, hqf⟩ := mem_image.mp hys_u_img; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩⟩
                have hys_db := hdb_eq ys hys_R9
                have hys_rac := rd_add_ac hA ys
                have hys_pd3 : pd M ys = 3 := by omega
                have hys_td4 : td M ys = 4 := by omega
                have hys_nb_eq : nb (Pairs M) ys = S2 := eq_of_subset_of_card_le hys_nb_sub
                  (by have hnb : (nb (Pairs M) ys).card = pd M ys := nb_card (E := Pairs M) (fun _ he => pair2 he) ys; omega)
                have hv9_ys_P : ({v9, ys} : B) ∈ Pairs M := by
                  rw [pair_comm]; exact mem_nb.mp (hys_nb_eq.symm ▸ hv9_S2)
                -- Show {v9, ys} ∈ remaining M A! (Wait: v9's 2 absorbed edges are p1 = {y1, v9} and q0;
                -- if q0.1 = {v9, ys}, then q0.1 ≠ {x, v9} AND u's 2 absorbed edges are {y2, u}, {y3, u} ≠ {x, u},
                -- contradicting E_in.filter (x ∈ ·) = 1!)
                have hq0_not_v9ys : q0.1 ≠ {v9, ys} := fun hq0_ys => by
                  obtain ⟨ex, hex⟩ := card_pos.mp (by rw [hEin_x1]; decide : 0 < (E_in.filter (x ∈ ·)).card)
                  have hexP := (mem_filter.mp (mem_filter.mp hex).1).1
                  have hexS2 := (mem_filter.mp (mem_filter.mp hex).1).2
                  have hx_ex := (mem_filter.mp hex).2
                  obtain ⟨w, hxw, rfl⟩ := ends (pair2 hexP) hx_ex
                  have hw_nY : w ∉ Y := fun hwY => (mem_sdiff.mp (hY_sub_R9 hwY)).2 (hexS2 (by simp))
                  have himg : ({x, w} : B) ∈ A.image Prod.fst := by
                    by_contra h; exact hw_nY (mem_nb.mpr (mem_sdiff.mpr ⟨hexP, h⟩))
                  obtain ⟨qx, hqxA, hqx_fst⟩ := mem_image.mp himg
                  have hwS2 : w ∈ S2 := hexS2 (by simp)
                  rw [hS2_eq] at hwS2; simp only [mem_insert, mem_singleton] at hwS2
                  rcases hwS2 with hw | hw | hw
                  · exact hxw hw
                  · -- {x, v9} ∈ A: qx ∈ ai A v9 = {p1, q0}, impossible since x ∉ {y1, v9} and x ∉ {v9, ys}!
                    rw [hw] at hqx_fst
                    have hai_v9_eq : ai A v9 = {p1, q0} := (eq_of_subset_of_card_le
                      (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hp1A, by rw [hp1_eq]; simp⟩, singleton_subset_iff.mpr (mem_filter.mpr ⟨hq0A, hv9_q0⟩)⟩)
                      (by rw [card_pair (fun (h : p1 = q0) => hq0_nP (h ▸ hp1))]; change ac A v9 ≤ 2; omega)).symm
                    have hqx_in : qx ∈ ({p1, q0} : Assign) := hai_v9_eq ▸ mem_filter.mpr ⟨hqxA, by rw [hqx_fst]; simp⟩
                    rcases mem_insert.mp hqx_in with rfl | hq0'
                    · have : x ∈ ({y1, v9} : B) := by rw [← hp1_eq, hqx_fst]; simp
                      rcases mem_insert.mp this with h' | h'; exact hxY (h' ▸ hy1Y); exact hx_nv9 (mem_singleton.mp h')
                    · rw [mem_singleton.mp hq0'] at hqx_fst
                      have : x ∈ ({v9, ys} : B) := by rw [← hq0_ys, hqx_fst]; simp
                      rcases mem_insert.mp this with h' | h'; exact hx_nv9 h'; exact hxY (mem_singleton.mp h' ▸ hysY)
                  · -- {x, u} ∈ A: qx ∈ ai A u = {pu1, pu2}, impossible since x ∉ {y2, u} and x ∉ {y3, u}!
                    rw [hw] at hqx_fst
                    have hai_u_eq : ai A u = {pu1, pu2} := (eq_of_subset_of_card_le
                      (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hpu1_m).1).1, by rw [hpu1_eq]; simp⟩,
                        singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hpu2_m).1).1, by rw [hpu2_eq]; simp⟩)⟩)
                      (by rw [card_pair hpu12]; change ac A u ≤ 2; omega)).symm
                    have hqx_in : qx ∈ ({pu1, pu2} : Assign) := hai_u_eq ▸ mem_filter.mpr ⟨hqxA, by rw [hqx_fst]; simp⟩
                    rcases mem_insert.mp hqx_in with rfl | hpu2'
                    · have : x ∈ ({y2, u} : B) := by rw [← hpu1_eq, hqx_fst]; simp
                      rcases mem_insert.mp this with h' | h'; exact hxY (h' ▸ hy2Y); exact hu_nx (mem_singleton.mp h').symm
                    · rw [mem_singleton.mp hpu2'] at hqx_fst
                      have : x ∈ ({y3, u} : B) := by rw [← hpu2_eq, hqx_fst]; simp
                      rcases mem_insert.mp this with h' | h'; exact hxY (h' ▸ hy3Y); exact hu_nx (mem_singleton.mp h').symm
                have hv9_ys_rem : ({v9, ys} : B) ∈ remaining M A := by
                  refine mem_sdiff.mpr ⟨hv9_ys_P, fun himg => ?_⟩
                  obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
                  have hai_v9_eq : ai A v9 = {p1, q0} := (eq_of_subset_of_card_le
                    (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hp1A, by rw [hp1_eq]; simp⟩, singleton_subset_iff.mpr (mem_filter.mpr ⟨hq0A, hv9_q0⟩)⟩)
                    (by rw [card_pair (fun (h : p1 = q0) => hq0_nP (h ▸ hp1))]; change ac A v9 ≤ 2; omega)).symm
                  have hq_in : q ∈ ({p1, q0} : Assign) := hai_v9_eq ▸ mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩
                  rcases mem_insert.mp hq_in with rfl | hq0'
                  · have : ys ∈ ({y1, v9} : B) := by rw [← hp1_eq, hqf]; simp
                    rcases mem_insert.mp this with h' | h'; exact hys_ny1 h'; exact (mem_sdiff.mp hv9_Z).2 (mem_singleton.mp h' ▸ hysY)
                  · exact hq0_not_v9ys (mem_singleton.mp hq0' ▸ hqf)
                -- Now rd M A ys ≥ 2 ({x, ys} and {v9, ys} ∈ rem) -> ac A ys = 1 -> |used ys| = 5!
                -- And Fx ⊆ used ys, |used v9 \ Fx| ≤ 1 -> |used v9 ∪ used ys| ≤ 5 + 1 = 6 < 7, contradicting no_add!
                have hys_rd2 : 2 ≤ rd M A ys := by
                  have hsub : ({x, v9} : B) ⊆ nb (remaining M A) ys :=
                    insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hysY),
                      singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hv9_ys_rem))⟩
                  have h := card_le_card hsub
                  rwa [card_pair hx_nv9, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) ys] at h
                have hys_ac1' : ac A ys = 1 := by omega
                have hys_u5 : (used c A ys).card = 5 := by rw [used_card hc hA ys, hys_td4, hys_ac1']
                have hFx_ys : Fx ⊆ used c A ys := fun j hj => by
                  obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hysY)
                  exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
                obtain ⟨heP, heN⟩ := mem_sdiff.mp hv9_ys_rem
                have hun7 := no_add hA hm hcard heP heN
                have hsub_u : used c A v9 ∪ used c A ys ⊆ (used c A v9 \ Fx) ∪ used c A ys :=
                  union_subset (fun j hj => by by_cases h : j ∈ Fx; exact mem_union_right _ (hFx_ys h); exact mem_union_left _ (mem_sdiff.mpr ⟨hj, h⟩))
                    subset_union_right
                have hc7 := (card_le_card hsub_u).trans (card_union_le _ _)
                rw [hun7, card_univ, Fintype.card_fin, hys_u5] at hc7; omega
          · omega
        · rw [if_neg h0Fx] at hTF_card; omega
  -- PART 2: 5-line ForestOn using |high M| ≤ 2!
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    have hload_le4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u ≤ 4 := by
      have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have := rd_add_ac hA u; have := h7 u; have := d_bound hC u; change td M u + (pd M u - 5) ≤ 4; omega
    have hload_eq4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u = 4 ↔ u ∈ high M := by
      have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have := rd_add_ac hA u; have := h7 u; have := d_bound hC u
      change td M u + (pd M u - 5) = 4 ↔ u ∈ univ.filter fun x => 9 ≤ pd M x + td M x
      simp only [mem_filter, mem_univ, true_and]; omega
    have hWge3 : 3 ≤ W.card := by
      obtain ⟨u, hu⟩ := hWne
      obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by have := hdeg2 u hu; omega :
        1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
      obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
      obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
      obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
      have hv12 : v1 ≠ v2 := fun h => h12 (he1_eq.trans (h ▸ he2_eq.symm))
      have hv1W : v1 ∈ W := he1W (by rw [he1_eq]; simp)
      have hv2W : v2 ∈ W := he2W (by rw [he2_eq]; simp)
      have h := card_le_card (show ({u, v1, v2} : B) ⊆ W by simp [insert_subset_iff, hu, hv1W, hv2W])
      rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at h; exact h
    obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ high M := by
      by_contra! hall; have := card_le_card hall; omega
    obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by have := hdeg2 v0 hv0W; omega :
      1 < ((HardEdges M (remaining M A) 7).filter fun e => v0 ∈ e ∧ e ⊆ W).card)
    obtain ⟨he1H, hv1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hv2, he2W⟩ := mem_filter.mp he2
    obtain ⟨h1, hv0h1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hv1
    obtain ⟨h2, hv0h2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hv2
    have hh12 : h1 ≠ h2 := fun h => he12 (he1_eq.trans (h ▸ he2_eq.symm))
    have hh1W : h1 ∈ W := he1W (by rw [he1_eq]; simp); have hh2W : h2 ∈ W := he2W (by rw [he2_eq]; simp)
    have hrem1 : ({v0, h1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
    have hrem2 : ({v0, h2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
    have hv0_load3 : Load M (12 - 7) v0 = 3 ∧ h1 ∈ high M ∧ h2 ∈ high M := by
      have hlv : Load M (12 - 7) v0 ≤ 3 := by have := hload_le4 v0 hv0W; have := (hload_eq4 v0 hv0W).not.mpr hv0_nh; omega
      have h7_1 := (mem_filter.mp he1H).2; rw [he1_eq, sum_pair hv0h1.symm] at h7_1
      have h7_2 := (mem_filter.mp he2H).2; rw [he2_eq, sum_pair hv0h2.symm] at h7_2
      have h14 := hload_le4 h1 hh1W; have h24 := hload_le4 h2 hh2W
      exact ⟨by omega, (hload_eq4 h1 hh1W).mp (by omega), (hload_eq4 h2 hh2W).mp (by omega)⟩
    have hhi_eq : high M = {h1, h2} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hv0_load3.2.1, hv0_load3.2.2]) (by rw [card_pair hh12]; exact hhi_le2)).symm
    have huv0 : (used c A v0).card = 3 := by
      have := hv0_load3.1; change td M v0 + (pd M v0 - 5) = 3 at this
      have := rd_add_ac hA v0; have h5 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2; rw [used_card hc hA v0]; omega
    have htdv0 : td M v0 ≤ 3 := by have := hv0_load3.1; change td M v0 + (pd M v0 - 5) = 3 at this; omega
    have hh_used (h : V) (hhW : h ∈ W) (hhh : h ∈ high M) (hrem : ({v0, h} : B) ∈ remaining M A) :
        ac A h = 2 ∧ used c A h = univ \ used c A v0 := by
      have hrh : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
      have := (hhi_prop h hhh).1; have := (hhi_prop h hhh).2; have := rd_add_ac hA h; have huc := used_card hc hA h
      obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
      have hu := no_add hA hm hcard heP heN
      have hdj : Disjoint (used c A v0) (used c A h) := by
        have hc' := card_union_add_card_inter (used c A v0) (used c A h)
        rw [hu, card_univ, Fintype.card_fin, huv0] at hc'
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      refine ⟨by omega, ?_⟩
      ext i; simp only [mem_sdiff, mem_univ, true_and]
      exact ⟨fun hi hv => disjoint_left.mp hdj hv hi, fun hnv => (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnv⟩
    obtain ⟨hac1, hu1⟩ := hh_used h1 hh1W hv0_load3.2.1 hrem1
    obtain ⟨hac2, hu2⟩ := hh_used h2 hh2W hv0_load3.2.2 hrem2
    have hmate (h : V) (hrem : ({v0, h} : B) ∈ remaining M A) (hac : ac A h = 2) (hu : used c A h = univ \ used c A v0) :
        ∃ Z : B, Z.card = 2 ∧ ∀ z ∈ Z, (∃ i, (({h, z} : B), i) ∈ A) ∧ rd M A z ≥ 4 ∧ td M z ≤ 3 ∧
          used c A v0 ⊆ used c A z ∧ z ≠ v0 ∧ z ≠ h1 ∧ z ≠ h2 := by
      obtain ⟨q1, q2, hq12, hai⟩ := card_eq_two.mp hac
      have hq1_ai : q1 ∈ ai A h := hai.symm ▸ by simp
      have hq2_ai : q2 ∈ ai A h := hai.symm ▸ by simp
      obtain ⟨z1, _, hq1_eq⟩ := ends (pair2 (hA.1 q1 (mem_filter.mp hq1_ai).1).1) (mem_filter.mp hq1_ai).2
      obtain ⟨z2, _, hq2_eq⟩ := ends (pair2 (hA.1 q2 (mem_filter.mp hq2_ai).1).1) (mem_filter.mp hq2_ai).2
      have hz12 : z1 ≠ z2 := fun h' => (hA.2 q1 (mem_filter.mp hq1_ai).1 q2 (mem_filter.mp hq2_ai).1 hq12).1 (hq1_eq.trans (h' ▸ hq2_eq.symm))
      refine ⟨{z1, z2}, card_pair hz12, fun z hz => ?_⟩
      obtain ⟨q, hq_ai, hq_eq⟩ : ∃ q ∈ ai A h, q.1 = {h, z} :=
        (mem_insert.mp hz).elim (fun h' => ⟨q1, hq1_ai, h' ▸ hq1_eq⟩) (fun h' => ⟨q2, hq2_ai, mem_singleton.mp h' ▸ hq2_eq⟩)
      have hq_pair : (({h, z} : B), q.2) ∈ A := by
        have hqA := (mem_filter.mp hq_ai).1
        rcases q with ⟨e, i⟩; dsimp at hq_eq ⊢; rwa [← hq_eq]
      have hi_nv : q.2 ∉ used c A v0 := by have : q.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hq_pair, by simp, rfl⟩); rw [hu] at this; exact (mem_sdiff.mp this).2
      have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm hrem hq_pair hi_nv; have h5 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2; omega
      have hrec := recolor_no_common_free7 h7 hA hm hrem hq_pair hi_nv
      have hv_sub : used c A v0 ⊆ used c A z := fun j hj => (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left (by rw [hu]; simp [hj])
      have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hq_pair, by simp⟩⟩
      have htdz3 : td M z ≤ 3 := by have := rd_add_ac hA z; have := d_bound hC z; omega
      have hzv0 : z ≠ v0 := fun h' => (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hq_pair, by rw [h', pair_comm]⟩)
      have hzh1 : z ≠ h1 := fun h' => by obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (used c A v0).card); have h1j := hv_sub hj; rw [h', hu1] at h1j; exact (mem_sdiff.mp h1j).2 hj
      have hzh2 : z ≠ h2 := fun h' => by obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (used c A v0).card); have h2j := hv_sub hj; rw [h', hu2] at h2j; exact (mem_sdiff.mp h2j).2 hj
      exact ⟨⟨q.2, hq_pair⟩, hrz4, htdz3, hv_sub, hzv0, hzh1, hzh2⟩
    obtain ⟨Z12, hZ12_c, hZ12⟩ := hmate h1 hrem1 hac1 hu1
    obtain ⟨Z34, hZ34_c, hZ34⟩ := hmate h2 hrem2 hac2 hu2
    -- Disjoint Z12 Z34 (since any z ∈ Z12 ∩ Z34 has |used z| ≥ 5, rd z ≥ 4 -> z ∈ high M = {h1, h2}, impossible)!
    have hZdj : Disjoint Z12 Z34 := disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨⟨i1, hi1⟩, hrz4, _, hv_sub, _, hzh1, hzh2⟩ := hZ12 z hz1
      obtain ⟨⟨i2, hi2⟩, _, _, _, _, _, _⟩ := hZ34 z hz2
      have hi1_nv : i1 ∉ used c A v0 := by have : i1 ∈ used c A h1 := mem_union_right _ (mem_pc.mpr ⟨_, hi1, by simp, rfl⟩); rw [hu1] at this; exact (mem_sdiff.mp this).2
      have hi2_nv : i2 ∉ used c A v0 := by have : i2 ∈ used c A h2 := mem_union_right _ (mem_pc.mpr ⟨_, hi2, by simp, rfl⟩); rw [hu2] at this; exact (mem_sdiff.mp this).2
      have hi12 : i1 ≠ i2 := fun heq => by
        have hne : (({h1, z} : B), i1) ≠ (({h2, z} : B), i2) := fun h => by
          have hfst : ({h1, z} : B) = ({h2, z} : B) := congrArg Prod.fst h
          have : h1 ∈ ({h2, z} : B) := by rw [← hfst]; simp
          rcases mem_insert.mp this with h' | h'; exact hh12 h'; exact hzh1 (mem_singleton.mp h').symm
        exact disjoint_left.mp ((hA.2 _ hi1 _ hi2 hne).2 heq) (by simp : z ∈ ({h1, z} : B)) (by simp : z ∈ ({h2, z} : B))
      have huz5 : 5 ≤ (used c A z).card := by
        have hsub : insert i1 (insert i2 (used c A v0)) ⊆ used c A z :=
          insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hi1, by simp, rfl⟩),
            insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hi2, by simp, rfl⟩), hv_sub⟩⟩
        have hc' := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hi12, hi1_nv]), card_insert_of_notMem hi2_nv, huv0] at hc'; exact hc'
      have hzh : z ∈ high M := mem_filter.mpr ⟨mem_univ _, by have := used_card hc hA z; have := rd_add_ac hA z; omega⟩
      rw [hhi_eq] at hzh; rcases mem_insert.mp hzh with rfl | h'
      · exact hzh1 rfl
      · exact hzh2 (mem_singleton.mp h')
    -- Sum of td M over univ: {h1, h2} (4) + {v0} ∪ Z12 ∪ Z34 (≤ 15) + 5 others (≤ 25) = 44 < 45!
    let H := ({h1, h2} : B)
    let L3 := insert v0 (Z12 ∪ Z34)
    have hH2 : H.card = 2 := card_pair hh12
    have hL3_5 : L3.card = 5 := by
      have hv0_n : v0 ∉ Z12 ∪ Z34 := fun h => (mem_union.mp h).elim (fun h1' => (hZ12 v0 h1').2.2.2.2.1 rfl) (fun h2' => (hZ34 v0 h2').2.2.2.2.1 rfl)
      rw [card_insert_of_notMem hv0_n, card_union_of_disjoint hZdj, hZ12_c, hZ34_c]
    have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
      rcases mem_insert.mp hzL with rfl | hzU
      · rcases mem_insert.mp hzH with h | h; exact hv0h1 h.symm; exact hv0h2 (mem_singleton.mp h).symm
      · rcases mem_union.mp hzU with h1' | h2'
        · rcases mem_insert.mp hzH with h | h; exact (hZ12 _ h1').2.2.2.2.2.1 h; exact (hZ12 _ h1').2.2.2.2.2.2 (mem_singleton.mp h)
        · rcases mem_insert.mp hzH with h | h; exact (hZ34 _ h2').2.2.2.2.2.1 h; exact (hZ34 _ h2').2.2.2.2.2.2 (mem_singleton.mp h)
    have htot := sum_td_all hC; rw [h15] at htot
    have hsum44 : ∑ v : V, td M v ≤ 44 := by
      have hsp1 : ∑ v ∈ univ \ (H ∪ L3), td M v + ∑ v ∈ H ∪ L3, td M v = ∑ v : V, td M v := sum_sdiff (subset_univ _)
      have h1 : ∑ v ∈ H, td M v = 4 := by
        rw [show H = {h1, h2} from rfl, sum_pair hh12, (hhi_prop h1 hv0_load3.2.1).1, (hhi_prop h2 hv0_load3.2.2).1]
      have h2 : ∑ v ∈ L3, td M v ≤ 15 := by
        calc _ ≤ ∑ _v ∈ L3, 3 := sum_le_sum fun v hv =>
                (mem_insert.mp hv).elim (fun h => h ▸ htdv0) (fun hu => (mem_union.mp hu).elim (fun h => (hZ12 v h).2.2.1) (fun h => (hZ34 v h).2.2.1))
          _ = 15 := by rw [sum_const, smul_eq_mul, hL3_5]
      have h3 : ∑ v ∈ univ \ (H ∪ L3), td M v ≤ 25 := by
        calc _ ≤ ∑ _v ∈ univ \ (H ∪ L3), 5 := sum_le_sum fun v _ => td_le_5 hC v
          _ = 5 * ((univ : B) \ (H ∪ L3)).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 25 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdHL3, hH2, hL3_5]
      rw [sum_union hdHL3] at hsp1; omega
    omega
  refine ⟨7, by decide, c, classes A, hc, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn; exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn; apply disjoint_left.mpr; intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]; exact hdeg5 x
  · change ForestOn (HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 7)
      (Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 5)
    rw [absorbed_eq]; exact hforest

end E19T15Cert

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  E19T15Cert.solution
