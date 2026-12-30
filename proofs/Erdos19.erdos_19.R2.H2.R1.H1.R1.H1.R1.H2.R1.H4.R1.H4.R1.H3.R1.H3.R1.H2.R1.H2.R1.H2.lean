import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Proof of H3.R1.H2.R1.H2.R1.H2: any (3, 2^6) 7-coloring of a 15-triple core
(with max pair degree 8 and a triple-degree-1 vertex in color 0) yields a MatchCertificate. -/

open Finset
open scoped Classical

namespace E19T15Cert8

open private Core PairDegree Pairs Triples Paint Proper Compatible Seed MatchCertificate
  Linear Load Tight HardEdges ForestOn
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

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

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine
  Compatible Compatible.mk Absorbed Seed Seed.mk Load Tight HardEdges ForestOn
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

private def weight (M : S) (A : Assign) (x : V) := 64 - rd M A x ^ 2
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
    (h8 : ∀ w, pd M w ≤ 8) (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hxz : x ≠ z) (hx : rd M D x + 1 = rd M A x)
    (hz : rd M D z = rd M A z + 1)
    (hr : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    (score M D ≤ score M A → rd M A x ≤ rd M A z + 1) ∧
      (rd M A x = rd M A z + 1 → score M D = score M A) := by
  have hcap (G : Assign) (hG : Valid c G) (w : V) : rd M G w ^ 2 ≤ 64 := by
    have h : rd M G w + ac G w = pd M w := residual_split hG w
    exact Nat.pow_le_pow_left (show rd M G w ≤ 8 by have := h8 w; omega) _
  have h := score_swap (M := M) hxz hr
  simp only [weight] at h
  have h₁ := hcap A hA x
  have h₂ := hcap A hA z
  have h₃ := hcap D hD x
  have h₄ := hcap D hD z
  have ha : rd M A x ^ 2 = rd M D x ^ 2 + 2 * rd M D x + 1 := by rw [← hx]; ring
  have hb : rd M D z ^ 2 = rd M A z ^ 2 + 2 * rd M A z + 1 := by rw [hz]; ring
  exact ⟨by omega, by omega⟩
private lemma td_pos_of_full {L M : S} (hC : Core L M) (v : V) : 1 ≤ td M v := by
  have hfull : (Triples M).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have htr : Triples M = Triples L := Core.triples hC
    rw [htr, Core.full hC, card_univ, Fintype.card_fin]
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hfull.symm ▸ mem_univ v)
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩

private lemma td_le_5 {L M : S} (hC : Core L M) (v : V) : td M v ≤ 5 := by
  have := d_bound hC v; omega

private lemma td_v9_eq1 {L M : S} (hC : Core L M) : ∃ v9 : V, td M v9 = 1 := by
  obtain ⟨v9, hv9L⟩ := Core.degreeNine hC
  have hLd := Ldegree hC v9
  have hpL : pd L v9 = 9 := by
    change ((L.filter fun e => e.card = 2).filter fun e => v9 ∈ e).card = 9
    have heq : (L.filter fun e => e.card = 2).filter (fun e => v9 ∈ e) =
        L.filter fun e => e.card = 2 ∧ v9 ∈ e := by ext e; simp only [mem_filter]; tauto
    rw [heq, hv9L]
  exact ⟨v9, by omega⟩

private lemma h3_triples {L M : S} (hC : Core L M) : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
  have hge := (mem_filter.mp ha).2
  have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
  omega

private lemma hlin_triples {L M : S} (hC : Core L M) : Linear (Triples M) := fun a ha b hb =>
  Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)

private lemma sum_td_all {L M : S} (hC : Core L M) : ∑ v : V, td M v = 3 * (Triples M).card := by
  have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, PairDegree, card_filter]; rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3_triples hC a ha]
    _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma rd_add_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := residual_split hA x

private lemma pd_add_td_le_9 {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8) (x : V) :
    pd M x + td M x ≤ 9 := by
  have := h8 x; have := d_bound hC x; have := td_pos_of_full hC x; omega

private lemma load_bound_nine {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A) (x : V) :
    (used c A x).card + rd M A x ≤ 9 := by
  rw [used_card hc hA]
  have h₁ := residual_split hA x
  have h₂ := pd_add_td_le_9 hC h8 x
  change rd M A x + ac A x = pd M x at h₁
  omega

private lemma edge_bound_nine {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A) : rd M A x + rd M A y ≤ 11 := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp he
  have := no_add_gt hfull hp hf
  have := load_bound_nine hC h8 hc hA x
  have := load_bound_nine hC h8 hc hA y
  omega

private lemma swap_rd_le7 {M : S} (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    rd M A x ≤ rd M A z + 1 := by
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne heP
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
  have hD : Valid c D := swap_valid hA hp hix heP heN
  obtain ⟨_, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp heN
  obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
  exact (score_transfer h8 hA hD hxz hxD hzD hrD).1 (hm D hD)

set_option maxHeartbeats 1600000 in
private lemma recolor_no_common_free7 {M : S} (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j : I, j ∉ used c A y ∪ used c A z := by
    by_contra! hall
    exact hne (eq_univ_iff_forall.mpr hall)
  have hjy : j ∉ used c A y := fun h => hj (mem_union_left _ h)
  have hjz : j ∉ used c A z := fun h => hj (mem_union_right _ h)
  have hij : i ≠ j := fun h => hjy (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne heP
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let A1 := A.erase (({y, z} : B), i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnot1 : ({y, z} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    exact (hA.2 q (mem_erase.mp hq).2 _ hp (mem_erase.mp hq).1).1 hq1
  let A2 := insert (({y, z} : B), j) A1
  have hA2 : Valid c A2 := valid_ins hA1 (hA.1 _ hp).1 hnot1 fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact fun h => hjy (used_sub (erase_subset _ _) w h)
    · exact fun h => hjz (used_sub (erase_subset _ _) w h)
  have hnot2 : ({x, y} : B) ∉ A2.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    rcases mem_insert.mp hq with rfl | hq1'
    · exact heN (mem_image.mpr ⟨_, hp, hq1⟩)
    · exact heN (mem_image.mpr ⟨q, (mem_erase.mp hq1').2, hq1⟩)
  let A3 := insert (({x, y} : B), i) A2
  have hA3 : Valid c A3 := valid_ins hA2 heP hnot2 fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · intro hiA2
      rcases mem_union.mp hiA2 with ht | hpc
      · exact hix (mem_union_left _ ht)
      · obtain ⟨q, hq2, hxq, hqi⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hq2 with rfl | hq1'
        · exact hij hqi.symm
        · exact hix (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq1').2, hxq, hqi⟩))
    · intro hiA2
      rcases mem_union.mp hiA2 with ht | hpc
      · exact erase_free hA hp (by simp) (mem_union_left _ ht)
      · obtain ⟨q, hq2, hyq, hqi⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hq2 with rfl | hq1'
        · exact hij hqi.symm
        · exact erase_free hA hp (by simp) (mem_union_right _ (mem_pc.mpr ⟨q, hq1', hyq, hqi⟩))
  have hsc := hm A3 hA3
  have himg3 : A3.image Prod.fst = insert ({x, y} : B) (A.image Prod.fst) := by
    ext e; simp only [A3, A2, A1, image_insert, mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨q, ⟨_, hqA⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hp, rfl⟩
      · exact Or.inr ⟨q, hqA, rfl⟩
    · rintro (rfl | ⟨q, hqA, rfl⟩)
      · exact Or.inl rfl
      · by_cases hq : q = (({y, z} : B), i)
        · rw [hq]; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, ⟨hq, hqA⟩, rfl⟩)
  have hrem3 : remaining M A3 = (remaining M A).erase ({x, y} : B) := by
    ext e; simp only [remaining, himg3, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨heM, hno⟩; exact ⟨fun h => hno (Or.inl h), heM, fun h => hno (Or.inr h)⟩
    · rintro ⟨hne, heM, hno⟩; exact ⟨heM, fun h => h.elim hne hno⟩
  have hrd3 (w : V) : rd M A3 w = rd M A w - (if w = x ∨ w = y then 1 else 0) := by
    change PairDegree (remaining M A3) w = _
    rw [hrem3]
    have hfl : ((remaining M A).erase ({x, y} : B)).filter (w ∈ ·) =
        ((remaining M A).filter (w ∈ ·)).erase ({x, y} : B) := by ext e; simp only [mem_filter, mem_erase]; tauto
    unfold PairDegree; rw [hfl]
    by_cases hw : w = x ∨ w = y
    · rw [if_pos hw]
      have hmem : ({x, y} : B) ∈ (remaining M A).filter (w ∈ ·) :=
        mem_filter.mpr ⟨he, by rcases hw with rfl | rfl <;> simp⟩
      exact card_erase_of_mem hmem
    · rw [if_neg hw, Nat.sub_zero]
      have hnot : ({x, y} : B) ∉ (remaining M A).filter (w ∈ ·) := fun h => by
        have := (mem_filter.mp h).2; simp only [mem_insert, mem_singleton] at this; exact hw this
      exact congrArg Finset.card (erase_eq_of_notMem hnot)
  have hrx_pos : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrd_le8 (w : V) : rd M A w ≤ 8 := by have := rd_add_ac hA w; have := h8 w; omega
  have hgt_score : score M A < score M A3 := by
    unfold score weight
    apply Finset.sum_lt_sum
    · intro w _
      rw [hrd3 w]; have h8w := hrd_le8 w
      split_ifs with hw
      · have hle : (rd M A w - 1) ^ 2 ≤ rd M A w ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        have h64 : rd M A w ^ 2 ≤ 64 := by nlinarith
        omega
      · simp
    · refine ⟨x, mem_univ x, ?_⟩
      rw [hrd3 x, if_pos (Or.inl rfl)]
      have h8x := hrd_le8 x
      have hsq : (rd M A x - 1) ^ 2 < rd M A x ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      have hle64 : rd M A x ^ 2 ≤ 64 := by nlinarith
      omega
  omega

set_option maxHeartbeats 1600000 in

private def high (M : S) : B := univ.filter fun x => 9 ≤ pd M x + td M x

private lemma no_triangle_high {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ univ.filter fun v => rd M A v = 5)
    (_hWhigh : W ⊆ high M)
    (hdeg2 : ∀ v ∈ W, 2 ≤ ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card)
    (hW3 : W.card = 3) : False := by
  obtain ⟨a, b, d, hab, had, hbd, hWeq⟩ := Finset.card_eq_three.mp hW3
  have haW : a ∈ W := by rw [hWeq]; simp
  have hbW : b ∈ W := by rw [hWeq]; simp
  have hdW : d ∈ W := by rw [hWeq]; simp
  have hsub_all (u v w : V) (h1 : u ∈ W) (h2 : v ∈ W) (h3 : w ∈ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hWe : W = {u, v, w}) : ({u, v} : B) ∈ remaining M A ∧ ({u, w} : B) ∈ remaining M A := by
    have hsub : ((remaining M A).filter fun e => u ∈ e ∧ e ⊆ W) ⊆ {{u, v}, {u, w}} := fun e he => by
      obtain ⟨heR, hue, heW⟩ := mem_filter.mp he
      obtain ⟨z, huz, hez⟩ := ends (pair2 (mem_sdiff.mp heR).1) hue
      have hzW : z ∈ W := heW (by rw [hez]; simp)
      rw [hWe] at hzW; simp only [mem_insert, mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl
      · exact (huz rfl).elim
      · exact mem_insert_self _ _ |> (hez ▸ ·)
      · exact mem_insert_of_mem (mem_singleton.mpr hez)
    have h2' := hdeg2 u h1
    have hne : ({u, v} : B) ≠ {u, w} := fun h => by
      have : v ∈ ({u, w} : B) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact huv h'.symm; exact hvw h'
    have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact h2')
    exact ⟨(mem_filter.mp (heq.symm ▸ mem_insert_self _ _)).1,
           (mem_filter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
  obtain ⟨habR, hadR⟩ := hsub_all a b d haW hbW hdW hab had hbd hWeq
  obtain ⟨_, hbdR⟩ := hsub_all b a d hbW haW hdW hab.symm hbd had (by rw [hWeq]; ext x; simp; tauto)
  have hmiss (u : V) (huW : u ∈ W) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
    have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have hlu := load_bound_nine hC h8 hc hA u
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hdj (u v : V) (huvR : ({u, v} : B) ∈ remaining M A) :
      Disjoint ((univ : Finset I) \ used c A u) ((univ : Finset I) \ used c A v) := by
    rw [disjoint_left]; intro i h1 h2
    have hcov := no_add hA hm hcard (mem_sdiff.mp huvR).1 (mem_sdiff.mp huvR).2
    have hi : i ∈ used c A u ∪ used c A v := hcov.symm ▸ mem_univ i
    exact (mem_union.mp hi).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
  have hdj1 := hdj a b habR
  have hdj2 := hdj a d hadR
  have hdj3 := hdj b d hbdR
  have hle7 : (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d)).card ≤ 7 :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj2, hdj3⟩), card_union_of_disjoint hdj1] at hle7
  have ha3 := hmiss a haW; have hb3 := hmiss b hbW; have hd3 := hmiss d hdW
  omega

/-- Pointwise pair-incidence bound: `2 * ∑ |T ∩ Y| ≤ 3 * |TF| + C(|Y|, 2)`, with equality characterization. -/
private lemma pair_inc_bound {L M : S} (hC : Core L M)
    (TF : Finset ↑(Triples M)) (Y : B) :
    2 * (∑ T ∈ TF, (T.1 ∩ Y).card) ≤ 3 * TF.card + (Y.card).choose 2 ∧
    (2 * (∑ T ∈ TF, (T.1 ∩ Y).card) = 3 * TF.card + (Y.card).choose 2 →
      TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2) := by
  have hdisj : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ Y).powersetCard 2 := by
    intro T1 _ T2 _ h12; rw [Function.onFun, disjoint_left]; intro e he1 he2
    have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
    have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left)
    have hc := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h)))
    omega
  have hsub : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) ⊆ Y.powersetCard 2 :=
    biUnion_subset.mpr fun T _ e he => by
      have h := mem_powersetCard.mp he; exact mem_powersetCard.mpr ⟨h.1.trans inter_subset_right, h.2⟩
  have hcov : ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card ≤ (Y.card).choose 2 := by
    rw [← card_biUnion hdisj, ← card_powersetCard]; exact card_le_card hsub
  have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ Y).card ≤ 3 + ((T.1 ∩ Y).powersetCard 2).card := by
    rw [card_powersetCard]
    have hle3 : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
    interval_cases (T.1 ∩ Y).card <;> decide
  have hsum : 2 * (∑ T ∈ TF, (T.1 ∩ Y).card) ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
    rw [mul_sum]
    calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ Y).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
      _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  refine ⟨by omega, fun heq => eq_of_subset_of_card_le hsub (by rw [card_biUnion hdisj, card_powersetCard]; omega)⟩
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


private lemma low_td_le3_h8 {L M : S} (hC : Core L M) (h15 : (Triples M).card = 15) :
    (univ.filter fun v : V => td M v ≤ 2).card ≤ 3 := by
  let S2 := univ.filter fun v : V => td M v ≤ 2
  by_contra! hgt3
  change 3 < S2.card at hgt3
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

private lemma s2_eq3_struct {L M : S} (hC : Core L M) (h15 : (Triples M).card = 15)
    {v8 v9 : V} (hv8_td : td M v8 = 1) (hv9_td : td M v9 = 1)
    (hS2_3 : (univ.filter fun v : V => td M v ≤ 2).card = 3) :
    let S2 := univ.filter fun v : V => td M v ≤ 2
    let R9 := (univ : B) \ S2
    v9 = v8 ∧ (∀ w ∈ S2.erase v8, td M w = 2 ∧ pd M w ≤ 7) ∧
    ∑ v ∈ R9, td M v = 40 ∧ ∑ v ∈ R9, pd M v ≤ 19 := by
  intro S2 R9
  have hR9_card : R9.card = 9 := by dsimp [R9]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS2_3]
  have hinc_eq : ∑ T ∈ (Triples M).attach, (T.1 ∩ R9).card = ∑ v ∈ R9, td M v := by
    have h1 : ∑ T ∈ (Triples M).attach, (T.1 ∩ R9).card = ∑ t ∈ Triples M, (t ∩ R9).card :=
      sum_bij (fun T _ => T.1) (fun T _ => T.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, ht⟩, mem_attach _ _, rfl⟩) (fun _ _ => rfl)
    rw [h1]
    have h2 (t : B) : (t ∩ R9).card = (R9.filter (· ∈ t)).card := by congr 1; ext v; simp [and_comm]
    simp only [h2, card_filter]; rw [Finset.sum_comm]
  have hbd := (pair_inc_bound hC (Triples M).attach R9).1
  rw [hinc_eq, card_attach, h15, hR9_card] at hbd
  have h92 : (9 : ℕ).choose 2 = 36 := by decide
  have hR9_le40 : ∑ v ∈ R9, td M v ≤ 40 := by omega
  have htot := sum_td_all hC; rw [h15] at htot
  have hsp : ∑ v ∈ R9, td M v + ∑ v ∈ S2, td M v = ∑ v : V, td M v := sum_sdiff (subset_univ S2)
  have hS2_ge5 : 5 ≤ ∑ v ∈ S2, td M v := by omega
  have hv8S : v8 ∈ S2 := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hv9S : v9 ∈ S2 := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hsum_er_le4 : ∑ w ∈ S2.erase v8, td M w ≤ 4 := by
    calc _ ≤ ∑ _w ∈ S2.erase v8, 2 := sum_le_sum fun w hw => (mem_filter.mp (mem_erase.mp hw).2).2
      _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv8S, hS2_3]
  have hsum_sp := add_sum_erase S2 (fun w => td M w) hv8S
  have hsum_er_eq4 : ∑ w ∈ S2.erase v8, td M w = 4 := by omega
  have hall2 : ∀ w ∈ S2.erase v8, td M w = 2 := fun w hw => by
    have hle2 : td M w ≤ 2 := (mem_filter.mp (mem_erase.mp hw).2).2
    by_contra hne
    have hlt : td M w ≤ 1 := by omega
    have hrest : ∑ u ∈ (S2.erase v8).erase w, td M u ≤ 2 := by
      calc _ ≤ ∑ _u ∈ (S2.erase v8).erase w, 2 := sum_le_sum fun u hu => (mem_filter.mp (mem_erase.mp (mem_erase.mp hu).2).2).2
        _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, card_erase_of_mem hv8S, hS2_3]
    have ha := add_sum_erase (S2.erase v8) (fun u => td M u) hw
    omega
  have hv9_eq : v9 = v8 := by
    by_contra hne
    have := hall2 v9 (mem_erase.mpr ⟨hne, hv9S⟩); omega
  have hpd_R9_le : ∑ v ∈ R9, pd M v + 2 * ∑ v ∈ R9, td M v ≤ 99 := by
    rw [mul_sum, ← sum_add_distrib]
    calc _ ≤ ∑ _v ∈ R9, 11 := sum_le_sum fun v _ => d_bound hC v
      _ = 99 := by rw [sum_const, smul_eq_mul, hR9_card]
  refine ⟨hv9_eq, fun w hw => ⟨hall2 w hw, by have := d_bound hC w; have := hall2 w hw; omega⟩, by omega, by omega⟩

/-- Helper for T15 `ER0_Pu2`: contradicts `no_add` on `{v8, u}` via `yv ∈ Y` with `nb (Pairs M) yv ⊆ {x, v8, u}`. -/
private lemma t15_er0_pu2_contra {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x v8 u yv : V} {P : Assign}
    (hP_sub : P ⊆ A)
    (hP_Fx : ∀ p ∈ P, p.2 ∈ (univ : Finset I) \ used c A x)
    (hux3 : (used c A x).card = 3)
    (hyvY : yv ∈ nb (remaining M A) x)
    (hv8yv_rem : ({v8, yv} : B) ∈ remaining M A)
    (hv8u_rem : ({v8, u} : B) ∈ remaining M A)
    (hv8_out_le2 : ((used c A v8) \ ((univ : Finset I) \ used c A x)).card ≤ 2)
    (hyv_out_le1 : ((used c A yv) \ ((univ : Finset I) \ used c A x)).card ≤ 1)
    (hFx_yv : (univ : Finset I) \ used c A x ⊆ used c A yv)
    (hyv_rd2 : 2 ≤ rd M A yv)
    (hyv_nb_sub : nb (Pairs M) yv ⊆ ({x, v8, u} : B))
    (hyv_pd3 : pd M yv ≤ 3)
    (htdu2 : td M u = 2) (hacu_2 : ac A u = 2)
    (hPu_eq2 : (P.filter fun p => u ∈ p.1).card = 2)
    (hai_u_eq : ai A u = P.filter (fun p => u ∈ p.1)) : False := by
  let Fx : Finset I := (univ : Finset I) \ used c A x
  change ((used c A v8) \ Fx).card ≤ 2 at hv8_out_le2
  change ((used c A yv) \ Fx).card ≤ 1 at hyv_out_le1
  have hFx4 : Fx.card = 4 := by dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
  have hux_cov_v8 : used c A x ⊆ ((used c A v8) \ Fx) ∪ ((used c A yv) \ Fx) := fun j hj => by
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hv8yv_rem
    have hun := no_add hA hm hcard heP heN
    have hj_nFx : j ∉ Fx := fun h => (mem_sdiff.mp h).2 hj
    rcases mem_union.mp (hun.symm ▸ mem_univ j) with h1 | h2
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, hj_nFx⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, hj_nFx⟩)
  have hcov_card := (card_le_card hux_cov_v8).trans (card_union_le _ _)
  have hv8_out2 : ((used c A v8) \ Fx).card = 2 := by omega
  have hyv_out1 : ((used c A yv) \ Fx).card = 1 := by omega
  have hyv_ac1 : ac A yv = 1 := by
    have hyv_rac := rd_add_ac hA yv; have hyv_db := d_bound hC yv; have hyv_uc := used_card hc hA yv
    rw [card_sdiff_of_subset hFx_yv, hFx4] at hyv_out1; omega
  obtain ⟨j3, hj3_eq⟩ := card_eq_one.mp hyv_out1
  have hj3_mem : j3 ∈ (used c A yv) \ Fx := hj3_eq.symm ▸ mem_singleton_self j3
  have hj3_ux : j3 ∈ used c A x := by by_contra h; exact (mem_sdiff.mp hj3_mem).2 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  have hj3_nv8 : j3 ∉ used c A v8 := fun h => by
    have hsub : ((used c A v8) \ Fx) ∪ ((used c A yv) \ Fx) ⊆ used c A x :=
      union_subset (fun j hj => by by_contra hn; exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
        (fun j hj => by by_contra hn; exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
    have hmem_int : j3 ∈ ((used c A v8) \ Fx) ∩ ((used c A yv) \ Fx) :=
      mem_inter.mpr ⟨mem_sdiff.mpr ⟨h, (mem_sdiff.mp hj3_mem).2⟩, hj3_mem⟩
    have hint_pos : 1 ≤ (((used c A v8) \ Fx) ∩ ((used c A yv) \ Fx)).card := card_pos.mpr ⟨j3, hmem_int⟩
    have hc_u := card_union_add_card_inter ((used c A v8) \ Fx) ((used c A yv) \ Fx)
    have hge3 : 3 ≤ (((used c A v8) \ Fx) ∪ ((used c A yv) \ Fx)).card := by rw [← hux3]; exact card_le_card hux_cov_v8
    have hle3 := card_le_card hsub; omega
  obtain ⟨qu, hqu_eq⟩ := card_eq_one.mp hyv_ac1
  have hqu_ai : qu ∈ ai A yv := hqu_eq.symm ▸ mem_singleton_self qu
  have hquA := (mem_filter.mp hqu_ai).1; have hyv_qu := (mem_filter.mp hqu_ai).2
  obtain ⟨w, hwyv, hqu_fst⟩ := ends (pair2 (hA.1 qu hquA).1) hyv_qu
  have hw_u : w = u := by
    have hwS := hyv_nb_sub (mem_nb.mpr (hqu_fst ▸ (hA.1 qu hquA).1))
    rcases mem_insert.mp hwS with rfl | h
    · exact ((mem_sdiff.mp (mem_nb.mp hyvY)).2 (mem_image.mpr ⟨qu, hquA, by rw [hqu_fst, pair_comm]⟩)).elim
    · rcases mem_insert.mp h with rfl | h'
      · exact ((mem_sdiff.mp hv8yv_rem).2 (mem_image.mpr ⟨qu, hquA, by rw [hqu_fst, pair_comm]⟩)).elim
      · exact mem_singleton.mp h'
  rw [hw_u] at hqu_fst
  have hqu_ai_u : qu ∈ ai A u := mem_filter.mpr ⟨hquA, by rw [hqu_fst]; simp⟩
  have hqu_Pu : qu ∈ P.filter (fun p => u ∈ p.1) := hai_u_eq ▸ hqu_ai_u
  have hqu_Fx : qu.2 ∈ Fx := hP_Fx qu (mem_filter.mp hqu_Pu).1
  have hqu_pair : (({yv, u} : B), qu.2) ∈ A := by rcases qu with ⟨e, i⟩; dsimp at hqu_fst ⊢; rwa [← hqu_fst]
  have hrec_u := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyvY) hqu_pair (mem_sdiff.mp hqu_Fx).2
  have hu_out_le2 : ((used c A u) \ Fx).card ≤ 2 := by
    have hsub : (P.filter fun p => u ∈ p.1).image Prod.snd ⊆ used c A u ∩ Fx := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, hP_sub (mem_filter.mp hp).1, (mem_filter.mp hp).2, rfl⟩),
        hP_Fx p (mem_filter.mp hp).1⟩
    have hinj : Set.InjOn Prod.snd ((P.filter fun p => u ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      by_contra hne
      exact disjoint_left.mp ((hA.2 p1 (hP_sub (mem_filter.mp h1).1) p2 (hP_sub (mem_filter.mp h2).1) hne).2 heq)
        (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hge2 : 2 ≤ (used c A u ∩ Fx).card := by
      have := card_le_card hsub; rwa [card_image_of_injOn hinj, hPu_eq2] at this
    have hu4 : (used c A u).card = 4 := by rw [used_card hc hA u, htdu2, hacu_2]
    have := card_sdiff_add_card_inter (used c A u) Fx; omega
  have hux_sub_u : (used c A x).erase j3 ⊆ (used c A u) \ Fx := fun j hj => by
    have hjj3 := (mem_erase.mp hj).1; have hjux := (mem_erase.mp hj).2
    have hj_nFx : j ∉ Fx := fun h => (mem_sdiff.mp h).2 hjux
    have hj_nyv : j ∉ used c A yv := fun h => hjj3 (mem_singleton.mp (hj3_eq ▸ mem_sdiff.mpr ⟨h, hj_nFx⟩))
    exact mem_sdiff.mpr ⟨(mem_union.mp (hrec_u.symm ▸ mem_univ j)).resolve_left hj_nyv, hj_nFx⟩
  have hj3_nu : j3 ∉ used c A u := fun h => by
    have hsub : insert j3 ((used c A x).erase j3) ⊆ (used c A u) \ Fx :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨h, (mem_sdiff.mp hj3_mem).2⟩, hux_sub_u⟩
    have hc' := card_le_card hsub
    rw [insert_erase hj3_ux, hux3] at hc'; omega
  obtain ⟨heP, heN⟩ := mem_sdiff.mp hv8u_rem
  have hun := no_add hA hm hcard heP heN
  exact (mem_union.mp (hun.symm ▸ mem_univ j3)).elim hj3_nv8 hj3_nu

set_option maxHeartbeats 3200000 in
/-- Main theorem: any (3, 2^6) 7-coloring with v9 in color 0 closes |Triples M| = 15 for max pd = 8. -/
theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro L M hC _ h8 hex8 h15 c v9 hc hv9 hv90 hc0 hcrest
  change ∀ v, pd M v ≤ 8 at h8
  change ∃ v, pd M v = 8 at hex8
  change (Triples M).card = 15 at h15
  change td M v9 = 1 at hv9
  change ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 at hc0
  change ∀ i : I, i ≠ 0 → ((Triples M).attach.filter fun T => c T = i).card ≤ 2 at hcrest
  obtain ⟨v8, hv8_pd⟩ := hex8
  have hv8_td : td M v8 = 1 := by have := d_bound hC v8; have := td_pos_of_full hC v8; omega
  let S2 := univ.filter fun v : V => td M v ≤ 2
  have hS2_le3 : S2.card ≤ 3 := low_td_le3_h8 hC h15
  have hv8_S2 : v8 ∈ S2 := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hv9_S2 : v9 ∈ S2 := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hhi_sub_S2 : high M ⊆ S2 := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; have := d_bound hC v; omega⟩
  have hhi_le3 : (high M).card ≤ 3 := (card_le_card hhi_sub_S2).trans hS2_le3
  obtain ⟨A, hA, hm, hcard⟩ := best c
  -- PART 1: ∀ x, rd M A x ≤ 5!
  have hdeg5 : ∀ x, rd M A x ≤ 5 := by
    intro x
    by_contra! hgt5
    have hrx_le8 : rd M A x ≤ 8 := by have := rd_add_ac hA x; have := h8 x; omega
    let Fx := (univ : Finset I) \ used c A x
    let Y := nb (remaining M A) x
    have hY_card : Y.card = rd M A x := nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x
    have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
    have hFx_card : Fx.card + (used c A x).card = 7 := by
      dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_le_univ (used c A x); rw [Fintype.card_fin] at this; omega
    have hFx_ge4 : 4 ≤ Fx.card := by have := load_bound_nine hC h8 hc hA x; omega
    have hFx_le6 : Fx.card ≤ 6 := by have := td_pos_of_full hC x; have := used_card hc hA x; omega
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
        rw [card_erase_of_mem h0] at hrest
        have hpos : 1 ≤ Fx.card := card_pos.mpr ⟨0, h0⟩
        omega
      · rw [if_neg h0, add_zero]
        calc _ ≤ ∑ _i ∈ Fx, 2 := sum_le_sum fun i hi => hcrest i (fun h => h0 (h ▸ hi))
          _ = 2 * Fx.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hP_no_inY (p : Entry) (hp : p ∈ P) (y1 y2 : V) (hp1 : p.1 = {y1, y2})
        (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) : False := by
      obtain ⟨hpA, hiFx, _⟩ := mem_filter.mp hp
      have hp_pair : (({y1, y2} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
      have hp_pair' : (({y2, y1} : B), p.2) ∈ A := by rwa [pair_comm]
      have hry1 : 5 ≤ rd M A y1 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy2) hp_pair' (mem_sdiff.mp hiFx).2; omega
      have hry2 : 5 ≤ rd M A y2 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiFx).2; omega
      have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiFx).2
      have hFx_y1 : Fx ⊆ used c A y1 := fun j hj => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy1)
        exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
      have hFx_y2 : Fx ⊆ used c A y2 := fun j hj => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy2)
        exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
      have hint4 : 4 ≤ (used c A y1 ∩ used c A y2).card := hFx_ge4.trans (card_le_card (subset_inter hFx_y1 hFx_y2))
      have hun := card_union_add_card_inter (used c A y1) (used c A y2)
      rw [hrec, card_univ, Fintype.card_fin] at hun
      have hly1 := load_bound_nine hC h8 hc hA y1; have hly2 := load_bound_nine hC h8 hc hA y2; omega
    have hxS2 : x ∈ S2 := mem_filter.mpr ⟨mem_univ _, by have := rd_add_ac hA x; have := d_bound hC x; omega⟩
    let Z_out := (S2.erase x) \ Y
    have hZout_le2 : Z_out.card ≤ 2 := by
      have h1 : Z_out.card ≤ (S2.erase x).card := card_le_card sdiff_subset
      rw [card_erase_of_mem hxS2] at h1; omega
    have hP_struct (p : Entry) (hp : p ∈ P) :
        (p.1 ∩ Y).card = 1 ∧ ∃ y ∈ Y, ∃ z ∈ Z_out, p.1 = {y, z} ∧ rd M A x - 1 ≤ rd M A z ∧ 1 ≤ ac A z := by
      obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hp
      obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
      obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
      have hrz : rd M A x - 1 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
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
      exact ⟨h1, y, hyY, z, hzZ, hp1, hrz, hacz1⟩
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
    have hPz_info (z : V) (hz : z ∈ Z_out) :
        ((P.filter fun p => z ∈ p.1).Nonempty → rd M A x - 1 ≤ rd M A z ∧ (P.filter fun p => z ∈ p.1).card ≤ ac A z) := by
      intro hpos
      have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
        card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      obtain ⟨p, hp⟩ := hpos
      obtain ⟨_, y, hyY, z', _, hp1, hrz, _⟩ := hP_struct p (mem_filter.mp hp).1
      have hzz' : z = z' := by
        have hzp := (mem_filter.mp hp).2; rw [hp1] at hzp
        exact (mem_insert.mp hzp).resolve_left (fun h => (mem_sdiff.mp hz).2 (h ▸ hyY)) |> mem_singleton.mp
      exact ⟨hzz'.symm ▸ hrz, hle_ac⟩
    have hPz_le (z : V) (hz : z ∈ Z_out) : (P.filter fun p => z ∈ p.1).card ≤ pd M z - (rd M A x - 1) := by
      by_cases hpos : (P.filter fun p => z ∈ p.1).Nonempty
      · obtain ⟨hrz, hle_ac⟩ := hPz_info z hz hpos
        have := rd_add_ac hA z; omega
      · rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]; omega
    rw [hP_sum_eq] at hinc
    have hif_le1 : (if (0 : I) ∈ Fx then 1 else 0) ≤ 1 := by split_ifs <;> omega
    -- Subcase A: rd M A x = 8!
    by_cases hrx8 : rd M A x = 8
    · have hFx6 : Fx.card = 6 := by
        have := load_bound_nine hC h8 hc hA x; omega
      have hTF_le39 : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 39 := by
        calc _ ≤ ∑ _T ∈ TF, 3 := sum_le_sum fun T _ => (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
          _ = 3 * TF.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 39 := by omega
      have hP_le2 : P.card ≤ 2 := by
        rw [hP_le_Zout]
        calc _ ≤ ∑ _z ∈ Z_out, 1 := sum_le_sum fun z hz => by have := hPz_le z hz; have := h8 z; omega
          _ = Z_out.card := by simp
          _ ≤ 2 := hZout_le2
      rw [hY_card, hrx8, hFx6] at hinc; omega
    -- Subcase B: rd M A x = 7!
    by_cases hrx7 : rd M A x = 7
    · have hFx_ge5 : 5 ≤ Fx.card := by have := load_bound_nine hC h8 hc hA x; omega
      have hTF_p := (pair_inc_bound hC TF Y).1
      have h72 : (7 : ℕ).choose 2 = 21 := by decide
      rw [hY_card, hrx7, h72] at hTF_p
      have hP_le4 : P.card ≤ 4 := by
        rw [hP_le_Zout]
        calc _ ≤ ∑ _z ∈ Z_out, 2 := sum_le_sum fun z hz => by have := hPz_le z hz; have := h8 z; omega
          _ = 2 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 4 := by omega
      have hTF_p' : 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + 21 := by convert hTF_p
      rw [hY_card, hrx7] at hinc; omega
    -- Subcase C: rd M A x = 6!
    have hrx6 : rd M A x = 6 := by omega
    have hY6 : Y.card = 6 := by omega
    have hTF_pair := pair_inc_bound hC TF Y
    have h62 : (6 : ℕ).choose 2 = 15 := by decide
    rw [hY6, h62] at hTF_pair
    have hTF_p : 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + 15 := hTF_pair.1
    rw [hY6] at hinc
    -- First show P.card ≤ 5 unconditionally (if |S2| ≤ 2 then |Z_out| ≤ 1 so ≤ 3; if |S2| = 3 then at most v8 has pd = 8)!
    have hP_le5 : P.card ≤ 5 := by
      by_cases hS2_3 : S2.card = 3
      · obtain ⟨_, hall2, _, _⟩ := s2_eq3_struct hC h15 hv8_td hv9 hS2_3
        rw [hP_le_Zout]
        by_cases hv8Z : v8 ∈ Z_out
        · rw [← add_sum_erase _ _ hv8Z]
          have h1 : (P.filter fun p => v8 ∈ p.1).card ≤ 3 := by have := hPz_le v8 hv8Z; have := h8 v8; omega
          have h2 : ∑ z ∈ Z_out.erase v8, (P.filter fun p => z ∈ p.1).card ≤ 2 * (Z_out.erase v8).card := by
            calc _ ≤ ∑ _z ∈ Z_out.erase v8, 2 := sum_le_sum fun z hz => by
                    have hzS : z ∈ S2.erase v8 := mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hz).2).1).2⟩
                    have := (hall2 z hzS).2; have := hPz_le z (mem_erase.mp hz).2; omega
              _ = 2 * (Z_out.erase v8).card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [card_erase_of_mem hv8Z] at h2; omega
        · calc _ ≤ ∑ _z ∈ Z_out, 2 := sum_le_sum fun z hz => by
                  have hzS : z ∈ S2.erase v8 := mem_erase.mpr ⟨fun h => hv8Z (h ▸ hz), (mem_erase.mp (mem_sdiff.mp hz).1).2⟩
                  have := (hall2 z hzS).2; have := hPz_le z hz; omega
            _ = 2 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 5 := by omega
      · have hZ1 : Z_out.card ≤ 1 := by
          have h1 : Z_out.card ≤ (S2.erase x).card := card_le_card sdiff_subset
          rw [card_erase_of_mem hxS2] at h1; omega
        rw [hP_le_Zout]
        calc _ ≤ ∑ _z ∈ Z_out, 3 := sum_le_sum fun z hz => by have := hPz_le z hz; have := h8 z; omega
          _ = 3 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 5 := by omega
    -- Kill Fx.card ≥ 5!
    by_cases hFx5 : 5 ≤ Fx.card
    · omega
    have hFx4 : Fx.card = 4 := by omega
    have hux3 : (used c A x).card = 3 := by omega
    -- Helper: if 0 ∈ Fx, z = v9 ∈ Z_out, P_z.card = 3, ∑ TF = 21 (hence E_Y = 0), then every y ∈ P_z has used y = univ, td y ≤ 3!
    -- Split on S2.card ≤ 2 vs S2.card = 3!
    by_cases hS2_3 : S2.card = 3
    · -- S2.card = 3!
      obtain ⟨hv9_eq_v8, hall2, hR9_td40, hR9_pd19⟩ := s2_eq3_struct hC h15 hv8_td hv9 hS2_3
      let R9 := (univ : B) \ S2
      have hR9_card : R9.card = 9 := by dsimp [R9]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS2_3]
      change ∑ v ∈ R9, pd M v ≤ 19 at hR9_pd19
      change ∑ v ∈ R9, td M v = 40 at hR9_td40
      -- If x = v8: 0 ∉ Fx (since v8 = v9 ∈ color 0), Z_out ⊆ S2.erase v8 => P.card ≤ 4 => 24 ≤ 19 + 4!
      by_cases hxv8 : x = v8
      · have h0_nFx : (0 : I) ∉ Fx := by
          dsimp [Fx]; rw [hxv8, ← hv9_eq_v8]
          obtain ⟨t0, ht0⟩ := card_pos.mp (by change 0 < td M v9; omega : 0 < ((Triples M).filter (v9 ∈ ·)).card)
          have h0_in : (0 : I) ∈ used c A v9 :=
            mem_union_left _ (mem_tc.mpr ⟨⟨t0, (mem_filter.mp ht0).1⟩, (mem_filter.mp ht0).2, hv90 _ (mem_filter.mp ht0).2⟩)
          exact fun h => (mem_sdiff.mp h).2 h0_in
        rw [if_neg h0_nFx] at hTF_card
        have hP_le4 : P.card ≤ 4 := by
          rw [hP_le_Zout]
          calc _ ≤ ∑ _z ∈ Z_out, 2 := sum_le_sum fun z hz => by
                  have hzS : z ∈ S2.erase v8 := mem_erase.mpr ⟨by rw [← hxv8]; exact (mem_erase.mp (mem_sdiff.mp hz).1).1, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩
                  have := (hall2 z hzS).2; have := hPz_le z hz; omega
            _ = 2 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 4 := by omega
        omega
      -- Now x ≠ v8, so td x = 2, pd x = 7, ac x = 1!
      have hx_er : x ∈ S2.erase v8 := mem_erase.mpr ⟨hxv8, hxS2⟩
      have htdx2 : td M x = 2 := (hall2 x hx_er).1
      have hpdx7 : pd M x = 7 := by have := (hall2 x hx_er).2; have := rd_add_ac hA x; have := used_card hc hA x; omega
      have hacx1 : ac A x = 1 := by have := rd_add_ac hA x; omega
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hx_er, card_erase_of_mem hv8_S2, hS2_3] : ((S2.erase v8).erase x).card = 1)
      have hu_m : u ∈ (S2.erase v8).erase x := hu_eq.symm ▸ mem_singleton_self u
      have hu_nx : u ≠ x := (mem_erase.mp hu_m).1
      have hu_nv8 : u ≠ v8 := (mem_erase.mp (mem_erase.mp hu_m).2).1
      have hu_S2 : u ∈ S2 := (mem_erase.mp (mem_erase.mp hu_m).2).2
      have htdu2 : td M u = 2 := (hall2 u (mem_erase.mp hu_m).2).1
      have hpdu_le7 : pd M u ≤ 7 := (hall2 u (mem_erase.mp hu_m).2).2
      have hS2_eq : S2 = {x, v8, u} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hxS2, hv8_S2, hu_S2])
        (by rw [card_insert_of_notMem (by simp [hxv8, hu_nx.symm]), card_pair hu_nv8.symm, hS2_3])).symm
      -- Subcase C2a: u ∈ Y (or v8 ∈ Y)!
      by_cases huY : u ∈ Y ∨ v8 ∈ Y
      · -- Then Z_out.card ≤ 1! Since 24 ≤ ∑ TF + P.card ≤ 21 + 3, MUST have 0 ∈ Fx, Z_out = {v8}, u ∈ Y, P.card = 3, ∑ TF = 21, E_Y = 0!
        have hv8_nY : v8 ∉ Y := fun hv8Y => by
          have hZ_sub : Z_out ⊆ {u} := fun z hz => by
            have hzS := (mem_erase.mp (mem_sdiff.mp hz).1).2
            rw [hS2_eq] at hzS; simp only [mem_insert, mem_singleton] at hzS
            rcases hzS with h | h | h
            · exact ((mem_erase.mp (mem_sdiff.mp hz).1).1 h).elim
            · exact ((mem_sdiff.mp hz).2 (h.symm ▸ hv8Y)).elim
            · exact h ▸ mem_singleton_self u
          have hP_le2 : P.card ≤ 2 := by
            rw [hP_le_Zout]
            calc _ ≤ ∑ _z ∈ Z_out, 2 := sum_le_sum fun z hz => by
                    have hzu : z = u := mem_singleton.mp (hZ_sub hz)
                    rw [hzu]; have := hPz_le u (hzu ▸ hz); omega
              _ = 2 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 2 := by have := card_le_card hZ_sub; rw [card_singleton] at this; omega
          omega
        have huY' : u ∈ Y := huY.resolve_right hv8_nY
        have hZ_eq : Z_out = {v8} := eq_of_subset_of_card_le
          (fun z hz => by
            have hzS := (mem_erase.mp (mem_sdiff.mp hz).1).2
            rw [hS2_eq] at hzS; simp only [mem_insert, mem_singleton] at hzS
            rcases hzS with h | h | h
            · exact ((mem_erase.mp (mem_sdiff.mp hz).1).1 h).elim
            · exact h ▸ mem_singleton_self v8
            · exact ((mem_sdiff.mp hz).2 (h.symm ▸ huY')).elim)
          (by rw [card_singleton]; exact card_pos.mpr ⟨v8, mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hxv8, hv8_S2⟩, hv8_nY⟩⟩)
        have hP_le3 : P.card ≤ 3 := by
          rw [hP_le_Zout, hZ_eq, sum_singleton]; have := hPz_le v8 (hZ_eq.symm ▸ mem_singleton_self v8); omega
        have h0Fx : (0 : I) ∈ Fx := by by_contra h0; rw [if_neg h0] at hTF_card; omega
        rw [if_pos h0Fx] at hTF_card
        have hP3 : P.card = 3 := by omega
        have hTF_eq21 : ∑ T ∈ TF, (T.1 ∩ Y).card = 21 := by omega
        have hTF_9 : TF.card = 9 := by omega
        have hY_cov : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2 :=
          hTF_pair.2 (by rw [hTF_eq21, hTF_9])
        have hno_EY (a b : V) (ha : a ∈ Y) (hb : b ∈ Y) : ({a, b} : B) ∉ Pairs M := fun hP => by
          have hab := mem_pair_ne hP
          have hp_in : ({a, b} : B) ∈ TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) :=
            hY_cov.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
          obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp_in
          have hsub : ({a, b} : B) ⊆ ({a, b} : B) ∩ T.1 := subset_inter Subset.rfl ((mem_powersetCard.mp hpT).1.trans inter_subset_left)
          have hne : ({a, b} : B) ≠ T.1 := fun h => by have c1 := pair2 hP; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
          have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hP).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
          rw [card_pair hab] at hc'; omega
        -- v8 has ac = 3 = P_v8, tc v8 = {0} ⊆ Fx, so used v8 ⊆ Fx!
        have hv8Z : v8 ∈ Z_out := hZ_eq.symm ▸ mem_singleton_self v8
        have hPv8_3 : (P.filter fun p => v8 ∈ p.1).card = 3 := by rw [hP_le_Zout, hZ_eq, sum_singleton] at hP3; exact hP3
        have hrv8_5 := (hPz_info v8 hv8Z (card_pos.mp (by omega))).1
        have hacv8_3 : ac A v8 = 3 := by have := (hPz_info v8 hv8Z (card_pos.mp (by omega))).2; have := rd_add_ac hA v8; omega
        have hai_eq : ai A v8 = P.filter (fun p => v8 ∈ p.1) := (eq_of_subset_of_card_le
          (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
          (by rw [hPv8_3]; exact le_of_eq hacv8_3)).symm
        have hv8_u_sub : used c A v8 ⊆ Fx := fun j hj => by
          rcases mem_union.mp hj with ht | hp
          · obtain ⟨T, hv8T, rfl⟩ := mem_tc.mp ht; rw [← hv9_eq_v8] at hv8T; rw [hv90 T hv8T]; exact h0Fx
          · obtain ⟨p, hpA, hv8p, rfl⟩ := mem_pc.mp hp
            have hpm : p ∈ P.filter (fun q => v8 ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, hv8p⟩
            exact (mem_filter.mp (mem_filter.mp hpm).1).2.1
        -- Extract the 3 distinct P-neighbors Y3 ⊆ Y of v8; each has used y = univ!
        let Y3 := Y.filter fun y => ∃ p ∈ P, p.1 = {y, v8}
        have hY3_3 : Y3.card = 3 := by
          have hsub : (P.filter fun p => v8 ∈ p.1).image (fun p => (p.1.erase v8)) ⊆ Y3.image singleton := by
            intro s hs; obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
            obtain ⟨_, y, hyY, z, hzZ, hp1, _, _⟩ := hP_struct p (mem_filter.mp hp).1
            have hzv8 : z = v8 := mem_singleton.mp (hZ_eq ▸ hzZ)
            rw [hzv8] at hp1
            have hy_nv8 : y ≠ v8 := fun h => hv8_nY (h ▸ hyY)
            have her : p.1.erase v8 = {y} := by rw [hp1, pair_comm, erase_insert (by simp [hy_nv8.symm])]
            rw [her]; exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hyY, p, (mem_filter.mp hp).1, hp1⟩, rfl⟩
          have hinj : Set.InjOn (fun p : Entry => p.1.erase v8) ((P.filter fun p => v8 ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
            by_contra hne
            have hp1_eq : p1.1 = insert v8 (p1.1.erase v8) := (insert_erase (mem_filter.mp h1).2).symm
            have hp2_eq : p2.1 = insert v8 (p2.1.erase v8) := (insert_erase (mem_filter.mp h2).2).symm
            dsimp only at heq
            exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (hp1_eq.trans (by rw [heq]; exact hp2_eq.symm))
          have hc1 := card_le_card hsub; rw [card_image_of_injOn hinj, hPv8_3] at hc1
          have hc2 := hc1.trans card_image_le
          have hc3 : Y3.card ≤ 3 := by
            have hsub2 : Y3.image (fun y => ({y, v8} : B)) ⊆ (P.filter fun p => v8 ∈ p.1).image Prod.fst := fun e he => by
              obtain ⟨y, hy, rfl⟩ := mem_image.mp he
              obtain ⟨p, hpP, hp1⟩ := (mem_filter.mp hy).2
              exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hpP, by rw [hp1]; simp⟩, hp1⟩
            have hinj2 : Set.InjOn (fun y => ({y, v8} : B)) (Y3 : Set V) := fun y1 hy1 y2 hy2 heq => by
              dsimp only at heq
              have hy1_nv8 : y1 ≠ v8 := fun h => hv8_nY (h ▸ (mem_filter.mp hy1).1)
              have hmem : y1 ∈ ({y2, v8} : B) := by rw [← heq]; simp
              exact (mem_insert.mp hmem).resolve_right (fun h => hy1_nv8 (mem_singleton.mp h))
            have h := card_le_card hsub2; rw [card_image_of_injOn hinj2] at h
            exact h.trans (card_image_le.trans (le_of_eq hPv8_3))
          omega
        -- Every y ∈ Y3 has used y = univ, so pd y = 5 (if y ∈ R9) or pd y ≥ 6 (if y = u), and sends ≥ 3 edges to R9 \ Y!
        have hY3_full (y : V) (hy : y ∈ Y3) : used c A y = univ ∧ pd M y + td M y ≥ 8 ∧ 3 ≤ ((nb (Pairs M) y) ∩ (R9 \ Y)).card := by
          obtain ⟨hyY, p, hpP, hp1⟩ := mem_filter.mp hy
          have hpA := (mem_filter.mp hpP).1; have hpFx := (mem_filter.mp hpP).2.1
          have hp_pair : (({y, v8} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hpFx).2
          have hFx_y : Fx ⊆ used c A y := fun j hj => by
            obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyY)
            exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
          have hy_full : used c A y = univ := by rw [← union_eq_left.mpr (hv8_u_sub.trans hFx_y), hrec]
          have hy_u7 : (used c A y).card = 7 := by rw [hy_full, card_univ, Fintype.card_fin]
          have hy_rd1 : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_nb.mp hyY, by simp⟩⟩
          have hy_uc := used_card hc hA y; have hy_rac := rd_add_ac hA y; have hy_db := d_bound hC y
          have hpd_ge5 : 5 ≤ pd M y := by omega
          have hsub : (nb (Pairs M) y) \ ({x, v8} : B) ⊆ (nb (Pairs M) y) ∩ (R9 \ Y) := fun w hw => by
            have hwP := mem_nb.mp (mem_sdiff.mp hw).1
            have hwn2 := (mem_sdiff.mp hw).2
            have hw_nY : w ∉ Y := fun hwY => hno_EY y w hyY hwY hwP
            have hw_R9 : w ∈ R9 := mem_sdiff.mpr ⟨mem_univ _, fun hwS => by
              rw [hS2_eq] at hwS; simp only [mem_insert, mem_singleton] at hwS
              rcases hwS with rfl | rfl | rfl
              · exact hwn2 (by simp)
              · exact hwn2 (by simp)
              · exact hw_nY huY'⟩
            exact mem_inter.mpr ⟨(mem_sdiff.mp hw).1, mem_sdiff.mpr ⟨hw_R9, hw_nY⟩⟩
          have hsd := card_sdiff_add_card_inter (nb (Pairs M) y) {x, v8}
          have hle2 : ((nb (Pairs M) y) ∩ {x, v8}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
          have hnb : (nb (Pairs M) y).card = pd M y := nb_card (E := Pairs M) (fun _ he => pair2 he) y
          exact ⟨hy_full, by omega, by have := card_le_card hsub; omega⟩
        -- Sum pd over R9 = (R9 ∩ Y) ∪ (R9 \ Y) ≥ 10 + 3 + 9 = 22 > 19!
        have hR9_capY_card : (R9 ∩ Y).card = 5 := by
          have heq : R9 ∩ Y = Y.erase u := by
            ext w; simp only [R9, mem_inter, mem_sdiff, mem_univ, true_and, mem_erase, hS2_eq, mem_insert, mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (Or.inr (Or.inr h)), h2⟩,
              fun ⟨h1, h2⟩ => ⟨by rintro (rfl | rfl | rfl); exact hxY h2; exact hv8_nY h2; exact h1 rfl, h2⟩⟩
          rw [heq, card_erase_of_mem huY', hY6]
        have hY3_R9_ge2 : 2 ≤ (Y3 \ {u}).card := by
          have := card_sdiff_add_card_inter Y3 {u}
          have hle1 : (Y3 ∩ {u}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
          omega
        have hsum_R9Y : 13 ≤ ∑ v ∈ R9 ∩ Y, pd M v := by
          have hsub : Y3 \ {u} ⊆ R9 ∩ Y := fun y hy => by
            have hyY := (mem_filter.mp (mem_sdiff.mp hy).1).1
            have hyu : y ≠ u := fun h => (mem_sdiff.mp hy).2 (h ▸ mem_singleton_self u)
            refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hyS => ?_⟩, hyY⟩
            rw [hS2_eq] at hyS; rcases mem_insert.mp hyS with rfl | h
            · exact hxY hyY
            · rcases mem_insert.mp h with rfl | h'; exact hv8_nY hyY; exact hyu (mem_singleton.mp h')
          have hsp := sum_sdiff hsub (f := fun v => pd M v)
          have h1 : 5 * (Y3 \ {u}).card ≤ ∑ v ∈ Y3 \ {u}, pd M v := by
            calc _ = ∑ _v ∈ Y3 \ {u}, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun y hy => by
                  have hge8 := (hY3_full y (mem_sdiff.mp hy).1).2.1
                  have htd3 : 3 ≤ td M y := by by_contra! h; exact (mem_sdiff.mp (mem_inter.mp (hsub hy)).1).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
                  have := d_bound hC y; omega
          have h2 : ((R9 ∩ Y) \ (Y3 \ {u})).card ≤ ∑ v ∈ (R9 ∩ Y) \ (Y3 \ {u}), pd M v := by
            calc _ = ∑ _v ∈ (R9 ∩ Y) \ (Y3 \ {u}), 1 := by simp
              _ ≤ _ := sum_le_sum fun y hy => by
                  have hyY := (mem_inter.mp (mem_sdiff.mp hy).1).2
                  exact card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨(mem_sdiff.mp (mem_nb.mp hyY)).1, by simp⟩⟩
          have hcs := card_sdiff_of_subset hsub
          omega
        have hsum_R9_out : 9 ≤ ∑ v ∈ R9 \ Y, pd M v := by
          have hcr := cross_count (E := Pairs M) Y3 (R9 \ Y)
          have hlo : 9 ≤ ∑ y ∈ Y3, ((nb (Pairs M) y) ∩ (R9 \ Y)).card := by
            calc 9 = ∑ _y ∈ Y3, 3 := by rw [sum_const, smul_eq_mul, hY3_3]
              _ ≤ _ := sum_le_sum fun y hy => (hY3_full y hy).2.2
          have hhi : ∑ v ∈ R9 \ Y, ((nb (Pairs M) v) ∩ Y3).card ≤ ∑ v ∈ R9 \ Y, pd M v :=
            sum_le_sum fun v _ => by
              have h := card_le_card (inter_subset_left (s₁ := nb (Pairs M) v) (s₂ := Y3))
              rwa [nb_card (E := Pairs M) (fun _ he => pair2 he) v] at h
          omega
        have hdisj : Disjoint (R9 ∩ Y) (R9 \ Y) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hun : (R9 ∩ Y) ∪ (R9 \ Y) = R9 := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have htotR9 : ∑ v ∈ R9, pd M v = ∑ v ∈ R9 ∩ Y, pd M v + ∑ v ∈ R9 \ Y, pd M v := by conv_lhs => rw [← hun]; exact sum_union hdisj
        omega
      -- Subcase C2b: u ∉ Y ∧ v8 ∉ Y! So Z_out = {v8, u} and Y ⊆ R9!
      push Not at huY
      obtain ⟨hu_nY, hv8_nY⟩ := huY
      have hv8Z : v8 ∈ Z_out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hxv8, hv8_S2⟩, hv8_nY⟩
      have huZ : u ∈ Z_out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu_nx, hu_S2⟩, hu_nY⟩
      have hZ_pair : Z_out = {v8, u} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hv8Z, huZ]) (by rw [card_pair hu_nv8.symm]; exact hZout_le2)).symm
      have hP_split : P.card = (P.filter fun p => v8 ∈ p.1).card + (P.filter fun p => u ∈ p.1).card := by
        rw [hP_le_Zout, hZ_pair, sum_pair hu_nv8.symm]
      have hY_sub_R9 : Y ⊆ R9 := fun y hy => mem_sdiff.mpr ⟨mem_univ _, fun hyS => by
        rw [hS2_eq] at hyS; rcases mem_insert.mp hyS with rfl | h
        · exact hxY hy
        · rcases mem_insert.mp h with rfl | h'; exact hv8_nY hy; exact hu_nY (mem_singleton.mp h' ▸ hy)⟩
      -- Cut at S2 = {x, v8, u}:
      obtain ⟨hcut_S2, hcut_R9⟩ := pair_degree_cut (M := M) S2
      let E_in := (Pairs M).filter fun e => e ⊆ S2
      let E_cross := (Pairs M).filter fun e => (e ∩ S2).Nonempty ∧ (e ∩ R9).Nonempty
      let E_R9 := (Pairs M).filter fun e => e ⊆ R9
      change ∑ w ∈ S2, pd M w = 2 * E_in.card + E_cross.card at hcut_S2
      change ∑ v ∈ R9, pd M v = E_cross.card + 2 * E_R9.card at hcut_R9
      have hpd_S2_eq : ∑ w ∈ S2, pd M w = 15 + pd M u := by
        rw [hS2_eq, sum_insert (by simp [hxv8, hu_nx.symm]), sum_pair hu_nv8.symm, hpdx7, hv8_pd]; omega
      -- Every edge of E_in containing x is an absorbed edge at x!
      have hEin_x_A (w : V) (hw : ({x, w} : B) ∈ E_in) : ({x, w} : B) ∈ A.image Prod.fst := by
        have heP := (mem_filter.mp hw).1
        have hw_nY : w ∉ Y := fun hwY => (mem_sdiff.mp (hY_sub_R9 hwY)).2 ((mem_filter.mp hw).2 (by simp))
        by_contra hnot; exact hw_nY (mem_nb.mpr (mem_sdiff.mpr ⟨heP, hnot⟩))
      have hEin_x_le1 : (E_in.filter (x ∈ ·)).card ≤ 1 := by
        have hsub : E_in.filter (x ∈ ·) ⊆ (ai A x).image Prod.fst := fun e he => by
          have heIn := (mem_filter.mp he).1; have hxe := (mem_filter.mp he).2
          obtain ⟨w, _, rfl⟩ := ends (pair2 (mem_filter.mp heIn).1) hxe
          obtain ⟨q, hqA, hqf⟩ := mem_image.mp (hEin_x_A w heIn)
          exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩, hqf⟩
        exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hacx1))
      have hEin_nx_le1 : (E_in.filter (x ∉ ·)).card ≤ 1 := card_le_one.mpr fun e1 h1 e2 h2 => by
        have heq_e (e : B) (he : e ∈ E_in.filter (x ∉ ·)) : e = {v8, u} := by
          have heS := (mem_filter.mp (mem_filter.mp he).1).2; have hnx := (mem_filter.mp he).2
          have hsub : e ⊆ {v8, u} := fun w hw => by
            have hwS := heS hw; rw [hS2_eq] at hwS
            exact (mem_insert.mp hwS).resolve_left (fun h => hnx (h ▸ hw))
          exact eq_of_subset_of_card_le hsub (by rw [card_pair hu_nv8.symm, pair2 (mem_filter.mp (mem_filter.mp he).1).1])
        rw [heq_e e1 h1, heq_e e2 h2]
      have hEin_le2 : E_in.card ≤ 2 := by
        have := card_filter_add_card_filter_not (s := E_in) (p := fun e => x ∈ e); omega
      -- If {x, z} ∈ A (for z ∈ {v8, u}), then ac A z ≥ |P_z| + 1 (since x ∉ Y, so ({x, z}, i) ∉ P_z)!
      have hxz_inc (z : V) (hzZ : z ∈ Z_out) (hxz : ({x, z} : B) ∈ E_in) :
          (P.filter fun p => z ∈ p.1).card + 1 ≤ ac A z := by
        obtain ⟨q, hqA, hqf⟩ := mem_image.mp (hEin_x_A z hxz)
        have hq_nP : q ∉ P.filter (fun p => z ∈ p.1) := fun h => by
          obtain ⟨_, y, hyY, _, _, hp1, _, _⟩ := hP_struct q (mem_filter.mp h).1
          have hy_in : y ∈ ({x, z} : B) := by rw [← hqf, hp1]; simp
          rcases mem_insert.mp hy_in with h1 | h2
          · exact hxY (h1 ▸ hyY)
          · exact (mem_sdiff.mp hzZ).2 (mem_singleton.mp h2 ▸ hyY)
        have hsub : insert q (P.filter fun p => z ∈ p.1) ⊆ ai A z := insert_subset_iff.mpr
          ⟨mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩, fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩⟩
        have hc' := card_le_card hsub; rwa [card_insert_of_notMem hq_nP] at hc'
      -- Helper: if ac A v8 = |P_v8| and ac A u = |P_u|, then E_in.filter (x ∈ ·) = 0, so E_in ≤ 1!
      have hEin_x0_of_full (h1 : ac A v8 = (P.filter fun p => v8 ∈ p.1).card)
          (h2 : ac A u = (P.filter fun p => u ∈ p.1).card) : E_in.card ≤ 1 := by
        have h0 : (E_in.filter (x ∈ ·)).card = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun e he => by
          have heIn := (mem_filter.mp he).1; have hxe := (mem_filter.mp he).2
          obtain ⟨w, hxw, rfl⟩ := ends (pair2 (mem_filter.mp heIn).1) hxe
          have hwS := (mem_filter.mp heIn).2 (by simp : w ∈ ({x, w} : B))
          rw [hS2_eq] at hwS; rcases mem_insert.mp hwS with rfl | h
          · exact hxw rfl
          · rcases mem_insert.mp h with h' | h'
            · rw [h'] at heIn; have := hxz_inc v8 hv8Z heIn; omega
            · rw [mem_singleton.mp h'] at heIn; have := hxz_inc u huZ heIn; omega
        have := card_filter_add_card_filter_not (s := E_in) (p := fun e => x ∈ e); omega
      have hPv8_le3 : (P.filter fun p => v8 ∈ p.1).card ≤ 3 := by have := hPz_le v8 hv8Z; omega
      have hPu_le2 : (P.filter fun p => u ∈ p.1).card ≤ 2 := by have := hPz_le u huZ; omega
      -- Kill 0 ∉ Fx! (forces P_v8 = 3 = ac v8, P_u = 2 = ac u, pd u = 7 => E_in ≤ 1 => E_cross ≥ 20 > 19!)
      have h0Fx : (0 : I) ∈ Fx := by
        by_contra h0; rw [if_neg h0] at hTF_card
        have hPv8_3 : (P.filter fun p => v8 ∈ p.1).card = 3 := by omega
        have hPu_2 : (P.filter fun p => u ∈ p.1).card = 2 := by omega
        obtain ⟨hrv8, hacv8⟩ := hPz_info v8 hv8Z (card_pos.mp (by omega))
        obtain ⟨hru, hacu⟩ := hPz_info u huZ (card_pos.mp (by omega))
        have hv8_r := rd_add_ac hA v8; have hu_r := rd_add_ac hA u
        have hEin1 := hEin_x0_of_full (by omega) (by omega)
        omega
      rw [if_pos h0Fx] at hTF_card
      have hP_ge3 : 3 ≤ P.card := by omega
      -- Helper: if 1 ≤ |P_v8| and ac A v8 = |P_v8|, then used v8 ⊆ Fx, so every y ∈ P_v8 has used y = univ, pd y = 5, E_R9 ≥ 2!
      have hused_v8_full (hpos : (P.filter fun p => v8 ∈ p.1).Nonempty)
          (heq_ac : ac A v8 = (P.filter fun p => v8 ∈ p.1).card) :
          (∀ p ∈ P.filter (fun q => v8 ∈ q.1), ∀ y ∈ Y, p.1 = {y, v8} → pd M y = 5) ∧ 2 ≤ E_R9.card := by
        have hai_eq : ai A v8 = P.filter (fun p => v8 ∈ p.1) := (eq_of_subset_of_card_le
          (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
          (le_of_eq heq_ac)).symm
        have hv8_u_sub : used c A v8 ⊆ Fx := fun j hj => by
          rcases mem_union.mp hj with ht | hp
          · obtain ⟨T, hv8T, rfl⟩ := mem_tc.mp ht; rw [← hv9_eq_v8] at hv8T; rw [hv90 T hv8T]; exact h0Fx
          · obtain ⟨p, hpA, hv8p, rfl⟩ := mem_pc.mp hp
            have hpm : p ∈ P.filter (fun q => v8 ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, hv8p⟩
            exact (mem_filter.mp (mem_filter.mp hpm).1).2.1
        have hpd5 (p : Entry) (hp : p ∈ P.filter (fun q => v8 ∈ q.1)) (y : V) (hyY : y ∈ Y) (hp1 : p.1 = {y, v8}) : pd M y = 5 := by
          have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hpFx := (mem_filter.mp (mem_filter.mp hp).1).2.1
          have hp_pair : (({y, v8} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hpFx).2
          have hFx_y : Fx ⊆ used c A y := fun j hj => by
            obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyY)
            exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
          have hy_full : used c A y = univ := by rw [← union_eq_left.mpr (hv8_u_sub.trans hFx_y), hrec]
          have hy_u7 : (used c A y).card = 7 := by rw [hy_full, card_univ, Fintype.card_fin]
          have hy_rd1 : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_nb.mp hyY, by simp⟩⟩
          have hy_td3 : 3 ≤ td M y := by by_contra! h; exact (mem_sdiff.mp (hY_sub_R9 hyY)).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have := used_card hc hA y; have := rd_add_ac hA y; have := d_bound hC y; omega
        obtain ⟨p0, hp0⟩ := hpos
        obtain ⟨_, y0, hy0Y, z0, hz0Z, hp0_eq, _, _⟩ := hP_struct p0 (mem_filter.mp hp0).1
        have hz0_v8 : z0 = v8 := by
          have hm := (mem_filter.mp hp0).2; rw [hp0_eq] at hm
          exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun h => hv8_nY (h ▸ hy0Y)))).symm
        rw [hz0_v8] at hp0_eq
        have hy0_pd5 := hpd5 p0 hp0 y0 hy0Y hp0_eq
        have hER2 : 2 ≤ E_R9.card := by
          have hsub : ((nb (Pairs M) y0) \ S2).image (fun w => ({y0, w} : B)) ⊆ E_R9 := fun e he => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp he
            exact mem_filter.mpr ⟨mem_nb.mp (mem_sdiff.mp hw).1,
              insert_subset_iff.mpr ⟨hY_sub_R9 hy0Y, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)⟩⟩
          have hinj : Set.InjOn (fun w => ({y0, w} : B)) (((nb (Pairs M) y0) \ S2 : B) : Set V) := fun w1 hw1 w2 hw2 heq => by
            dsimp only at heq
            have hne1 : w1 ≠ y0 := (mem_pair_ne (mem_nb.mp (mem_sdiff.mp hw1).1)).symm
            exact mem_singleton.mp ((mem_insert.mp (show w1 ∈ ({y0, w2} : B) by rw [← heq]; simp)).resolve_left hne1)
          have hc' := card_le_card hsub; rw [card_image_of_injOn hinj] at hc'
          have hsd := card_sdiff_add_card_inter (nb (Pairs M) y0) S2
          have hle3 : ((nb (Pairs M) y0) ∩ S2).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS2_3)
          have hnb : (nb (Pairs M) y0).card = pd M y0 := nb_card (E := Pairs M) (fun _ he => pair2 he) y0
          omega
        exact ⟨hpd5, hER2⟩
      -- Subcase 1: |P_v8| = 3 (hence ac v8 = 3)!
      by_cases hPv8_3 : (P.filter fun p => v8 ∈ p.1).card = 3
      · obtain ⟨hrv8, hacv8⟩ := hPz_info v8 hv8Z (card_pos.mp (by omega))
        have hacv8_3 : ac A v8 = 3 := by have := rd_add_ac hA v8; omega
        obtain ⟨hpd5_v8, hER2⟩ := hused_v8_full (card_pos.mp (by omega)) (by omega)
        by_cases hPu_pos : (P.filter fun p => u ∈ p.1).Nonempty
        · obtain ⟨hru, hacu⟩ := hPz_info u huZ hPu_pos
          have hpdu6 : 6 ≤ pd M u := by have := rd_add_ac hA u; have := card_pos.mpr hPu_pos; omega
          omega
        · -- |P_u| = 0 -> P.card = 3, ∑ TF = 21, E_Y = 0! All 3 y ∈ P_v8 have pd = 5, each sends ≥ 2 edges to R9 \ Y => E_R9 ≥ 6, 11 + 12 = 23 > 19!
          have hPu0 : (P.filter fun p => u ∈ p.1).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPu_pos, card_empty]
          have hTF_eq21 : ∑ T ∈ TF, (T.1 ∩ Y).card = 21 := by omega
          have hTF_9 : TF.card = 9 := by omega
          have hY_cov : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2 :=
            hTF_pair.2 (by rw [hTF_eq21, hTF_9])
          have hno_EY (a b : V) (ha : a ∈ Y) (hb : b ∈ Y) : ({a, b} : B) ∉ Pairs M := fun hP => by
            have hab := mem_pair_ne hP
            have hp_in : ({a, b} : B) ∈ TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) :=
              hY_cov.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
            obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp_in
            have hsub : ({a, b} : B) ⊆ ({a, b} : B) ∩ T.1 := subset_inter Subset.rfl ((mem_powersetCard.mp hpT).1.trans inter_subset_left)
            have hne : ({a, b} : B) ≠ T.1 := fun h => by have c1 := pair2 hP; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
            have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hP).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
            rw [card_pair hab] at hc'; omega
          let Y3 := Y.filter fun y => ∃ p ∈ P.filter (fun q => v8 ∈ q.1), p.1 = {y, v8}
          have hY3_3 : Y3.card = 3 := by
            have hsub : (P.filter fun p => v8 ∈ p.1).image (fun p => p.1.erase v8) ⊆ Y3.image singleton := fun s hs => by
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
              obtain ⟨_, y, hyY, z, _, hp1, _, _⟩ := hP_struct p (mem_filter.mp hp).1
              have hzv8 : z = v8 := by
                have hm := (mem_filter.mp hp).2; rw [hp1] at hm
                exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun h => hv8_nY (h ▸ hyY)))).symm
              rw [hzv8] at hp1
              have hne : v8 ≠ y := fun h => hv8_nY (h ▸ hyY)
              have her : p.1.erase v8 = {y} := by rw [hp1, pair_comm, erase_insert (by simp [hne])]
              rw [her]; exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hyY, p, hp, hp1⟩, rfl⟩
            have hinj : Set.InjOn (fun p : Entry => p.1.erase v8) ((P.filter fun p => v8 ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
              by_contra hne
              have hp1_eq : p1.1 = insert v8 (p1.1.erase v8) := (insert_erase (mem_filter.mp h1).2).symm
              have hp2_eq : p2.1 = insert v8 (p2.1.erase v8) := (insert_erase (mem_filter.mp h2).2).symm
              dsimp only at heq
              exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (hp1_eq.trans (by rw [heq]; exact hp2_eq.symm))
            have hc1 := card_le_card hsub; rw [card_image_of_injOn hinj, hPv8_3] at hc1
            have hc2 := hc1.trans card_image_le
            have hsub2 : Y3.image (fun y => ({y, v8} : B)) ⊆ (P.filter fun p => v8 ∈ p.1).image Prod.fst := fun e he => by
              obtain ⟨y, hy, rfl⟩ := mem_image.mp he
              obtain ⟨p, hp, hp1⟩ := (mem_filter.mp hy).2
              exact mem_image.mpr ⟨p, hp, hp1⟩
            have hinj2 : Set.InjOn (fun y => ({y, v8} : B)) (Y3 : Set V) := fun y1 hy1 y2 hy2 heq => by
              dsimp only at heq
              exact (mem_insert.mp (show y1 ∈ ({y2, v8} : B) by rw [← heq]; simp)).resolve_right
                (fun h => hv8_nY ((mem_singleton.mp h) ▸ (mem_filter.mp hy1).1))
            have hc3 := card_le_card hsub2; rw [card_image_of_injOn hinj2] at hc3
            have := hc3.trans (card_image_le.trans (le_of_eq hPv8_3)); omega
          have hER_ge6 : 6 ≤ E_R9.card := by
            have hcr : ∑ y ∈ Y3, ((nb (Pairs M) y) ∩ (R9 \ Y)).card ≤ E_R9.card := by
              have hdisj : (Y3 : Set V).PairwiseDisjoint fun y => ((nb (Pairs M) y) ∩ (R9 \ Y)).image (fun w => ({y, w} : B)) := by
                intro y1 hy1 y2 hy2 h12; rw [Function.onFun, disjoint_left]; intro e he1 he2
                obtain ⟨w1, hw1, rfl⟩ := mem_image.mp he1; obtain ⟨w2, hw2, heq⟩ := mem_image.mp he2
                have hy1_in : y1 ∈ ({y2, w2} : B) := by rw [heq]; simp
                rcases mem_insert.mp hy1_in with h | h
                · exact h12 h
                · exact (mem_sdiff.mp (mem_inter.mp hw2).2).2 ((mem_singleton.mp h) ▸ (mem_filter.mp hy1).1)
              have hsub : Y3.biUnion (fun y => ((nb (Pairs M) y) ∩ (R9 \ Y)).image (fun w => ({y, w} : B))) ⊆ E_R9 :=
                biUnion_subset.mpr fun y hy e he => by
                  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                  exact mem_filter.mpr ⟨mem_nb.mp (mem_inter.mp hw).1,
                    insert_subset_iff.mpr ⟨hY_sub_R9 (mem_filter.mp hy).1, singleton_subset_iff.mpr (mem_sdiff.mp (mem_inter.mp hw).2).1⟩⟩
              have hc' := card_le_card hsub; rw [card_biUnion hdisj] at hc'
              refine le_trans (le_of_eq ?_) hc'
              refine sum_congr rfl fun y hy => (card_image_of_injOn ?_).symm
              intro w1 hw1 w2 hw2 heq; dsimp only at heq
              have hne1 : w1 ≠ y := (mem_pair_ne (mem_nb.mp (mem_inter.mp hw1).1)).symm
              exact mem_singleton.mp ((mem_insert.mp (show w1 ∈ ({y, w2} : B) by rw [← heq]; simp)).resolve_left hne1)
            have hlo : 6 ≤ ∑ y ∈ Y3, ((nb (Pairs M) y) ∩ (R9 \ Y)).card := by
              calc 6 = ∑ _y ∈ Y3, 2 := by rw [sum_const, smul_eq_mul, hY3_3]
                _ ≤ _ := sum_le_sum fun y hy => by
                    obtain ⟨hyY, p, hp, hp1⟩ := mem_filter.mp hy
                    have hpd5 := hpd5_v8 p hp y hyY hp1
                    have hsub : (nb (Pairs M) y) \ S2 ⊆ (nb (Pairs M) y) ∩ (R9 \ Y) := fun w hw => by
                      have hwP := mem_nb.mp (mem_sdiff.mp hw).1
                      have hwR9 : w ∈ R9 := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
                      have hw_nY : w ∉ Y := fun hwY => hno_EY y w hyY hwY hwP
                      exact mem_inter.mpr ⟨(mem_sdiff.mp hw).1, mem_sdiff.mpr ⟨hwR9, hw_nY⟩⟩
                    have hsd := card_sdiff_add_card_inter (nb (Pairs M) y) S2
                    have hle3 : ((nb (Pairs M) y) ∩ S2).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS2_3)
                    have hnb : (nb (Pairs M) y).card = pd M y := nb_card (E := Pairs M) (fun _ he => pair2 he) y
                    have := card_le_card hsub; omega
            omega
          omega
      -- Subcase 2: |P_v8| ≤ 2, so |P_v8| ∈ {1, 2}, |P_u| ∈ {1, 2}, pd u ≥ 6, E_cross ≥ 17, E_R9 ≤ 1!
      clear hP_no_inY hP_sum_eq hP_le_Zout hPz_le hif_le1 hrx8 hrx7 hFx5 hu_eq hu_m hEin_x_A hEin_x0_of_full
      have hPv8_pos : (P.filter fun p => v8 ∈ p.1).Nonempty := card_pos.mp (by omega)
      have hPu_pos : (P.filter fun p => u ∈ p.1).Nonempty := card_pos.mp (by omega)
      obtain ⟨hrv8_5, hacv8_ge⟩ := hPz_info v8 hv8Z hPv8_pos
      obtain ⟨hru_5, hacu_ge⟩ := hPz_info u huZ hPu_pos
      have hacv8_le3 : ac A v8 ≤ 3 := by have := rd_add_ac hA v8; omega
      have hacu_le2 : ac A u ≤ 2 := by have := rd_add_ac hA u; omega
      have hpdu_ge6 : 6 ≤ pd M u := by have := rd_add_ac hA u; have := card_pos.mpr hPu_pos; omega
      have hEcross_ge17 : 17 ≤ E_cross.card := by omega
      have hER9_le1 : E_R9.card ≤ 1 := by omega
      -- If ac A v8 = |P_v8|, then E_R9 ≥ 2 (contradicting E_R9 ≤ 1)!
      have hacv8_gt : (P.filter fun p => v8 ∈ p.1).card < ac A v8 := by
        by_contra! hle
        have := (hused_v8_full hPv8_pos (by omega)).2; omega
      -- Helper: bound |(used c A v8) \ Fx| ≤ ac A v8 - |P_v8|!
      have hv8_out_le : ((used c A v8) \ Fx).card ≤ ac A v8 - (P.filter fun p => v8 ∈ p.1).card := by
        have hsub : (used c A v8) \ Fx ⊆ (ai A v8 \ P.filter (fun p => v8 ∈ p.1)).image Prod.snd := fun j hj => by
          have hj_u := (mem_sdiff.mp hj).1; have hj_nFx := (mem_sdiff.mp hj).2
          rcases mem_union.mp hj_u with ht | hp
          · obtain ⟨T, hv8T, rfl⟩ := mem_tc.mp ht; rw [← hv9_eq_v8] at hv8T
            exact (hj_nFx (hv90 T hv8T ▸ h0Fx)).elim
          · obtain ⟨p, hpA, hv8p, rfl⟩ := mem_pc.mp hp
            exact mem_image.mpr ⟨p, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpA, hv8p⟩, fun h => hj_nFx (mem_filter.mp (mem_filter.mp h).1).2.1⟩, rfl⟩
        have hPv8_sub : P.filter (fun p => v8 ∈ p.1) ⊆ ai A v8 := fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_sdiff_of_subset hPv8_sub]; rfl))
      -- Helper: for any y ∈ P_v8 when |used v8 \ Fx| ≤ 1, |used y| ≥ 6!
      have hy_u6_of_out1 (hout1 : ((used c A v8) \ Fx).card ≤ 1) (p : Entry) (hp : p ∈ P.filter (fun q => v8 ∈ q.1))
          (y : V) (hyY : y ∈ Y) (hp1 : p.1 = {y, v8}) : 6 ≤ (used c A y).card := by
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hpFx := (mem_filter.mp (mem_filter.mp hp).1).2.1
        have hp_pair : (({y, v8} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
        have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hpFx).2
        have hFx_y : Fx ⊆ used c A y := fun j hj => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyY)
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
        have hsub : (univ : Finset I) \ ((used c A v8) \ Fx) ⊆ used c A y := fun j hj => by
          have hnot : ¬ (j ∈ used c A v8 ∧ j ∉ Fx) := by simpa [mem_sdiff] using (mem_sdiff.mp hj).2
          by_cases hjFx : j ∈ Fx
          · exact hFx_y hjFx
          · exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_right (fun h => hnot ⟨h, hjFx⟩)
        have hc' := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hc'; omega
      -- Helper: when P.card = 3, ∑ TF = 21, E_Y = 0, and every y ∈ Y has ≥ 3 triples in TF!
      have hP3_props (hP3 : P.card = 3) :
          (∀ a ∈ Y, ∀ b ∈ Y, ({a, b} : B) ∉ Pairs M) ∧
          (∀ y ∈ Y, 3 ≤ (TF.filter fun T => y ∈ T.1).card) := by
        have hTF_eq21 : ∑ T ∈ TF, (T.1 ∩ Y).card = 21 := by omega
        have hTF_9 : TF.card = 9 := by omega
        have hY_cov : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2 :=
          hTF_pair.2 (by rw [hTF_eq21, hTF_9])
        refine ⟨fun a ha b hb hP => ?_, fun y hy => ?_⟩
        · have hab := mem_pair_ne hP
          have hp_in : ({a, b} : B) ∈ TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) :=
            hY_cov.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
          obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp_in
          have hsub : ({a, b} : B) ⊆ ({a, b} : B) ∩ T.1 := subset_inter Subset.rfl ((mem_powersetCard.mp hpT).1.trans inter_subset_left)
          have hne : ({a, b} : B) ≠ T.1 := fun h => by have c1 := pair2 hP; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
          have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hP).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
          rw [card_pair hab] at hc'; omega
        · have hcov_y : Y.erase y ⊆ (TF.filter fun T => y ∈ T.1).biUnion fun T => (T.1 ∩ Y).erase y := fun w hw => by
            have hwy := (mem_erase.mp hw).1; have hwY := (mem_erase.mp hw).2
            have hp_in : ({y, w} : B) ∈ TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) :=
              hY_cov.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hy, hwY], card_pair hwy.symm⟩
            obtain ⟨T, hT, hpT⟩ := mem_biUnion.mp hp_in
            have hsub := (mem_powersetCard.mp hpT).1
            exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, (mem_inter.mp (hsub (by simp))).1⟩, mem_erase.mpr ⟨hwy, hsub (by simp)⟩⟩
          have hle := (card_le_card hcov_y).trans card_biUnion_le
          have hle2 : ∑ T ∈ TF.filter (fun T => y ∈ T.1), ((T.1 ∩ Y).erase y).card ≤ 2 * (TF.filter fun T => y ∈ T.1).card := by
            calc _ ≤ ∑ _T ∈ TF.filter (fun T => y ∈ T.1), 2 := sum_le_sum fun T hT => by
                    have h1 : ((T.1 ∩ Y).erase y).card ≤ (T.1.erase y).card := card_le_card (erase_subset_erase y inter_subset_left)
                    rw [card_erase_of_mem (mem_filter.mp hT).2, h3_triples hC T.1 T.2] at h1; exact h1
              _ = 2 * (TF.filter fun T => y ∈ T.1).card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [card_erase_of_mem hy, hY6] at hle; omega
      -- Now split cleanly on E_R9 = 1 vs E_R9 = 0!
      by_cases hER9_1 : E_R9.card = 1
      · -- E_R9 = 1 forces E_cross = 17, pd u = 6, E_in = 2, ac u = 1 = |P_u|, |P_v8| = 2, ac v8 = 3, P.card = 3!
        have hEcross17 : E_cross.card = 17 := by omega
        have hpdu6 : pd M u = 6 := by omega
        have hEin2 : E_in.card = 2 := by omega
        have hacu1 : ac A u = 1 := by have := rd_add_ac hA u; omega
        have hPu1 : (P.filter fun p => u ∈ p.1).card = 1 := by have := card_pos.mpr hPu_pos; omega
        have hPv8_2 : (P.filter fun p => v8 ∈ p.1).card = 2 := by omega
        have hacv8_3 : ac A v8 = 3 := by omega
        have hout1 : ((used c A v8) \ Fx).card ≤ 1 := by omega
        obtain ⟨hno_EY, hTF_deg3⟩ := hP3_props (by omega)
        -- Extract the 2 distinct edges p1, p2 ∈ P_v8 with endpoints y1 ≠ y2 in Y!
        obtain ⟨p1, p2, hp12, hPv8_eq⟩ := card_eq_two.mp hPv8_2
        have hp1_m : p1 ∈ P.filter (fun q => v8 ∈ q.1) := hPv8_eq.symm ▸ by simp
        have hp2_m : p2 ∈ P.filter (fun q => v8 ∈ q.1) := hPv8_eq.symm ▸ by simp
        obtain ⟨_, y1, hy1Y, z1, _, hp1_eq, _, _⟩ := hP_struct p1 (mem_filter.mp hp1_m).1
        obtain ⟨_, y2, hy2Y, z2, _, hp2_eq, _, _⟩ := hP_struct p2 (mem_filter.mp hp2_m).1
        have hz1_v8 : z1 = v8 := by
          have hm := (mem_filter.mp hp1_m).2; rw [hp1_eq] at hm
          exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun h => hv8_nY (h ▸ hy1Y)))).symm
        have hz2_v8 : z2 = v8 := by
          have hm := (mem_filter.mp hp2_m).2; rw [hp2_eq] at hm
          exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun h => hv8_nY (h ▸ hy2Y)))).symm
        rw [hz1_v8] at hp1_eq; rw [hz2_v8] at hp2_eq
        have hy12 : y1 ≠ y2 := fun h => (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1_m).1).1 p2 (mem_filter.mp (mem_filter.mp hp2_m).1).1 hp12).1
          (hp1_eq.trans (h ▸ hp2_eq.symm))
        -- For EACH y ∈ {y1, y2}: td y = 4, pd y = 3, rd y = 1, {u, y} ∉ Pairs M, so y sends ≥ 1 edge to R9 \ Y!
        have hy_edge_R9 (p : Entry) (hp : p ∈ P.filter (fun q => v8 ∈ q.1)) (y : V) (hyY : y ∈ Y) (hp1 : p.1 = {y, v8}) :
            ∃ w ∈ R9 \ Y, ({y, w} : B) ∈ E_R9 := by
          have hy_u6 := hy_u6_of_out1 hout1 p hp y hyY hp1
          have hy_R9 : y ∈ R9 := hY_sub_R9 hyY
          have hy_td3 : 3 ≤ td M y := by by_contra! h; exact (mem_sdiff.mp hy_R9).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have hy_rd1 : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_nb.mp hyY, by simp⟩⟩
          have hy_uc := used_card hc hA y; have hy_rac := rd_add_ac hA y; have hy_db := d_bound hC y
          -- Kill td y = 3 (if pd y = 5 then E_R9 ≥ 2; if pd y = 4 then ∑_{R9} pd ≤ 18 contradicting 17 + 2 = 19)!
          have hy_td4 : td M y = 4 := by
            by_contra hne
            have htd3 : td M y = 3 := by omega
            by_cases hpd5 : pd M y = 5
            · have hsub : ((nb (Pairs M) y) \ S2).image (fun w => ({y, w} : B)) ⊆ E_R9 := fun e he => by
                obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                exact mem_filter.mpr ⟨mem_nb.mp (mem_sdiff.mp hw).1,
                  insert_subset_iff.mpr ⟨hy_R9, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)⟩⟩
              have hinj : Set.InjOn (fun w => ({y, w} : B)) (((nb (Pairs M) y) \ S2 : B) : Set V) := fun w1 hw1 w2 hw2 heq => by
                dsimp only at heq; exact mem_singleton.mp ((mem_insert.mp (show w1 ∈ ({y, w2} : B) by rw [← heq]; simp)).resolve_left (mem_pair_ne (mem_nb.mp (mem_sdiff.mp hw1).1)).symm)
              have hc' := card_le_card hsub; rw [card_image_of_injOn hinj] at hc'
              have hsd := card_sdiff_add_card_inter (nb (Pairs M) y) S2
              have hle3 : ((nb (Pairs M) y) ∩ S2).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS2_3)
              have hnb : (nb (Pairs M) y).card = pd M y := nb_card (E := Pairs M) (fun _ he => pair2 he) y
              omega
            · have hpd4 : pd M y = 4 := by omega
              have hpd_R9_le18 : ∑ v ∈ R9, pd M v + 2 * ∑ v ∈ R9, td M v ≤ 98 := by
                rw [mul_sum, ← sum_add_distrib, ← add_sum_erase _ _ hy_R9]
                have hrest : ∑ v ∈ R9.erase y, (pd M v + 2 * td M v) ≤ 88 := by
                  calc _ ≤ ∑ _v ∈ R9.erase y, 11 := sum_le_sum fun v _ => d_bound hC v
                    _ = 88 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hy_R9, hR9_card]
                omega
              omega
          have hy_rd_eq1 : rd M A y = 1 := by omega
          have hy_pd3 : pd M y = 3 := by omega
          -- {u, y} ∉ Pairs M (since rd y = 1 forbids rem, and ac u = 1 = |P_u| forbids A because y uses all 4 Fx colors via 3 triples in TF + p)!
          have hnot_uy : ({u, y} : B) ∉ Pairs M := fun huyP => by
            by_cases hrem : ({u, y} : B) ∈ remaining M A
            · have hsub : ({x, u} : B) ⊆ nb (remaining M A) y :=
                insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyY),
                  singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hrem))⟩
              have h := card_le_card hsub
              rw [card_pair hu_nx.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h
              change 2 ≤ rd M A y at h; omega
            · have himg : ({u, y} : B) ∈ A.image Prod.fst := by by_contra h; exact hrem (mem_sdiff.mpr ⟨huyP, h⟩)
              obtain ⟨qu, hquA, hqu_fst⟩ := mem_image.mp himg
              have hai_u_eq : ai A u = P.filter (fun q => u ∈ q.1) := (eq_of_subset_of_card_le
                (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
                (by rw [hPu1]; exact le_of_eq hacu1)).symm
              have hqm : qu ∈ P.filter (fun q => u ∈ q.1) := hai_u_eq ▸ mem_filter.mpr ⟨hquA, by rw [hqu_fst]; simp⟩
              have hqu_Fx : qu.2 ∈ Fx := (mem_filter.mp (mem_filter.mp hqm).1).2.1
              have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hpFx := (mem_filter.mp (mem_filter.mp hp).1).2.1
              have hne_p : qu ≠ p := fun h => by
                have : u ∈ ({y, v8} : B) := by rw [← hp1, ← h, hqu_fst]; simp
                rcases mem_insert.mp this with h' | h'; exact hu_nY (h' ▸ hyY); exact hu_nv8 (mem_singleton.mp h')
              have hqu_ne_pc : qu.2 ≠ p.2 := fun heq =>
                disjoint_left.mp ((hA.2 qu hquA p hpA hne_p).2 heq) (by rw [hqu_fst]; simp : y ∈ qu.1) (by rw [hp1]; simp : y ∈ p.1)
              have hsub_c : ((TF.filter fun T => y ∈ T.1).image c) ⊆ (Fx.erase p.2).erase qu.2 := fun j hj => by
                obtain ⟨T, hT, rfl⟩ := mem_image.mp hj
                refine mem_erase.mpr ⟨fun h => disjoint_left.mp ((hA.1 qu hquA).2 T h) (mem_filter.mp hT).2 (by rw [hqu_fst]; simp),
                  mem_erase.mpr ⟨fun h => disjoint_left.mp ((hA.1 p hpA).2 T h) (mem_filter.mp hT).2 (by rw [hp1]; simp),
                    (mem_filter.mp (mem_filter.mp hT).1).2⟩⟩
              have hinj_c : Set.InjOn c ((TF.filter fun T => y ∈ T.1 : Finset ↑(Triples M)) : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
                by_contra hne; exact hc T1 T2 hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
              have hc' := card_le_card hsub_c
              rw [card_image_of_injOn hinj_c, card_erase_of_mem (mem_erase.mpr ⟨hqu_ne_pc, hqu_Fx⟩),
                  card_erase_of_mem hpFx, hFx4] at hc'
              have hle2 : (TF.filter fun T => y ∈ T.1).card ≤ 2 := by convert hc'
              have := hTF_deg3 y hyY; omega
          have hpos : 0 < ((nb (Pairs M) y) \ ({x, v8} : B)).card := by
            have hsd := card_sdiff_add_card_inter (nb (Pairs M) y) {x, v8}
            have hle2 : ((nb (Pairs M) y) ∩ {x, v8}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
            have hnb : (nb (Pairs M) y).card = pd M y := nb_card (E := Pairs M) (fun _ he => pair2 he) y
            omega
          obtain ⟨w, hw⟩ := card_pos.mp hpos
          have hwP := mem_nb.mp (mem_sdiff.mp hw).1; have hwn2 := (mem_sdiff.mp hw).2
          have hw_nY : w ∉ Y := fun hwY => hno_EY y hyY w hwY hwP
          have hw_R9 : w ∈ R9 := mem_sdiff.mpr ⟨mem_univ _, fun hwS => by
            rw [hS2_eq] at hwS; rcases mem_insert.mp hwS with rfl | h
            · exact hwn2 (by simp)
            · rcases mem_insert.mp h with rfl | h'; exact hwn2 (by simp); exact hnot_uy (by rw [pair_comm, ← mem_singleton.mp h']; exact hwP)⟩
          exact ⟨w, mem_sdiff.mpr ⟨hw_R9, hw_nY⟩, mem_filter.mpr ⟨hwP, insert_subset_iff.mpr ⟨hy_R9, singleton_subset_iff.mpr hw_R9⟩⟩⟩
        obtain ⟨w1, hw1, he1⟩ := hy_edge_R9 p1 hp1_m y1 hy1Y hp1_eq
        obtain ⟨w2, hw2, he2⟩ := hy_edge_R9 p2 hp2_m y2 hy2Y hp2_eq
        have he12 : ({y1, w1} : B) ≠ {y2, w2} := fun h => by
          have hy1_in : y1 ∈ ({y2, w2} : B) := by rw [← h]; simp
          rcases mem_insert.mp hy1_in with h' | h'
          · exact hy12 h'
          · exact (mem_sdiff.mp hw2).2 (mem_singleton.mp h' ▸ hy1Y)
        have h2le : 2 ≤ E_R9.card := by
          have := card_le_card (show ({({y1, w1} : B), {y2, w2}} : S) ⊆ E_R9 by simp [insert_subset_iff, he1, he2])
          rwa [card_pair he12] at this
        omega
      -- E_R9 = 0! Every y ∈ Y has nb (Pairs M) y ⊆ S2 = {x, v8, u}, so pd M y ≤ 3!
      have hER9_0 : E_R9.card = 0 := by omega
      have hpd_Y_le3 (y : V) (hyY : y ∈ Y) : nb (Pairs M) y ⊆ S2 ∧ pd M y ≤ 3 := by
        have hsub : nb (Pairs M) y ⊆ S2 := fun w hw => by
          by_contra hw_nS
          have hmem : ({y, w} : B) ∈ E_R9 := mem_filter.mpr ⟨mem_nb.mp hw,
            insert_subset_iff.mpr ⟨hY_sub_R9 hyY, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hw_nS⟩)⟩⟩
          exact notMem_empty _ (card_eq_zero.mp hER9_0 ▸ hmem)
        have hc' := card_le_card hsub; rw [nb_card (E := Pairs M) (fun _ he => pair2 he) y, hS2_3] at hc'
        exact ⟨hsub, hc'⟩
      -- First handle ac A u = 2 = |P_u| (works for BOTH |P_v8| = 2 and |P_v8| = 1)!
      by_cases hPu_eq2 : (P.filter fun p => u ∈ p.1).card = 2
      · have hacu_2 : ac A u = 2 := by omega
        have hpdu_7 : pd M u = 7 := by have := rd_add_ac hA u; omega
        have hru_5' : rd M A u = 5 := by have := rd_add_ac hA u; omega
        -- Since ac u = |P_u|, neither {x, u} nor {v8, u} can be in A!
        have hnot_xu_in : ({x, u} : B) ∉ E_in := fun h => by have := hxz_inc u huZ h; omega
        have hEin_ge2 : 2 ≤ E_in.card := by omega
        have hEin2 : E_in.card = 2 := by omega
        have hEin_nx1 : (E_in.filter (x ∉ ·)).card = 1 := by
          have := card_filter_add_card_filter_not (s := E_in) (p := fun e => x ∈ e); omega
        -- Therefore {v8, u} ∈ E_in ⊆ Pairs M, and since ac u = |P_u|, {v8, u} ∈ remaining M A!
        have hv8u_P : ({v8, u} : B) ∈ Pairs M := by
          obtain ⟨e, he⟩ := card_pos.mp (by rw [hEin_nx1]; decide : 0 < (E_in.filter (x ∉ ·)).card)
          have heIn := (mem_filter.mp he).1; have hnx := (mem_filter.mp he).2
          have he_eq : e = {v8, u} := eq_of_subset_of_card_le
            (fun w hw => by have hwS := (mem_filter.mp heIn).2 hw; rw [hS2_eq] at hwS; exact (mem_insert.mp hwS).resolve_left (fun (h : w = x) => hnx (h ▸ hw)))
            (by rw [card_pair hu_nv8.symm, pair2 (mem_filter.mp heIn).1])
          exact he_eq ▸ (mem_filter.mp heIn).1
        have hai_u_eq : ai A u = P.filter (fun p => u ∈ p.1) := (eq_of_subset_of_card_le
          (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
          (by rw [hPu_eq2]; exact le_of_eq hacu_2)).symm
        have hv8u_rem : ({v8, u} : B) ∈ remaining M A := by
          refine mem_sdiff.mpr ⟨hv8u_P, fun himg => ?_⟩
          obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
          have hq_ai_u : q ∈ ai A u := mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩
          have hqm : q ∈ P.filter (fun p => u ∈ p.1) := hai_u_eq ▸ hq_ai_u
          obtain ⟨_, y, hyY, _, _, hp1, _, _⟩ := hP_struct q (mem_filter.mp hqm).1
          have hy_in : y ∈ ({v8, u} : B) := by rw [← hqf, hp1]; simp
          rcases mem_insert.mp hy_in with h1 | h2
          · exact hv8_nY (h1 ▸ hyY)
          · exact hu_nY (mem_singleton.mp h2 ▸ hyY)
        -- v8 has 5 rem-neighbors: {v8, u}, not x (since x ∈ S2 and {x, v8} ∉ rem), so 4 in R9; |R9 \ Y| = 3 => ∃ yv ∈ Y with {v8, yv} ∈ rem!
        have hex_yv : ∃ yv ∈ Y, ({v8, yv} : B) ∈ remaining M A := by
          have hsub : nb (remaining M A) v8 ⊆ insert u (R9 \ Y) ∪ Y := fun w hw => by
            have hrem := mem_nb.mp hw
            by_cases hwY : w ∈ Y
            · exact mem_union_right _ hwY
            · refine mem_union_left _ ?_
              by_cases hwu : w = u
              · rw [hwu]; simp
              · refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hwS => ?_⟩, hwY⟩)
                rw [hS2_eq] at hwS; rcases mem_insert.mp hwS with rfl | h
                · exact hv8_nY (mem_nb.mpr (by rw [pair_comm]; exact hrem))
                · rcases mem_insert.mp h with rfl | h'
                  · exact mem_pair_ne (mem_sdiff.mp hrem).1 rfl
                  · exact hwu (mem_singleton.mp h')
          by_contra! hno
          have hsub2 : nb (remaining M A) v8 ⊆ insert u (R9 \ Y) := fun w hw =>
            (mem_union.mp (hsub hw)).resolve_right (fun hwY => hno w hwY (mem_nb.mp hw))
          have hR9Y_3 : (R9 \ Y).card = 3 := by rw [card_sdiff_of_subset hY_sub_R9, hR9_card, hY6]
          have hc' := card_le_card hsub2
          rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v8] at hc'
          have hle4 : (insert u (R9 \ Y)).card ≤ 4 := (card_insert_le _ _).trans (by omega)
          change rd M A v8 ≤ _ at hc'; omega
        obtain ⟨yv, hyvY, hv8yv_rem⟩ := hex_yv
        -- yv has rd yv ≥ 2 ({x, yv}, {v8, yv}), pd yv ≤ 3 => ac yv ≤ 1, td yv ≤ 4 => |used yv| ≤ 5, |used yv \ Fx| ≤ 1!
        have hyv_rd2 : 2 ≤ rd M A yv := by
          have hsub : ({x, v8} : B) ⊆ nb (remaining M A) yv :=
            insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyvY),
              singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hv8yv_rem))⟩
          have h := card_le_card hsub
          rw [card_pair hxv8, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) yv] at h; exact h
        have hyv_pd_le3 := (hpd_Y_le3 yv hyvY).2
        have hyv_rac := rd_add_ac hA yv; have hyv_db := d_bound hC yv; have hyv_uc := used_card hc hA yv
        have hFx_yv : Fx ⊆ used c A yv := fun j hj => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyvY)
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
        have hyv_out_le1 : ((used c A yv) \ Fx).card ≤ 1 := by
          rw [card_sdiff_of_subset hFx_yv, hFx4]; omega
        exact t15_er0_pu2_contra hC h8 hc hA hm hcard (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.1)
          hux3 hyvY hv8yv_rem hv8u_rem (by change ((used c A v8) \ Fx).card ≤ 2; omega) hyv_out_le1 hFx_yv hyv_rd2
          (hS2_eq ▸ (hpd_Y_le3 yv hyvY).1) hyv_pd_le3 htdu2 hacu_2 hPu_eq2 hai_u_eq
      -- Otherwise |P_u| = 1, |P_v8| = 2, ac v8 = 3, P.card = 3, E_R9 = 0!
      have hPu1 : (P.filter fun p => u ∈ p.1).card = 1 := by have := card_pos.mpr hPu_pos; omega
      have hPv8_2 : (P.filter fun p => v8 ∈ p.1).card = 2 := by omega
      have hacv8_3 : ac A v8 = 3 := by omega
      have hout1 : ((used c A v8) \ Fx).card ≤ 1 := by omega
      obtain ⟨_, hTF_deg3⟩ := hP3_props (by omega)
      -- Both y1, y2 ∈ P_v8 have |used y| ≥ 6 and pd y ≤ 3 => td y = 4, ac y = 2, rd y = 1, pd y = 3,
      -- forcing BOTH {u, y1} ∈ A and {u, y2} ∈ A with colors ∉ Fx => ac A u ≥ |P_u| + 2 = 3 > 2!
      obtain ⟨p1, p2, hp12, hPv8_eq⟩ := card_eq_two.mp hPv8_2
      have hp1_m : p1 ∈ P.filter (fun q => v8 ∈ q.1) := hPv8_eq.symm ▸ by simp
      have hp2_m : p2 ∈ P.filter (fun q => v8 ∈ q.1) := hPv8_eq.symm ▸ by simp
      obtain ⟨_, y1, hy1Y, z1, _, hp1_eq, _, _⟩ := hP_struct p1 (mem_filter.mp hp1_m).1
      obtain ⟨_, y2, hy2Y, z2, _, hp2_eq, _, _⟩ := hP_struct p2 (mem_filter.mp hp2_m).1
      have hz1_v8 : z1 = v8 := by
        have hm := (mem_filter.mp hp1_m).2; rw [hp1_eq] at hm
        exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun h => hv8_nY (h ▸ hy1Y)))).symm
      have hz2_v8 : z2 = v8 := by
        have hm := (mem_filter.mp hp2_m).2; rw [hp2_eq] at hm
        exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun h => hv8_nY (h ▸ hy2Y)))).symm
      rw [hz1_v8] at hp1_eq; rw [hz2_v8] at hp2_eq
      have hy12 : y1 ≠ y2 := fun h => (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1_m).1).1 p2 (mem_filter.mp (mem_filter.mp hp2_m).1).1 hp12).1
        (hp1_eq.trans (h ▸ hp2_eq.symm))
      have hget_qu (p : Entry) (hp : p ∈ P.filter (fun q => v8 ∈ q.1)) (y : V) (hyY : y ∈ Y) (hp1 : p.1 = {y, v8}) :
          ∃ q ∈ ai A u, q.1 = {u, y} ∧ q.2 ∉ Fx := by
        have hy_u6 := hy_u6_of_out1 hout1 p hp y hyY hp1
        have hy_pd_le3 := (hpd_Y_le3 y hyY).2
        have hy_rd1 : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_nb.mp hyY, by simp⟩⟩
        have hy_uc := used_card hc hA y; have hy_rac := rd_add_ac hA y; have hy_db := d_bound hC y
        have hy_pd3 : pd M y = 3 := by omega
        have hy_rd_eq1 : rd M A y = 1 := by omega
        have hnb_eq : nb (Pairs M) y = S2 := eq_of_subset_of_card_le (hpd_Y_le3 y hyY).1
          (by rw [nb_card (E := Pairs M) (fun _ he => pair2 he) y, hS2_3]; change 3 ≤ pd M y; omega)
        have huyP : ({u, y} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp (hnb_eq.symm ▸ hu_S2)
        have hnot_rem : ({u, y} : B) ∉ remaining M A := fun hrem => by
          have hsub : ({x, u} : B) ⊆ nb (remaining M A) y :=
            insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyY),
              singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hrem))⟩
          have h := card_le_card hsub
          rw [card_pair hu_nx.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h
          change 2 ≤ rd M A y at h; omega
        have himg : ({u, y} : B) ∈ A.image Prod.fst := by by_contra h; exact hnot_rem (mem_sdiff.mpr ⟨huyP, h⟩)
        obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
        have hq_nFx : q.2 ∉ Fx := fun hqFx => by
          have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hpFx := (mem_filter.mp (mem_filter.mp hp).1).2.1
          have hne_p : q ≠ p := fun h => by
            have : u ∈ ({y, v8} : B) := by rw [← hp1, ← h, hqf]; simp
            rcases mem_insert.mp this with h' | h'; exact hu_nY (h' ▸ hyY); exact hu_nv8 (mem_singleton.mp h')
          have hq_ne_pc : q.2 ≠ p.2 := fun heq =>
            disjoint_left.mp ((hA.2 q hqA p hpA hne_p).2 heq) (by rw [hqf]; simp : y ∈ q.1) (by rw [hp1]; simp : y ∈ p.1)
          have hsub_c : ((TF.filter fun T => y ∈ T.1).image c) ⊆ (Fx.erase p.2).erase q.2 := fun j hj => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hj
            refine mem_erase.mpr ⟨fun h => disjoint_left.mp ((hA.1 q hqA).2 T h) (mem_filter.mp hT).2 (by rw [hqf]; simp),
              mem_erase.mpr ⟨fun h => disjoint_left.mp ((hA.1 p hpA).2 T h) (mem_filter.mp hT).2 (by rw [hp1]; simp),
                (mem_filter.mp (mem_filter.mp hT).1).2⟩⟩
          have hinj_c : Set.InjOn c ((TF.filter fun T => y ∈ T.1 : Finset ↑(Triples M)) : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
            by_contra hne; exact hc T1 T2 hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
          have hc' := card_le_card hsub_c
          rw [card_image_of_injOn hinj_c, card_erase_of_mem (mem_erase.mpr ⟨hq_ne_pc, hqFx⟩),
              card_erase_of_mem hpFx, hFx4] at hc'
          have hle2 : (TF.filter fun T => y ∈ T.1).card ≤ 2 := by convert hc'
          have := hTF_deg3 y hyY; omega
        exact ⟨q, mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩, hqf, hq_nFx⟩
      obtain ⟨q1, hq1_ai, hq1_fst, hq1_nFx⟩ := hget_qu p1 hp1_m y1 hy1Y hp1_eq
      obtain ⟨q2, hq2_ai, hq2_fst, hq2_nFx⟩ := hget_qu p2 hp2_m y2 hy2Y hp2_eq
      have hq12 : q1 ≠ q2 := fun h => by
        have hy1_in : y1 ∈ ({u, y2} : B) := by rw [← hq2_fst, ← h, hq1_fst]; simp
        rcases mem_insert.mp hy1_in with h' | h'; exact hu_nY (h' ▸ hy1Y); exact hy12 (mem_singleton.mp h')
      obtain ⟨pu, hpu_m⟩ := hPu_pos
      have hpu_ai : pu ∈ ai A u := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hpu_m).1).1, (mem_filter.mp hpu_m).2⟩
      have hpu_Fx : pu.2 ∈ Fx := (mem_filter.mp (mem_filter.mp hpu_m).1).2.1
      have hq1_npu : q1 ≠ pu := fun h => hq1_nFx (h ▸ hpu_Fx)
      have hq2_npu : q2 ≠ pu := fun h => hq2_nFx (h ▸ hpu_Fx)
      have hsub3 : ({q1, q2, pu} : Assign) ⊆ ai A u := by simp [insert_subset_iff, hq1_ai, hq2_ai, hpu_ai]
      have hc3 := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hq12, hq1_npu]), card_pair hq2_npu] at hc3
      change 3 ≤ ac A u at hc3; omega
    · -- S2.card ≤ 2!
      have hS2_le2 : S2.card ≤ 2 := by omega
      have hZ_le1 : Z_out.card ≤ 1 := by
        have h1 : Z_out.card ≤ (S2.erase x).card := card_le_card sdiff_subset
        rw [card_erase_of_mem hxS2] at h1; omega
      have hP_le3 : P.card ≤ 3 := by
        rw [hP_le_Zout]
        calc _ ≤ ∑ _z ∈ Z_out, 3 := sum_le_sum fun z hz => by have := hPz_le z hz; have := h8 z; omega
          _ = 3 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 3 := by omega
      have h0Fx : (0 : I) ∈ Fx := by by_contra h0; rw [if_neg h0] at hTF_card; omega
      rw [if_pos h0Fx] at hTF_card
      have hP3 : P.card = 3 := by omega
      have hTF_eq21 : ∑ T ∈ TF, (T.1 ∩ Y).card = 21 := by omega
      have hTF_9 : TF.card = 9 := by omega
      have hY_cov : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2 :=
        hTF_pair.2 (by rw [hTF_eq21, hTF_9])
      have hno_EY (a b : V) (ha : a ∈ Y) (hb : b ∈ Y) : ({a, b} : B) ∉ Pairs M := fun hP => by
        have hab := mem_pair_ne hP
        have hp_in : ({a, b} : B) ∈ TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) :=
          hY_cov.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
        obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp_in
        have hsub : ({a, b} : B) ⊆ ({a, b} : B) ∩ T.1 := subset_inter Subset.rfl ((mem_powersetCard.mp hpT).1.trans inter_subset_left)
        have hne : ({a, b} : B) ≠ T.1 := fun h => by have c1 := pair2 hP; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
        have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hP).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
        rw [card_pair hab] at hc'; omega
      -- Since 0 ∈ Fx, x ≠ v9, so S2 = {x, v9} and Z_out = {v9}!
      have hxv9 : x ≠ v9 := fun h => by
        obtain ⟨t0, ht0⟩ := card_pos.mp (by change 0 < td M v9; omega : 0 < ((Triples M).filter (v9 ∈ ·)).card)
        have h0_in : (0 : I) ∈ used c A x :=
          h.symm ▸ mem_union_left _ (mem_tc.mpr ⟨⟨t0, (mem_filter.mp ht0).1⟩, (mem_filter.mp ht0).2, hv90 _ (mem_filter.mp ht0).2⟩)
        exact (mem_sdiff.mp h0Fx).2 h0_in
      have hS2_2 : S2.card = 2 := by
        have := card_le_card (show ({x, v9} : B) ⊆ S2 by simp [insert_subset_iff, hxS2, hv9_S2])
        rw [card_pair hxv9] at this; omega
      have hS2_eq : S2 = {x, v9} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hxS2, hv9_S2]) (by rw [card_pair hxv9, hS2_2])).symm
      have hZ_card1 : Z_out.card = 1 := by
        by_contra hne; have h0 : Z_out.card = 0 := by omega
        rw [card_eq_zero.mp h0, sum_empty] at hP_le_Zout; omega
      have hZ_eq : Z_out = {v9} := eq_of_subset_of_card_le
        (fun z hz => by
          have hzS := (mem_erase.mp (mem_sdiff.mp hz).1).2; rw [hS2_eq] at hzS
          exact (mem_insert.mp hzS).resolve_left (fun h => (mem_erase.mp (mem_sdiff.mp hz).1).1 h))
        (by rw [card_singleton, hZ_card1])
      have hv9Z : v9 ∈ Z_out := hZ_eq.symm ▸ mem_singleton_self v9
      have hv9_nY : v9 ∉ Y := (mem_sdiff.mp hv9Z).2
      have hPv9_3 : (P.filter fun p => v9 ∈ p.1).card = 3 := by rw [hP_le_Zout, hZ_eq, sum_singleton] at hP3; exact hP3
      obtain ⟨hrv9_5, hacv9_ge⟩ := hPz_info v9 hv9Z (card_pos.mp (by omega))
      have hacv9_3 : ac A v9 = 3 := by have := rd_add_ac hA v9; have := h8 v9; omega
      have hai_eq : ai A v9 = P.filter (fun p => v9 ∈ p.1) := (eq_of_subset_of_card_le
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
        (by rw [hPv9_3]; exact le_of_eq hacv9_3)).symm
      have hv9_u_sub : used c A v9 ⊆ Fx := fun j hj => by
        rcases mem_union.mp hj with ht | hp
        · obtain ⟨T, hv9T, rfl⟩ := mem_tc.mp ht; rw [hv90 T hv9T]; exact h0Fx
        · obtain ⟨p, hpA, hv9p, rfl⟩ := mem_pc.mp hp
          have hpm : p ∈ P.filter (fun q => v9 ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, hv9p⟩
          exact (mem_filter.mp (mem_filter.mp hpm).1).2.1
      let R10 := (univ : B) \ S2
      have hR10_card : R10.card = 10 := by dsimp [R10]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS2_2]
      have hY_sub_R10 : Y ⊆ R10 := fun y hy => mem_sdiff.mpr ⟨mem_univ _, fun hyS => by
        rw [hS2_eq] at hyS; rcases mem_insert.mp hyS with rfl | h'; exact hxY hy; exact hv9_nY (mem_singleton.mp h' ▸ hy)⟩
      have hR10_pd_le26 : ∑ v ∈ R10, pd M v ≤ 26 := by
        have hS2_td_le3 : ∑ w ∈ S2, td M w ≤ 3 := by
          rw [hS2_eq, sum_pair hxv9, hv9]; have := (mem_filter.mp hxS2).2; omega
        have htot := sum_td_all hC; rw [h15] at htot
        have hsp : ∑ v ∈ R10, td M v + ∑ w ∈ S2, td M w = ∑ v : V, td M v := sum_sdiff (subset_univ S2)
        have hR10_td_ge42 : 42 ≤ ∑ v ∈ R10, td M v := by omega
        have hdb : ∑ v ∈ R10, pd M v + 2 * ∑ v ∈ R10, td M v ≤ 110 := by
          rw [mul_sum, ← sum_add_distrib]
          calc _ ≤ ∑ _v ∈ R10, 11 := sum_le_sum fun v _ => d_bound hC v
            _ = 110 := by rw [sum_const, smul_eq_mul, hR10_card]
        omega
      let Y3 := Y.filter fun y => ∃ p ∈ P.filter (fun q => v9 ∈ q.1), p.1 = {y, v9}
      have hY3_3 : Y3.card = 3 := by
        have hsub : (P.filter fun p => v9 ∈ p.1).image (fun p => p.1.erase v9) ⊆ Y3.image singleton := fun s hs => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
          obtain ⟨_, y, hyY, z, hzZ, hp1, _, _⟩ := hP_struct p (mem_filter.mp hp).1
          have hzv9 : z = v9 := mem_singleton.mp (hZ_eq ▸ hzZ)
          rw [hzv9] at hp1
          have hne : v9 ≠ y := fun h => hv9_nY (h ▸ hyY)
          have her : p.1.erase v9 = {y} := by rw [hp1, pair_comm, erase_insert (by simp [hne])]
          rw [her]; exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hyY, p, hp, hp1⟩, rfl⟩
        have hinj : Set.InjOn (fun p : Entry => p.1.erase v9) ((P.filter fun p => v9 ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
          by_contra hne
          have hp1_eq : p1.1 = insert v9 (p1.1.erase v9) := (insert_erase (mem_filter.mp h1).2).symm
          have hp2_eq : p2.1 = insert v9 (p2.1.erase v9) := (insert_erase (mem_filter.mp h2).2).symm
          dsimp only at heq
          exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (hp1_eq.trans (by rw [heq]; exact hp2_eq.symm))
        have hc1 := card_le_card hsub; rw [card_image_of_injOn hinj, hPv9_3] at hc1
        have hc2 := hc1.trans card_image_le
        have hsub2 : Y3.image (fun y => ({y, v9} : B)) ⊆ (P.filter fun p => v9 ∈ p.1).image Prod.fst := fun e he => by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp he; obtain ⟨p, hp, hp1⟩ := (mem_filter.mp hy).2
          exact mem_image.mpr ⟨p, hp, hp1⟩
        have hinj2 : Set.InjOn (fun y => ({y, v9} : B)) (Y3 : Set V) := fun y1 hy1 y2 hy2 heq => by
          dsimp only at heq
          exact (mem_insert.mp (show y1 ∈ ({y2, v9} : B) by rw [← heq]; simp)).resolve_right
            (fun h => hv9_nY ((mem_singleton.mp h) ▸ (mem_filter.mp hy1).1))
        have hc3 := card_le_card hsub2; rw [card_image_of_injOn hinj2] at hc3
        have := hc3.trans (card_image_le.trans (le_of_eq hPv9_3)); omega
      have hY3_props (y : V) (hy : y ∈ Y3) : pd M y = 5 ∧ 3 ≤ ((nb (Pairs M) y) ∩ (R10 \ Y)).card := by
        obtain ⟨hyY, p, hp, hp1⟩ := mem_filter.mp hy
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hpFx := (mem_filter.mp (mem_filter.mp hp).1).2.1
        have hp_pair : (({y, v9} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
        have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hpFx).2
        have hFx_y : Fx ⊆ used c A y := fun j hj => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyY)
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
        have hy_full : used c A y = univ := by rw [← union_eq_left.mpr (hv9_u_sub.trans hFx_y), hrec]
        have hy_u7 : (used c A y).card = 7 := by rw [hy_full, card_univ, Fintype.card_fin]
        have hy_rd1 : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_nb.mp hyY, by simp⟩⟩
        have hy_td3 : 3 ≤ td M y := by by_contra! h; exact (mem_sdiff.mp (hY_sub_R10 hyY)).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        have := used_card hc hA y; have := rd_add_ac hA y; have := d_bound hC y
        have hpd5 : pd M y = 5 := by omega
        have hsub : (nb (Pairs M) y) \ S2 ⊆ (nb (Pairs M) y) ∩ (R10 \ Y) := fun w hw => by
          have hwP := mem_nb.mp (mem_sdiff.mp hw).1
          have hw_nY : w ∉ Y := fun hwY => hno_EY y w hyY hwY hwP
          exact mem_inter.mpr ⟨(mem_sdiff.mp hw).1, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩, hw_nY⟩⟩
        have hsd := card_sdiff_add_card_inter (nb (Pairs M) y) S2
        have hle2 : ((nb (Pairs M) y) ∩ S2).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hS2_2)
        have hnb : (nb (Pairs M) y).card = pd M y := nb_card (E := Pairs M) (fun _ he => pair2 he) y
        exact ⟨hpd5, by have := card_le_card hsub; omega⟩
      have hsum_Y : 18 ≤ ∑ y ∈ Y, pd M y := by
        have hsub : Y3 ⊆ Y := filter_subset _ _
        have hsp := sum_sdiff hsub (f := fun y => pd M y)
        have h1 : ∑ y ∈ Y3, pd M y = 15 := by
          calc _ = ∑ _y ∈ Y3, 5 := sum_congr rfl fun y hy => (hY3_props y hy).1
            _ = 15 := by rw [sum_const, smul_eq_mul, hY3_3]
        have h2 : 3 ≤ ∑ y ∈ Y \ Y3, pd M y := by
          calc 3 = (Y \ Y3).card := by rw [card_sdiff_of_subset hsub, hY6, hY3_3]
            _ = ∑ _y ∈ Y \ Y3, 1 := by simp
            _ ≤ _ := sum_le_sum fun y hy => card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨(mem_sdiff.mp (mem_nb.mp (mem_sdiff.mp hy).1)).1, by simp⟩⟩
        omega
      have hsum_out : 9 ≤ ∑ v ∈ R10 \ Y, pd M v := by
        have hcr := cross_count (E := Pairs M) Y3 (R10 \ Y)
        have hlo : 9 ≤ ∑ y ∈ Y3, ((nb (Pairs M) y) ∩ (R10 \ Y)).card := by
          calc 9 = ∑ _y ∈ Y3, 3 := by rw [sum_const, smul_eq_mul, hY3_3]
            _ ≤ _ := sum_le_sum fun y hy => (hY3_props y hy).2
        have hhi : ∑ v ∈ R10 \ Y, ((nb (Pairs M) v) ∩ Y3).card ≤ ∑ v ∈ R10 \ Y, pd M v :=
          sum_le_sum fun v _ => by
            have h := card_le_card (inter_subset_left (s₁ := nb (Pairs M) v) (s₂ := Y3))
            rwa [nb_card (E := Pairs M) (fun _ he => pair2 he) v] at h
        omega
      have hsp := sum_sdiff hY_sub_R10 (f := fun v => pd M v)
      omega
  -- PART 2: ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5)!
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    have hload_le4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u ≤ 4 := by
      have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have := pd_add_td_le_9 hC h8 u; have := rd_add_ac hA u; change td M u + (pd M u - 5) ≤ 4; omega
    have hload_eq4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u = 4 ↔ u ∈ high M := by
      have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have := pd_add_td_le_9 hC h8 u; have := rd_add_ac hA u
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
    -- Case 1: W ⊆ high M -> |W| = 3 -> killed by no_triangle_high!
    by_cases hWhigh : W ⊆ high M
    · have hW3 : W.card = 3 := by have := (card_le_card hWhigh).trans hhi_le3; omega
      have hdeg2_rem : ∀ v ∈ W, 2 ≤ ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card := fun v hv =>
        (hdeg2 v hv).trans (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
      exact no_triangle_high hC h8 hc hA hm hcard hW hWhigh hdeg2_rem hW3
    -- Case 2: ∃ v0 ∈ W \ high M!
    obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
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
    have huv0 : (used c A v0).card = 3 := by
      have := hv0_load3.1; change td M v0 + (pd M v0 - 5) = 3 at this
      have := rd_add_ac hA v0; have h5 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2; rw [used_card hc hA v0]; omega
    have htdv0 : td M v0 ≤ 3 := by have := hv0_load3.1; change td M v0 + (pd M v0 - 5) = 3 at this; omega
    have hh_used (h : V) (hhW : h ∈ W) (hhh : h ∈ high M) (hrem : ({v0, h} : B) ∈ remaining M A) :
        2 ≤ ac A h ∧ used c A h = univ \ used c A v0 := by
      have hrh : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
      have h9 := (mem_filter.mp hhh).2; have := pd_add_td_le_9 hC h8 h; have := d_bound hC h
      have := rd_add_ac hA h; have huc := used_card hc hA h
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
    have hmate (h : V) (hrem : ({v0, h} : B) ∈ remaining M A) (hac : 2 ≤ ac A h) (hu : used c A h = univ \ used c A v0) :
        ∃ Z : B, Z.card = 2 ∧ ∀ z ∈ Z, (∃ i, (({h, z} : B), i) ∈ A) ∧ rd M A z ≥ 4 ∧ td M z ≤ 3 ∧
          used c A v0 ⊆ used c A z ∧ z ≠ v0 ∧ z ≠ h1 ∧ z ≠ h2 := by
      change 2 ≤ (ai A h).card at hac
      obtain ⟨q1, hq1_ai, q2, hq2_ai, hq12⟩ := one_lt_card.mp (by omega : 1 < (ai A h).card)
      obtain ⟨z1, _, hq1_eq⟩ := ends (pair2 (hA.1 q1 (mem_filter.mp hq1_ai).1).1) (mem_filter.mp hq1_ai).2
      obtain ⟨z2, _, hq2_eq⟩ := ends (pair2 (hA.1 q2 (mem_filter.mp hq2_ai).1).1) (mem_filter.mp hq2_ai).2
      have hz12 : z1 ≠ z2 := fun h' => (hA.2 q1 (mem_filter.mp hq1_ai).1 q2 (mem_filter.mp hq2_ai).1 hq12).1 (hq1_eq.trans (h' ▸ hq2_eq.symm))
      refine ⟨{z1, z2}, card_pair hz12, fun z hz => ?_⟩
      obtain ⟨q, hq_ai, hq_eq⟩ : ∃ q ∈ ai A h, q.1 = {h, z} :=
        (mem_insert.mp hz).elim (fun h' => ⟨q1, hq1_ai, h' ▸ hq1_eq⟩) (fun h' => ⟨q2, hq2_ai, mem_singleton.mp h' ▸ hq2_eq⟩)
      have hq_pair : (({h, z} : B), q.2) ∈ A := by
        have hqA := (mem_filter.mp hq_ai).1; rcases q with ⟨e, i⟩; dsimp at hq_eq ⊢; rwa [← hq_eq]
      have hi_nv : q.2 ∉ used c A v0 := by have : q.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hq_pair, by simp, rfl⟩); rw [hu] at this; exact (mem_sdiff.mp this).2
      have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm hrem hq_pair hi_nv; have h5 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2; omega
      have hrec := recolor_no_common_free7 h8 hA hm hrem hq_pair hi_nv
      have hv_sub : used c A v0 ⊆ used c A z := fun j hj => (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left (by rw [hu]; simp [hj])
      have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hq_pair, by simp⟩⟩
      have htdz3 : td M z ≤ 3 := by have := rd_add_ac hA z; have := d_bound hC z; omega
      have hzv0 : z ≠ v0 := fun h' => (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hq_pair, by rw [h', pair_comm]⟩)
      have hzh1 : z ≠ h1 := fun h' => by obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (used c A v0).card); have h1j := hv_sub hj; rw [h', hu1] at h1j; exact (mem_sdiff.mp h1j).2 hj
      have hzh2 : z ≠ h2 := fun h' => by obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (used c A v0).card); have h2j := hv_sub hj; rw [h', hu2] at h2j; exact (mem_sdiff.mp h2j).2 hj
      exact ⟨⟨q.2, hq_pair⟩, hrz4, htdz3, hv_sub, hzv0, hzh1, hzh2⟩
    obtain ⟨Z12, hZ12_c, hZ12⟩ := hmate h1 hrem1 hac1 hu1
    obtain ⟨Z34, hZ34_c, hZ34⟩ := hmate h2 hrem2 hac2 hu2
    -- Any z ∈ Z12 ∩ Z34 lies in high M ⊆ S2!
    have hZint_high (z : V) (hz1 : z ∈ Z12) (hz2 : z ∈ Z34) : z ∈ high M := by
      obtain ⟨⟨i1, hi1⟩, hrz4, _, hv_sub, _, hzh1, _⟩ := hZ12 z hz1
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
      exact mem_filter.mpr ⟨mem_univ _, by have := used_card hc hA z; have := rd_add_ac hA z; omega⟩
    -- Split on S2.card = 3 vs S2.card ≤ 2!
    by_cases hS2_3 : S2.card = 3
    · obtain ⟨_, _, hR9_td40, _⟩ := s2_eq3_struct hC h15 hv8_td hv9 hS2_3
      let R9 := (univ : B) \ S2
      have hR9_card : R9.card = 9 := by dsimp [R9]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS2_3]
      let LR := (insert v0 (Z12 ∪ Z34)) \ S2
      have hLR_sub : LR ⊆ R9 := fun z hz => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
      have hLR_td3 (z : V) (hz : z ∈ LR) : td M z ≤ 3 := by
        rcases mem_insert.mp (mem_sdiff.mp hz).1 with rfl | hU
        · exact htdv0
        · exact (mem_union.mp hU).elim (fun h => (hZ12 z h).2.2.1) (fun h => (hZ34 z h).2.2.1)
      have hLR_ge3 : 3 ≤ LR.card := by
        have hdj_Z : Disjoint (Z12 \ S2) (Z34 \ S2) := disjoint_left.mpr fun z h1 h2 =>
          (mem_sdiff.mp h1).2 (hhi_sub_S2 (hZint_high z (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1))
        have hh1S : h1 ∈ S2 := hhi_sub_S2 hv0_load3.2.1
        have hh2S : h2 ∈ S2 := hhi_sub_S2 hv0_load3.2.2
        have hS2_er : ((S2.erase h1).erase h2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2S⟩), card_erase_of_mem hh1S, hS2_3]
        have hcap1 (Z : B) (hZ : ∀ z ∈ Z, z ≠ h1 ∧ z ≠ h2) : (Z ∩ S2).card ≤ 1 := by
          have hsub : Z ∩ S2 ⊆ (S2.erase h1).erase h2 := fun z hz =>
            mem_erase.mpr ⟨(hZ z (mem_inter.mp hz).1).2, mem_erase.mpr ⟨(hZ z (mem_inter.mp hz).1).1, (mem_inter.mp hz).2⟩⟩
          exact (card_le_card hsub).trans (le_of_eq hS2_er)
        by_cases hv0S : v0 ∈ S2
        · -- Then S2 = {v0, h1, h2}, so Z12 and Z34 are disjoint from S2 -> |LR| ≥ 4!
          have hS2_eq : S2 = {v0, h1, h2} := (eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hv0S, hh1S, hh2S])
            (by rw [card_insert_of_notMem (by simp [hv0h1.symm, hv0h2.symm]), card_pair hh12, hS2_3])).symm
          have hd1 : Z12 \ S2 = Z12 := sdiff_eq_left.mpr <| disjoint_left.mpr fun z hz hzS => by
            rw [hS2_eq] at hzS; rcases mem_insert.mp hzS with rfl | h
            · exact (hZ12 _ hz).2.2.2.2.1 rfl
            · rcases mem_insert.mp h with rfl | h'; exact (hZ12 _ hz).2.2.2.2.2.1 rfl; exact (hZ12 _ hz).2.2.2.2.2.2 (mem_singleton.mp h')
          have hd2 : Z34 \ S2 = Z34 := sdiff_eq_left.mpr <| disjoint_left.mpr fun z hz hzS => by
            rw [hS2_eq] at hzS; rcases mem_insert.mp hzS with rfl | h
            · exact (hZ34 _ hz).2.2.2.2.1 rfl
            · rcases mem_insert.mp h with rfl | h'; exact (hZ34 _ hz).2.2.2.2.2.1 rfl; exact (hZ34 _ hz).2.2.2.2.2.2 (mem_singleton.mp h')
          have hsub : (Z12 \ S2) ∪ (Z34 \ S2) ⊆ LR := fun z hz => by
            rcases mem_union.mp hz with h1' | h2'
            · exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp h1').1), (mem_sdiff.mp h1').2⟩
            · exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ (mem_sdiff.mp h2').1), (mem_sdiff.mp h2').2⟩
          have hc' := card_le_card hsub; rw [card_union_of_disjoint hdj_Z, hd1, hd2, hZ12_c, hZ34_c] at hc'; omega
        · -- v0 ∉ S2: v0, Z12 \ S2 (≥ 1), Z34 \ S2 (≥ 1) are pairwise disjoint in LR -> |LR| ≥ 3!
          have h1 : 1 ≤ (Z12 \ S2).card := by
            have := card_sdiff_add_card_inter Z12 S2
            have := hcap1 Z12 (fun z hz => ⟨(hZ12 z hz).2.2.2.2.2.1, (hZ12 z hz).2.2.2.2.2.2⟩); omega
          have h2 : 1 ≤ (Z34 \ S2).card := by
            have := card_sdiff_add_card_inter Z34 S2
            have := hcap1 Z34 (fun z hz => ⟨(hZ34 z hz).2.2.2.2.2.1, (hZ34 z hz).2.2.2.2.2.2⟩); omega
          have hv0_nU : v0 ∉ (Z12 \ S2) ∪ (Z34 \ S2) := fun h =>
            (mem_union.mp h).elim (fun h1' => (hZ12 v0 (mem_sdiff.mp h1').1).2.2.2.2.1 rfl)
              (fun h2' => (hZ34 v0 (mem_sdiff.mp h2').1).2.2.2.2.1 rfl)
          have hsub : insert v0 ((Z12 \ S2) ∪ (Z34 \ S2)) ⊆ LR := insert_subset_iff.mpr
            ⟨mem_sdiff.mpr ⟨mem_insert_self _ _, hv0S⟩, fun z hz =>
              (mem_union.mp hz).elim
                (fun h1' => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp h1').1), (mem_sdiff.mp h1').2⟩)
                (fun h2' => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ (mem_sdiff.mp h2').1), (mem_sdiff.mp h2').2⟩)⟩
          have hc' := card_le_card hsub; rw [card_insert_of_notMem hv0_nU, card_union_of_disjoint hdj_Z] at hc'; omega
      have hsp := sum_sdiff hLR_sub (f := fun v => td M v)
      have h1 : ∑ v ∈ LR, td M v ≤ 3 * LR.card := by
        calc _ ≤ ∑ _v ∈ LR, 3 := sum_le_sum hLR_td3
          _ = 3 * LR.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ R9 \ LR, td M v ≤ 5 * (R9 \ LR).card := by
        calc _ ≤ ∑ _v ∈ R9 \ LR, 5 := sum_le_sum fun v _ => td_le_5 hC v
          _ = 5 * (R9 \ LR).card := by rw [sum_const, smul_eq_mul, mul_comm]
      change ∑ v ∈ R9, td M v = 40 at hR9_td40
      have hcs := card_sdiff_of_subset hLR_sub
      have hLR_le9 : LR.card ≤ 9 := (card_le_card hLR_sub).trans (le_of_eq hR9_card)
      omega
    · -- S2.card ≤ 2 -> high M = {h1, h2} = S2, Z12 and Z34 disjoint -> ∑ td ≤ 44 < 45!
      have hhi_eq : high M = {h1, h2} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hv0_load3.2.1, hv0_load3.2.2])
        (by rw [card_pair hh12]; have := card_le_card hhi_sub_S2; omega)).symm
      have hZdj : Disjoint Z12 Z34 := disjoint_left.mpr fun z hz1 hz2 => by
        have hzh := hZint_high z hz1 hz2; rw [hhi_eq] at hzh
        rcases mem_insert.mp hzh with rfl | h'
        · exact (hZ12 _ hz1).2.2.2.2.2.1 rfl
        · exact (hZ12 _ hz1).2.2.2.2.2.2 (mem_singleton.mp h')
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
      have hsp1 : ∑ v ∈ univ \ (H ∪ L3), td M v + ∑ v ∈ H ∪ L3, td M v = ∑ v : V, td M v := sum_sdiff (subset_univ _)
      have h1 : ∑ v ∈ H, td M v ≤ 4 := by
        rw [show H = {h1, h2} from rfl, sum_pair hh12]
        have := (mem_filter.mp (hhi_sub_S2 hv0_load3.2.1)).2; have := (mem_filter.mp (hhi_sub_S2 hv0_load3.2.2)).2; omega
      have h2 : ∑ v ∈ L3, td M v ≤ 15 := by
        calc _ ≤ ∑ _v ∈ L3, 3 := sum_le_sum fun v hv =>
                (mem_insert.mp hv).elim (fun h => h ▸ htdv0) (fun hu => (mem_union.mp hu).elim (fun h => (hZ12 v h).2.2.1) (fun h => (hZ34 v h).2.2.1))
          _ = 15 := by rw [sum_const, smul_eq_mul, hL3_5]
      have h3 : ∑ v ∈ univ \ (H ∪ L3), td M v ≤ 25 := by
        calc _ ≤ ∑ _v ∈ univ \ (H ∪ L3), 5 := sum_le_sum fun v _ => td_le_5 hC v
          _ = 5 * ((univ : B) \ (H ∪ L3)).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 25 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdHL3, hH2, hL3_5]
      rw [sum_union hdHL3] at hsp1; omega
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

end E19T15Cert8

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  E19T15Cert8.solution
