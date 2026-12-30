import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-! Proof of H3.R1.H2.R1.H1.R1.H2.R1.H3: PairedSeven cert for |Triples M| = 13, |high M| = 4, max pd = 8. -/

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

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine
  Compatible Compatible.mk Absorbed Seed Seed.mk Load Tight HardEdges ForestOn MatchCertificate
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
/-- Under any paired 7-coloring and `pd ≤ 8`, optimal absorption leaves `rd ≤ 6` everywhere! -/
private lemma degree_six_bound {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 6 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYhi : Y.card ≤ 8 := by have := rd_add_ac hA x; have := h8 x; omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF_eq : F.card = 7 - (used c A x).card := by
    simp [F, card_sdiff_of_subset (subset_univ _)]
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    exact (mem_union.mp (heq.symm ▸ mem_univ i)).resolve_left (hFx i hi)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z_out := (univ : B) \ insert x Y
  have hP_mate (p : Entry) (hp : p ∈ P) :
      ∃ z ∈ Z_out, z ∈ p.1 ∧ (p.1 ∩ Y).card = 1 ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, hyz, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hrz := swap_rd_le7 h8 hA hm (mem_nb.mp hyY) hp_pair (hFx p.2 hiF)
    have hzx : z ≠ x := fun h => hFx p.2 hiF (mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp [h], rfl⟩))
    have hznotY : z ∉ Y := fun hzY => by
      have heb := edge_bound_nine hC h8 hc hA (fun _ _ => no_add hA hm hcard) (mem_nb.mp hzY)
      omega
    have hc1 : (p.1 ∩ Y).card = 1 := by
      have heq : p.1 ∩ Y = {y} := by
        ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hznotY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [heq, card_singleton]
    exact ⟨z, mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hznotY]⟩, by rw [hp1]; simp, hc1, hrz⟩
  have hsumP_eq : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card
        = ∑ p ∈ A.filter (fun p => p.2 ∈ F), if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0 :=
          sum_congr rfl fun p _ => by split_ifs with h; rfl; rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl fun p hp => (hP_mate p hp).choose_spec.2.2.1]; simp
  have hP_sum_Z : P.card = ∑ z ∈ Z_out, (P.filter fun p => z ∈ p.1).card := by
    have h1 : P.card = ∑ p ∈ P, (p.1 ∩ Z_out).card := by
      calc P.card = ∑ _p ∈ P, 1 := by simp
        _ = ∑ p ∈ P, (p.1 ∩ Z_out).card := sum_congr rfl fun p hp => by
              obtain ⟨z, hzZ, hzp, hc1, _⟩ := hP_mate p hp
              have hp2 := pair2 (hA.1 p (mem_filter.mp hp).1).1
              have hdj : Disjoint (p.1 ∩ Y) (p.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
                (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
              have hle2 : (p.1 ∩ Y).card + (p.1 ∩ Z_out).card ≤ 2 := by
                rw [← card_union_of_disjoint hdj]
                exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (le_of_eq hp2)
              have hge1 : 1 ≤ (p.1 ∩ Z_out).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzp, hzZ⟩⟩
              omega
    rw [h1]
    have h2 (p : Entry) : (p.1 ∩ Z_out).card = (Z_out.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
    simp only [h2, card_filter]; rw [Finset.sum_comm]
  have hPz_ub (z : V) (hz : z ∈ Z_out) : (P.filter fun p => z ∈ p.1).card ≤ 9 - rd M A x := by
    by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
      obtain ⟨z', hz'Z, hz'p, hc1, hrz⟩ := hP_mate p hpP
      have hzz' : z = z' := by
        by_contra hne'
        have hp2 := pair2 (hA.1 p (mem_filter.mp hpP).1).1
        have hsub : ({z, z'} : B) ⊆ p.1 ∩ Z_out := by simp [insert_subset_iff, hzp, hz, hz'p, hz'Z]
        have hge2 : 2 ≤ (p.1 ∩ Z_out).card := by have := card_le_card hsub; rwa [card_pair hne'] at this
        have hdj : Disjoint (p.1 ∩ Y) (p.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
        have hle2 : (p.1 ∩ Y).card + (p.1 ∩ Z_out).card ≤ 2 := by
          rw [← card_union_of_disjoint hdj]
          exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (le_of_eq hp2)
        omega
      subst hzz'
      have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      have := rd_add_ac hA z; have := h8 z; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hZ_card : Z_out.card = 11 - rd M A x := by
    dsimp [Z_out]; rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hxY, hY, card_univ, Fintype.card_fin]
    omega
  have hP_ub : P.card ≤ (11 - rd M A x) * (9 - rd M A x) := by
    rw [hP_sum_Z]
    calc _ ≤ ∑ _z ∈ Z_out, (9 - rd M A x) := sum_le_sum hPz_ub
      _ = Z_out.card * (9 - rd M A x) := by rw [sum_const, smul_eq_mul]
      _ = _ := by rw [hZ_card]
  have hccs := color_count_sharp hC hpaired Y F hcover
  rw [hsumP_eq] at hccs
  have hloadx := load_bound_nine hC h8 hc hA x
  by_cases h8x : rd M A x = 8
  · have hY8 : Y.card = 8 := by omega
    rw [hY8, show Nat.choose 8 2 = 28 by decide] at hccs
    rw [h8x] at hP_ub; omega
  · have h7x : rd M A x = 7 := by omega
    have hY7 : Y.card = 7 := by omega
    rw [hY7, show Nat.choose 7 2 = 21 by decide] at hccs
    rw [h7x] at hP_ub; omega

set_option maxHeartbeats 1600000 in
/-- Under a paired 7-coloring and `pd ≤ 8`, any vertex with `pd M x + td M x ≤ 8` has `rd M A x ≤ 5`! -/
private lemma degree_five_at_low_load {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) (hxload : pd M x + td M x ≤ 8) : rd M A x ≤ 5 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYeq : Y.card = 6 := by have := degree_six_bound hC h8 hc hpaired hA hm hcard x; omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hs := rd_add_ac hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)], used_card hc hA]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    exact (mem_union.mp ((no_add hA hm hcard hp hf).symm ▸ mem_univ i)).resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ 5 ≤ rd M A z ∧
      (rd M A z = 5 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = 6 ∧ (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := fun h => hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h8 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    have hrz5 : 5 ≤ rd M A z := by omega
    have hznotY : z ∉ Y := fun hzY => by
      have hzb := load_bound_nine hC h8 hc hA z
      have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy) hp (hFx i hi)
      have hhy : F ⊆ used c A y := fun j hj => hcover y hy j hj
      have hhz : F ⊆ used c A z := fun j hj => hcover z hzY j hj
      have hyl := load_bound_nine hC h8 hc hA y
      have hry5 : 5 ≤ rd M A y := by
        have hp' : (({z, y} : B), i) ∈ A := by rwa [pair_comm]
        have := swap_rd_le7 h8 hA hm (mem_nb.mp hzY) hp' (hFx i hi); omega
      have hint5 : 5 ≤ (used c A y ∩ used c A z).card := hF.trans (card_le_card (subset_inter hhy hhz))
      have hun := card_union_add_card_inter (used c A y) (used c A z)
      rw [hrec, card_univ, Fintype.card_fin] at hun; omega
    refine ⟨hxz.symm, hznotY, hrz5, fun h5 => ⟨D, hD, ht.2 (by omega), hDc, by omega, hrD, fun w hw => ?_⟩⟩
    obtain ⟨hwp, hwf⟩ := mem_sdiff.mp hw
    refine mem_sdiff.mpr ⟨hwp, fun hin => ?_⟩
    obtain ⟨q, hqD, hq1⟩ := mem_image.mp hin
    rcases mem_insert.mp hqD with rfl | hqer
    · dsimp at hq1
      have : z ∈ ({x, y} : B) := by rw [hq1]; simp
      rcases mem_insert.mp this with h | h
      · exact hxz h.symm
      · exact hyz (mem_singleton.mp h).symm
    · exact hwf (mem_image.mpr ⟨q, (mem_erase.mp hqer).2, hq1⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z : V, z ≠ x ∧ z ∉ Y ∧ p.1 = {y, z} ∧ 5 ≤ rd M A z ∧
        (rd M A z = 5 →
          ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
            rd M D z = 6 ∧ (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
            (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    obtain ⟨hzx, hzY, hrz5, hsw⟩ := hstep y z hyY p.2 hiF hp_pair
    exact ⟨y, hyY, z, hzx, hzY, hp1, hrz5, hsw⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ 5 ≤ rd M A z ∧
        (rd M A z = 5 →
          ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
            rd M D z = 6 ∧ (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
            (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p, hpP, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hyY, z', hzx, hzY, hp1, hrz5, hsw⟩ := hends p hpP
    have hzz' : z = z' := by
      have h1 := (mem_sdiff.mp hzp).1; rw [hp1] at h1
      exact (mem_insert.mp h1).resolve_left (fun h => (mem_sdiff.mp hzp).2 (h ▸ hyY)) |> mem_singleton.mp
    subst hzz'; exact ⟨hzx, hzY, hrz5, hsw⟩
  have hr (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y, hyY, z, _, hzY, hp1, _, _⟩ := hends p hp
    have h1 : p.1 ∩ Y = {y} := by
      ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hzY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
    have h2 : p.1 \ Y = {z} := by
      ext w; rw [hp1]; simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hwY⟩ => h.resolve_left (fun h' => hwY (h' ▸ hyY)), fun h => ⟨Or.inr h, h ▸ hzY⟩⟩
    rw [h1, h2, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F), if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0 :=
          sum_congr rfl fun p _ => by split_ifs with h; rfl; rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl fun p hp => (hr p hp).1]; simp
  have hP : 8 ≤ P.card := by
    have hcnt := color_count_sharp hC hpaired Y F hcover
    rw [hsumP, hYeq, show Nat.choose 6 2 = 15 by decide] at hcnt; omega
  have count_eq : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    rw [← sum_inter_incidences P Z Prod.fst]
    have h1 : ∑ p ∈ P, (p.1 ∩ Z).card = P.card := by
      calc _ = ∑ p ∈ P, (p.1 \ Y).card := sum_congr rfl fun p hp => by
                congr 1; ext z
                exact ⟨fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩,
                       fun h => mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p, hp, h⟩⟩⟩
        _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => (hr p hp).2
        _ = P.card := by simp
    exact h1.symm
  have cap_z (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 3 := by
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have := rd_add_ac hA z; have := (hZinfo z hz).2.2.1; have := h8 z; omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hsize : Z.card + O.card = 5 := by
    have h1 : (insert x (Y ∪ Z)).card + O.card = 12 := by
      dsimp [O]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_le_univ (insert x (Y ∪ Z)); rw [Fintype.card_fin] at this; omega
    rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ, hYeq] at h1; omega
  let Z₁ := Z.filter fun z => (P.filter fun p => z ∈ p.1).card ≤ 1
  let Z₂ := Z \ Z₁
  have hZ_split : Z₁.card + Z₂.card = Z.card := by
    dsimp [Z₂]; rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have hP_ub_Z : P.card ≤ 3 * Z₂.card + Z₁.card := by
    have hsp := sum_sdiff (filter_subset (fun z => (P.filter fun p => z ∈ p.1).card ≤ 1) Z)
      (f := fun z => (P.filter fun p => z ∈ p.1).card)
    rw [← count_eq] at hsp
    have h1 : ∑ z ∈ Z₁, (P.filter fun p => z ∈ p.1).card ≤ Z₁.card := by
      calc _ ≤ ∑ _z ∈ Z₁, 1 := sum_le_sum fun z hz => (mem_filter.mp hz).2
        _ = Z₁.card := by simp
    have h2 : ∑ z ∈ Z₂, (P.filter fun p => z ∈ p.1).card ≤ 3 * Z₂.card := by
      calc _ ≤ ∑ _z ∈ Z₂, 3 := sum_le_sum fun z hz => cap_z z (mem_sdiff.mp hz).1
        _ = 3 * Z₂.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change ∑ z ∈ Z₂, (P.filter fun p => z ∈ p.1).card + ∑ z ∈ Z₁, (P.filter fun p => z ∈ p.1).card = P.card at hsp
    omega
  -- edge_color: any edge {z, w} ∈ remaining M A between z, w ∈ Z forces z ∈ Z₁!
  have low_of_edge (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) (hzw : ({z, w} : B) ∈ remaining M A) : z ∈ Z₁ := by
    have hn := mem_pair_ne (mem_sdiff.mp hzw).1
    have hz6 := degree_six_bound hC h8 hc hpaired hA hm hcard z
    have hw6 := degree_six_bound hC h8 hc hpaired hA hm hcard w
    have no_six (a b : V) (ha : a ∈ Z) (hb : b ∈ Z) (he : ({a,b} : B) ∈ remaining M A) : rd M A a ≤ 5 := by
      by_contra! hab
      have he' := edge_bound_nine hC h8 hc hA (fun _ _ => no_add hA hm hcard) he
      have hb' := (hZinfo b hb).2.2.1
      obtain ⟨D,hD,hs,hDc,hDb,hrest,hkeep⟩ := (hZinfo b hb).2.2.2 (by omega)
      have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
      have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hh.trans hs)
      rw [pair_comm] at he
      have heD := edge_bound_nine hC h8 hc hD (fun _ _ => no_add hD hDmax hDcard) (hkeep a he)
      have hane := mem_pair_ne (mem_sdiff.mp he).1
      have hd := hrest a (hZinfo a ha).1 hane.symm
      omega
    have hz5 : rd M A z = 5 := by have := (hZinfo z hz).2.2.1; have := no_six z w hz hw hzw; omega
    have hw5 : rd M A w = 5 := by have := (hZinfo w hw).2.2.1; have := no_six w z hw hz (by rwa [pair_comm]); omega
    have hcov_zw := no_add hA hm hcard (mem_sdiff.mp hzw).1 (mem_sdiff.mp hzw).2
    have huz_le4 : (used c A z).card ≤ 4 := by have := load_bound_nine hC h8 hc hA z; omega
    have huw_le4 : (used c A w).card ≤ 4 := by have := load_bound_nine hC h8 hc hA w; omega
    have hcnt := card_union_add_card_inter (used c A z) (used c A w)
    rw [hcov_zw, card_univ, Fintype.card_fin] at hcnt
    refine mem_filter.mpr ⟨hz, Finset.card_le_one.mpr fun p hp q hq => ?_⟩
    have hmem_w (r : Entry) (hr : r ∈ P.filter fun p => z ∈ p.1) : r.2 ∈ used c A z ∩ used c A w := by
      obtain ⟨hrP, hzr⟩ := mem_filter.mp hr
      have hr_z : r.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨r, (mem_filter.mp hrP).1, hzr, rfl⟩)
      refine mem_inter.mpr ⟨hr_z, ?_⟩
      by_contra hrnw
      obtain ⟨y, hyY, z', _, hz'Y, hr1, _, _⟩ := hends r hrP
      have hzz' : z = z' := by
        rw [hr1] at hzr
        exact (mem_insert.mp hzr).resolve_left (fun h => (hZinfo z hz).2.1 (h ▸ hyY)) |> mem_singleton.mp
      subst hzz'
      have hrA := (mem_filter.mp hrP).1
      have hr_pair : (({y, z} : B), r.2) ∈ A := by rcases r with ⟨e, j⟩; dsimp at hr1 ⊢; rwa [← hr1]
      obtain ⟨hexy, hfxy⟩ := mem_sdiff.mp (mem_nb.mp hyY)
      have hxz := (hZinfo z hz).1.symm
      let D := insert (({x, y} : B), r.2) (A.erase (({y, z} : B), r.2))
      have hD : Valid c D := swap_valid hA hr_pair (hFx r.2 (mem_filter.mp hrP).2.1) hexy hfxy
      obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne hexy) hxz (mem_pair_ne (hA.1 _ hr_pair).1) hr_pair hfxy
      obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
      have ht := score_transfer h8 hA hD hxz hxD hzD hrD
      have hs : score M D = score M A := ht.2 (by omega)
      have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
      have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hh.trans hs)
      have hzwD : ({z, w} : B) ∈ remaining M D := by
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzw).1, fun hin => ?_⟩
        obtain ⟨s, hsD, hs1⟩ := mem_image.mp hin
        rcases mem_insert.mp hsD with rfl | hser
        · dsimp at hs1
          have : z ∈ ({x, y} : B) := by rw [hs1]; simp
          rcases mem_insert.mp this with h | h; exact hxz h.symm; exact (hZinfo z hz).2.1 ((mem_singleton.mp h) ▸ hyY)
        · exact (mem_sdiff.mp hzw).2 (mem_image.mpr ⟨s, (mem_erase.mp hser).2, hs1⟩)
      have hcovD := no_add hD hDmax hDcard (mem_sdiff.mp hzwD).1 (mem_sdiff.mp hzwD).2
      have hr2_in : r.2 ∈ used c D z ∪ used c D w := hcovD.symm ▸ mem_univ r.2
      rcases mem_union.mp hr2_in with hrzD | hrwD
      · rcases mem_union.mp hrzD with ht' | hp'
        · obtain ⟨T, hzT, hTr⟩ := mem_tc.mp ht'
          exact disjoint_left.mp ((hA.1 _ hr_pair).2 T hTr) hzT (by simp)
        · obtain ⟨s, hsD, hzs, hsr⟩ := mem_pc.mp hp'
          rcases mem_insert.mp hsD with rfl | hser
          · simp only [mem_insert, mem_singleton] at hzs
            rcases hzs with h | h; exact hxz h.symm; exact (hZinfo z hz).2.1 (h ▸ hyY)
          · exact disjoint_left.mp ((hA.2 _ (mem_erase.mp hser).2 _ hr_pair (mem_erase.mp hser).1).2 hsr) hzs (by simp)
      · rcases mem_union.mp hrwD with ht' | hp'
        · exact hrnw (mem_union_left _ ht')
        · obtain ⟨s, hsD, hws, hsr⟩ := mem_pc.mp hp'
          rcases mem_insert.mp hsD with rfl | hser
          · simp only [mem_insert, mem_singleton] at hws
            rcases hws with h | h; exact (hZinfo w hw).1 h; exact (hZinfo w hw).2.1 (h ▸ hyY)
          · exact hrnw (mem_union_right _ (mem_pc.mpr ⟨s, (mem_erase.mp hser).2, hws, hsr⟩))
    have hle1_inter : (used c A z ∩ used c A w).card ≤ 1 := by omega
    have hpeq2 : p.2 = q.2 := card_le_one.mp hle1_inter p.2 (hmem_w p hp) q.2 (hmem_w q hq)
    by_contra hpq
    exact disjoint_left.mp ((hA.2 _ (mem_filter.mp (mem_filter.mp hp).1).1 _
      (mem_filter.mp (mem_filter.mp hq).1).1 hpq).2 hpeq2)
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  -- Lower bound ∑ z ∈ Z, |(nb (rem) z) ∩ Y| ≥ Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card)!
  have hnb_rem_Z (z : V) (hz : z ∈ Z) :
      (if z ∈ Z₁ then 1 + Z₂.card else Z₁.card + Z₂.card) ≤ ((nb (remaining M A) z) ∩ Y).card := by
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O ∪ (Z₁.erase z) := fun w hw => by
      obtain ⟨hwR, hwY⟩ := mem_sdiff.mp hw
      by_cases hwO : w ∈ O
      · exact mem_union_left _ hwO
      · apply mem_union_right
        have hh : w ∈ insert x (Y ∪ Z) := by by_contra h; exact hwO (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        rcases mem_insert.mp hh with rfl | hh
        · have he := mem_nb.mp hwR; rw [pair_comm] at he; exact ((hZinfo z hz).2.1 (mem_nb.mpr he)).elim
        · have hwZ := (mem_union.mp hh).resolve_left hwY
          have hwe := mem_nb.mp hwR; have hne := mem_pair_ne (mem_sdiff.mp hwe).1; rw [pair_comm] at hwe
          exact mem_erase.mpr ⟨hne.symm, low_of_edge w z hwZ hz hwe⟩
    have hsp := card_sdiff_add_card_inter R Y
    have hrz := (hZinfo z hz).2.2.1
    change (if z ∈ Z₁ then 1 + Z₂.card else Z₁.card + Z₂.card) ≤ (R ∩ Y).card
    by_cases hz1 : z ∈ Z₁
    · rw [if_pos hz1]
      have hu := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hz1] at hu
      have h1pos : 1 ≤ Z₁.card := card_pos.mpr ⟨z, hz1⟩
      omega
    · rw [if_neg hz1]
      have hsub' : R \ Y ⊆ O := fun w hw =>
        (mem_union.mp (hsub hw)).resolve_right fun h =>
          hz1 (low_of_edge z w hz (mem_filter.mp (mem_of_mem_erase h)).1 (mem_nb.mp (mem_sdiff.mp hw).1))
      have hu := card_le_card hsub'
      omega
  have hrYZ : Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card) ≤
      ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    have hsp := sum_sdiff (filter_subset (fun z => (P.filter fun p => z ∈ p.1).card ≤ 1) Z)
      (f := fun z => ((nb (remaining M A) z) ∩ Y).card)
    have h1 : Z₁.card * (1 + Z₂.card) ≤ ∑ z ∈ Z₁, ((nb (remaining M A) z) ∩ Y).card := by
      calc _ = ∑ _z ∈ Z₁, (1 + Z₂.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun z hz => by have := hnb_rem_Z z (mem_filter.mp hz).1; rwa [if_pos hz] at this
    have h2 : Z₂.card * (Z₁.card + Z₂.card) ≤ ∑ z ∈ Z₂, ((nb (remaining M A) z) ∩ Y).card := by
      calc _ = ∑ _z ∈ Z₂, (Z₁.card + Z₂.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun z hz => by
            have := hnb_rem_Z z (mem_sdiff.mp hz).1; rwa [if_neg (mem_sdiff.mp hz).2] at this
    change ∑ z ∈ Z₂, ((nb (remaining M A) z) ∩ Y).card + ∑ z ∈ Z₁, ((nb (remaining M A) z) ∩ Y).card = _ at hsp
    omega
  -- Pair cross count + hyb + hu' (identical to H2!):
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,_,hz,he,_,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1; rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := fun p q he => Subtype.ext <| by
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard_f : P.card ≤ G.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard_f.trans (card_biUnion_le.trans (sum_le_sum fun y _ => card_image_le.trans (le_of_eq ?_)))
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]; congr 1; ext z; simp only [mem_sdiff, mem_inter]; tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    calc _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
             (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => Nat.sub_add_cancel (hle y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := insert_subset_iff.mpr
      ⟨mem_nb.mpr (by rw [pair_comm]; exact (mem_sdiff.mp (mem_nb.mp hy)).1), inter_subset_left⟩
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y; change _ ≤ pd M y at h; change 1 + (R ∩ Z).card + 2 * td M y ≤ 11; omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := fun i hi => by
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by have := card_image_le (s := ti (M := M) y) (f := c); rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, smul_eq_mul, smul_eq_mul] at hbb
  -- From hub & hbb: ∑ y ∈ Y, |nb(Pairs M) y ∩ Z| ≤ 2 * P.card, hence ∑ z ∈ Z, |nb(rem) z ∩ Y| ≤ P.card!
  -- Combined with hrYZ and hP_ub_Z: Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * Z₂.card ≤ 3 * Z₂.card!
  have hZ2_eq3 : Z₂.card = 3 ∧ Z₁.card = 0 ∧ P.card = 9 := by
    have h1 : Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card) ≤ 3 * Z₂.card + Z₁.card := by omega
    have hZ2_ne0 : Z₂.card ≠ 0 := by omega
    have hZ2_le3 : Z₂.card ≤ 3 := by nlinarith
    have hZ1_eq0 : Z₁.card = 0 := by nlinarith
    have hZ2_val : Z₂.card = 3 := by omega
    have h9 : Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card) = 9 := by rw [hZ2_val, hZ1_eq0]
    omega
  -- Now Z.card = 3, P.card = 9, ∑ y ∈ Y, |(nb (Pairs M) y) ∩ Z| ≥ 18, and each term ≤ Z.card = 3,
  -- so EVERY y ∈ Y has |(nb (Pairs M) y) ∩ Z| = 3 ⇒ 1 + 3 + 2 * td M y ≤ 11 ⇒ td M y ≤ 3 ⇒ ∑ td M y ≤ 18,
  -- contradicting hub (30 ≤ ∑ td M y + 9 ≤ 27)!
  have hZ3 : Z.card = 3 := by omega
  have hsum_ge18 : 18 ≤ ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    rw [hZ2_eq3.1, hZ2_eq3.2.1] at hrYZ; omega
  have hdy_eq3 (y : V) (hy : y ∈ Y) : ((nb (Pairs M) y) ∩ Z).card = 3 := by
    have hle3 (w : V) : ((nb (Pairs M) w) ∩ Z).card ≤ 3 :=
      (card_le_card inter_subset_right).trans (le_of_eq hZ3)
    by_contra hne
    have hlt : ((nb (Pairs M) y) ∩ Z).card ≤ 2 := by have := hle3 y; omega
    have hrest : ∑ w ∈ Y.erase y, ((nb (Pairs M) w) ∩ Z).card ≤ 15 := by
      calc _ ≤ ∑ _w ∈ Y.erase y, 3 := sum_le_sum fun w _ => hle3 w
        _ = 3 * (Y.erase y).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 15 := by rw [card_erase_of_mem hy, hYeq]
    have hadd := add_sum_erase Y (fun w => ((nb (Pairs M) w) ∩ Z).card) hy
    omega
  have htd_sum_le18 : ∑ y ∈ Y, td M y ≤ 18 := by
    calc _ ≤ ∑ _y ∈ Y, 3 := sum_le_sum fun y hy => by have := hyb y hy; have := hdy_eq3 y hy; omega
      _ = 18 := by rw [sum_const, smul_eq_mul, hYeq]
  omega

private abbrev high (M : S) : B := univ.filter fun x => 9 ≤ pd M x + td M x

private lemma degree_five_of_one_high {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    (hone : (high M).card ≤ 1) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6 := degree_six_bound hC h8 hc hpaired hA hm hcard x
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h8 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
    omega
  have hF : 4 ≤ F.card := by
    have ha := load_bound_nine hC h8 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]]; omega
  have covers (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    exact (mem_union.mp ((no_add hA hm hcard he hf).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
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
  have hxz : x ≠ z := fun hh => hi (mem_union_right _ (mem_pc.mpr ⟨p,hpA,by simp [hep,hh],rfl⟩))
  obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hyY)
  let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
  have hD : Valid c D := swap_valid hA hp' hi he hf
  obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts (mem_pair_ne he) hxz hyz.symm hp' hf
  obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
  have ht := score_transfer h8 hA hD hxz hxD hzD hrD
  have hdeg := ht.1 (hm _ hD)
  have hz : z ∈ high M := by
    by_cases hab : 6 ≤ rd M A z
    · exact high_of_six hA hm hcard hab
    · have heq : score M D = score M A := ht.2 (by omega)
      exact high_of_six hD (fun E hE => heq.symm ▸ hm E hE)
        (fun E hE h => hDc.symm ▸ hcard E hE (h.trans heq)) (by omega)
  exact hxz (Finset.card_le_one.mp hone x hx z hz)

/-- Reusable `edge_color7` lemma: for `rd M A x = 6`, if `z, w ∈ Z` have `{z, w} ∈ remaining M A`,
then `z` is incident to at most ONE edge of `P` (where `P = {p ∈ A | p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty}`)! -/
private lemma edge_color7 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x z w : V} (hrx6 : rd M A x = 6) (hrz5 : rd M A z = 5) (hrw5 : rd M A w = 5)
    (hzx : z ≠ x) (hwx : w ≠ x) (hzw : ({z, w} : B) ∈ remaining M A)
    (P : Assign) (hP_sub : P ⊆ A)
    (hP_F : ∀ p ∈ P, p.2 ∉ used c A x)
    (hP_Y : ∀ p ∈ P, z ∈ p.1 → ∃ y ∈ nb (remaining M A) x, p.1 = {y, z})
    (hz_nY : z ∉ nb (remaining M A) x) (hw_nY : w ∉ nb (remaining M A) x) :
    (P.filter fun p => z ∈ p.1).card ≤ 1 := by
  have hn := mem_pair_ne (mem_sdiff.mp hzw).1
  have hcov_zw := no_add hA hm hcard (mem_sdiff.mp hzw).1 (mem_sdiff.mp hzw).2
  have huz_le4 : (used c A z).card ≤ 4 := by have := load_bound_nine hC h8 hc hA z; omega
  have huw_le4 : (used c A w).card ≤ 4 := by have := load_bound_nine hC h8 hc hA w; omega
  have hcnt := card_union_add_card_inter (used c A z) (used c A w)
  rw [hcov_zw, card_univ, Fintype.card_fin] at hcnt
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  have hmem_w (r : Entry) (hr : r ∈ P.filter fun p => z ∈ p.1) : r.2 ∈ used c A z ∩ used c A w := by
    obtain ⟨hrP, hzr⟩ := mem_filter.mp hr
    have hr_z : r.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨r, hP_sub hrP, hzr, rfl⟩)
    refine mem_inter.mpr ⟨hr_z, ?_⟩
    by_contra hrnw
    obtain ⟨y, hyY, hr1⟩ := hP_Y r hrP hzr
    have hrA := hP_sub hrP
    have hr_pair : (({y, z} : B), r.2) ∈ A := by rcases r with ⟨e, j⟩; dsimp at hr1 ⊢; rwa [← hr1]
    obtain ⟨hexy, hfxy⟩ := mem_sdiff.mp (mem_nb.mp hyY)
    let D := insert (({x, y} : B), r.2) (A.erase (({y, z} : B), r.2))
    have hD : Valid c D := swap_valid hA hr_pair (hP_F r hrP) hexy hfxy
    obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne hexy) hzx.symm (mem_pair_ne (hA.1 _ hr_pair).1) hr_pair hfxy
    obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h8 hA hD hzx.symm hxD hzD hrD
    have hs : score M D = score M A := ht.2 (by omega)
    have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
    have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hh.trans hs)
    have hzwD : ({z, w} : B) ∈ remaining M D := by
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzw).1, fun hin => ?_⟩
      obtain ⟨s, hsD, hs1⟩ := mem_image.mp hin
      rcases mem_insert.mp hsD with rfl | hser
      · dsimp at hs1
        have : z ∈ ({x, y} : B) := by rw [hs1]; simp
        rcases mem_insert.mp this with h | h; exact hzx h; exact hz_nY ((mem_singleton.mp h) ▸ hyY)
      · exact (mem_sdiff.mp hzw).2 (mem_image.mpr ⟨s, (mem_erase.mp hser).2, hs1⟩)
    have hcovD := no_add hD hDmax hDcard (mem_sdiff.mp hzwD).1 (mem_sdiff.mp hzwD).2
    have hr2_in : r.2 ∈ used c D z ∪ used c D w := hcovD.symm ▸ mem_univ r.2
    rcases mem_union.mp hr2_in with hrzD | hrwD
    · rcases mem_union.mp hrzD with ht' | hp'
      · obtain ⟨T, hzT, hTr⟩ := mem_tc.mp ht'
        exact disjoint_left.mp ((hA.1 _ hr_pair).2 T hTr) hzT (by simp)
      · obtain ⟨s, hsD, hzs, hsr⟩ := mem_pc.mp hp'
        rcases mem_insert.mp hsD with rfl | hser
        · simp only [mem_insert, mem_singleton] at hzs
          rcases hzs with h | h; exact hzx h; exact hz_nY (h ▸ hyY)
        · exact disjoint_left.mp ((hA.2 _ (mem_erase.mp hser).2 _ hr_pair (mem_erase.mp hser).1).2 hsr) hzs (by simp)
    · rcases mem_union.mp hrwD with ht' | hp'
      · exact hrnw (mem_union_left _ ht')
      · obtain ⟨s, hsD, hws, hsr⟩ := mem_pc.mp hp'
        rcases mem_insert.mp hsD with rfl | hser
        · simp only [mem_insert, mem_singleton] at hws
          rcases hws with h | h; exact hwx h; exact hw_nY (h ▸ hyY)
        · exact hrnw (mem_union_right _ (mem_pc.mpr ⟨s, (mem_erase.mp hser).2, hws, hsr⟩))
  have hle1_inter : (used c A z ∩ used c A w).card ≤ 1 := by omega
  have hpeq2 : p.2 = q.2 := card_le_one.mp hle1_inter p.2 (hmem_w p hp) q.2 (hmem_w q hq)
  by_contra hpq
  exact disjoint_left.mp ((hA.2 _ (hP_sub (mem_filter.mp hp).1) _
    (hP_sub (mem_filter.mp hq).1) hpq).2 hpeq2)
    (mem_filter.mp hp).2 (mem_filter.mp hq).2

/-- No triangle of remaining edges among vertices in `high M` with `rd = 5` (3 + 3 + 3 = 9 > 7). -/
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



/- ### Shared structural helpers for `|Triples M| ∈ {13, 14}` at max pair degree 8 -/

private lemma t1314_exact_cover {L M : S} (hC : Core L M) {h u : V}
    (h11 : 2 * td M h + pd M h = 11) (huh : u ≠ h) (hnp : ({h, u} : B) ∉ Pairs M) :
    ∃ t ∈ Triples M, h ∈ t ∧ u ∈ t := by
  let Th := (Triples M).filter (h ∈ ·)
  have hdisj : (Th : Set B).PairwiseDisjoint fun t => t.erase h := by
    intro t1 ht1 t2 ht2 h12
    rw [Function.onFun, disjoint_left]; intro w hw1 hw2
    have hsub : ({h, w} : B) ⊆ t1 ∩ t2 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
    have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
  let Cov := Th.biUnion fun t => t.erase h
  have hCov_card : Cov.card = 2 * td M h := by
    dsimp [Cov]; rw [card_biUnion hdisj]
    calc _ = ∑ _t ∈ Th, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, h3_triples hC t (mem_filter.mp ht).1]
      _ = 2 * td M h := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdj : Disjoint Cov (nb (Pairs M) h) := disjoint_left.mpr fun w hwC hwP => by
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwC
    have hp := mem_nb.mp hwP
    have hne : ({h, w} : B) ≠ t := fun h' => by
      have c1 := pair2 hp; have c2 := h3_triples hC t (mem_filter.mp ht).1; rw [h'] at c1; omega
    have hsub : ({h, w} : B) ⊆ ({h, w} : B) ∩ t := by simp [(mem_filter.mp ht).2, (mem_erase.mp hwt).2]
    have hc' := (card_le_card hsub).trans
      (Core.linear hC {h, w} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (mem_filter.mp ht).1).1) hne)
    rw [card_pair (mem_pair_ne hp)] at hc'; omega
  have hsub11 : Cov ∪ nb (Pairs M) h ⊆ (univ : B).erase h := union_subset
    (fun w hw => by obtain ⟨_, _, hwt⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_univ _⟩)
    (fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_nb.mp hw)).symm, mem_univ _⟩)
  have heq11 : Cov ∪ nb (Pairs M) h = (univ : B).erase h :=
    eq_of_subset_of_card_le hsub11 (by
      rw [card_union_of_disjoint hdj, hCov_card, nb_card (E := Pairs M) (fun _ he => pair2 he) h,
          card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]; change 11 ≤ 2 * td M h + pd M h; omega)
  have hu_Cov : u ∈ Cov :=
    (mem_union.mp (heq11.symm ▸ mem_erase.mpr ⟨huh, mem_univ u⟩)).resolve_right (fun hnb => hnp (mem_nb.mp hnb))
  obtain ⟨t, ht, hut⟩ := mem_biUnion.mp hu_Cov
  exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hut).2⟩

private lemma high_td_pd {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8) {v : V} (hv : v ∈ high M) :
    (td M v = 1 ∧ pd M v = 8) ∨ (td M v = 2 ∧ pd M v = 7) := by
  have hge := (mem_filter.mp hv).2
  have hle := d_bound hC v
  have hpos := td_pos_of_full hC v
  have h8v := h8 v
  by_cases h1 : td M v = 1
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private lemma t1314_master_bound {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) :
    let H := high M
    let H1 := H.filter fun v => td M v = 1
    let R := (univ : B) \ H
    let ER := (Pairs M).filter fun e => e ⊆ R
    let tH := ∑ t ∈ Triples M, (t ∩ H).card.choose 2
    1 ≤ H1.card ∧ ∑ v ∈ H, td M v = 2 * H.card - H1.card ∧
    3 * (Triples M).card + ER.card + tH ≤ (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card := by
  intro H H1 R ER tH
  have hH1_pos : 1 ≤ H1.card := by
    obtain ⟨v8, hv8⟩ := hex8
    have h1 : td M v8 = 1 := by have := d_bound hC v8; have := td_pos_of_full hC v8; omega
    have hv8H : v8 ∈ H := mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact card_pos.mpr ⟨v8, mem_filter.mpr ⟨hv8H, h1⟩⟩
  have hsum_H : ∑ v ∈ H, td M v = 2 * H.card - H1.card := by
    have hsp : ∑ v ∈ H \ H1, td M v + ∑ v ∈ H1, td M v = ∑ v ∈ H, td M v :=
      sum_sdiff (filter_subset (fun v => td M v = 1) H) (f := fun v => td M v)
    have h1 : ∑ v ∈ H1, td M v = H1.card := by
      calc _ = ∑ _v ∈ H1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = H1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ H \ H1, td M v = 2 * (H.card - H1.card) := by
      calc _ = ∑ _v ∈ H \ H1, 2 := sum_congr rfl fun v hv => by
                have hvH := (mem_sdiff.mp hv).1
                have hne : td M v ≠ 1 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvH, h⟩)
                rcases high_td_pd hC h8 hvH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd h1' hne
                · exact h2'
        _ = 2 * (H \ H1).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (H.card - H1.card) := by rw [card_sdiff_of_subset (filter_subset _ _)]
    have hle : H1.card ≤ H.card := card_le_card (filter_subset _ _)
    omega
  have hR_card : R.card = 12 - H.card := by
    dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hdj_T : ((Triples M) : Set B).PairwiseDisjoint fun t => (t ∩ R).powersetCard 2 := by
    intro t1 ht1 t2 ht2 h12
    rw [Function.onFun, disjoint_left]; intro e he1 he2
    have hsub : e ⊆ t1 ∩ t2 := subset_inter
      ((mem_powersetCard.mp he1).1.trans inter_subset_left)
      ((mem_powersetCard.mp he2).1.trans inter_subset_left)
    have hc' := (card_le_card hsub).trans (hlin_triples hC t1 ht1 t2 ht2 h12)
    have := (mem_powersetCard.mp he1).2; omega
  have hdj_ER : Disjoint ER ((Triples M).biUnion fun t => (t ∩ R).powersetCard 2) :=
    disjoint_left.mpr fun e he1 he2 => by
      obtain ⟨t, ht, het⟩ := mem_biUnion.mp he2
      have hp := (mem_filter.mp he1).1
      have hne : e ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t ht; rw [h] at c1; omega
      have hsub : e ⊆ e ∩ t := subset_inter Subset.rfl ((mem_powersetCard.mp het).1.trans inter_subset_left)
      have hc' := (card_le_card hsub).trans
        (Core.linear hC e (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp ht).1) hne)
      have := pair2 hp; omega
  have hsub_R : ER ∪ ((Triples M).biUnion fun t => (t ∩ R).powersetCard 2) ⊆ R.powersetCard 2 :=
    union_subset
      (fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, pair2 (mem_filter.mp he).1⟩)
      (biUnion_subset.mpr fun _ _ e he =>
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
  have hpack : ER.card + ∑ t ∈ Triples M, (t ∩ R).card.choose 2 ≤ (12 - H.card).choose 2 := by
    have h := card_le_card hsub_R
    rw [card_union_of_disjoint hdj_ER, card_biUnion hdj_T, card_powersetCard, hR_card] at h
    simpa only [card_powersetCard] using h
  have hpt (t : B) (ht : t ∈ Triples M) :
      3 + (t ∩ H).card.choose 2 = (t ∩ R).card.choose 2 + 2 * (t ∩ H).card := by
    have hsp := card_sdiff_add_card_inter t H
    have heq : t \ H = t ∩ R := by ext v; simp [R]
    rw [heq, h3_triples hC t ht] at hsp
    have hb : (t ∩ H).card ≤ 3 := by omega
    have hr : (t ∩ R).card = 3 - (t ∩ H).card := by omega
    rw [hr]; generalize (t ∩ H).card = b at hb ⊢
    interval_cases b <;> decide
  have hsum_id : 3 * (Triples M).card + tH =
      (∑ t ∈ Triples M, (t ∩ R).card.choose 2) + 2 * ∑ t ∈ Triples M, (t ∩ H).card := by
    calc 3 * (Triples M).card + tH
        = ∑ t ∈ Triples M, (3 + (t ∩ H).card.choose 2) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ t ∈ Triples M, ((t ∩ R).card.choose 2 + 2 * (t ∩ H).card) := sum_congr rfl hpt
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  have hinc_H : ∑ t ∈ Triples M, (t ∩ H).card = ∑ v ∈ H, td M v := by
    have h2 (t : B) : (t ∩ H).card = (H.filter (· ∈ t)).card := by congr 1; ext v; simp [and_comm]
    simp only [h2, card_filter]; rw [Finset.sum_comm]
  have hH1_le : H1.card ≤ H.card := card_le_card (filter_subset _ _)
  exact ⟨hH1_pos, hsum_H, by omega⟩

private lemma t1314_high_le {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : 13 ≤ (Triples M).card) :
    (high M).card ≤ 5 ∧ ((Triples M).card = 14 → (high M).card ≤ 4) := by
  obtain ⟨hH1_pos, hsum_H, hmast⟩ := t1314_master_bound hC h8 hex8
  have htot := sum_td_all hC
  have hsp := sum_sdiff (subset_univ (high M)) (f := fun v => td M v)
  have hR_le : ∑ v ∈ (univ : B) \ high M, td M v ≤ 5 * (12 - (high M).card) := by
    calc _ ≤ ∑ _v ∈ (univ : B) \ high M, 5 := sum_le_sum fun v _ => td_le_5 hC v
      _ = 5 * ((univ : B) \ high M).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 5 * (12 - (high M).card) := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hH_le12 : (high M).card ≤ 12 := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hH_le7 : (high M).card ≤ 7 := by omega
  have h5 : (high M).card ≤ 5 := by
    by_contra! hgt5
    have : (high M).card = 6 ∨ (high M).card = 7 := by omega
    rcases this with h6 | h7
    · rw [h6] at hmast
      have hc6 : (12 - 6 : ℕ).choose 2 = 15 := by decide
      rw [hc6] at hmast; omega
    · rw [h7] at hmast
      have hc7 : (12 - 7 : ℕ).choose 2 = 10 := by decide
      rw [hc7] at hmast; omega
  refine ⟨h5, fun h14 => ?_⟩
  by_contra! hgt4
  have h5' : (high M).card = 5 := by omega
  rw [h5', h14] at hmast
  have hc5 : (12 - 5 : ℕ).choose 2 = 21 := by decide
  rw [hc5] at hmast; omega

private lemma tf_yr_bound {L M : S} (hC : Core L M) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    (Fx : Finset I) (hFx4 : Fx.card = 4) (YR : B) :
    let TF := (Triples M).attach.filter fun T => c T ∈ Fx
    TF.card ≤ 8 ∧
    2 * (∑ T ∈ TF, (T.1 ∩ YR).card) ≤ 3 * TF.card + YR.card.choose 2 ∧
    ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 4 * YR.card := by
  intro TF
  have hTF_le8 : TF.card ≤ 8 := by
    have hpart : TF.card = ∑ i ∈ Fx, (TF.filter fun T => c T = i).card := by
      rw [← card_biUnion (fun i _ j _ hij => disjoint_left.mpr fun T h1 h2 =>
        hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      congr 1; ext T; simp only [mem_biUnion, mem_filter]; exact ⟨fun h => ⟨c T, (mem_filter.mp h).2, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    rw [hpart]
    calc _ ≤ ∑ _i ∈ Fx, 2 := sum_le_sum fun i _ =>
              (card_le_card fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩).trans (hpaired i)
      _ = 8 := by rw [sum_const, smul_eq_mul, hFx4]
  have hdj_TF : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ YR).powersetCard 2 := by
    intro T1 _ T2 _ hne
    rw [Function.onFun, disjoint_left]; intro e h1 h2
    have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter
      ((mem_powersetCard.mp h1).1.trans inter_subset_left)
      ((mem_powersetCard.mp h2).1.trans inter_subset_left)
    have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => hne (Subtype.ext h)))
    have := (mem_powersetCard.mp h1).2; omega
  have hcov : ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card ≤ YR.card.choose 2 := by
    rw [← card_biUnion hdj_TF, ← card_powersetCard]
    exact card_le_card (biUnion_subset.mpr fun _ _ e he =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
  have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ YR).card ≤ 3 + ((T.1 ∩ YR).powersetCard 2).card := by
    rw [card_powersetCard]
    have hle3 : (T.1 ∩ YR).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
    interval_cases (T.1 ∩ YR).card <;> decide
  have h2sum : 2 * ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 3 * TF.card + YR.card.choose 2 := by
    rw [mul_sum]
    calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ YR).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
      _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * TF.card + YR.card.choose 2 := by omega
  have h4yr : ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 4 * YR.card := by
    rw [sum_inter_incidences TF YR (fun T => T.1)]
    calc _ ≤ ∑ _y ∈ YR, 4 := sum_le_sum fun y _ => by
              have hinj : Set.InjOn c ↑(TF.filter fun T => y ∈ T.1) := fun T1 h1 T2 h2 heq => by
                by_contra hne
                exact hc T1 T2 hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
              rw [← card_image_of_injOn hinj]
              exact (card_le_card fun i hi => by
                obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_filter.mp hT).1).2).trans (le_of_eq hFx4)
      _ = 4 * YR.card := by rw [sum_const, smul_eq_mul, mul_comm]
  exact ⟨hTF_le8, h2sum, h4yr⟩

/-- No absorbed edge of color `i ∉ used c A x` can lie inside `Y = nb (remaining M A) x` when `rd M A x = 6`. -/
private lemma no_P_in_Y {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y1 y2 : V} {i : I} (hrx6 : rd M A x = 6)
    (hy1 : y1 ∈ nb (remaining M A) x) (hy2 : y2 ∈ nb (remaining M A) x)
    (hi : i ∉ used c A x) (hp : (({y1, y2} : B), i) ∈ A) : False := by
  have hux3 : (used c A x).card = 3 := by
    have := load_bound_nine hC h8 hc hA x
    have hpos : 0 < (used c A x).card := by
      rw [used_card hc hA x]; have := td_pos_of_full hC x; omega
    have h4 : 3 ≤ (used c A x).card := by
      have hge1 := no_add hA hm hcard (mem_sdiff.mp (mem_nb.mp hy1)).1 (mem_sdiff.mp (mem_nb.mp hy1)).2
      have h1 := swap_rd_le7 h8 hA hm (mem_nb.mp hy2) (by rw [pair_comm]; exact hp) hi
      have hl1 := load_bound_nine hC h8 hc hA y1
      have hu := card_union_add_card_inter (used c A x) (used c A y1)
      rw [hge1, card_univ, Fintype.card_fin] at hu; omega
    omega
  have hFx4 : ((univ : Finset I) \ used c A x).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
  have hry2 : 5 ≤ rd M A y2 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy1) hp hi; omega
  have hry1 : 5 ≤ rd M A y1 := by
    have hp' : (({y2, y1} : B), i) ∈ A := by rw [pair_comm]; exact hp
    have := swap_rd_le7 h8 hA hm (mem_nb.mp hy2) hp' hi; omega
  have huy1_eq : used c A y1 = univ \ used c A x := by
    have hsub : univ \ used c A x ⊆ used c A y1 := fun k hk => by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy1)
      exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2
    have hle := load_bound_nine hC h8 hc hA y1
    exact (eq_of_subset_of_card_le hsub (by rw [hFx4]; omega)).symm
  have huy2_eq : used c A y2 = univ \ used c A x := by
    have hsub : univ \ used c A x ⊆ used c A y2 := fun k hk => by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy2)
      exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2
    have hle := load_bound_nine hC h8 hc hA y2
    exact (eq_of_subset_of_card_le hsub (by rw [hFx4]; omega)).symm
  obtain ⟨j, hjx⟩ := card_pos.mp (by omega : 0 < (used c A x).card)
  have hjy1 : j ∉ used c A y1 := by rw [huy1_eq]; simp [hjx]
  have hjy2 : j ∉ used c A y2 := by rw [huy2_eq]; simp [hjx]
  have hij : i ≠ j := fun h => hi (h ▸ hjx)
  let A1 := A.erase (({y1, y2} : B), i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnot1 : ({y1, y2} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    exact (hA.2 q (mem_erase.mp hq).2 _ hp (mem_erase.mp hq).1).1 hq1
  let A2 := insert (({y1, y2} : B), j) A1
  have hA2 : Valid c A2 := valid_ins hA1 (hA.1 _ hp).1 hnot1 fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw1 | hw2
    · rw [hw1]; exact fun h => hjy1 (used_sub (erase_subset _ _) y1 h)
    · rw [hw2]; exact fun h => hjy2 (used_sub (erase_subset _ _) y2 h)
  have himg : A2.image Prod.fst = A.image Prod.fst := by
    ext e; simp only [A2, A1, mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨q, rfl | ⟨_, hqA⟩, rfl⟩
      · exact ⟨_, hp, rfl⟩
      · exact ⟨q, hqA, rfl⟩
    · rintro ⟨q, hqA, rfl⟩
      by_cases hqe : q = (({y1, y2} : B), i)
      · exact ⟨(({y1, y2} : B), j), Or.inl rfl, by rw [hqe]⟩
      · exact ⟨q, Or.inr ⟨hqe, hqA⟩, rfl⟩
  have hrem_eq : remaining M A2 = remaining M A := by simp only [remaining, himg]
  have hsc : score M A2 = score M A := by
    simp only [score, weight, rd, hrem_eq]
  have hcd : A2.card = A.card := by
    have hnot : (({y1, y2} : B), j) ∉ A1 := fun h => hnot1 (mem_image.mpr ⟨_, h, rfl⟩)
    rw [card_insert_of_notMem hnot, card_erase_of_mem hp]
    have := card_pos.mpr ⟨_, hp⟩; omega
  have hA2_max : ∀ D, Valid c D → score M D ≤ score M A2 := fun D hD => hsc.symm ▸ hm D hD
  have hA2_card : ∀ D, Valid c D → score M D = score M A2 → D.card ≤ A2.card :=
    fun D hD hs => hcd.symm ▸ hcard D hD (hs.trans hsc)
  obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy1)
  have heN2 : ({x, y1} : B) ∉ A2.image Prod.fst := by rwa [himg]
  have hcov := no_add hA2 hA2_max hA2_card heP heN2
  have hxne1 : x ≠ y1 := mem_pair_ne heP
  have hxne2 : x ≠ y2 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy2)).1
  have hix2 : i ∉ used c A2 x := by
    intro h
    rcases mem_union.mp h with ht | hp2
    · exact hi (mem_union_left _ ht)
    · obtain ⟨q, hq2, hxq, hqi⟩ := mem_pc.mp hp2
      rcases mem_insert.mp hq2 with rfl | hq1
      · exact hij hqi.symm
      · exact hi (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq1).2, hxq, hqi⟩))
  have hiy1_2 : i ∉ used c A2 y1 := by
    intro h
    rcases mem_union.mp h with ht | hp2
    · obtain ⟨T, hyT, hTi⟩ := mem_tc.mp ht
      exact disjoint_left.mp ((hA.1 _ hp).2 T hTi) hyT (by simp)
    · obtain ⟨q, hq2, hyq, hqi⟩ := mem_pc.mp hp2
      rcases mem_insert.mp hq2 with rfl | hq1
      · exact hij hqi.symm
      · exact disjoint_left.mp ((hA.2 q (mem_erase.mp hq1).2 _ hp (mem_erase.mp hq1).1).2 hqi) hyq (by simp)
  exact (mem_union.mp (hcov.symm ▸ mem_univ i)).elim hix2 hiy1_2

/-- Standalone non-high vertex mate analyzer in a hard-edge subgraph `W ⊆ Tight (remaining M A) 5`. -/
private lemma nonhigh_mates_h8 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ Tight (remaining M A) 5)
    (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card)
    {v : V} (hvW : v ∈ W) (hv_nh : v ∉ high M) :
    ∃ h1 h2 : V, h1 ≠ h2 ∧ h1 ∈ W ∧ h2 ∈ W ∧ h1 ∈ high M ∧ h2 ∈ high M ∧
    ({v, h1} : B) ∈ remaining M A ∧ ({v, h2} : B) ∈ remaining M A ∧
    (used c A v).card = 3 ∧ used c A h1 = univ \ used c A v ∧ used c A h2 = univ \ used c A v ∧
    ∃ Z12 Z34 : B, Z12.card = 4 - td M h1 ∧ Z34.card = 4 - td M h2 ∧
      (∀ z ∈ Z12, 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
        z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h1, z} : B) ∉ remaining M A ∧
        ∃ i ∈ used c A h1, (({h1, z} : B), i) ∈ A) ∧
      (∀ z ∈ Z34, 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
        z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h2, z} : B) ∉ remaining M A ∧
        ∃ i ∈ used c A h2, (({h2, z} : B), i) ∈ A) ∧
      (∀ z ∈ Z12 ∩ Z34, z ∈ high M ∧ z ≠ h1 ∧ z ≠ h2) := by
  have hload_le4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u ≤ 4 := by
    have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have := rd_add_ac hA u; have := pd_add_td_le_9 hC h8 u; change td M u + (pd M u - 5) ≤ 4; omega
  have hload_eq4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u = 4 ↔ u ∈ high M := by
    have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have := rd_add_ac hA u; have := pd_add_td_le_9 hC h8 u
    change td M u + (pd M u - 5) = 4 ↔ u ∈ univ.filter fun x => 9 ≤ pd M x + td M x
    simp only [mem_filter, mem_univ, true_and]; omega
  have hrv5 : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
  obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by have := hdeg2 v hvW; omega :
    1 < ((HardEdges M (remaining M A) 7).filter fun e => v ∈ e ∧ e ⊆ W).card)
  obtain ⟨he1H, hv1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hv2, he2W⟩ := mem_filter.mp he2
  obtain ⟨h1, hvh1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hv1
  obtain ⟨h2, hvh2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hv2
  have hh12 : h1 ≠ h2 := fun h => he12 (he1_eq.trans (h ▸ he2_eq.symm))
  have hh1W : h1 ∈ W := he1W (by rw [he1_eq]; simp)
  have hh2W : h2 ∈ W := he2W (by rw [he2_eq]; simp)
  have hrem1 : ({v, h1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
  have hrem2 : ({v, h2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
  have hlv3 : Load M (12 - 7) v = 3 ∧ h1 ∈ high M ∧ h2 ∈ high M := by
    have hlv_le3 : Load M (12 - 7) v ≤ 3 := by have := hload_le4 v hvW; have := (hload_eq4 v hvW).not.mpr hv_nh; omega
    have h7_1 := (mem_filter.mp he1H).2; rw [he1_eq, sum_pair hvh1.symm] at h7_1
    have h7_2 := (mem_filter.mp he2H).2; rw [he2_eq, sum_pair hvh2.symm] at h7_2
    have := hload_le4 h1 hh1W; have := hload_le4 h2 hh2W
    exact ⟨by omega, (hload_eq4 h1 hh1W).mp (by omega), (hload_eq4 h2 hh2W).mp (by omega)⟩
  have huv3 : (used c A v).card = 3 := by
    have := hlv3.1; change td M v + (pd M v - 5) = 3 at this
    have := rd_add_ac hA v; rw [used_card hc hA v]; omega
  have h_hprops (h : V) (hhW : h ∈ W) (hhh : h ∈ high M) (hrem : ({v, h} : B) ∈ remaining M A) :
      ac A h = 4 - td M h ∧ used c A h = univ \ used c A v := by
    have hrh : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
    have := (mem_filter.mp hhh).2; have := pd_add_td_le_9 hC h8 h; have := rd_add_ac hA h
    have huc := used_card hc hA h
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
    have hu := no_add hA hm hcard heP heN
    have hdisj : Disjoint (used c A v) (used c A h) := by
      have hs := card_union_add_card_inter (used c A v) (used c A h)
      rw [hu, card_univ, Fintype.card_fin, huv3] at hs
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    refine ⟨by omega, ?_⟩
    ext i; simp only [mem_sdiff, mem_univ, true_and]
    exact ⟨fun hi hv => disjoint_left.mp hdisj hv hi, fun hnv => (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnv⟩
  obtain ⟨hac1, hu1⟩ := h_hprops h1 hh1W hlv3.2.1 hrem1
  obtain ⟨hac2, hu2⟩ := h_hprops h2 hh2W hlv3.2.2 hrem2
  have build_mates (h : V) (hac : ac A h = 4 - td M h) (huh : used c A h = univ \ used c A v)
      (hrem : ({v, h} : B) ∈ remaining M A) :
      ∃ Z : B, Z.card = 4 - td M h ∧ ∀ z ∈ Z, 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧
        4 ≤ (used c A z).card ∧ z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h, z} : B) ∉ remaining M A ∧
        ∃ i ∈ used c A h, (({h, z} : B), i) ∈ A := by
    have hex_end (p : ↑(ai A h)) : ∃ z, z ≠ h ∧ p.1.1 = {h, z} :=
      ends (pair2 (hA.1 p.1 (mem_filter.mp p.2).1).1) (mem_filter.mp p.2).2
    choose f hf_ne hf_eq using hex_end
    have hinj : Function.Injective f := fun p1 p2 heq => Subtype.ext <| by
      by_contra h12'
      exact (hA.2 p1.1 (mem_filter.mp p1.2).1 p2.1 (mem_filter.mp p2.2).1 h12').1
        ((hf_eq p1).trans (heq ▸ (hf_eq p2).symm))
    refine ⟨(ai A h).attach.image f, by rw [card_image_of_injective _ hinj, card_attach]; exact hac, fun z hz => ?_⟩
    obtain ⟨p, _, rfl⟩ := mem_image.mp hz
    have hpA := (mem_filter.mp p.2).1; have hp_eq := hf_eq p
    have hp_pair : (({h, f p} : B), p.1.2) ∈ A := by rcases p with ⟨⟨e, i⟩, hp2⟩; dsimp at hp_eq hpA ⊢; rwa [← hp_eq]
    have hip_h : p.1.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
    have hip_not_v : p.1.2 ∉ used c A v := by rw [huh] at hip_h; exact (mem_sdiff.mp hip_h).2
    have hrz4 : 4 ≤ rd M A (f p) := by have := swap_rd_le7 h8 hA hm hrem hp_pair hip_not_v; omega
    have hrec := recolor_no_common_free7 h8 hA hm hrem hp_pair hip_not_v
    have hv_sub_z : used c A v ⊆ used c A (f p) := fun j hj => by
      have hnot_h : j ∉ used c A h := by rw [huh]; simp [hj]
      exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left hnot_h
    have hip_z : p.1.2 ∈ used c A (f p) := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
    have huz4 : 4 ≤ (used c A (f p)).card := by
      have h' := card_le_card (insert_subset_iff.mpr ⟨hip_z, hv_sub_z⟩)
      rw [card_insert_of_notMem hip_not_v, huv3] at h'; exact h'
    have hz_not_nb : f p ∉ nb (remaining M A) v := fun hnb => by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
      have hu := no_add hA hm hcard heP heN
      have hzu : used c A (f p) = univ := by rw [← union_eq_right.mpr hv_sub_z, hu]
      have h7z : (used c A (f p)).card = 7 := by rw [hzu, card_univ, Fintype.card_fin]
      have := load_bound_nine hC h8 hc hA (f p); omega
    have hzv : f p ≠ v := fun he => (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp_pair, by rw [he, pair_comm]⟩)
    have hnot_rem : ({h, f p} : B) ∉ remaining M A := fun hr => (mem_sdiff.mp hr).2 (mem_image.mpr ⟨_, hp_pair, rfl⟩)
    exact ⟨hrz4, hv_sub_z, huz4, hz_not_nb, hzv, hnot_rem, p.1.2, hip_h, hp_pair⟩
  obtain ⟨Z12, hZ12c, hZ12p⟩ := build_mates h1 hac1 hu1 hrem1
  obtain ⟨Z34, hZ34c, hZ34p⟩ := build_mates h2 hac2 hu2 hrem2
  refine ⟨h1, h2, hh12, hh1W, hh2W, hlv3.2.1, hlv3.2.2, hrem1, hrem2, huv3, hu1, hu2,
    Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, fun z hz => ?_⟩
  have h1' := hZ12p z (mem_inter.mp hz).1; have h2' := hZ34p z (mem_inter.mp hz).2
  obtain ⟨i1, hi1h, hp1A⟩ := h1'.2.2.2.2.2.2
  obtain ⟨i2, hi2h, hp2A⟩ := h2'.2.2.2.2.2.2
  have hi12 : i1 ≠ i2 := fun heq => by
    have hne : (({h1, z} : B), i1) ≠ (({h2, z} : B), i2) := fun h => by
      have hs : ({h1, z} : B) = {h2, z} := congrArg Prod.fst h
      have hne1 : h1 ≠ z := mem_pair_ne (hA.1 _ hp1A).1
      have : h1 ∈ ({h2, z} : B) := by rw [← hs]; simp
      exact hh12 (by simpa [hne1] using this)
    exact disjoint_left.mp ((hA.2 _ hp1A _ hp2A hne).2 heq) (show z ∈ ({h1, z} : B) by simp) (by simp)
  have hi1_nv : i1 ∉ used c A v := by rw [hu1] at hi1h; exact (mem_sdiff.mp hi1h).2
  have hi2_nv : i2 ∉ used c A v := by rw [hu2] at hi2h; exact (mem_sdiff.mp hi2h).2
  have huz5 : 5 ≤ (used c A z).card := by
    have hsub : insert i1 (insert i2 (used c A v)) ⊆ used c A z :=
      insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp1A, by simp, rfl⟩),
        insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp2A, by simp, rfl⟩), h1'.2.1⟩⟩
    have h := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hi12, hi1_nv]), card_insert_of_notMem hi2_nv, huv3] at h; exact h
  have hzh : z ∈ high M := by
    have huc := used_card hc hA z; have hsp := rd_add_ac hA z; have := h1'.1
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  exact ⟨hzh, fun h => h1'.2.2.2.1 (h ▸ mem_nb.mpr hrem1), fun h => h1'.2.2.2.1 (h ▸ mem_nb.mpr hrem2)⟩

private lemma forest_second_nb {M : S} {A : Assign} {W : B}
    (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card)
    {x y : V} (hxW : x ∈ W) :
    ∃ u ∈ W, u ≠ y ∧ u ≠ x ∧ ({x, u} : B) ∈ remaining M A := by
  have hpos : 0 < (((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).erase {y, x}).card := by
    have := hdeg2 x hxW
    by_cases hmem : ({y, x} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W
    · rw [card_erase_of_mem hmem]; omega
    · rw [erase_eq_of_notMem hmem]; omega
  obtain ⟨e, he⟩ := card_pos.mp hpos
  obtain ⟨heH, hxe, heW⟩ := mem_filter.mp (mem_erase.mp he).2
  obtain ⟨u, hxu, he_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hxe
  exact ⟨u, heW (by rw [he_eq]; simp), fun h => (mem_erase.mp he).1 (he_eq.trans (by rw [h, pair_comm])), hxu, he_eq ▸ (mem_filter.mp heH).1⟩

private lemma forest_no_tri_v {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ Tight (remaining M A) 5)
    {v h u : V} (huv3 : (used c A v).card = 3) (huh : used c A h = univ \ used c A v)
    (huW : u ∈ W) (hrem_vh : ({v, h} : B) ∈ remaining M A)
    (hrem_vu : ({v, u} : B) ∈ remaining M A) (hrem_hu : ({h, u} : B) ∈ remaining M A) : False := by
  have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
  have hFu : 3 ≤ ((univ : Finset I) \ used c A u).card := by
    have := load_bound_nine hC h8 hc hA u
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hFv4 : ((univ : Finset I) \ used c A v).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv3]
  have hFh3 : ((univ : Finset I) \ used c A h).card = 3 := by
    rw [huh, Finset.sdiff_sdiff_eq_self (subset_univ _), huv3]
  have hd (x y : V) (hrem : ({x, y} : B) ∈ remaining M A) :
      Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
    rw [disjoint_left]; intro i h1 h2
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
    exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
  have hge10 : 10 ≤ (((univ : Finset I) \ used c A v) ∪ ((univ : Finset I) \ used c A h) ∪ ((univ : Finset I) \ used c A u)).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd v u hrem_vu, hd h u hrem_hu⟩),
        card_union_of_disjoint (hd v h hrem_vh), hFv4, hFh3]; omega
  have hle7 := card_le_univ (((univ : Finset I) \ used c A v) ∪ ((univ : Finset I) \ used c A h) ∪ ((univ : Finset I) \ used c A u))
  rw [Fintype.card_fin] at hle7; omega

private lemma forest_no_tri_high {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {a b d : V} (hra : rd M A a = 5) (hrb : rd M A b = 5) (hrd : rd M A d = 5)
    (hab : ({a, b} : B) ∈ remaining M A) (had : ({a, d} : B) ∈ remaining M A)
    (hbd : ({b, d} : B) ∈ remaining M A) : False := by
  have hF (u : V) (hru : rd M A u = 5) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
    have := load_bound_nine hC h8 hc hA u
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hd (x y : V) (hrem : ({x, y} : B) ∈ remaining M A) :
      Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
    rw [disjoint_left]; intro i h1 h2
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
    exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
  have hge9 : 9 ≤ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d)).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd a d had, hd b d hbd⟩),
        card_union_of_disjoint (hd a b hab)]
    have := hF a hra; have := hF b hrb; have := hF d hrd; omega
  have hle7 := card_le_univ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d))
  rw [Fintype.card_fin] at hle7; omega

private lemma deg6_incidence_split {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hrx6 : rd M A x = 6) :
    let H := high M
    let R := (univ : B) \ H
    let Y := nb (remaining M A) x
    let YR := Y ∩ R
    let YH := Y ∩ H
    let ZH := (H.erase x) \ YH
    let Fx := (univ : Finset I) \ used c A x
    let TF := (Triples M).attach.filter fun T => c T ∈ Fx
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    x ∈ H ∧ Fx.card = 4 ∧
    (∀ p ∈ P, (p.1 ∩ Y).card = 1 ∧
      ∃ y ∈ Y, ∃ z ∈ ZH ∪ (R \ YR), p.1 = {y, z} ∧ 5 ≤ rd M A z) ∧
    24 ≤ (∑ T ∈ TF, (T.1 ∩ YR).card) + (∑ T ∈ TF, (T.1 ∩ YH).card) +
      (∑ z ∈ ZH, (P.filter fun p => z ∈ p.1).card) + (∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card) := by
  intro H R Y YR YH ZH Fx TF P
  have hxH : x ∈ H := by
    by_contra hxnh
    have hle8 : pd M x + td M x ≤ 8 := by
      by_contra! h9; exact hxnh (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have := degree_five_at_low_load hC h8 hc hpaired hA hm hcard x hle8; omega
  have hux3 : (used c A x).card = 3 := by
    have h1 := load_bound_nine hC h8 hc hA x
    have h2 := used_card hc hA x
    have h3 := rd_add_ac hA x
    have h4 := (mem_filter.mp hxH).2
    omega
  have hFx4 : Fx.card = 4 := by
    dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
  have hY6 : Y.card = 6 := by
    dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
  have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
  have hP_prop : ∀ p ∈ P, (p.1 ∩ Y).card = 1 ∧
      ∃ y ∈ Y, ∃ z ∈ ZH ∪ (R \ YR), p.1 = {y, z} ∧ 5 ≤ rd M A z := by
    intro p hp
    obtain ⟨hpA, hpF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, hzy, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, j⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hznY : z ∉ Y := fun hzY => no_P_in_Y hC h8 hc hA hm hcard hrx6 hyY hzY (mem_sdiff.mp hpF).2 hp_pair
    have hzx : z ≠ x := fun h => (mem_sdiff.mp hpF).2 (mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp [h], rfl⟩))
    have hrz5 : 5 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hpF).2; omega
    have hz_mem : z ∈ ZH ∪ (R \ YR) := by
      by_cases hzH : z ∈ H
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzH⟩, fun h => hznY (mem_inter.mp h).1⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzH⟩, fun h => hznY (mem_inter.mp h).1⟩)
    have hcard1 : (p.1 ∩ Y).card = 1 := by
      have heq : p.1 ∩ Y = {y} := by
        ext w; simp only [hp1, mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hw, hwY⟩ => hw.elim id fun h => absurd (h ▸ hwY) hznY, fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [heq, card_singleton]
    exact ⟨hcard1, y, hyY, z, hz_mem, hp1, hrz5⟩
  have hinc : 24 ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
    have hpt (y : V) (hy : y ∈ Y) :
        4 ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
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
      have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      omega
    have hsum := sum_le_sum hpt
    rw [sum_const, smul_eq_mul, hY6, sum_add_distrib] at hsum
    have h1 := sum_inter_incidences TF Y (fun T => T.1)
    have h2 := sum_inter_incidences P Y Prod.fst
    omega
  have hTF_sp : ∑ T ∈ TF, (T.1 ∩ Y).card = (∑ T ∈ TF, (T.1 ∩ YR).card) + ∑ T ∈ TF, (T.1 ∩ YH).card := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun T _ => ?_
    have hd : Disjoint (T.1 ∩ YR) (T.1 ∩ YH) := disjoint_left.mpr fun w h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h1).2).2).2 (mem_inter.mp (mem_inter.mp h2).2).2
    have hu : (T.1 ∩ YR) ∪ (T.1 ∩ YH) = T.1 ∩ Y := by
      ext w; simp only [YR, YH, R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hd, hu]
  have hP_sp : ∑ p ∈ P, (p.1 ∩ Y).card =
      (∑ z ∈ ZH, (P.filter fun p => z ∈ p.1).card) + ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card := by
    have h1 : ∑ p ∈ P, (p.1 ∩ Y).card = ∑ p ∈ P, (p.1 ∩ (ZH ∪ (R \ YR))).card := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hc1, y, hyY, z, hzM, hp1, _⟩ := hP_prop p hp
      have heq : p.1 ∩ (ZH ∪ (R \ YR)) = {z} := by
        ext w; simp only [hp1, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hwM⟩
          · rcases mem_union.mp hwM with h | h
            · exact absurd (mem_inter.mpr ⟨hyY, (mem_erase.mp (mem_sdiff.mp h).1).2⟩) (mem_sdiff.mp h).2
            · exact absurd (mem_inter.mpr ⟨hyY, (mem_sdiff.mp h).1⟩) (mem_sdiff.mp h).2
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hzM⟩
      rw [hc1, heq, card_singleton]
    rw [h1, sum_inter_incidences P (ZH ∪ (R \ YR)) Prod.fst, sum_union]
    exact disjoint_left.mpr fun w h1 h2 =>
      (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_erase.mp (mem_sdiff.mp h1).1).2
  exact ⟨hxH, hFx4, hP_prop, by omega⟩

/-- Coverage of `R` by triples of `x` gives `YR.card + |Cov_R(x)| ≤ R.card` and bounds `free_r`. -/
private lemma cov_R_of_x {L M : S} (hC : Core L M) {A : Assign} (x : V) :
    let H := high M
    let R := (univ : B) \ H
    let Tx := (Triples M).filter (x ∈ ·)
    let CovR := Tx.biUnion fun t => t ∩ R
    let sx := ∑ t ∈ Tx, ((t ∩ H).card - 1)
    x ∈ H →
    CovR ⊆ R ∧ Disjoint CovR (nb (remaining M A) x) ∧
    CovR.card + sx = 2 * td M x ∧
    (∑ t ∈ Tx, (t ∩ H).card.choose 2) ≥ sx := by
  intro H R Tx CovR sx hxH
  have hsub : CovR ⊆ R := biUnion_subset.mpr fun _ _ => inter_subset_right
  have hdj_nb : Disjoint CovR (nb (remaining M A) x) := disjoint_left.mpr fun w hwC hwnb => by
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwC
    have hp := (mem_sdiff.mp (mem_nb.mp hwnb)).1
    have htT := (mem_filter.mp ht).1
    have hne : ({x, w} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t htT; rw [h] at c1; omega
    have hsub2 : ({x, w} : B) ⊆ ({x, w} : B) ∩ t := by simp [(mem_filter.mp ht).2, (mem_inter.mp hwt).1]
    have hc' := (card_le_card hsub2).trans
      (Core.linear hC {x, w} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
    rw [card_pair (mem_pair_ne hp)] at hc'; omega
  have hpw : (Tx : Set B).PairwiseDisjoint fun t => t ∩ R := by
    intro t1 ht1 t2 ht2 h12
    rw [Function.onFun, disjoint_left]; intro w h1 h2
    have hxw : x ≠ w := fun h => (mem_sdiff.mp (mem_inter.mp h1).2).2 (h ▸ hxH)
    have hsub2 : ({x, w} : B) ⊆ t1 ∩ t2 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩
    have hc' := (card_le_card hsub2).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
    rw [card_pair hxw] at hc'; omega
  have hcard_eq : CovR.card + sx = 2 * td M x := by
    dsimp [CovR, sx]; rw [card_biUnion hpw, ← sum_add_distrib]
    calc _ = ∑ _t ∈ Tx, 2 := sum_congr rfl fun t ht => by
              have hsp := card_sdiff_add_card_inter t H
              have heq : t \ H = t ∩ R := by ext w; simp [R]
              rw [heq, h3_triples hC t (mem_filter.mp ht).1] at hsp
              have hge1 : 1 ≤ (t ∩ H).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_filter.mp ht).2, hxH⟩⟩
              omega
      _ = 2 * td M x := by rw [sum_const, smul_eq_mul, mul_comm]
  have hge_sx : ∑ t ∈ Tx, (t ∩ H).card.choose 2 ≥ sx := by
    refine sum_le_sum fun t ht => ?_
    have hle3 : (t ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC t (mem_filter.mp ht).1))
    have hge1 : 1 ≤ (t ∩ H).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_filter.mp ht).2, hxH⟩⟩
    interval_cases (t ∩ H).card <;> decide
  exact ⟨hsub, hdj_nb, hcard_eq, hge_sx⟩

/-- Absorbed edges of `x` land in `ZH ∪ ((R \ YR) \ CovR)`, giving the forced drop on `ZH`. -/
private lemma x_absorbed_drop {L M : S} (hC : Core L M) {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} (_hxH : x ∈ high M) :
    let H := high M
    let R := (univ : B) \ H
    let Y := nb (remaining M A) x
    let YR := Y ∩ R
    let YH := Y ∩ H
    let ZH := (H.erase x) \ YH
    let CovR := ((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R
    let freeR := (R \ YR) \ CovR
    let xhit (z : V) : ℕ := if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0
    ac A x = (∑ z ∈ ZH, xhit z) + ∑ z ∈ freeR, xhit z := by
  intro H R Y YR YH ZH CovR freeR xhit
  have hex (p : ↑(ai A x)) : ∃ z, z ≠ x ∧ p.1.1 = {x, z} :=
    ends (pair2 (hA.1 p.1 (mem_filter.mp p.2).1).1) (mem_filter.mp p.2).2
  choose f hf_ne hf_eq using hex
  have hinj : Function.Injective f := fun p1 p2 heq => Subtype.ext <| by
    by_contra h12'
    exact (hA.2 p1.1 (mem_filter.mp p1.2).1 p2.1 (mem_filter.mp p2.2).1 h12').1
      ((hf_eq p1).trans (heq ▸ (hf_eq p2).symm))
  let Im := (ai A x).attach.image f
  have hIm_c : Im.card = ac A x := by dsimp [Im, ac]; rw [card_image_of_injective _ hinj, card_attach]
  have hIm_sub : Im ⊆ ZH ∪ freeR := fun z hz => by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hz
    have hpA := (mem_filter.mp p.2).1
    have hp_eq := hf_eq p
    have hp_pair : (({x, f p} : B), p.1.2) ∈ A := by rcases p with ⟨⟨e, i⟩, _⟩; dsimp at hp_eq hpA ⊢; rwa [← hp_eq]
    have hnotY : f p ∉ Y := fun hY => (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp_pair, rfl⟩)
    by_cases hH : f p ∈ H
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hf_ne p, hH⟩, fun h => hnotY (mem_inter.mp h).1⟩)
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hH⟩,
        fun h => hnotY (mem_inter.mp h).1⟩, fun hC' => ?_⟩)
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hC'
      have hpP := (hA.1 _ hp_pair).1
      have htT := (mem_filter.mp ht).1
      have hne : ({x, f p} : B) ≠ t := fun h => by
        have c1 : ({x, f p} : B).card = 2 := pair2 hpP
        have c2 : t.card = 3 := h3_triples hC t htT
        rw [h] at c1; omega
      have hsub2 : ({x, f p} : B) ⊆ ({x, f p} : B) ∩ t := by simp [(mem_filter.mp ht).2, (mem_inter.mp hwt).1]
      have hc' := (card_le_card hsub2).trans
        (Core.linear hC {x, f p} (Core.subset hC (mem_filter.mp hpP).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
      rw [card_pair (mem_pair_ne hpP)] at hc'; omega
  have hmem_iff (z : V) : z ∈ Im ↔ ∃ i, (({x, z} : B), i) ∈ A := by
    constructor
    · intro hz; obtain ⟨p, _, rfl⟩ := mem_image.mp hz
      have hpA := (mem_filter.mp p.2).1; have hp_eq := hf_eq p
      exact ⟨p.1.2, by rcases p with ⟨⟨e, i⟩, hp2⟩; dsimp at hp_eq hpA ⊢; rwa [← hp_eq]⟩
    · rintro ⟨i, hiA⟩
      have hp : (({x, z} : B), i) ∈ ai A x := mem_filter.mpr ⟨hiA, by simp⟩
      have hfz : f ⟨(({x, z} : B), i), hp⟩ = z := by
        have h1 := hf_eq ⟨(({x, z} : B), i), hp⟩
        have hmem : z ∈ ({x, f ⟨(({x, z} : B), i), hp⟩} : B) := by rw [← h1]; simp
        have hzx : z ≠ x := (mem_pair_ne (hA.1 _ hiA).1).symm
        exact (show z = f ⟨(({x, z} : B), i), hp⟩ by simpa [hzx] using hmem).symm
      exact mem_image.mpr ⟨⟨(({x, z} : B), i), hp⟩, mem_attach _ _, hfz⟩
  have hsum_eq (S0 : B) : ∑ z ∈ S0, xhit z = (S0 ∩ Im).card := by
    dsimp [xhit]; rw [← sum_filter, card_eq_sum_ones]; congr 1; ext z; simp [hmem_iff]
  have hdj : Disjoint ZH freeR := disjoint_left.mpr fun w h1 h2 =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1).2 (mem_erase.mp (mem_sdiff.mp h1).1).2
  rw [hsum_eq ZH, hsum_eq freeR, ← card_union_of_disjoint (hdj.mono inter_subset_left inter_subset_left)]
  have hu : (ZH ∩ Im) ∪ (freeR ∩ Im) = Im := by
    ext w; simp only [mem_union, mem_inter]
    exact ⟨fun h => h.elim And.right And.right, fun h => (mem_union.mp (hIm_sub h)).elim (fun h1 => Or.inl ⟨h1, h⟩) (fun h2 => Or.inr ⟨h2, h⟩)⟩
  rw [hu, hIm_c]

/-- Bound on `P` edges at `z ∈ ZH`: `deg_P z + xhit z ≤ ac A z ≤ (4 - td M z)` when `deg_P z ≥ 1`, and `≤ 4 - td M z` always! -/
private lemma degP_ZH_bound {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x : V} (hrx6 : rd M A x = 6) :
    let H := high M
    let Y := nb (remaining M A) x
    let Fx := (univ : Finset I) \ used c A x
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    let xhit (z : V) : ℕ := if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0
    ∀ z ∈ (H.erase x) \ (Y ∩ H),
      (P.filter fun p => z ∈ p.1).card + xhit z ≤ 4 - td M z := by
  intro H Y Fx P xhit z hz
  have hzH : z ∈ H := (mem_erase.mp (mem_sdiff.mp hz).1).2
  have hzx : z ≠ x := (mem_erase.mp (mem_sdiff.mp hz).1).1
  have htdpd := high_td_pd hC h8 hzH
  by_cases hp0 : (P.filter fun p => z ∈ p.1).card = 0
  · dsimp [xhit]; split_ifs <;> rcases htdpd with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  · obtain ⟨p0, hp0m⟩ := card_pos.mp (Nat.pos_of_ne_zero hp0)
    obtain ⟨hp0P, hzp0⟩ := mem_filter.mp hp0m
    obtain ⟨hp0A, hp0F, ⟨y0, hy0⟩⟩ := mem_filter.mp hp0P
    obtain ⟨hy0p, hy0Y⟩ := mem_inter.mp hy0
    have hy0z : y0 ≠ z := fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h ▸ hy0Y, hzH⟩)
    have hp0_eq : p0.1 = {y0, z} := by
      obtain ⟨w, hwy, hw_eq⟩ := ends (pair2 (hA.1 p0 hp0A).1) hy0p
      have : z = w := by
        have hmem : z ∈ ({y0, w} : B) := by rw [← hw_eq]; exact hzp0
        simpa [hy0z.symm] using hmem
      rw [hw_eq, this]
    have hp0_pair : (({y0, z} : B), p0.2) ∈ A := by rcases p0 with ⟨e, j⟩; dsimp at hp0_eq ⊢; rwa [← hp0_eq]
    have hrz5 : 5 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy0Y) hp0_pair (mem_sdiff.mp hp0F).2; omega
    have hrac := rd_add_ac hA z
    have hPsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    by_cases hxh : ∃ i, (({x, z} : B), i) ∈ A
    · obtain ⟨ix, hixA⟩ := hxh
      have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h => by
        have hF := (mem_filter.mp (mem_filter.mp h).1).2.1
        exact (mem_sdiff.mp hF).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
      have hsub' : insert (({x, z} : B), ix) (P.filter fun p => z ∈ p.1) ⊆ ai A z :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩
      have hc' := card_le_card hsub'
      rw [card_insert_of_notMem hnotP] at hc'
      change (P.filter fun p => z ∈ p.1).card + 1 ≤ ac A z at hc'
      dsimp [xhit]; rw [if_pos ⟨ix, hixA⟩]
      rcases htdpd with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
    · have hc' := card_le_card hPsub
      change (P.filter fun p => z ∈ p.1).card ≤ ac A z at hc'
      dsimp [xhit]; rw [if_neg hxh]
      rcases htdpd with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega

/-- Every `z ∈ R \ YR` with `deg_P z ≥ 1` has `deg_{ER} z ≥ 1 + ac A z` (and `≥ 2 + ac A z` if `z ∈ CovR`)! -/
private lemma degP_R_bound {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x : V} (hxH : x ∈ high M) (hrx6 : rd M A x = 6) (hH_le4 : (high M).card ≤ 4) :
    let H := high M
    let R := (univ : B) \ H
    let ER := (Pairs M).filter fun e => e ⊆ R
    let Y := nb (remaining M A) x
    let YR := Y ∩ R
    let CovR := ((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R
    let Fx := (univ : Finset I) \ used c A x
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    ∀ z ∈ R \ YR, 1 ≤ (P.filter fun p => z ∈ p.1).card →
      (P.filter fun p => z ∈ p.1).card ≤ 2 ∧
      1 + (P.filter fun p => z ∈ p.1).card ≤ (ER.filter fun e => z ∈ e).card ∧
      (z ∈ CovR → 2 + (P.filter fun p => z ∈ p.1).card ≤ (ER.filter fun e => z ∈ e).card) := by
  intro H R ER Y YR CovR Fx P z hz hpos
  obtain ⟨p0, hp0m⟩ := card_pos.mp hpos
  obtain ⟨hp0P, hzp0⟩ := mem_filter.mp hp0m
  obtain ⟨hp0A, hp0F, ⟨y0, hy0⟩⟩ := mem_filter.mp hp0P
  obtain ⟨hy0p, hy0Y⟩ := mem_inter.mp hy0
  have hzR := (mem_sdiff.mp hz).1
  have hz_nH : z ∉ H := (mem_sdiff.mp hzR).2
  have hy0z : y0 ≠ z := fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h ▸ hy0Y, hzR⟩)
  have hp0_eq : p0.1 = {y0, z} := by
    obtain ⟨w, hwy, hw_eq⟩ := ends (pair2 (hA.1 p0 hp0A).1) hy0p
    have : z = w := by
      have hmem : z ∈ ({y0, w} : B) := by rw [← hw_eq]; exact hzp0
      simpa [hy0z.symm] using hmem
    rw [hw_eq, this]
  have hp0_pair : (({y0, z} : B), p0.2) ∈ A := by rcases p0 with ⟨e, j⟩; dsimp at hp0_eq ⊢; rwa [← hp0_eq]
  have hrz5 : 5 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy0Y) hp0_pair (mem_sdiff.mp hp0F).2; omega
  have hle8 : pd M z + td M z ≤ 8 := by
    by_contra! hgt8; exact hz_nH (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have htd1 := td_pos_of_full hC z
  have hrac := rd_add_ac hA z
  have hPsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hPle : (P.filter fun p => z ∈ p.1).card ≤ ac A z := card_le_card hPsub
  have hER_nb : (ER.filter fun e => z ∈ e).card = (nb (Pairs M) z ∩ R).card := by
    have heq : nb (Pairs M) z ∩ R = nb ER z := by
      ext w; simp only [mem_inter, mem_nb, ER, mem_filter]
      exact ⟨fun ⟨hp, hwR⟩ => ⟨hp, insert_subset_iff.mpr ⟨hzR, singleton_subset_iff.mpr hwR⟩⟩,
        fun ⟨hp, hsub⟩ => ⟨hp, hsub (by simp)⟩⟩
    rw [heq, nb_card (E := ER) (fun _ he => pair2 (mem_filter.mp he).1) z]
  have hsp := card_sdiff_add_card_inter (nb (Pairs M) z) H
  have heqR : nb (Pairs M) z \ H = nb (Pairs M) z ∩ R := by ext w; simp [R]
  rw [heqR, nb_card (E := Pairs M) (fun _ he => pair2 he) z] at hsp
  change (nb (Pairs M) z ∩ R).card + (nb (Pairs M) z ∩ H).card = pd M z at hsp
  have hH_bd : (nb (Pairs M) z ∩ H).card ≤ 4 := (card_le_card inter_subset_right).trans hH_le4
  refine ⟨by omega, by omega, fun hzC => ?_⟩
  have hx_nnb : x ∉ nb (Pairs M) z := fun hnb => by
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hzC
    have hpP : ({x, z} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp hnb
    have htT := (mem_filter.mp ht).1
    have hne : ({x, z} : B) ≠ t := fun h => by have c1 := pair2 hpP; have c2 := h3_triples hC t htT; rw [h] at c1; omega
    have hsub2 : ({x, z} : B) ⊆ ({x, z} : B) ∩ t := by simp [(mem_filter.mp ht).2, (mem_inter.mp hwt).1]
    have hc' := (card_le_card hsub2).trans
      (Core.linear hC {x, z} (Core.subset hC (mem_filter.mp hpP).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
    rw [card_pair (mem_pair_ne hpP)] at hc'; omega
  have hsub_er : nb (Pairs M) z ∩ H ⊆ H.erase x := fun w hw =>
    mem_erase.mpr ⟨fun h => hx_nnb (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
  have hH3 : (nb (Pairs M) z ∩ H).card ≤ 3 := by
    have := card_le_card hsub_er; rw [card_erase_of_mem hxH] at this; omega
  omega

/-- Aggregate bound on `∑ z ∈ R \ YR, deg_P z` in terms of `ER.card ≤ 3` and `freeR.card`. -/
private lemma sum_degP_R_bound {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x : V} (hxH : x ∈ high M) (hrx6 : rd M A x = 6) (hH_le4 : (high M).card ≤ 4) :
    let H := high M
    let R := (univ : B) \ H
    let ER := (Pairs M).filter fun e => e ⊆ R
    let Y := nb (remaining M A) x
    let YR := Y ∩ R
    let CovR := ((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R
    let freeR := (R \ YR) \ CovR
    let Fx := (univ : Finset I) \ used c A x
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    let sR := ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card
    (ER.card ≤ 1 → sR = 0) ∧
    (ER.card = 2 → sR ≤ if 1 ≤ freeR.card then 1 else 0) ∧
    (ER.card = 3 → sR ≤ if 3 ≤ freeR.card then 3 else if 1 ≤ freeR.card then 2 else 1) := by
  intro H R ER Y YR CovR freeR Fx P sR
  have hdeg (z : V) (hz : z ∈ R \ YR) :
      (ER.filter fun e => z ∈ e).card ≤ ER.card := card_le_card (filter_subset _ _)
  have hsum_deg (S0 : B) (hS0 : S0 ⊆ R \ YR) :
      ∑ z ∈ S0, (ER.filter fun e => z ∈ e).card ≤ 2 * ER.card := by
    have h1 := sum_inter_incidences ER S0 id
    dsimp at h1; rw [← h1]
    calc _ ≤ ∑ _e ∈ ER, 2 := sum_le_sum fun e he => (card_le_card inter_subset_left).trans (le_of_eq (pair2 (mem_filter.mp he).1))
      _ = 2 * ER.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hbd := degP_R_bound hC h8 hA hm hxH hrx6 hH_le4
  change ∀ z ∈ R \ YR, 1 ≤ (P.filter fun p => z ∈ p.1).card →
    (P.filter fun p => z ∈ p.1).card ≤ 2 ∧
    1 + (P.filter fun p => z ∈ p.1).card ≤ (ER.filter fun e => z ∈ e).card ∧
    (z ∈ CovR → 2 + (P.filter fun p => z ∈ p.1).card ≤ (ER.filter fun e => z ∈ e).card) at hbd
  let Act := (R \ YR).filter fun z => 1 ≤ (P.filter fun p => z ∈ p.1).card
  have hsR_eq : sR = ∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card := by
    dsimp [sR, Act]; symm; exact sum_subset (filter_subset _ _) fun z hz hna => by
      by_contra hne; exact hna (mem_filter.mpr ⟨hz, Nat.pos_of_ne_zero hne⟩)
  have hAct_sub : Act ⊆ R \ YR := filter_subset _ _
  refine ⟨fun hER1 => ?_, fun hER2 => ?_, fun hER3 => ?_⟩
  · rw [hsR_eq]; refine sum_eq_zero fun z hz => ?_
    have h1 := (hbd z (hAct_sub hz) (mem_filter.mp hz).2).2.1
    have h2 := hdeg z (hAct_sub hz)
    omega
  · rw [hsR_eq]
    have hA_sub_free : Act ⊆ freeR := fun z hz => by
      refine mem_sdiff.mpr ⟨hAct_sub hz, fun hzC => ?_⟩
      have h1 := (hbd z (hAct_sub hz) (mem_filter.mp hz).2).2.2 hzC
      have h2 := hdeg z (hAct_sub hz); have h3 := (mem_filter.mp hz).2; omega
    have hall1 : ∀ z ∈ Act, (P.filter fun p => z ∈ p.1).card = 1 := fun z hz => by
      have h1 := (hbd z (hAct_sub hz) (mem_filter.mp hz).2).2.1
      have h2 := hdeg z (hAct_sub hz); have h3 := (mem_filter.mp hz).2; omega
    have hAct_le2 : Act.card ≤ 2 := by
      have hs := hsum_deg Act hAct_sub
      have hge : 2 * Act.card ≤ ∑ z ∈ Act, (ER.filter fun e => z ∈ e).card := by
        calc 2 * Act.card = ∑ _z ∈ Act, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun z hz => by
            have := (hbd z (hAct_sub hz) (mem_filter.mp hz).2).2.1; have := (mem_filter.mp hz).2; omega
      omega
    -- Wait: if Act.card = 2, then sum deg_ER >= 4 = 2*ER.card forces BOTH edges of ER to lie INSIDE Act (contradicting SimpleGraph, at most 1 edge between 2 vertices!)!
    have hAct_le1 : Act.card ≤ 1 := by
      by_contra! hgt1
      have hAct2 : Act.card = 2 := by omega
      obtain ⟨u, v, huv, hAct_eq⟩ := card_eq_two.mp hAct2
      have huA : u ∈ Act := by rw [hAct_eq]; simp
      have hvA : v ∈ Act := by rw [hAct_eq]; simp
      have hdu : (ER.filter fun e => u ∈ e).card = 2 := by
        have h1 := (hbd u (hAct_sub huA) (mem_filter.mp huA).2).2.1
        have h2 := hdeg u (hAct_sub huA); have h3 := (mem_filter.mp huA).2; omega
      have hdv : (ER.filter fun e => v ∈ e).card = 2 := by
        have h1 := (hbd v (hAct_sub hvA) (mem_filter.mp hvA).2).2.1
        have h2 := hdeg v (hAct_sub hvA); have h3 := (mem_filter.mp hvA).2; omega
      have hequ : ER.filter (fun e => u ∈ e) = ER := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have heqv : ER.filter (fun e => v ∈ e) = ER := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < ER.card)
      have he1_eq : e1 = {u, v} := by
        have hu1 : u ∈ e1 := (mem_filter.mp (show e1 ∈ ER.filter (fun e => u ∈ e) from hequ.symm ▸ he1)).2
        have hv1 : v ∈ e1 := (mem_filter.mp (show e1 ∈ ER.filter (fun e => v ∈ e) from heqv.symm ▸ he1)).2
        exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu1, singleton_subset_iff.mpr hv1⟩)
          (by rw [pair2 (mem_filter.mp he1).1, card_pair huv])).symm
      have he2_eq : e2 = {u, v} := by
        have hu2 : u ∈ e2 := (mem_filter.mp (show e2 ∈ ER.filter (fun e => u ∈ e) from hequ.symm ▸ he2)).2
        have hv2 : v ∈ e2 := (mem_filter.mp (show e2 ∈ ER.filter (fun e => v ∈ e) from heqv.symm ▸ he2)).2
        exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu2, singleton_subset_iff.mpr hv2⟩)
          (by rw [pair2 (mem_filter.mp he2).1, card_pair huv])).symm
      exact h12 (he1_eq.trans he2_eq.symm)
    have hcard_free := card_le_card hA_sub_free
    calc ∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card
        = Act.card := by rw [sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one]
      _ ≤ if 1 ≤ freeR.card then 1 else 0 := by split_ifs <;> omega
  · rw [hsR_eq]
    have hsum_bd := hsum_deg Act hAct_sub
    have hlow : ∑ z ∈ Act, (1 + (P.filter fun p => z ∈ p.1).card + if z ∈ CovR then 1 else 0) ≤
        ∑ z ∈ Act, (ER.filter fun e => z ∈ e).card := sum_le_sum fun z hz => by
      have h := hbd z (hAct_sub hz) (mem_filter.mp hz).2
      split_ifs with hC'
      · have := h.2.2 hC'; omega
      · omega
    have hlow' : Act.card + (∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card) + (Act ∩ CovR).card ≤ 6 := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hlow
      have hite : (∑ z ∈ Act, if z ∈ CovR then 1 else 0) = (Act ∩ CovR).card := by
        rw [← sum_filter, card_eq_sum_ones]; congr 1
      omega
    -- Also for each z ∈ Act, deg_P z ≤ 2 (and ≤ 1 if z ∈ CovR)!
    have h1_cov (z : V) (hz : z ∈ Act) (hzC : z ∈ CovR) : (P.filter fun p => z ∈ p.1).card = 1 := by
      have h1 := (hbd z (hAct_sub hz) (mem_filter.mp hz).2).2.2 hzC
      have h2 := hdeg z (hAct_sub hz); have h3 := (mem_filter.mp hz).2; omega
    -- Also if z ∈ Act has deg_P z = 2, then deg_ER z = 3, so NO OTHER w ∈ Act can have deg_ER w = 3 (2 vertices can't share 3 edges)!
    have hno_two_deg3 : (Act.filter fun z => (ER.filter fun e => z ∈ e).card = 3).card ≤ 1 := by
      by_contra! hgt1
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt1
      have hdu := (mem_filter.mp hu).2; have hdv := (mem_filter.mp hv).2
      have hequ : ER.filter (fun e => u ∈ e) = ER := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have heqv : ER.filter (fun e => v ∈ e) = ER := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < ER.card)
      have he1_eq : e1 = {u, v} :=
        (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (show e1 ∈ ER.filter (fun e => u ∈ e) from hequ.symm ▸ he1)).2,
          singleton_subset_iff.mpr (mem_filter.mp (show e1 ∈ ER.filter (fun e => v ∈ e) from heqv.symm ▸ he1)).2⟩)
          (by rw [pair2 (mem_filter.mp he1).1, card_pair huv])).symm
      have he2_eq : e2 = {u, v} :=
        (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (show e2 ∈ ER.filter (fun e => u ∈ e) from hequ.symm ▸ he2)).2,
          singleton_subset_iff.mpr (mem_filter.mp (show e2 ∈ ER.filter (fun e => v ∈ e) from heqv.symm ▸ he2)).2⟩)
          (by rw [pair2 (mem_filter.mp he2).1, card_pair huv])).symm
      exact h12 (he1_eq.trans he2_eq.symm)
    -- Every z ∈ Act ∩ CovR has deg_ER z = 3! Every z ∈ Act with deg_P z = 2 has deg_ER z = 3!
    have hcov_deg3 : Act ∩ CovR ⊆ Act.filter fun z => (ER.filter fun e => z ∈ e).card = 3 := fun z hz => by
      obtain ⟨hzA, hzC⟩ := mem_inter.mp hz
      have h1 := (hbd z (hAct_sub hzA) (mem_filter.mp hzA).2).2.2 hzC
      have h2 := hdeg z (hAct_sub hzA); have h3 := (mem_filter.mp hzA).2
      exact mem_filter.mpr ⟨hzA, by omega⟩
    have h2_deg3 : (Act.filter fun z => (P.filter fun p => z ∈ p.1).card = 2) ⊆
        Act.filter fun z => (ER.filter fun e => z ∈ e).card = 3 := fun z hz => by
      obtain ⟨hzA, h2p⟩ := mem_filter.mp hz
      have h1 := (hbd z (hAct_sub hzA) (mem_filter.mp hzA).2).2.1
      have h2 := hdeg z (hAct_sub hzA)
      exact mem_filter.mpr ⟨hzA, by omega⟩
    have hcov_le1 : (Act ∩ CovR).card ≤ 1 := (card_le_card hcov_deg3).trans hno_two_deg3
    have h2_le1 : (Act.filter fun z => (P.filter fun p => z ∈ p.1).card = 2).card ≤ 1 :=
      (card_le_card h2_deg3).trans hno_two_deg3
    have hAct_free : (Act \ CovR).card ≤ freeR.card := card_le_card fun z hz =>
      mem_sdiff.mpr ⟨hAct_sub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
    have hAct_sp := card_sdiff_add_card_inter Act CovR
    -- Also Act.card ≤ ∑ z ∈ Act, deg_P z ≤ Act.card + (Act.filter (deg_P = 2)).card!
    have hsum_le_act : ∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card ≤
        Act.card + (Act.filter fun z => (P.filter fun p => z ∈ p.1).card = 2).card := by
      have h1 : ∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card ≤
          ∑ z ∈ Act, (1 + if (P.filter fun p => z ∈ p.1).card = 2 then 1 else 0) :=
        sum_le_sum fun z hz => by
          have h := (hbd z (hAct_sub hz) (mem_filter.mp hz).2).1
          split_ifs with h2 <;> omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, ← card_eq_sum_ones] at h1
      exact h1
    have hsum_ge_act : Act.card ≤ ∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card := by
      calc Act.card = ∑ _z ∈ Act, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun z hz => (mem_filter.mp hz).2
    -- If freeR.card = 0: Act ⊆ CovR ⇒ Act.card ≤ 1 and deg_P = 1 ⇒ sum ≤ 1!
    -- If freeR.card = 1 or 2: Act.card ≤ 3; if Act.card = 3, Act ∩ CovR = 1, Act \ CovR = 2,
    --   then hlow' says 3 + sum + 1 ≤ 6 ⇒ sum ≤ 2! Wait: if Act.card = 2, Act \ CovR = 2, Act ∩ CovR = 0:
    --   could sum = 3 (one deg_P=2, one deg_P=1)?
    --   CHECK! If u has deg_P=2 (deg_ER=3) and v has deg_P=1 (deg_ER >= 2):
    --   Then u is in ALL 3 edges of ER (a star centered at u!), so v can ONLY be in 1 edge {u, v}, contradicting deg_ER v >= 2!!
    have hno_deg3_and_other : ∀ u ∈ Act, (ER.filter fun e => u ∈ e).card = 3 → Act.card = 1 := fun u hu hdu => by
      by_contra hne1
      have hge2 : 2 ≤ Act.card := by have := card_pos.mpr ⟨u, hu⟩; omega
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < (Act.erase u).card)
      obtain ⟨hvu, hvA⟩ := mem_erase.mp hv
      have hequ : ER.filter (fun e => u ∈ e) = ER := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hdv_ge2 : 2 ≤ (ER.filter fun e => v ∈ e).card := by
        have := (hbd v (hAct_sub hvA) (mem_filter.mp hvA).2).2.1; have := (mem_filter.mp hvA).2; omega
      obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < (ER.filter fun e => v ∈ e).card)
      have he1_eq : e1 = {u, v} :=
        (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (show e1 ∈ ER.filter (fun e => u ∈ e) from hequ.symm ▸ (mem_filter.mp he1).1)).2,
          singleton_subset_iff.mpr (mem_filter.mp he1).2⟩)
          (by rw [pair2 (mem_filter.mp (mem_filter.mp he1).1).1, card_pair hvu.symm])).symm
      have he2_eq : e2 = {u, v} :=
        (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (show e2 ∈ ER.filter (fun e => u ∈ e) from hequ.symm ▸ (mem_filter.mp he2).1)).2,
          singleton_subset_iff.mpr (mem_filter.mp he2).2⟩)
          (by rw [pair2 (mem_filter.mp (mem_filter.mp he2).1).1, card_pair hvu.symm])).symm
      exact h12 (he1_eq.trans he2_eq.symm)
    by_cases h3 : (Act.filter fun z => (ER.filter fun e => z ∈ e).card = 3).Nonempty
    · obtain ⟨u, hu⟩ := h3
      have hA1 := hno_deg3_and_other u (mem_filter.mp hu).1 (mem_filter.mp hu).2
      have hsum_le2 : ∑ z ∈ Act, (P.filter fun p => z ∈ p.1).card ≤ 2 := by omega
      split_ifs with hf3 hf1
      · omega
      · omega
      · have hAC : Act ⊆ CovR := fun z hz => by
          by_contra hnc; have : 1 ≤ (Act \ CovR).card := card_pos.mpr ⟨z, mem_sdiff.mpr ⟨hz, hnc⟩⟩; omega
        have huC : u ∈ CovR := hAC (mem_filter.mp hu).1
        have h1u := h1_cov u (mem_filter.mp hu).1 huC
        have hAeq : Act = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hu).1) (by rw [card_singleton]; omega)).symm
        rw [hAeq, sum_singleton, h1u]
    · -- No vertex of Act has deg_ER = 3 ⇒ Act ∩ CovR = ∅ and every z ∈ Act has deg_P z = 1!
      have hcov0 : (Act ∩ CovR).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz => h3 ⟨z, hcov_deg3 hz⟩)
      have h2_0 : (Act.filter fun z => (P.filter fun p => z ∈ p.1).card = 2).card = 0 :=
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz => h3 ⟨z, h2_deg3 hz⟩)
      split_ifs <;> omega


/- ### Subcase 4a: `|Triples M| = 13`, `|high M| = 4`, `∀ x, rd M A x ≤ 5` -/

set_option maxHeartbeats 1200000 in
/-- Step 1: Under `|T| = 13, |high M| = 4`, no `x ∈ H2` with `s_x = 0` has `rd M A x = 6`,
    and if `h1 = 1, ER = 0`, no `x ∈ H1` with `s_x = 0` has `rd M A x = 6`. -/
private lemma t13_hi4_no_rd6_sx0 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hxH : x ∈ high M) (hrx6 : rd M A x = 6)
    (hsx0 : ∑ t ∈ (Triples M).filter (x ∈ ·), ((t ∩ high M).card - 1) = 0)
    (hcase : td M x = 2 ∨ ((high M).filter (fun v => td M v = 1)).card = 1 ∧
      ((Pairs M).filter (fun e => e ⊆ (univ : B) \ high M)).card = 0) : False := by
  let H := high M
  let H1 := H.filter fun v => td M v = 1
  let R := (univ : B) \ H
  let ER := (Pairs M).filter fun e => e ⊆ R
  let tH := ∑ t ∈ Triples M, (t ∩ H).card.choose 2
  have hH4 : H.card = 4 := hhi4
  obtain ⟨hH1_pos, _, hmast⟩ := t1314_master_bound hC h8 hex8
  change 1 ≤ H1.card at hH1_pos
  change 3 * (Triples M).card + ER.card + tH ≤ (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card at hmast
  rw [h13, hH4] at hmast
  have h82 : (12 - 4 : ℕ).choose 2 = 28 := by decide
  rw [h82] at hmast
  have hH1_le2 : H1.card ≤ 2 := by omega
  have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi4]
  obtain ⟨_, hFx4, _, hinc⟩ := deg6_incidence_split hC h8 hc hpaired hA hm hcard hrx6
  let Y := nb (remaining M A) x; let YR := Y ∩ R; let YH := Y ∩ H
  let ZH := (H.erase x) \ YH; let Fx := (univ : Finset I) \ used c A x
  let TF := (Triples M).attach.filter fun T => c T ∈ Fx
  let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
  change 24 ≤ (∑ T ∈ TF, (T.1 ∩ YR).card) + (∑ T ∈ TF, (T.1 ∩ YH).card) +
      (∑ z ∈ ZH, (P.filter fun p => z ∈ p.1).card) +
      (∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card) at hinc
  change td M x = 2 ∨ H1.card = 1 ∧ ER.card = 0 at hcase
  have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
  have hY_sp : YR.card + YH.card = 6 := by
    have hd : Disjoint YR YH := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hu : YR ∪ YH = Y := by ext w; simp only [YR, YH, R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hd, hu, hY6]
  have hYH_sub : YH ⊆ H.erase x := fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, (mem_inter.mp hw).2⟩
  have hZH_c : ZH.card + YH.card = 3 := by
    have := card_sdiff_add_card_eq_card hYH_sub; rw [card_erase_of_mem hxH, hhi4] at this; exact this
  obtain ⟨hCov_sub, hCov_dj, hCov_c, _⟩ := cov_R_of_x hC (A := A) x hxH
  change (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R).card +
      ∑ t ∈ (Triples M).filter (x ∈ ·), ((t ∩ H).card - 1) = 2 * td M x at hCov_c
  change ∑ t ∈ (Triples M).filter (x ∈ ·), ((t ∩ H).card - 1) = 0 at hsx0
  have hYR_le : YR.card + 2 * td M x ≤ 8 := by
    have hu := card_le_card (union_subset (inter_subset_right : YR ⊆ R) hCov_sub)
    rw [card_union_of_disjoint (hCov_dj.symm.mono inter_subset_left Subset.rfl), hR8] at hu
    change YR.card + (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R).card ≤ 8 at hu; omega
  obtain ⟨hTF8, hTF2, hTF4⟩ := tf_yr_bound hC hc hpaired Fx hFx4 YR
  change TF.card ≤ 8 at hTF8
  change 2 * (∑ T ∈ TF, (T.1 ∩ YR).card) ≤ 3 * TF.card + YR.card.choose 2 at hTF2
  change ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 4 * YR.card at hTF4
  have hTF_YH : ∑ T ∈ TF, (T.1 ∩ YH).card ≤ ∑ y ∈ YH, td M y := by
    rw [sum_inter_incidences TF YH (fun T => T.1)]
    refine sum_le_sum fun y _ => ?_
    rw [← ti_card (M := M) y]
    exact card_le_card fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩
  have hdrop := x_absorbed_drop hC hA hxH
  change ac A x = (∑ z ∈ ZH, if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0) +
      (∑ z ∈ (R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R),
        if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0) at hdrop
  have hZH_bd : (∑ z ∈ ZH, (P.filter fun p => z ∈ p.1).card) +
      (∑ z ∈ ZH, if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0) ≤ ∑ z ∈ ZH, (4 - td M z) := by
    rw [← sum_add_distrib]; exact sum_le_sum (degP_ZH_bound hC h8 hA hm hrx6)
  have hfree_c : ((R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R)).card = 8 - YR.card - 2 * td M x := by
    have hsub1 : (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R) ⊆ R \ YR := fun w hw =>
      mem_sdiff.mpr ⟨hCov_sub hw, fun h => disjoint_left.mp hCov_dj hw (mem_inter.mp h).1⟩
    rw [card_sdiff_of_subset hsub1, card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8]
    change 8 - YR.card - (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R).card = 8 - YR.card - 2 * td M x; omega
  have hfree_xhit : (∑ z ∈ (R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R),
      if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0) ≤ 8 - YR.card - 2 * td M x := by
    calc _ ≤ ∑ _z ∈ (R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R), 1 :=
              sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = _ := by rw [sum_const, smul_eq_mul, mul_one, hfree_c]
  have hPR_bd := sum_degP_R_bound hC h8 hA hm hxH hrx6 (by omega)
  change (ER.card ≤ 1 → ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card = 0) ∧
      (ER.card = 2 → ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card ≤
        if 1 ≤ ((R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R)).card then 1 else 0) ∧
      (ER.card = 3 → ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card ≤
        if 3 ≤ ((R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R)).card then 3
        else if 1 ≤ ((R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R)).card then 2 else 1) at hPR_bd
  have hrac := rd_add_ac hA x
  -- Express ∑_{y ∈ YH} td M y and ∑_{z ∈ ZH} (4 - td M z) via H1 ∩ YH and H1 ∩ ZH!
  have hsum_YH_eq : ∑ y ∈ YH, td M y = 2 * YH.card - (YH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : YH ∩ H1 ⊆ YH) (f := fun y => td M y)
    have h1 : ∑ y ∈ YH ∩ H1, td M y = (YH ∩ H1).card := by
      calc _ = ∑ _y ∈ YH ∩ H1, 1 := sum_congr rfl fun y hy => (mem_filter.mp (mem_inter.mp hy).2).2
        _ = (YH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ y ∈ YH \ (YH ∩ H1), td M y = 2 * (YH.card - (YH ∩ H1).card) := by
      calc _ = ∑ _y ∈ YH \ (YH ∩ H1), 2 := sum_congr rfl fun y hy => by
                have hyH := (mem_inter.mp (mem_sdiff.mp hy).1).2
                rcases high_td_pd hC h8 hyH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_filter.mpr ⟨hyH, h1'⟩⟩) (mem_sdiff.mp hy).2
                · exact h2'
        _ = 2 * (YH \ (YH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (YH.card - (YH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : YH ∩ H1 ⊆ YH); omega
  have hsum_ZH_eq : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card + (ZH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : ZH ∩ H1 ⊆ ZH) (f := fun z => 4 - td M z)
    have h1 : ∑ z ∈ ZH ∩ H1, (4 - td M z) = 3 * (ZH ∩ H1).card := by
      calc _ = ∑ _z ∈ ZH ∩ H1, 3 := sum_congr rfl fun z hz => by have := (mem_filter.mp (mem_inter.mp hz).2).2; omega
        _ = 3 * (ZH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ z ∈ ZH \ (ZH ∩ H1), (4 - td M z) = 2 * (ZH.card - (ZH ∩ H1).card) := by
      calc _ = ∑ _z ∈ ZH \ (ZH ∩ H1), 2 := sum_congr rfl fun z hz => by
                have hzH := (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).2
                rcases high_td_pd hC h8 hzH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hz).1, mem_filter.mpr ⟨hzH, h1'⟩⟩) (mem_sdiff.mp hz).2
                · omega
        _ = 2 * (ZH \ (ZH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (ZH.card - (ZH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : ZH ∩ H1 ⊆ ZH); omega
  have hH1_sp : (YH ∩ H1).card + (ZH ∩ H1).card + (if td M x = 1 then 1 else 0) = H1.card := by
    have hdj : Disjoint (YH ∩ H1) (ZH ∩ H1) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hu : (YH ∩ H1) ∪ (ZH ∩ H1) = H1.erase x := by
      ext w; simp only [mem_union, mem_inter, mem_erase, ZH, YH, H1, mem_sdiff, mem_filter]
      constructor
      · rintro (⟨⟨hwY, hwH⟩, _, hw1⟩ | ⟨⟨⟨hwnx, hwH⟩, _⟩, _, hw1⟩)
        · exact ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwY)).1).symm, hwH, hw1⟩
        · exact ⟨hwnx, hwH, hw1⟩
      · rintro ⟨hwnx, hwH, hw1⟩
        by_cases hwY : w ∈ Y
        · exact Or.inl ⟨⟨hwY, hwH⟩, hwH, hw1⟩
        · exact Or.inr ⟨⟨⟨hwnx, hwH⟩, fun h => hwY h.1⟩, hwH, hw1⟩
    have hc' : (YH ∩ H1).card + (ZH ∩ H1).card = (H1.erase x).card := by rw [← card_union_of_disjoint hdj, hu]
    by_cases hx1 : td M x = 1
    · have hx1' : x ∈ H1 := mem_filter.mpr ⟨hxH, hx1⟩
      rw [if_pos hx1, hc', card_erase_of_mem hx1']; omega
    · have hxn1 : x ∉ H1 := fun h => hx1 (mem_filter.mp h).2
      rw [if_neg hx1, hc', erase_eq_of_notMem hxn1]; omega
  rcases hcase with htx2 | ⟨hH1_1, hER0⟩
  · -- x ∈ H2, sx = 0: YR.card ∈ {3, 4}, pd M x = 7, ac A x = 1!
    rw [if_neg (by omega : td M x ≠ 1)] at hH1_sp
    have hpx7 : pd M x = 7 := by rcases high_td_pd hC h8 hxH with ⟨h1, _⟩ | ⟨_, h7⟩ <;> omega
    have hYR_cases : YR.card = 3 ∨ YR.card = 4 := by omega
    have hPR_le : ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card ≤ if YR.card = 3 then 2 else 1 := by
      have hER_cases : ER.card ≤ 1 ∨ ER.card = 2 ∨ ER.card = 3 := by omega
      rcases hER_cases with h1 | h2 | h3
      · have := hPR_bd.1 h1; split_ifs <;> omega
      · have := hPR_bd.2.1 h2; rw [hfree_c] at this; split_ifs at this ⊢ <;> omega
      · have := hPR_bd.2.2 h3; rw [hfree_c] at this; split_ifs at this ⊢ <;> omega
    rcases hYR_cases with h3 | h4
    · rw [h3] at hTF4 hPR_le; simp only [ite_true] at hPR_le; omega
    · rw [h4] at hTF2 hPR_le hfree_xhit; norm_num [Nat.choose] at hTF2; simp only [show (4 : ℕ) ≠ 3 by decide, ite_false] at hPR_le
      have hH1_cases : H1.card = 1 ∨ H1.card = 2 := by omega
      rcases hH1_cases with h1 | h2
      · omega
      · have hER1 : ER.card ≤ 1 := by omega
        have hPR0 := hPR_bd.1 hER1
        have hZH1_le : (ZH ∩ H1).card ≤ ZH.card := card_le_card inter_subset_left
        omega
  · -- h1 = 1, ER = 0, sx = 0: x ∈ H1 (td M x = 1, pd M x = 8, ac A x = 2)!
    have hPR0 := hPR_bd.1 (by omega)
    rcases high_td_pd hC h8 hxH with ⟨htx1, hpx8⟩ | ⟨htx2, hpx7⟩
    · rw [if_pos htx1] at hH1_sp
      have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 ∨ YR.card = 6 := by omega
      rcases hYR_cases with h3 | h4 | h5 | h6
      · rw [h3] at hTF4; omega
      · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; omega
      · rw [h5] at hTF2; norm_num [Nat.choose] at hTF2; omega
      · rw [h6] at hTF2; norm_num [Nat.choose] at hTF2; omega
    · rw [if_neg (by omega : td M x ≠ 1)] at hH1_sp
      have hYR_cases : YR.card = 3 ∨ YR.card = 4 := by omega
      rcases hYR_cases with h3 | h4
      · rw [h3] at hTF4; omega
      · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; omega

set_option maxHeartbeats 1200000 in
/-- Helper for `yr = 5, ER = 0, x ∈ H2` tight survivors (Cases B & C: `|TF| = 8` covers all 10 pairs of `YR`). -/
private lemma t13_hi4_yr5_er0_contra {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    {x : V} (hxH : x ∈ high M) (htx2 : td M x = 2) (hpx7 : pd M x = 7) (hrx6 : rd M A x = 6)
    (hYR5 : (nb (remaining M A) x ∩ ((univ : B) \ high M)).card = 5)
    (hTF_sum17 : ∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ (univ : Finset I) \ used c A x),
        (T.1 ∩ (nb (remaining M A) x ∩ ((univ : B) \ high M))).card = 17)
    (hsum_YH_tf : ∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ (univ : Finset I) \ used c A x),
        (T.1 ∩ (nb (remaining M A) x ∩ high M)).card = 2)
    (hH_inc_ge6 : (∑ t ∈ (Triples M).filter (x ∈ ·), (t ∩ high M).card) + 2 ≥ ∑ v ∈ high M, td M v - 1)
    (htx_cover_R3 : ((((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ ((univ : B) \ high M)).card = 3 ∧
      ∃ ta tb : B, (Triples M).filter (x ∈ ·) = {ta, tb} ∧ ta ≠ tb ∧
        (ta ∩ (((univ : B) \ high M) \ (nb (remaining M A) x ∩ ((univ : B) \ high M)))).card = 1 ∧
        (tb ∩ (((univ : B) \ high M) \ (nb (remaining M A) x ∩ ((univ : B) \ high M)))).card = 2) ∨
      ((((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ ((univ : B) \ high M)).card = 2 ∧
      ∃ ta tb : B, (Triples M).filter (x ∈ ·) = {ta, tb} ∧ ta ≠ tb ∧
        (ta ∩ (((univ : B) \ high M) \ (nb (remaining M A) x ∩ ((univ : B) \ high M)))).card = 0 ∧
        (tb ∩ (((univ : B) \ high M) \ (nb (remaining M A) x ∩ ((univ : B) \ high M)))).card = 2 ∧
        ∃ u0 ∈ (((univ : B) \ high M) \ (nb (remaining M A) x ∩ ((univ : B) \ high M))) \
          (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ ((univ : B) \ high M)),
          ∃ ix, (({x, u0} : B), ix) ∈ A)) : False := by
  let H := high M
  let R := (univ : B) \ H
  let Y := nb (remaining M A) x
  let YR := Y ∩ R
  let YH := Y ∩ H
  let R3 := R \ YR
  let Fx := (univ : Finset I) \ used c A x
  let TF := (Triples M).attach.filter fun T => c T ∈ Fx
  let Tx := (Triples M).filter (x ∈ ·)
  let O3 := ((Triples M).attach.filter fun T => c T ∈ used c A x).filter fun T => x ∉ T.1
  have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi4]
  have hR3_c : R3.card = 3 := by dsimp [R3]; rw [card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8, hYR5]
  have hux3 : (used c A x).card = 3 := by
    have := rd_add_ac hA x; rw [used_card hc hA x]; omega
  have hFx4 : Fx.card = 4 := by dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
  change ∑ T ∈ TF, (T.1 ∩ YR).card = 17 at hTF_sum17
  change ∑ T ∈ TF, (T.1 ∩ YH).card = 2 at hsum_YH_tf
  change YR.card = 5 at hYR5
  change (∑ t ∈ Tx, (t ∩ H).card) + 2 ≥ ∑ v ∈ H, td M v - 1 at hH_inc_ge6
  obtain ⟨hTF8, hTF2, _⟩ := tf_yr_bound hC hc hpaired Fx hFx4 YR
  change TF.card ≤ 8 at hTF8
  change 2 * (∑ T ∈ TF, (T.1 ∩ YR).card) ≤ 3 * TF.card + YR.card.choose 2 at hTF2
  have h52 : (5 : ℕ).choose 2 = 10 := by decide
  -- Exact equality 34 ≤ 3 * TF.card + 10 forces TF.card = 8 and ALL 10 pairs of YR covered by TF!
  have hTF_eq8 : TF.card = 8 := by rw [hTF_sum17, hYR5, h52] at hTF2; omega
  have hdj_TF : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ YR).powersetCard 2 := by
    intro T1 _ T2 _ hne; rw [Function.onFun, disjoint_left]; intro e h1 h2
    have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter ((mem_powersetCard.mp h1).1.trans inter_subset_left) ((mem_powersetCard.mp h2).1.trans inter_subset_left)
    have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => hne (Subtype.ext h)))
    have := (mem_powersetCard.mp h1).2; omega
  have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ YR).card ≤ 3 + ((T.1 ∩ YR).powersetCard 2).card := by
    rw [card_powersetCard]
    have h3 : (T.1 ∩ YR).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
    interval_cases (T.1 ∩ YR).card <;> decide
  have hcov_ge10 : 10 ≤ ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card := by
    have hsum : 2 * ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card := by
      rw [mul_sum]
      calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ YR).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
        _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    omega
  have hTF_cov_eq : TF.biUnion (fun T => (T.1 ∩ YR).powersetCard 2) = YR.powersetCard 2 :=
    eq_of_subset_of_card_le
      (biUnion_subset.mpr fun _ _ e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
      (by rw [card_biUnion hdj_TF, card_powersetCard, hYR5, h52]; exact hcov_ge10)
  -- Therefore NO triple T ∉ TF can have (T.1 ∩ YR).card ≥ 2!
  have hO3_YR1 : ∀ T ∈ O3, (T.1 ∩ YR).card ≤ 1 := fun T hT => by
    by_contra! hge2
    obtain ⟨e, he⟩ := exists_subset_card_eq hge2
    have he_mem : e ∈ YR.powersetCard 2 := mem_powersetCard.mpr ⟨he.1.trans inter_subset_right, he.2⟩
    rw [← hTF_cov_eq] at he_mem
    obtain ⟨T', hT'F, heT'⟩ := mem_biUnion.mp he_mem
    have hne : T.1 ≠ T'.1 := fun h => by
      have h1 : c T ∈ used c A x := (mem_filter.mp (mem_filter.mp hT).1).2
      have h2 : c T' ∉ used c A x := (mem_sdiff.mp (mem_filter.mp hT'F).2).2
      exact h2 (by rw [← Subtype.ext h]; exact h1)
    have hsub : e ⊆ T.1 ∩ T'.1 := subset_inter (he.1.trans inter_subset_left) ((mem_powersetCard.mp heT').1.trans inter_subset_left)
    have hc' := (card_le_card hsub).trans (hlin_triples hC T.1 T.2 T'.1 T'.2 hne)
    omega
  -- Card of O3 is 3 (13 - 8 - 2 = 3)!
  have hTx_sub_used : (Triples M).attach.filter (fun T => x ∈ T.1) ⊆
      (Triples M).attach.filter (fun T => c T ∈ used c A x) := fun T hT =>
    mem_filter.mpr ⟨mem_attach _ _, mem_union_left _ (mem_tc.mpr ⟨T, (mem_filter.mp hT).2, rfl⟩)⟩
  have hO3_c : O3.card = 3 := by
    have hsp1 := card_filter_add_card_filter_not (s := (Triples M).attach) (p := fun T => c T ∈ used c A x)
    have hTF_eq : (Triples M).attach.filter (fun T => c T ∉ used c A x) = TF := by
      ext T; simp [TF, Fx]
    rw [hTF_eq, hTF_eq8, card_attach, h13] at hsp1
    have hsp2 := card_filter_add_card_filter_not
      (s := (Triples M).attach.filter fun T => c T ∈ used c A x) (p := fun T => x ∈ T.1)
    have hTx_eq : ((Triples M).attach.filter (fun T => c T ∈ used c A x)).filter (fun T => x ∈ T.1) =
        (Triples M).attach.filter (fun T => x ∈ T.1) := by
      ext T; simp only [mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨mem_filter.mp (hTx_sub_used (mem_filter.mpr h)), h.2⟩⟩
    rw [hTx_eq] at hsp2
    have hTx_card : ((Triples M).attach.filter fun T => x ∈ T.1).card = 2 := by
      change (ti (M := M) x).card = 2; rw [ti_card]; exact htx2
    rw [hTx_card] at hsp2
    change 2 + O3.card = ((Triples M).attach.filter fun T => c T ∈ used c A x).card at hsp2
    omega
  -- At most 1 triple of O3 meets H (so ≥ 2 triples of O3 are disjoint from H, hence have |T ∩ R3| ≥ 2)!
  have hO3_sumH : ∑ T ∈ O3, (T.1 ∩ H).card ≤ 1 := by
    have htot_H : ∑ T ∈ (Triples M).attach, (T.1 ∩ H).card = ∑ v ∈ H, td M v := by
      rw [sum_inter_incidences (Triples M).attach H (fun T => T.1)]
      exact sum_congr rfl fun v _ => ti_card (M := M) v
    have hdisj1 : Disjoint TF ((Triples M).attach.filter fun T => c T ∈ used c A x) :=
      disjoint_left.mpr fun T h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
    have hdisj2 : Disjoint ((Triples M).attach.filter fun T => x ∈ T.1) O3 :=
      disjoint_left.mpr fun T h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu_all : TF ∪ (((Triples M).attach.filter fun T => x ∈ T.1) ∪ O3) = (Triples M).attach := by
      ext T; simp only [mem_union, mem_filter, mem_attach, true_and, TF, Fx, O3, mem_sdiff, mem_univ]
      by_cases h1 : c T ∈ used c A x
      · by_cases h2 : x ∈ T.1 <;> simp [h1, h2]
      · simp [h1]
    have hsp_sum : (∑ T ∈ TF, (T.1 ∩ H).card) + (∑ T ∈ (Triples M).attach.filter (fun T => x ∈ T.1), (T.1 ∩ H).card) +
        (∑ T ∈ O3, (T.1 ∩ H).card) = ∑ v ∈ H, td M v := by
      calc (∑ T ∈ TF, (T.1 ∩ H).card) + (∑ T ∈ (Triples M).attach.filter (fun T => x ∈ T.1), (T.1 ∩ H).card) +
            (∑ T ∈ O3, (T.1 ∩ H).card)
          = ∑ T ∈ TF ∪ (((Triples M).attach.filter fun T => x ∈ T.1) ∪ O3), (T.1 ∩ H).card := by
              rw [sum_union (disjoint_union_right.mpr ⟨hdisj1.mono_right hTx_sub_used, hdisj1.mono_right (filter_subset _ _)⟩),
                  sum_union hdisj2, add_assoc]
        _ = ∑ T ∈ (Triples M).attach, (T.1 ∩ H).card := by rw [hu_all]
        _ = ∑ v ∈ H, td M v := htot_H
    have hTF_H_ge2 : 2 ≤ ∑ T ∈ TF, (T.1 ∩ H).card := by
      rw [← hsum_YH_tf]; exact sum_le_sum fun T _ => card_le_card (inter_subset_inter_left (inter_subset_right : YH ⊆ H))
    have hTx_eq_sum : ∑ T ∈ (Triples M).attach.filter (fun T => x ∈ T.1), (T.1 ∩ H).card =
        ∑ t ∈ Tx, (t ∩ H).card :=
      sum_bij (fun T _ => T.1) (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, (mem_filter.mp ht).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ht).2⟩, rfl⟩)
        (fun _ _ => rfl)
    omega
  let O3_R := O3.filter fun T => (T.1 ∩ H).card = 0
  have hO3R_ge2 : 2 ≤ O3_R.card := by
    have hgt0 : (O3.filter fun T => 1 ≤ (T.1 ∩ H).card).card ≤ 1 := by
      calc _ = ∑ _T ∈ O3.filter (fun T => 1 ≤ (T.1 ∩ H).card), 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ T ∈ O3.filter (fun T => 1 ≤ (T.1 ∩ H).card), (T.1 ∩ H).card := sum_le_sum fun T hT => (mem_filter.mp hT).2
        _ ≤ ∑ T ∈ O3, (T.1 ∩ H).card := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ 1 := hO3_sumH
    have hsp := card_filter_add_card_filter_not (s := O3) (p := fun T => (T.1 ∩ H).card = 0)
    have hneg : O3.filter (fun T => ¬ (T.1 ∩ H).card = 0) = O3.filter (fun T => 1 ≤ (T.1 ∩ H).card) := by
      ext T; simp only [mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at hsp; change O3_R.card + (O3.filter fun T => 1 ≤ (T.1 ∩ H).card).card = O3.card at hsp; omega
  obtain ⟨R1, hR1, R2, hR2, hR12⟩ := one_lt_card.mp (by omega : 1 < O3_R.card)
  -- Every T ∈ O3_R has |T ∩ R3| ≥ 2!
  have hR3_ge2 (T : ↑(Triples M)) (hT : T ∈ O3_R) : 2 ≤ (T.1 ∩ R3).card := by
    have hT0 : (T.1 ∩ H).card = 0 := (mem_filter.mp hT).2
    have hTR : T.1 ⊆ R := fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun hwH => by
      have := card_pos.mpr ⟨w, mem_inter.mpr ⟨hw, hwH⟩⟩; omega⟩
    have hsp := card_sdiff_add_card_inter T.1 YR
    have heq : T.1 \ YR = T.1 ∩ R3 := by ext w; simp only [mem_sdiff, mem_inter, R3]; exact ⟨fun ⟨hw, hny⟩ => ⟨hw, hTR hw, hny⟩, fun ⟨hw, _, hny⟩ => ⟨hw, hny⟩⟩
    rw [heq, h3_triples hC T.1 T.2] at hsp
    have h1 := hO3_YR1 T (mem_filter.mp hT).1; omega
  -- Helper: R1, R2, tb cannot share a 2-subset of R3 (by linearity), and R3 has only 3 pairs!
  rcases htx_cover_R3 with ⟨_, ta, tb, hTx_eq, htab, hta1, htb2⟩ | ⟨_, ta, tb, hTx_eq, htab, hta0, htb2, u0, hu0, ix, hixA⟩
  · -- Case B: ta hits R3 in 1 vertex (a), tb hits R3 in 2 vertices ({b, c})!
    change (ta ∩ R3).card = 1 at hta1
    change (tb ∩ R3).card = 2 at htb2
    have htaM : ta ∈ Triples M := (mem_filter.mp (show ta ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_self ta {tb})).1
    have htbM : tb ∈ Triples M := (mem_filter.mp (show tb ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb))).1
    have hta_x : x ∈ ta := (mem_filter.mp (show ta ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_self ta {tb})).2
    have htb_x : x ∈ tb := (mem_filter.mp (show tb ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb))).2
    let Ta : ↑(Triples M) := ⟨ta, htaM⟩; let Tb : ↑(Triples M) := ⟨tb, htbM⟩
    -- Notice: {Ta, Tb, R1, R2} are 4 distinct triples, ALL with color in used c A x (size 3), and PAIRWISE INTERSECTING!
    have hR1_sub_R3 := hR3_ge2 R1 hR1; have hR2_sub_R3 := hR3_ge2 R2 hR2
    have hR_hit (T : ↑(Triples M)) (hT2 : 2 ≤ (T.1 ∩ R3).card) (U : B) (hU : U ⊆ R3) (hU2 : 2 ≤ U.card) :
        (T.1 ∩ U).Nonempty := by
      by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
      have hd : Disjoint (T.1 ∩ R3) U := disjoint_left.mpr fun w h1 h2 => by
        have : w ∈ T.1 ∩ U := mem_inter.mpr ⟨(mem_inter.mp h1).1, h2⟩; rw [hne] at this; exact notMem_empty w this
      have hc' := card_le_card (union_subset (inter_subset_right : T.1 ∩ R3 ⊆ R3) hU)
      rw [card_union_of_disjoint hd, hR3_c] at hc'; omega
    have hR1_ne_Ta : R1 ≠ Ta := fun h => (mem_filter.mp (mem_filter.mp hR1).1).2 (h ▸ hta_x)
    have hR1_ne_Tb : R1 ≠ Tb := fun h => (mem_filter.mp (mem_filter.mp hR1).1).2 (h ▸ htb_x)
    have hR2_ne_Ta : R2 ≠ Ta := fun h => (mem_filter.mp (mem_filter.mp hR2).1).2 (h ▸ hta_x)
    have hR2_ne_Tb : R2 ≠ Tb := fun h => (mem_filter.mp (mem_filter.mp hR2).1).2 (h ▸ htb_x)
    -- R1 and R2 cannot contain tb ∩ R3 (size 2) by linearity! So BOTH hit R3 \ (tb ∩ R3) = ta ∩ R3!
    have hta_dj_tb : Disjoint (ta ∩ R3) (tb ∩ R3) := disjoint_left.mpr fun w h1 h2 => by
      have hxw : x ≠ w := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h1).2).1).2 (h ▸ hxH)
      have hsub : ({x, w} : B) ⊆ ta ∩ tb := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact mem_inter.mpr ⟨hta_x, htb_x⟩; exact mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩]
      have hc' := (card_le_card hsub).trans (hlin_triples hC ta htaM tb htbM htab)
      rw [card_pair hxw] at hc'; omega
    have hu_R3 : (ta ∩ R3) ∪ (tb ∩ R3) = R3 := eq_of_subset_of_card_le
      (union_subset inter_subset_right inter_subset_right)
      (by rw [card_union_of_disjoint hta_dj_tb, hta1, htb2, hR3_c])
    have hhit_ta (T : ↑(Triples M)) (hT : T ∈ O3_R) (hTne : T ≠ Tb) : (T.1 ∩ ta).Nonempty := by
      have hT2 := hR3_ge2 T hT
      by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
      have hsub_tb : T.1 ∩ R3 ⊆ tb ∩ R3 := fun w hw => by
        have hwU : w ∈ (ta ∩ R3) ∪ (tb ∩ R3) := hu_R3.symm ▸ (mem_inter.mp hw).2
        exact (mem_union.mp hwU).resolve_left fun h => by
          have : w ∈ T.1 ∩ ta := mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp h).1⟩; rw [hne] at this; exact notMem_empty w this
      have hc' := (card_le_card (subset_inter (inter_subset_left : T.1 ∩ R3 ⊆ T.1) (hsub_tb.trans inter_subset_left))).trans
        (hlin_triples hC T.1 T.2 tb htbM (fun h => hTne (Subtype.ext h)))
      omega
    have h4_col : ({Ta, Tb, R1, R2} : Finset ↑(Triples M)).image c ⊆ used c A x := by
      intro i hi; obtain ⟨T, hT, rfl⟩ := mem_image.mp hi
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_tc.mpr ⟨Ta, hta_x, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Tb, htb_x, rfl⟩)
      · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hR1).1).1).2
      · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hR2).1).1).2
    have hinj : Set.InjOn c ↑({Ta, Tb, R1, R2} : Finset ↑(Triples M)) := by
      intro T1 h1 T2 h2 heq
      by_contra hne
      simp only [mem_coe, mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> (rw [h1, h2] at hne heq)
      · exact hne rfl
      · exact hc Ta Tb hne ⟨x, mem_inter.mpr ⟨hta_x, htb_x⟩⟩ heq
      · exact hc Ta R1 hne (by rw [inter_comm]; exact hhit_ta R1 hR1 hR1_ne_Tb) heq
      · exact hc Ta R2 hne (by rw [inter_comm]; exact hhit_ta R2 hR2 hR2_ne_Tb) heq
      · exact hc Tb Ta hne ⟨x, mem_inter.mpr ⟨htb_x, hta_x⟩⟩ heq
      · exact hne rfl
      · exact hc Tb R1 hne (by
          obtain ⟨w, hw⟩ := hR_hit R1 hR1_sub_R3 (tb ∩ R3) inter_subset_right (by omega)
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩⟩) heq
      · exact hc Tb R2 hne (by
          obtain ⟨w, hw⟩ := hR_hit R2 hR2_sub_R3 (tb ∩ R3) inter_subset_right (by omega)
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩⟩) heq
      · exact hc R1 Ta hne (hhit_ta R1 hR1 hR1_ne_Tb) heq
      · exact hc R1 Tb hne (by
          obtain ⟨w, hw⟩ := hR_hit R1 hR1_sub_R3 (tb ∩ R3) inter_subset_right (by omega)
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩) heq
      · exact hne rfl
      · exact hc R1 R2 hne (by
          obtain ⟨w, hw⟩ := hR_hit R1 hR1_sub_R3 (R2.1 ∩ R3) inter_subset_right hR2_sub_R3
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩) heq
      · exact hc R2 Ta hne (hhit_ta R2 hR2 hR2_ne_Tb) heq
      · exact hc R2 Tb hne (by
          obtain ⟨w, hw⟩ := hR_hit R2 hR2_sub_R3 (tb ∩ R3) inter_subset_right (by omega)
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩) heq
      · exact hc R2 R1 hne (by
          obtain ⟨w, hw⟩ := hR_hit R2 hR2_sub_R3 (R1.1 ∩ R3) inter_subset_right hR1_sub_R3
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩) heq
      · exact hne rfl
    have hTa_ne_Tb : Ta ≠ Tb := fun h => htab (congrArg Subtype.val h)
    have hc4 := card_le_card h4_col
    rw [card_image_of_injOn hinj, hux3,
        card_insert_of_notMem (by simp [hTa_ne_Tb, hR1_ne_Ta.symm, hR2_ne_Ta.symm]),
        card_insert_of_notMem (by simp [hR1_ne_Tb.symm, hR2_ne_Tb.symm]), card_pair hR12] at hc4
    omega
  · -- Case C: tb covers 2 vertices of R3, u0 is the 3rd vertex of R3 with ({x, u0}, ix) ∈ A!
    change (tb ∩ R3).card = 2 at htb2
    have htaM : ta ∈ Triples M := (mem_filter.mp (show ta ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_self ta {tb})).1
    have htbM : tb ∈ Triples M := (mem_filter.mp (show tb ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb))).1
    have hta_x : x ∈ ta := (mem_filter.mp (show ta ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_self ta {tb})).2
    have htb_x : x ∈ tb := (mem_filter.mp (show tb ∈ (Triples M).filter (x ∈ ·) from hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb))).2
    let Ta : ↑(Triples M) := ⟨ta, htaM⟩; let Tb : ↑(Triples M) := ⟨tb, htbM⟩
    have hu0_R3 : u0 ∈ R3 := (mem_sdiff.mp hu0).1
    have hu0_ntb : u0 ∉ tb ∩ R3 := fun h => (mem_sdiff.mp hu0).2 (mem_biUnion.mpr ⟨tb, hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb), mem_inter.mpr ⟨(mem_inter.mp h).1, (mem_sdiff.mp hu0_R3).1⟩⟩)
    have hR3_eq : insert u0 (tb ∩ R3) = R3 := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hu0_R3, inter_subset_right⟩)
      (by rw [card_insert_of_notMem hu0_ntb, htb2, hR3_c])
    have hR1_sub_R3 := hR3_ge2 R1 hR1; have hR2_sub_R3 := hR3_ge2 R2 hR2
    have hR1_ne_Tb : R1 ≠ Tb := fun h => (mem_filter.mp (mem_filter.mp hR1).1).2 (h ▸ htb_x)
    have hR2_ne_Tb : R2 ≠ Tb := fun h => (mem_filter.mp (mem_filter.mp hR2).1).2 (h ▸ htb_x)
    -- Both R1 and R2 contain u0 (else T ∩ R3 ⊆ tb ∩ R3 contradicts linearity with tb) and hit tb ∩ R3!
    have hhit_u0_tb (T : ↑(Triples M)) (hT : T ∈ O3_R) (hTne : T ≠ Tb) : u0 ∈ T.1 ∧ (T.1 ∩ tb).Nonempty := by
      have hT2 := hR3_ge2 T hT
      have hu0T : u0 ∈ T.1 := by
        by_contra hnu0
        have hsub : T.1 ∩ R3 ⊆ tb ∩ R3 := fun w hw => by
          have hw' : w ∈ insert u0 (tb ∩ R3) := hR3_eq.symm ▸ (mem_inter.mp hw).2
          exact (mem_insert.mp hw').resolve_left fun h => hnu0 (h ▸ (mem_inter.mp hw).1)
        have hc' := (card_le_card (subset_inter (inter_subset_left : T.1 ∩ R3 ⊆ T.1) (hsub.trans inter_subset_left))).trans
          (hlin_triples hC T.1 T.2 tb htbM (fun h => hTne (Subtype.ext h)))
        omega
      have htbT : (T.1 ∩ tb).Nonempty := by
        by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
        have hsub : T.1 ∩ R3 ⊆ {u0} := fun w hw => by
          have hw' : w ∈ insert u0 (tb ∩ R3) := hR3_eq.symm ▸ (mem_inter.mp hw).2
          rcases mem_insert.mp hw' with rfl | htbw
          · simp
          · exfalso; have : w ∈ T.1 ∩ tb := mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp htbw).1⟩; rw [hne] at this; exact notMem_empty w this
        have hc' := (card_le_card hsub).trans (le_of_eq (card_singleton u0)); omega
      exact ⟨hu0T, htbT⟩
    obtain ⟨hu0_R1, hR1_tb⟩ := hhit_u0_tb R1 hR1 hR1_ne_Tb
    obtain ⟨hu0_R2, hR2_tb⟩ := hhit_u0_tb R2 hR2 hR2_ne_Tb
    -- used c A x = {c Ta, c Tb, ix}!
    have hcta_tb : c Ta ≠ c Tb := hc Ta Tb (fun h => htab (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hta_x, htb_x⟩⟩
    have hcta_ix : c Ta ≠ ix := fun h => disjoint_left.mp ((hA.1 _ hixA).2 Ta h) hta_x (by simp)
    have hctb_ix : c Tb ≠ ix := fun h => disjoint_left.mp ((hA.1 _ hixA).2 Tb h) htb_x (by simp)
    have hux_eq : ({c Ta, c Tb, ix} : Finset I) = used c A x := eq_of_subset_of_card_le
      (by simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨mem_union_left _ (mem_tc.mpr ⟨Ta, hta_x, rfl⟩),
                 mem_union_left _ (mem_tc.mpr ⟨Tb, htb_x, rfl⟩),
                 mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩)⟩)
      (by rw [card_insert_of_notMem (by simp [hcta_tb, hcta_ix]), card_pair hctb_ix, hux3])
    have hc_eq_Ta (T : ↑(Triples M)) (hT : T ∈ O3_R) (hTne : T ≠ Tb) (hu0T : u0 ∈ T.1) (hTtb : (T.1 ∩ tb).Nonempty) :
        c T = c Ta := by
      have hm_u : c T ∈ ({c Ta, c Tb, ix} : Finset I) := hux_eq.symm ▸ (mem_filter.mp (mem_filter.mp (mem_filter.mp hT).1).1).2
      simp only [mem_insert, mem_singleton] at hm_u
      rcases hm_u with h | h | h
      · exact h
      · exact absurd h (hc T Tb hTne hTtb)
      · exact absurd (mem_insert_of_mem (mem_singleton_self u0)) (disjoint_left.mp ((hA.1 _ hixA).2 T h) hu0T)
    have hcR1 := hc_eq_Ta R1 hR1 hR1_ne_Tb hu0_R1 hR1_tb
    have hcR2 := hc_eq_Ta R2 hR2 hR2_ne_Tb hu0_R2 hR2_tb
    exact hc R1 R2 hR12 ⟨u0, mem_inter.mpr ⟨hu0_R1, hu0_R2⟩⟩ (hcR1.trans hcR2.symm)

set_option maxHeartbeats 1600000 in
private lemma cert_13_hi4_deg5_H1 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hrx6 : rd M A x = 6) (htx1 : td M x = 1) (hpx8 : pd M x = 8) : False := by
  let H := high M
  let H1 := H.filter fun v => td M v = 1
  let R := (univ : B) \ H
  let ER := (Pairs M).filter fun e => e ⊆ R
  let tH := ∑ t ∈ Triples M, (t ∩ H).card.choose 2
  obtain ⟨hH1_pos, hsum_H, hmast⟩ := t1314_master_bound hC h8 hex8
  change 1 ≤ H1.card at hH1_pos
  change ∑ v ∈ H, td M v = 2 * H.card - H1.card at hsum_H
  change 3 * (Triples M).card + ER.card + tH ≤ (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card at hmast
  have hH4 : H.card = 4 := hhi4
  rw [h13, hH4] at hmast
  have h82 : (12 - 4 : ℕ).choose 2 = 28 := by decide
  rw [h82] at hmast
  have hH1_le2 : H1.card ≤ 2 := by omega
  have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi4]
  obtain ⟨hxH, hFx4, hP_prop, hinc⟩ := deg6_incidence_split hC h8 hc hpaired hA hm hcard hrx6
  let Y := nb (remaining M A) x; let YR := Y ∩ R; let YH := Y ∩ H
  let ZH := (H.erase x) \ YH; let Fx := (univ : Finset I) \ used c A x
  let TF := (Triples M).attach.filter fun T => c T ∈ Fx
  let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
  let Tx := (Triples M).filter (x ∈ ·)
  let CovR := Tx.biUnion fun t => t ∩ R
  let freeR := (R \ YR) \ CovR
  let sx := ∑ t ∈ Tx, ((t ∩ H).card - 1)
  let tHx := ∑ t ∈ Tx, (t ∩ H).card.choose 2
  let tHnx := ∑ t ∈ (Triples M) \ Tx, (t ∩ H).card.choose 2
  let xhit (z : V) : ℕ := if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0
  let pz (z : V) : ℕ := (P.filter fun p => z ∈ p.1).card
  change 24 ≤ (∑ T ∈ TF, (T.1 ∩ YR).card) + (∑ T ∈ TF, (T.1 ∩ YH).card) +
      (∑ z ∈ ZH, pz z) + (∑ z ∈ R \ YR, pz z) at hinc
  have htH_sp : tHnx + tHx = tH := sum_sdiff (filter_subset _ _)
  have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
  have hY_sp : YR.card + YH.card = 6 := by
    have hd : Disjoint YR YH := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hu : YR ∪ YH = Y := by ext w; simp only [YR, YH, R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hd, hu, hY6]
  have hYH_sub : YH ⊆ H.erase x := fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, (mem_inter.mp hw).2⟩
  have hZH_c : ZH.card + YH.card = 3 := by
    have := card_sdiff_add_card_eq_card hYH_sub; rw [card_erase_of_mem hxH, hhi4] at this; exact this
  obtain ⟨hCov_sub, hCov_dj, hCov_c, htHx_ge_sx⟩ := cov_R_of_x hC (A := A) x hxH
  change CovR.card + sx = 2 * td M x at hCov_c
  change sx ≤ tHx at htHx_ge_sx
  have hYR_le : YR.card + CovR.card ≤ 8 := by
    have hu := card_le_card (union_subset (inter_subset_right : YR ⊆ R) hCov_sub)
    rw [card_union_of_disjoint (hCov_dj.symm.mono inter_subset_left Subset.rfl), hR8] at hu
    change YR.card + CovR.card ≤ 8 at hu; omega
  have hfree_c : freeR.card = 8 - YR.card - CovR.card := by
    have hsub1 : CovR ⊆ R \ YR := fun w hw => mem_sdiff.mpr ⟨hCov_sub hw, fun h => disjoint_left.mp hCov_dj hw (mem_inter.mp h).1⟩
    rw [card_sdiff_of_subset hsub1, card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8]
  obtain ⟨hTF8, hTF2, hTF4⟩ := tf_yr_bound hC hc hpaired Fx hFx4 YR
  change TF.card ≤ 8 at hTF8
  change 2 * (∑ T ∈ TF, (T.1 ∩ YR).card) ≤ 3 * TF.card + YR.card.choose 2 at hTF2
  change ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 4 * YR.card at hTF4
  have hTF_YH : ∑ T ∈ TF, (T.1 ∩ YH).card ≤ ∑ y ∈ YH, td M y := by
    rw [sum_inter_incidences TF YH (fun T => T.1)]
    refine sum_le_sum fun y _ => ?_
    rw [← ti_card (M := M) y]
    exact card_le_card fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩
  have hdrop := x_absorbed_drop hC hA hxH
  change ac A x = (∑ z ∈ ZH, xhit z) + (∑ z ∈ freeR, xhit z) at hdrop
  have hfree_xhit : ∑ z ∈ freeR, xhit z ≤ freeR.card := by
    calc _ ≤ ∑ _z ∈ freeR, 1 := sum_le_sum fun _ _ => by dsimp [xhit]; split_ifs <;> omega
      _ = freeR.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hZH_pt := degP_ZH_bound hC h8 hA hm hrx6
  change ∀ z ∈ ZH, pz z + xhit z ≤ 4 - td M z at hZH_pt
  have hZH_bd : (∑ z ∈ ZH, pz z) + (∑ z ∈ ZH, xhit z) ≤ ∑ z ∈ ZH, (4 - td M z) := by
    rw [← sum_add_distrib]; exact sum_le_sum hZH_pt
  -- Exact pz + xhit + room ≤ ac A z = pd M z - rd M A z for each z ∈ ZH with pz z ≥ 1!
  have hPR_bd := sum_degP_R_bound hC h8 hA hm hxH hrx6 (by omega)
  change (ER.card ≤ 1 → ∑ z ∈ R \ YR, pz z = 0) ∧
      (ER.card = 2 → ∑ z ∈ R \ YR, pz z ≤ if 1 ≤ freeR.card then 1 else 0) ∧
      (ER.card = 3 → ∑ z ∈ R \ YR, pz z ≤ if 3 ≤ freeR.card then 3 else if 1 ≤ freeR.card then 2 else 1) at hPR_bd
  have hrac := rd_add_ac hA x
  -- Express ∑_{y ∈ YH} td M y and ∑_{z ∈ ZH} (4 - td M z) via H1!
  have hsum_YH_eq : ∑ y ∈ YH, td M y = 2 * YH.card - (YH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : YH ∩ H1 ⊆ YH) (f := fun y => td M y)
    have h1 : ∑ y ∈ YH ∩ H1, td M y = (YH ∩ H1).card := by
      calc _ = ∑ _y ∈ YH ∩ H1, 1 := sum_congr rfl fun y hy => (mem_filter.mp (mem_inter.mp hy).2).2
        _ = (YH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ y ∈ YH \ (YH ∩ H1), td M y = 2 * (YH.card - (YH ∩ H1).card) := by
      calc _ = ∑ _y ∈ YH \ (YH ∩ H1), 2 := sum_congr rfl fun y hy => by
                have hyH := (mem_inter.mp (mem_sdiff.mp hy).1).2
                rcases high_td_pd hC h8 hyH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_filter.mpr ⟨hyH, h1'⟩⟩) (mem_sdiff.mp hy).2
                · exact h2'
        _ = 2 * (YH \ (YH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (YH.card - (YH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : YH ∩ H1 ⊆ YH); omega
  have hsum_ZH_eq : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card + (ZH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : ZH ∩ H1 ⊆ ZH) (f := fun z => 4 - td M z)
    have h1 : ∑ z ∈ ZH ∩ H1, (4 - td M z) = 3 * (ZH ∩ H1).card := by
      calc _ = ∑ _z ∈ ZH ∩ H1, 3 := sum_congr rfl fun z hz => by have := (mem_filter.mp (mem_inter.mp hz).2).2; omega
        _ = 3 * (ZH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ z ∈ ZH \ (ZH ∩ H1), (4 - td M z) = 2 * (ZH.card - (ZH ∩ H1).card) := by
      calc _ = ∑ _z ∈ ZH \ (ZH ∩ H1), 2 := sum_congr rfl fun z hz => by
                have hzH := (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).2
                rcases high_td_pd hC h8 hzH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hz).1, mem_filter.mpr ⟨hzH, h1'⟩⟩) (mem_sdiff.mp hz).2
                · omega
        _ = 2 * (ZH \ (ZH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (ZH.card - (ZH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : ZH ∩ H1 ⊆ ZH); omega
  have hH1_sp : (YH ∩ H1).card + (ZH ∩ H1).card + (if td M x = 1 then 1 else 0) = H1.card := by
    have hdj : Disjoint (YH ∩ H1) (ZH ∩ H1) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hu : (YH ∩ H1) ∪ (ZH ∩ H1) = H1.erase x := by
      ext w; simp only [mem_union, mem_inter, mem_erase, ZH, YH, H1, mem_sdiff, mem_filter]
      constructor
      · rintro (⟨⟨hwY, hwH⟩, _, hw1⟩ | ⟨⟨⟨hwnx, hwH⟩, _⟩, _, hw1⟩)
        · exact ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwY)).1).symm, hwH, hw1⟩
        · exact ⟨hwnx, hwH, hw1⟩
      · rintro ⟨hwnx, hwH, hw1⟩
        by_cases hwY : w ∈ Y
        · exact Or.inl ⟨⟨hwY, hwH⟩, hwH, hw1⟩
        · exact Or.inr ⟨⟨⟨hwnx, hwH⟩, fun h => hwY h.1⟩, hwH, hw1⟩
    have hc' : (YH ∩ H1).card + (ZH ∩ H1).card = (H1.erase x).card := by rw [← card_union_of_disjoint hdj, hu]
    by_cases hx1 : td M x = 1
    · have hx1' : x ∈ H1 := mem_filter.mpr ⟨hxH, hx1⟩
      rw [if_pos hx1, hc', card_erase_of_mem hx1']; omega
    · have hxn1 : x ∉ H1 := fun h => hx1 (mem_filter.mp h).2
      rw [if_neg hx1, hc', erase_eq_of_notMem hxn1]; omega
  -- Helper: if z ∈ ZH has pz z ≥ 1, then rd M A z ∈ {5, 6}, and pz z + xhit z ≤ (pd M z - rd M A z)!
  have hz_rd_bd (z : V) (hz : z ∈ ZH) (hpz1 : 1 ≤ pz z) :
      (rd M A z = 5 ∨ rd M A z = 6) ∧ pz z + xhit z ≤ pd M z - rd M A z ∧
      (∀ w ∈ ZH.erase z, (∃ j, (({z, w} : B), j) ∈ A) → pz z + xhit z + 1 ≤ pd M z - rd M A z) := by
    obtain ⟨p0, hp0m⟩ := card_pos.mp hpz1
    obtain ⟨hp0P, hzp0⟩ := mem_filter.mp hp0m
    obtain ⟨_, y0, hy0Y, z', _, hp01, hrz'⟩ := hP_prop p0 hp0P
    have hzz' : z = z' := by
      have : z ∈ ({y0, z'} : B) := hp01 ▸ hzp0; simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h ▸ hy0Y, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
    subst hzz'
    have hrz6 : rd M A z ≤ 6 := degree_six_bound hC h8 hc hpaired hA hm hcard z
    have hracz := rd_add_ac hA z
    have hPsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have hbd1 : pz z + xhit z ≤ ac A z := by
      dsimp [xhit, pz]
      split_ifs with hxh
      · obtain ⟨ix, hixA⟩ := hxh
        have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h =>
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
        have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩)
        rw [card_insert_of_notMem hnotP] at hc'; exact hc'
      · exact card_le_card hPsub
    refine ⟨by omega, by omega, fun w hw ⟨jw, hjwA⟩ => ?_⟩
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hw_nY : w ∉ Y := fun h => (mem_sdiff.mp (mem_erase.mp hw).2).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2⟩)
    have hwx : w ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).1
    have hzw_nP : (({z, w} : B), jw) ∉ P.filter (fun p => z ∈ p.1) := fun h => by
      obtain ⟨_, y1, hy1Y, _, _, h1, _⟩ := hP_prop _ (mem_filter.mp h).1
      dsimp at h1
      have : y1 ∈ ({z, w} : B) := by rw [h1]; simp
      simp only [mem_insert, mem_singleton] at this
      exact this.elim (fun he => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨he ▸ hy1Y, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩))
        (fun he => hw_nY (he ▸ hy1Y))
    dsimp [xhit, pz]
    split_ifs with hxh
    · obtain ⟨ix, hixA⟩ := hxh
      have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h =>
        (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
      have hne_xw : (({z, w} : B), jw) ≠ (({x, z} : B), ix) := fun h => by
        have h1 : ({z, w} : B) = {x, z} := congrArg Prod.fst h
        have : w ∈ ({x, z} : B) := by rw [← h1]; simp
        simp only [mem_insert, mem_singleton] at this; exact this.elim hwx hwz
      have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hjwA, by simp⟩,
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩⟩)
      rw [card_insert_of_notMem (by simp [hne_xw, hzw_nP]), card_insert_of_notMem hnotP] at hc'
      change (P.filter fun p => z ∈ p.1).card + 1 + 1 ≤ ac A z at hc'; omega
    · have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hjwA, by simp⟩, hPsub⟩)
      rw [card_insert_of_notMem hzw_nP] at hc'; change (P.filter fun p => z ∈ p.1).card + 1 ≤ ac A z at hc'; omega
  -- Helper: pairwise constraint on {z1, z2} ⊆ ZH!
  -- If z1 ≠ z2 ∈ ZH, at least one in H2, no ({z1,z2},j) ∈ A, AND either (rd z1 = 5 ∧ rd z2 = 5 ∧ (pz z1 ≥ 2 ∨ pz z2 ≥ 2))
  -- OR (rd z1 = 6 ∧ rd z2 = 6), then ∃ t ∈ Triples M, z1 ∈ t ∧ z2 ∈ t!
  have hpair_in_triple (z1 z2 : V) (hz1 : z1 ∈ ZH) (hz2 : z2 ∈ ZH) (h12 : z1 ≠ z2)
      (hH2_one : td M z1 = 2 ∨ td M z2 = 2)
      (hnoA : ¬ ∃ j, (({z1, z2} : B), j) ∈ A)
      (hforb : (rd M A z1 = 5 ∧ rd M A z2 = 5 ∧ (2 ≤ pz z1 ∨ 2 ≤ pz z2)) ∨ (rd M A z1 = 6 ∧ rd M A z2 = 6)) :
      ∃ t ∈ Triples M, z1 ∈ t ∧ z2 ∈ t := by
    have hnot_rem : ({z1, z2} : B) ∉ remaining M A := fun hrem => by
      rcases hforb with ⟨hr1, hr2, hp2⟩ | ⟨hr1, hr2⟩
      · have hz1x : z1 ≠ x := (mem_erase.mp (mem_sdiff.mp hz1).1).1
        have hz2x : z2 ≠ x := (mem_erase.mp (mem_sdiff.mp hz2).1).1
        have hz1nY : z1 ∉ Y := fun h => (mem_sdiff.mp hz1).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz1).1).2⟩)
        have hz2nY : z2 ∉ Y := fun h => (mem_sdiff.mp hz2).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz2).1).2⟩)
        have hP_sub : P ⊆ A := filter_subset _ _
        have hP_F : ∀ p ∈ P, p.2 ∉ used c A x := fun p hp => (mem_sdiff.mp (mem_filter.mp hp).2.1).2
        rcases hp2 with hp1 | hp2'
        · have hPY : ∀ p ∈ P, z1 ∈ p.1 → ∃ y ∈ Y, p.1 = {y, z1} := fun p hp hz1p => by
            obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hP_prop p hp
            have hmem : z1 ∈ ({y, z'} : B) := hp1' ▸ hz1p
            have hzz' : z1 = z' := (mem_insert.mp hmem).resolve_left (fun h => hz1nY (h ▸ hyY)) |> mem_singleton.mp
            exact ⟨y, hyY, hzz' ▸ hp1'⟩
          have := edge_color7 hC h8 hc hA hm hcard hrx6 hr1 hr2 hz1x hz2x hrem P hP_sub hP_F hPY hz1nY hz2nY
          change pz z1 ≤ 1 at this; omega
        · have hPY : ∀ p ∈ P, z2 ∈ p.1 → ∃ y ∈ Y, p.1 = {y, z2} := fun p hp hz2p => by
            obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hP_prop p hp
            have hmem : z2 ∈ ({y, z'} : B) := hp1' ▸ hz2p
            have hzz' : z2 = z' := (mem_insert.mp hmem).resolve_left (fun h => hz2nY (h ▸ hyY)) |> mem_singleton.mp
            exact ⟨y, hyY, hzz' ▸ hp1'⟩
          have := edge_color7 hC h8 hc hA hm hcard hrx6 hr2 hr1 hz2x hz1x (by rw [pair_comm]; exact hrem) P hP_sub hP_F hPY hz2nY hz1nY
          change pz z2 ≤ 1 at this; omega
      · have hcov := no_add hA hm hcard (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
        have hu1 := load_bound_nine hC h8 hc hA z1; have hu2 := load_bound_nine hC h8 hc hA z2
        have hle := card_union_le (used c A z1) (used c A z2)
        rw [hcov, card_univ, Fintype.card_fin] at hle; omega
    have hnotP : ({z1, z2} : B) ∉ Pairs M := fun hP => by
      have himg : ({z1, z2} : B) ∈ A.image Prod.fst := by by_contra hni; exact hnot_rem (mem_sdiff.mpr ⟨hP, hni⟩)
      obtain ⟨⟨e, j⟩, hjA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq; exact hnoA ⟨j, he_eq ▸ hjA⟩
    rcases hH2_one with h1 | h2
    · have hp7 : pd M z1 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      exact t1314_exact_cover hC (by omega : 2 * td M z1 + pd M z1 = 11) h12.symm hnotP
    · have hp7 : pd M z2 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      obtain ⟨t, ht, h2t, h1t⟩ := t1314_exact_cover hC (by omega : 2 * td M z2 + pd M z2 = 11) h12 (by rw [pair_comm]; exact hnotP)
      exact ⟨t, ht, h1t, h2t⟩
  -- Helper: if ∃ t ∈ Triples M with z1, z2 ∈ t (for z1, z2 ∈ ZH), that pair contributes to (pairs of H \ {x} covered by triples),
  -- whose total is ≤ tHnx + (Tx.filter (fun t => (t ∩ H).card = 3)).card!
  -- Even simpler: let Hnx := H.erase x; the set of 2-subsets of Hnx covered by triples has card
  --   ≤ tHnx + (Tx.filter (fun t => (t ∩ H).card = 3)).card!
  have hHnx_pairs_bd (Q : Finset B) (hQ_sub : Q ⊆ (H.erase x).powersetCard 2)
      (hQ_cov : ∀ e ∈ Q, ∃ t ∈ Triples M, e ⊆ t) :
      Q.card ≤ tHnx + (Tx.filter fun t => (t ∩ H).card = 3).card := by
    have hsub : Q ⊆ ((Triples M) \ Tx).biUnion (fun t => (t ∩ H).powersetCard 2) ∪
        (Tx.filter fun t => (t ∩ H).card = 3).biUnion (fun t => (t ∩ H.erase x).powersetCard 2) := by
      intro e he
      obtain ⟨t, ht, het⟩ := hQ_cov e he
      have heH : e ⊆ H := (mem_powersetCard.mp (hQ_sub he)).1.trans (erase_subset _ _)
      have he2 : e.card = 2 := (mem_powersetCard.mp (hQ_sub he)).2
      by_cases hxt : x ∈ t
      · refine mem_union_right _ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hxt⟩, ?_⟩,
          mem_powersetCard.mpr ⟨subset_inter het (mem_powersetCard.mp (hQ_sub he)).1, he2⟩⟩)
        have hxn : x ∉ e := fun hx => (mem_erase.mp ((mem_powersetCard.mp (hQ_sub he)).1 hx)).1 rfl
        have hsub3 : insert x e ⊆ t ∩ H := insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hxt, hxH⟩, subset_inter het heH⟩
        have hc3 := card_le_card hsub3; rw [card_insert_of_notMem hxn, he2] at hc3
        have hle3 := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (h3_triples hC t ht)); omega
      · exact mem_union_left _ (mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨ht, fun h => hxt (mem_filter.mp h).2⟩,
          mem_powersetCard.mpr ⟨subset_inter het heH, he2⟩⟩)
    calc Q.card ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ (∑ t ∈ (Triples M) \ Tx, ((t ∩ H).powersetCard 2).card) +
          ∑ t ∈ Tx.filter (fun t => (t ∩ H).card = 3), ((t ∩ H.erase x).powersetCard 2).card :=
          Nat.add_le_add card_biUnion_le card_biUnion_le
      _ = tHnx + (Tx.filter fun t => (t ∩ H).card = 3).card := by
          congr 1
          · exact sum_congr rfl fun t _ => card_powersetCard 2 (t ∩ H)
          · calc _ = ∑ _t ∈ Tx.filter (fun t => (t ∩ H).card = 3), 1 := sum_congr rfl fun t ht => by
                      have h3 : (t ∩ H).card = 3 := (mem_filter.mp ht).2
                      have hxt : x ∈ t := (mem_filter.mp (mem_filter.mp ht).1).2
                      have heq : t ∩ H.erase x = (t ∩ H).erase x := by ext w; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
                      rw [card_powersetCard, heq, card_erase_of_mem (mem_inter.mpr ⟨hxt, hxH⟩), h3]; decide
              _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  -- Now split cleanly on x ∈ H1 vs x ∈ H2!
  rw [if_pos htx1] at hH1_sp
  obtain ⟨tx, htx_eq⟩ := card_eq_one.mp (by exact htx1 : Tx.card = 1)
  have htx_Tx : tx ∈ Tx := htx_eq.symm ▸ mem_singleton_self tx
  have htxM : tx ∈ Triples M := (mem_filter.mp htx_Tx).1
  have htx_x : x ∈ tx := (mem_filter.mp htx_Tx).2
  have hsx_eq : sx = (tx ∩ H).card - 1 := by dsimp [sx]; rw [htx_eq, sum_singleton]
  have htHx_eq : tHx = (tx ∩ H).card.choose 2 := by dsimp [tHx]; rw [htx_eq, sum_singleton]
  have htx_H_bd : 1 ≤ (tx ∩ H).card ∧ (tx ∩ H).card ≤ 3 :=
    ⟨card_pos.mpr ⟨x, mem_inter.mpr ⟨htx_x, hxH⟩⟩, (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC tx htxM))⟩
  -- Notice: if (tx ∩ H).card = 1 (sx=0), CovR.card = 2; if = 2 (sx=1), tHx=1, CovR.card=1; if = 3 (sx=2), tHx=3, ER=0, tHnx=0, h1=1, CovR.card=0!
  have htx_cases : (tx ∩ H).card = 1 ∨ (tx ∩ H).card = 2 ∨ (tx ∩ H).card = 3 := by omega
  rcases htx_cases with htxH1 | htxH2 | htxH3
  · -- sx = 0, CovR.card = 2, tHx = 0
    have hPR_le : ∑ z ∈ R \ YR, pz z ≤ if ER.card ≤ 1 then 0 else if ER.card = 2 then (if 1 ≤ freeR.card then 1 else 0)
        else (if 3 ≤ freeR.card then 3 else if 1 ≤ freeR.card then 2 else 1) := by
      by_cases h1 : ER.card ≤ 1
      · rw [if_pos h1]; exact le_of_eq (hPR_bd.1 h1)
      · rw [if_neg h1]
        by_cases h2 : ER.card = 2
        · rw [if_pos h2]; exact hPR_bd.2.1 h2
        · rw [if_neg h2]; exact hPR_bd.2.2 (by omega)
    have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 ∨ YR.card = 6 := by omega
    rcases hYR_cases with h3 | h4 | h5 | h6
    · rw [h3] at hTF4 hfree_c; split_ifs at hPR_le <;> omega
    · rw [h4] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2; split_ifs at hPR_le <;> omega
    · rw [h5] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
      have hER_cases : ER.card ≤ 1 ∨ ER.card = 2 ∨ ER.card = 3 := by omega
      rcases hER_cases with h1 | h2 | h3
      · have := hPR_bd.1 h1; omega
      · have := hPR_bd.2.1 h2; split_ifs at this <;> omega
      · -- ER = 3 ⇒ h1 = 1, tH = 0, freeR.card = 1, ZH.card = 2 (both H2), xhit on ZH ≥ 1, so sum pz ≤ 3!
        -- Wait: 17 + 2 + 3 + 2 = 24! Check if ZH = {z1, z2} with sum pz = 3, xhit = 1, PR = 2 is possible!
        -- Since ER = 3, tH = 0, BOTH z1, z2 ∈ H2! If pz(z1)+pz(z2) = 3 and xhit = 1, one has (pz=2, xhit=0, rd=5, rm=0)
        -- and the other has (pz=1, xhit=1, rd=5, rm=0)! Then hpair_in_triple forces {z1, z2} in a triple, contradicting tH = 0!
        have hH1_1 : H1.card = 1 := by omega
        have htH0 : tH = 0 := by omega
        have hPR2 := hPR_bd.2.2 h3; rw [hfree_c] at hPR2; simp only [show ¬ (3 ≤ 8 - 5 - CovR.card) by omega, show 1 ≤ 8 - 5 - CovR.card by omega, ite_false, ite_true] at hPR2
        have hsum_pz_ge3 : 3 ≤ ∑ z ∈ ZH, pz z := by omega
        obtain ⟨z1, z2, h12, hZH_eq⟩ := card_eq_two.mp (by omega : ZH.card = 2)
        have hz1Z : z1 ∈ ZH := hZH_eq.symm ▸ mem_insert_self z1 {z2}
        have hz2Z : z2 ∈ ZH := hZH_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2)
        have htd1 : td M z1 = 2 ∧ pd M z1 = 7 := by
          rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h1', _⟩ | ⟨h2', h7'⟩
          · exfalso; have : 1 ≤ (ZH ∩ H1).card := card_pos.mpr ⟨z1, mem_inter.mpr ⟨hz1Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz1Z).1).2, h1'⟩⟩⟩; omega
          · exact ⟨h2', h7'⟩
        have htd2 : td M z2 = 2 ∧ pd M z2 = 7 := by
          rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h1', _⟩ | ⟨h2', h7'⟩
          · exfalso; have : 1 ≤ (ZH ∩ H1).card := card_pos.mpr ⟨z2, mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, h1'⟩⟩⟩; omega
          · exact ⟨h2', h7'⟩
        rw [hZH_eq, sum_pair h12] at hsum_pz_ge3 hZH_bd
        have h1p := hZH_pt z1 hz1Z; have h2p := hZH_pt z2 hz2Z
        have hpz1_ge1 : 1 ≤ pz z1 := by omega
        have hpz2_ge1 : 1 ≤ pz z2 := by omega
        obtain ⟨hr1, hbd1, hrm1⟩ := hz_rd_bd z1 hz1Z hpz1_ge1
        obtain ⟨hr2, hbd2, hrm2⟩ := hz_rd_bd z2 hz2Z hpz2_ge1
        have hxh_ge1 : 1 ≤ xhit z1 + xhit z2 := by
          have : ∑ z ∈ ZH, xhit z = xhit z1 + xhit z2 := by rw [hZH_eq, sum_pair h12]
          omega
        have hr1_5 : rd M A z1 = 5 := by rcases hr1 with h | h <;> omega
        have hr2_5 : rd M A z2 = 5 := by rcases hr2 with h | h <;> omega
        have hnoA : ¬ ∃ j, (({z1, z2} : B), j) ∈ A := fun ⟨j, hjA⟩ => by
          have := hrm1 z2 (mem_erase.mpr ⟨h12.symm, hz2Z⟩) ⟨j, hjA⟩
          have := hrm2 z1 (mem_erase.mpr ⟨h12, hz1Z⟩) ⟨j, by rw [pair_comm]; exact hjA⟩; omega
        obtain ⟨t, ht, h1t, h2t⟩ := hpair_in_triple z1 z2 hz1Z hz2Z h12 (Or.inl htd1.1) hnoA (Or.inl ⟨hr1_5, hr2_5, by omega⟩)
        have hsub : ({z1, z2} : B) ⊆ t ∩ H := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> [exact mem_inter.mpr ⟨h1t, (mem_erase.mp (mem_sdiff.mp hz1Z).1).2⟩;
                                        exact mem_inter.mpr ⟨h2t, (mem_erase.mp (mem_sdiff.mp hz2Z).1).2⟩]
        have h2c := card_le_card hsub; rw [card_pair h12] at h2c
        have h1c : 1 ≤ (t ∩ H).card.choose 2 := by
          have h3 := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (h3_triples hC t ht))
          interval_cases (t ∩ H).card <;> decide
        have := (single_le_sum (f := fun t => (t ∩ H).card.choose 2) (fun _ _ => Nat.zero_le _) ht).trans (le_of_eq htH0); omega
    · -- YR = 6, YH = 0, ZH = 3, freeR.card = 0, xhit on ZH = 2!
      rw [h6] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
      -- Check H1.card = 1 (ER = 3 ⇒ tH = 0, PR ≤ 1, sum pz ≤ 4 ⇒ 19 + 4 + 1 = 24!) vs H1.card = 2 (ER ≤ 1, PR = 0, tH ≤ 1, sum pz ≤ 5 ⇒ 19 + 5 = 24!)
      have hPR_le1 : ∑ z ∈ R \ YR, pz z ≤ if ER.card = 3 then 1 else 0 := by
        have hER_cases : ER.card ≤ 1 ∨ ER.card = 2 ∨ ER.card = 3 := by omega
        rcases hER_cases with h1 | h2 | h3
        · have := hPR_bd.1 h1; split_ifs <;> omega
        · have := hPR_bd.2.1 h2; rw [hfree_c] at this; simp only [show ¬ (1 ≤ 8 - 6 - CovR.card) by omega, ite_false] at this; split_ifs <;> omega
        · have := hPR_bd.2.2 h3; rw [hfree_c] at this; simp only [show ¬ (3 ≤ 8 - 6 - CovR.card) by omega, show ¬ (1 ≤ 8 - 6 - CovR.card) by omega, ite_false] at this; simp [h3, this]
      have hxh_eq2 : ∑ z ∈ ZH, xhit z = 2 := by omega
      -- In BOTH cases, sum pz on ZH is at its exact upper bound (4 if h1=1,ER=3; 5 if h1=2),
      -- which forces EVERY z ∈ ZH to have pz z + xhit z = 4 - td M z (rm = 0, rd = 5!),
      -- AND two of them have pz ≥ 2? Let's check directly on the 3 vertices of ZH!
      have hH1_or : (H1.card = 1 ∧ ER.card = 3 ∧ tH = 0 ∧ ∑ z ∈ ZH, pz z = 4) ∨
                    (H1.card = 2 ∧ ER.card ≤ 1 ∧ tH ≤ 1 ∧ ∑ z ∈ ZH, pz z = 5) := by
        by_cases h1 : H1.card = 1
        · have : ER.card = 3 := by by_contra hne; split_ifs at hPR_le1 <;> omega
          exact Or.inl ⟨h1, this, by omega, by split_ifs at hPR_le1 <;> omega⟩
        · have h2 : H1.card = 2 := by omega
          have hER1 : ER.card ≤ 1 := by omega
          have hPR0 := hPR_bd.1 hER1
          exact Or.inr ⟨h2, hER1, by omega, by omega⟩
      obtain ⟨z1, z2, z3, h12, h13, h23, hZH_eq⟩ := card_eq_three.mp (by omega : ZH.card = 3)
      have hz1Z : z1 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz2Z : z2 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz3Z : z3 ∈ ZH := hZH_eq.symm ▸ by simp
      have hsum3_pz : ∑ z ∈ ZH, pz z = pz z1 + pz z2 + pz z3 := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hsum3_xh : ∑ z ∈ ZH, xhit z = xhit z1 + xhit z2 + xhit z3 := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hsum3_4 : ∑ z ∈ ZH, (4 - td M z) = (4 - td M z1) + (4 - td M z2) + (4 - td M z3) := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hpt1 := hZH_pt z1 hz1Z; have hpt2 := hZH_pt z2 hz2Z; have hpt3 := hZH_pt z3 hz3Z
      have hxh1 : xhit z1 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hxh2 : xhit z2 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hxh3 : xhit z3 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      -- Every z ∈ ZH satisfies pz z + xhit z = 4 - td M z!
      have heq_all : pz z1 + xhit z1 = 4 - td M z1 ∧ pz z2 + xhit z2 = 4 - td M z2 ∧ pz z3 + xhit z3 = 4 - td M z3 := by
        rcases hH1_or with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      -- At least 2 vertices of ZH are in H2 (if H1.card = 1, all 3; if H1.card = 2, 2 of them)!
      -- And every z ∈ ZH with pz z ≥ 1 has rd M A z = 5 and rm = 0!
      have hcheck_z (z : V) (hz : z ∈ ZH) (heq : pz z + xhit z = 4 - td M z) (hpz1 : 1 ≤ pz z) :
          rd M A z = 5 ∧ ∀ w ∈ ZH.erase z, ¬ ∃ j, (({z, w} : B), j) ∈ A := by
        obtain ⟨hr, hbd, hrm⟩ := hz_rd_bd z hz hpz1
        have hpd : pd M z + td M z = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
        have hr5 : rd M A z = 5 := by rcases hr with h | h <;> omega
        exact ⟨hr5, fun w hw hA' => by have := hrm w hw hA'; omega⟩
      have htd_bd : (td M z1 = 1 ∨ td M z1 = 2) ∧ (td M z2 = 1 ∨ td M z2 = 2) ∧ (td M z3 = 1 ∨ td M z3 = 2) := by
        refine ⟨?_, ?_, ?_⟩
        · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz3Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hpz_ge1 : 1 ≤ pz z1 ∧ 1 ≤ pz z2 ∧ 1 ≤ pz z3 := by omega
      obtain ⟨hr1_5, hnoA1⟩ := hcheck_z z1 hz1Z heq_all.1 hpz_ge1.1
      obtain ⟨hr2_5, hnoA2⟩ := hcheck_z z2 hz2Z heq_all.2.1 hpz_ge1.2.1
      obtain ⟨hr3_5, hnoA3⟩ := hcheck_z z3 hz3Z heq_all.2.2 hpz_ge1.2.2
      have hpair_ge2 (a b d : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hd : d ∈ ZH) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
          (hra5 : rd M A a = 5) (hrb5 : rd M A b = 5) (hrd5 : rd M A d = 5)
          (hpa2 : 2 ≤ pz a) (hnoAa : ∀ w ∈ ZH.erase a, ¬ ∃ j, (({a, w} : B), j) ∈ A)
          (htd_b : td M b = 2) (htd_d : td M d = 2) : False := by
        obtain ⟨t1, ht1, ha1, hb1⟩ := hpair_in_triple a b ha hb hab (Or.inr htd_b) (hnoAa b (mem_erase.mpr ⟨hab.symm, hb⟩)) (Or.inl ⟨hra5, hrb5, Or.inl hpa2⟩)
        obtain ⟨t2, ht2, ha2, hd2⟩ := hpair_in_triple a d ha hd had (Or.inr htd_d) (hnoAa d (mem_erase.mpr ⟨had.symm, hd⟩)) (Or.inl ⟨hra5, hrd5, Or.inl hpa2⟩)
        have hQ := hHnx_pairs_bd ({({a, b} : B), ({a, d} : B)} : Finset B)
          (by intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl
              · exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp ha).1, singleton_subset_iff.mpr (mem_sdiff.mp hb).1⟩, card_pair hab⟩
              · exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp ha).1, singleton_subset_iff.mpr (mem_sdiff.mp hd).1⟩, card_pair had⟩)
          (by intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl
              · exact ⟨t1, ht1, insert_subset_iff.mpr ⟨ha1, singleton_subset_iff.mpr hb1⟩⟩
              · exact ⟨t2, ht2, insert_subset_iff.mpr ⟨ha2, singleton_subset_iff.mpr hd2⟩⟩)
        have hne_pair : ({a, b} : B) ≠ {a, d} := fun h => by
          have hbm : b ∈ ({a, d} : B) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at hbm
          exact hbm.elim hab.symm hbd
        rw [card_pair hne_pair] at hQ
        have hTx3_0 : (Tx.filter fun t => (t ∩ H).card = 3).card = 0 :=
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
            have ht_eq : t = tx := mem_singleton.mp (htx_eq ▸ (mem_filter.mp ht).1)
            have h3 := (mem_filter.mp ht).2; rw [ht_eq] at h3; omega)
        rcases hH1_or with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      -- Note: if H1.card = 2, the unique H1 vertex in ZH has 4 - td = 3, so pz ≥ 2 REGARDLESS of xhit!
      -- If H1.card = 1, all 3 are H2, and the unique vertex with xhit = 0 has pz = 2!
      by_cases htd1_1 : td M z1 = 1
      · have htd2_2 : td M z2 = 2 := by
          by_contra hne; have h2 : td M z2 = 1 := by omega
          have hsub : ({z1, z2} : B) ⊆ ZH ∩ H1 := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨mem_inter.mpr ⟨hz1Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz1Z).1).2, htd1_1⟩⟩,
                   mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, h2⟩⟩⟩
          have hc2 := card_le_card hsub; rw [card_pair h12] at hc2; omega
        have htd3_2 : td M z3 = 2 := by
          by_contra hne; have h3 : td M z3 = 1 := by omega
          have hsub : ({z1, z3} : B) ⊆ ZH ∩ H1 := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨mem_inter.mpr ⟨hz1Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz1Z).1).2, htd1_1⟩⟩,
                   mem_inter.mpr ⟨hz3Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz3Z).1).2, h3⟩⟩⟩
          have hc2 := card_le_card hsub; rw [card_pair h13] at hc2; omega
        exact hpair_ge2 z1 z2 z3 hz1Z hz2Z hz3Z h12 h13 h23 hr1_5 hr2_5 hr3_5 (by omega) hnoA1 htd2_2 htd3_2
      · by_cases htd2_1 : td M z2 = 1
        · have htd1_2 : td M z1 = 2 := by omega
          have htd3_2 : td M z3 = 2 := by
            by_contra hne; have h3 : td M z3 = 1 := by omega
            have hsub : ({z2, z3} : B) ⊆ ZH ∩ H1 := by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, htd2_1⟩⟩,
                     mem_inter.mpr ⟨hz3Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz3Z).1).2, h3⟩⟩⟩
            have hc2 := card_le_card hsub; rw [card_pair h23] at hc2; omega
          exact hpair_ge2 z2 z1 z3 hz2Z hz1Z hz3Z h12.symm h23 h13 hr2_5 hr1_5 hr3_5 (by omega) hnoA2 htd1_2 htd3_2
        · by_cases htd3_1 : td M z3 = 1
          · exact hpair_ge2 z3 z1 z2 hz3Z hz1Z hz2Z h13.symm h23.symm h12 hr3_5 hr1_5 hr2_5 (by omega) hnoA3 (by omega) (by omega)
          · -- All three z1, z2, z3 are H2! One of them has xhit = 0, hence pz = 2!
            by_cases h1 : 2 ≤ pz z1
            · exact hpair_ge2 z1 z2 z3 hz1Z hz2Z hz3Z h12 h13 h23 hr1_5 hr2_5 hr3_5 h1 hnoA1 (by omega) (by omega)
            · by_cases h2 : 2 ≤ pz z2
              · exact hpair_ge2 z2 z1 z3 hz2Z hz1Z hz3Z h12.symm h23 h13 hr2_5 hr1_5 hr3_5 h2 hnoA2 (by omega) (by omega)
              · exact hpair_ge2 z3 z1 z2 hz3Z hz1Z hz2Z h13.symm h23.symm h12 hr3_5 hr1_5 hr2_5 (by omega) hnoA3 (by omega) (by omega)
  · -- sx = 1, tHx = 1, CovR.card = 1!
    have hPR_le : ∑ z ∈ R \ YR, pz z ≤ if ER.card ≤ 1 then 0 else 1 := by
      by_cases h1 : ER.card ≤ 1
      · rw [if_pos h1]; have := hPR_bd.1 h1; omega
      · rw [if_neg h1]; have h2 : ER.card = 2 := by omega
        have := hPR_bd.2.1 h2; split_ifs at this <;> omega
    have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 ∨ YR.card = 6 := by omega
    rcases hYR_cases with h3 | h4 | h5 | h6
    · rw [h3] at hTF4; split_ifs at hPR_le <;> omega
    · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; split_ifs at hPR_le <;> omega
    · -- YR = 5, YH = 1, ZH = 2: survives only when (h1=1, ER=2, tHnx=0, PR=1, sum pz=4) OR (h1=2, ER=0, tHnx=0, PR=0, sum pz=5)!
      -- In BOTH cases, tHnx = 0 and Tx has NO 3-in-H triple, so NO pair of ZH can lie in a triple!
      -- AND sum pz = sum (4 - td z) on ZH forces xhit=0, rd=5, rm=0, pz ≥ 2 on BOTH z1, z2 ∈ ZH (at least one in H2)!
      rw [h5] at hTF2; norm_num [Nat.choose] at hTF2
      have htight : tHnx = 0 ∧ ∑ z ∈ ZH, pz z = ∑ z ∈ ZH, (4 - td M z) := by
        split_ifs at hPR_le <;> omega
      obtain ⟨z1, z2, h12, hZH_eq⟩ := card_eq_two.mp (by omega : ZH.card = 2)
      have hz1Z : z1 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz2Z : z2 ∈ ZH := hZH_eq.symm ▸ by simp
      rw [hZH_eq, sum_pair h12, sum_pair h12] at htight
      have hpt1 := hZH_pt z1 hz1Z; have hpt2 := hZH_pt z2 hz2Z
      have hpz1 : pz z1 = 4 - td M z1 ∧ xhit z1 = 0 := by omega
      have hpz2 : pz z2 = 4 - td M z2 ∧ xhit z2 = 0 := by omega
      have hpz1_ge2 : 2 ≤ pz z1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hpz2_ge2 : 2 ≤ pz z2 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      obtain ⟨hr1, hbd1, hrm1⟩ := hz_rd_bd z1 hz1Z (by omega)
      obtain ⟨hr2, hbd2, hrm2⟩ := hz_rd_bd z2 hz2Z (by omega)
      have hpd1 : pd M z1 + td M z1 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
      have hpd2 : pd M z2 + td M z2 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
      have hr1_5 : rd M A z1 = 5 := by rcases hr1 with h | h <;> omega
      have hr2_5 : rd M A z2 = 5 := by rcases hr2 with h | h <;> omega
      have hnoA : ¬ ∃ j, (({z1, z2} : B), j) ∈ A := fun ⟨j, hjA⟩ => by
        have := hrm1 z2 (mem_erase.mpr ⟨h12.symm, hz2Z⟩) ⟨j, hjA⟩; omega
      have hH2_one : td M z1 = 2 ∨ td M z2 = 2 := by
        by_contra hboth; push Not at hboth
        have h1 : td M z1 = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have h2 : td M z2 = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hsub : ({z1, z2} : B) ⊆ ZH ∩ H1 := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨mem_inter.mpr ⟨hz1Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz1Z).1).2, h1⟩⟩,
                 mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, h2⟩⟩⟩
        have hc2 := card_le_card hsub; rw [card_pair h12] at hc2; omega
      obtain ⟨t, ht, h1t, h2t⟩ := hpair_in_triple z1 z2 hz1Z hz2Z h12 hH2_one hnoA (Or.inl ⟨hr1_5, hr2_5, Or.inl hpz1_ge2⟩)
      have hQ := hHnx_pairs_bd ({({z1, z2} : B)} : Finset B)
        (by intro e he; rw [mem_singleton.mp he]; exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz1Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz2Z).1⟩, card_pair h12⟩)
        (by intro e he; rw [mem_singleton.mp he]; exact ⟨t, ht, insert_subset_iff.mpr ⟨h1t, singleton_subset_iff.mpr h2t⟩⟩)
      have hTx3_0 : (Tx.filter fun t => (t ∩ H).card = 3).card = 0 :=
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
          have ht_eq : t = tx := mem_singleton.mp (htx_eq ▸ (mem_filter.mp ht).1)
          have h3 := (mem_filter.mp ht).2; rw [ht_eq] at h3; omega)
      rw [card_singleton] at hQ; omega
    · -- YR = 6, YH = 0, ZH = 3, freeR.card = 1, xhit on ZH ≥ 1!
      -- Notice: ∑_{ZH} (4 - td z) - xhit ≤ (5 if h1=1, 6 if h1=2), PR ≤ (1 if ER=2 else 0),
      -- AND ER + tHnx ≤ 4 - 2*h1!
      -- Check ALL (h1, ER, tHnx):
      --   h1 = 2: ER = 0, tHnx = 0, sum pz ≥ 5, xhit ≥ 1, sum (4 - td) = 7!
      --   h1 = 1, ER = 2: tHnx = 0, sum pz ≥ 4, xhit ≥ 1, sum (4 - td) = 6!
      --   h1 = 1, ER = 1: tHnx ≤ 1, sum pz = 5, xhit = 1, sum (4 - td) = 6!
      --   h1 = 1, ER = 0: tHnx ≤ 2, sum pz = 5, xhit = 1, sum (4 - td) = 6!
      -- In ALL cases, 2 vertices of ZH have pz ≥ 2? Let's check exact sum pz + xhit ≥ sum(4-td) - 1,
      -- AND if sum pz + xhit = sum(4-td) (exact equality, zero slack on ZH!): ALL 3 have rd=5, rm=0, and TWO have xhit=0 (pz ≥ 2),
      -- forcing ALL THREE pairs of ZH into triples (3 > tHnx ≤ 2)!!
      -- Wait: what if slack = 1 on ZH (ONLY when h1=2, tHnx=0, PR=0, sum pz=5, xhit=1, OR h1=1, ER=2, tHnx=0, PR=1, sum pz=4, xhit=1)?
      -- When tHnx = 0, EVEN WITH SLACK = 1, at least TWO of the 3 vertices have rm=0, rd=5, and one has pz ≥ 2 (or two have rd=6)!
      -- Let's check directly on {z1, z2, z3}!
      rw [h6] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
      have hxh_ge1 : 1 ≤ ∑ z ∈ ZH, xhit z := by omega
      obtain ⟨z1, z2, z3, h12, h13, h23, hZH_eq⟩ := card_eq_three.mp (by omega : ZH.card = 3)
      have hz1Z : z1 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz2Z : z2 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz3Z : z3 ∈ ZH := hZH_eq.symm ▸ by simp
      have hsum3_pz : ∑ z ∈ ZH, pz z = pz z1 + pz z2 + pz z3 := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hsum3_xh : ∑ z ∈ ZH, xhit z = xhit z1 + xhit z2 + xhit z3 := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hsum3_4 : ∑ z ∈ ZH, (4 - td M z) = (4 - td M z1) + (4 - td M z2) + (4 - td M z3) := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hpt1 := hZH_pt z1 hz1Z; have hpt2 := hZH_pt z2 hz2Z; have hpt3 := hZH_pt z3 hz3Z
      have hxh1 : xhit z1 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hxh2 : xhit z2 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hxh3 : xhit z3 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hTx3_0 : (Tx.filter fun t => (t ∩ H).card = 3).card = 0 :=
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
          have ht_eq : t = tx := mem_singleton.mp (htx_eq ▸ (mem_filter.mp ht).1)
          have h3 := (mem_filter.mp ht).2; rw [ht_eq] at h3; omega)
      have hno_triple_of_0 (a b : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hab : a ≠ b) (ht0 : tHnx = 0) :
          ¬ ∃ t ∈ Triples M, a ∈ t ∧ b ∈ t := fun ⟨t, ht, hat, hbt⟩ => by
        have hQ := hHnx_pairs_bd ({({a, b} : B)} : Finset B)
          (by intro e he; rw [mem_singleton.mp he]; exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp ha).1, singleton_subset_iff.mpr (mem_sdiff.mp hb).1⟩, card_pair hab⟩)
          (by intro e he; rw [mem_singleton.mp he]; exact ⟨t, ht, insert_subset_iff.mpr ⟨hat, singleton_subset_iff.mpr hbt⟩⟩)
        rw [card_singleton] at hQ; omega
      -- Split: is tHnx = 0 or tHnx ≥ 1?
      by_cases ht0 : tHnx = 0
      · -- Then NO pair of ZH can lie in a triple!
        -- Check: ∑_{ZH} (4 - td z - pz z - xhit z) ≤ 1 (since sum_pz + xhit ≥ sum(4-td) - 1)!
        have hslack1 : (4 - td M z1 - pz z1 - xhit z1) + (4 - td M z2 - pz z2 - xhit z2) + (4 - td M z3 - pz z3 - xhit z3) ≤ 1 := by
          split_ifs at hPR_le <;> omega
        -- Therefore AT LEAST TWO vertices of ZH have slack = 0 (rd = 5, rm = 0, pz + xhit = 4 - td)!
        -- Wait: since xhit z1 + xhit z2 + xhit z3 ≤ 2, at least ONE of those two zero-slack vertices has xhit = 0 ⇒ pz ≥ 2!
        -- Wait: what if the TWO zero-slack vertices BOTH have xhit = 1 (so xhit sum = 2)? Then slack sum = 0 (not 1, because xhit = 2 gives sum pz + 2 ≥ 5+2 = 7 or 4+2 = 6)!
        have hkill_pair (a b : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hab : a ≠ b)
            (hsa : pz a + xhit a = 4 - td M a) (hsb : pz b + xhit b = 4 - td M b)
            (hpa1 : 1 ≤ pz a) (hpb1 : 1 ≤ pz b) (hp2 : 2 ≤ pz a ∨ 2 ≤ pz b) : False := by
          obtain ⟨hra, hbda, hrma⟩ := hz_rd_bd a ha hpa1
          obtain ⟨hrb, hbdb, _⟩ := hz_rd_bd b hb hpb1
          have hpda : pd M a + td M a = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp ha).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
          have hpdb : pd M b + td M b = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hb).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
          have hra5 : rd M A a = 5 := by rcases hra with h | h <;> omega
          have hrb5 : rd M A b = 5 := by rcases hrb with h | h <;> omega
          have hnoA : ¬ ∃ j, (({a, b} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrma b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
          have hH2_one : td M a = 2 ∨ td M b = 2 := by
            by_contra hboth; push Not at hboth
            have h1 : td M a = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp ha).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have h2 : td M b = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hb).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have hc2 := card_le_card (show ({a, b} : B) ⊆ ZH ∩ H1 by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_inter.mpr ⟨ha, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp ha).1).2, h1⟩⟩,
                     mem_inter.mpr ⟨hb, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hb).1).2, h2⟩⟩⟩)
            rw [card_pair hab] at hc2; omega
          exact hno_triple_of_0 a b ha hb hab ht0 (hpair_in_triple a b ha hb hab hH2_one hnoA (Or.inl ⟨hra5, hrb5, hp2⟩))
        have htd_bd : (td M z1 = 1 ∨ td M z1 = 2) ∧ (td M z2 = 1 ∨ td M z2 = 2) ∧ (td M z3 = 1 ∨ td M z3 = 2) := by
          refine ⟨?_, ?_, ?_⟩
          · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
          · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
          · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz3Z).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        have hxh_le2 : xhit z1 + xhit z2 + xhit z3 ≤ 2 := by omega
        by_cases hs1 : pz z1 + xhit z1 = 4 - td M z1
        · by_cases hs2 : pz z2 + xhit z2 = 4 - td M z2
          · by_cases hp12 : 2 ≤ pz z1 ∨ 2 ≤ pz z2
            · exact hkill_pair z1 z2 hz1Z hz2Z h12 hs1 hs2 (by omega) (by omega) hp12
            · have hs3 : pz z3 + xhit z3 = 4 - td M z3 := by split_ifs at hPR_le <;> omega
              exact hkill_pair z1 z3 hz1Z hz3Z h13 hs1 hs3 (by omega) (by omega) (Or.inr (by omega))
          · have hs3 : pz z3 + xhit z3 = 4 - td M z3 := by omega
            exact hkill_pair z1 z3 hz1Z hz3Z h13 hs1 hs3 (by omega) (by omega) (by split_ifs at hPR_le <;> omega)
        · have hs2 : pz z2 + xhit z2 = 4 - td M z2 := by omega
          have hs3 : pz z3 + xhit z3 = 4 - td M z3 := by omega
          exact hkill_pair z2 z3 hz2Z hz3Z h23 hs2 hs3 (by omega) (by omega) (by split_ifs at hPR_le <;> omega)
      · -- tHnx ≥ 1: forces H1.card = 1, ER ≤ 1, PR = 0, tHnx ≤ 2, sum pz = 5, xhit = 1, ALL 3 are H2!
        -- ALL 3 have pz + xhit = 2 (rd = 5, rm = 0), and TWO of them have pz = 2 (xhit = 0),
        -- so ALL THREE pairs {z1, z2}, {z1, z3}, {z2, z3} MUST lie in triples (3 > tHnx ≤ 2)!!
        have hH1_1 : H1.card = 1 := by omega
        have hER1 : ER.card ≤ 1 := by omega
        have hPR0 := hPR_bd.1 hER1
        have htHnx_le2 : tHnx ≤ 2 := by omega
        have htd_all2 : td M z1 = 2 ∧ td M z2 = 2 ∧ td M z3 = 2 := by
          have h0 : (ZH ∩ H1).card = 0 := by omega
          refine ⟨?_, ?_, ?_⟩
          · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exfalso; have hm1 : z1 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz1Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz1Z).1).2, h1⟩⟩
              have := card_pos.mpr ⟨z1, hm1⟩; omega
            · exact h2
          · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exfalso; have hm2 : z2 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, h1⟩⟩
              have := card_pos.mpr ⟨z2, hm2⟩; omega
            · exact h2
          · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz3Z).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exfalso; have hm3 : z3 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz3Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz3Z).1).2, h1⟩⟩
              have := card_pos.mpr ⟨z3, hm3⟩; omega
            · exact h2
        have heq_all : pz z1 + xhit z1 = 2 ∧ pz z2 + xhit z2 = 2 ∧ pz z3 + xhit z3 = 2 := by omega
        have hpz_all : 1 ≤ pz z1 ∧ 1 ≤ pz z2 ∧ 1 ≤ pz z3 := by omega
        have hget (z : V) (hz : z ∈ ZH) (h2 : td M z = 2) (heq : pz z + xhit z = 2) (hp1 : 1 ≤ pz z) :
            rd M A z = 5 ∧ ∀ w ∈ ZH.erase z, ¬ ∃ j, (({z, w} : B), j) ∈ A := by
          obtain ⟨hr, hbd, hrm⟩ := hz_rd_bd z hz hp1
          have hp7 : pd M z = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
          have hr5 : rd M A z = 5 := by rcases hr with h | h <;> omega
          exact ⟨hr5, fun w hw hA' => by have := hrm w hw hA'; omega⟩
        obtain ⟨hr1_5, hnoA1⟩ := hget z1 hz1Z htd_all2.1 heq_all.1 hpz_all.1
        obtain ⟨hr2_5, hnoA2⟩ := hget z2 hz2Z htd_all2.2.1 heq_all.2.1 hpz_all.2.1
        obtain ⟨hr3_5, hnoA3⟩ := hget z3 hz3Z htd_all2.2.2 heq_all.2.2 hpz_all.2.2
        obtain ⟨t12, ht12, h12a, h12b⟩ := hpair_in_triple z1 z2 hz1Z hz2Z h12 (Or.inl htd_all2.1) (hnoA1 z2 (mem_erase.mpr ⟨h12.symm, hz2Z⟩)) (Or.inl ⟨hr1_5, hr2_5, by omega⟩)
        obtain ⟨t13, ht13, h13a, h13b⟩ := hpair_in_triple z1 z3 hz1Z hz3Z h13 (Or.inl htd_all2.1) (hnoA1 z3 (mem_erase.mpr ⟨h13.symm, hz3Z⟩)) (Or.inl ⟨hr1_5, hr3_5, by omega⟩)
        obtain ⟨t23, ht23, h23a, h23b⟩ := hpair_in_triple z2 z3 hz2Z hz3Z h23 (Or.inl htd_all2.2.1) (hnoA2 z3 (mem_erase.mpr ⟨h23.symm, hz3Z⟩)) (Or.inl ⟨hr2_5, hr3_5, by omega⟩)
        have hQ := hHnx_pairs_bd ({({z1, z2} : B), ({z1, z3} : B), ({z2, z3} : B)} : Finset B)
          (by intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz1Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz2Z).1⟩, card_pair h12⟩
              · exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz1Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz3Z).1⟩, card_pair h13⟩
              · exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz2Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz3Z).1⟩, card_pair h23⟩)
          (by intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact ⟨t12, ht12, insert_subset_iff.mpr ⟨h12a, singleton_subset_iff.mpr h12b⟩⟩
              · exact ⟨t13, ht13, insert_subset_iff.mpr ⟨h13a, singleton_subset_iff.mpr h13b⟩⟩
              · exact ⟨t23, ht23, insert_subset_iff.mpr ⟨h23a, singleton_subset_iff.mpr h23b⟩⟩)
        have hn1 : ({z1, z2} : B) ≠ {z1, z3} := fun h => by have hm : z2 ∈ ({z1, z3} : B) := h ▸ (by simp); simp only [mem_insert, mem_singleton] at hm; exact hm.elim h12.symm h23
        have hn2 : ({z1, z2} : B) ≠ {z2, z3} := fun h => by have hm : z1 ∈ ({z2, z3} : B) := h ▸ (by simp); simp only [mem_insert, mem_singleton] at hm; exact hm.elim h12 h13
        have hn3 : ({z1, z3} : B) ≠ {z2, z3} := fun h => by have hm : z1 ∈ ({z2, z3} : B) := h ▸ (by simp); simp only [mem_insert, mem_singleton] at hm; exact hm.elim h12 h13
        rw [card_insert_of_notMem (by simp [hn1, hn2]), card_pair hn3] at hQ; omega
  · -- sx = 2, tHx = 3 ⇒ H1.card = 1, ER = 0, tHnx = 0, tx ⊆ H!
    -- Only YR = 6 survives (19 + 5 = 24), where ONE z0 ∈ ZH (∈ H2) has rd M A z0 = 6 and z0 ∉ tx!
    -- Since tH = 3 is 100% used by tx, z0 has s_{z0} = 0, contradicting t13_hi4_no_rd6_sx0!
    have h32 : (3 : ℕ).choose 2 = 3 := by decide
    rw [htxH3, h32] at htHx_eq
    have hH1_1 : H1.card = 1 := by omega
    have hER0 : ER.card = 0 := by omega
    have htHnx0 : tHnx = 0 := by omega
    have hPR0 := hPR_bd.1 (by omega)
    have hYR6 : YR.card = 6 := by
      have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 ∨ YR.card = 6 := by omega
      rcases hYR_cases with h3 | h4 | h5 | h6
      · rw [h3] at hTF4; omega
      · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; omega
      · rw [h5] at hTF2; norm_num [Nat.choose] at hTF2; omega
      · exact h6
    rw [hYR6] at hTF2; norm_num [Nat.choose] at hTF2
    have hsum_pz_ge5 : 5 ≤ ∑ z ∈ ZH, pz z := by omega
    obtain ⟨z1, z2, z3, hz12, hz13, hz23, hZH_eq⟩ := card_eq_three.mp (by omega : ZH.card = 3)
    have hz1Z : z1 ∈ ZH := hZH_eq.symm ▸ by simp
    have hz2Z : z2 ∈ ZH := hZH_eq.symm ▸ by simp
    have hz3Z : z3 ∈ ZH := hZH_eq.symm ▸ by simp
    -- All 3 are H2!
    have htd_all2 : td M z1 = 2 ∧ td M z2 = 2 ∧ td M z3 = 2 := by
      have h0 : (ZH ∩ H1).card = 0 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso; have hm1 : z1 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz1Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz1Z).1).2, h1⟩⟩
          have := card_pos.mpr ⟨z1, hm1⟩; omega
        · exact h2
      · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso; have hm2 : z2 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, h1⟩⟩
          have := card_pos.mpr ⟨z2, hm2⟩; omega
        · exact h2
      · rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz3Z).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso; have hm3 : z3 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz3Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz3Z).1).2, h1⟩⟩
          have := card_pos.mpr ⟨z3, hm3⟩; omega
        · exact h2
    have hsum3_pz : ∑ z ∈ ZH, pz z = pz z1 + pz z2 + pz z3 := by
      rw [hZH_eq, sum_insert (by simp [hz12, hz13]), sum_pair hz23]; ring
    have hpt1 := hZH_pt z1 hz1Z; have hpt2 := hZH_pt z2 hz2Z; have hpt3 := hZH_pt z3 hz3Z
    -- At least one vertex z0 ∈ ZH has z0 ∉ tx (since |tx ∩ H| = 3 and x ∈ tx ⇒ |tx ∩ ZH| = 2)!
    -- Wait: every z ∈ ZH has pz z ≥ 1!
    have hpz_ge1 : 1 ≤ pz z1 ∧ 1 ≤ pz z2 ∧ 1 ≤ pz z3 := by omega
    obtain ⟨hr1, hbd1, hrm1⟩ := hz_rd_bd z1 hz1Z hpz_ge1.1
    obtain ⟨hr2, hbd2, hrm2⟩ := hz_rd_bd z2 hz2Z hpz_ge1.2.1
    obtain ⟨hr3, hbd3, hrm3⟩ := hz_rd_bd z3 hz3Z hpz_ge1.2.2
    -- Find z0 ∈ ZH \ tx! Since tHnx = 0, EVERY triple t ≠ tx has |t ∩ H| ≤ 1, so s_{z0} = 0!
    have hex_z0 : ∃ z0 ∈ ZH, z0 ∉ tx := by
      by_contra! hall
      have hsub : insert x ZH ⊆ tx ∩ H := insert_subset_iff.mpr ⟨mem_inter.mpr ⟨htx_x, hxH⟩,
        fun z hz => mem_inter.mpr ⟨hall z hz, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩⟩
      have hc' := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl), show ZH.card = 3 by omega] at hc'; omega
    obtain ⟨z0, hz0Z, hz0_ntx⟩ := hex_z0
    have hz0_sx0 : ∑ t ∈ (Triples M).filter (z0 ∈ ·), ((t ∩ H).card - 1) = 0 :=
      sum_eq_zero fun t ht => by
        have hne_tx : t ≠ tx := fun h => hz0_ntx (h ▸ (mem_filter.mp ht).2)
        have ht_nTx : t ∈ (Triples M) \ Tx := mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun h => hne_tx (mem_singleton.mp (htx_eq ▸ h))⟩
        have h0 := (single_le_sum (f := fun t => (t ∩ H).card.choose 2) (fun _ _ => Nat.zero_le _) ht_nTx).trans (le_of_eq htHnx0)
        have h3 := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (h3_triples hC t (mem_filter.mp ht).1))
        have hle1 : (t ∩ H).card ≤ 1 := by
          by_contra! hgt1
          have : 1 ≤ (t ∩ H).card.choose 2 := by interval_cases (t ∩ H).card <;> decide
          omega
        omega
    have hz0_td2 : td M z0 = 2 := by
      rw [hZH_eq] at hz0Z; simp only [mem_insert, mem_singleton] at hz0Z
      rcases hz0Z with rfl | rfl | rfl <;> [exact htd_all2.1; exact htd_all2.2.1; exact htd_all2.2.2]
    -- By t13_hi4_no_rd6_sx0, rd M A z0 ≠ 6!
    have hrz0_ne6 : rd M A z0 ≠ 6 := fun hr6 =>
      t13_hi4_no_rd6_sx0 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard (mem_erase.mp (mem_sdiff.mp hz0Z).1).2 hr6 hz0_sx0 (Or.inl hz0_td2)
    -- Wait: if rd z0 = 5, could z0 have pz = 1, rm = 1 (with an edge in A to one of the other two), or rd = 6 on one of {z1,z2,z3}?
    -- Look at the 2 other vertices {a, b} = ZH.erase z0 (both ∈ tx)!
    -- Wait: z0 has s_{z0} = 0, so NEITHER {z0, a} NOR {z0, b} lies in ANY triple!
    -- If pz z0 = 2 (rm = 0): then BOTH {z0, a} and {z0, b} cannot be in A (rm(z0)=0!), so neither can have rd = 5 (else edge_color7 forbids {z0, a} ∈ rem!),
    -- forcing BOTH a and b to have rd = 6 ⇒ pz(a) ≤ 1, pz(b) ≤ 1 ⇒ sum pz ≤ 4 < 5!
    -- If pz z0 = 1: then pz(a) = 2 AND pz(b) = 2 (sum ≥ 5!), so BOTH a and b have rd = 5 AND rm = 0!
    -- Then {z0, a} cannot be in A (rm(a) = 0!), AND rd z0 = 5, rd a = 5, pz a = 2 ⇒ edge_color7 forces {z0, a} in a triple, contradicting s_{z0} = 0!!
    have hrz0_5 : rd M A z0 = 5 := by
      rw [hZH_eq] at hz0Z; simp only [mem_insert, mem_singleton] at hz0Z
      rcases hz0Z with rfl | rfl | rfl <;> [rcases hr1 with h | h; rcases hr2 with h | h; rcases hr3 with h | h] <;> omega
    obtain ⟨a, b, hab, her_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hz0Z]; omega : (ZH.erase z0).card = 2)
    have haZ : a ∈ ZH := (mem_erase.mp (her_eq.symm ▸ mem_insert_self a {b})).2
    have hbZ : b ∈ ZH := (mem_erase.mp (her_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have haz0 : a ≠ z0 := (mem_erase.mp (her_eq.symm ▸ mem_insert_self a {b})).1
    have hbz0 : b ≠ z0 := (mem_erase.mp (her_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).1
    have hZH_eq' : ZH = {z0, a, b} := by
      have := insert_erase hz0Z; rw [her_eq] at this; exact this.symm
    have hsum_pz' : pz z0 + pz a + pz b ≥ 5 := by
      rw [hZH_eq', sum_insert (by simp [haz0.symm, hbz0.symm]), sum_pair hab] at hsum_pz_ge5; omega
    have hno_tr (w : V) (hwZ : w ∈ ZH) (hwne : w ≠ z0) : ¬ ∃ t ∈ Triples M, z0 ∈ t ∧ w ∈ t := fun ⟨t, ht, hz0t, hwt⟩ => by
      have h0 := (single_le_sum (f := fun t => (t ∩ H).card - 1) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨ht, hz0t⟩)).trans (le_of_eq hz0_sx0)
      have hsub : ({z0, w} : B) ⊆ t ∩ H := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> [exact mem_inter.mpr ⟨hz0t, (mem_erase.mp (mem_sdiff.mp hz0Z).1).2⟩;
                                      exact mem_inter.mpr ⟨hwt, (mem_erase.mp (mem_sdiff.mp hwZ).1).2⟩]
      have hc2 := card_le_card hsub; rw [card_pair hwne.symm] at hc2; omega
    have htd_a : td M a = 2 := by rw [hZH_eq] at haZ; simp only [mem_insert, mem_singleton] at haZ; rcases haZ with rfl | rfl | rfl <;> [exact htd_all2.1; exact htd_all2.2.1; exact htd_all2.2.2]
    have htd_b : td M b = 2 := by rw [hZH_eq] at hbZ; simp only [mem_insert, mem_singleton] at hbZ; rcases hbZ with rfl | rfl | rfl <;> [exact htd_all2.1; exact htd_all2.2.1; exact htd_all2.2.2]
    have hpta := hZH_pt a haZ; have hptb := hZH_pt b hbZ; have hpt0 := hZH_pt z0 hz0Z
    obtain ⟨hra, hbda, hrma⟩ := hz_rd_bd a haZ (by omega)
    obtain ⟨hrb, hbdb, hrmb⟩ := hz_rd_bd b hbZ (by omega)
    obtain ⟨_, hbd0, hrm0⟩ := hz_rd_bd z0 hz0Z (by omega)
    have hpa7 : pd M a = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp haZ).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have hpb7 : pd M b = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hbZ).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have hp07 : pd M z0 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz0Z).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    by_cases hpz0_2 : pz z0 = 2
    · have hnoA_a : ¬ ∃ j, (({z0, a} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrm0 a (mem_erase.mpr ⟨haz0, haZ⟩) ⟨j, hjA⟩; omega
      have hnoA_b : ¬ ∃ j, (({z0, b} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrm0 b (mem_erase.mpr ⟨hbz0, hbZ⟩) ⟨j, hjA⟩; omega
      have hra6 : rd M A a = 6 := by
        rcases hra with h5 | h6
        · exact absurd (hpair_in_triple z0 a hz0Z haZ haz0.symm (Or.inl hz0_td2) hnoA_a (Or.inl ⟨hrz0_5, h5, Or.inl (by omega)⟩)) (hno_tr a haZ haz0)
        · exact h6
      have hrb6 : rd M A b = 6 := by
        rcases hrb with h5 | h6
        · exact absurd (hpair_in_triple z0 b hz0Z hbZ hbz0.symm (Or.inl hz0_td2) hnoA_b (Or.inl ⟨hrz0_5, h5, Or.inl (by omega)⟩)) (hno_tr b hbZ hbz0)
        · exact h6
      omega
    · have hpza2 : pz a = 2 := by omega
      have hra5 : rd M A a = 5 := by rcases hra with h | h <;> omega
      have hnoA_a : ¬ ∃ j, (({z0, a} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrma z0 (mem_erase.mpr ⟨haz0.symm, hz0Z⟩) ⟨j, by rw [pair_comm]; exact hjA⟩; omega
      exact hno_tr a haZ haz0 (hpair_in_triple z0 a hz0Z haZ haz0.symm (Or.inl hz0_td2) hnoA_a (Or.inl ⟨hrz0_5, hra5, Or.inr (by omega)⟩))


set_option maxHeartbeats 1600000 in
private lemma cert_13_hi4_deg5_H2_P12 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hrx6 : rd M A x = 6) (htx2 : td M x = 2) (hpx7 : pd M x = 7)
    (htHx_le2 : ∑ t ∈ (Triples M).filter (x ∈ ·), (t ∩ high M).card.choose 2 ≤ 2) : False := by
  let H := high M
  let H1 := H.filter fun v => td M v = 1
  let R := (univ : B) \ H
  let ER := (Pairs M).filter fun e => e ⊆ R
  let tH := ∑ t ∈ Triples M, (t ∩ H).card.choose 2
  obtain ⟨hH1_pos, hsum_H, hmast⟩ := t1314_master_bound hC h8 hex8
  change 1 ≤ H1.card at hH1_pos
  change ∑ v ∈ H, td M v = 2 * H.card - H1.card at hsum_H
  change 3 * (Triples M).card + ER.card + tH ≤ (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card at hmast
  have hH4 : H.card = 4 := hhi4
  rw [h13, hH4] at hmast
  have h82 : (12 - 4 : ℕ).choose 2 = 28 := by decide
  rw [h82] at hmast
  have hH1_le2 : H1.card ≤ 2 := by omega
  have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi4]
  obtain ⟨hxH, hFx4, hP_prop, hinc⟩ := deg6_incidence_split hC h8 hc hpaired hA hm hcard hrx6
  let Y := nb (remaining M A) x; let YR := Y ∩ R; let YH := Y ∩ H
  let ZH := (H.erase x) \ YH; let Fx := (univ : Finset I) \ used c A x
  let TF := (Triples M).attach.filter fun T => c T ∈ Fx
  let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
  let Tx := (Triples M).filter (x ∈ ·)
  let CovR := Tx.biUnion fun t => t ∩ R
  let freeR := (R \ YR) \ CovR
  let sx := ∑ t ∈ Tx, ((t ∩ H).card - 1)
  let tHx := ∑ t ∈ Tx, (t ∩ H).card.choose 2
  let tHnx := ∑ t ∈ (Triples M) \ Tx, (t ∩ H).card.choose 2
  let xhit (z : V) : ℕ := if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0
  let pz (z : V) : ℕ := (P.filter fun p => z ∈ p.1).card
  change 24 ≤ (∑ T ∈ TF, (T.1 ∩ YR).card) + (∑ T ∈ TF, (T.1 ∩ YH).card) +
      (∑ z ∈ ZH, pz z) + (∑ z ∈ R \ YR, pz z) at hinc
  have htH_sp : tHnx + tHx = tH := sum_sdiff (filter_subset _ _)
  have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
  have hY_sp : YR.card + YH.card = 6 := by
    have hd : Disjoint YR YH := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hu : YR ∪ YH = Y := by ext w; simp only [YR, YH, R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hd, hu, hY6]
  have hYH_sub : YH ⊆ H.erase x := fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, (mem_inter.mp hw).2⟩
  have hZH_c : ZH.card + YH.card = 3 := by
    have := card_sdiff_add_card_eq_card hYH_sub; rw [card_erase_of_mem hxH, hhi4] at this; exact this
  obtain ⟨hCov_sub, hCov_dj, hCov_c, htHx_ge_sx⟩ := cov_R_of_x hC (A := A) x hxH
  change CovR.card + sx = 2 * td M x at hCov_c
  change sx ≤ tHx at htHx_ge_sx
  have hYR_le : YR.card + CovR.card ≤ 8 := by
    have hu := card_le_card (union_subset (inter_subset_right : YR ⊆ R) hCov_sub)
    rw [card_union_of_disjoint (hCov_dj.symm.mono inter_subset_left Subset.rfl), hR8] at hu
    change YR.card + CovR.card ≤ 8 at hu; omega
  have hfree_c : freeR.card = 8 - YR.card - CovR.card := by
    have hsub1 : CovR ⊆ R \ YR := fun w hw => mem_sdiff.mpr ⟨hCov_sub hw, fun h => disjoint_left.mp hCov_dj hw (mem_inter.mp h).1⟩
    rw [card_sdiff_of_subset hsub1, card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8]
  obtain ⟨hTF8, hTF2, hTF4⟩ := tf_yr_bound hC hc hpaired Fx hFx4 YR
  change TF.card ≤ 8 at hTF8
  change 2 * (∑ T ∈ TF, (T.1 ∩ YR).card) ≤ 3 * TF.card + YR.card.choose 2 at hTF2
  change ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 4 * YR.card at hTF4
  have hTF_YH : ∑ T ∈ TF, (T.1 ∩ YH).card ≤ ∑ y ∈ YH, td M y := by
    rw [sum_inter_incidences TF YH (fun T => T.1)]
    refine sum_le_sum fun y _ => ?_
    rw [← ti_card (M := M) y]
    exact card_le_card fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩
  have hdrop := x_absorbed_drop hC hA hxH
  change ac A x = (∑ z ∈ ZH, xhit z) + (∑ z ∈ freeR, xhit z) at hdrop
  have hfree_xhit : ∑ z ∈ freeR, xhit z ≤ freeR.card := by
    calc _ ≤ ∑ _z ∈ freeR, 1 := sum_le_sum fun _ _ => by dsimp [xhit]; split_ifs <;> omega
      _ = freeR.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hZH_pt := degP_ZH_bound hC h8 hA hm hrx6
  change ∀ z ∈ ZH, pz z + xhit z ≤ 4 - td M z at hZH_pt
  have hZH_bd : (∑ z ∈ ZH, pz z) + (∑ z ∈ ZH, xhit z) ≤ ∑ z ∈ ZH, (4 - td M z) := by
    rw [← sum_add_distrib]; exact sum_le_sum hZH_pt
  -- Exact pz + xhit + room ≤ ac A z = pd M z - rd M A z for each z ∈ ZH with pz z ≥ 1!
  have hPR_bd := sum_degP_R_bound hC h8 hA hm hxH hrx6 (by omega)
  change (ER.card ≤ 1 → ∑ z ∈ R \ YR, pz z = 0) ∧
      (ER.card = 2 → ∑ z ∈ R \ YR, pz z ≤ if 1 ≤ freeR.card then 1 else 0) ∧
      (ER.card = 3 → ∑ z ∈ R \ YR, pz z ≤ if 3 ≤ freeR.card then 3 else if 1 ≤ freeR.card then 2 else 1) at hPR_bd
  have hrac := rd_add_ac hA x
  -- Express ∑_{y ∈ YH} td M y and ∑_{z ∈ ZH} (4 - td M z) via H1!
  have hsum_YH_eq : ∑ y ∈ YH, td M y = 2 * YH.card - (YH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : YH ∩ H1 ⊆ YH) (f := fun y => td M y)
    have h1 : ∑ y ∈ YH ∩ H1, td M y = (YH ∩ H1).card := by
      calc _ = ∑ _y ∈ YH ∩ H1, 1 := sum_congr rfl fun y hy => (mem_filter.mp (mem_inter.mp hy).2).2
        _ = (YH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ y ∈ YH \ (YH ∩ H1), td M y = 2 * (YH.card - (YH ∩ H1).card) := by
      calc _ = ∑ _y ∈ YH \ (YH ∩ H1), 2 := sum_congr rfl fun y hy => by
                have hyH := (mem_inter.mp (mem_sdiff.mp hy).1).2
                rcases high_td_pd hC h8 hyH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_filter.mpr ⟨hyH, h1'⟩⟩) (mem_sdiff.mp hy).2
                · exact h2'
        _ = 2 * (YH \ (YH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (YH.card - (YH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : YH ∩ H1 ⊆ YH); omega
  have hsum_ZH_eq : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card + (ZH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : ZH ∩ H1 ⊆ ZH) (f := fun z => 4 - td M z)
    have h1 : ∑ z ∈ ZH ∩ H1, (4 - td M z) = 3 * (ZH ∩ H1).card := by
      calc _ = ∑ _z ∈ ZH ∩ H1, 3 := sum_congr rfl fun z hz => by have := (mem_filter.mp (mem_inter.mp hz).2).2; omega
        _ = 3 * (ZH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ z ∈ ZH \ (ZH ∩ H1), (4 - td M z) = 2 * (ZH.card - (ZH ∩ H1).card) := by
      calc _ = ∑ _z ∈ ZH \ (ZH ∩ H1), 2 := sum_congr rfl fun z hz => by
                have hzH := (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).2
                rcases high_td_pd hC h8 hzH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hz).1, mem_filter.mpr ⟨hzH, h1'⟩⟩) (mem_sdiff.mp hz).2
                · omega
        _ = 2 * (ZH \ (ZH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (ZH.card - (ZH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : ZH ∩ H1 ⊆ ZH); omega
  have hH1_sp : (YH ∩ H1).card + (ZH ∩ H1).card + (if td M x = 1 then 1 else 0) = H1.card := by
    have hdj : Disjoint (YH ∩ H1) (ZH ∩ H1) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hu : (YH ∩ H1) ∪ (ZH ∩ H1) = H1.erase x := by
      ext w; simp only [mem_union, mem_inter, mem_erase, ZH, YH, H1, mem_sdiff, mem_filter]
      constructor
      · rintro (⟨⟨hwY, hwH⟩, _, hw1⟩ | ⟨⟨⟨hwnx, hwH⟩, _⟩, _, hw1⟩)
        · exact ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwY)).1).symm, hwH, hw1⟩
        · exact ⟨hwnx, hwH, hw1⟩
      · rintro ⟨hwnx, hwH, hw1⟩
        by_cases hwY : w ∈ Y
        · exact Or.inl ⟨⟨hwY, hwH⟩, hwH, hw1⟩
        · exact Or.inr ⟨⟨⟨hwnx, hwH⟩, fun h => hwY h.1⟩, hwH, hw1⟩
    have hc' : (YH ∩ H1).card + (ZH ∩ H1).card = (H1.erase x).card := by rw [← card_union_of_disjoint hdj, hu]
    by_cases hx1 : td M x = 1
    · have hx1' : x ∈ H1 := mem_filter.mpr ⟨hxH, hx1⟩
      rw [if_pos hx1, hc', card_erase_of_mem hx1']; omega
    · have hxn1 : x ∉ H1 := fun h => hx1 (mem_filter.mp h).2
      rw [if_neg hx1, hc', erase_eq_of_notMem hxn1]; omega
  -- Helper: if z ∈ ZH has pz z ≥ 1, then rd M A z ∈ {5, 6}, and pz z + xhit z ≤ (pd M z - rd M A z)!
  have hz_rd_bd (z : V) (hz : z ∈ ZH) (hpz1 : 1 ≤ pz z) :
      (rd M A z = 5 ∨ rd M A z = 6) ∧ pz z + xhit z ≤ pd M z - rd M A z ∧
      (∀ w ∈ ZH.erase z, (∃ j, (({z, w} : B), j) ∈ A) → pz z + xhit z + 1 ≤ pd M z - rd M A z) := by
    obtain ⟨p0, hp0m⟩ := card_pos.mp hpz1
    obtain ⟨hp0P, hzp0⟩ := mem_filter.mp hp0m
    obtain ⟨_, y0, hy0Y, z', _, hp01, hrz'⟩ := hP_prop p0 hp0P
    have hzz' : z = z' := by
      have : z ∈ ({y0, z'} : B) := hp01 ▸ hzp0; simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h ▸ hy0Y, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
    subst hzz'
    have hrz6 : rd M A z ≤ 6 := degree_six_bound hC h8 hc hpaired hA hm hcard z
    have hracz := rd_add_ac hA z
    have hPsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have hbd1 : pz z + xhit z ≤ ac A z := by
      dsimp [xhit, pz]
      split_ifs with hxh
      · obtain ⟨ix, hixA⟩ := hxh
        have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h =>
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
        have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩)
        rw [card_insert_of_notMem hnotP] at hc'; exact hc'
      · exact card_le_card hPsub
    refine ⟨by omega, by omega, fun w hw ⟨jw, hjwA⟩ => ?_⟩
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hw_nY : w ∉ Y := fun h => (mem_sdiff.mp (mem_erase.mp hw).2).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2⟩)
    have hwx : w ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).1
    have hzw_nP : (({z, w} : B), jw) ∉ P.filter (fun p => z ∈ p.1) := fun h => by
      obtain ⟨_, y1, hy1Y, _, _, h1, _⟩ := hP_prop _ (mem_filter.mp h).1
      dsimp at h1
      have : y1 ∈ ({z, w} : B) := by rw [h1]; simp
      simp only [mem_insert, mem_singleton] at this
      exact this.elim (fun he => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨he ▸ hy1Y, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩))
        (fun he => hw_nY (he ▸ hy1Y))
    dsimp [xhit, pz]
    split_ifs with hxh
    · obtain ⟨ix, hixA⟩ := hxh
      have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h =>
        (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
      have hne_xw : (({z, w} : B), jw) ≠ (({x, z} : B), ix) := fun h => by
        have h1 : ({z, w} : B) = {x, z} := congrArg Prod.fst h
        have : w ∈ ({x, z} : B) := by rw [← h1]; simp
        simp only [mem_insert, mem_singleton] at this; exact this.elim hwx hwz
      have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hjwA, by simp⟩,
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩⟩)
      rw [card_insert_of_notMem (by simp [hne_xw, hzw_nP]), card_insert_of_notMem hnotP] at hc'
      change (P.filter fun p => z ∈ p.1).card + 1 + 1 ≤ ac A z at hc'; omega
    · have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hjwA, by simp⟩, hPsub⟩)
      rw [card_insert_of_notMem hzw_nP] at hc'; change (P.filter fun p => z ∈ p.1).card + 1 ≤ ac A z at hc'; omega
  -- Helper: pairwise constraint on {z1, z2} ⊆ ZH!
  -- If z1 ≠ z2 ∈ ZH, at least one in H2, no ({z1,z2},j) ∈ A, AND either (rd z1 = 5 ∧ rd z2 = 5 ∧ (pz z1 ≥ 2 ∨ pz z2 ≥ 2))
  -- OR (rd z1 = 6 ∧ rd z2 = 6), then ∃ t ∈ Triples M, z1 ∈ t ∧ z2 ∈ t!
  have hpair_in_triple (z1 z2 : V) (hz1 : z1 ∈ ZH) (hz2 : z2 ∈ ZH) (h12 : z1 ≠ z2)
      (hH2_one : td M z1 = 2 ∨ td M z2 = 2)
      (hnoA : ¬ ∃ j, (({z1, z2} : B), j) ∈ A)
      (hforb : (rd M A z1 = 5 ∧ rd M A z2 = 5 ∧ (2 ≤ pz z1 ∨ 2 ≤ pz z2)) ∨ (rd M A z1 = 6 ∧ rd M A z2 = 6)) :
      ∃ t ∈ Triples M, z1 ∈ t ∧ z2 ∈ t := by
    have hnot_rem : ({z1, z2} : B) ∉ remaining M A := fun hrem => by
      rcases hforb with ⟨hr1, hr2, hp2⟩ | ⟨hr1, hr2⟩
      · have hz1x : z1 ≠ x := (mem_erase.mp (mem_sdiff.mp hz1).1).1
        have hz2x : z2 ≠ x := (mem_erase.mp (mem_sdiff.mp hz2).1).1
        have hz1nY : z1 ∉ Y := fun h => (mem_sdiff.mp hz1).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz1).1).2⟩)
        have hz2nY : z2 ∉ Y := fun h => (mem_sdiff.mp hz2).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz2).1).2⟩)
        have hP_sub : P ⊆ A := filter_subset _ _
        have hP_F : ∀ p ∈ P, p.2 ∉ used c A x := fun p hp => (mem_sdiff.mp (mem_filter.mp hp).2.1).2
        rcases hp2 with hp1 | hp2'
        · have hPY : ∀ p ∈ P, z1 ∈ p.1 → ∃ y ∈ Y, p.1 = {y, z1} := fun p hp hz1p => by
            obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hP_prop p hp
            have hmem : z1 ∈ ({y, z'} : B) := hp1' ▸ hz1p
            have hzz' : z1 = z' := (mem_insert.mp hmem).resolve_left (fun h => hz1nY (h ▸ hyY)) |> mem_singleton.mp
            exact ⟨y, hyY, hzz' ▸ hp1'⟩
          have := edge_color7 hC h8 hc hA hm hcard hrx6 hr1 hr2 hz1x hz2x hrem P hP_sub hP_F hPY hz1nY hz2nY
          change pz z1 ≤ 1 at this; omega
        · have hPY : ∀ p ∈ P, z2 ∈ p.1 → ∃ y ∈ Y, p.1 = {y, z2} := fun p hp hz2p => by
            obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hP_prop p hp
            have hmem : z2 ∈ ({y, z'} : B) := hp1' ▸ hz2p
            have hzz' : z2 = z' := (mem_insert.mp hmem).resolve_left (fun h => hz2nY (h ▸ hyY)) |> mem_singleton.mp
            exact ⟨y, hyY, hzz' ▸ hp1'⟩
          have := edge_color7 hC h8 hc hA hm hcard hrx6 hr2 hr1 hz2x hz1x (by rw [pair_comm]; exact hrem) P hP_sub hP_F hPY hz2nY hz1nY
          change pz z2 ≤ 1 at this; omega
      · have hcov := no_add hA hm hcard (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
        have hu1 := load_bound_nine hC h8 hc hA z1; have hu2 := load_bound_nine hC h8 hc hA z2
        have hle := card_union_le (used c A z1) (used c A z2)
        rw [hcov, card_univ, Fintype.card_fin] at hle; omega
    have hnotP : ({z1, z2} : B) ∉ Pairs M := fun hP => by
      have himg : ({z1, z2} : B) ∈ A.image Prod.fst := by by_contra hni; exact hnot_rem (mem_sdiff.mpr ⟨hP, hni⟩)
      obtain ⟨⟨e, j⟩, hjA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq; exact hnoA ⟨j, he_eq ▸ hjA⟩
    rcases hH2_one with h1 | h2
    · have hp7 : pd M z1 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      exact t1314_exact_cover hC (by omega : 2 * td M z1 + pd M z1 = 11) h12.symm hnotP
    · have hp7 : pd M z2 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      obtain ⟨t, ht, h2t, h1t⟩ := t1314_exact_cover hC (by omega : 2 * td M z2 + pd M z2 = 11) h12 (by rw [pair_comm]; exact hnotP)
      exact ⟨t, ht, h1t, h2t⟩
  -- Helper: if ∃ t ∈ Triples M with z1, z2 ∈ t (for z1, z2 ∈ ZH), that pair contributes to (pairs of H \ {x} covered by triples),
  -- whose total is ≤ tHnx + (Tx.filter (fun t => (t ∩ H).card = 3)).card!
  -- Even simpler: let Hnx := H.erase x; the set of 2-subsets of Hnx covered by triples has card
  --   ≤ tHnx + (Tx.filter (fun t => (t ∩ H).card = 3)).card!
  have hHnx_pairs_bd (Q : Finset B) (hQ_sub : Q ⊆ (H.erase x).powersetCard 2)
      (hQ_cov : ∀ e ∈ Q, ∃ t ∈ Triples M, e ⊆ t) :
      Q.card ≤ tHnx + (Tx.filter fun t => (t ∩ H).card = 3).card := by
    have hsub : Q ⊆ ((Triples M) \ Tx).biUnion (fun t => (t ∩ H).powersetCard 2) ∪
        (Tx.filter fun t => (t ∩ H).card = 3).biUnion (fun t => (t ∩ H.erase x).powersetCard 2) := by
      intro e he
      obtain ⟨t, ht, het⟩ := hQ_cov e he
      have heH : e ⊆ H := (mem_powersetCard.mp (hQ_sub he)).1.trans (erase_subset _ _)
      have he2 : e.card = 2 := (mem_powersetCard.mp (hQ_sub he)).2
      by_cases hxt : x ∈ t
      · refine mem_union_right _ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hxt⟩, ?_⟩,
          mem_powersetCard.mpr ⟨subset_inter het (mem_powersetCard.mp (hQ_sub he)).1, he2⟩⟩)
        have hxn : x ∉ e := fun hx => (mem_erase.mp ((mem_powersetCard.mp (hQ_sub he)).1 hx)).1 rfl
        have hsub3 : insert x e ⊆ t ∩ H := insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hxt, hxH⟩, subset_inter het heH⟩
        have hc3 := card_le_card hsub3; rw [card_insert_of_notMem hxn, he2] at hc3
        have hle3 := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (h3_triples hC t ht)); omega
      · exact mem_union_left _ (mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨ht, fun h => hxt (mem_filter.mp h).2⟩,
          mem_powersetCard.mpr ⟨subset_inter het heH, he2⟩⟩)
    calc Q.card ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ (∑ t ∈ (Triples M) \ Tx, ((t ∩ H).powersetCard 2).card) +
          ∑ t ∈ Tx.filter (fun t => (t ∩ H).card = 3), ((t ∩ H.erase x).powersetCard 2).card :=
          Nat.add_le_add card_biUnion_le card_biUnion_le
      _ = tHnx + (Tx.filter fun t => (t ∩ H).card = 3).card := by
          congr 1
          · exact sum_congr rfl fun t _ => card_powersetCard 2 (t ∩ H)
          · calc _ = ∑ _t ∈ Tx.filter (fun t => (t ∩ H).card = 3), 1 := sum_congr rfl fun t ht => by
                      have h3 : (t ∩ H).card = 3 := (mem_filter.mp ht).2
                      have hxt : x ∈ t := (mem_filter.mp (mem_filter.mp ht).1).2
                      have heq : t ∩ H.erase x = (t ∩ H).erase x := by ext w; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
                      rw [card_powersetCard, heq, card_erase_of_mem (mem_inter.mpr ⟨hxt, hxH⟩), h3]; decide
              _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  -- Now split cleanly on x ∈ H1 vs x ∈ H2!
  rw [if_neg (by omega : td M x ≠ 1)] at hH1_sp
  obtain ⟨ta, tb, htab, hTx_eq⟩ := card_eq_two.mp (by exact htx2 : Tx.card = 2)
  have hta_Tx : ta ∈ Tx := hTx_eq.symm ▸ mem_insert_self ta {tb}
  have htb_Tx : tb ∈ Tx := hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb)
  have htaM : ta ∈ Triples M := (mem_filter.mp hta_Tx).1
  have htbM : tb ∈ Triples M := (mem_filter.mp htb_Tx).1
  have hta_x : x ∈ ta := (mem_filter.mp hta_Tx).2
  have htb_x : x ∈ tb := (mem_filter.mp htb_Tx).2
  have hsx_eq : sx = ((ta ∩ H).card - 1) + ((tb ∩ H).card - 1) := by dsimp [sx]; rw [hTx_eq, sum_pair htab]
  have htHx_eq : tHx = (ta ∩ H).card.choose 2 + (tb ∩ H).card.choose 2 := by dsimp [tHx]; rw [hTx_eq, sum_pair htab]
  have hta_bd : 1 ≤ (ta ∩ H).card ∧ (ta ∩ H).card ≤ 3 :=
    ⟨card_pos.mpr ⟨x, mem_inter.mpr ⟨hta_x, hxH⟩⟩, (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC ta htaM))⟩
  have htb_bd : 1 ≤ (tb ∩ H).card ∧ (tb ∩ H).card ≤ 3 :=
    ⟨card_pos.mpr ⟨x, mem_inter.mpr ⟨htb_x, hxH⟩⟩, (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC tb htbM))⟩
  -- Notice: if sx = 0, killed by Step 1 (`t13_hi4_no_rd6_sx0`)!
  by_cases hsx0 : sx = 0
  · exact t13_hi4_no_rd6_sx0 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard hxH hrx6 hsx0 (Or.inl htx2)
  -- Also for x ∈ H2 (2*td x + pd x = 11), every z ∈ ZH with xhit z = 0 must lie in CovH(x) (size sx)!
  let CovH := Tx.biUnion fun t => (t ∩ H).erase x
  have hCovH_c : CovH.card = sx := by
    have hpw : (Tx : Set B).PairwiseDisjoint fun t => (t ∩ H).erase x := fun t1 ht1 t2 ht2 h12 => by
      rw [Function.onFun, disjoint_left]; intro w h1 h2
      have hsub : ({x, w} : B) ⊆ t1 ∩ t2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp h1).2).1, (mem_inter.mp (mem_erase.mp h2).2).1⟩
      have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
      rw [card_pair (mem_erase.mp h1).1.symm] at hc'; omega
    dsimp [CovH, sx]; rw [card_biUnion hpw]
    exact sum_congr rfl fun t ht => card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hxH⟩)
  have hnon_xhit_sub : (ZH.filter fun z => xhit z = 0) ⊆ CovH := fun z hz => by
    obtain ⟨hzZ, hxh0⟩ := mem_filter.mp hz
    have hzx : z ≠ x := (mem_erase.mp (mem_sdiff.mp hzZ).1).1
    have hznY : z ∉ Y := fun h => (mem_sdiff.mp hzZ).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hzZ).1).2⟩)
    have hnp : ({x, z} : B) ∉ Pairs M := fun hP => by
      have himg : ({x, z} : B) ∈ A.image Prod.fst := by by_contra hni; exact hznY (mem_nb.mpr (mem_sdiff.mpr ⟨hP, hni⟩))
      obtain ⟨⟨e, i⟩, hiA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq
      dsimp [xhit] at hxh0; rw [if_pos ⟨i, he_eq ▸ hiA⟩] at hxh0; omega
    obtain ⟨t, ht, hxt, hzt⟩ := t1314_exact_cover hC (by omega : 2 * td M x + pd M x = 11) hzx hnp
    exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hxt⟩, mem_erase.mpr ⟨hzx, mem_inter.mpr ⟨hzt, (mem_erase.mp (mem_sdiff.mp hzZ).1).2⟩⟩⟩
  have hxh_lb : ZH.card ≤ sx + ∑ z ∈ ZH, xhit z := by
    have hsp := card_filter_add_card_filter_not (s := ZH) (p := fun z => xhit z = 0)
    have h1 : (ZH.filter fun z => xhit z = 0).card ≤ sx := hCovH_c ▸ card_le_card hnon_xhit_sub
    have h2 : (ZH.filter fun z => ¬ xhit z = 0).card ≤ ∑ z ∈ ZH, xhit z := by
      calc _ = ∑ _z ∈ ZH.filter (fun z => ¬ xhit z = 0), 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ ZH.filter (fun z => ¬ xhit z = 0), xhit z := sum_le_sum fun z hz => by have := (mem_filter.mp hz).2; omega
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    omega
  -- Since tHx ≤ 3, the only nonzero patterns ({(ta∩H).card, (tb∩H).card}) are:
  --   (P1) {2, 1}: sx = 1, tHx = 1, CovR.card = 3, YR.card ≤ 5!
  --   (P2) {2, 2}: sx = 2, tHx = 2, CovR.card = 2, h1 = 1, ER + tHnx ≤ 1!
  --   (P3) {3, 1}: sx = 2, tHx = 3, CovR.card = 2, h1 = 1, ER = 0, tHnx = 0!
  have hpat : (sx = 1 ∧ tHx = 1 ∧ (((ta ∩ H).card = 2 ∧ (tb ∩ H).card = 1) ∨ ((ta ∩ H).card = 1 ∧ (tb ∩ H).card = 2))) ∨
              (sx = 2 ∧ tHx = 2 ∧ (ta ∩ H).card = 2 ∧ (tb ∩ H).card = 2) ∨
              (sx = 2 ∧ tHx = 3 ∧ (((ta ∩ H).card = 3 ∧ (tb ∩ H).card = 1) ∨ ((ta ∩ H).card = 1 ∧ (tb ∩ H).card = 3))) := by
    have ha1 := hta_bd.1; have ha3 := hta_bd.2; have hb1 := htb_bd.1; have hb3 := htb_bd.2
    have hle3 : tHx ≤ 3 := by omega
    interval_cases ha : (ta ∩ H).card <;> interval_cases hb : (tb ∩ H).card <;>
      norm_num [Nat.choose] at hsx_eq htHx_eq
    all_goals omega
  change tHx ≤ 2 at htHx_le2
  rcases hpat with ⟨hsx1, htHx1, h21⟩ | ⟨hsx2, htHx2, ha2, hb2⟩ | ⟨hsx2, htHx3, h31⟩
  · -- === (P1): sx = 1, tHx = 1, CovR.card = 3, YR.card ∈ {3, 4, 5}! ===
    have hPR_le : ∑ z ∈ R \ YR, pz z ≤ if ER.card ≤ 1 then 0 else if 1 ≤ freeR.card then 1 else 0 := by
      split_ifs with h1 hf
      · have := hPR_bd.1 h1; omega
      · have h2 : ER.card = 2 := by omega
        have := hPR_bd.2.1 h2; simp only [hf, ite_true] at this; exact this
      · have h2 : ER.card = 2 := by omega
        have := hPR_bd.2.1 h2; simp only [hf, ite_false] at this; exact this
    have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 := by omega
    rcases hYR_cases with h3 | h4 | h5
    · rw [h3] at hTF4 hfree_c; split_ifs at hPR_le <;> omega
    · rw [h4] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2; split_ifs at hPR_le <;> omega
    · -- YR = 5, YH = 1, ZH = 2, freeR.card = 0, xhit on ZH = 1, PR = 0!
      -- Only survives when H1.card = 2, ZH = H1 (both H1!), YH = {h3} ∈ H2, ER = 0, tHnx = 0, TF sum = 17!
      -- That's EXACTLY Case B (`t13_hi4_yr5_er0_contra`, Or.inl)!
      rw [h5] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
      have hPR0 : ∑ z ∈ R \ YR, pz z = 0 := by split_ifs at hPR_le <;> omega
      have hH1_2 : H1.card = 2 := by omega
      have hER0 : ER.card = 0 := by omega
      have htHnx0 : tHnx = 0 := by omega
      have hZH1_2 : (ZH ∩ H1).card = 2 := by omega
      have hYH1_0 : (YH ∩ H1).card = 0 := by omega
      have hTF17 : ∑ T ∈ TF, (T.1 ∩ YR).card = 17 := by omega
      have hTFYH2 : ∑ T ∈ TF, (T.1 ∩ YH).card = 2 := by omega
      have hH_inc : (∑ t ∈ Tx, (t ∩ H).card) + 2 ≥ ∑ v ∈ H, td M v - 1 := by
        rw [hTx_eq, sum_pair htab]; rcases h21 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hR3_split (t : B) (ht : t ∈ Tx) : (t ∩ (R \ YR)).card = 3 - (t ∩ H).card := by
        have hsub_R3 : t ∩ R ⊆ R \ YR := fun w hw => mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun h =>
          disjoint_left.mp hCov_dj (mem_biUnion.mpr ⟨t, ht, hw⟩) (mem_inter.mp h).1⟩
        have heq : t ∩ (R \ YR) = t ∩ R := by
          ext w; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (mem_sdiff.mp (hsub_R3 (mem_inter.mpr ⟨h1, h2⟩))).2⟩⟩
        rw [heq]
        have hsp := card_sdiff_add_card_inter t H
        have heq2 : t \ H = t ∩ R := by ext w; simp [R]
        rw [heq2, h3_triples hC t (mem_filter.mp ht).1] at hsp; omega
      refine t13_hi4_yr5_er0_contra hC h8 h13 hhi4 hc hpaired hA hxH htx2 hpx7 hrx6 h5 hTF17 hTFYH2 hH_inc (Or.inl ?_)
      rcases h21 with ⟨ha2', hb1'⟩ | ⟨ha1', hb2'⟩
      · exact ⟨by change CovR.card = 3; omega, ta, tb, hTx_eq, htab,
          by change (ta ∩ (R \ YR)).card = 1; have := hR3_split ta hta_Tx; omega,
          by change (tb ∩ (R \ YR)).card = 2; have := hR3_split tb htb_Tx; omega⟩
      · exact ⟨by change CovR.card = 3; omega, tb, ta, by change Tx = {tb, ta}; rw [hTx_eq]; exact Finset.pair_comm ta tb, htab.symm,
          by change (tb ∩ (R \ YR)).card = 1; have := hR3_split tb htb_Tx; omega,
          by change (ta ∩ (R \ YR)).card = 2; have := hR3_split ta hta_Tx; omega⟩
  · -- === (P2): sx = 2, tHx = 2, |ta ∩ H| = |tb ∩ H| = 2, CovR.card = 2, H1.card = 1, ER + tHnx ≤ 1! ===
    have hH1_1 : H1.card = 1 := by omega
    have hPR0 : ∑ z ∈ R \ YR, pz z = 0 := hPR_bd.1 (by omega)
    have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 ∨ YR.card = 6 := by omega
    rcases hYR_cases with h3 | h4 | h5 | h6
    · rw [h3] at hTF4; omega
    · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; omega
    · -- YR = 5, YH = 1, ZH = 2: Line 2! Forces ZH = {v8, z2} with xhit=0 on BOTH (so v8 ∈ CovH!),
      -- rd=5, rm=0 on BOTH, pz(v8)=3, pz(z2)=2, so hpair_in_triple gives t3 with v8, z2 ∈ t3!
      -- Since v8 ∈ CovH ⊆ ta ∪ tb and td M v8 = 1, t3 = ta or t3 = tb, forcing |t3 ∩ H| ≥ 3, contradicting ha2, hb2!!
      rw [h5] at hTF2; norm_num [Nat.choose] at hTF2
      have hZH1_1 : (ZH ∩ H1).card = 1 := by omega
      have hxh0_sum : ∑ z ∈ ZH, xhit z = 0 := by omega
      have hsum_pz5 : ∑ z ∈ ZH, pz z = 5 := by omega
      obtain ⟨v8, hv8_eq⟩ := card_eq_one.mp hZH1_1
      have hv8_mem : v8 ∈ ZH ∩ H1 := hv8_eq.symm ▸ mem_singleton_self v8
      have hv8Z : v8 ∈ ZH := (mem_inter.mp hv8_mem).1
      have hv8_td1 : td M v8 = 1 := (mem_filter.mp (mem_inter.mp hv8_mem).2).2
      have hv8_pd8 : pd M v8 = 8 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hv8Z).1).2 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      obtain ⟨z2, hz2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hv8Z]; omega : (ZH.erase v8).card = 1)
      have hz2Z : z2 ∈ ZH := (mem_erase.mp (hz2_eq ▸ mem_singleton_self z2)).2
      have hz2v8 : z2 ≠ v8 := (mem_erase.mp (hz2_eq ▸ mem_singleton_self z2)).1
      have hZH_eq : ZH = {v8, z2} := by have := insert_erase hv8Z; rw [hz2_eq] at this; exact this.symm
      have hz2_td2 : td M z2 = 2 ∧ pd M z2 = 7 := by
        rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h1, _⟩ | ⟨h2, h7⟩
        · exfalso; have : z2 ∈ ZH ∩ H1 := mem_inter.mpr ⟨hz2Z, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz2Z).1).2, h1⟩⟩
          rw [hv8_eq, mem_singleton] at this; exact hz2v8 this
        · exact ⟨h2, h7⟩
      rw [hZH_eq, sum_pair hz2v8.symm] at hxh0_sum hsum_pz5
      have hpt1 := hZH_pt v8 hv8Z; have hpt2 := hZH_pt z2 hz2Z
      have hpz1 : pz v8 = 3 := by omega
      have hpz2 : pz z2 = 2 := by omega
      obtain ⟨hr1, hbd1, hrm1⟩ := hz_rd_bd v8 hv8Z (by omega)
      obtain ⟨hr2, hbd2, _⟩ := hz_rd_bd z2 hz2Z (by omega)
      have hr1_5 : rd M A v8 = 5 := by rcases hr1 with h | h <;> omega
      have hr2_5 : rd M A z2 = 5 := by rcases hr2 with h | h <;> omega
      have hnoA : ¬ ∃ j, (({v8, z2} : B), j) ∈ A := fun ⟨j, hjA⟩ => by
        have := hrm1 z2 (mem_erase.mpr ⟨hz2v8, hz2Z⟩) ⟨j, hjA⟩; omega
      obtain ⟨t3, ht3M, hv8_t3, hz2_t3⟩ := hpair_in_triple v8 z2 hv8Z hz2Z hz2v8.symm (Or.inr hz2_td2.1) hnoA (Or.inl ⟨hr1_5, hr2_5, by omega⟩)
      -- v8 has xhit v8 = 0 ⇒ v8 ∈ CovH ⇒ ∃ t0 ∈ Tx, v8 ∈ t0!
      have hv8_CovH : v8 ∈ CovH := hnon_xhit_sub (mem_filter.mpr ⟨hv8Z, by omega⟩)
      obtain ⟨t0, ht0x, hv8_t0⟩ := mem_biUnion.mp hv8_CovH
      have ht0M : t0 ∈ Triples M := (mem_filter.mp ht0x).1
      have hv8_in_t0 : v8 ∈ t0 := (mem_inter.mp (mem_erase.mp hv8_t0).2).1
      -- Since td M v8 = 1, t3 = t0!
      have ht3_eq : t3 = t0 := by
        have h1 : t3 ∈ (Triples M).filter (v8 ∈ ·) := mem_filter.mpr ⟨ht3M, hv8_t3⟩
        have h2 : t0 ∈ (Triples M).filter (v8 ∈ ·) := mem_filter.mpr ⟨ht0M, hv8_in_t0⟩
        exact card_le_one.mp (by change td M v8 ≤ 1; omega) t3 h1 t0 h2
      -- Then {x, v8, z2} ⊆ t0 ∩ H ⇒ |t0 ∩ H| ≥ 3, contradicting ha2, hb2!
      have hsub3 : ({x, v8, z2} : B) ⊆ t0 ∩ H := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_inter.mpr ⟨(mem_filter.mp ht0x).2, hxH⟩,
               mem_inter.mpr ⟨hv8_in_t0, (mem_erase.mp (mem_sdiff.mp hv8Z).1).2⟩,
               mem_inter.mpr ⟨ht3_eq ▸ hz2_t3, (mem_erase.mp (mem_sdiff.mp hz2Z).1).2⟩⟩
      have hc3 := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hv8Z).1).1.symm, (mem_erase.mp (mem_sdiff.mp hz2Z).1).1.symm]),
          card_pair hz2v8.symm] at hc3
      rw [hTx_eq] at ht0x; simp only [mem_insert, mem_singleton] at ht0x
      rcases ht0x with rfl | rfl <;> omega
    · -- YR = 6, YH = 0, ZH = 3, freeR.card = 0, xhit on ZH = 1, sum pz ≥ 5, ER + tHnx ≤ 1!
      -- Lines 3, 4, 5, 6! Unified 15-line proof:
      -- 1. Since xhit on ZH = 1, sum(4 - td) = 7, sum pz + xhit ≥ 6, so slack on ZH ≤ 1!
      -- 2. If all 3 have rd = 5: then slack = 1 allows at most ONE edge in A inside ZH, so at least 2 pairs of ZH are forbidden in rem and A (≥ 2 > tHnx ≤ 1)!
      --    Wait: let's check directly: EVERY z with pz ≥ 1 has rd ∈ {5, 6}, and rd = 6 costs 1 unit of slack!
      --    Since total slack ≤ 1:
      --    - Either ZERO vertices have rd = 6 (all 3 have rd = 5, at most 1 edge in A inside ZH, and at least 2 have pz ≥ 2 ⇒ at least 2 pairs of ZH in triples > tHnx ≤ 1!).
      --    - Or EXACTLY ONE vertex z0 has rd = 6 (slack 1 used up ⇒ ALL 3 have rm = 0, sum pz = 5, ∑_{TF} |T ∩ YR| = 19, |TF| = 8,
      --      so EVERY T ∈ TF has |T ∩ YR| ≥ 2 ⇒ |T ∩ H| ≤ 1!), AND the other two z1, z2 have rd = 5, rm = 0, pz(z1)+pz(z2) ≥ 3 ⇒
      --      {z1, z2} lies in a triple t3 ∈ Triples M \ Tx (so tHnx = 1, ER = 0!), AND c(t3) ∈ used c A x!
      --      Then c(t3) ∈ used c A z0 ∩ used c A z1 (or z2), forcing {z0, z1} (or {z0, z2}) NOT in rem, NOT in A (rm=0),
      --      hence in a 2nd triple outside Tx, contradicting tHnx = 1!!
      rw [h6] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
      have hxh_eq1 : ∑ z ∈ ZH, xhit z = 1 := by omega
      have hsum_pz_ge5 : 5 ≤ ∑ z ∈ ZH, pz z := by omega
      have hTx3_0 : (Tx.filter fun t => (t ∩ H).card = 3).card = 0 :=
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
          have ht' : t ∈ ({ta, tb} : Finset B) := hTx_eq ▸ (mem_filter.mp ht).1
          have := (mem_filter.mp ht).2; simp only [mem_insert, mem_singleton] at ht'
          rcases ht' with rfl | rfl <;> omega)
      obtain ⟨z1, z2, z3, h12, h13, h23, hZH_eq⟩ := card_eq_three.mp (by omega : ZH.card = 3)
      have hz1Z : z1 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz2Z : z2 ∈ ZH := hZH_eq.symm ▸ by simp
      have hz3Z : z3 ∈ ZH := hZH_eq.symm ▸ by simp
      have hsum3_pz : ∑ z ∈ ZH, pz z = pz z1 + pz z2 + pz z3 := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hsum3_xh : ∑ z ∈ ZH, xhit z = xhit z1 + xhit z2 + xhit z3 := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hsum3_4 : ∑ z ∈ ZH, (4 - td M z) = (4 - td M z1) + (4 - td M z2) + (4 - td M z3) := by
        rw [hZH_eq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
      have hpt1 := hZH_pt z1 hz1Z; have hpt2 := hZH_pt z2 hz2Z; have hpt3 := hZH_pt z3 hz3Z
      have hYH1_0 : (YH ∩ H1).card = 0 := by have := card_le_card (inter_subset_left : YH ∩ H1 ⊆ YH); omega
      have hxh1 : xhit z1 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hxh2 : xhit z2 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hxh3 : xhit z3 ≤ 1 := by dsimp [xhit]; split_ifs <;> omega
      have hno_pz0 (a b d : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hd : d ∈ ZH)
          (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hZH3 : ZH = {a, b, d}) (hpa0 : pz a = 0) : False := by
        have hs_pz : pz b + pz d ≥ 5 := by rw [hZH3, sum_insert (by simp [hab, had]), sum_pair hbd] at hsum_pz_ge5; omega
        have hpb_pt := hZH_pt b hb; have hpd_pt := hZH_pt d hd
        have hb_tp := high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hb).1).2
        have hd_tp := high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hd).1).2
        have hpb_ge2 : 2 ≤ pz b := by rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hpd_ge2 : 2 ≤ pz d := by rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        obtain ⟨hrb, hbdb, hrmb⟩ := hz_rd_bd b hb (by omega)
        obtain ⟨hrd, hbdd, _⟩ := hz_rd_bd d hd (by omega)
        have hnot_both1 : ¬ (td M b = 1 ∧ td M d = 1) := fun ⟨h1b, h1d⟩ => by
          have hc2 := card_le_card (show ({b, d} : B) ⊆ ZH ∩ H1 by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨mem_inter.mpr ⟨hb, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hb).1).2, h1b⟩⟩,
                   mem_inter.mpr ⟨hd, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hd).1).2, h1d⟩⟩⟩)
          rw [card_pair hbd] at hc2; omega
        have htd_sum : td M b + td M d = 3 := by
          rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hrb5 : rd M A b = 5 := by rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hrb with h | h <;> omega
        have hrd5 : rd M A d = 5 := by rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hrd with h | h <;> omega
        have hxhb0 : xhit b = 0 := by rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hxhd0 : xhit d = 0 := by rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hnoA : ¬ ∃ j, (({b, d} : B), j) ∈ A := fun ⟨j, hjA⟩ => by
          have := hrmb d (mem_erase.mpr ⟨hbd.symm, hd⟩) ⟨j, hjA⟩
          rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hd_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        obtain ⟨t3, ht3M, hb_t3, hd_t3⟩ := hpair_in_triple b d hb hd hbd (by omega) hnoA (Or.inl ⟨hrb5, hrd5, Or.inl hpb_ge2⟩)
        have hxt3 : x ∉ t3 := fun hxt => by
          have hsub : ({x, b, d} : B) ⊆ t3 ∩ H := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨mem_inter.mpr ⟨hxt, hxH⟩, mem_inter.mpr ⟨hb_t3, (mem_erase.mp (mem_sdiff.mp hb).1).2⟩,
                   mem_inter.mpr ⟨hd_t3, (mem_erase.mp (mem_sdiff.mp hd).1).2⟩⟩
          have hc3 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hb).1).1.symm, (mem_erase.mp (mem_sdiff.mp hd).1).1.symm]),
              card_pair hbd] at hc3
          have ht3Tx : t3 ∈ Tx := mem_filter.mpr ⟨ht3M, hxt⟩
          rw [hTx_eq] at ht3Tx; simp only [mem_insert, mem_singleton] at ht3Tx
          rcases ht3Tx with rfl | rfl <;> omega
        have hcontra_td1 (v : V) (hv : v ∈ ZH) (hv1 : td M v = 1) (hxh0 : xhit v = 0) (hv_t3 : v ∈ t3) : False := by
          obtain ⟨t0, ht0x, hvt0⟩ := mem_biUnion.mp (hnon_xhit_sub (mem_filter.mpr ⟨hv, hxh0⟩))
          have hne : t3 ≠ t0 := fun h => hxt3 (h ▸ (mem_filter.mp ht0x).2)
          have h1 : t3 ∈ (Triples M).filter (v ∈ ·) := mem_filter.mpr ⟨ht3M, hv_t3⟩
          have h2 : t0 ∈ (Triples M).filter (v ∈ ·) := mem_filter.mpr ⟨(mem_filter.mp ht0x).1, (mem_inter.mp (mem_erase.mp hvt0).2).1⟩
          exact hne (card_le_one.mp (by change td M v ≤ 1; omega) t3 h1 t0 h2)
        by_cases hb1 : td M b = 1
        · exact hcontra_td1 b hb hb1 hxhb0 hb_t3
        · exact hcontra_td1 d hd (by omega) hxhd0 hd_t3
      have hpz_ge1 : 1 ≤ pz z1 ∧ 1 ≤ pz z2 ∧ 1 ≤ pz z3 := by
        refine ⟨?_, ?_, ?_⟩
        · by_contra h; exact hno_pz0 z1 z2 z3 hz1Z hz2Z hz3Z h12 h13 h23 hZH_eq (by omega)
        · by_contra h; exact hno_pz0 z2 z1 z3 hz2Z hz1Z hz3Z h12.symm h23 h13 (by rw [hZH_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) (by omega)
        · by_contra h; exact hno_pz0 z3 z1 z2 hz3Z hz1Z hz2Z h13.symm h23.symm h12 (by rw [hZH_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) (by omega)
      obtain ⟨hr1, hbd1, hrm1⟩ := hz_rd_bd z1 hz1Z hpz_ge1.1
      obtain ⟨hr2, hbd2, hrm2⟩ := hz_rd_bd z2 hz2Z hpz_ge1.2.1
      obtain ⟨hr3, hbd3, hrm3⟩ := hz_rd_bd z3 hz3Z hpz_ge1.2.2
      have hpd1 : pd M z1 + td M z1 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1Z).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
      have hpd2 : pd M z2 + td M z2 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2Z).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
      have hpd3 : pd M z3 + td M z3 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz3Z).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
      have hH2_pair (a b : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hab : a ≠ b) : td M a = 2 ∨ td M b = 2 := by
        by_contra hboth; push Not at hboth
        have h1 : td M a = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp ha).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have h2 : td M b = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hb).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hc2 := card_le_card (show ({a, b} : B) ⊆ ZH ∩ H1 by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨mem_inter.mpr ⟨ha, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp ha).1).2, h1⟩⟩,
                 mem_inter.mpr ⟨hb, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hb).1).2, h2⟩⟩⟩)
        rw [card_pair hab] at hc2; omega
      -- Helper: 2 distinct pairs of ZH in triples contradicts tHnx ≤ 1!
      have hno_two_pairs (e1 e2 : B) (h12e : e1 ≠ e2) (he1 : e1 ∈ (H.erase x).powersetCard 2) (he2 : e2 ∈ (H.erase x).powersetCard 2)
          (hc1 : ∃ t ∈ Triples M, e1 ⊆ t) (hc2 : ∃ t ∈ Triples M, e2 ⊆ t) : False := by
        have hQ := hHnx_pairs_bd ({e1, e2} : Finset B)
          (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption)
          (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption)
        rw [card_pair h12e] at hQ; omega
      -- Helper: unified kill when ONE vertex z0 ∈ ZH has rd M A z0 = 6 and the other two u1, u2 have rd = 5!
      have hkill_one_rd6 (z0 u1 u2 : V) (hz0 : z0 ∈ ZH) (hu1 : u1 ∈ ZH) (hu2 : u2 ∈ ZH)
          (h01 : z0 ≠ u1) (h02 : z0 ≠ u2) (h12' : u1 ≠ u2)
          (hZH_3 : ZH = {z0, u1, u2}) (hr0 : rd M A z0 = 6) (hru1 : rd M A u1 = 5) (hru2 : rd M A u2 = 5) : False := by
        have hsum_pz3 : pz z0 + pz u1 + pz u2 = ∑ z ∈ ZH, pz z := by
          rw [hZH_3, sum_insert (by simp [h01, h02]), sum_pair h12']; ring
        have hsum_xh3 : xhit z0 + xhit u1 + xhit u2 = 1 := by
          rw [hZH_3, sum_insert (by simp [h01, h02]), sum_pair h12'] at hxh_eq1; omega
        have hsum_43 : (4 - td M z0) + (4 - td M u1) + (4 - td M u2) = 7 := by
          have h7 : ∑ z ∈ ZH, (4 - td M z) = 7 := by omega
          rw [hZH_3, sum_insert (by simp [h01, h02]), sum_pair h12'] at h7; omega
        have hp0_ge1 : 1 ≤ pz z0 := by rw [hZH_eq] at hz0; simp only [mem_insert, mem_singleton] at hz0; rcases hz0 with rfl | rfl | rfl <;> omega
        have hpu1_ge1 : 1 ≤ pz u1 := by rw [hZH_eq] at hu1; simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl | rfl <;> omega
        have hpu2_ge1 : 1 ≤ pz u2 := by rw [hZH_eq] at hu2; simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl | rfl <;> omega
        obtain ⟨_, hbd0, hrm0⟩ := hz_rd_bd z0 hz0 hp0_ge1
        obtain ⟨_, hbdu1, hrmu1⟩ := hz_rd_bd u1 hu1 hpu1_ge1
        obtain ⟨_, hbdu2, hrmu2⟩ := hz_rd_bd u2 hu2 hpu2_ge1
        have hpd0 : pd M z0 + td M z0 = 9 ∧ 1 ≤ td M z0 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz0).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
        have hpdu1 : pd M u1 + td M u1 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hu1).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
        have hpdu2 : pd M u2 + td M u2 = 9 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hu2).1).2 with ⟨h1, h8'⟩ | ⟨h2, h7'⟩ <;> omega
        -- Exact equalities: sum pz = 5, TF sum = 19, ALL 3 have rm = 0!
        have hTF19 : ∑ T ∈ TF, (T.1 ∩ YR).card = 19 := by omega
        have hnoA_all (a b : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hab : a ≠ b) : ¬ ∃ j, (({a, b} : B), j) ∈ A := by
          intro ⟨j, hjA⟩
          rw [hZH_3] at ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · have := hrm0 b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
          · have := hrmu1 b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
          · have := hrmu2 b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
        -- {u1, u2} has pz u1 + pz u2 ≥ 3 (since pz z0 ≤ 3 - td z0 ≤ 2 and sum = 5), so {u1, u2} lies in a triple t3!
        obtain ⟨t3, ht3M, hu1_t3, hu2_t3⟩ := hpair_in_triple u1 u2 hu1 hu2 h12' (hH2_pair u1 u2 hu1 hu2 h12')
          (hnoA_all u1 u2 hu1 hu2 h12') (Or.inl ⟨hru1, hru2, by omega⟩)
        have hxt3 : x ∉ t3 := fun hxt => by
          have h3 : 3 ≤ (t3 ∩ H).card := by
            have hsub : ({x, u1, u2} : B) ⊆ t3 ∩ H := by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_inter.mpr ⟨hxt, hxH⟩, mem_inter.mpr ⟨hu1_t3, (mem_erase.mp (mem_sdiff.mp hu1).1).2⟩,
                     mem_inter.mpr ⟨hu2_t3, (mem_erase.mp (mem_sdiff.mp hu2).1).2⟩⟩
            have hc' := card_le_card hsub
            rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hu1).1).1.symm, (mem_erase.mp (mem_sdiff.mp hu2).1).1.symm]),
                card_pair h12'] at hc'; exact hc'
          have ht3_Tx : t3 ∈ Tx := mem_filter.mpr ⟨ht3M, hxt⟩
          rw [hTx_eq] at ht3_Tx; simp only [mem_insert, mem_singleton] at ht3_Tx
          rcases ht3_Tx with rfl | rfl <;> omega
        -- Unified kill via `used c A u1 = univ \ used c A z0 = used c A u2`!
        have hno_z0_tr (w : V) (hw : w ∈ ZH) (hw0 : w ≠ z0) (hw_ne : w = u1 ∨ w = u2) :
            ¬ ∃ t ∈ Triples M, z0 ∈ t ∧ w ∈ t := fun ⟨t, ht, hz0t, hwt⟩ => by
          have hne_pair : ({z0, w} : B) ≠ {u1, u2} := fun h => by
            have : z0 ∈ ({u1, u2} : B) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this
            exact this.elim h01 h02
          exact hno_two_pairs {z0, w} {u1, u2} hne_pair
            (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz0).1, singleton_subset_iff.mpr (mem_sdiff.mp hw).1⟩, card_pair hw0.symm⟩)
            (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hu1).1, singleton_subset_iff.mpr (mem_sdiff.mp hu2).1⟩, card_pair h12'⟩)
            ⟨t, ht, insert_subset_iff.mpr ⟨hz0t, singleton_subset_iff.mpr hwt⟩⟩
            ⟨t3, ht3M, insert_subset_iff.mpr ⟨hu1_t3, singleton_subset_iff.mpr hu2_t3⟩⟩
        have hrem_z0 (w : V) (hw : w ∈ ZH) (hw0 : w ≠ z0) (hw_ne : w = u1 ∨ w = u2) :
            ({z0, w} : B) ∈ remaining M A := by
          have hP : ({z0, w} : B) ∈ Pairs M := by
            by_contra hnp
            rcases hH2_pair z0 w hz0 hw hw0.symm with h1 | h2
            · have hp7 : pd M z0 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz0).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
              exact hno_z0_tr w hw hw0 hw_ne (t1314_exact_cover hC (by omega : 2 * td M z0 + pd M z0 = 11) hw0 hnp)
            · have hp7 : pd M w = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hw).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
              obtain ⟨t, ht, hwt, hz0t⟩ := t1314_exact_cover hC (by omega : 2 * td M w + pd M w = 11) hw0.symm (by rw [pair_comm]; exact hnp)
              exact hno_z0_tr w hw hw0 hw_ne ⟨t, ht, hz0t, hwt⟩
          refine mem_sdiff.mpr ⟨hP, fun himg => ?_⟩
          obtain ⟨⟨e, j⟩, hjA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq
          exact hnoA_all z0 w hz0 hw hw0.symm ⟨j, he_eq ▸ hjA⟩
        have hused_eq (w : V) (hw : w ∈ ZH) (hw0 : w ≠ z0) (hw_ne : w = u1 ∨ w = u2) (hrw5 : rd M A w = 5) :
            used c A w = univ \ used c A z0 := by
          have hrem := hrem_z0 w hw hw0 hw_ne
          have hcov := no_add hA hm hcard (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
          have hu0_le3 : (used c A z0).card ≤ 3 := by have := load_bound_nine hC h8 hc hA z0; omega
          have huw_le4 : (used c A w).card ≤ 4 := by have := load_bound_nine hC h8 hc hA w; omega
          have hsub : univ \ used c A z0 ⊆ used c A w := fun k hk =>
            (mem_union.mp (hcov.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2
          have hc4 : 4 ≤ ((univ : Finset I) \ used c A z0).card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        have hu1_eq_u2 : used c A u1 = used c A u2 :=
          (hused_eq u1 hu1 h01.symm (Or.inl rfl) hru1).trans (hused_eq u2 hu2 h02.symm (Or.inr rfl) hru2).symm
        -- Assign each w ∈ ZH its unique x-color col_x w ∈ used c A x (either c ta, c tb, or ix)!
        let Ta : ↑(Triples M) := ⟨ta, htaM⟩; let Tb : ↑(Triples M) := ⟨tb, htbM⟩
        have hx_col (w : V) (hw : w ∈ ZH) :
            (w ∈ ta ∧ c Ta ∈ used c A w ∧ c Ta ∈ used c A x) ∨
            (w ∈ tb ∧ c Tb ∈ used c A w ∧ c Tb ∈ used c A x) ∨
            (∃ ix, (({x, w} : B), ix) ∈ A ∧ ix ∈ used c A w ∧ ix ∈ used c A x) := by
          by_cases hxhw : xhit w = 0
          · have hwC : w ∈ CovH := hnon_xhit_sub (mem_filter.mpr ⟨hw, hxhw⟩)
            obtain ⟨t0, ht0x, hwt0⟩ := mem_biUnion.mp hwC
            have hwin : w ∈ t0 := (mem_inter.mp (mem_erase.mp hwt0).2).1
            rw [hTx_eq] at ht0x; simp only [mem_insert, mem_singleton] at ht0x
            rcases ht0x with rfl | rfl
            · exact Or.inl ⟨hwin, mem_union_left _ (mem_tc.mpr ⟨Ta, hwin, rfl⟩), mem_union_left _ (mem_tc.mpr ⟨Ta, hta_x, rfl⟩)⟩
            · exact Or.inr (Or.inl ⟨hwin, mem_union_left _ (mem_tc.mpr ⟨Tb, hwin, rfl⟩), mem_union_left _ (mem_tc.mpr ⟨Tb, htb_x, rfl⟩)⟩)
          · dsimp [xhit] at hxhw
            have hex : ∃ ix, (({x, w} : B), ix) ∈ A := by by_contra hno; rw [if_neg hno] at hxhw; omega
            obtain ⟨ix, hixA⟩ := hex
            exact Or.inr (Or.inr ⟨ix, hixA, mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩),
              mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩)⟩)
        -- Show u1 and u2 have TWO DISTINCT colors col1, col2 ∈ used c A x (both in used c A u1 = used c A u2)!
        have hno_both_ta : ¬ (u1 ∈ ta ∧ u2 ∈ ta) := fun ⟨h1, h2⟩ => by
          have hsub : ({x, u1, u2} : B) ⊆ ta ∩ H := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨mem_inter.mpr ⟨hta_x, hxH⟩, mem_inter.mpr ⟨h1, (mem_erase.mp (mem_sdiff.mp hu1).1).2⟩,
                   mem_inter.mpr ⟨h2, (mem_erase.mp (mem_sdiff.mp hu2).1).2⟩⟩
          have hc' := card_le_card hsub
          rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hu1).1).1.symm, (mem_erase.mp (mem_sdiff.mp hu2).1).1.symm]),
              card_pair h12'] at hc'; omega
        have hno_both_tb : ¬ (u1 ∈ tb ∧ u2 ∈ tb) := fun ⟨h1, h2⟩ => by
          have hsub : ({x, u1, u2} : B) ⊆ tb ∩ H := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨mem_inter.mpr ⟨htb_x, hxH⟩, mem_inter.mpr ⟨h1, (mem_erase.mp (mem_sdiff.mp hu1).1).2⟩,
                   mem_inter.mpr ⟨h2, (mem_erase.mp (mem_sdiff.mp hu2).1).2⟩⟩
          have hc' := card_le_card hsub
          rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hu1).1).1.symm, (mem_erase.mp (mem_sdiff.mp hu2).1).1.symm]),
              card_pair h12'] at hc'; omega
        -- Helper: given a, b ∈ {u1, u2} distinct with xhit b = 0, reach False!
        have hkill_pair_u (a b : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hab : a ≠ b)
            (ha_t3 : a ∈ t3) (hb_t3 : b ∈ t3) (hu_eq : used c A a = used c A b)
            (hrb5 : rd M A b = 5) (hxhb0 : xhit b = 0)
            (hpzb_eq : pz b = 4 - td M b) (hrmb0 : ∀ w ∈ ZH.erase b, ¬ ∃ j, (({b, w} : B), j) ∈ A)
            (hno_ta_ab : ¬ (a ∈ ta ∧ b ∈ ta)) (hno_tb_ab : ¬ (a ∈ tb ∧ b ∈ tb)) : False := by
          -- Obtain col_a ∈ used a ∩ used x and col_b ∈ used b ∩ used x with col_a ≠ col_b!
          -- Since col_a ∈ used a = used b, BOTH col_a, col_b ∈ used b ∩ used x!
          -- Since |(used b)| ≤ 4 and pz b ≤ |(used b ∩ Fx)| ≤ 2, and pz b = 4 - td b ≥ 2:
          --   td b = 2, pz b = 2 = ac A b (so pc A b ⊆ Fx, disjoint from used x!).
          -- Thus col_a ∈ tc c b, coming from a triple t ∈ ti b (t ≠ t_x(b)), so t = t3 ⇒ c ⟨t3, ht3M⟩ = col_a!
          -- Contradicts a ∈ t3 with col_a!
          have hcol_ab : ∃ ca cb : I, ca ≠ cb ∧ ca ∈ used c A x ∧ cb ∈ used c A x ∧
              ca ∈ used c A b ∧ cb ∈ used c A b ∧
              ((a ∈ ta ∧ ca = c Ta) ∨ (a ∈ tb ∧ ca = c Tb) ∨ (∃ ix, (({x, a} : B), ix) ∈ A ∧ ca = ix)) ∧
              ((b ∈ ta ∧ cb = c Ta) ∨ (b ∈ tb ∧ cb = c Tb)) := by
            have hca := hx_col a ha
            have hcb := hx_col b hb
            have hcb' : (b ∈ ta ∧ c Ta ∈ used c A b ∧ c Ta ∈ used c A x) ∨ (b ∈ tb ∧ c Tb ∈ used c A b ∧ c Tb ∈ used c A x) := by
              rcases hcb with h | h | ⟨ix, hixA, _, _⟩
              · exact Or.inl h
              · exact Or.inr h
              · exfalso; dsimp [xhit] at hxhb0; rw [if_pos ⟨ix, hixA⟩] at hxhb0; omega
            have hcta_tb : c Ta ≠ c Tb := hc Ta Tb (fun h => htab (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hta_x, htb_x⟩⟩
            rcases hcb' with ⟨hb_ta, hcb_b, hcb_x⟩ | ⟨hb_tb, hcb_b, hcb_x⟩
            · rcases hca with ⟨ha_ta, _, _⟩ | ⟨ha_tb, hca_a, hca_x⟩ | ⟨ix, hixA, hca_a, hca_x⟩
              · exact absurd ⟨ha_ta, hb_ta⟩ hno_ta_ab
              · exact ⟨c Tb, c Ta, hcta_tb.symm, hca_x, hcb_x, hu_eq ▸ hca_a, hcb_b, Or.inr (Or.inl ⟨ha_tb, rfl⟩), Or.inl ⟨hb_ta, rfl⟩⟩
              · have hne : ix ≠ c Ta := fun h => disjoint_left.mp ((hA.1 _ hixA).2 Ta h.symm) hta_x (by simp)
                exact ⟨ix, c Ta, hne, hca_x, hcb_x, hu_eq ▸ hca_a, hcb_b, Or.inr (Or.inr ⟨ix, hixA, rfl⟩), Or.inl ⟨hb_ta, rfl⟩⟩
            · rcases hca with ⟨ha_ta, hca_a, hca_x⟩ | ⟨ha_tb, _, _⟩ | ⟨ix, hixA, hca_a, hca_x⟩
              · exact ⟨c Ta, c Tb, hcta_tb, hca_x, hcb_x, hu_eq ▸ hca_a, hcb_b, Or.inl ⟨ha_ta, rfl⟩, Or.inr ⟨hb_tb, rfl⟩⟩
              · exact absurd ⟨ha_tb, hb_tb⟩ hno_tb_ab
              · have hne : ix ≠ c Tb := fun h => disjoint_left.mp ((hA.1 _ hixA).2 Tb h.symm) htb_x (by simp)
                exact ⟨ix, c Tb, hne, hca_x, hcb_x, hu_eq ▸ hca_a, hcb_b, Or.inr (Or.inr ⟨ix, hixA, rfl⟩), Or.inr ⟨hb_tb, rfl⟩⟩
          obtain ⟨ca, cb, hcab, hca_x, hcb_x, hca_b, hcb_b, hca_src, hcb_src⟩ := hcol_ab
          have hge2_x : 2 ≤ (used c A b ∩ used c A x).card := by
            have h := card_le_card (show ({ca, cb} : Finset I) ⊆ used c A b ∩ used c A x by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_inter.mpr ⟨hca_b, hca_x⟩, mem_inter.mpr ⟨hcb_b, hcb_x⟩⟩)
            rw [card_pair hcab] at h; exact h
          have hdj_xF : Disjoint (used c A b ∩ used c A x) (used c A b ∩ Fx) :=
            disjoint_left.mpr fun k h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hub_le4 : (used c A b).card ≤ 4 := by have := load_bound_nine hC h8 hc hA b; omega
          have hFx_le2 : (used c A b ∩ Fx).card ≤ 2 := by
            have h := card_le_card (union_subset (inter_subset_left : used c A b ∩ used c A x ⊆ used c A b)
              (inter_subset_left : used c A b ∩ Fx ⊆ used c A b))
            rw [card_union_of_disjoint hdj_xF] at h; omega
          have hpzb_le_Fx : pz b ≤ (used c A b ∩ Fx).card := by
            have hinj : Set.InjOn (Prod.snd : Entry → I) ↑(P.filter fun p => b ∈ p.1) := by
              intro p1 h1 p2 h2 heq
              have h1' := mem_filter.mp (mem_coe.mp h1)
              have h2' := mem_filter.mp (mem_coe.mp h2)
              by_contra hne
              exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp h1'.1).1 p2 (mem_filter.mp h2'.1).1 hne).2 heq)
                h1'.2 h2'.2
            dsimp [pz]; rw [← card_image_of_injOn hinj]
            refine card_le_card ?_
            intro k hk
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
            exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩),
              (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
          have htdb2 : td M b = 2 := by
            rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hb).1).2 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
          have hpdb7 : pd M b = 7 := by
            rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hb).1).2 with ⟨h1, _⟩ | ⟨_, h7⟩ <;> omega
          have hacb2 : ac A b = 2 := by have := rd_add_ac hA b; omega
          -- P.filter (b ∈ ·.1) = ai A b (since both have card 2 and P.filter ⊆ ai A b), so ca ∉ pc A b!
          have hP_eq_ai : P.filter (fun p => b ∈ p.1) = ai A b :=
            eq_of_subset_of_card_le (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
              (by change ac A b ≤ pz b; omega)
          have hca_npc : ca ∉ pc A b := fun hpc => by
            obtain ⟨p, hpA, hbp, rfl⟩ := mem_pc.mp hpc
            have hpP : p ∈ P.filter (fun p => b ∈ p.1) := hP_eq_ai.symm ▸ mem_filter.mpr ⟨hpA, hbp⟩
            exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hpP).1).2.1).2 hca_x
          have hca_tc : ca ∈ tc c b := (mem_union.mp hca_b).resolve_right hca_npc
          obtain ⟨T0, hbT0, hcT0⟩ := mem_tc.mp hca_tc
          -- ti b has card 2, containing T_b (Ta or Tb) and ⟨t3, ht3M⟩ (distinct since x ∉ t3)!
          let T3 : ↑(Triples M) := ⟨t3, ht3M⟩
          have hT0_eq_T3 : T0 = T3 := by
            rcases hcb_src with ⟨hb_ta, hcb_eq⟩ | ⟨hb_tb, hcb_eq⟩
            · have hne : T3 ≠ Ta := fun h => hxt3 (by have hval : t3 = ta := congrArg Subtype.val h; exact hval.symm ▸ hta_x)
              have hti_eq : ({T3, Ta} : Finset ↑(Triples M)) = ti (M := M) b := eq_of_subset_of_card_le
                (by simp only [insert_subset_iff, singleton_subset_iff]
                    exact ⟨mem_filter.mpr ⟨mem_attach _ _, hb_t3⟩, mem_filter.mpr ⟨mem_attach _ _, hb_ta⟩⟩)
                (by rw [card_pair hne, ti_card, htdb2])
              have hm : T0 ∈ ({T3, Ta} : Finset ↑(Triples M)) := hti_eq.symm ▸ mem_filter.mpr ⟨mem_attach _ _, hbT0⟩
              exact (mem_insert.mp hm).resolve_right fun h => hcab (hcT0.symm.trans (by rw [mem_singleton.mp h, hcb_eq]))
            · have hne : T3 ≠ Tb := fun h => hxt3 (by have hval : t3 = tb := congrArg Subtype.val h; exact hval.symm ▸ htb_x)
              have hti_eq : ({T3, Tb} : Finset ↑(Triples M)) = ti (M := M) b := eq_of_subset_of_card_le
                (by simp only [insert_subset_iff, singleton_subset_iff]
                    exact ⟨mem_filter.mpr ⟨mem_attach _ _, hb_t3⟩, mem_filter.mpr ⟨mem_attach _ _, hb_tb⟩⟩)
                (by rw [card_pair hne, ti_card, htdb2])
              have hm : T0 ∈ ({T3, Tb} : Finset ↑(Triples M)) := hti_eq.symm ▸ mem_filter.mpr ⟨mem_attach _ _, hbT0⟩
              exact (mem_insert.mp hm).resolve_right fun h => hcab (hcT0.symm.trans (by rw [mem_singleton.mp h, hcb_eq]))
          have hcT3 : c T3 = ca := hT0_eq_T3 ▸ hcT0
          rcases hca_src with ⟨ha_ta, hca_eq⟩ | ⟨ha_tb, hca_eq⟩ | ⟨ix, hixA, hca_eq⟩
          · exact hc T3 Ta (fun h => hxt3 (by have hval : t3 = ta := congrArg Subtype.val h; exact hval.symm ▸ hta_x))
              ⟨a, mem_inter.mpr ⟨ha_t3, ha_ta⟩⟩ (hcT3.trans hca_eq)
          · exact hc T3 Tb (fun h => hxt3 (by have hval : t3 = tb := congrArg Subtype.val h; exact hval.symm ▸ htb_x))
              ⟨a, mem_inter.mpr ⟨ha_t3, ha_tb⟩⟩ (hcT3.trans hca_eq)
          · exact disjoint_left.mp ((hA.1 _ hixA).2 T3 (hcT3.trans hca_eq)) ha_t3 (by simp)
        -- At least one of u1, u2 has xhit = 0 (since xhit u1 + xhit u2 ≤ 1)!
        by_cases hxh2 : xhit u2 = 0
        · exact hkill_pair_u u1 u2 hu1 hu2 h12' hu1_t3 hu2_t3 hu1_eq_u2 hru2 hxh2 (by omega)
            (fun w hw => hnoA_all u2 w hu2 (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm) hno_both_ta hno_both_tb
        · have hxh1 : xhit u1 = 0 := by omega
          exact hkill_pair_u u2 u1 hu2 hu1 h12'.symm hu2_t3 hu1_t3 hu1_eq_u2.symm hru1 hxh1 (by omega)
            (fun w hw => hnoA_all u1 w hu1 (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm)
            (fun ⟨h1, h2⟩ => hno_both_ta ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => hno_both_tb ⟨h2, h1⟩)
      -- Now dispatch on (rd z1, rd z2, rd z3) ∈ {5, 6}^3!
      rcases hr1 with hr1_5 | hr1_6 <;> rcases hr2 with hr2_5 | hr2_6 <;> rcases hr3 with hr3_5 | hr3_6
      · -- All three have rd = 5! Total slack = (7 - 1 - sum pz) ≤ 1!
        -- So AT MOST ONE vertex has rm = 1, hence at most 0 edges in A inside ZH! (An edge {a,b} in A consumes rm on BOTH a and b, costing slack ≥ 2!)
        have hnoA_all (a b : V) (ha : a ∈ ZH) (hb : b ∈ ZH) (hab : a ≠ b) : ¬ ∃ j, (({a, b} : B), j) ∈ A := by
          intro ⟨j, hjA⟩
          have hba : (({b, a} : B), j) ∈ A := by rw [pair_comm]; exact hjA
          -- Both a and b lose 1 unit of slack! So sum(4 - td z - pz z - xhit z) ≥ 2, contradicting sum ≤ 1!
          have h1 : pz a + xhit a + 1 ≤ 4 - td M a := by
            rw [hZH_eq] at ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · have := hrm1 b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
            · have := hrm2 b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
            · have := hrm3 b (mem_erase.mpr ⟨hab.symm, hb⟩) ⟨j, hjA⟩; omega
          have h2 : pz b + xhit b + 1 ≤ 4 - td M b := by
            rw [hZH_eq] at hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · have := hrm1 a (mem_erase.mpr ⟨hab, ha⟩) ⟨j, hba⟩; omega
            · have := hrm2 a (mem_erase.mpr ⟨hab, ha⟩) ⟨j, hba⟩; omega
            · have := hrm3 a (mem_erase.mpr ⟨hab, ha⟩) ⟨j, hba⟩; omega
          rw [hZH_eq] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | exact hab rfl | omega
        -- Since sum pz ≥ 5, at least ONE vertex has pz ≥ 2 (so it forms 2 forbidden pairs with the other two, contradicting tHnx ≤ 1)!
        by_cases hp1 : 2 ≤ pz z1
        · obtain ⟨t1, ht1, h1a, h1b⟩ := hpair_in_triple z1 z2 hz1Z hz2Z h12 (hH2_pair z1 z2 hz1Z hz2Z h12) (hnoA_all z1 z2 hz1Z hz2Z h12) (Or.inl ⟨hr1_5, hr2_5, Or.inl hp1⟩)
          obtain ⟨t2, ht2, h2a, h2b⟩ := hpair_in_triple z1 z3 hz1Z hz3Z h13 (hH2_pair z1 z3 hz1Z hz3Z h13) (hnoA_all z1 z3 hz1Z hz3Z h13) (Or.inl ⟨hr1_5, hr3_5, Or.inl hp1⟩)
          exact hno_two_pairs {z1, z2} {z1, z3}
            (fun h => by have hm : z2 ∈ ({z1, z3} : B) := h ▸ (by simp); simp only [mem_insert, mem_singleton] at hm; exact hm.elim h12.symm h23)
            (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz1Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz2Z).1⟩, card_pair h12⟩)
            (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz1Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz3Z).1⟩, card_pair h13⟩)
            ⟨t1, ht1, insert_subset_iff.mpr ⟨h1a, singleton_subset_iff.mpr h1b⟩⟩
            ⟨t2, ht2, insert_subset_iff.mpr ⟨h2a, singleton_subset_iff.mpr h2b⟩⟩
        · by_cases hp2 : 2 ≤ pz z2
          · obtain ⟨t1, ht1, h1a, h1b⟩ := hpair_in_triple z2 z1 hz2Z hz1Z h12.symm (hH2_pair z2 z1 hz2Z hz1Z h12.symm) (hnoA_all z2 z1 hz2Z hz1Z h12.symm) (Or.inl ⟨hr2_5, hr1_5, Or.inl hp2⟩)
            obtain ⟨t2, ht2, h2a, h2b⟩ := hpair_in_triple z2 z3 hz2Z hz3Z h23 (hH2_pair z2 z3 hz2Z hz3Z h23) (hnoA_all z2 z3 hz2Z hz3Z h23) (Or.inl ⟨hr2_5, hr3_5, Or.inl hp2⟩)
            exact hno_two_pairs {z2, z1} {z2, z3}
              (fun h => by have hm : z1 ∈ ({z2, z3} : B) := h ▸ (by simp); simp only [mem_insert, mem_singleton] at hm; exact hm.elim h12 h13)
              (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz2Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz1Z).1⟩, card_pair h12.symm⟩)
              (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz2Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz3Z).1⟩, card_pair h23⟩)
              ⟨t1, ht1, insert_subset_iff.mpr ⟨h1a, singleton_subset_iff.mpr h1b⟩⟩
              ⟨t2, ht2, insert_subset_iff.mpr ⟨h2a, singleton_subset_iff.mpr h2b⟩⟩
          · have hp3 : 2 ≤ pz z3 := by omega
            obtain ⟨t1, ht1, h1a, h1b⟩ := hpair_in_triple z3 z1 hz3Z hz1Z h13.symm (hH2_pair z3 z1 hz3Z hz1Z h13.symm) (hnoA_all z3 z1 hz3Z hz1Z h13.symm) (Or.inl ⟨hr3_5, hr1_5, Or.inl hp3⟩)
            obtain ⟨t2, ht2, h2a, h2b⟩ := hpair_in_triple z3 z2 hz3Z hz2Z h23.symm (hH2_pair z3 z2 hz3Z hz2Z h23.symm) (hnoA_all z3 z2 hz3Z hz2Z h23.symm) (Or.inl ⟨hr3_5, hr2_5, Or.inl hp3⟩)
            exact hno_two_pairs {z3, z1} {z3, z2}
              (fun h => by have hm : z1 ∈ ({z3, z2} : B) := h ▸ (by simp); simp only [mem_insert, mem_singleton] at hm; exact hm.elim h13 h12)
              (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz3Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz1Z).1⟩, card_pair h13.symm⟩)
              (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hz3Z).1, singleton_subset_iff.mpr (mem_sdiff.mp hz2Z).1⟩, card_pair h23.symm⟩)
              ⟨t1, ht1, insert_subset_iff.mpr ⟨h1a, singleton_subset_iff.mpr h1b⟩⟩
              ⟨t2, ht2, insert_subset_iff.mpr ⟨h2a, singleton_subset_iff.mpr h2b⟩⟩
      · exact hkill_one_rd6 z3 z1 z2 hz3Z hz1Z hz2Z h13.symm h23.symm h12 (by rw [hZH_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hr3_6 hr1_5 hr2_5
      · exact hkill_one_rd6 z2 z1 z3 hz2Z hz1Z hz3Z h12.symm h23 h13 (by rw [hZH_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hr2_6 hr1_5 hr3_5
      · omega
      · exact hkill_one_rd6 z1 z2 z3 hz1Z hz2Z hz3Z h12 h13 h23 hZH_eq hr1_6 hr2_5 hr3_5
      · omega
      · omega
      · omega
  · omega


set_option maxHeartbeats 1600000 in
private lemma cert_13_hi4_deg5_H2_P3 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x : V} (hrx6 : rd M A x = 6) (htx2 : td M x = 2) (hpx7 : pd M x = 7)
    (htHx3 : ∑ t ∈ (Triples M).filter (x ∈ ·), (t ∩ high M).card.choose 2 = 3) : False := by
  let H := high M
  let H1 := H.filter fun v => td M v = 1
  let R := (univ : B) \ H
  let ER := (Pairs M).filter fun e => e ⊆ R
  let tH := ∑ t ∈ Triples M, (t ∩ H).card.choose 2
  obtain ⟨hH1_pos, hsum_H, hmast⟩ := t1314_master_bound hC h8 hex8
  change 1 ≤ H1.card at hH1_pos
  change ∑ v ∈ H, td M v = 2 * H.card - H1.card at hsum_H
  change 3 * (Triples M).card + ER.card + tH ≤ (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card at hmast
  have hH4 : H.card = 4 := hhi4
  rw [h13, hH4] at hmast
  have h82 : (12 - 4 : ℕ).choose 2 = 28 := by decide
  rw [h82] at hmast
  have hH1_le2 : H1.card ≤ 2 := by omega
  have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi4]
  obtain ⟨hxH, hFx4, hP_prop, hinc⟩ := deg6_incidence_split hC h8 hc hpaired hA hm hcard hrx6
  let Y := nb (remaining M A) x; let YR := Y ∩ R; let YH := Y ∩ H
  let ZH := (H.erase x) \ YH; let Fx := (univ : Finset I) \ used c A x
  let TF := (Triples M).attach.filter fun T => c T ∈ Fx
  let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
  let Tx := (Triples M).filter (x ∈ ·)
  let CovR := Tx.biUnion fun t => t ∩ R
  let freeR := (R \ YR) \ CovR
  let sx := ∑ t ∈ Tx, ((t ∩ H).card - 1)
  let tHx := ∑ t ∈ Tx, (t ∩ H).card.choose 2
  let tHnx := ∑ t ∈ (Triples M) \ Tx, (t ∩ H).card.choose 2
  let xhit (z : V) : ℕ := if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0
  let pz (z : V) : ℕ := (P.filter fun p => z ∈ p.1).card
  change 24 ≤ (∑ T ∈ TF, (T.1 ∩ YR).card) + (∑ T ∈ TF, (T.1 ∩ YH).card) +
      (∑ z ∈ ZH, pz z) + (∑ z ∈ R \ YR, pz z) at hinc
  have htH_sp : tHnx + tHx = tH := sum_sdiff (filter_subset _ _)
  have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
  have hY_sp : YR.card + YH.card = 6 := by
    have hd : Disjoint YR YH := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hu : YR ∪ YH = Y := by ext w; simp only [YR, YH, R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hd, hu, hY6]
  have hYH_sub : YH ⊆ H.erase x := fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, (mem_inter.mp hw).2⟩
  have hZH_c : ZH.card + YH.card = 3 := by
    have := card_sdiff_add_card_eq_card hYH_sub; rw [card_erase_of_mem hxH, hhi4] at this; exact this
  obtain ⟨hCov_sub, hCov_dj, hCov_c, htHx_ge_sx⟩ := cov_R_of_x hC (A := A) x hxH
  change CovR.card + sx = 2 * td M x at hCov_c
  change sx ≤ tHx at htHx_ge_sx
  have hYR_le : YR.card + CovR.card ≤ 8 := by
    have hu := card_le_card (union_subset (inter_subset_right : YR ⊆ R) hCov_sub)
    rw [card_union_of_disjoint (hCov_dj.symm.mono inter_subset_left Subset.rfl), hR8] at hu
    change YR.card + CovR.card ≤ 8 at hu; omega
  have hfree_c : freeR.card = 8 - YR.card - CovR.card := by
    have hsub1 : CovR ⊆ R \ YR := fun w hw => mem_sdiff.mpr ⟨hCov_sub hw, fun h => disjoint_left.mp hCov_dj hw (mem_inter.mp h).1⟩
    rw [card_sdiff_of_subset hsub1, card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8]
  obtain ⟨hTF8, hTF2, hTF4⟩ := tf_yr_bound hC hc hpaired Fx hFx4 YR
  change TF.card ≤ 8 at hTF8
  change 2 * (∑ T ∈ TF, (T.1 ∩ YR).card) ≤ 3 * TF.card + YR.card.choose 2 at hTF2
  change ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 4 * YR.card at hTF4
  have hTF_YH : ∑ T ∈ TF, (T.1 ∩ YH).card ≤ ∑ y ∈ YH, td M y := by
    rw [sum_inter_incidences TF YH (fun T => T.1)]
    refine sum_le_sum fun y _ => ?_
    rw [← ti_card (M := M) y]
    exact card_le_card fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩
  have hdrop := x_absorbed_drop hC hA hxH
  change ac A x = (∑ z ∈ ZH, xhit z) + (∑ z ∈ freeR, xhit z) at hdrop
  have hfree_xhit : ∑ z ∈ freeR, xhit z ≤ freeR.card := by
    calc _ ≤ ∑ _z ∈ freeR, 1 := sum_le_sum fun _ _ => by dsimp [xhit]; split_ifs <;> omega
      _ = freeR.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hZH_pt := degP_ZH_bound hC h8 hA hm hrx6
  change ∀ z ∈ ZH, pz z + xhit z ≤ 4 - td M z at hZH_pt
  have hZH_bd : (∑ z ∈ ZH, pz z) + (∑ z ∈ ZH, xhit z) ≤ ∑ z ∈ ZH, (4 - td M z) := by
    rw [← sum_add_distrib]; exact sum_le_sum hZH_pt
  -- Exact pz + xhit + room ≤ ac A z = pd M z - rd M A z for each z ∈ ZH with pz z ≥ 1!
  have hPR_bd := sum_degP_R_bound hC h8 hA hm hxH hrx6 (by omega)
  change (ER.card ≤ 1 → ∑ z ∈ R \ YR, pz z = 0) ∧
      (ER.card = 2 → ∑ z ∈ R \ YR, pz z ≤ if 1 ≤ freeR.card then 1 else 0) ∧
      (ER.card = 3 → ∑ z ∈ R \ YR, pz z ≤ if 3 ≤ freeR.card then 3 else if 1 ≤ freeR.card then 2 else 1) at hPR_bd
  have hrac := rd_add_ac hA x
  -- Express ∑_{y ∈ YH} td M y and ∑_{z ∈ ZH} (4 - td M z) via H1!
  have hsum_YH_eq : ∑ y ∈ YH, td M y = 2 * YH.card - (YH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : YH ∩ H1 ⊆ YH) (f := fun y => td M y)
    have h1 : ∑ y ∈ YH ∩ H1, td M y = (YH ∩ H1).card := by
      calc _ = ∑ _y ∈ YH ∩ H1, 1 := sum_congr rfl fun y hy => (mem_filter.mp (mem_inter.mp hy).2).2
        _ = (YH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ y ∈ YH \ (YH ∩ H1), td M y = 2 * (YH.card - (YH ∩ H1).card) := by
      calc _ = ∑ _y ∈ YH \ (YH ∩ H1), 2 := sum_congr rfl fun y hy => by
                have hyH := (mem_inter.mp (mem_sdiff.mp hy).1).2
                rcases high_td_pd hC h8 hyH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_filter.mpr ⟨hyH, h1'⟩⟩) (mem_sdiff.mp hy).2
                · exact h2'
        _ = 2 * (YH \ (YH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (YH.card - (YH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : YH ∩ H1 ⊆ YH); omega
  have hsum_ZH_eq : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card + (ZH ∩ H1).card := by
    have hsp := sum_sdiff (inter_subset_left : ZH ∩ H1 ⊆ ZH) (f := fun z => 4 - td M z)
    have h1 : ∑ z ∈ ZH ∩ H1, (4 - td M z) = 3 * (ZH ∩ H1).card := by
      calc _ = ∑ _z ∈ ZH ∩ H1, 3 := sum_congr rfl fun z hz => by have := (mem_filter.mp (mem_inter.mp hz).2).2; omega
        _ = 3 * (ZH ∩ H1).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ z ∈ ZH \ (ZH ∩ H1), (4 - td M z) = 2 * (ZH.card - (ZH ∩ H1).card) := by
      calc _ = ∑ _z ∈ ZH \ (ZH ∩ H1), 2 := sum_congr rfl fun z hz => by
                have hzH := (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).2
                rcases high_td_pd hC h8 hzH with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hz).1, mem_filter.mpr ⟨hzH, h1'⟩⟩) (mem_sdiff.mp hz).2
                · omega
        _ = 2 * (ZH \ (ZH ∩ H1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (ZH.card - (ZH ∩ H1).card) := by rw [card_sdiff_of_subset inter_subset_left]
    have hle := card_le_card (inter_subset_left : ZH ∩ H1 ⊆ ZH); omega
  have hH1_sp : (YH ∩ H1).card + (ZH ∩ H1).card + (if td M x = 1 then 1 else 0) = H1.card := by
    have hdj : Disjoint (YH ∩ H1) (ZH ∩ H1) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hu : (YH ∩ H1) ∪ (ZH ∩ H1) = H1.erase x := by
      ext w; simp only [mem_union, mem_inter, mem_erase, ZH, YH, H1, mem_sdiff, mem_filter]
      constructor
      · rintro (⟨⟨hwY, hwH⟩, _, hw1⟩ | ⟨⟨⟨hwnx, hwH⟩, _⟩, _, hw1⟩)
        · exact ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwY)).1).symm, hwH, hw1⟩
        · exact ⟨hwnx, hwH, hw1⟩
      · rintro ⟨hwnx, hwH, hw1⟩
        by_cases hwY : w ∈ Y
        · exact Or.inl ⟨⟨hwY, hwH⟩, hwH, hw1⟩
        · exact Or.inr ⟨⟨⟨hwnx, hwH⟩, fun h => hwY h.1⟩, hwH, hw1⟩
    have hc' : (YH ∩ H1).card + (ZH ∩ H1).card = (H1.erase x).card := by rw [← card_union_of_disjoint hdj, hu]
    by_cases hx1 : td M x = 1
    · have hx1' : x ∈ H1 := mem_filter.mpr ⟨hxH, hx1⟩
      rw [if_pos hx1, hc', card_erase_of_mem hx1']; omega
    · have hxn1 : x ∉ H1 := fun h => hx1 (mem_filter.mp h).2
      rw [if_neg hx1, hc', erase_eq_of_notMem hxn1]; omega
  -- Helper: if z ∈ ZH has pz z ≥ 1, then rd M A z ∈ {5, 6}, and pz z + xhit z ≤ (pd M z - rd M A z)!
  have hz_rd_bd (z : V) (hz : z ∈ ZH) (hpz1 : 1 ≤ pz z) :
      (rd M A z = 5 ∨ rd M A z = 6) ∧ pz z + xhit z ≤ pd M z - rd M A z ∧
      (∀ w ∈ ZH.erase z, (∃ j, (({z, w} : B), j) ∈ A) → pz z + xhit z + 1 ≤ pd M z - rd M A z) := by
    obtain ⟨p0, hp0m⟩ := card_pos.mp hpz1
    obtain ⟨hp0P, hzp0⟩ := mem_filter.mp hp0m
    obtain ⟨_, y0, hy0Y, z', _, hp01, hrz'⟩ := hP_prop p0 hp0P
    have hzz' : z = z' := by
      have : z ∈ ({y0, z'} : B) := hp01 ▸ hzp0; simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h ▸ hy0Y, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
    subst hzz'
    have hrz6 : rd M A z ≤ 6 := degree_six_bound hC h8 hc hpaired hA hm hcard z
    have hracz := rd_add_ac hA z
    have hPsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have hbd1 : pz z + xhit z ≤ ac A z := by
      dsimp [xhit, pz]
      split_ifs with hxh
      · obtain ⟨ix, hixA⟩ := hxh
        have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h =>
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
        have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩)
        rw [card_insert_of_notMem hnotP] at hc'; exact hc'
      · exact card_le_card hPsub
    refine ⟨by omega, by omega, fun w hw ⟨jw, hjwA⟩ => ?_⟩
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hw_nY : w ∉ Y := fun h => (mem_sdiff.mp (mem_erase.mp hw).2).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2⟩)
    have hwx : w ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).1
    have hzw_nP : (({z, w} : B), jw) ∉ P.filter (fun p => z ∈ p.1) := fun h => by
      obtain ⟨_, y1, hy1Y, _, _, h1, _⟩ := hP_prop _ (mem_filter.mp h).1
      dsimp at h1
      have : y1 ∈ ({z, w} : B) := by rw [h1]; simp
      simp only [mem_insert, mem_singleton] at this
      exact this.elim (fun he => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨he ▸ hy1Y, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩))
        (fun he => hw_nY (he ▸ hy1Y))
    dsimp [xhit, pz]
    split_ifs with hxh
    · obtain ⟨ix, hixA⟩ := hxh
      have hnotP : (({x, z} : B), ix) ∉ P.filter (fun p => z ∈ p.1) := fun h =>
        (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩))
      have hne_xw : (({z, w} : B), jw) ≠ (({x, z} : B), ix) := fun h => by
        have h1 : ({z, w} : B) = {x, z} := congrArg Prod.fst h
        have : w ∈ ({x, z} : B) := by rw [← h1]; simp
        simp only [mem_insert, mem_singleton] at this; exact this.elim hwx hwz
      have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hjwA, by simp⟩,
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hixA, by simp⟩, hPsub⟩⟩)
      rw [card_insert_of_notMem (by simp [hne_xw, hzw_nP]), card_insert_of_notMem hnotP] at hc'
      change (P.filter fun p => z ∈ p.1).card + 1 + 1 ≤ ac A z at hc'; omega
    · have hc' := card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hjwA, by simp⟩, hPsub⟩)
      rw [card_insert_of_notMem hzw_nP] at hc'; change (P.filter fun p => z ∈ p.1).card + 1 ≤ ac A z at hc'; omega
  -- Helper: pairwise constraint on {z1, z2} ⊆ ZH!
  -- If z1 ≠ z2 ∈ ZH, at least one in H2, no ({z1,z2},j) ∈ A, AND either (rd z1 = 5 ∧ rd z2 = 5 ∧ (pz z1 ≥ 2 ∨ pz z2 ≥ 2))
  -- OR (rd z1 = 6 ∧ rd z2 = 6), then ∃ t ∈ Triples M, z1 ∈ t ∧ z2 ∈ t!
  have hpair_in_triple (z1 z2 : V) (hz1 : z1 ∈ ZH) (hz2 : z2 ∈ ZH) (h12 : z1 ≠ z2)
      (hH2_one : td M z1 = 2 ∨ td M z2 = 2)
      (hnoA : ¬ ∃ j, (({z1, z2} : B), j) ∈ A)
      (hforb : (rd M A z1 = 5 ∧ rd M A z2 = 5 ∧ (2 ≤ pz z1 ∨ 2 ≤ pz z2)) ∨ (rd M A z1 = 6 ∧ rd M A z2 = 6)) :
      ∃ t ∈ Triples M, z1 ∈ t ∧ z2 ∈ t := by
    have hnot_rem : ({z1, z2} : B) ∉ remaining M A := fun hrem => by
      rcases hforb with ⟨hr1, hr2, hp2⟩ | ⟨hr1, hr2⟩
      · have hz1x : z1 ≠ x := (mem_erase.mp (mem_sdiff.mp hz1).1).1
        have hz2x : z2 ≠ x := (mem_erase.mp (mem_sdiff.mp hz2).1).1
        have hz1nY : z1 ∉ Y := fun h => (mem_sdiff.mp hz1).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz1).1).2⟩)
        have hz2nY : z2 ∉ Y := fun h => (mem_sdiff.mp hz2).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz2).1).2⟩)
        have hP_sub : P ⊆ A := filter_subset _ _
        have hP_F : ∀ p ∈ P, p.2 ∉ used c A x := fun p hp => (mem_sdiff.mp (mem_filter.mp hp).2.1).2
        rcases hp2 with hp1 | hp2'
        · have hPY : ∀ p ∈ P, z1 ∈ p.1 → ∃ y ∈ Y, p.1 = {y, z1} := fun p hp hz1p => by
            obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hP_prop p hp
            have hmem : z1 ∈ ({y, z'} : B) := hp1' ▸ hz1p
            have hzz' : z1 = z' := (mem_insert.mp hmem).resolve_left (fun h => hz1nY (h ▸ hyY)) |> mem_singleton.mp
            exact ⟨y, hyY, hzz' ▸ hp1'⟩
          have := edge_color7 hC h8 hc hA hm hcard hrx6 hr1 hr2 hz1x hz2x hrem P hP_sub hP_F hPY hz1nY hz2nY
          change pz z1 ≤ 1 at this; omega
        · have hPY : ∀ p ∈ P, z2 ∈ p.1 → ∃ y ∈ Y, p.1 = {y, z2} := fun p hp hz2p => by
            obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hP_prop p hp
            have hmem : z2 ∈ ({y, z'} : B) := hp1' ▸ hz2p
            have hzz' : z2 = z' := (mem_insert.mp hmem).resolve_left (fun h => hz2nY (h ▸ hyY)) |> mem_singleton.mp
            exact ⟨y, hyY, hzz' ▸ hp1'⟩
          have := edge_color7 hC h8 hc hA hm hcard hrx6 hr2 hr1 hz2x hz1x (by rw [pair_comm]; exact hrem) P hP_sub hP_F hPY hz2nY hz1nY
          change pz z2 ≤ 1 at this; omega
      · have hcov := no_add hA hm hcard (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
        have hu1 := load_bound_nine hC h8 hc hA z1; have hu2 := load_bound_nine hC h8 hc hA z2
        have hle := card_union_le (used c A z1) (used c A z2)
        rw [hcov, card_univ, Fintype.card_fin] at hle; omega
    have hnotP : ({z1, z2} : B) ∉ Pairs M := fun hP => by
      have himg : ({z1, z2} : B) ∈ A.image Prod.fst := by by_contra hni; exact hnot_rem (mem_sdiff.mpr ⟨hP, hni⟩)
      obtain ⟨⟨e, j⟩, hjA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq; exact hnoA ⟨j, he_eq ▸ hjA⟩
    rcases hH2_one with h1 | h2
    · have hp7 : pd M z1 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz1).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      exact t1314_exact_cover hC (by omega : 2 * td M z1 + pd M z1 = 11) h12.symm hnotP
    · have hp7 : pd M z2 = 7 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz2).1).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      obtain ⟨t, ht, h2t, h1t⟩ := t1314_exact_cover hC (by omega : 2 * td M z2 + pd M z2 = 11) h12 (by rw [pair_comm]; exact hnotP)
      exact ⟨t, ht, h1t, h2t⟩
  -- Helper: if ∃ t ∈ Triples M with z1, z2 ∈ t (for z1, z2 ∈ ZH), that pair contributes to (pairs of H \ {x} covered by triples),
  -- whose total is ≤ tHnx + (Tx.filter (fun t => (t ∩ H).card = 3)).card!
  -- Even simpler: let Hnx := H.erase x; the set of 2-subsets of Hnx covered by triples has card
  --   ≤ tHnx + (Tx.filter (fun t => (t ∩ H).card = 3)).card!
  have hHnx_pairs_bd (Q : Finset B) (hQ_sub : Q ⊆ (H.erase x).powersetCard 2)
      (hQ_cov : ∀ e ∈ Q, ∃ t ∈ Triples M, e ⊆ t) :
      Q.card ≤ tHnx + (Tx.filter fun t => (t ∩ H).card = 3).card := by
    have hsub : Q ⊆ ((Triples M) \ Tx).biUnion (fun t => (t ∩ H).powersetCard 2) ∪
        (Tx.filter fun t => (t ∩ H).card = 3).biUnion (fun t => (t ∩ H.erase x).powersetCard 2) := by
      intro e he
      obtain ⟨t, ht, het⟩ := hQ_cov e he
      have heH : e ⊆ H := (mem_powersetCard.mp (hQ_sub he)).1.trans (erase_subset _ _)
      have he2 : e.card = 2 := (mem_powersetCard.mp (hQ_sub he)).2
      by_cases hxt : x ∈ t
      · refine mem_union_right _ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hxt⟩, ?_⟩,
          mem_powersetCard.mpr ⟨subset_inter het (mem_powersetCard.mp (hQ_sub he)).1, he2⟩⟩)
        have hxn : x ∉ e := fun hx => (mem_erase.mp ((mem_powersetCard.mp (hQ_sub he)).1 hx)).1 rfl
        have hsub3 : insert x e ⊆ t ∩ H := insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hxt, hxH⟩, subset_inter het heH⟩
        have hc3 := card_le_card hsub3; rw [card_insert_of_notMem hxn, he2] at hc3
        have hle3 := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (h3_triples hC t ht)); omega
      · exact mem_union_left _ (mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨ht, fun h => hxt (mem_filter.mp h).2⟩,
          mem_powersetCard.mpr ⟨subset_inter het heH, he2⟩⟩)
    calc Q.card ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ (∑ t ∈ (Triples M) \ Tx, ((t ∩ H).powersetCard 2).card) +
          ∑ t ∈ Tx.filter (fun t => (t ∩ H).card = 3), ((t ∩ H.erase x).powersetCard 2).card :=
          Nat.add_le_add card_biUnion_le card_biUnion_le
      _ = tHnx + (Tx.filter fun t => (t ∩ H).card = 3).card := by
          congr 1
          · exact sum_congr rfl fun t _ => card_powersetCard 2 (t ∩ H)
          · calc _ = ∑ _t ∈ Tx.filter (fun t => (t ∩ H).card = 3), 1 := sum_congr rfl fun t ht => by
                      have h3 : (t ∩ H).card = 3 := (mem_filter.mp ht).2
                      have hxt : x ∈ t := (mem_filter.mp (mem_filter.mp ht).1).2
                      have heq : t ∩ H.erase x = (t ∩ H).erase x := by ext w; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
                      rw [card_powersetCard, heq, card_erase_of_mem (mem_inter.mpr ⟨hxt, hxH⟩), h3]; decide
              _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  -- Now split cleanly on x ∈ H1 vs x ∈ H2!
  rw [if_neg (by omega : td M x ≠ 1)] at hH1_sp
  obtain ⟨ta, tb, htab, hTx_eq⟩ := card_eq_two.mp (by exact htx2 : Tx.card = 2)
  have hta_Tx : ta ∈ Tx := hTx_eq.symm ▸ mem_insert_self ta {tb}
  have htb_Tx : tb ∈ Tx := hTx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self tb)
  have htaM : ta ∈ Triples M := (mem_filter.mp hta_Tx).1
  have htbM : tb ∈ Triples M := (mem_filter.mp htb_Tx).1
  have hta_x : x ∈ ta := (mem_filter.mp hta_Tx).2
  have htb_x : x ∈ tb := (mem_filter.mp htb_Tx).2
  have hsx_eq : sx = ((ta ∩ H).card - 1) + ((tb ∩ H).card - 1) := by dsimp [sx]; rw [hTx_eq, sum_pair htab]
  have htHx_eq : tHx = (ta ∩ H).card.choose 2 + (tb ∩ H).card.choose 2 := by dsimp [tHx]; rw [hTx_eq, sum_pair htab]
  have hta_bd : 1 ≤ (ta ∩ H).card ∧ (ta ∩ H).card ≤ 3 :=
    ⟨card_pos.mpr ⟨x, mem_inter.mpr ⟨hta_x, hxH⟩⟩, (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC ta htaM))⟩
  have htb_bd : 1 ≤ (tb ∩ H).card ∧ (tb ∩ H).card ≤ 3 :=
    ⟨card_pos.mpr ⟨x, mem_inter.mpr ⟨htb_x, hxH⟩⟩, (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC tb htbM))⟩
  -- Notice: if sx = 0, killed by Step 1 (`t13_hi4_no_rd6_sx0`)!
  by_cases hsx0 : sx = 0
  · exact t13_hi4_no_rd6_sx0 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard hxH hrx6 hsx0 (Or.inl htx2)
  -- Also for x ∈ H2 (2*td x + pd x = 11), every z ∈ ZH with xhit z = 0 must lie in CovH(x) (size sx)!
  let CovH := Tx.biUnion fun t => (t ∩ H).erase x
  have hCovH_c : CovH.card = sx := by
    have hpw : (Tx : Set B).PairwiseDisjoint fun t => (t ∩ H).erase x := fun t1 ht1 t2 ht2 h12 => by
      rw [Function.onFun, disjoint_left]; intro w h1 h2
      have hsub : ({x, w} : B) ⊆ t1 ∩ t2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp h1).2).1, (mem_inter.mp (mem_erase.mp h2).2).1⟩
      have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
      rw [card_pair (mem_erase.mp h1).1.symm] at hc'; omega
    dsimp [CovH, sx]; rw [card_biUnion hpw]
    exact sum_congr rfl fun t ht => card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hxH⟩)
  have hnon_xhit_sub : (ZH.filter fun z => xhit z = 0) ⊆ CovH := fun z hz => by
    obtain ⟨hzZ, hxh0⟩ := mem_filter.mp hz
    have hzx : z ≠ x := (mem_erase.mp (mem_sdiff.mp hzZ).1).1
    have hznY : z ∉ Y := fun h => (mem_sdiff.mp hzZ).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hzZ).1).2⟩)
    have hnp : ({x, z} : B) ∉ Pairs M := fun hP => by
      have himg : ({x, z} : B) ∈ A.image Prod.fst := by by_contra hni; exact hznY (mem_nb.mpr (mem_sdiff.mpr ⟨hP, hni⟩))
      obtain ⟨⟨e, i⟩, hiA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq
      dsimp [xhit] at hxh0; rw [if_pos ⟨i, he_eq ▸ hiA⟩] at hxh0; omega
    obtain ⟨t, ht, hxt, hzt⟩ := t1314_exact_cover hC (by omega : 2 * td M x + pd M x = 11) hzx hnp
    exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hxt⟩, mem_erase.mpr ⟨hzx, mem_inter.mpr ⟨hzt, (mem_erase.mp (mem_sdiff.mp hzZ).1).2⟩⟩⟩
  have hxh_lb : ZH.card ≤ sx + ∑ z ∈ ZH, xhit z := by
    have hsp := card_filter_add_card_filter_not (s := ZH) (p := fun z => xhit z = 0)
    have h1 : (ZH.filter fun z => xhit z = 0).card ≤ sx := hCovH_c ▸ card_le_card hnon_xhit_sub
    have h2 : (ZH.filter fun z => ¬ xhit z = 0).card ≤ ∑ z ∈ ZH, xhit z := by
      calc _ = ∑ _z ∈ ZH.filter (fun z => ¬ xhit z = 0), 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ ZH.filter (fun z => ¬ xhit z = 0), xhit z := sum_le_sum fun z hz => by have := (mem_filter.mp hz).2; omega
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    omega
  -- Since tHx ≤ 3, the only nonzero patterns ({(ta∩H).card, (tb∩H).card}) are:
  --   (P1) {2, 1}: sx = 1, tHx = 1, CovR.card = 3, YR.card ≤ 5!
  --   (P2) {2, 2}: sx = 2, tHx = 2, CovR.card = 2, h1 = 1, ER + tHnx ≤ 1!
  --   (P3) {3, 1}: sx = 2, tHx = 3, CovR.card = 2, h1 = 1, ER = 0, tHnx = 0!
  have hpat : (sx = 1 ∧ tHx = 1 ∧ (((ta ∩ H).card = 2 ∧ (tb ∩ H).card = 1) ∨ ((ta ∩ H).card = 1 ∧ (tb ∩ H).card = 2))) ∨
              (sx = 2 ∧ tHx = 2 ∧ (ta ∩ H).card = 2 ∧ (tb ∩ H).card = 2) ∨
              (sx = 2 ∧ tHx = 3 ∧ (((ta ∩ H).card = 3 ∧ (tb ∩ H).card = 1) ∨ ((ta ∩ H).card = 1 ∧ (tb ∩ H).card = 3))) := by
    have ha1 := hta_bd.1; have ha3 := hta_bd.2; have hb1 := htb_bd.1; have hb3 := htb_bd.2
    have hle3 : tHx ≤ 3 := by omega
    interval_cases ha : (ta ∩ H).card <;> interval_cases hb : (tb ∩ H).card <;>
      norm_num [Nat.choose] at hsx_eq htHx_eq
    all_goals omega
  change tHx = 3 at htHx3
  have ⟨hsx2, h31⟩ : sx = 2 ∧ (((ta ∩ H).card = 3 ∧ (tb ∩ H).card = 1) ∨ ((ta ∩ H).card = 1 ∧ (tb ∩ H).card = 3)) := by
    rcases hpat with ⟨_, h1, _⟩ | ⟨_, h2, _, _⟩ | ⟨hs, _, h31⟩
    · omega
    · omega
    · exact ⟨hs, h31⟩
  have hH1_1 : H1.card = 1 := by omega
  have hER0 : ER.card = 0 := by omega
  have htHnx0 : tHnx = 0 := by omega
  have hPR0 : ∑ z ∈ R \ YR, pz z = 0 := hPR_bd.1 (by omega)
  -- WLOG rename (t3H, t1H) so |t3H ∩ H| = 3, |t1H ∩ H| = 1!
  have hex_31 : ∃ t3H t1H : B, Tx = {t3H, t1H} ∧ t3H ≠ t1H ∧ (t3H ∩ H).card = 3 ∧ (t1H ∩ H).card = 1 := by
    rcases h31 with ⟨h3, h1⟩ | ⟨h1, h3⟩
    · exact ⟨ta, tb, hTx_eq, htab, h3, h1⟩
    · exact ⟨tb, ta, by rw [hTx_eq]; exact Finset.pair_comm ta tb, htab.symm, h3, h1⟩
  obtain ⟨t3H, t1H, hTx31, ht31_ne, ht3H_3, ht1H_1⟩ := hex_31
  have ht3H_Tx : t3H ∈ Tx := hTx31.symm ▸ mem_insert_self t3H {t1H}
  have ht1H_Tx : t1H ∈ Tx := hTx31.symm ▸ mem_insert_of_mem (mem_singleton_self t1H)
  have ht3H_M : t3H ∈ Triples M := (mem_filter.mp ht3H_Tx).1
  have ht1H_M : t1H ∈ Triples M := (mem_filter.mp ht1H_Tx).1
  have ht3H_x : x ∈ t3H := (mem_filter.mp ht3H_Tx).2
  have ht1H_x : x ∈ t1H := (mem_filter.mp ht1H_Tx).2
  have hYR_cases : YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 ∨ YR.card = 6 := by omega
  rcases hYR_cases with h3 | h4 | h5 | h6
  · rw [h3] at hTF4; omega
  · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; omega
  · -- YR = 5, YH = 1, ZH = 2: Line 7 (Case C of `t13_hi4_yr5_er0_contra`)!
    rw [h5] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
    have hZH1_1 : (ZH ∩ H1).card = 1 := by omega
    have hYH1_0 : (YH ∩ H1).card = 0 := by omega
    have hxh_ZH0 : ∑ z ∈ ZH, xhit z = 0 := by omega
    have hTF17 : ∑ T ∈ TF, (T.1 ∩ YR).card = 17 := by omega
    have hTFYH2 : ∑ T ∈ TF, (T.1 ∩ YH).card = 2 := by omega
    have hH_inc : (∑ t ∈ Tx, (t ∩ H).card) + 2 ≥ ∑ v ∈ H, td M v - 1 := by
      rw [hTx31, sum_pair ht31_ne]; omega
    have hfree1 : freeR.card = 1 := by omega
    obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hfree1
    have hu0_free : u0 ∈ freeR := hu0_eq.symm ▸ mem_singleton_self u0
    have hxh_u0 : xhit u0 = 1 := by rw [hu0_eq, sum_singleton] at hdrop; omega
    have hix_ex : ∃ ix, (({x, u0} : B), ix) ∈ A := by
      by_contra hno; dsimp [xhit] at hxh_u0; rw [if_neg hno] at hxh_u0; omega
    have hR3_split (t : B) (ht : t ∈ Tx) : (t ∩ (R \ YR)).card = 3 - (t ∩ H).card := by
      have hsub_R3 : t ∩ R ⊆ R \ YR := fun w hw => mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun h =>
        disjoint_left.mp hCov_dj (mem_biUnion.mpr ⟨t, ht, hw⟩) (mem_inter.mp h).1⟩
      have heq : t ∩ (R \ YR) = t ∩ R := by
        ext w; simp only [mem_inter, mem_sdiff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (mem_sdiff.mp (hsub_R3 (mem_inter.mpr ⟨h1, h2⟩))).2⟩⟩
      rw [heq]
      have hsp := card_sdiff_add_card_inter t H
      have heq2 : t \ H = t ∩ R := by ext w; simp [R]
      rw [heq2, h3_triples hC t (mem_filter.mp ht).1] at hsp; omega
    exact t13_hi4_yr5_er0_contra hC h8 h13 hhi4 hc hpaired hA hxH htx2 hpx7 hrx6 h5 hTF17 hTFYH2 hH_inc
      (Or.inr ⟨by change CovR.card = 2; omega, t3H, t1H, hTx31, ht31_ne,
        by change (t3H ∩ (R \ YR)).card = 0; have := hR3_split t3H (hTx31.symm ▸ mem_insert_self t3H {t1H}); omega,
        by change (t1H ∩ (R \ YR)).card = 2; have := hR3_split t1H (hTx31.symm ▸ mem_insert_of_mem (mem_singleton_self t1H)); omega,
        u0, hu0_free, hix_ex⟩)
  · -- YR = 6, YH = 0, ZH = 3, freeR.card = 0, xhit on ZH = 1, sum pz ≥ 5 (Lines 8, 9, 10, 11)!
    rw [h6] at hTF2 hfree_c; norm_num [Nat.choose] at hTF2
    have hxh_eq1 : ∑ z ∈ ZH, xhit z = 1 := by omega
    have hsum_pz_ge5 : 5 ≤ ∑ z ∈ ZH, pz z := by omega
    -- Find unique z0 ∈ ZH \ t3H! Since tHnx = 0 and |t1H ∩ H| = 1, z0 has s_{z0} = 0!
    have hex_z0 : ∃ z0 ∈ ZH, z0 ∉ t3H := by
      by_contra! hall
      have hsub : insert x ZH ⊆ t3H ∩ H := insert_subset_iff.mpr ⟨mem_inter.mpr ⟨ht3H_x, hxH⟩,
        fun z hz => mem_inter.mpr ⟨hall z hz, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩⟩
      have hc' := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl), show ZH.card = 3 by omega] at hc'; omega
    obtain ⟨z0, hz0Z, hz0_nt3H⟩ := hex_z0
    have hz0_sx0 : ∑ t ∈ (Triples M).filter (z0 ∈ ·), ((t ∩ H).card - 1) = 0 :=
      sum_eq_zero fun t ht => by
        by_cases hxt : x ∈ t
        · have htTx : t ∈ Tx := mem_filter.mpr ⟨(mem_filter.mp ht).1, hxt⟩
          rw [hTx31] at htTx; simp only [mem_insert, mem_singleton] at htTx
          rcases htTx with rfl | rfl
          · exact absurd (mem_filter.mp ht).2 hz0_nt3H
          · omega
        · have ht_nTx : t ∈ (Triples M) \ Tx := mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun h => hxt (mem_filter.mp h).2⟩
          have h0 := (single_le_sum (f := fun t => (t ∩ H).card.choose 2) (fun _ _ => Nat.zero_le _) ht_nTx).trans (le_of_eq htHnx0)
          have h3 := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (h3_triples hC t (mem_filter.mp ht).1))
          have hle1 : (t ∩ H).card ≤ 1 := by
            by_contra! hgt1
            have : 1 ≤ (t ∩ H).card.choose 2 := by interval_cases (t ∩ H).card <;> decide
            omega
          omega
    -- By Step 1 (`t13_hi4_no_rd6_sx0` with H1.card = 1, ER = 0), rd M A z0 ≠ 6!
    have hrz0_ne6 : rd M A z0 ≠ 6 := fun hr6 =>
      t13_hi4_no_rd6_sx0 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard (mem_erase.mp (mem_sdiff.mp hz0Z).1).2 hr6 hz0_sx0 (Or.inr ⟨hH1_1, hER0⟩)
    -- Also z0 ∉ CovH (since CovH = (t3H ∩ H).erase x!), so xhit z0 = 1!
    have hYH1_0 : (YH ∩ H1).card = 0 := by have := card_le_card (inter_subset_left : YH ∩ H1 ⊆ YH); omega
    have hz0_nCovH : z0 ∉ CovH := fun hC' => by
      obtain ⟨t0, ht0x, hz0t0⟩ := mem_biUnion.mp hC'
      rw [hTx31] at ht0x; simp only [mem_insert, mem_singleton] at ht0x
      rcases ht0x with ht0_eq | ht0_eq
      · rw [ht0_eq] at hz0t0; exact hz0_nt3H (mem_inter.mp (mem_erase.mp hz0t0).2).1
      · rw [ht0_eq] at hz0t0
        have hsub2 : ({x, z0} : B) ⊆ t1H ∩ H := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨mem_inter.mpr ⟨ht1H_x, hxH⟩, (mem_erase.mp hz0t0).2⟩
        have hc2 := card_le_card hsub2
        rw [card_pair (mem_erase.mp (mem_sdiff.mp hz0Z).1).1.symm] at hc2; omega
    have hxh_z0 : xhit z0 = 1 := by
      have hne0 : xhit z0 ≠ 0 := fun h0 => hz0_nCovH (hnon_xhit_sub (mem_filter.mpr ⟨hz0Z, h0⟩))
      dsimp [xhit] at hne0 ⊢; split_ifs at hne0 ⊢ <;> omega
    obtain ⟨a, b, hab, her_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hz0Z]; omega : (ZH.erase z0).card = 2)
    have haZ : a ∈ ZH := (mem_erase.mp (her_eq.symm ▸ mem_insert_self a {b})).2
    have hbZ : b ∈ ZH := (mem_erase.mp (her_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have haz0 : a ≠ z0 := (mem_erase.mp (her_eq.symm ▸ mem_insert_self a {b})).1
    have hbz0 : b ≠ z0 := (mem_erase.mp (her_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).1
    have hZH_3 : ZH = {z0, a, b} := by have := insert_erase hz0Z; rw [her_eq] at this; exact this.symm
    have hsum_pz3 : pz z0 + pz a + pz b = ∑ z ∈ ZH, pz z := by
      rw [hZH_3, sum_insert (by simp [haz0.symm, hbz0.symm]), sum_pair hab]; ring
    have hsum_xh3 : xhit z0 + xhit a + xhit b = 1 := by
      rw [hZH_3, sum_insert (by simp [haz0.symm, hbz0.symm]), sum_pair hab] at hxh_eq1; omega
    have hsum_43 : (4 - td M z0) + (4 - td M a) + (4 - td M b) = 7 := by
      have h7 : ∑ z ∈ ZH, (4 - td M z) = 7 := by omega
      rw [hZH_3, sum_insert (by simp [haz0.symm, hbz0.symm]), sum_pair hab] at h7; omega
    have hpt0 := hZH_pt z0 hz0Z; have hpta := hZH_pt a haZ; have hptb := hZH_pt b hbZ
    have hno_tr (w : V) (hwZ : w ∈ ZH) (hwne : w ≠ z0) : ¬ ∃ t ∈ Triples M, z0 ∈ t ∧ w ∈ t := fun ⟨t, ht, hz0t, hwt⟩ => by
      have h0 := (single_le_sum (f := fun t => (t ∩ H).card - 1) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨ht, hz0t⟩)).trans (le_of_eq hz0_sx0)
      have hsub : ({z0, w} : B) ⊆ t ∩ H := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> [exact mem_inter.mpr ⟨hz0t, (mem_erase.mp (mem_sdiff.mp hz0Z).1).2⟩;
                                      exact mem_inter.mpr ⟨hwt, (mem_erase.mp (mem_sdiff.mp hwZ).1).2⟩]
      have hc2 := card_le_card hsub; rw [card_pair hwne.symm] at hc2; omega
    have hH2_pair (u w : V) (hu : u ∈ ZH) (hw : w ∈ ZH) (huw : u ≠ w) : td M u = 2 ∨ td M w = 2 := by
      by_contra hboth; push Not at hboth
      have h1 : td M u = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hu).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have h2 : td M w = 1 := by rcases high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hw).1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hc2 := card_le_card (show ({u, w} : B) ⊆ ZH ∩ H1 by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_inter.mpr ⟨hu, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hu).1).2, h1⟩⟩,
               mem_inter.mpr ⟨hw, mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hw).1).2, h2⟩⟩⟩)
      rw [card_pair huw] at hc2; omega
    -- Split on pz z0 = 0 vs 1 ≤ pz z0!
    have ha_tp := high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp haZ).1).2
    have hb_tp := high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hbZ).1).2
    have hz0_tp := high_td_pd hC h8 (mem_erase.mp (mem_sdiff.mp hz0Z).1).2
    by_cases hpz0_0 : pz z0 = 0
    · -- pz z0 = 0 ⇒ pz a + pz b = 5, so one of {a, b} is H1 (pz=3, rd=5, rm=0) and the other is H2 (pz=2, rd=5, rm=0),
      -- z0 ∈ H2, TF sum = 19 (|TF| = 8 covers ≥ 14 of 15 pairs of YR), so ≥ 2 triples r1, r2 ∈ O3 have |r ∩ YR| ≤ 1,
      -- forcing z0 ∈ r2 (with c r2 = c t3H and |r2 ∩ (R \ YR)| = 1), while swapping the H1 vertex's 3 P-edges forces
      -- 3 colors of Fx into used z0, so 2 absorbed edges of z0 go to R \ YR (covering BOTH vertices of R \ YR),
      -- contradicting linearity with r2!
      have hpab5 : pz a + pz b = 5 := by omega
      have hTF19 : ∑ T ∈ TF, (T.1 ∩ YR).card = 19 := by omega
      have htd_z0_2 : td M z0 = 2 ∧ pd M z0 = 7 := by
        rcases ha_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hz0_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hex_h1 : ∃ h1v h2v : V, h1v ∈ ZH ∧ h2v ∈ ZH ∧ h1v ≠ h2v ∧ h1v ≠ z0 ∧ h2v ≠ z0 ∧
          td M h1v = 1 ∧ pd M h1v = 8 ∧ pz h1v = 3 ∧ rd M A h1v = 5 ∧
          td M h2v = 2 ∧ pd M h2v = 7 ∧ pz h2v = 2 ∧ rd M A h2v = 5 ∧
          t3H = {x, h1v, h2v} ∧
          (∀ w ∈ ZH.erase h1v, ¬ ∃ j, (({h1v, w} : B), j) ∈ A) ∧
          (∀ w ∈ ZH.erase h2v, ¬ ∃ j, (({h2v, w} : B), j) ∈ A) := by
        have ht3H_eq : t3H = {x, a, b} := by
          have hsub : ({x, a, b} : B) ⊆ t3H := by
            have h3 : t3H ∩ H ⊆ H.erase z0 := fun w hw => mem_erase.mpr ⟨fun h => hz0_nt3H (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
            have heq : t3H ∩ H = H.erase z0 := eq_of_subset_of_card_le h3 (by rw [card_erase_of_mem (mem_erase.mp (mem_sdiff.mp hz0Z).1).2, hhi4, ht3H_3])
            have heq2 : H.erase z0 = {x, a, b} := by
              have hsub2 : ({x, a, b} : B) ⊆ H.erase z0 := by
                simp only [insert_subset_iff, singleton_subset_iff]
                exact ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz0Z).1).1.symm, hxH⟩,
                       mem_erase.mpr ⟨haz0, (mem_erase.mp (mem_sdiff.mp haZ).1).2⟩,
                       mem_erase.mpr ⟨hbz0, (mem_erase.mp (mem_sdiff.mp hbZ).1).2⟩⟩
              exact (eq_of_subset_of_card_le hsub2 (by
                rw [card_erase_of_mem (mem_erase.mp (mem_sdiff.mp hz0Z).1).2, hhi4,
                    card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp haZ).1).1.symm, (mem_erase.mp (mem_sdiff.mp hbZ).1).1.symm]),
                    card_pair hab])).symm
            rw [← heq2, ← heq]; exact inter_subset_left
          exact (eq_of_subset_of_card_le hsub (by
            rw [h3_triples hC t3H ht3H_M,
                card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp haZ).1).1.symm, (mem_erase.mp (mem_sdiff.mp hbZ).1).1.symm]),
                card_pair hab])).symm
        obtain ⟨hra, hbda, hrma⟩ := hz_rd_bd a haZ (by rcases ha_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        obtain ⟨hrb, hbdb, hrmb⟩ := hz_rd_bd b hbZ (by rcases ha_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        rcases ha_tp with ⟨ha1, ha8⟩ | ⟨ha2, ha7⟩
        · rcases hb_tp with ⟨hb1, _⟩ | ⟨hb2, hb7⟩
          · exfalso; omega
          · have hra5 : rd M A a = 5 := by rcases hra with h | h <;> omega
            have hrb5 : rd M A b = 5 := by rcases hrb with h | h <;> omega
            exact ⟨a, b, haZ, hbZ, hab, haz0, hbz0, ha1, ha8, by omega, hra5, hb2, hb7, by omega, hrb5, ht3H_eq,
              fun w hw hA' => by have := hrma w hw hA'; omega, fun w hw hA' => by have := hrmb w hw hA'; omega⟩
        · rcases hb_tp with ⟨hb1, hb8⟩ | ⟨hb2, _⟩
          · have hra5 : rd M A a = 5 := by rcases hra with h | h <;> omega
            have hrb5 : rd M A b = 5 := by rcases hrb with h | h <;> omega
            exact ⟨b, a, hbZ, haZ, hab.symm, hbz0, haz0, hb1, hb8, by omega, hrb5, ha2, ha7, by omega, hra5,
              by rw [ht3H_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩,
              fun w hw hA' => by have := hrmb w hw hA'; omega, fun w hw hA' => by have := hrma w hw hA'; omega⟩
          · exfalso; omega
      obtain ⟨h1v, h2v, hh1Z, hh2Z, hh12, hh1z0, hh2z0, htd1, hpd1, hpz1, hrh1, htd2, hpd2, hpz2, hrh2, ht3H_eq, hnoA1, hnoA2⟩ := hex_h1
      -- Step A: O3 := (Triples M).attach.filter (c · ∈ used c A x ∧ x ∉ ·.1) has card 3, and ≥ 2 triples r1, r2 ∈ O3 have |r ∩ YR| ≤ 1!
      have h62 : (6 : ℕ).choose 2 = 15 := by decide
      have hTF_eq8 : TF.card = 8 := by omega
      have hdj_TF : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ YR).powersetCard 2 := by
        intro T1 _ T2 _ hne; rw [Function.onFun, disjoint_left]; intro e h1 h2
        have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter ((mem_powersetCard.mp h1).1.trans inter_subset_left) ((mem_powersetCard.mp h2).1.trans inter_subset_left)
        have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => hne (Subtype.ext h)))
        have := (mem_powersetCard.mp h1).2; omega
      have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ YR).card ≤ 3 + ((T.1 ∩ YR).powersetCard 2).card := by
        rw [card_powersetCard]
        have h3 : (T.1 ∩ YR).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
        interval_cases (T.1 ∩ YR).card <;> decide
      have hcov_ge14 : 14 ≤ (TF.biUnion fun T => (T.1 ∩ YR).powersetCard 2).card := by
        rw [card_biUnion hdj_TF]
        have hsum : 2 * ∑ T ∈ TF, (T.1 ∩ YR).card ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card := by
          rw [mul_sum]
          calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ YR).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
            _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ YR).powersetCard 2).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        omega
      let O3 := ((Triples M).attach.filter fun T => c T ∈ used c A x).filter fun T => x ∉ T.1
      have hTx_sub_used : (Triples M).attach.filter (fun T => x ∈ T.1) ⊆
          (Triples M).attach.filter (fun T => c T ∈ used c A x) := fun T hT =>
        mem_filter.mpr ⟨mem_attach _ _, mem_union_left _ (mem_tc.mpr ⟨T, (mem_filter.mp hT).2, rfl⟩)⟩
      have hO3_c : O3.card = 3 := by
        have hsp1 := card_filter_add_card_filter_not (s := (Triples M).attach) (p := fun T => c T ∈ used c A x)
        have hTF_eq : (Triples M).attach.filter (fun T => c T ∉ used c A x) = TF := by ext T; simp [TF, Fx]
        rw [hTF_eq, hTF_eq8, card_attach, h13] at hsp1
        have hsp2 := card_filter_add_card_filter_not
          (s := (Triples M).attach.filter fun T => c T ∈ used c A x) (p := fun T => x ∈ T.1)
        have hTx_eq' : ((Triples M).attach.filter (fun T => c T ∈ used c A x)).filter (fun T => x ∈ T.1) =
            (Triples M).attach.filter (fun T => x ∈ T.1) := by
          ext T; simp only [mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨mem_filter.mp (hTx_sub_used (mem_filter.mpr h)), h.2⟩⟩
        rw [hTx_eq'] at hsp2
        have hTx_card : ((Triples M).attach.filter fun T => x ∈ T.1).card = 2 := by
          change (ti (M := M) x).card = 2; rw [ti_card]; exact htx2
        rw [hTx_card] at hsp2
        change 2 + O3.card = ((Triples M).attach.filter fun T => c T ∈ used c A x).card at hsp2; omega
      have hO3_ge2_le1 : (O3.filter fun T => 2 ≤ (T.1 ∩ YR).card).card ≤ 1 := by
        by_contra! hgt1
        obtain ⟨T1, hT1, T2, hT2, hT12⟩ := one_lt_card.mp hgt1
        obtain ⟨e1, he1s, he1c⟩ := exists_subset_card_eq (mem_filter.mp hT1).2
        obtain ⟨e2, he2s, he2c⟩ := exists_subset_card_eq (mem_filter.mp hT2).2
        have he12 : e1 ≠ e2 := fun h => by
          have hsub : e1 ⊆ T1.1 ∩ T2.1 := subset_inter (he1s.trans inter_subset_left) ((h ▸ he2s).trans inter_subset_left)
          have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h' => hT12 (Subtype.ext h')))
          omega
        have he_not_TF (T : ↑(Triples M)) (hT : T ∈ O3) (e : B) (hes : e ⊆ T.1 ∩ YR) (hec : e.card = 2) :
            e ∉ TF.biUnion fun T' => (T'.1 ∩ YR).powersetCard 2 := fun hmem => by
          obtain ⟨T', hT'F, heT'⟩ := mem_biUnion.mp hmem
          have hne : T.1 ≠ T'.1 := fun h =>
            (mem_sdiff.mp (mem_filter.mp hT'F).2).2 (by rw [← Subtype.ext h]; exact (mem_filter.mp (mem_filter.mp hT).1).2)
          have hsub : e ⊆ T.1 ∩ T'.1 := subset_inter (hes.trans inter_subset_left) ((mem_powersetCard.mp heT').1.trans inter_subset_left)
          have hc' := (card_le_card hsub).trans (hlin_triples hC T.1 T.2 T'.1 T'.2 hne); omega
        have hdj_e : Disjoint ({e1, e2} : Finset B) (TF.biUnion fun T' => (T'.1 ∩ YR).powersetCard 2) :=
          disjoint_left.mpr fun e h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with heq | heq <;> rw [heq] at h2
            · exact he_not_TF T1 (mem_filter.mp hT1).1 e1 he1s he1c h2
            · exact he_not_TF T2 (mem_filter.mp hT2).1 e2 he2s he2c h2
        have hsub_all : ({e1, e2} : Finset B) ∪ (TF.biUnion fun T' => (T'.1 ∩ YR).powersetCard 2) ⊆ YR.powersetCard 2 :=
          union_subset (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
                           · exact mem_powersetCard.mpr ⟨he1s.trans inter_subset_right, he1c⟩
                           · exact mem_powersetCard.mpr ⟨he2s.trans inter_subset_right, he2c⟩)
            (biUnion_subset.mpr fun _ _ e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
        have hc' := card_le_card hsub_all
        rw [card_union_of_disjoint hdj_e, card_pair he12, card_powersetCard, h6, h62] at hc'; omega
      let O3_1 := O3.filter fun T => (T.1 ∩ YR).card ≤ 1
      have hO3_1_ge2 : 2 ≤ O3_1.card := by
        have hsp := card_filter_add_card_filter_not (s := O3) (p := fun T => (T.1 ∩ YR).card ≤ 1)
        have hneg : O3.filter (fun T => ¬ (T.1 ∩ YR).card ≤ 1) = O3.filter (fun T => 2 ≤ (T.1 ∩ YR).card) := by
          ext T; simp only [mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hneg] at hsp; change O3_1.card + (O3.filter fun T => 2 ≤ (T.1 ∩ YR).card).card = O3.card at hsp; omega
      obtain ⟨R1, hR1, R2, hR2, hR12⟩ := one_lt_card.mp (by omega : 1 < O3_1.card)
      -- Every T ∈ O3_1 has |T ∩ H| = 1, |T ∩ (R \ YR)| = 1, |T ∩ YR| = 1, and T ∩ H ⊆ {h2v, z0}!
      have hR2_eq_t1H : R \ YR = t1H ∩ R := by
        have hsub : t1H ∩ R ⊆ R \ YR := fun w hw => mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun h =>
          disjoint_left.mp hCov_dj (mem_biUnion.mpr ⟨t1H, ht1H_Tx, hw⟩) (mem_inter.mp h).1⟩
        have hc1 : (t1H ∩ R).card = 2 := by
          have hsp := card_sdiff_add_card_inter t1H H
          have heq : t1H \ H = t1H ∩ R := by ext w; simp [R]
          rw [heq, h3_triples hC t1H ht1H_M, ht1H_1] at hsp; omega
        exact (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8, h6, hc1])).symm
      obtain ⟨ix, hixA⟩ : ∃ ix, (({x, z0} : B), ix) ∈ A := by
        by_contra hno; dsimp [xhit] at hxh_z0; rw [if_neg hno] at hxh_z0; omega
      let T3H : ↑(Triples M) := ⟨t3H, ht3H_M⟩; let T1H : ↑(Triples M) := ⟨t1H, ht1H_M⟩
      have hux_eq : ({c T3H, c T1H, ix} : Finset I) = used c A x := by
        have hc1 : c T3H ≠ c T1H := hc T3H T1H (fun h => ht31_ne (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨ht3H_x, ht1H_x⟩⟩
        have hc2 : c T3H ≠ ix := fun h => disjoint_left.mp ((hA.1 _ hixA).2 T3H h) ht3H_x (by simp)
        have hc3 : c T1H ≠ ix := fun h => disjoint_left.mp ((hA.1 _ hixA).2 T1H h) ht1H_x (by simp)
        have hux3 : (used c A x).card = 3 := by rw [used_card hc hA x]; omega
        exact eq_of_subset_of_card_le
          (by simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_union_left _ (mem_tc.mpr ⟨T3H, ht3H_x, rfl⟩),
                     mem_union_left _ (mem_tc.mpr ⟨T1H, ht1H_x, rfl⟩),
                     mem_union_right _ (mem_pc.mpr ⟨_, hixA, by simp, rfl⟩)⟩)
          (by rw [card_insert_of_notMem (by simp [hc1, hc2]), card_pair hc3, hux3])
      have hO3_1_prop (T : ↑(Triples M)) (hT : T ∈ O3_1) :
          (T.1 ∩ (R \ YR)).Nonempty ∧ ((h2v ∈ T.1 ∧ c T = ix) ∨ (z0 ∈ T.1 ∧ c T = c T3H)) := by
        have hx_nT : x ∉ T.1 := (mem_filter.mp (mem_filter.mp hT).1).2
        have hT_nTx : T.1 ∈ (Triples M) \ Tx := mem_sdiff.mpr ⟨T.2, fun h => hx_nT (mem_filter.mp h).2⟩
        have hTH_le1 : (T.1 ∩ H).card ≤ 1 := by
          have h0 := (single_le_sum (f := fun t => (t ∩ H).card.choose 2) (fun _ _ => Nat.zero_le _) hT_nTx).trans (le_of_eq htHnx0)
          have h3 : (T.1 ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
          by_contra! hgt1
          have : 1 ≤ (T.1 ∩ H).card.choose 2 := by interval_cases (T.1 ∩ H).card <;> decide
          omega
        have hTR2_le1 : (T.1 ∩ (R \ YR)).card ≤ 1 := by
          rw [hR2_eq_t1H]
          have hne : T.1 ≠ t1H := fun h => hx_nT (h ▸ ht1H_x)
          exact (card_le_card (subset_inter inter_subset_left (inter_subset_right.trans inter_subset_left))).trans (hlin_triples hC T.1 T.2 t1H ht1H_M hne)
        have hTYR_le1 : (T.1 ∩ YR).card ≤ 1 := (mem_filter.mp hT).2
        have hpart3 : (T.1 ∩ H).card + (T.1 ∩ YR).card + (T.1 ∩ (R \ YR)).card = 3 := by
          have hsp1 := card_sdiff_add_card_inter T.1 H
          have heqR : T.1 \ H = T.1 ∩ R := by ext w; simp [R]
          have hsp2 := card_sdiff_add_card_inter (T.1 ∩ R) YR
          have heq1 : (T.1 ∩ R) ∩ YR = T.1 ∩ YR := by ext w; simp only [mem_inter]; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, (mem_inter.mp h3).2⟩, h3⟩⟩
          have heq2 : (T.1 ∩ R) \ YR = T.1 ∩ (R \ YR) := by ext w; simp [and_assoc]
          rw [heqR, h3_triples hC T.1 T.2] at hsp1; rw [heq1, heq2] at hsp2; omega
        have hTR2_ne : (T.1 ∩ (R \ YR)).Nonempty := card_pos.mp (by omega)
        have hTH_ne : (T.1 ∩ H).Nonempty := card_pos.mp (by omega)
        obtain ⟨h0, hh0⟩ := hTH_ne
        obtain ⟨hh0T, hh0H⟩ := mem_inter.mp hh0
        have hT_ne_T1H : T ≠ T1H := fun h => hx_nT (by have hval : T.1 = t1H := congrArg Subtype.val h; exact hval.symm ▸ ht1H_x)
        have hT_ne_T3H : T ≠ T3H := fun h => hx_nT (by have hval : T.1 = t3H := congrArg Subtype.val h; exact hval.symm ▸ ht3H_x)
        have hcT_ne_T1H : c T ≠ c T1H := hc T T1H hT_ne_T1H (by
          obtain ⟨u, hu⟩ := hTR2_ne; rw [hR2_eq_t1H] at hu
          exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp (mem_inter.mp hu).2).1⟩⟩)
        have hcT_2 : c T = c T3H ∨ c T = ix := by
          have hm : c T ∈ ({c T3H, c T1H, ix} : Finset I) := hux_eq.symm ▸ (mem_filter.mp (mem_filter.mp (mem_filter.mp hT).1).1).2
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact Or.inl h
          · exact absurd h hcT_ne_T1H
          · exact Or.inr h
        -- h0 ∈ H = {x, h1v, h2v, z0}: h0 ≠ x (hx_nT), h0 ≠ h1v (td h1v = 1 and h1v ∈ t3H)!
        have hHeq4 : ({x, h1v, h2v, z0} : B) = H := eq_of_subset_of_card_le
          (by simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨hxH, (mem_erase.mp (mem_sdiff.mp hh1Z).1).2, (mem_erase.mp (mem_sdiff.mp hh2Z).1).2, (mem_erase.mp (mem_sdiff.mp hz0Z).1).2⟩)
          (by rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hh1Z).1).1.symm, (mem_erase.mp (mem_sdiff.mp hh2Z).1).1.symm, (mem_erase.mp (mem_sdiff.mp hz0Z).1).1.symm]),
                  card_insert_of_notMem (by simp [hh12, hh1z0]), card_pair hh2z0, hhi4])
        rw [← hHeq4] at hh0H; simp only [mem_insert, mem_singleton] at hh0H
        rcases hh0H with h0_eq | h0_eq | h0_eq | h0_eq <;> rw [h0_eq] at hh0T
        · exact absurd hh0T hx_nT
        · exfalso
          have h1 : T.1 ∈ (Triples M).filter (h1v ∈ ·) := mem_filter.mpr ⟨T.2, hh0T⟩
          have h2 : t3H ∈ (Triples M).filter (h1v ∈ ·) := mem_filter.mpr ⟨ht3H_M, by rw [ht3H_eq]; simp⟩
          exact hT_ne_T3H (Subtype.ext (card_le_one.mp (by change td M h1v ≤ 1; omega) T.1 h1 t3H h2))
        · refine ⟨hTR2_ne, Or.inl ⟨hh0T, hcT_2.resolve_left fun h => hc T T3H hT_ne_T3H ⟨h2v, mem_inter.mpr ⟨hh0T, by change h2v ∈ t3H; rw [ht3H_eq]; simp⟩⟩ h⟩⟩
        · refine ⟨hTR2_ne, Or.inr ⟨hh0T, hcT_2.resolve_right fun h => disjoint_left.mp ((hA.1 _ hixA).2 T h) hh0T (by simp)⟩⟩
      obtain ⟨hR1_R2, hR1_or⟩ := hO3_1_prop R1 hR1
      obtain ⟨hR2_R2, hR2_or⟩ := hO3_1_prop R2 hR2
      -- One of R1, R2 MUST contain z0 and have color c T3H (because h2v has td = 2, already in t3H, so at most ONE of R1, R2 contains h2v)!
      have hex_Rz0 : ∃ Rz : ↑(Triples M), z0 ∈ Rz.1 ∧ c Rz = c T3H ∧ (Rz.1 ∩ (R \ YR)).Nonempty := by
        rcases hR1_or with ⟨hh2_1, _⟩ | ⟨hz0_1, hc1⟩
        · rcases hR2_or with ⟨hh2_2, _⟩ | ⟨hz0_2, hc2⟩
          · exfalso
            have hne1 : R1.1 ≠ t3H := fun h => (mem_filter.mp (mem_filter.mp hR1).1).2 (h ▸ ht3H_x)
            have hne2 : R2.1 ≠ t3H := fun h => (mem_filter.mp (mem_filter.mp hR2).1).2 (h ▸ ht3H_x)
            have hsub3 : ({t3H, R1.1, R2.1} : Finset B) ⊆ (Triples M).filter (h2v ∈ ·) := by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_filter.mpr ⟨ht3H_M, by rw [ht3H_eq]; simp⟩, mem_filter.mpr ⟨R1.2, hh2_1⟩, mem_filter.mpr ⟨R2.2, hh2_2⟩⟩
            have hc3 := card_le_card hsub3
            rw [card_insert_of_notMem (by simp [hne1.symm, hne2.symm]), card_pair (fun h => hR12 (Subtype.ext h))] at hc3
            change 3 ≤ td M h2v at hc3; omega
          · exact ⟨R2, hz0_2, hc2, hR2_R2⟩
        · exact ⟨R1, hz0_1, hc1, hR1_R2⟩
      obtain ⟨Rz, hz0_Rz, hcRz, u1, hu1_Rz⟩ := hex_Rz0
      obtain ⟨hu1_in, hu1_R2⟩ := mem_inter.mp hu1_Rz
      -- Step B: {z0, h1v} ∈ remaining M A (since s_{z0} = 0 and rm(h1v) = 0)!
      have hrem_z0h1 : ({z0, h1v} : B) ∈ remaining M A := by
        have hP : ({z0, h1v} : B) ∈ Pairs M := by
          by_contra hnp
          exact hno_tr h1v hh1Z hh1z0 (t1314_exact_cover hC (by omega : 2 * td M z0 + pd M z0 = 11) hh1z0 hnp)
        refine mem_sdiff.mpr ⟨hP, fun himg => ?_⟩
        obtain ⟨⟨e, j⟩, hjA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq
        exact hnoA1 z0 (mem_erase.mpr ⟨hh1z0.symm, hz0Z⟩) ⟨j, by rw [pair_comm]; exact he_eq ▸ hjA⟩
      -- Swapping each of h1v's 3 edges in P to x forces ALL 3 of their colors (in Fx) into used c A z0!
      have hP1_col_in_z0 : ((P.filter fun p => h1v ∈ p.1).image Prod.snd) ⊆ used c A z0 ∩ Fx := by
        intro f hf
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
        obtain ⟨hpP, hh1p⟩ := mem_filter.mp hp
        obtain ⟨_, y, hyY, z', _, hp1, _⟩ := hP_prop p hpP
        have hh1nY : h1v ∉ Y := fun h => (mem_sdiff.mp hh1Z).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hh1Z).1).2⟩)
        have hzz' : h1v = z' := by
          have : h1v ∈ ({y, z'} : B) := hp1 ▸ hh1p; simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left fun h => hh1nY (h ▸ hyY)
        have hp_pair : (({y, h1v} : B), p.2) ∈ A := by rcases p with ⟨e, j⟩; dsimp at hp1 ⊢; rw [← hzz'] at hp1; rw [← hp1]; exact (mem_filter.mp hpP).1
        have hfF : p.2 ∈ Fx := (mem_filter.mp hpP).2.1
        refine mem_inter.mpr ⟨?_, hfF⟩
        by_contra hf_nz0
        obtain ⟨hexy, hfxy⟩ := mem_sdiff.mp (mem_nb.mp hyY)
        have hh1x : h1v ≠ x := (mem_erase.mp (mem_sdiff.mp hh1Z).1).1
        let D := insert (({x, y} : B), p.2) (A.erase (({y, h1v} : B), p.2))
        have hD : Valid c D := swap_valid hA hp_pair (mem_sdiff.mp hfF).2 hexy hfxy
        obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne hexy) hh1x.symm (mem_pair_ne (hA.1 _ hp_pair).1) hp_pair hfxy
        obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
        have ht := score_transfer h8 hA hD hh1x.symm hxD hzD hrD
        have hs : score M D = score M A := ht.2 (by omega)
        have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
        have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
          hDc.symm ▸ hcard E hE (hh.trans hs)
        have hnot_D : ({z0, h1v} : B) ∉ D.image Prod.fst := fun himg => by
          obtain ⟨q, hqD, hq1⟩ := mem_image.mp himg
          rcases mem_insert.mp hqD with rfl | hqE
          · have : x ∈ ({z0, h1v} : B) := hq1 ▸ by simp
            simp only [mem_insert, mem_singleton] at this
            exact this.elim (mem_erase.mp (mem_sdiff.mp hz0Z).1).1.symm hh1x.symm
          · exact (mem_sdiff.mp hrem_z0h1).2 (mem_image.mpr ⟨q, (mem_erase.mp hqE).2, hq1⟩)
        have hcovD := no_add hD hDmax hDcard (mem_sdiff.mp hrem_z0h1).1 hnot_D
        have hf_nz0D : p.2 ∉ used c D z0 := fun h => by
          rcases mem_union.mp h with ht' | hpc'
          · exact hf_nz0 (mem_union_left _ ht')
          · obtain ⟨q, hqD, hz0q, hqf⟩ := mem_pc.mp hpc'
            rcases mem_insert.mp hqD with rfl | hqE
            · have : z0 = x ∨ z0 = y := by simpa using hz0q
              exact this.elim (mem_erase.mp (mem_sdiff.mp hz0Z).1).1 (fun h => (mem_sdiff.mp hz0Z).2 (mem_inter.mpr ⟨h ▸ hyY, (mem_erase.mp (mem_sdiff.mp hz0Z).1).2⟩))
            · exact hf_nz0 (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqE).2, hz0q, hqf⟩))
        have hf_nh1D : p.2 ∉ used c D h1v := fun h => by
          rcases mem_union.mp h with ht' | hpc'
          · obtain ⟨T0, hh1T0, hcT0⟩ := mem_tc.mp ht'
            exact disjoint_left.mp ((hA.1 _ hp_pair).2 T0 hcT0) hh1T0 (by simp)
          · obtain ⟨q, hqD, hh1q, hqf⟩ := mem_pc.mp hpc'
            rcases mem_insert.mp hqD with rfl | hqE
            · have : h1v = x ∨ h1v = y := by simpa using hh1q
              exact this.elim hh1x (fun h => hh1nY (h ▸ hyY))
            · exact disjoint_left.mp ((hA.2 q (mem_erase.mp hqE).2 _ hp_pair (mem_erase.mp hqE).1).2 hqf) hh1q (by simp)
        exact (mem_union.mp (hcovD.symm ▸ mem_univ p.2)).elim hf_nz0D hf_nh1D
      have hFx_z0_ge3 : 3 ≤ (used c A z0 ∩ Fx).card := by
        have hinj : Set.InjOn (Prod.snd : Entry → I) ↑(P.filter fun p => h1v ∈ p.1) := by
          intro p1 h1 p2 h2 heq
          have h1' := mem_filter.mp (mem_coe.mp h1)
          have h2' := mem_filter.mp (mem_coe.mp h2)
          by_contra hne
          exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp h1'.1).1 p2 (mem_filter.mp h2'.1).1 hne).2 heq)
            h1'.2 h2'.2
        have hc3 := card_le_card hP1_col_in_z0
        rw [card_image_of_injOn hinj] at hc3; change pz h1v ≤ _ at hc3; omega
      -- Step C: Since Rz ∈ ti z0 has c Rz = c T3H ∉ Fx and td M z0 = 2, at most 1 color of used z0 ∩ Fx comes from tc c z0!
      -- Hence ≥ 2 colors of used z0 ∩ Fx come from pc A z0, giving 2 distinct absorbed edges of z0 of color ∈ Fx!
      -- Their other endpoints must lie in R \ YR (size 2!), so BOTH vertices of R \ YR (including u1!) are in Pairs M with z0,
      -- contradicting u1 ∈ Rz ∧ z0 ∈ Rz (linearity)!
      have htc_Fx_le1 : (tc c z0 ∩ Fx).card ≤ 1 := by
        have hcRz_nFx : c Rz ∉ Fx := fun h => (mem_sdiff.mp h).2 (by rw [hcRz]; exact mem_union_left _ (mem_tc.mpr ⟨T3H, ht3H_x, rfl⟩))
        have hsub : tc c z0 ∩ Fx ⊆ ((ti (M := M) z0).erase Rz).image c := fun k hk => by
          obtain ⟨hk1, hk2⟩ := mem_inter.mp hk
          obtain ⟨T, hz0T, rfl⟩ := mem_tc.mp hk1
          exact mem_image.mpr ⟨T, mem_erase.mpr ⟨fun h => hcRz_nFx (h ▸ hk2), mem_filter.mpr ⟨mem_attach _ _, hz0T⟩⟩, rfl⟩
        have hc' := (card_le_card hsub).trans card_image_le
        have hmem_ti : Rz ∈ ti (M := M) z0 := mem_filter.mpr ⟨mem_attach _ _, hz0_Rz⟩
        rw [card_erase_of_mem hmem_ti, ti_card, htd_z0_2.1] at hc'; omega
      let AzF := (ai A z0).filter fun p => p.2 ∈ Fx
      have hAzF_ge2 : 2 ≤ AzF.card := by
        have hsub : used c A z0 ∩ Fx ⊆ (tc c z0 ∩ Fx) ∪ (AzF.image Prod.snd) := fun k hk => by
          obtain ⟨hku, hkF⟩ := mem_inter.mp hk
          rcases mem_union.mp hku with ht | hp
          · exact mem_union_left _ (mem_inter.mpr ⟨ht, hkF⟩)
          · obtain ⟨p, hpA, hz0p, rfl⟩ := mem_pc.mp hp
            exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hz0p⟩, hkF⟩, rfl⟩)
        have hc' := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
        omega
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < AzF.card)
      have get_R2 (q : Entry) (hq : q ∈ AzF) : ∃ w ∈ R \ YR, q.1 = {z0, w} ∧ ({z0, w} : B) ∈ Pairs M := by
        obtain ⟨hqai, hqF⟩ := mem_filter.mp hq
        obtain ⟨hqA, hz0q⟩ := mem_filter.mp hqai
        obtain ⟨w, hwz0, hq1'⟩ := ends (pair2 (hA.1 q hqA).1) hz0q
        have hq_pair : (({z0, w} : B), q.2) ∈ A := by rcases q with ⟨e, j⟩; dsimp at hq1' ⊢; rwa [← hq1']
        have hwx : w ≠ x := fun h => (mem_sdiff.mp hqF).2 (mem_union_right _ (mem_pc.mpr ⟨_, hq_pair, by simp [h], rfl⟩))
        have hwh1 : w ≠ h1v := fun h => hnoA1 z0 (mem_erase.mpr ⟨hh1z0.symm, hz0Z⟩) ⟨q.2, by rw [pair_comm, ← h]; exact hq_pair⟩
        have hwh2 : w ≠ h2v := fun h => hnoA2 z0 (mem_erase.mpr ⟨hh2z0.symm, hz0Z⟩) ⟨q.2, by rw [pair_comm, ← h]; exact hq_pair⟩
        have hwR : w ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hwH => by
          have hHeq4 : ({x, h1v, h2v, z0} : B) = H := eq_of_subset_of_card_le
            (by simp only [insert_subset_iff, singleton_subset_iff]
                exact ⟨hxH, (mem_erase.mp (mem_sdiff.mp hh1Z).1).2, (mem_erase.mp (mem_sdiff.mp hh2Z).1).2, (mem_erase.mp (mem_sdiff.mp hz0Z).1).2⟩)
            (by rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hh1Z).1).1.symm, (mem_erase.mp (mem_sdiff.mp hh2Z).1).1.symm, (mem_erase.mp (mem_sdiff.mp hz0Z).1).1.symm]),
                    card_insert_of_notMem (by simp [hh12, hh1z0]), card_pair hh2z0, hhi4])
          rw [← hHeq4] at hwH; simp only [mem_insert, mem_singleton] at hwH
          rcases hwH with rfl | rfl | rfl | rfl
          · exact hwx rfl
          · exact hwh1 rfl
          · exact hwh2 rfl
          · exact hwz0 rfl⟩
        have hwnYR : w ∉ YR := fun hwYR => by
          have hqP : q ∈ P.filter (fun p => z0 ∈ p.1) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, hqF, ⟨w, mem_inter.mpr ⟨by rw [hq1']; simp, (mem_inter.mp hwYR).1⟩⟩⟩, hz0q⟩
          have := card_pos.mpr ⟨q, hqP⟩; change 0 < pz z0 at this; omega
        exact ⟨w, mem_sdiff.mpr ⟨hwR, hwnYR⟩, hq1', hq1' ▸ (hA.1 q hqA).1⟩
      obtain ⟨w1, hw1, hq1_eq, hP1⟩ := get_R2 q1 hq1
      obtain ⟨w2, hw2, hq2_eq, hP2⟩ := get_R2 q2 hq2
      have hw12 : w1 ≠ w2 := fun h => (hA.2 q1 (mem_filter.mp (mem_filter.mp hq1).1).1 q2 (mem_filter.mp (mem_filter.mp hq2).1).1 hq12).1 (hq1_eq.trans (h ▸ hq2_eq.symm))
      have hR2_eq : ({w1, w2} : B) = R \ YR := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hw1, singleton_subset_iff.mpr hw2⟩)
        (by rw [card_pair hw12, card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR8, h6])
      have hu1P : ({z0, u1} : B) ∈ Pairs M := by
        rw [← hR2_eq] at hu1_R2; simp only [mem_insert, mem_singleton] at hu1_R2
        rcases hu1_R2 with rfl | rfl <;> assumption
      have hne_pair : ({z0, u1} : B) ≠ Rz.1 := fun h => by
        have c1 := pair2 hu1P; have c2 := h3_triples hC Rz.1 Rz.2; rw [h] at c1; omega
      have hsub2 : ({z0, u1} : B) ⊆ ({z0, u1} : B) ∩ Rz.1 :=
        subset_inter Subset.rfl (insert_subset_iff.mpr ⟨hz0_Rz, singleton_subset_iff.mpr hu1_in⟩)
      have hc' := (card_le_card hsub2).trans
        (Core.linear hC {z0, u1} (Core.subset hC (mem_filter.mp hu1P).1) Rz.1 (Core.subset hC (mem_filter.mp Rz.2).1) hne_pair)
      rw [card_pair (mem_pair_ne hu1P)] at hc'; omega
    · -- 1 ≤ pz z0! Since rd M A z0 ≠ 6, rd M A z0 = 5!
      have hp0_ge1 : 1 ≤ pz z0 := Nat.pos_of_ne_zero hpz0_0
      obtain ⟨hr0, hbd0, hrm0⟩ := hz_rd_bd z0 hz0Z hp0_ge1
      have hrz0_5 : rd M A z0 = 5 := by rcases hr0 with h | h <;> [exact h; exact absurd h hrz0_ne6]
      have hpza_ge1 : 1 ≤ pz a := by rcases hz0_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hpzb_ge1 : 1 ≤ pz b := by rcases hz0_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ha_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      obtain ⟨hra, hbda, hrma⟩ := hz_rd_bd a haZ hpza_ge1
      obtain ⟨hrb, hbdb, hrmb⟩ := hz_rd_bd b hbZ hpzb_ge1
      -- Case split: z0 ∈ H1 vs z0 ∈ H2!
      rcases hz0_tp with ⟨htd0, hpd0⟩ | ⟨htd0, hpd0⟩
      · -- z0 ∈ H1 (td=1, pd=8, pz z0 ≤ 2), a, b ∈ H2 (td=2, pd=7, pz ≤ 2 each)!
        have ha2 : td M a = 2 ∧ pd M a = 7 := by rcases ha_tp with ⟨h1, _⟩ | ⟨h2, h7⟩ <;> [exfalso; exact ⟨h2, h7⟩]; omega
        have hb2 : td M b = 2 ∧ pd M b = 7 := by rcases hb_tp with ⟨h1, _⟩ | ⟨h2, h7⟩ <;> [exfalso; exact ⟨h2, h7⟩]; omega
        by_cases hpz0_2 : pz z0 = 2
        · have hnoAa : ¬ ∃ j, (({z0, a} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrm0 a (mem_erase.mpr ⟨haz0, haZ⟩) ⟨j, hjA⟩; omega
          have hnoAb : ¬ ∃ j, (({z0, b} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrm0 b (mem_erase.mpr ⟨hbz0, hbZ⟩) ⟨j, hjA⟩; omega
          have hra6 : rd M A a = 6 := hra.resolve_left fun h5 =>
            hno_tr a haZ haz0 (hpair_in_triple z0 a hz0Z haZ haz0.symm (Or.inr ha2.1) hnoAa (Or.inl ⟨hrz0_5, h5, Or.inl (by omega)⟩))
          have hrb6 : rd M A b = 6 := hrb.resolve_left fun h5 =>
            hno_tr b hbZ hbz0 (hpair_in_triple z0 b hz0Z hbZ hbz0.symm (Or.inr hb2.1) hnoAb (Or.inl ⟨hrz0_5, h5, Or.inl (by omega)⟩))
          omega
        · have hpza2 : pz a = 2 := by omega
          have hra5 : rd M A a = 5 := by rcases hra with h | h <;> omega
          have hnoAa : ¬ ∃ j, (({z0, a} : B), j) ∈ A := fun ⟨j, hjA⟩ => by
            have := hrma z0 (mem_erase.mpr ⟨haz0.symm, hz0Z⟩) ⟨j, by rw [pair_comm]; exact hjA⟩; omega
          exact hno_tr a haZ haz0 (hpair_in_triple z0 a hz0Z haZ haz0.symm (Or.inr ha2.1) hnoAa (Or.inl ⟨hrz0_5, hra5, Or.inr (by omega)⟩))
      · -- z0 ∈ H2 (td=2, pd=7, xhit=1, pz z0 = 1, rm(z0) = 0!), {a, b} has one H1 and one H2, pz a + pz b ≥ 4!
        have hpz0_1 : pz z0 = 1 := by omega
        have hnoAa : ¬ ∃ j, (({z0, a} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrm0 a (mem_erase.mpr ⟨haz0, haZ⟩) ⟨j, hjA⟩; omega
        have hnoAb : ¬ ∃ j, (({z0, b} : B), j) ∈ A := fun ⟨j, hjA⟩ => by have := hrm0 b (mem_erase.mpr ⟨hbz0, hbZ⟩) ⟨j, hjA⟩; omega
        by_cases ha_kill : rd M A a = 5 ∧ 2 ≤ pz a
        · exact hno_tr a haZ haz0 (hpair_in_triple z0 a hz0Z haZ haz0.symm (Or.inl htd0) hnoAa (Or.inl ⟨hrz0_5, ha_kill.1, Or.inr ha_kill.2⟩))
        · have hb_kill : rd M A b = 5 ∧ 2 ≤ pz b := by
            rcases ha_tp with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb_tp with ⟨_, _⟩ | ⟨_, _⟩ <;>
              rcases hra with h | h <;> rcases hrb with h' | h' <;> omega
          exact hno_tr b hbZ hbz0 (hpair_in_triple z0 b hz0Z hbZ hbz0.symm (Or.inl htd0) hnoAb (Or.inl ⟨hrz0_5, hb_kill.1, Or.inr hb_kill.2⟩))


private lemma cert_13_hi4_deg5 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) :
    ∀ x : V, rd M A x ≤ 5 := by
  intro x; by_contra! hgt5
  have hrx6 : rd M A x = 6 := by have := degree_six_bound hC h8 hc hpaired hA hm hcard x; omega
  obtain ⟨hxH, _, _, _⟩ := deg6_incidence_split hC h8 hc hpaired hA hm hcard hrx6
  rcases high_td_pd hC h8 hxH with ⟨htx1, hpx8⟩ | ⟨htx2, hpx7⟩
  · exact cert_13_hi4_deg5_H1 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard hrx6 htx1 hpx8
  · by_cases hle2 : ∑ t ∈ (Triples M).filter (x ∈ ·), (t ∩ high M).card.choose 2 ≤ 2
    · exact cert_13_hi4_deg5_H2_P12 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard hrx6 htx2 hpx7 hle2
    · have htHx_le3 : ∑ t ∈ (Triples M).filter (x ∈ ·), (t ∩ high M).card.choose 2 ≤ 3 := by
        obtain ⟨_, _, hmast⟩ := t1314_master_bound hC h8 hex8
        have h82 : (12 - 4 : ℕ).choose 2 = 28 := by decide
        rw [h13, hhi4, h82] at hmast
        have hle := sum_le_sum_of_subset (f := fun t => (t ∩ high M).card.choose 2) (filter_subset (x ∈ ·) (Triples M))
        have h1 : 1 ≤ ((high M).filter fun v => td M v = 1).card := (t1314_master_bound hC h8 hex8).1
        omega
      exact cert_13_hi4_deg5_H2_P3 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard hrx6 htx2 hpx7 (by omega)


/- ### Subcase 4b: `|Triples M| = 13`, `|high M| = 4`, `ForestOn` -/

set_option maxHeartbeats 1600000 in
private lemma cert_13_hi4_forest {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) :
    ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
  let H := high M
  let H1 := H.filter fun v => td M v = 1
  let R := (univ : B) \ H
  let ER := (Pairs M).filter fun e => e ⊆ R
  have hH4 : H.card = 4 := hhi4
  obtain ⟨hH1_pos, hsum_H, hmast⟩ := t1314_master_bound hC h8 hex8
  change 1 ≤ H1.card at hH1_pos
  change ∑ v ∈ H, td M v = 2 * H.card - H1.card at hsum_H
  change 3 * (Triples M).card + ER.card + (∑ t ∈ Triples M, (t ∩ H).card.choose 2) ≤
    (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card at hmast
  rw [h13, hH4] at hmast
  have h82 : (12 - 4 : ℕ).choose 2 = 28 := by decide
  rw [h82] at hmast
  have hH1_le2 : H1.card ≤ 2 := by omega
  have hER_le : ER.card ≤ 5 - 2 * H1.card := by omega
  have hR8 : R.card = 8 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi4]
  obtain ⟨v8, hv8_pd8⟩ := hex8
  have hv8_td1 : td M v8 = 1 := by have := d_bound hC v8; have := td_pos_of_full hC v8; omega
  have hv8H : v8 ∈ H := mem_filter.mpr ⟨mem_univ _, by omega⟩
  intro W hW hWne; by_contra hno; push Not at hno
  have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
    fun x hx => by have := hno x hx; omega
  have hWge3 : 3 ≤ W.card := by
    obtain ⟨u, hu⟩ := hWne
    obtain ⟨e1, he1, e2, he2, h12'⟩ := one_lt_card.mp (by have := hdeg2 u hu; omega :
      1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
    obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
    obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
    obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
    have hv12 : v1 ≠ v2 := fun h => h12' (he1_eq.trans (h ▸ he2_eq.symm))
    have h := card_le_card (show ({u, v1, v2} : B) ⊆ W by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hu, he1W (by rw [he1_eq]; simp), he2W (by rw [he2_eq]; simp)⟩)
    rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at h; exact h
  -- Helper: for any u ∈ R, deg_ER u = (nb (Pairs M) u ∩ R).card = pd M u - (nb (Pairs M) u ∩ H).card!
  have hdeg_ER_eq (u : V) (huR : u ∈ R) :
      (ER.filter fun e => u ∈ e).card + (nb (Pairs M) u ∩ H).card = pd M u := by
    have heq : nb (Pairs M) u ∩ R = nb ER u := by
      ext w; simp only [mem_inter, mem_nb, ER, mem_filter]
      exact ⟨fun ⟨hp, hwR⟩ => ⟨hp, insert_subset_iff.mpr ⟨huR, singleton_subset_iff.mpr hwR⟩⟩,
        fun ⟨hp, hsub⟩ => ⟨hp, hsub (by simp)⟩⟩
    have hsp := card_sdiff_add_card_inter (nb (Pairs M) u) H
    have heqR : nb (Pairs M) u \ H = nb (Pairs M) u ∩ R := by ext w; simp [R]
    rw [heqR, heq, nb_card (E := ER) (fun _ he => pair2 (mem_filter.mp he).1) u,
        nb_card (E := Pairs M) (fun _ he => pair2 he) u] at hsp
    exact hsp
  by_cases hWhigh : W ⊆ H
  · by_cases hW3 : W.card = 3
    · exact no_triangle_high hC h8 hc hA hm hcard hW hWhigh
        (fun v hv => (hdeg2 v hv).trans (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)) hW3
    · -- W = H (4-cycle with v8, neighbors h1, h2, opposite h3)!
      have hWeq : W = H := eq_of_subset_of_card_le hWhigh (by have := card_le_card hWhigh; omega)
      have hv8W : v8 ∈ W := hWeq.symm ▸ hv8H
      obtain ⟨h1, hh1W, _, hh1v8, hrem_v1⟩ := forest_second_nb hdeg2 (y := v8) hv8W
      obtain ⟨h2, hh2W, hh21, hh2v8, hrem_v2⟩ := forest_second_nb hdeg2 (y := h1) hv8W
      have hrv8 : rd M A v8 = 5 := (mem_filter.mp (hW hv8W)).2
      have hrh1 : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
      have hrh2 : rd M A h2 = 5 := (mem_filter.mp (hW hh2W)).2
      have hnr_12 : ({h1, h2} : B) ∉ remaining M A := fun h =>
        forest_no_tri_high hC h8 hc hA hm hcard hrv8 hrh1 hrh2 hrem_v1 hrem_v2 h
      obtain ⟨h3, hh3W, hh3v8, hh31, hrem_13⟩ := forest_second_nb hdeg2 (y := v8) hh1W
      have hh32 : h3 ≠ h2 := fun h => hnr_12 (h ▸ hrem_13)
      have hrh3 : rd M A h3 = 5 := (mem_filter.mp (hW hh3W)).2
      have hHeq : ({v8, h1, h2, h3} : B) = H := eq_of_subset_of_card_le
        (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hv8H, hWhigh hh1W, hWhigh hh2W, hWhigh hh3W⟩)
        (by rw [card_insert_of_notMem (by simp [hh1v8.symm, hh2v8.symm, hh3v8.symm]),
                card_insert_of_notMem (by simp [hh21.symm, hh31.symm]), card_pair hh32.symm, hhi4])
      -- v8 has ac A v8 = 3, so ≥ 2 absorbed edges ({v8, z1}, i1), ({v8, z2}, i2) have i1, i2 ∈ F(h1)!
      have hacv8 : ac A v8 = 3 := by have := rd_add_ac hA v8; omega
      let Fh1 := (univ : Finset I) \ used c A h1
      have hFh1_sub : Fh1 ⊆ used c A v8 := fun k hk =>
        (mem_union.mp ((no_add hA hm hcard (mem_sdiff.mp hrem_v1).1 (mem_sdiff.mp hrem_v1).2).symm ▸ mem_univ k)).resolve_right (mem_sdiff.mp hk).2
      have hFh1_ge3 : 3 ≤ Fh1.card := by
        have := load_bound_nine hC h8 hc hA h1; dsimp [Fh1]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have huv8_le4 : (used c A v8).card ≤ 4 := by have := load_bound_nine hC h8 hc hA v8; omega
      let Ai_F := (ai A v8).filter fun p => p.2 ∈ Fh1
      have hAiF_ge2 : 2 ≤ Ai_F.card := by
        have hinj : Set.InjOn Prod.snd (ai A v8 : Set Entry) := by
          intro p1 h1' p2 h2' heq
          by_contra hne
          exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp h1').1 p2 (mem_filter.mp h2').1 hne).2 heq) (mem_filter.mp h1').2 (mem_filter.mp h2').2
        have hnotF : ((ai A v8).filter fun p => p.2 ∉ Fh1).card ≤ 1 := by
          rw [← card_image_of_injOn (hinj.mono (filter_subset _ _))]
          refine (card_le_card fun k hk => ?_).trans (show ((used c A v8) \ Fh1).card ≤ 1 by rw [card_sdiff_of_subset hFh1_sub]; omega)
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
          exact mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2, rfl⟩), (mem_filter.mp hp).2⟩
        have hsp := card_filter_add_card_filter_not (s := ai A v8) (p := fun p => p.2 ∈ Fh1)
        change Ai_F.card + ((ai A v8).filter fun p => p.2 ∉ Fh1).card = ac A v8 at hsp; omega
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < Ai_F.card)
      -- Each p ∈ Ai_F gives z ∈ R with deg_ER z ≥ 3!
      have get_R_deg3 (p : Entry) (hp : p ∈ Ai_F) : ∃ z ∈ R, p.1 = {v8, z} ∧ 3 ≤ (ER.filter fun e => z ∈ e).card := by
        obtain ⟨hpai, hpF⟩ := mem_filter.mp hp
        obtain ⟨hpA, hv8p⟩ := mem_filter.mp hpai
        obtain ⟨z, hzv8, hp_eq⟩ := ends (pair2 (hA.1 p hpA).1) hv8p
        have hp_pair : (({v8, z} : B), p.2) ∈ A := by rcases p with ⟨e0, j⟩; dsimp at hp_eq ⊢; rwa [← hp_eq]
        have hj_nh1 : p.2 ∉ used c A h1 := (mem_sdiff.mp hpF).2
        have hzn1 : z ≠ h1 := fun h => hj_nh1 (mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp [h], rfl⟩))
        have hzn2 : z ≠ h2 := fun h => (mem_sdiff.mp hrem_v2).2 (mem_image.mpr ⟨_, hp_pair, by rw [h]⟩)
        have hzn3 : z ≠ h3 := fun h => by
          have hrec := recolor_no_common_free7 h8 hA hm (by rw [pair_comm]; exact hrem_v1) (h ▸ hp_pair) hj_nh1
          have hF (u : V) (hru : rd M A u = 5) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
            have := load_bound_nine hC h8 hc hA u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hd_cov (x y : V) (hcov : used c A x ∪ used c A y = univ) :
              Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) :=
            disjoint_left.mpr fun i h1' h2' => (mem_union.mp (hcov.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
          have hcov1 := no_add hA hm hcard (mem_sdiff.mp hrem_v1).1 (mem_sdiff.mp hrem_v1).2
          have hcov2 := no_add hA hm hcard (mem_sdiff.mp hrem_13).1 (mem_sdiff.mp hrem_13).2
          have hge9 : 9 ≤ (((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A h3)).card := by
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_cov h1 h3 hcov2, hd_cov v8 h3 hrec⟩),
                card_union_of_disjoint (hd_cov h1 v8 (by rw [union_comm]; exact hcov1))]
            have := hF h1 hrh1; have := hF v8 hrv8; have := hF h3 hrh3; omega
          have hle7 := card_le_univ (((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A h3))
          rw [Fintype.card_fin] at hle7; omega
        have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hzH => by
          rw [← hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH
          rcases hzH with rfl | rfl | rfl | rfl <;> contradiction⟩
        have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (by rw [pair_comm]; exact hrem_v1) hp_pair hj_nh1; omega
        have hrec := recolor_no_common_free7 h8 hA hm (by rw [pair_comm]; exact hrem_v1) hp_pair hj_nh1
        -- Neither {h1, z} nor {h2, z} can be in remaining M A (since F(v8) ⊆ used z and F(h_j) disjoint from F(v8) ⇒ 6 ≤ |used z| ≤ 4)!
        have hnot_rem_hi (hi : V) (hri : rd M A hi = 5) (hrem_vi : ({v8, hi} : B) ∈ remaining M A) :
            ({hi, z} : B) ∉ remaining M A := fun hrem_iz => by
          have hcov_vi := no_add hA hm hcard (mem_sdiff.mp hrem_vi).1 (mem_sdiff.mp hrem_vi).2
          have hcov_iz := no_add hA hm hcard (mem_sdiff.mp hrem_iz).1 (mem_sdiff.mp hrem_iz).2
          have hFv8 : 3 ≤ ((univ : Finset I) \ used c A v8).card := by
            have := load_bound_nine hC h8 hc hA v8; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hFi : 3 ≤ ((univ : Finset I) \ used c A hi).card := by
            have := load_bound_nine hC h8 hc hA hi; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hdj : Disjoint ((univ : Finset I) \ used c A v8) ((univ : Finset I) \ used c A hi) :=
            disjoint_left.mpr fun k h1' h2' => (mem_union.mp (hcov_vi.symm ▸ mem_univ k)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
          have hsub_z : ((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A hi) ⊆ used c A z :=
            union_subset
              (fun k hk => (mem_union.mp (hrec.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2)
              (fun k hk => (mem_union.mp (hcov_iz.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2)
          have h6z : 6 ≤ (used c A z).card := by have := card_le_card hsub_z; rw [card_union_of_disjoint hdj] at this; omega
          have hle4 : (used c A z).card ≤ 4 := by
            have h8z : pd M z + td M z ≤ 8 := by by_contra! h9; exact (mem_sdiff.mp hzR).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
            rw [used_card hc hA z]; have := rd_add_ac hA z; omega
          omega
        -- Split nb(Pairs M) z ∩ H into rem-neighbors (⊆ {h3}, size ≤ 1) and absorbed neighbors (size ≤ ac A z)!
        have hnb_rem_H : (nb (remaining M A) z ∩ H).card ≤ 1 := by
          have hsub : nb (remaining M A) z ∩ H ⊆ {h3} := fun w hw => by
            obtain ⟨hwnb, hwH⟩ := mem_inter.mp hw
            rw [← hHeq] at hwH; simp only [mem_insert, mem_singleton] at hwH
            rcases hwH with hw0 | hw1 | hw2 | hw3
            · rw [hw0] at hwnb; exfalso; exact (mem_sdiff.mp (mem_nb.mp hwnb)).2 (mem_image.mpr ⟨_, hp_pair, by rw [pair_comm]⟩)
            · rw [hw1] at hwnb; exfalso; exact hnot_rem_hi h1 hrh1 hrem_v1 (by rw [pair_comm]; exact mem_nb.mp hwnb)
            · rw [hw2] at hwnb; exfalso; exact hnot_rem_hi h2 hrh2 hrem_v2 (by rw [pair_comm]; exact mem_nb.mp hwnb)
            · simp [hw3]
          exact (card_le_card hsub).trans (le_of_eq (card_singleton h3))
        have hnb_abs_H : ((nb (Pairs M) z \ nb (remaining M A) z) ∩ H).card ≤ ac A z := by
          have hsub_ai : (nb (Pairs M) z \ nb (remaining M A) z) ⊆ (ai A z).biUnion fun q => q.1.erase z := fun w hw => by
            obtain ⟨hwP, hwN⟩ := mem_sdiff.mp hw
            have himg : ({z, w} : B) ∈ A.image Prod.fst := by
              by_contra hni; exact hwN (mem_nb.mpr (mem_sdiff.mpr ⟨mem_nb.mp hwP, hni⟩))
            obtain ⟨q, hqA, hq1⟩ := mem_image.mp himg
            exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩,
              mem_erase.mpr ⟨(mem_pair_ne (mem_nb.mp hwP)).symm, by rw [hq1]; simp⟩⟩
          have hc1 : (nb (Pairs M) z \ nb (remaining M A) z).card ≤ ac A z := by
            calc _ ≤ ((ai A z).biUnion fun q => q.1.erase z).card := card_le_card hsub_ai
              _ ≤ ∑ q ∈ ai A z, (q.1.erase z).card := card_biUnion_le
              _ = ∑ _q ∈ ai A z, 1 := sum_congr rfl fun q hq => by
                    rw [card_erase_of_mem (mem_filter.mp hq).2, pair2 (hA.1 q (mem_filter.mp hq).1).1]
              _ = ac A z := by dsimp [ac]; rw [sum_const, smul_eq_mul, mul_one]
          exact (card_le_card inter_subset_left).trans hc1
        have hnbH_le : (nb (Pairs M) z ∩ H).card ≤ 1 + ac A z := by
          have hsp := card_sdiff_add_card_inter (nb (Pairs M) z ∩ H) (nb (remaining M A) z)
          have h1 : (nb (Pairs M) z ∩ H) ∩ nb (remaining M A) z = nb (remaining M A) z ∩ H := by
            ext w; simp only [mem_inter, mem_nb]; exact ⟨fun ⟨⟨_, hH⟩, hr⟩ => ⟨hr, hH⟩, fun ⟨hr, hH⟩ => ⟨⟨(mem_sdiff.mp hr).1, hH⟩, hr⟩⟩
          have h2 : (nb (Pairs M) z ∩ H) \ nb (remaining M A) z = (nb (Pairs M) z \ nb (remaining M A) z) ∩ H := by
            ext w; simp only [mem_sdiff, mem_inter]; tauto
          rw [h1, h2] at hsp; omega
        have hdeg := hdeg_ER_eq z hzR
        change (ER.filter fun e => z ∈ e).card + (nb (Pairs M) z ∩ H).card = pd M z at hdeg
        have hrac := rd_add_ac hA z
        exact ⟨z, hzR, hp_eq, by omega⟩
      obtain ⟨z1, hz1R, hp1_eq, hd1⟩ := get_R_deg3 p1 hp1
      obtain ⟨z2, hz2R, hp2_eq, hd2⟩ := get_R_deg3 p2 hp2
      have hz12 : z1 ≠ z2 := fun h =>
        (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1).1).1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1 hp12).1 (hp1_eq.trans (h ▸ hp2_eq.symm))
      -- (ER.filter (z1 ∈ ·)) ∪ (ER.filter (z2 ∈ ·)) has intersection ⊆ {{z1, z2}} (size ≤ 1), so ER.card ≥ 3 + 3 - 1 = 5 > 3!
      have hint_le1 : ((ER.filter fun e => z1 ∈ e) ∩ (ER.filter fun e => z2 ∈ e)).card ≤ 1 := by
        have hsub : (ER.filter fun e => z1 ∈ e) ∩ (ER.filter fun e => z2 ∈ e) ⊆ {{z1, z2}} := fun e he => by
          obtain ⟨he1, he2⟩ := mem_inter.mp he
          rw [mem_singleton]
          exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp he1).2, singleton_subset_iff.mpr (mem_filter.mp he2).2⟩)
            (by rw [pair2 (mem_filter.mp (mem_filter.mp he1).1).1, card_pair hz12])).symm
        exact (card_le_card hsub).trans (le_of_eq (card_singleton _))
      have hu := card_union_add_card_inter (ER.filter fun e => z1 ∈ e) (ER.filter fun e => z2 ∈ e)
      have hle_ER : ((ER.filter fun e => z1 ∈ e) ∪ (ER.filter fun e => z2 ∈ e)).card ≤ ER.card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      omega
  · -- ∃ v0 ∈ W \ H!
    obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ H := by by_contra! hall; exact hWhigh hall
    have hv0R : v0 ∈ R := mem_sdiff.mpr ⟨mem_univ _, hv0_nh⟩
    have hrv0 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2
    obtain ⟨ha, hb, hab, hhaW, hhbW, hhaH, hhbH, hrem_a, hrem_b, huv0_3, hua, hub,
      Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, hZint⟩ :=
      nonhigh_mates_h8 hC h8 hc hA hm hcard hW hdeg2 hv0W hv0_nh
    let ZU := Z12 ∪ Z34
    let ZH_u := ZU ∩ H
    let ZR := ZU \ H
    have hZU_sp := card_sdiff_add_card_inter ZU H
    change ZR.card + ZH_u.card = ZU.card at hZU_sp
    have hZint_sub_ZH : Z12 ∩ Z34 ⊆ ZH_u := fun z hz => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hz).1, (hZint z hz).1⟩
    have hZHu_sub : ZH_u ⊆ (H.erase ha).erase hb := fun z hz => by
      obtain ⟨hzU, hzH⟩ := mem_inter.mp hz
      have hna : z ≠ ha := fun h => (mem_union.mp hzU).elim (fun h1 => (hZ12p z h1).2.2.2.1 (h ▸ mem_nb.mpr hrem_a))
        (fun h2 => (hZ34p z h2).2.2.2.1 (h ▸ mem_nb.mpr hrem_a))
      have hnb : z ≠ hb := fun h => (mem_union.mp hzU).elim (fun h1 => (hZ12p z h1).2.2.2.1 (h ▸ mem_nb.mpr hrem_b))
        (fun h2 => (hZ34p z h2).2.2.2.1 (h ▸ mem_nb.mpr hrem_b))
      exact mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, hzH⟩⟩
    have hZHu_le2 : ZH_u.card ≤ 2 := by
      have hc' := card_le_card hZHu_sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hhbH⟩), card_erase_of_mem hhaH, hhi4] at hc'; exact hc'
    -- d_rem := (nb(rem, v0) ∩ R).card ≥ 1 + ZH_u.card!
    have hnbH_dj : Disjoint (nb (remaining M A) v0 ∩ H) ZH_u := disjoint_left.mpr fun z h1 h2 =>
      (mem_union.mp (mem_inter.mp h2).1).elim (fun h => (hZ12p z h).2.2.2.1 (mem_inter.mp h1).1)
        (fun h => (hZ34p z h).2.2.2.1 (mem_inter.mp h1).1)
    have hnbH_le : (nb (remaining M A) v0 ∩ H).card + ZH_u.card ≤ 4 := by
      have hc' := card_le_card (union_subset (inter_subset_right : nb (remaining M A) v0 ∩ H ⊆ H) (inter_subset_right : ZH_u ⊆ H))
      rw [card_union_of_disjoint hnbH_dj, hhi4] at hc'; exact hc'
    have hnb_sp : (nb (remaining M A) v0 ∩ R).card + (nb (remaining M A) v0 ∩ H).card = 5 := by
      have hsp := card_sdiff_add_card_inter (nb (remaining M A) v0) H
      have heq : nb (remaining M A) v0 \ H = nb (remaining M A) v0 ∩ R := by ext w; simp [R]
      rw [heq, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v0] at hsp
      change (nb (remaining M A) v0 ∩ R).card + (nb (remaining M A) v0 ∩ H).card = rd M A v0 at hsp
      omega
    let E_v0 := (nb (remaining M A) v0 ∩ R).image fun y => ({v0, y} : B)
    let E_ZR := ER.filter fun e => (e ∩ ZR).Nonempty
    have hEv0_sub : E_v0 ⊆ ER := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1,
        insert_subset_iff.mpr ⟨hv0R, singleton_subset_iff.mpr (mem_inter.mp hy).2⟩⟩
    have hEv0_c : E_v0.card = (nb (remaining M A) v0 ∩ R).card := by
      refine card_image_of_injOn fun y1 hy1 y2 hy2 heq => ?_
      have h1 : y1 ≠ v0 := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy1).1)).1).symm
      have : y1 ∈ ({v0, y2} : B) := heq ▸ by simp
      exact mem_singleton.mp ((mem_insert.mp this).resolve_left h1)
    have hdj_E : Disjoint E_v0 E_ZR := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
      obtain ⟨z, hz⟩ := (mem_filter.mp h2).2
      obtain ⟨hze, hzZR⟩ := mem_inter.mp hz
      simp only [mem_insert, mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact (mem_union.mp (mem_sdiff.mp hzZR).1).elim (fun h => (hZ12p z h).2.2.2.2.1 rfl) (fun h => (hZ34p z h).2.2.2.2.1 rfl)
      · exact (mem_union.mp (mem_sdiff.mp hzZR).1).elim (fun h => (hZ12p z h).2.2.2.1 (mem_inter.mp hy).1) (fun h => (hZ34p z h).2.2.2.1 (mem_inter.mp hy).1)
    have hZR_deg1 : ∀ z ∈ ZR, 1 ≤ (E_ZR.filter fun e => z ∈ e).card := fun z hz => by
      have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
      have hpd5 : 5 ≤ pd M z := by
        rcases mem_union.mp (mem_sdiff.mp hz).1 with h | h
        · have hp := hZ12p z h; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2
          have hac1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩
          have := rd_add_ac hA z; have := hp.1; omega
        · have hp := hZ34p z h; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2
          have hac1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩
          have := rd_add_ac hA z; have := hp.1; omega
      have hdeg := hdeg_ER_eq z hzR
      have hH4 : (nb (Pairs M) z ∩ H).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hhi4)
      have hpos : 1 ≤ (ER.filter fun e => z ∈ e).card := by omega
      exact hpos.trans (card_le_card fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1, ⟨z, mem_inter.mpr ⟨(mem_filter.mp he).2, hz⟩⟩⟩, (mem_filter.mp he).2⟩)
    have hEZR_2 : ZR.card ≤ 2 * E_ZR.card := by
      have h1 : ZR.card ≤ ∑ z ∈ ZR, (E_ZR.filter fun e => z ∈ e).card := by
        calc ZR.card = ∑ _z ∈ ZR, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum hZR_deg1
      have h2 := sum_inter_incidences E_ZR ZR id; dsimp at h2; rw [← h2] at h1
      have h3 : ∑ e ∈ E_ZR, (e ∩ ZR).card ≤ 2 * E_ZR.card := by
        calc _ ≤ ∑ _e ∈ E_ZR, 2 := sum_le_sum fun e he => (card_le_card inter_subset_left).trans (le_of_eq (pair2 (mem_filter.mp (mem_filter.mp he).1).1))
          _ = 2 * E_ZR.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hER_pack : E_v0.card + E_ZR.card ≤ ER.card := by
      rw [← card_union_of_disjoint hdj_E]; exact card_le_card (union_subset hEv0_sub (filter_subset _ _))
    have hZ12_ge2 : 2 ≤ Z12.card := by rcases high_td_pd hC h8 hhaH with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hZ34_ge2 : 2 ≤ Z34.card := by rcases high_td_pd hC h8 hhbH with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hZU_ge2 : 2 ≤ ZU.card := hZ12_ge2.trans (card_le_card subset_union_left)
    -- If H1.card = 2, ER.card ≤ 1 ⇒ 2*E_v0 + ZR ≤ 2, contradicting E_v0 ≥ 1 + ZH_u and ZH_u + ZR ≥ 2!
    have hH1_1 : H1.card = 1 := by omega
    -- Now H1.card = 1 ⇒ ER.card ≤ 3, ∑_{u ∈ R} (5 - td M u) = 8!
    -- Also NO z ∈ ZR can lie in W (since rd z = 5 ∧ 4 ≤ |used z| ⇒ z ∈ H)!
    have hZR_notW (z : V) (hz : z ∈ ZR) : z ∉ W := fun hzW => by
      have hrz5 : rd M A z = 5 := (mem_filter.mp (hW hzW)).2
      have huz4 : 4 ≤ (used c A z).card := (mem_union.mp (mem_sdiff.mp hz).1).elim (fun h => (hZ12p z h).2.2.1) (fun h => (hZ34p z h).2.2.1)
      have huc := used_card hc hA z; have hsp := rd_add_ac hA z
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    -- Case split on ZH_u.card ∈ {0, 1, 2}!
    have hkH_cases : ZH_u.card = 0 ∨ ZH_u.card = 1 ∨ ZH_u.card = 2 := by omega
    rcases hkH_cases with hk0 | hk1 | hk2
    · -- k_H = 0 ⇒ Z12 ∩ Z34 = ∅ ⇒ ZR.card ≥ 4 ⇒ v0 + ZR gives 5 vertices in R with td ≤ 3 ⇒ ∑_R (5 - td) ≥ 10 > 8!
      have hZint0 : (Z12 ∩ Z34).card = 0 := by have := card_le_card hZint_sub_ZH; omega
      have hZU_ge4 : 4 ≤ ZU.card := by
        have := card_union_add_card_inter Z12 Z34
        change ZU.card + (Z12 ∩ Z34).card = Z12.card + Z34.card at this; omega
      have hv0_nZR : v0 ∉ ZR := fun h => (mem_union.mp (mem_sdiff.mp h).1).elim (fun h1 => (hZ12p v0 h1).2.2.2.2.1 rfl) (fun h2 => (hZ34p v0 h2).2.2.2.2.1 rfl)
      have hS_sub : insert v0 ZR ⊆ R := insert_subset_iff.mpr ⟨hv0R, fun z hz => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩⟩
      have hS_td3 : ∀ u ∈ insert v0 ZR, td M u ≤ 3 := fun u hu => by
        rcases mem_insert.mp hu with hu0 | huZ
        · rw [hu0]; have := d_bound hC v0; have := rd_add_ac hA v0; omega
        · have hpd5 : 5 ≤ pd M u := (mem_union.mp (mem_sdiff.mp huZ).1).elim
            (fun h => by have hp := hZ12p u h; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2; have hac1 : 1 ≤ ac A u := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩; have := rd_add_ac hA u; have := hp.1; omega)
            (fun h => by have hp := hZ34p u h; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2; have hac1 : 1 ≤ ac A u := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩; have := rd_add_ac hA u; have := hp.1; omega)
          have := d_bound hC u; omega
      have hdef_R : ∑ u ∈ R, (5 - td M u) = 8 := by
        have htot := sum_td_all hC; rw [h13] at htot
        have hsp_all : ∑ u ∈ R, td M u + ∑ u ∈ H, td M u = ∑ u : V, td M u := sum_sdiff (subset_univ H) (f := fun u => td M u)
        have h1 : ∑ u ∈ R, (5 - td M u + td M u) = 40 := by
          calc _ = ∑ _u ∈ R, 5 := sum_congr rfl fun u _ => by have := td_le_5 hC u; omega
            _ = 40 := by rw [sum_const, smul_eq_mul, hR8]
        rw [sum_add_distrib] at h1; omega
      have hge10 : 10 ≤ ∑ u ∈ R, (5 - td M u) := by
        calc 10 ≤ 2 * (insert v0 ZR).card := by rw [card_insert_of_notMem hv0_nZR]; omega
          _ = ∑ _u ∈ insert v0 ZR, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ insert v0 ZR, (5 - td M u) := sum_le_sum fun u hu => by have := hS_td3 u hu; omega
          _ ≤ ∑ u ∈ R, (5 - td M u) := sum_le_sum_of_subset hS_sub
      omega
    · -- k_H = 1: E_v0.card = 2, E_ZR.card = 1, ZR.card = 2, ER = E_v0 ∪ E_ZR!
      -- Unique hc ∈ ZH_u = Z12 ∩ Z34; unique hd ∈ H \ {ha, hb, hc} has {v0, hd} ∈ rem!
      -- Pick ha's 2nd hard neighbor u ∈ W \ {v0}: u ∉ H, u ∉ nb(rem,v0)∩R, u ∉ ZR ⇒ deg_ER u = 0 ⇒ pd u ≤ 4 < 5!
      have hZint_le1 : (Z12 ∩ Z34).card ≤ 1 := by have := card_le_card hZint_sub_ZH; omega
      have hZU_ge3 : 3 ≤ ZU.card := by
        have := card_union_add_card_inter Z12 Z34
        change ZU.card + (Z12 ∩ Z34).card = Z12.card + Z34.card at this; omega
      have hZR_eq2 : ZR.card = 2 := by omega
      have hEv0_eq2 : E_v0.card = 2 := by omega
      have hEZR_eq1 : E_ZR.card = 1 := by omega
      have hER_eq : E_v0 ∪ E_ZR = ER := eq_of_subset_of_card_le (union_subset hEv0_sub (filter_subset _ _))
        (by rw [card_union_of_disjoint hdj_E, hEv0_eq2, hEZR_eq1]; omega)
      -- Every e ∈ E_ZR has e ⊆ ZR (since ZR.card = 2 and both elements of ZR have deg ≥ 1 in the single edge of E_ZR)!
      obtain ⟨e_zr, hezr_eq⟩ := card_eq_one.mp hEZR_eq1
      have hezr_eq_ZR : e_zr = ZR := by
        have hsub : ZR ⊆ e_zr := fun z hz => by
          obtain ⟨e, he⟩ := card_pos.mp (hZR_deg1 z hz)
          have h1 : e = e_zr := mem_singleton.mp (hezr_eq ▸ (mem_filter.mp he).1)
          exact h1 ▸ (mem_filter.mp he).2
        exact (eq_of_subset_of_card_le hsub (by rw [hZR_eq2, pair2 (mem_filter.mp (mem_filter.mp (hezr_eq ▸ mem_singleton_self e_zr)).1).1])).symm
      -- Also ZH_u = Z12 ∩ Z34 = {hc}!
      obtain ⟨hc0, hhc_eq⟩ := card_eq_one.mp hk1
      have hZint_eq1 : (Z12 ∩ Z34).card = 1 := by
        have := card_union_add_card_inter Z12 Z34
        change ZU.card + (Z12 ∩ Z34).card = Z12.card + Z34.card at this; omega
      have hhc_in_Z12 : hc0 ∈ Z12 := by
        have heq : Z12 ∩ Z34 = ZH_u := eq_of_subset_of_card_le hZint_sub_ZH (by omega)
        exact (mem_inter.mp (heq.symm ▸ hhc_eq ▸ mem_singleton_self hc0)).1
      -- nb(rem, v0) ∩ H has card 3, disjoint from {hc0}, so nb(rem, v0) ∩ H = H.erase hc0!
      have hhcH : hc0 ∈ H := (mem_inter.mp (hhc_eq ▸ mem_singleton_self hc0)).2
      have hnbH_eq : nb (remaining M A) v0 ∩ H = H.erase hc0 := eq_of_subset_of_card_le
        (fun w hw => mem_erase.mpr ⟨fun h => disjoint_left.mp hnbH_dj hw (h ▸ hhc_eq ▸ mem_singleton_self hc0), (mem_inter.mp hw).2⟩)
        (by rw [card_erase_of_mem hhcH, hhi4]; omega)
      obtain ⟨u, huW, huv0, huha, hrem_au⟩ := forest_second_nb hdeg2 (y := v0) hhaW
      have hu_nH : u ∉ H := fun huH => by
        by_cases huc : u = hc0
        · exact (hZ12p hc0 hhc_in_Z12).2.2.2.2.2.1 (huc ▸ hrem_au)
        · have hrem_v0u : ({v0, u} : B) ∈ remaining M A := mem_nb.mp (mem_inter.mp (hnbH_eq.symm ▸ mem_erase.mpr ⟨huc, huH⟩)).1
          exact forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hua huW hrem_a hrem_v0u hrem_au
      have huR : u ∈ R := mem_sdiff.mpr ⟨mem_univ _, hu_nH⟩
      have hu_nnbR : u ∉ nb (remaining M A) v0 ∩ R := fun h =>
        forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hua huW hrem_a (mem_nb.mp (mem_inter.mp h).1) hrem_au
      have hu_nZR : u ∉ ZR := fun h => hZR_notW u h huW
      -- Therefore u is NOT in any edge of ER = E_v0 ∪ E_ZR ⇒ deg_ER u = 0 ⇒ pd u ≤ 4 < 5, contradicting rd u = 5!
      have hdeg0 : (ER.filter fun e => u ∈ e).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => by
        obtain ⟨heER, hue⟩ := mem_filter.mp he
        rw [← hER_eq] at heER
        rcases mem_union.mp heER with he1 | he2
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp he1
          simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | rfl
          · exact huv0 rfl
          · exact hu_nnbR hy
        · rw [hezr_eq, mem_singleton] at he2; rw [he2, hezr_eq_ZR] at hue; exact hu_nZR hue)
      have hdeg := hdeg_ER_eq u huR
      have hH4 : (nb (Pairs M) u ∩ H).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hhi4)
      have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have := rd_add_ac hA u; omega
    · -- k_H = 2: E_v0.card = 3, E_ZR.card = 0, ZR.card = 0, ER = E_v0, ZH_u = (H.erase ha).erase hb!
      -- Since ZR = ∅, Z12 ⊆ ZH_u (size 2) and |Z12| ≥ 2 ⇒ Z12 = ZH_u!
      -- Pick ha's 2nd hard neighbor u ∈ W \ {v0}: u ∉ H, u ∉ nb(rem, v0) ∩ R ⇒ deg_ER u = 0 ⇒ pd u ≤ 4 < 5!
      have hZR0 : ZR.card = 0 := by omega
      have hEv0_3 : E_v0.card = 3 := by omega
      have hER_eq : E_v0 = ER := eq_of_subset_of_card_le hEv0_sub (by omega)
      have hZHu_eq : ZH_u = (H.erase ha).erase hb := eq_of_subset_of_card_le hZHu_sub
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hhbH⟩), card_erase_of_mem hhaH, hhi4, hk2])
      have hZ12_eq : Z12 = ZH_u := eq_of_subset_of_card_le
        (fun z hz => by
          by_contra hnh; have hzR : z ∈ ZR := mem_sdiff.mpr ⟨mem_union_left _ hz, fun h => hnh (mem_inter.mpr ⟨mem_union_left _ hz, h⟩)⟩
          have := card_pos.mpr ⟨z, hzR⟩; omega)
        (by omega)
      obtain ⟨u, huW, huv0, huha, hrem_au⟩ := forest_second_nb hdeg2 (y := v0) hhaW
      have hu_nH : u ∉ H := fun huH => by
        by_cases hub' : u = hb
        · exact forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hua hhbW hrem_a hrem_b (hub' ▸ hrem_au)
        · have huZ12 : u ∈ Z12 := by rw [hZ12_eq, hZHu_eq]; exact mem_erase.mpr ⟨hub', mem_erase.mpr ⟨huha, huH⟩⟩
          exact (hZ12p u huZ12).2.2.2.2.2.1 hrem_au
      have huR : u ∈ R := mem_sdiff.mpr ⟨mem_univ _, hu_nH⟩
      have hu_nnbR : u ∉ nb (remaining M A) v0 ∩ R := fun h =>
        forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hua huW hrem_a (mem_nb.mp (mem_inter.mp h).1) hrem_au
      have hdeg0 : (ER.filter fun e => u ∈ e).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => by
        obtain ⟨heER, hue⟩ := mem_filter.mp he
        rw [← hER_eq] at heER
        obtain ⟨y, hy, rfl⟩ := mem_image.mp heER
        simp only [mem_insert, mem_singleton] at hue
        rcases hue with rfl | rfl
        · exact huv0 rfl
        · exact hu_nnbR hy)
      have hdeg := hdeg_ER_eq u huR
      have hH4 : (nb (Pairs M) u ∩ H).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hhi4)
      have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have := rd_add_ac hA u; omega


private lemma cert_13_hi4_full {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2) :
    MatchCertificate M := by
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hrd5 := cert_13_hi4_deg5 hC h8 hex8 h13 hhi4 hc hpaired hA hm hcard
  have hforest := cert_13_hi4_forest hC h8 hex8 h13 hhi4 hc hA hm hcard
  refine ⟨7, by decide, c, classes A, hc, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr; intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]; exact hrd5 x
  · change ForestOn (HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 7)
      (Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 5)
    rw [absorbed_eq]; exact hforest

theorem t1314_leaf_solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro L M hC _hfit h8 hex8 h13 hhi4 c hc hpaired
  change (Triples M).card = 13 at h13
  change (high M).card = 4 at hhi4
  exact cert_13_hi4_full hC h8 hex8 h13 hhi4 hc hpaired


end E19SevenPairedAbsorption

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 :=
  E19SevenPairedAbsorption.t1314_leaf_solution
