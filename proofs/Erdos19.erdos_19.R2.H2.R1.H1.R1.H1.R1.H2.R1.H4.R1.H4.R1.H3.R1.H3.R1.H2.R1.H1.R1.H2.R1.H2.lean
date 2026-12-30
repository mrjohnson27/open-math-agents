import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-! Proof of H3.R1.H2.R1.H1.R1.H2.R1.H2: PairedSeven cert for |Triples M| = 13, |high M| ≠ 4, max pd = 8. -/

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

set_option maxHeartbeats 1200000 in
/-- Case A of `degree_five_of_three_high`: `|Y| = 6`, `y5 ∈ Y` lies in 4 triples of `TF`,
and every `y ∈ Y.erase y5` lies in `≥ 3` triples of `TF`, under paired coloring on `|F| = 4`. -/
private lemma deg5_3high_caseA {L M : S} (hC : Core L M)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {Y : B} (hY6 : Y.card = 6) {F : Finset I} (hF4 : F.card = 4)
    {y5 : V} (hy5 : y5 ∈ Y)
    (hTF_in4 : (((Triples M).attach.filter fun T => c T ∈ F).filter fun T => y5 ∈ T.1).card = 4)
    (hdeg3 : ∀ y ∈ Y.erase y5, 3 ≤ (((Triples M).attach.filter fun T => c T ∈ F).filter fun T => y ∈ T.1).card) :
    False := by
  let TF := (Triples M).attach.filter fun T => c T ∈ F
  let TF_in := TF.filter fun T => y5 ∈ T.1
  let TF_out := TF \ TF_in
  let Y5 := Y.erase y5
  have hY5_card : Y5.card = 5 := by dsimp [Y5]; rw [card_erase_of_mem hy5, hY6]
  have hTF_le8 : TF.card ≤ 8 := by
    have hu : TF = F.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
      ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    rw [hu, card_biUnion]
    · calc _ ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i _ => hpaired i
        _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 8 := by omega
    · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hTFin_sub : TF_in ⊆ TF := filter_subset _ _
  change TF_in.card = 4 at hTF_in4
  have hTFout_le4 : TF_out.card ≤ 4 := by
    have := card_sdiff_add_card_eq_card hTFin_sub; change TF_out.card + TF_in.card = TF.card at this; omega
  have hdj_in : (TF_in : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ Y5 := by
    intro T1 h1 T2 h2 h12; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
    have hwy5 : w ≠ y5 := (mem_erase.mp (mem_inter.mp hw1).2).1
    have hsub : ({y5, w} : B) ⊆ T1.1 ∩ T2.1 := by
      simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_inter.mp hw1).1, (mem_inter.mp hw2).1]
    have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h)))
    rw [card_pair hwy5.symm] at hc'; omega
  have hsum_in_le5 : ∑ T ∈ TF_in, (T.1 ∩ Y5).card ≤ 5 := by
    rw [← card_biUnion hdj_in]
    exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (le_of_eq hY5_card)
  have hsum_all_ge15 : 15 ≤ ∑ T ∈ TF, (T.1 ∩ Y5).card := by
    have hsw : ∑ T ∈ TF, (T.1 ∩ Y5).card = ∑ y ∈ Y5, (TF.filter fun T => y ∈ T.1).card := by
      have h1 (T : ↑(Triples M)) : (T.1 ∩ Y5).card = (Y5.filter (· ∈ T.1)).card := by congr 1; ext y; simp [and_comm]
      simp only [h1, card_filter]; rw [Finset.sum_comm]
    rw [hsw]
    calc 15 = ∑ _y ∈ Y5, 3 := by rw [sum_const, smul_eq_mul, hY5_card]
      _ ≤ _ := sum_le_sum hdeg3
  have hsum_split : ∑ T ∈ TF_out, (T.1 ∩ Y5).card + ∑ T ∈ TF_in, (T.1 ∩ Y5).card = ∑ T ∈ TF, (T.1 ∩ Y5).card :=
    sum_sdiff hTFin_sub
  have hsum_out_ge10 : 10 ≤ ∑ T ∈ TF_out, (T.1 ∩ Y5).card := by omega
  let Out3 := TF_out.filter fun T => (T.1 ∩ Y5).card = 3
  have hOut3_le2 : Out3.card ≤ 2 := by
    by_contra! hgt2
    obtain ⟨S3, hS3_sub, hS3_3⟩ := exists_subset_card_eq (by omega : 3 ≤ Out3.card)
    obtain ⟨T1, T2, T3, h12, h13, h23, hS3_eq⟩ := card_eq_three.mp hS3_3
    have hT_sub (T : ↑(Triples M)) (hT : T ∈ Out3) : T.1 ⊆ Y5 := by
      have h3 : (T.1 ∩ Y5).card = 3 := (mem_filter.mp hT).2
      have heq : T.1 ∩ Y5 = T.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T.1 T.2, h3])
      exact heq ▸ inter_subset_right
    have hT1 : T1.1 ⊆ Y5 := hT_sub T1 (hS3_sub (hS3_eq.symm ▸ by simp))
    have hT2 : T2.1 ⊆ Y5 := hT_sub T2 (hS3_sub (hS3_eq.symm ▸ by simp))
    have hT3 : T3.1 ⊆ Y5 := hT_sub T3 (hS3_sub (hS3_eq.symm ▸ by simp))
    have h1c := h3_triples hC T1.1 T1.2; have h2c := h3_triples hC T2.1 T2.2; have h3c := h3_triples hC T3.1 T3.2
    have hl12 := hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h))
    have hl13 := hlin_triples hC T1.1 T1.2 T3.1 T3.2 (fun h => h13 (Subtype.ext h))
    have hl23 := hlin_triples hC T2.1 T2.2 T3.1 T3.2 (fun h => h23 (Subtype.ext h))
    have hun12 : (T1.1 ∪ T2.1).card ≤ 5 := (card_le_card (union_subset hT1 hT2)).trans (le_of_eq hY5_card)
    have hci12 := card_union_add_card_inter T1.1 T2.1
    have hun12_eq : T1.1 ∪ T2.1 = Y5 := eq_of_subset_of_card_le (union_subset hT1 hT2) (by omega)
    have hsub3 : T3.1 ⊆ (T3.1 ∩ T1.1) ∪ (T3.1 ∩ T2.1) := fun w hw => by
      have hwU : w ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hT3 hw
      exact (mem_union.mp hwU).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨hw, h⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨hw, h⟩))
    have hc3 := (card_le_card hsub3).trans (card_union_le _ _)
    rw [inter_comm T3.1 T1.1, inter_comm T3.1 T2.1] at hc3; omega
  have hOut_ub : ∑ T ∈ TF_out, (T.1 ∩ Y5).card ≤ 3 * Out3.card + 2 * (TF_out \ Out3).card := by
    have hsp := sum_sdiff (filter_subset (fun T : ↑(Triples M) => (T.1 ∩ Y5).card = 3) TF_out) (f := fun T => (T.1 ∩ Y5).card)
    have h1 : ∑ T ∈ Out3, (T.1 ∩ Y5).card = 3 * Out3.card := by
      calc _ = ∑ _T ∈ Out3, 3 := sum_congr rfl fun T hT => (mem_filter.mp hT).2
        _ = 3 * Out3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ T ∈ TF_out \ Out3, (T.1 ∩ Y5).card ≤ 2 * (TF_out \ Out3).card := by
      calc _ ≤ ∑ _T ∈ TF_out \ Out3, 2 := sum_le_sum fun T hT => by
              have hle3 : (T.1 ∩ Y5).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
              have hne3 : (T.1 ∩ Y5).card ≠ 3 := fun h => (mem_sdiff.mp hT).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT).1, h⟩)
              omega
        _ = 2 * (TF_out \ Out3).card := by rw [sum_const, smul_eq_mul, mul_comm]
    change ∑ T ∈ TF_out \ Out3, (T.1 ∩ Y5).card + ∑ T ∈ Out3, (T.1 ∩ Y5).card = _ at hsp; omega
  have hOut_card_sp := card_sdiff_add_card_eq_card (filter_subset (fun T : ↑(Triples M) => (T.1 ∩ Y5).card = 3) TF_out)
  change (TF_out \ Out3).card + Out3.card = TF_out.card at hOut_card_sp
  have hOut3_eq2 : Out3.card = 2 := by omega
  have hOutR_eq2 : (TF_out \ Out3).card = 2 := by omega
  have hTFout_4 : TF_out.card = 4 := by omega
  have hsum_in_5 : ∑ T ∈ TF_in, (T.1 ∩ Y5).card = 5 := by omega
  have hex_T0 : ∃ T0 ∈ TF_in, (T0.1 ∩ Y5).card = 2 := by
    by_contra! hno
    have hle4 : ∑ T ∈ TF_in, (T.1 ∩ Y5).card ≤ 4 := by
      calc _ ≤ ∑ _T ∈ TF_in, 1 := sum_le_sum fun T hT => by
              have hle2 : (T.1 ∩ Y5).card ≤ 2 := by
                have hs : T.1 ∩ Y5 ⊆ T.1.erase y5 := fun w hw => mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
                have := card_le_card hs; rwa [card_erase_of_mem (mem_filter.mp hT).2, h3_triples hC T.1 T.2] at this
              have := hno T hT; omega
        _ = TF_in.card := by simp
        _ = 4 := hTF_in4
    omega
  obtain ⟨T0, hT0_in, hT0_2⟩ := hex_T0
  obtain ⟨u, v, huv, hT0_eq⟩ := card_eq_two.mp hT0_2
  have hu_T0 : u ∈ T0.1 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_self u {v})).1
  have hu_Y5 : u ∈ Y5 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_self u {v})).2
  have hv_T0 : v ∈ T0.1 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v))).1
  have hv_Y5 : v ∈ Y5 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v))).2
  obtain ⟨T1, T2, h12, hOut3_eq⟩ := card_eq_two.mp hOut3_eq2
  obtain ⟨T3, T4, h34, hOutR_eq⟩ := card_eq_two.mp hOutR_eq2
  have hT1_m : T1 ∈ Out3 := hOut3_eq.symm ▸ by simp
  have hT2_m : T2 ∈ Out3 := hOut3_eq.symm ▸ by simp
  have hT3_m : T3 ∈ TF_out \ Out3 := hOutR_eq.symm ▸ by simp
  have hT4_m : T4 ∈ TF_out \ Out3 := hOutR_eq.symm ▸ by simp
  have hT1_sub : T1.1 ⊆ Y5 := (eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T1.1 T1.2, (mem_filter.mp hT1_m).2])) ▸ inter_subset_right
  have hT2_sub : T2.1 ⊆ Y5 := (eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T2.1 T2.2, (mem_filter.mp hT2_m).2])) ▸ inter_subset_right
  have hun12_eq : T1.1 ∪ T2.1 = Y5 := by
    have hl12 := hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h))
    have h1c := h3_triples hC T1.1 T1.2; have h2c := h3_triples hC T2.1 T2.2
    have hci := card_union_add_card_inter T1.1 T2.1
    exact eq_of_subset_of_card_le (union_subset hT1_sub hT2_sub) (by omega)
  have hno_both (T : ↑(Triples M)) (hT : T ∈ TF_out) : ¬ (u ∈ T.1 ∧ v ∈ T.1) := fun ⟨huT, hvT⟩ => by
    have hne : T.1 ≠ T0.1 := fun h => (mem_sdiff.mp hT).2 (Subtype.ext h ▸ hT0_in)
    have hsub : ({u, v} : B) ⊆ T.1 ∩ T0.1 := by simp [insert_subset_iff, huT, hvT, hu_T0, hv_T0]
    have hc' := (card_le_card hsub).trans (hlin_triples hC T.1 T.2 T0.1 T0.2 hne)
    rw [card_pair huv] at hc'; omega
  have huv_in12 : (u ∈ T1.1 ∨ v ∈ T1.1) ∧ (u ∈ T2.1 ∨ v ∈ T2.1) := by
    have huU : u ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hu_Y5
    have hvU : v ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hv_Y5
    rcases mem_union.mp huU with hu1 | hu2 <;> rcases mem_union.mp hvU with hv1 | hv2
    · exact ((hno_both T1 (mem_filter.mp hT1_m).1) ⟨hu1, hv1⟩).elim
    · exact ⟨Or.inl hu1, Or.inr hv2⟩
    · exact ⟨Or.inr hv1, Or.inl hu2⟩
    · exact ((hno_both T2 (mem_filter.mp hT2_m).1) ⟨hu2, hv2⟩).elim
  have hhit_34 (w : V) (hw_Y5 : w ∈ Y5) (hw_T0 : w ∈ T0.1) (hw_not_both12 : ¬ (w ∈ T1.1 ∧ w ∈ T2.1)) : w ∈ T3.1 ∨ w ∈ T4.1 := by
    by_contra! hno
    have hsub : TF.filter (fun T => w ∈ T.1) ⊆ {T0, T1, T2} := fun T hT => by
      have hTF_T := (mem_filter.mp hT).1; have hwT := (mem_filter.mp hT).2
      by_cases hTin : T ∈ TF_in
      · have hTeq : T = T0 := by
          by_contra hne
          exact disjoint_left.mp (hdj_in hTin hT0_in hne) (mem_inter.mpr ⟨hwT, hw_Y5⟩) (mem_inter.mpr ⟨hw_T0, hw_Y5⟩)
        rw [hTeq]; simp
      · have hTout : T ∈ TF_out := mem_sdiff.mpr ⟨hTF_T, hTin⟩
        by_cases h3 : T ∈ Out3
        · rw [hOut3_eq] at h3; simp only [mem_insert, mem_singleton] at h3 ⊢; tauto
        · have hR : T ∈ TF_out \ Out3 := mem_sdiff.mpr ⟨hTout, h3⟩
          rw [hOutR_eq] at hR; rcases mem_insert.mp hR with rfl | h4'
          · exact (hno.1 hwT).elim
          · exact (hno.2 ((mem_singleton.mp h4') ▸ hwT)).elim
    have hle2 : (TF.filter (fun T => w ∈ T.1)).card ≤ 2 := by
      by_cases hw1 : w ∈ T1.1
      · have hw2 : w ∉ T2.1 := fun h => hw_not_both12 ⟨hw1, h⟩
        have hsub2 : TF.filter (fun T => w ∈ T.1) ⊆ {T0, T1} := fun T hT => by
          have hm := hsub hT; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hw2 (mem_filter.mp hT).2).elim
        exact (card_le_card hsub2).trans card_le_two
      · have hsub2 : TF.filter (fun T => w ∈ T.1) ⊆ {T0, T2} := fun T hT => by
          have hm := hsub hT; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact (hw1 (mem_filter.mp hT).2).elim; exact Or.inr rfl
        exact (card_le_card hsub2).trans card_le_two
    have := hdeg3 w hw_Y5; change 3 ≤ (TF.filter fun T => w ∈ T.1).card at this; omega
  have hu_not12 : ¬ (u ∈ T1.1 ∧ u ∈ T2.1) := fun ⟨h1, h2⟩ => by
    have hvU : v ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hv_Y5
    rcases mem_union.mp hvU with hv1 | hv2
    · exact hno_both T1 (mem_filter.mp hT1_m).1 ⟨h1, hv1⟩
    · exact hno_both T2 (mem_filter.mp hT2_m).1 ⟨h2, hv2⟩
  have hv_not12 : ¬ (v ∈ T1.1 ∧ v ∈ T2.1) := fun ⟨h1, h2⟩ => by
    have huU : u ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hu_Y5
    rcases mem_union.mp huU with hu1 | hu2
    · exact hno_both T1 (mem_filter.mp hT1_m).1 ⟨hu1, h1⟩
    · exact hno_both T2 (mem_filter.mp hT2_m).1 ⟨hu2, h2⟩
  have hu34 := hhit_34 u hu_Y5 hu_T0 hu_not12
  have hv34 := hhit_34 v hv_Y5 hv_T0 hv_not12
  have hall_meet : ∀ T ∈ TF_out, (T.1 ∩ T0.1).Nonempty := fun T hT => by
    by_cases h3 : T ∈ Out3
    · rw [hOut3_eq] at h3; rcases mem_insert.mp h3 with rfl | h2'
      · exact huv_in12.1.elim (fun h => ⟨u, mem_inter.mpr ⟨h, hu_T0⟩⟩) (fun h => ⟨v, mem_inter.mpr ⟨h, hv_T0⟩⟩)
      · rw [mem_singleton.mp h2']
        exact huv_in12.2.elim (fun h => ⟨u, mem_inter.mpr ⟨h, hu_T0⟩⟩) (fun h => ⟨v, mem_inter.mpr ⟨h, hv_T0⟩⟩)
    · have hR : T ∈ TF_out \ Out3 := mem_sdiff.mpr ⟨hT, h3⟩
      rw [hOutR_eq] at hR; rcases mem_insert.mp hR with rfl | h4'
      · rcases hu34 with hu3 | hu4
        · exact ⟨u, mem_inter.mpr ⟨hu3, hu_T0⟩⟩
        · rcases hv34 with hv3 | hv4
          · exact ⟨v, mem_inter.mpr ⟨hv3, hv_T0⟩⟩
          · exact (hno_both T4 (mem_sdiff.mp hT4_m).1 ⟨hu4, hv4⟩).elim
      · rw [mem_singleton.mp h4']
        rcases hu34 with hu3 | hu4
        · rcases hv34 with hv3 | hv4
          · exact (hno_both T3 (mem_sdiff.mp hT3_m).1 ⟨hu3, hv3⟩).elim
          · exact ⟨v, mem_inter.mpr ⟨hv4, hv_T0⟩⟩
        · exact ⟨u, mem_inter.mpr ⟨hu4, hu_T0⟩⟩
  have hc_in_inj : Set.InjOn c (TF_in : Set ↑(Triples M)) := fun A1 h1 A2 h2 heq => by
    by_contra hne; exact hc A1 A2 hne ⟨y5, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
  have hc_in_eq : TF_in.image c = F := eq_of_subset_of_card_le
    (fun i hi => by obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_filter.mp hT).1).2)
    (by rw [card_image_of_injOn hc_in_inj, hTF_in4, hF4])
  have hc_out_inj : Set.InjOn c (TF_out : Set ↑(Triples M)) := fun A1 h1 A2 h2 heq => by
    by_contra hne
    have hci : c A1 ∈ F := (mem_filter.mp (mem_sdiff.mp h1).1).2
    obtain ⟨A0, hA0_in, hA0_c⟩ := mem_image.mp (hc_in_eq.symm ▸ hci)
    have hA0_ne1 : A0 ≠ A1 := fun h => (mem_sdiff.mp h1).2 (h ▸ hA0_in)
    have hA0_ne2 : A0 ≠ A2 := fun h => (mem_sdiff.mp h2).2 (h ▸ hA0_in)
    have hsub3 : ({A0, A1, A2} : Finset ↑(Triples M)) ⊆ (Triples M).attach.filter fun T => c T = c A1 := by
      simp [insert_subset_iff, hA0_c, heq]
    have h3 := (card_le_card hsub3).trans (hpaired (c A1))
    rw [card_insert_of_notMem (by simp [hA0_ne1, hA0_ne2]), card_pair hne] at h3; omega
  have hc_out_eq : TF_out.image c = F := eq_of_subset_of_card_le
    (fun i hi => by obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_sdiff.mp hT).1).2)
    (by rw [card_image_of_injOn hc_out_inj, hTFout_4, hF4])
  obtain ⟨T', hT'_out, hT'_c⟩ := mem_image.mp (hc_out_eq.symm ▸ (mem_filter.mp (mem_filter.mp hT0_in).1).2)
  have hne : T' ≠ T0 := fun h => (mem_sdiff.mp hT'_out).2 (h ▸ hT0_in)
  exact hc T' T0 hne (hall_meet T' hT'_out) hT'_c

set_option maxHeartbeats 1200000 in
/-- Case B helper: a color `j ∈ used x` avoiding `z1, z2` that is used by `≥ 5` vertices of `Y`
and has no triple at `≥ 4` vertices of `Y` covers `≥ 2` pairs of `Y` (all disjoint from `TF`). -/
private lemma color_covers_two_pairs_in_Y {L M : S} (hC : Core L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x z1 z2 : V} {Y P_union S4 W : B}
    (hY_rem : Y = nb (remaining M A) x)
    (hW_eq : W = univ \ (({x, z1, z2} : B) ∪ Y)) (hW3 : W.card = 3)
    (hPu_sub : P_union ⊆ Y) (hPu_ge5 : 5 ≤ P_union.card)
    (hS4_sub : S4 ⊆ P_union) (hS4_ge4 : 4 ≤ S4.card)
    {j : I} (hjx : j ∈ used c A x) (hj1 : j ∉ used c A z1) (hj2 : j ∉ used c A z2)
    (hPu_j : ∀ y ∈ P_union, j ∈ used c A y)
    (hS4_no_tr : ∀ y ∈ S4, ∀ T : ↑(Triples M), y ∈ T.1 → c T ≠ j) :
    let Ej := ((A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).image Prod.fst) ∪
              (((Triples M).attach.filter fun T => c T = j).biUnion fun T => (T.1 ∩ Y).powersetCard 2)
    2 ≤ Ej.card ∧ Ej ⊆ Y.powersetCard 2 := by
  intro Ej
  have hEj_sub : Ej ⊆ Y.powersetCard 2 := union_subset
    (fun e he => by obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact mem_powersetCard.mpr ⟨(mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp hp).1).1⟩)
    (biUnion_subset.mpr fun _ _ e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
  refine ⟨?_, hEj_sub⟩
  have hex_wx : ∃ wx ∈ W,
      (∀ T : ↑(Triples M), c T = j → x ∉ T.1 → wx ∉ T.1) ∧
      (∀ p ∈ A, p.2 = j → x ∉ p.1 → wx ∉ p.1) := by
    rcases mem_union.mp hjx with ht | hp
    · obtain ⟨Tx, hxTx, hTxj⟩ := mem_tc.mp ht
      have hTx_nY : ∀ y ∈ Y, y ∉ Tx.1 := fun y hy hyTx => by
        have hp := (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hy))).1
        have hne : ({x, y} : B) ≠ Tx.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC Tx.1 Tx.2; rw [h] at c1; omega
        have hsub : ({x, y} : B) ⊆ ({x, y} : B) ∩ Tx.1 := by simp [hxTx, hyTx]
        have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) Tx.1 (Core.subset hC (mem_filter.mp Tx.2).1) hne)
        rw [card_pair (mem_pair_ne hp)] at hc'; omega
      have hTx_nz1 : z1 ∉ Tx.1 := fun h => hj1 (mem_union_left _ (mem_tc.mpr ⟨Tx, h, hTxj⟩))
      have hTx_nz2 : z2 ∉ Tx.1 := fun h => hj2 (mem_union_left _ (mem_tc.mpr ⟨Tx, h, hTxj⟩))
      obtain ⟨wx, hwx⟩ := card_pos.mp (by rw [card_erase_of_mem hxTx, h3_triples hC Tx.1 Tx.2]; decide : 0 < (Tx.1.erase x).card)
      have hwx_ne : wx ≠ x := (mem_erase.mp hwx).1; have hwx_Tx : wx ∈ Tx.1 := (mem_erase.mp hwx).2
      have hwxW : wx ∈ W := by
        rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl; exact hwx_ne rfl; exact hTx_nz1 hwx_Tx; exact hTx_nz2 hwx_Tx
        · exact hTx_nY wx hY hwx_Tx
      exact ⟨wx, hwxW,
        fun T hTj hxT hwxT => hc T Tx (fun h => hxT (h ▸ hxTx)) ⟨wx, mem_inter.mpr ⟨hwxT, hwx_Tx⟩⟩ (hTj.trans hTxj.symm),
        fun p hpA hpj _ hwxp => disjoint_left.mp ((hA.1 p hpA).2 Tx (hTxj.trans hpj.symm)) hwx_Tx hwxp⟩
    · obtain ⟨px, hpxA, hxpx, hpxj⟩ := mem_pc.mp hp
      obtain ⟨wx, hwx_ne, hpx_eq⟩ := ends (pair2 (hA.1 px hpxA).1) hxpx
      have hwx_nY : wx ∉ Y := fun hY => (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hY))).2 (mem_image.mpr ⟨px, hpxA, hpx_eq⟩)
      have hwx_nz1 : wx ≠ z1 := fun h => hj1 (mem_union_right _ (mem_pc.mpr ⟨px, hpxA, by rw [hpx_eq, h]; simp, hpxj⟩))
      have hwx_nz2 : wx ≠ z2 := fun h => hj2 (mem_union_right _ (mem_pc.mpr ⟨px, hpxA, by rw [hpx_eq, h]; simp, hpxj⟩))
      have hwxW : wx ∈ W := by
        rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl; exact hwx_ne rfl; exact hwx_nz1 rfl; exact hwx_nz2 rfl
        · exact hwx_nY hY
      exact ⟨wx, hwxW,
        fun T hTj _ hwxT => disjoint_left.mp ((hA.1 px hpxA).2 T (hTj.trans hpxj.symm)) hwxT (by rw [hpx_eq]; simp),
        fun p hpA hpj hxp hwxp => disjoint_left.mp ((hA.2 p hpA px hpxA (fun h => hxp (h ▸ hxpx))).2 (hpj.trans hpxj.symm)) hwxp (by rw [hpx_eq]; simp)⟩
  obtain ⟨wx, hwxW, hwx_noT, hwx_noA⟩ := hex_wx
  let Wf := W.erase wx
  have hWf2 : Wf.card = 2 := by dsimp [Wf]; rw [card_erase_of_mem hwxW, hW3]
  have hmatch_bound (U Wsub : B) (hUY : U ⊆ Y)
      (hU_A : ∀ y ∈ U, ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ ∀ w ∈ p.1, w ≠ y → w ∈ Y ∪ Wsub) :
      U.card ≤ 2 * (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card + Wsub.card := by
    let U_in := U.filter fun y => ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ p.1 ⊆ Y
    let U_out := U \ U_in
    have hsp := card_sdiff_add_card_eq_card (filter_subset (fun y => ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ p.1 ⊆ Y) U)
    change U_out.card + U_in.card = U.card at hsp
    have h1 : U_in.card ≤ 2 * (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card := by
      have hsub : U_in ⊆ (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).biUnion Prod.fst := fun y hy => by
        obtain ⟨p, hpA, hpj, hyp, hpY⟩ := (mem_filter.mp hy).2
        exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpj, hpY⟩, hyp⟩
      calc U_in.card ≤ ∑ p ∈ A.filter (fun p => p.2 = j ∧ p.1 ⊆ Y), p.1.card := (card_le_card hsub).trans card_biUnion_le
        _ = ∑ _p ∈ A.filter (fun p => p.2 = j ∧ p.1 ⊆ Y), 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
        _ = 2 * (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : U_out.card ≤ Wsub.card := by
      have hex (y : ↑U_out) : ∃ w ∈ Wsub, ∃ p ∈ A, p.2 = j ∧ p.1 = {y.1, w} := by
        obtain ⟨p, hpA, hpj, hyp, hp_end⟩ := hU_A y.1 (mem_sdiff.mp y.2).1
        obtain ⟨w, hwy, hp_eq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        have hw_nY : w ∉ Y := fun hwY => (mem_sdiff.mp y.2).2 (mem_filter.mpr ⟨(mem_sdiff.mp y.2).1, p, hpA, hpj, hyp,
          by rw [hp_eq]; exact insert_subset_iff.mpr ⟨hUY (mem_sdiff.mp y.2).1, singleton_subset_iff.mpr hwY⟩⟩)
        have hwW : w ∈ Wsub := (mem_union.mp (hp_end w (by rw [hp_eq]; simp) hwy)).resolve_left hw_nY
        exact ⟨w, hwW, p, hpA, hpj, hp_eq⟩
      choose f hfW hfp using hex
      have hinj : Function.Injective f := fun y1 y2 heq => Subtype.ext <| by
        obtain ⟨p1, hp1A, hp1j, hp1_eq⟩ := hfp y1
        obtain ⟨p2, hp2A, hp2j, hp2_eq⟩ := hfp y2
        by_cases hp12 : p1 = p2
        · have hy1_in : y1.1 ∈ ({y2.1, f y2} : B) := by rw [← hp2_eq, ← hp12, hp1_eq]; simp
          exact (mem_insert.mp hy1_in).resolve_right (fun h =>
            mem_pair_ne (hp1_eq ▸ (hA.1 p1 hp1A).1) (by rw [heq, mem_singleton.mp h]))
        · exact (disjoint_left.mp ((hA.2 p1 hp1A p2 hp2A hp12).2 (hp1j.trans hp2j.symm))
            (by rw [hp1_eq]; simp : f y1 ∈ p1.1) (by rw [hp2_eq, heq]; simp : f y1 ∈ p2.1)).elim
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (fun y : ↑U_out => (⟨f y, hfW y⟩ : ↑Wsub))
        (fun a b h => hinj (congrArg Subtype.val h))
    omega
  have hend_YWf (y : V) (hyY : y ∈ Y) (p : Entry) (hpA : p ∈ A) (hpj : p.2 = j) (hyp : y ∈ p.1)
      (w : V) (hwp : w ∈ p.1) (hwy : w ≠ y) : w ∈ Y ∪ Wf := by
    have hpx : x ∉ p.1 := fun hxp => by
      have hp_eq : p.1 = {x, y} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxp, singleton_subset_iff.mpr hyp⟩)
        (by rw [card_pair (fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hyY))).1 h), pair2 (hA.1 p hpA).1])).symm
      exact (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hyY))).2 (mem_image.mpr ⟨p, hpA, hp_eq⟩)
    by_cases hwY : w ∈ Y
    · exact mem_union_left _ hwY
    · refine mem_union_right _ (mem_erase.mpr ⟨fun h => hwx_noA p hpA hpj hpx (h ▸ hwp), ?_⟩)
      rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
      rcases mem_union.mp h with h3 | hY'
      · simp only [mem_insert, mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl
        · exact hpx hwp
        · exact hj1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hpj⟩))
        · exact hj2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hpj⟩))
      · exact hwY hY'
  have hEj_ge_A : (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card ≤ Ej.card := by
    have hsub : (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).image Prod.fst ⊆ Ej := subset_union_left
    have hinj : Set.InjOn Prod.fst ((A.filter fun p => p.2 = j ∧ p.1 ⊆ Y : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      rcases p1 with ⟨e1, i1⟩; rcases p2 with ⟨e2, i2⟩; dsimp at heq
      have hi1 : i1 = j := (mem_filter.mp h1).2.1; have hi2 : i2 = j := (mem_filter.mp h2).2.1
      rw [heq, hi1, hi2]
    exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
  by_cases hex_T : ∃ T : ↑(Triples M), c T = j ∧ (T.1 ∩ P_union).Nonempty
  · obtain ⟨T, hTj, ⟨yt, hyt⟩⟩ := hex_T
    have hyt_T := (mem_inter.mp hyt).1; have hyt_Y : yt ∈ Y := hPu_sub (mem_inter.mp hyt).2
    have hx_nT : x ∉ T.1 := fun hxT => by
      have hp := (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hyt_Y))).1
      have hne : ({x, yt} : B) ≠ T.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
      have hsub : ({x, yt} : B) ⊆ ({x, yt} : B) ∩ T.1 := by simp [hxT, hyt_T]
      have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
      rw [card_pair (mem_pair_ne hp)] at hc'; omega
    have hT_sub : T.1 ⊆ Y ∪ Wf := fun w hw => by
      by_cases hwY : w ∈ Y
      · exact mem_union_left _ hwY
      · refine mem_union_right _ (mem_erase.mpr ⟨fun h => hwx_noT T hTj hx_nT (h ▸ hw), ?_⟩)
        rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY'
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl
          · exact hx_nT hw
          · exact hj1 (mem_union_left _ (mem_tc.mpr ⟨T, hw, hTj⟩))
          · exact hj2 (mem_union_left _ (mem_tc.mpr ⟨T, hw, hTj⟩))
        · exact hwY hY'
    have hS4_A (y : V) (hy : y ∈ S4) : ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ ∀ w ∈ p.1, w ≠ y → w ∈ Y ∪ (Wf \ T.1) := by
      rcases mem_union.mp (hPu_j y (hS4_sub hy)) with ht | hp
      · obtain ⟨T', hyT', hT'j⟩ := mem_tc.mp ht; exact ((hS4_no_tr y hy T' hyT') hT'j).elim
      · obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp hp
        refine ⟨p, hpA, hpj, hyp, fun w hwp hwy => ?_⟩
        rcases mem_union.mp (hend_YWf y (hPu_sub (hS4_sub hy)) p hpA hpj hyp w hwp hwy) with hwY | hwWf
        · exact mem_union_left _ hwY
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwWf, fun hwT => disjoint_left.mp ((hA.1 p hpA).2 T (hTj.trans hpj.symm)) hwT hwp⟩)
    have hbd_S4 := hmatch_bound S4 (Wf \ T.1) (hS4_sub.trans hPu_sub) hS4_A
    have hdj_YWf : Disjoint Y Wf := disjoint_left.mpr fun w hwY hwWf => by
      have hwW := (mem_erase.mp hwWf).2; rw [hW_eq] at hwW; exact (mem_sdiff.mp hwW).2 (mem_union_right _ hwY)
    have hT_sp : (T.1 ∩ Y).card + (T.1 ∩ Wf).card = 3 := by
      have hu : (T.1 ∩ Y) ∪ (T.1 ∩ Wf) = T.1 := by
        ext w; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (mem_union.mp (hT_sub h)).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
      rw [← card_union_of_disjoint (hdj_YWf.mono inter_subset_right inter_subset_right), hu, h3_triples hC T.1 T.2]
    have hWf_sp := card_sdiff_add_card_inter Wf T.1; rw [inter_comm Wf T.1] at hWf_sp
    by_cases hTY3 : (T.1 ∩ Y).card = 3
    · have hsub : (T.1 ∩ Y).powersetCard 2 ⊆ Ej := fun e he => mem_union_right _ (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTj⟩, he⟩)
      have hc' := card_le_card hsub; rw [card_powersetCard, hTY3] at hc'
      have : (3 : ℕ).choose 2 = 3 := by decide
      omega
    · omega
  · push Not at hex_T
    have hPu_A (y : V) (hy : y ∈ P_union) : ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ ∀ w ∈ p.1, w ≠ y → w ∈ Y ∪ Wf := by
      rcases mem_union.mp (hPu_j y hy) with ht | hp
      · obtain ⟨T, hyT, hTj⟩ := mem_tc.mp ht
        exact (notMem_empty y (hex_T T hTj ▸ mem_inter.mpr ⟨hyT, hy⟩)).elim
      · obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp hp
        exact ⟨p, hpA, hpj, hyp, hend_YWf y (hPu_sub hy) p hpA hpj hyp⟩
    have hbd := hmatch_bound P_union Wf hPu_sub hPu_A
    omega

set_option maxHeartbeats 2400000 in
/-- Under any paired 7-coloring, `pd ≤ 8`, and `|high M| ≤ 3`, optimal absorption leaves `rd ≤ 5` everywhere! -/
private lemma degree_five_of_three_high {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    (hthree : (high M).card ≤ 3) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6_le := degree_six_bound hC h8 hc hpaired hA hm hcard x
  have hx6 : rd M A x = 6 := by omega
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
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let TF := (Triples M).attach.filter fun T => c T ∈ F
  have hY6 : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x; omega
  have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
  have hF_ge4 : 4 ≤ F.card := by
    have ha := load_bound_nine hC h8 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]]; omega
  have hF_card : F.card + (used c A x).card = 7 := by
    dsimp [F]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ (used c A x); rw [Fintype.card_fin] at this; omega
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he, hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    exact (mem_union.mp ((no_add hA hm hcard he hf).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
  have hinc_pt (y : V) (hy : y ∈ Y) :
      F.card ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
    have hcov : F ⊆ ((TF.filter fun T => y ∈ T.1).image c) ∪ ((P.filter fun p => y ∈ p.1).image Prod.snd) := fun i hi => by
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · obtain ⟨T, hyT, hTi⟩ := mem_tc.mp ht
        exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hyT⟩, hTi⟩)
      · obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hi, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩)
    exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hinc : 6 * F.card ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
    have hsum := sum_le_sum hinc_pt
    rw [sum_const, smul_eq_mul, hY6, sum_add_distrib] at hsum
    have hsw1 : ∑ y ∈ Y, (TF.filter fun T => y ∈ T.1).card = ∑ T ∈ TF, (T.1 ∩ Y).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
    have hsw2 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = ∑ p ∈ P, (p.1 ∩ Y).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
    rw [hsw1, hsw2] at hsum; exact hsum
  have hTF_le : TF.card ≤ 2 * F.card := by
    have hu : TF = F.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
      ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    rw [hu, card_biUnion]
    · calc _ ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i _ => hpaired i
        _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hP_no_inY (p : Entry) (hp : p ∈ P) (y1 y2 : V) (hp1 : p.1 = {y1, y2})
      (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) : False := by
    obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hp
    have hp_pair : (({y1, y2} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hp_pair' : (({y2, y1} : B), p.2) ∈ A := by rwa [pair_comm]
    have hry1 : 5 ≤ rd M A y1 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy2) hp_pair' (mem_sdiff.mp hiF).2; omega
    have hry2 : 5 ≤ rd M A y2 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiF).2; omega
    have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiF).2
    have hint4 : 4 ≤ (used c A y1 ∩ used c A y2).card :=
      hF_ge4.trans (card_le_card (subset_inter (fun j hj => hcover y1 hy1 j hj) (fun j hj => hcover y2 hy2 j hj)))
    have hun := card_union_add_card_inter (used c A y1) (used c A y2)
    rw [hrec, card_univ, Fintype.card_fin] at hun
    have hly1 := load_bound_nine hC h8 hc hA y1; have hly2 := load_bound_nine hC h8 hc hA y2; omega
  let Z := (((high M).erase x) \ Y).filter fun z => 5 ≤ rd M A z ∧ ∃ p ∈ P, z ∈ p.1
  have hmove (y z : V) (hy : y ∈ Y) (i : I) (hp : (({y, z} : B), i) ∈ P) : z ∈ Z := by
    obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hp
    have hi := (mem_sdiff.mp hiF).2
    have hxz : x ≠ z := fun hh => hi (mem_union_right _ (mem_pc.mpr ⟨_, hpA, by simp [hh], rfl⟩))
    obtain ⟨he, hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    have hD : Valid c D := swap_valid hA hpA hi he hf
    obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne he) hxz (mem_pair_ne (hA.1 _ hpA).1) hpA hf
    obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h8 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    have hzh : z ∈ high M := by
      by_cases hab : 6 ≤ rd M A z
      · exact high_of_six hA hm hcard hab
      · have heq : score M D = score M A := ht.2 (by omega)
        exact high_of_six hD (fun E hE => heq.symm ▸ hm E hE)
          (fun E hE h => hDc.symm ▸ hcard E hE (h.trans heq)) (by omega)
    have hz_nY : z ∉ Y := fun hzY => hP_no_inY (({y, z} : B), i) hp y z rfl hy hzY
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxz.symm, hzh⟩, hz_nY⟩, by omega, _, hp, by simp⟩
  have hP_struct (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 ∧ ∃ y ∈ Y, ∃ z ∈ Z, p.1 = {y, z} := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_eq : (({y, z} : B), p.2) ∈ P := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hzZ := hmove y z hyY p.2 hp_eq
    have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
    have h1 : (p.1 ∩ Y).card = 1 := by
      have heq : p.1 ∩ Y = {y} := by
        ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_nY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [heq, card_singleton]
    exact ⟨h1, y, hyY, z, hzZ, hp1⟩
  have hP_sum_eq : ∑ p ∈ P, (p.1 ∩ Y).card = P.card := by
    calc _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => (hP_struct p hp).1
      _ = P.card := by simp
  have hP_le_Z : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    have h1 : P.card = ∑ p ∈ P, (p.1 ∩ Z).card := by
      calc P.card = ∑ _p ∈ P, 1 := by simp
        _ = ∑ p ∈ P, (p.1 ∩ Z).card := sum_congr rfl fun p hp => by
              obtain ⟨_, y, hyY, z, hzZ, hp1⟩ := hP_struct p hp
              have heq : p.1 ∩ Z = {z} := by
                ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h, hwZ⟩ => h.resolve_left (fun h' => (mem_sdiff.mp (mem_filter.mp hwZ).1).2 (h' ▸ hyY)), fun h => ⟨Or.inr h, h ▸ hzZ⟩⟩
              rw [heq, card_singleton]
    rw [h1]
    have h2 (p : Entry) : (p.1 ∩ Z).card = (Z.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
    simp only [h2, card_filter]; rw [Finset.sum_comm]
  have hZ_le2 : Z.card ≤ 2 := by
    have hsub : Z ⊆ (high M).erase x := fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).1
    have h := card_le_card hsub; rw [card_erase_of_mem hx] at h; omega
  have hPz_le3 (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 3 := by
    have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have hrz := (mem_filter.mp hz).2.1; have := rd_add_ac hA z; have := h8 z; omega
  have hP_le_3Z : P.card ≤ 3 * Z.card := by
    rw [hP_le_Z]; calc _ ≤ ∑ _z ∈ Z, 3 := sum_le_sum hPz_le3
      _ = 3 * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hTF_p := (pair_inc_bound hC TF Y).1
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  rw [hY6, h62] at hTF_p; rw [hP_sum_eq] at hinc
  have hF4 : F.card = 4 := by omega
  have hux3 : (used c A x).card = 3 := by omega
  have hZ2 : Z.card = 2 := by omega
  obtain ⟨za, zb, hzab, hZ_ab⟩ := card_eq_two.mp hZ2
  have hzaZ : za ∈ Z := hZ_ab.symm ▸ by simp
  have hzbZ : zb ∈ Z := hZ_ab.symm ▸ by simp
  have hP_ab : P.card = (P.filter fun p => za ∈ p.1).card + (P.filter fun p => zb ∈ p.1).card := by
    rw [hP_le_Z, hZ_ab, sum_pair hzab]
  have hex_ord : ∃ z1 z2 : V, z1 ≠ z2 ∧ Z = {z1, z2} ∧ (P.filter fun p => z1 ∈ p.1).card = 3 ∧
      2 ≤ (P.filter fun p => z2 ∈ p.1).card := by
    have ha3 := hPz_le3 za hzaZ; have hb3 := hPz_le3 zb hzbZ
    by_cases ha : (P.filter fun p => za ∈ p.1).card = 3
    · exact ⟨za, zb, hzab, hZ_ab, ha, by omega⟩
    · exact ⟨zb, za, hzab.symm, by rw [hZ_ab, pair_comm], by omega, by omega⟩
  obtain ⟨z1, z2, hz12, hZ_eq, hPz1_3, hPz2_ge2⟩ := hex_ord
  have hz1Z : z1 ∈ Z := hZ_eq.symm ▸ by simp
  have hz2Z : z2 ∈ Z := hZ_eq.symm ▸ by simp
  have hz1_nx : z1 ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz1Z).1).1).1
  have hz2_nx : z2 ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz2Z).1).1).1
  have hz1_h : z1 ∈ high M := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz1Z).1).1).2
  have hz2_h : z2 ∈ high M := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz2Z).1).1).2
  have hz1_nY : z1 ∉ Y := (mem_sdiff.mp (mem_filter.mp hz1Z).1).2
  have hz2_nY : z2 ∉ Y := (mem_sdiff.mp (mem_filter.mp hz2Z).1).2
  have hhi_eq : high M = {x, z1, z2} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hx, hz1_h, hz2_h])
    (by rw [card_insert_of_notMem (by simp [hz1_nx.symm, hz2_nx.symm]), card_pair hz12]; exact hthree)).symm
  -- Exact stats for any z ∈ Z with |P_z| = 3:
  have hfull3 (z : V) (hzZ : z ∈ Z) (hPz3 : (P.filter fun p => z ∈ p.1).card = 3) :
      rd M A z = 5 ∧ ac A z = 3 ∧ td M z = 1 ∧ (used c A z).card = 4 ∧ ((used c A z) \ F).card ≤ 1 := by
    have hrz := (mem_filter.mp hzZ).2.1
    have hzh : z ∈ high M := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hzZ).1).1).2
    have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have := rd_add_ac hA z; have := h8 z; have := d_bound hC z; have := td_pos_of_full hC z
    have := (mem_filter.mp hzh).2; have huc := used_card hc hA z
    have hsub : (P.filter fun p => z ∈ p.1).image Prod.snd ⊆ used c A z ∩ F := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩),
        (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
    have hinj : Set.InjOn Prod.snd ((P.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      by_contra hne
      exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2 heq)
        (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hge3 : 3 ≤ (used c A z ∩ F).card := by have := card_le_card hsub; rwa [card_image_of_injOn hinj, hPz3] at this
    have hsd := card_sdiff_add_card_inter (used c A z) F
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hrz1_5, hacz1_3, htdz1_1, huz1_4, hz1_out_le1⟩ := hfull3 z1 hz1Z hPz1_3
  -- Prove {z1, z2} ∉ remaining M A (edge_color7 if rd z2 = 5; pigeonhole on F if rd z2 = 6)!
  have hnot_z1z2 : ({z1, z2} : B) ∉ remaining M A := fun hrem => by
    have hrz2_le6 : rd M A z2 ≤ 6 := degree_six_bound hC h8 hc hpaired hA hm hcard z2
    have hrz2_ge5 : 5 ≤ rd M A z2 := (mem_filter.mp hz2Z).2.1
    by_cases hrz2_5 : rd M A z2 = 5
    · have hle1 := edge_color7 hC h8 hc hA hm hcard hx6 hrz1_5 hrz2_5 hz1_nx hz2_nx hrem P
        (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_sdiff.mp (mem_filter.mp hp).2.1).2)
        (fun p hp hz1p => by
          obtain ⟨_, y, hyY, z', hz'Z, hp1⟩ := hP_struct p hp
          have hz'eq : z' = z1 := by
            rw [hp1] at hz1p; exact (mem_singleton.mp ((mem_insert.mp hz1p).resolve_left (fun h => hz1_nY (h ▸ hyY)))).symm
          exact ⟨y, hyY, hz'eq ▸ hp1⟩)
        hz1_nY hz2_nY
      omega
    · have hrz2_6 : rd M A z2 = 6 := by omega
      have huz2_le3 : (used c A z2).card ≤ 3 := by have := load_bound_nine hC h8 hc hA z2; omega
      have hcap (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ (used c A z ∩ F).card := by
        have hsub : (P.filter fun p => z ∈ p.1).image Prod.snd ⊆ used c A z ∩ F := fun i hi => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
          exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩),
            (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
        have hinj : Set.InjOn Prod.snd ((P.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2 heq)
            (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have := card_le_card hsub; rwa [card_image_of_injOn hinj] at this
      have h1 := hcap z1 hz1Z; have h2 := hcap z2 hz2Z
      have hintF : 1 ≤ ((used c A z1 ∩ F) ∩ (used c A z2 ∩ F)).card := by
        have hcu := card_union_add_card_inter (used c A z1 ∩ F) (used c A z2 ∩ F)
        have hle4 : ((used c A z1 ∩ F) ∪ (used c A z2 ∩ F)).card ≤ 4 :=
          (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hF4)
        omega
      have hint_ge1 : 1 ≤ (used c A z1 ∩ used c A z2).card :=
        hintF.trans (card_le_card fun i hi => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1, (mem_inter.mp (mem_inter.mp hi).2).1⟩)
      have hcov := no_add hA hm hcard (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
      have hcu := card_union_add_card_inter (used c A z1) (used c A z2)
      rw [hcov, card_univ, Fintype.card_fin] at hcu; omega
  let W := (univ : B) \ (({x, z1, z2} : B) ∪ Y)
  have hW3 : W.card = 3 := by
    have hdj : Disjoint ({x, z1, z2} : B) Y := disjoint_left.mpr fun w hw1 hw2 => by
      simp only [mem_insert, mem_singleton] at hw1
      rcases hw1 with rfl | rfl | rfl; exact hxY hw2; exact hz1_nY hw2; exact hz2_nY hw2
    have h3c : ({x, z1, z2} : B).card = 3 := by rw [card_insert_of_notMem (by simp [hz1_nx.symm, hz2_nx.symm]), card_pair hz12]
    dsimp [W]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdj, h3c, hY6]
  let P1Y := Y.filter fun y => ∃ p ∈ P, p.1 = {y, z1}
  let P2Y := Y.filter fun y => ∃ p ∈ P, p.1 = {y, z2}
  have hPY_card (z : V) (hzZ : z ∈ Z) : (Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}).card = (P.filter fun p => z ∈ p.1).card := by
    have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
    have hsub1 : (P.filter fun p => z ∈ p.1).image (fun p => p.1.erase z) ⊆ (Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}).image singleton := fun s hs => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      obtain ⟨_, y, hyY, z', _, hp1⟩ := hP_struct p (mem_filter.mp hp).1
      have hzz' : z' = z := by have hzp := (mem_filter.mp hp).2; rw [hp1] at hzp; exact (mem_singleton.mp ((mem_insert.mp hzp).resolve_left (fun h => hz_nY (h ▸ hyY)))).symm
      rw [hzz'] at hp1
      have hzy : z ≠ y := fun h => hz_nY (h ▸ hyY)
      have her : p.1.erase z = {y} := by rw [hp1, pair_comm, erase_insert (by simp [hzy])]
      rw [her]; exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hyY, p, (mem_filter.mp hp).1, hp1⟩, rfl⟩
    have hinj1 : Set.InjOn (fun p : Entry => p.1.erase z) ((P.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      by_contra hne
      have hp1_eq : p1.1 = insert z (p1.1.erase z) := (insert_erase (mem_filter.mp h1).2).symm
      have hp2_eq : p2.1 = insert z (p2.1.erase z) := (insert_erase (mem_filter.mp h2).2).symm
      dsimp only at heq
      exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (hp1_eq.trans (by rw [heq]; exact hp2_eq.symm))
    have hge := (card_image_of_injOn hinj1) ▸ (card_le_card hsub1).trans card_image_le
    have hsub2 : (Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}).image (fun y => ({y, z} : B)) ⊆ (P.filter fun p => z ∈ p.1).image Prod.fst := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he; obtain ⟨p, hpP, hp1⟩ := (mem_filter.mp hy).2
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hpP, by rw [hp1]; simp⟩, hp1⟩
    have hinj2 : Set.InjOn (fun y => ({y, z} : B)) ((Y.filter fun y => ∃ p ∈ P, p.1 = {y, z} : B) : Set V) := fun y1 hy1 y2 hy2 heq => by
      dsimp only at heq
      exact (mem_insert.mp (show y1 ∈ ({y2, z} : B) by rw [← heq]; simp)).resolve_right (fun h => hz_nY ((mem_singleton.mp h) ▸ (mem_filter.mp hy1).1))
    have hle := (card_image_of_injOn hinj2) ▸ (card_le_card hsub2).trans card_image_le
    omega
  have hP1Y_3 : P1Y.card = 3 := (hPY_card z1 hz1Z).trans hPz1_3
  have hP2Y_eq : P2Y.card = (P.filter fun p => z2 ∈ p.1).card := hPY_card z2 hz2Z
  -- Helper: count P-edges at y ∈ Y equals (if y ∈ P1Y then 1 else 0) + (if y ∈ P2Y then 1 else 0)!
  have hPy_count (y : V) (hyY : y ∈ Y) :
      (P.filter fun p => y ∈ p.1).card = (if y ∈ P1Y then 1 else 0) + (if y ∈ P2Y then 1 else 0) := by
    have h1 (z : V) (hzZ : z ∈ Z) :
        ((P.filter fun p => y ∈ p.1).filter fun p => z ∈ p.1).card = if ∃ p ∈ P, p.1 = {y, z} then 1 else 0 := by
      have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
      have hyz : y ≠ z := fun h => hz_nY (h ▸ hyY)
      by_cases hex : ∃ p ∈ P, p.1 = {y, z}
      · rw [if_pos hex]; obtain ⟨p0, hp0P, hp0_eq⟩ := hex
        have hmem : p0 ∈ (P.filter fun p => y ∈ p.1).filter fun p => z ∈ p.1 :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp0P, by rw [hp0_eq]; simp⟩, by rw [hp0_eq]; simp⟩
        have hle1 : ((P.filter fun p => y ∈ p.1).filter fun p => z ∈ p.1).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
          by_contra hne
          have ha_eq : a.1 = {y, z} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2, singleton_subset_iff.mpr (mem_filter.mp ha).2⟩)
            (by rw [card_pair hyz, pair2 (hA.1 a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1])).symm
          have hb_eq : b.1 = {y, z} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).2, singleton_subset_iff.mpr (mem_filter.mp hb).2⟩)
            (by rw [card_pair hyz, pair2 (hA.1 b (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).1])).symm
          exact (hA.2 a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1 b (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 hne).1 (ha_eq.trans hb_eq.symm)
        have hpos : 1 ≤ _ := card_pos.mpr ⟨p0, hmem⟩; omega
      · rw [if_neg hex]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro p hp
        have hp_eq : p.1 = {y, z} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2, singleton_subset_iff.mpr (mem_filter.mp hp).2⟩)
          (by rw [card_pair hyz, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1])).symm
        exact hex ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, hp_eq⟩
    have hsp : P.filter (fun p => y ∈ p.1) = ((P.filter fun p => y ∈ p.1).filter fun p => z1 ∈ p.1) ∪
        ((P.filter fun p => y ∈ p.1).filter fun p => z2 ∈ p.1) := by
      ext p; simp only [mem_union, mem_filter]
      refine ⟨fun ⟨hpP, hyp⟩ => ?_, fun h => h.elim And.left And.left⟩
      obtain ⟨_, y', hy'Y, z', hz'Z, hp1⟩ := hP_struct p hpP
      rw [hZ_eq] at hz'Z; rcases mem_insert.mp hz'Z with rfl | h'
      · exact Or.inl ⟨⟨hpP, hyp⟩, by rw [hp1]; simp⟩
      · rw [mem_singleton.mp h'] at hp1; exact Or.inr ⟨⟨hpP, hyp⟩, by rw [hp1]; simp⟩
    have hdj : Disjoint ((P.filter fun p => y ∈ p.1).filter fun p => z1 ∈ p.1)
        ((P.filter fun p => y ∈ p.1).filter fun p => z2 ∈ p.1) := disjoint_left.mpr fun p h1' h2' => by
      obtain ⟨_, y', hy'Y, z', hz'Z, hp1⟩ := hP_struct p (mem_filter.mp (mem_filter.mp h1').1).1
      have hsub3 : ({y, z1, z2} : B) ⊆ p.1 := by simp [insert_subset_iff, (mem_filter.mp (mem_filter.mp h1').1).2, (mem_filter.mp h1').2, (mem_filter.mp h2').2]
      have h3 := card_le_card hsub3
      have hyz1 : y ≠ z1 := fun h => hz1_nY (h ▸ hyY)
      have hyz2 : y ≠ z2 := fun h => hz2_nY (h ▸ hyY)
      rw [card_insert_of_notMem (by simp [hyz1, hyz2]), card_pair hz12,
          pair2 (hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp h1').1).1).1).1] at h3; omega
    rw [hsp, card_union_of_disjoint hdj, h1 z1 hz1Z, h1 z2 hz2Z]
    have hm1 : y ∈ P1Y ↔ ∃ p ∈ P, p.1 = {y, z1} := by simp [P1Y, hyY]
    have hm2 : y ∈ P2Y ↔ ∃ p ∈ P, p.1 = {y, z2} := by simp [P2Y, hyY]
    simp only [hm1, hm2]
  -- Analyze `R_z := nb (remaining M A) z ∩ Y` for any `z ∈ {z1, z2}` with `|P_z| = 3`:
  have analyze_R (z zo : V) (hzo_ne : z ≠ zo) (hpair : ({z, zo} : B) = {z1, z2})
      (hzZ : z ∈ Z) (hPz3 : (P.filter fun p => z ∈ p.1).card = 3) :
      let Rz := nb (remaining M A) z ∩ Y
      let PzY := Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}
      let PoY := Y.filter fun y => ∃ p ∈ P, p.1 = {y, zo}
      2 ≤ Rz.card ∧ Disjoint Rz PzY ∧ Rz ⊆ PoY ∧ ((used c A z) \ F).card = 1 ∧
      ∀ y ∈ Rz, td M y = 3 ∧ (TF.filter fun T => y ∈ T.1).card = 3 ∧ (used c A y).card = 6 := by
    intro Rz PzY PoY
    obtain ⟨hrz5, _, _, _, hz_out_le1⟩ := hfull3 z hzZ hPz3
    have hz_nx : z ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hzZ).1).1).1
    have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
    have hnot_zzo : ({z, zo} : B) ∉ remaining M A := by rw [hpair]; exact hnot_z1z2
    have hsub_WY : nb (remaining M A) z ⊆ W ∪ Y := fun w hw => by
      have hrem := mem_nb.mp hw
      by_cases hwY : w ∈ Y
      · exact mem_union_right _ hwY
      · refine mem_union_left _ ?_; dsimp [W]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY'
        · have hw_in : w ∈ ({x, z, zo} : B) := by
            have heq : ({x, z, zo} : B) = {x, z1, z2} := by ext a; simp only [mem_insert, mem_singleton]; have := congrArg (a ∈ ·) hpair; simp only [mem_insert, mem_singleton] at this; tauto
            rwa [heq]
          simp only [mem_insert, mem_singleton] at hw_in
          rcases hw_in with rfl | rfl | rfl
          · exact hz_nY (mem_nb.mpr (by rw [pair_comm]; exact hrem))
          · exact mem_pair_ne (mem_sdiff.mp hrem).1 rfl
          · exact hnot_zzo hrem
        · exact hwY hY'
    have hRz_ge2 : 2 ≤ Rz.card := by
      have hsp := card_sdiff_add_card_inter (nb (remaining M A) z) Y
      have hs : nb (remaining M A) z \ Y ⊆ W := fun w hw => (mem_union.mp (hsub_WY (mem_sdiff.mp hw).1)).resolve_right (mem_sdiff.mp hw).2
      have hle3 : (nb (remaining M A) z \ Y).card ≤ 3 := (card_le_card hs).trans (le_of_eq hW3)
      have hnb : (nb (remaining M A) z).card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
      change (nb (remaining M A) z \ Y).card + Rz.card = _ at hsp; omega
    have hdj : Disjoint Rz PzY := disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨_, p, hpP, hp1⟩ := mem_filter.mp hy2
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy1).1)).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, by rw [hp1, pair_comm]⟩)
    have hprop (y : V) (hy : y ∈ Rz) :
        y ∈ PoY ∧ ((used c A z) \ F).card = 1 ∧ td M y = 3 ∧ (TF.filter fun T => y ∈ T.1).card = 3 ∧ (used c A y).card = 6 := by
      have hyY := (mem_inter.mp hy).2; have hzy_rem := mem_nb.mp (mem_inter.mp hy).1
      have hy_nh : y ∉ high M := fun hh => by
        rw [hhi_eq] at hh; simp only [mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl | rfl; exact hxY hyY; exact hz1_nY hyY; exact hz2_nY hyY
      have hy_le8 : pd M y + td M y ≤ 8 := by by_contra! h9; exact hy_nh (mem_filter.mpr ⟨mem_univ _, h9⟩)
      have hy_rd2 : 2 ≤ rd M A y := by
        have hsub : ({x, z} : B) ⊆ nb (remaining M A) y :=
          insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyY),
            singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hzy_rem))⟩
        have h := card_le_card hsub
        rwa [card_pair hz_nx.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h
      have hcov_zy := no_add hA hm hcard (mem_sdiff.mp hzy_rem).1 (mem_sdiff.mp hzy_rem).2
      have hsub_u : (univ : Finset I) \ ((used c A z) \ F) ⊆ used c A y := fun j hj => by
        have hnot : ¬ (j ∈ used c A z ∧ j ∉ F) := by simpa [mem_sdiff] using (mem_sdiff.mp hj).2
        by_cases hjF : j ∈ F
        · exact hcover y hyY j hjF
        · exact (mem_union.mp (hcov_zy.symm ▸ mem_univ j)).resolve_left (fun h => hnot ⟨h, hjF⟩)
      have hy_u6 : 6 ≤ (used c A y).card := by
        have h := card_le_card hsub_u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h; omega
      have hy_uc := used_card hc hA y; have hy_rac := rd_add_ac hA y; have hy_db := d_bound hC y
      have hy_u_eq6 : (used c A y).card = 6 := by omega
      have hz_out1 : ((used c A z) \ F).card = 1 := by
        have h := card_le_card hsub_u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h; omega
      have hy_td_le3 : td M y ≤ 3 := by omega
      have hTF_le_td : (TF.filter fun T => y ∈ T.1).card ≤ td M y := by
        have hsub : (TF.filter fun T => y ∈ T.1).image Subtype.val ⊆ (Triples M).filter (y ∈ ·) := fun t ht => by
          obtain ⟨T, hT, rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
        have h := card_le_card hsub
        rwa [card_image_of_injective _ Subtype.val_injective] at h
      have hpt := hinc_pt y hyY; rw [hF4, hPy_count y hyY] at hpt
      have hy_nPz : y ∉ PzY := fun h => disjoint_left.mp hdj hy h
      have hzz_cases : (z = z1 ∧ zo = z2) ∨ (z = z2 ∧ zo = z1) := by
        have hz_mem : z ∈ ({z1, z2} : B) := hpair ▸ mem_insert_self z {zo}
        have hzo_mem : zo ∈ ({z1, z2} : B) := hpair ▸ mem_insert_of_mem (mem_singleton_self zo)
        rcases mem_insert.mp hz_mem with rfl | h1'
        · exact Or.inl ⟨rfl, mem_singleton.mp ((mem_insert.mp hzo_mem).resolve_left hzo_ne.symm)⟩
        · have hz_eq : z = z2 := mem_singleton.mp h1'
          exact Or.inr ⟨hz_eq, (mem_insert.mp hzo_mem).resolve_right (fun h => hzo_ne (hz_eq.trans (mem_singleton.mp h).symm))⟩
      have hy_inPo_and_Py1 : y ∈ PoY ∧ (P.filter fun p => y ∈ p.1).card = 1 := by
        rcases hzz_cases with ⟨hz_eq, hzo_eq⟩ | ⟨hz_eq, hzo_eq⟩
        · have hn1 : y ∉ P1Y := by intro h; exact hy_nPz (by dsimp only [PzY]; rwa [hz_eq])
          rw [if_neg hn1] at hpt
          have hp2 : y ∈ P2Y := by by_contra h; rw [if_neg h] at hpt; omega
          refine ⟨by dsimp only [PoY]; rwa [hzo_eq], ?_⟩
          rw [hPy_count y hyY, if_neg hn1, if_pos hp2]
        · have hn2 : y ∉ P2Y := by intro h; exact hy_nPz (by dsimp only [PzY]; rwa [hz_eq])
          rw [if_neg hn2] at hpt
          have hp1 : y ∈ P1Y := by by_contra h; rw [if_neg h] at hpt; omega
          refine ⟨by dsimp only [PoY]; rwa [hzo_eq], ?_⟩
          rw [hPy_count y hyY, if_pos hp1, if_neg hn2]
      obtain ⟨hy_inPo, hPy1⟩ := hy_inPo_and_Py1
      have hpt' := hinc_pt y hyY; rw [hF4, hPy1] at hpt'
      exact ⟨hy_inPo, hz_out1, by omega, by omega, hy_u_eq6⟩
    obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < Rz.card)
    exact ⟨hRz_ge2, hdj, fun y hy => (hprop y hy).1, (hprop y0 hy0).2.1, fun y hy => (hprop y hy).2.2⟩
  obtain ⟨hR1_ge2, hR1_dj, hR1_sub, hz1_out1, hR1_prop⟩ := analyze_R z1 z2 hz12 rfl hz1Z hPz1_3
  let R1 := nb (remaining M A) z1 ∩ Y
  change 2 ≤ R1.card at hR1_ge2; change Disjoint R1 P1Y at hR1_dj; change R1 ⊆ P2Y at hR1_sub
  -- Split on |P2Y| = 2 (Case A) vs |P2Y| = 3 (Case B)!
  by_cases hP2Y_2 : P2Y.card = 2
  · -- Case A: P2Y = R1, disjoint from P1Y, |P1Y ∪ P2Y| = 5!
    have hP2Y_eq_R1 : R1 = P2Y := eq_of_subset_of_card_le hR1_sub (by omega)
    have hdj12 : Disjoint P1Y P2Y := (hP2Y_eq_R1 ▸ hR1_dj).symm
    have hU5 : (P1Y ∪ P2Y).card = 5 := by rw [card_union_of_disjoint hdj12, hP1Y_3, hP2Y_2]
    have hU_sub : P1Y ∪ P2Y ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    obtain ⟨y5, hy5_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hU_sub, hY6, hU5] : (Y \ (P1Y ∪ P2Y)).card = 1)
    have hy5_m : y5 ∈ Y \ (P1Y ∪ P2Y) := hy5_eq.symm ▸ mem_singleton_self y5
    have hy5Y : y5 ∈ Y := (mem_sdiff.mp hy5_m).1
    have hy5_n1 : y5 ∉ P1Y := fun h => (mem_sdiff.mp hy5_m).2 (mem_union_left _ h)
    have hy5_n2 : y5 ∉ P2Y := fun h => (mem_sdiff.mp hy5_m).2 (mem_union_right _ h)
    have hTF_in4 : (TF.filter fun T => y5 ∈ T.1).card = 4 := by
      have hge := hinc_pt y5 hy5Y; rw [hF4, hPy_count y5 hy5Y, if_neg hy5_n1, if_neg hy5_n2] at hge
      have hinj : Set.InjOn c ((TF.filter fun T => y5 ∈ T.1 : Finset _) : Set _) := fun T1 h1 T2 h2 heq => by
        by_contra hne; exact hc T1 T2 hne ⟨y5, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
      have hle : (TF.filter fun T => y5 ∈ T.1).card ≤ 4 := by
        have h := card_le_card (show (TF.filter fun T => y5 ∈ T.1).image c ⊆ F from fun i hi => by
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_filter.mp hT).1).2)
        rwa [card_image_of_injOn hinj, hF4] at h
      omega
    have hY5_eq : Y.erase y5 = P1Y ∪ P2Y := (eq_of_subset_of_card_le
      (fun y hy => mem_erase.mpr ⟨fun (h : y = y5) => (mem_sdiff.mp hy5_m).2 (h ▸ hy), hU_sub hy⟩)
      (by rw [card_erase_of_mem hy5Y, hY6, hU5])).symm
    have hdeg3 : ∀ y ∈ Y.erase y5, 3 ≤ (TF.filter fun T => y ∈ T.1).card := fun y hy => by
      have hyY := (mem_erase.mp hy).2
      have hge := hinc_pt y hyY; rw [hF4, hPy_count y hyY] at hge
      rw [hY5_eq] at hy
      rcases mem_union.mp hy with h1 | h2
      · rw [if_pos h1, if_neg (fun h => disjoint_left.mp hdj12 h1 h)] at hge; omega
      · rw [if_neg (fun h => disjoint_left.mp hdj12 h h2), if_pos h2] at hge; omega
    exact deg5_3high_caseA hC hc hpaired hY6 hF4 hy5Y hTF_in4 hdeg3
  · -- Case B: |P2Y| = 3!
    have hPz2_3 : (P.filter fun p => z2 ∈ p.1).card = 3 := by have := hPz_le3 z2 hz2Z; omega
    have hP2Y_3 : P2Y.card = 3 := by omega
    obtain ⟨hR2_ge2, hR2_dj, hR2_sub, hz2_out1, hR2_prop⟩ := analyze_R z2 z1 hz12.symm (pair_comm z2 z1) hz2Z hPz2_3
    let R2 := nb (remaining M A) z2 ∩ Y
    change 2 ≤ R2.card at hR2_ge2; change Disjoint R2 P2Y at hR2_dj; change R2 ⊆ P1Y at hR2_sub
    let P_union := P1Y ∪ P2Y
    let S4 := R1 ∪ R2
    have hPu_sub : P_union ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have hPu_ge5 : 5 ≤ P_union.card := by
      have hsub : P1Y ∪ R1 ⊆ P_union := union_subset subset_union_left (hR1_sub.trans subset_union_right)
      have h := card_le_card hsub; rw [card_union_of_disjoint hR1_dj.symm, hP1Y_3] at h; omega
    have hS4_sub : S4 ⊆ P_union := union_subset (hR1_sub.trans subset_union_right) (hR2_sub.trans subset_union_left)
    have hS4_ge4 : 4 ≤ S4.card := by
      have hdj : Disjoint R1 R2 := hR2_dj.mono_right hR1_sub |>.symm
      rw [card_union_of_disjoint hdj]; omega
    -- Show (used c A z1) \ F = (used c A z2) \ F = {c0} (with c0 ∈ used c A x)!
    obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hz1_out1
    have hc0_z1 : c0 ∈ (used c A z1) \ F := hc0_eq.symm ▸ mem_singleton_self c0
    have hc0_ux : c0 ∈ used c A x := by by_contra h; exact (mem_sdiff.mp hc0_z1).2 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hz2_out_eq : (used c A z2) \ F = {c0} := by
      obtain ⟨y0, hy0_R2⟩ := card_pos.mp (by omega : 0 < R2.card)
      have hy0_P1 := hR2_sub hy0_R2; have hy0_Y := (mem_inter.mp hy0_R2).2
      have hy0_u6 := (hR2_prop y0 hy0_R2).2.2
      obtain ⟨p0, hp0P, hp0_eq⟩ := (mem_filter.mp hy0_P1).2
      have hp0_pair : (({y0, z1} : B), p0.2) ∈ A := by
        have hp0A := (mem_filter.mp hp0P).1; rcases p0 with ⟨e, i⟩; dsimp at hp0_eq ⊢; rwa [← hp0_eq]
      have hrec1 := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy0_Y) hp0_pair (mem_sdiff.mp (mem_filter.mp hp0P).2.1).2
      have hcov2 := no_add hA hm hcard (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy0_R2).1)).1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy0_R2).1)).2
      obtain ⟨j0, hj0_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hy0_u6] : ((univ : Finset I) \ used c A y0).card = 1)
      have hj0_ny0 : j0 ∉ used c A y0 := (mem_sdiff.mp (hj0_eq.symm ▸ mem_singleton_self j0)).2
      have hj0_nF : j0 ∉ F := fun h => hj0_ny0 (hcover y0 hy0_Y j0 h)
      have hj0_z1 : j0 ∈ (used c A z1) \ F := mem_sdiff.mpr ⟨(mem_union.mp (hrec1.symm ▸ mem_univ j0)).resolve_left hj0_ny0, hj0_nF⟩
      have hj0_z2 : j0 ∈ (used c A z2) \ F := mem_sdiff.mpr ⟨(mem_union.mp (hcov2.symm ▸ mem_univ j0)).resolve_right hj0_ny0, hj0_nF⟩
      have hj0_c0 : j0 = c0 := mem_singleton.mp (hc0_eq ▸ hj0_z1)
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hj0_c0 ▸ hj0_z2)) (by rw [card_singleton, hz2_out1])).symm
    -- Pick the 2 distinct colors c1, c2 ∈ (used c A x).erase c0!
    obtain ⟨c1, c2, hc12, hux_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hc0_ux, hux3] : ((used c A x).erase c0).card = 2)
    have hc_props (j : I) (hj : j ∈ (used c A x).erase c0) :
        j ∈ used c A x ∧ j ∉ F ∧ j ∉ used c A z1 ∧ j ∉ used c A z2 ∧
        (∀ y ∈ P_union, j ∈ used c A y) ∧ (∀ y ∈ S4, ∀ T : ↑(Triples M), y ∈ T.1 → c T ≠ j) := by
      have hj_nc0 := (mem_erase.mp hj).1; have hj_ux := (mem_erase.mp hj).2
      have hj_nF : j ∉ F := fun h => (mem_sdiff.mp h).2 hj_ux
      have hj_nz1 : j ∉ used c A z1 := fun h => hj_nc0 (mem_singleton.mp (hc0_eq ▸ mem_sdiff.mpr ⟨h, hj_nF⟩))
      have hj_nz2 : j ∉ used c A z2 := fun h => hj_nc0 (mem_singleton.mp (hz2_out_eq ▸ mem_sdiff.mpr ⟨h, hj_nF⟩))
      refine ⟨hj_ux, hj_nF, hj_nz1, hj_nz2, fun y hy => ?_, fun y hy T hyT hTj => ?_⟩
      · rcases mem_union.mp hy with hy1 | hy2
        · obtain ⟨hyY, p, hpP, hp1⟩ := mem_filter.mp hy1
          have hp_pair : (({y, z1} : B), p.2) ∈ A := by
            have hpA := (mem_filter.mp hpP).1; rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp (mem_filter.mp hpP).2.1).2
          exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_right hj_nz1
        · obtain ⟨hyY, p, hpP, hp1⟩ := mem_filter.mp hy2
          have hp_pair : (({y, z2} : B), p.2) ∈ A := by
            have hpA := (mem_filter.mp hpP).1; rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp (mem_filter.mp hpP).2.1).2
          exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_right hj_nz2
      · have htd_eq : (TF.filter fun T' => y ∈ T'.1).card = td M y := by
          rcases mem_union.mp hy with h1 | h2
          · have := hR1_prop y h1; omega
          · have := hR2_prop y h2; omega
        have hsub : (TF.filter fun T' => y ∈ T'.1).image Subtype.val ⊆ (Triples M).filter (y ∈ ·) := fun t ht => by
          obtain ⟨T', hT', rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T'.2, (mem_filter.mp hT').2⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ Subtype.val_injective]; exact le_of_eq htd_eq.symm)
        obtain ⟨T', hT', hval⟩ := mem_image.mp (heq.symm ▸ mem_filter.mpr ⟨T.2, hyT⟩)
        have hTeq : T' = T := Subtype.ext hval
        exact hj_nF (hTj ▸ hTeq ▸ (mem_filter.mp (mem_filter.mp hT').1).2)
    have hp1 := hc_props c1 (hux_er.symm ▸ by simp)
    have hp2 := hc_props c2 (hux_er.symm ▸ by simp)
    obtain ⟨hE1_ge2, hE1_sub⟩ := color_covers_two_pairs_in_Y hC hc hA rfl rfl hW3 hPu_sub hPu_ge5 hS4_sub hS4_ge4 hp1.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2
    obtain ⟨hE2_ge2, hE2_sub⟩ := color_covers_two_pairs_in_Y hC hc hA rfl rfl hW3 hPu_sub hPu_ge5 hS4_sub hS4_ge4 hp2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2.1 hp2.2.2.2.2.2
    let E1 := ((A.filter fun p => p.2 = c1 ∧ p.1 ⊆ Y).image Prod.fst) ∪
              (((Triples M).attach.filter fun T => c T = c1).biUnion fun T => (T.1 ∩ Y).powersetCard 2)
    let E2 := ((A.filter fun p => p.2 = c2 ∧ p.1 ⊆ Y).image Prod.fst) ∪
              (((Triples M).attach.filter fun T => c T = c2).biUnion fun T => (T.1 ∩ Y).powersetCard 2)
    let ETF := TF.biUnion fun T => (T.1 ∩ Y).powersetCard 2
    change 2 ≤ E1.card at hE1_ge2; change E1 ⊆ Y.powersetCard 2 at hE1_sub
    change 2 ≤ E2.card at hE2_ge2; change E2 ⊆ Y.powersetCard 2 at hE2_sub
    -- Prove E1, E2, ETF are pairwise disjoint subsets of Y.powersetCard 2!
    have hdj_pair_tr (e : B) (heP : e ∈ Pairs M) (T : ↑(Triples M)) (heT : e ∈ (T.1 ∩ Y).powersetCard 2) : False := by
      have h2 := mem_powersetCard.mp heT
      have hne : e ≠ T.1 := fun h => by have c1' := pair2 heP; have c2' := h3_triples hC T.1 T.2; rw [h] at c1'; omega
      have hsub : e ⊆ e ∩ T.1 := subset_inter Subset.rfl (h2.1.trans inter_subset_left)
      have hc' := (card_le_card hsub).trans (Core.linear hC e (Core.subset hC (mem_filter.mp heP).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
      omega
    have hdj_tr_tr (T1 T2 : ↑(Triples M)) (hne : T1 ≠ T2) (e : B)
        (h1 : e ∈ (T1.1 ∩ Y).powersetCard 2) (h2 : e ∈ (T2.1 ∩ Y).powersetCard 2) : False := by
      have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter ((mem_powersetCard.mp h1).1.trans inter_subset_left) ((mem_powersetCard.mp h2).1.trans inter_subset_left)
      have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => hne (Subtype.ext h)))
      have := (mem_powersetCard.mp h1).2; omega
    have hdj_12 : Disjoint E1 E2 := disjoint_left.mpr fun e h1 h2 => by
      rcases mem_union.mp h1 with h1a | h1t <;> rcases mem_union.mp h2 with h2a | h2t
      · obtain ⟨p1, hp1', rfl⟩ := mem_image.mp h1a; obtain ⟨p2, hp2', heq⟩ := mem_image.mp h2a
        have hne : p1 ≠ p2 := fun h => hc12 ((mem_filter.mp hp1').2.1.symm.trans (h ▸ (mem_filter.mp hp2').2.1))
        exact (hA.2 p1 (mem_filter.mp hp1').1 p2 (mem_filter.mp hp2').1 hne).1 heq.symm
      · obtain ⟨p1, hp1', rfl⟩ := mem_image.mp h1a; obtain ⟨T2, _, hT2⟩ := mem_biUnion.mp h2t
        exact hdj_pair_tr p1.1 (hA.1 p1 (mem_filter.mp hp1').1).1 T2 hT2
      · obtain ⟨T1, _, hT1⟩ := mem_biUnion.mp h1t; obtain ⟨p2, hp2', rfl⟩ := mem_image.mp h2a
        exact hdj_pair_tr p2.1 (hA.1 p2 (mem_filter.mp hp2').1).1 T1 hT1
      · obtain ⟨T1, hT1m, hT1⟩ := mem_biUnion.mp h1t; obtain ⟨T2, hT2m, hT2⟩ := mem_biUnion.mp h2t
        exact hdj_tr_tr T1 T2 (fun h => hc12 ((mem_filter.mp hT1m).2.symm.trans (h ▸ (mem_filter.mp hT2m).2))) e hT1 hT2
    have hdj_ETF (j : I) (hj_nF : j ∉ F) :
        Disjoint ETF (((A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).image Prod.fst) ∪
          (((Triples M).attach.filter fun T => c T = j).biUnion fun T => (T.1 ∩ Y).powersetCard 2)) :=
      disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨T1, hT1m, hT1⟩ := mem_biUnion.mp h1
        rcases mem_union.mp h2 with h2a | h2t
        · obtain ⟨p2, hp2', rfl⟩ := mem_image.mp h2a
          exact hdj_pair_tr p2.1 (hA.1 p2 (mem_filter.mp hp2').1).1 T1 hT1
        · obtain ⟨T2, hT2m, hT2⟩ := mem_biUnion.mp h2t
          exact hdj_tr_tr T1 T2 (fun h => hj_nF ((mem_filter.mp hT2m).2 ▸ h ▸ (mem_filter.mp hT1m).2)) e hT1 hT2
    have hETF_sub : ETF ⊆ Y.powersetCard 2 := biUnion_subset.mpr fun _ _ e he =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩
    have hETF_le11 : ETF.card ≤ 11 := by
      have hu := union_subset hETF_sub (union_subset hE1_sub hE2_sub)
      have hc' := card_le_card hu
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdj_ETF c1 hp1.2.1, hdj_ETF c2 hp2.2.1⟩),
          card_union_of_disjoint hdj_12, card_powersetCard, hY6, h62] at hc'
      omega
    -- Now 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + ETF.card ≤ 24 + 11 = 35, contradicting 18 ≤ ∑ TF!
    have hdj_TF : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ Y).powersetCard 2 := fun T1 _ T2 _ hne =>
      disjoint_left.mpr fun e h1 h2 => hdj_tr_tr T1 T2 hne e h1 h2
    have hcov_le11 : ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card ≤ 11 := by rw [← card_biUnion hdj_TF]; exact hETF_le11
    have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ Y).card ≤ 3 + ((T.1 ∩ Y).powersetCard 2).card := by
      rw [card_powersetCard]
      have hle3 : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
      interval_cases (T.1 ∩ Y).card <;> decide
    have hsum : 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
      rw [mul_sum]
      calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ Y).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
        _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    omega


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


/- ### Subcase 3: `|Triples M| = 13`, `|high M| = 5` (`h1 = 1, ER = 0, tH = 0`) -/

set_option maxHeartbeats 1600000 in
private lemma cert_13_hi5 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi5 : (high M).card = 5)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2) :
    MatchCertificate M := by
  obtain ⟨A, hA, hm, hcard⟩ := best c
  let H := high M
  let H1 := H.filter fun v => td M v = 1
  let R := (univ : B) \ H
  let ER := (Pairs M).filter fun e => e ⊆ R
  let tH := ∑ t ∈ Triples M, (t ∩ H).card.choose 2
  obtain ⟨hH1_pos, hsum_H, hmast⟩ := t1314_master_bound hC h8 hex8
  change 1 ≤ H1.card at hH1_pos
  change ∑ v ∈ H, td M v = 2 * H.card - H1.card at hsum_H
  change 3 * (Triples M).card + ER.card + tH ≤ (12 - H.card).choose 2 + 4 * H.card - 2 * H1.card at hmast
  have hH5 : H.card = 5 := hhi5
  rw [h13, hH5] at hmast
  have h72 : (12 - 5 : ℕ).choose 2 = 21 := by decide
  rw [h72] at hmast
  have hH1_1 : H1.card = 1 := by omega
  have hER0 : ER.card = 0 := by omega
  have htH0 : tH = 0 := by omega
  have hR7 : R.card = 7 := by dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hhi5]
  obtain ⟨v8, hv8_eq⟩ := card_eq_one.mp hH1_1
  have hv8_mem : v8 ∈ H1 := hv8_eq.symm ▸ mem_singleton_self v8
  change v8 ∈ H.filter fun v => td M v = 1 at hv8_mem
  have hv8H : v8 ∈ H := (mem_filter.mp hv8_mem).1
  have hv8_td1 : td M v8 = 1 := (mem_filter.mp hv8_mem).2
  have hv8_pd8 : pd M v8 = 8 := by rcases high_td_pd hC h8 hv8H with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  have hH2 : ∀ u ∈ H.erase v8, td M u = 2 ∧ pd M u = 7 := fun u hu => by
    rcases high_td_pd hC h8 (mem_erase.mp hu).2 with ⟨h1, _⟩ | ⟨h2, h7⟩
    · have : u ∈ H1 := mem_filter.mpr ⟨(mem_erase.mp hu).2, h1⟩
      rw [hv8_eq, mem_singleton] at this; exact absurd this (mem_erase.mp hu).1
    · exact ⟨h2, h7⟩
  have hR_pd5 : ∀ u ∈ R, pd M u ≤ 5 := fun u hu => by
    have hsub : nb (Pairs M) u ⊆ H := fun w hw => by
      by_contra hwR
      have he : ({u, w} : B) ∈ ER := mem_filter.mpr ⟨mem_nb.mp hw, insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hwR⟩)⟩⟩
      have := card_pos.mpr ⟨_, he⟩; omega
    change PairDegree (Pairs M) u ≤ 5
    rw [← nb_card (E := Pairs M) (fun _ he => pair2 he) u]; exact (card_le_card hsub).trans (le_of_eq hH5)
  have hno_tH : ∀ t ∈ Triples M, (t ∩ H).card ≤ 1 := fun t ht => by
    have hle := (single_le_sum (f := fun t => (t ∩ H).card.choose 2) (fun _ _ => Nat.zero_le _) ht).trans (le_of_eq htH0)
    have h3 : (t ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC t ht))
    by_contra! hgt1
    have h1 : 1 ≤ (t ∩ H).card.choose 2 := by interval_cases (t ∩ H).card <;> decide
    omega
  -- Part 1: ∀ x, rd M A x ≤ 5
  have hrd5 : ∀ x : V, rd M A x ≤ 5 := by
    intro x; by_contra! hgt5
    have hrx6 : rd M A x = 6 := by have := degree_six_bound hC h8 hc hpaired hA hm hcard x; omega
    obtain ⟨hxH, hFx4, hP_prop, hinc⟩ := deg6_incidence_split hC h8 hc hpaired hA hm hcard hrx6
    let Y := nb (remaining M A) x; let YR := Y ∩ R; let YH := Y ∩ H
    let ZH := (H.erase x) \ YH; let Fx := (univ : Finset I) \ used c A x
    let TF := (Triples M).attach.filter fun T => c T ∈ Fx
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    change 24 ≤ (∑ T ∈ TF, (T.1 ∩ YR).card) + (∑ T ∈ TF, (T.1 ∩ YH).card) +
        (∑ z ∈ ZH, (P.filter fun p => z ∈ p.1).card) +
        (∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card) at hinc
    have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
    have hY_sp : YR.card + YH.card = 6 := by
      have hd : Disjoint YR YH := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hu : YR ∪ YH = Y := by ext w; simp only [YR, YH, R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hu, hY6]
    have hYH_sub : YH ⊆ H.erase x := fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, (mem_inter.mp hw).2⟩
    have hZH_c : ZH.card + YH.card = 4 := by
      have := card_sdiff_add_card_eq_card hYH_sub; rw [card_erase_of_mem hxH, hhi5] at this; exact this
    obtain ⟨hCov_sub, hCov_dj, hCov_c, _⟩ := cov_R_of_x hC (A := A) x hxH
    change (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R).card +
        ∑ t ∈ (Triples M).filter (x ∈ ·), ((t ∩ H).card - 1) = 2 * td M x at hCov_c
    have hsx0 : ∑ t ∈ (Triples M).filter (x ∈ ·), ((t ∩ H).card - 1) = 0 :=
      sum_eq_zero fun t ht => by have := hno_tH t (mem_filter.mp ht).1; omega
    have hYR_le : YR.card + 2 * td M x ≤ 7 := by
      have hu := card_le_card (union_subset (inter_subset_right : YR ⊆ R) hCov_sub)
      rw [card_union_of_disjoint (hCov_dj.symm.mono inter_subset_left Subset.rfl), hR7] at hu
      change YR.card + (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R).card ≤ 7 at hu; omega
    -- No z ∈ R \ YR can have P edges (since pd M z ≤ 5, while rd z ≥ 5 ∧ ac z ≥ 1 ⇒ pd z ≥ 6!)
    have hPR0 : ∑ z ∈ R \ YR, (P.filter fun p => z ∈ p.1).card = 0 :=
      sum_eq_zero fun z hz => by
        by_contra hne
        obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
        obtain ⟨_, y, hyY, z', _, hp1, hrz'⟩ := hP_prop p hpP
        have hzz' : z = z' := by
          have : z ∈ ({y, z'} : B) := hp1 ▸ hzp
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left fun he => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨he ▸ hyY, (mem_sdiff.mp hz).1⟩)
        subst hzz'
        have hac1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp hpP).1, hzp⟩⟩
        have := hR_pd5 z (mem_sdiff.mp hz).1; have := rd_add_ac hA z; omega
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
    have hfree_c : ((R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R)).card = 7 - YR.card - 2 * td M x := by
      have hsub1 : (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R) ⊆ R \ YR := fun w hw =>
        mem_sdiff.mpr ⟨hCov_sub hw, fun h => disjoint_left.mp hCov_dj hw (mem_inter.mp h).1⟩
      rw [card_sdiff_of_subset hsub1, card_sdiff_of_subset (inter_subset_right : YR ⊆ R), hR7]
      change 7 - YR.card - (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R).card = 7 - YR.card - 2 * td M x; omega
    have hfree_xhit : (∑ z ∈ (R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R),
        if ∃ i, (({x, z} : B), i) ∈ A then 1 else 0) ≤ 7 - YR.card - 2 * td M x := by
      calc _ ≤ ∑ _z ∈ (R \ YR) \ (((Triples M).filter (x ∈ ·)).biUnion fun t => t ∩ R), 1 :=
                sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = _ := by rw [sum_const, smul_eq_mul, mul_one, hfree_c]
    have hrac := rd_add_ac hA x
    by_cases hxv : x = v8
    · subst hxv
      have hYH_td : ∑ y ∈ YH, td M y = 2 * YH.card := by
        calc _ = ∑ _y ∈ YH, 2 := sum_congr rfl fun y hy => (hH2 y (hYH_sub hy)).1
          _ = 2 * YH.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hZH_td : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card := by
        calc _ = ∑ _z ∈ ZH, 2 := sum_congr rfl fun z hz => by have := (hH2 z (mem_sdiff.mp hz).1).1; omega
          _ = 2 * ZH.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hYR_cases : YR.card = 2 ∨ YR.card = 3 ∨ YR.card = 4 ∨ YR.card = 5 := by omega
      rcases hYR_cases with h2 | h3 | h4 | h5
      · rw [h2] at hTF4; omega
      · rw [h3] at hTF4; omega
      · rw [h4] at hTF2; norm_num [Nat.choose] at hTF2; omega
      · rw [h5] at hTF2; norm_num [Nat.choose] at hTF2; omega
    · obtain ⟨htx2, hpx7⟩ := hH2 x (mem_erase.mpr ⟨hxv, hxH⟩)
      have hv8_er : v8 ∈ H.erase x := mem_erase.mpr ⟨Ne.symm hxv, hv8H⟩
      have hYR_cases : YR.card = 2 ∨ YR.card = 3 := by omega
      by_cases hv8Y : v8 ∈ YH
      · have hYH_td : ∑ y ∈ YH, td M y = 2 * YH.card - 1 := by
          rw [← add_sum_erase YH (fun y => td M y) hv8Y, hv8_td1]
          have hrest : ∑ y ∈ YH.erase v8, td M y = 2 * (YH.card - 1) := by
            calc _ = ∑ _y ∈ YH.erase v8, 2 := sum_congr rfl fun y hy => (hH2 y (mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_inter.mp (mem_erase.mp hy).2).2⟩)).1
              _ = 2 * (YH.erase v8).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = 2 * (YH.card - 1) := by rw [card_erase_of_mem hv8Y]
          have := card_pos.mpr ⟨v8, hv8Y⟩; omega
        have hZH_td : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card := by
          calc _ = ∑ _z ∈ ZH, 2 := sum_congr rfl fun z hz => by
                    have hzv : z ≠ v8 := fun h => (mem_sdiff.mp hz).2 (h ▸ hv8Y)
                    have := (hH2 z (mem_erase.mpr ⟨hzv, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)).1; omega
            _ = 2 * ZH.card := by rw [sum_const, smul_eq_mul, mul_comm]
        rcases hYR_cases with h2 | h3 <;> [rw [h2] at hTF4; rw [h3] at hTF4] <;> omega
      · have hv8Z : v8 ∈ ZH := mem_sdiff.mpr ⟨hv8_er, hv8Y⟩
        have hYH_td : ∑ y ∈ YH, td M y = 2 * YH.card := by
          calc _ = ∑ _y ∈ YH, 2 := sum_congr rfl fun y hy => (hH2 y (mem_erase.mpr ⟨fun h => hv8Y (h ▸ hy), (mem_inter.mp hy).2⟩)).1
            _ = 2 * YH.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hZH_td : ∑ z ∈ ZH, (4 - td M z) = 2 * ZH.card + 1 := by
          rw [← add_sum_erase ZH (fun z => 4 - td M z) hv8Z, hv8_td1]
          have hrest : ∑ z ∈ ZH.erase v8, (4 - td M z) = 2 * (ZH.card - 1) := by
            calc _ = ∑ _z ∈ ZH.erase v8, 2 := sum_congr rfl fun z hz => by
                      have := (hH2 z (mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hz).2).1).2⟩)).1; omega
              _ = 2 * (ZH.erase v8).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = 2 * (ZH.card - 1) := by rw [card_erase_of_mem hv8Z]
          have := card_pos.mpr ⟨v8, hv8Z⟩; omega
        rcases hYR_cases with h2 | h3 <;> [rw [h2] at hTF4; rw [h3] at hTF4] <;> omega
  -- Part 2: ForestOn
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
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
    by_cases hWhigh : W ⊆ H
    · -- Helper: no absorbed edge ({a, w}, i) with {b, a} ∈ rem, i ∉ used b, w ∈ R!
      have hno_R_mate (a b w : V) (i : I) (haH : a ∈ H) (hbH : b ∈ H) (hra : rd M A a = 5) (hrb : rd M A b = 5)
          (hrem_ba : ({b, a} : B) ∈ remaining M A) (hp : (({a, w} : B), i) ∈ A) (hinb : i ∉ used c A b)
          (hwR : w ∈ R) : False := by
        have hrw4 : 4 ≤ rd M A w := by have := swap_rd_le7 h8 hA hm hrem_ba hp hinb; omega
        have hacw1 : 1 ≤ ac A w := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp, by simp⟩⟩
        have hpw5 : pd M w = 5 := by have := hR_pd5 w hwR; have := rd_add_ac hA w; omega
        have hacw_eq1 : ac A w = 1 := by have := rd_add_ac hA w; omega
        have hrw_eq4 : rd M A w = 4 := by have := rd_add_ac hA w; omega
        have hnb_eq_H : nb (Pairs M) w = H := eq_of_subset_of_card_le
          (fun u hu => by
            by_contra huR
            have he : ({w, u} : B) ∈ ER := mem_filter.mpr ⟨mem_nb.mp hu, insert_subset_iff.mpr ⟨hwR, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, huR⟩)⟩⟩
            have := card_pos.mpr ⟨_, he⟩; omega)
          (by rw [nb_card (E := Pairs M) (fun _ he => pair2 he) w, show PairDegree (Pairs M) w = 5 from hpw5, hH5])
        have hbwP : ({b, w} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp (hnb_eq_H.symm ▸ hbH)
        have hba_ne : b ≠ a := mem_pair_ne (mem_sdiff.mp hrem_ba).1
        have hrem_bw : ({b, w} : B) ∈ remaining M A := by
          refine mem_sdiff.mpr ⟨hbwP, fun himg => ?_⟩
          obtain ⟨q, hqA, hq1⟩ := mem_image.mp himg
          have hq_ai : q ∈ ai A w := mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩
          have hp_ai : (({a, w} : B), i) ∈ ai A w := mem_filter.mpr ⟨hp, by simp⟩
          have hqeq : q = (({a, w} : B), i) := card_le_one.mp (by change ac A w ≤ 1; omega) q hq_ai _ hp_ai
          have hpair_eq : ({b, w} : B) = {a, w} := hq1.symm.trans (congrArg Prod.fst hqeq)
          have hb_mem : b ∈ ({a, w} : B) := by rw [← hpair_eq]; simp
          simp only [mem_insert, mem_singleton] at hb_mem
          exact hb_mem.elim hba_ne (fun h => (mem_sdiff.mp hwR).2 (h ▸ hbH))
        have hrec := recolor_no_common_free7 h8 hA hm hrem_ba hp hinb
        have hcov_bw := no_add hA hm hcard (mem_sdiff.mp hrem_bw).1 (mem_sdiff.mp hrem_bw).2
        have hcov_ba := no_add hA hm hcard (mem_sdiff.mp hrem_ba).1 (mem_sdiff.mp hrem_ba).2
        have hFa : 3 ≤ ((univ : Finset I) \ used c A a).card := by
          have := load_bound_nine hC h8 hc hA a; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hFb : 3 ≤ ((univ : Finset I) \ used c A b).card := by
          have := load_bound_nine hC h8 hc hA b; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hdj : Disjoint ((univ : Finset I) \ used c A a) ((univ : Finset I) \ used c A b) :=
          disjoint_left.mpr fun k h1 h2 => (mem_union.mp (hcov_ba.symm ▸ mem_univ k)).elim (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).2
        have hsub_w : ((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ⊆ used c A w :=
          union_subset
            (fun k hk => (mem_union.mp (hrec.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2)
            (fun k hk => (mem_union.mp (hcov_bw.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2)
        have h6w : 6 ≤ (used c A w).card := by
          have := card_le_card hsub_w; rw [card_union_of_disjoint hdj] at this; omega
        have hle4 : (used c A w).card ≤ 4 := by
          have h8w : pd M w + td M w ≤ 8 := by by_contra! h9; exact (mem_sdiff.mp hwR).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          rw [used_card hc hA w]; omega
        omega
      -- Helper: if {a, b} ∈ rem, {a, d} ∈ rem, {b, d} ∉ rem, and a, b, d ∈ W, then ({b, d}, j) ∈ A ⇒ j ∈ used a!
      have hdiag_in_used (a b d : V) (j : I) (hra : rd M A a = 5) (hrb : rd M A b = 5) (hrd : rd M A d = 5)
          (hrem_ab : ({a, b} : B) ∈ remaining M A) (hrem_ad : ({a, d} : B) ∈ remaining M A)
          (hbd : (({b, d} : B), j) ∈ A) : j ∈ used c A a := by
        by_contra hjna
        have hrec := recolor_no_common_free7 h8 hA hm hrem_ab hbd hjna
        have hF (u : V) (hru : rd M A u = 5) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
          have := load_bound_nine hC h8 hc hA u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hd_cov (x y : V) (hcov : used c A x ∪ used c A y = univ) :
            Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) :=
          disjoint_left.mpr fun i h1' h2' => (mem_union.mp (hcov.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
        have hcov1 := no_add hA hm hcard (mem_sdiff.mp hrem_ab).1 (mem_sdiff.mp hrem_ab).2
        have hcov2 := no_add hA hm hcard (mem_sdiff.mp hrem_ad).1 (mem_sdiff.mp hrem_ad).2
        have hge9 : 9 ≤ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d)).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_cov a d hcov2, hd_cov b d hrec⟩),
              card_union_of_disjoint (hd_cov a b hcov1)]
          have := hF a hra; have := hF b hrb; have := hF d hrd; omega
        have hle7 := card_le_univ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d))
        rw [Fintype.card_fin] at hle7; omega
      -- Helper: any non-adjacent pair {u, w} in H with u ≠ v8 lies in A!
      have hpair_H_in_A (u w : V) (huH : u ∈ H) (hwH : w ∈ H) (huw : u ≠ w) (huv8 : u ≠ v8)
          (hnr : ({u, w} : B) ∉ remaining M A) : ∃ j, (({u, w} : B), j) ∈ A := by
        obtain ⟨ht2, hp7⟩ := hH2 u (mem_erase.mpr ⟨huv8, huH⟩)
        have hP : ({u, w} : B) ∈ Pairs M := by
          by_contra hnp
          obtain ⟨t, ht, hut, hwt⟩ := t1314_exact_cover hC (by omega : 2 * td M u + pd M u = 11) huw.symm hnp
          have hsub : ({u, w} : B) ⊆ t ∩ H := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact mem_inter.mpr ⟨hut, huH⟩; exact mem_inter.mpr ⟨hwt, hwH⟩]
          have hc' := (card_le_card hsub).trans (hno_tH t ht); rw [card_pair huw] at hc'; omega
        have himg : ({u, w} : B) ∈ A.image Prod.fst := by by_contra hni; exact hnr (mem_sdiff.mpr ⟨hP, hni⟩)
        obtain ⟨⟨e, j⟩, hjA, he_eq⟩ := mem_image.mp himg; dsimp at he_eq; exact ⟨j, he_eq ▸ hjA⟩
      have hW_cases : W.card = 3 ∨ W.card = 4 ∨ W.card = 5 := by have := card_le_card hWhigh; omega
      rcases hW_cases with hW3 | hW4 | hW5
      · exact no_triangle_high hC h8 hc hA hm hcard hW hWhigh
          (fun v hv => (hdeg2 v hv).trans (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)) hW3
      · -- |W| = 4: 4-cycle a - b - d - e - a inside H, unique k0 ∈ H \ W!
        obtain ⟨k0, hk0_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hWhigh, hhi5, hW4] : (H \ W).card = 1)
        have hk0H : k0 ∈ H := (mem_sdiff.mp (hk0_eq ▸ mem_singleton_self k0)).1
        have hk0_nW : k0 ∉ W := (mem_sdiff.mp (hk0_eq ▸ mem_singleton_self k0)).2
        obtain ⟨b, hbW⟩ := hWne
        obtain ⟨a, haW, _, hab, hrem_ba⟩ := forest_second_nb hdeg2 (y := b) hbW
        obtain ⟨e, heW, hea, heb, hrem_be⟩ := forest_second_nb hdeg2 (y := a) hbW
        have hrb : rd M A b = 5 := (mem_filter.mp (hW hbW)).2
        have hra : rd M A a = 5 := (mem_filter.mp (hW haW)).2
        have hre : rd M A e = 5 := (mem_filter.mp (hW heW)).2
        have hnr_ae : ({a, e} : B) ∉ remaining M A := fun h =>
          forest_no_tri_high hC h8 hc hA hm hcard hrb hra hre hrem_ba hrem_be h
        obtain ⟨d, hdW, hdb, hda, hrem_ad⟩ := forest_second_nb hdeg2 (y := b) haW
        have hde : d ≠ e := fun h => hnr_ae (h ▸ hrem_ad)
        have hrd : rd M A d = 5 := (mem_filter.mp (hW hdW)).2
        have hWeq : ({b, a, e, d} : B) = W := eq_of_subset_of_card_le
          (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hbW, haW, heW, hdW⟩)
          (by rw [card_insert_of_notMem (by simp [hab.symm, heb.symm, hdb.symm]),
                  card_insert_of_notMem (by simp [hea.symm, hda.symm]), card_pair hde.symm, hW4])
        have hnr_bd : ({b, d} : B) ∉ remaining M A := fun h =>
          forest_no_tri_high hC h8 hc hA hm hcard hra hrb hrd (by rw [pair_comm]; exact hrem_ba) hrem_ad h
        have hrem_ed : ({e, d} : B) ∈ remaining M A := by
          obtain ⟨u, huW, hub, hue, hrem_eu⟩ := forest_second_nb hdeg2 (y := b) heW
          rw [← hWeq] at huW; simp only [mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl
          · exact absurd rfl hub
          · exact absurd (by rw [pair_comm]; exact hrem_eu) hnr_ae
          · exact absurd rfl hue
          · exact hrem_eu
        have hHeq : insert k0 ({b, a, e, d} : B) = H := by
          rw [hWeq]
          exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hk0H, hWhigh⟩)
            (by rw [card_insert_of_notMem hk0_nW, hW4, hhi5])
        -- Helper: for any H2 vertex u in the 4-cycle with opposite op and neighbors n1, n2, its 2nd absorbed edge goes to k0 with color ∉ used n1!
        have hcycle_to_k0 (u op n1 n2 : V) (huW : u ∈ W) (hopW : op ∈ W) (hn1W : n1 ∈ W) (hn2W : n2 ∈ W)
            (hu_nv8 : u ≠ v8) (hu_op : u ≠ op) (hrem_n1u : ({n1, u} : B) ∈ remaining M A)
            (hrem_n1op : ({n1, op} : B) ∈ remaining M A) (hrem_un2 : ({u, n2} : B) ∈ remaining M A)
            (hnr_uop : ({u, op} : B) ∉ remaining M A)
            (hW4eq : ({u, op, n1, n2} : B) = W) :
            ∃ j' ∉ used c A n1, (({u, k0} : B), j') ∈ A := by
          have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
          have hrop : rd M A op = 5 := (mem_filter.mp (hW hopW)).2
          have hrn1 : rd M A n1 = 5 := (mem_filter.mp (hW hn1W)).2
          obtain ⟨j, hjA⟩ := hpair_H_in_A u op (hWhigh huW) (hWhigh hopW) hu_op hu_nv8 hnr_uop
          have hj_n1 : j ∈ used c A n1 := hdiag_in_used n1 u op j hrn1 hru hrop hrem_n1u hrem_n1op hjA
          obtain ⟨_, hpu7⟩ := hH2 u (mem_erase.mpr ⟨hu_nv8, hWhigh huW⟩)
          have hacu : ac A u = 2 := by have := rd_add_ac hA u; omega
          have hpos : 0 < ((ai A u).erase (({u, op} : B), j)).card := by
            have hmem_ai : (({u, op} : B), j) ∈ ai A u := mem_filter.mpr ⟨hjA, by simp⟩
            rw [card_erase_of_mem hmem_ai]; change 0 < ac A u - 1; omega
          obtain ⟨p', hp'⟩ := card_pos.mp hpos
          obtain ⟨hp'ne, hp'ai⟩ := mem_erase.mp hp'
          obtain ⟨hp'A, hup'⟩ := mem_filter.mp hp'ai
          obtain ⟨w, hwu, hp'_eq⟩ := ends (pair2 (hA.1 p' hp'A).1) hup'
          have hp'_pair : (({u, w} : B), p'.2) ∈ A := by rcases p' with ⟨e0, j'⟩; dsimp at hp'_eq ⊢; rwa [← hp'_eq]
          have hjj' : p'.2 ≠ j := fun heq => disjoint_left.mp ((hA.2 p' hp'A _ hjA hp'ne).2 heq) hup' (by simp)
          have hwop : w ≠ op := fun heq => (hA.2 p' hp'A _ hjA hp'ne).1 (hp'_eq.trans (by rw [heq]))
          have hj'_nn1 : p'.2 ∉ used c A n1 := by
            have hsub : insert j ((univ : Finset I) \ used c A n1) ⊆ used c A u :=
              insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hjA, by simp, rfl⟩), fun k hk =>
                (mem_union.mp ((no_add hA hm hcard (mem_sdiff.mp hrem_n1u).1 (mem_sdiff.mp hrem_n1u).2).symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2⟩
            have hFn1 : 3 ≤ ((univ : Finset I) \ used c A n1).card := by
              have := load_bound_nine hC h8 hc hA n1; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
            have huu4 : (used c A u).card ≤ 4 := by have := load_bound_nine hC h8 hc hA u; omega
            have hequ : insert j ((univ : Finset I) \ used c A n1) = used c A u :=
              eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hj_n1])]; omega)
            have hmem : p'.2 ∈ insert j ((univ : Finset I) \ used c A n1) :=
              hequ.symm ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp'_pair, by simp, rfl⟩)
            exact (mem_sdiff.mp ((mem_insert.mp hmem).resolve_left hjj')).2
          have hwH : w ∈ H := by
            by_contra hwR; exact hno_R_mate u n1 w p'.2 (hWhigh huW) (hWhigh hn1W) hru hrn1 hrem_n1u hp'_pair hj'_nn1 (mem_sdiff.mpr ⟨mem_univ _, hwR⟩)
          have hwn1 : w ≠ n1 := fun h => hj'_nn1 (mem_union_right _ (mem_pc.mpr ⟨_, hp'_pair, by simp [h], rfl⟩))
          have hwn2 : w ≠ n2 := fun h => (mem_sdiff.mp hrem_un2).2 (mem_image.mpr ⟨_, hp'_pair, by rw [h]⟩)
          have hwk0 : w = k0 := by
            have hHeq' : insert k0 W = H := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hk0H, hWhigh⟩)
              (by rw [card_insert_of_notMem hk0_nW, hW4, hH5])
            have hmem : w ∈ insert k0 W := hHeq'.symm ▸ hwH
            rcases mem_insert.mp hmem with rfl | hwW
            · rfl
            · rw [← hW4eq] at hwW; simp only [mem_insert, mem_singleton] at hwW
              rcases hwW with rfl | rfl | rfl | rfl
              · exact absurd rfl hwu
              · exact absurd rfl hwop
              · exact absurd rfl hwn1
              · exact absurd rfl hwn2
          exact ⟨p'.2, hj'_nn1, hwk0 ▸ hp'_pair⟩
        -- Helper: if v8 ∈ W has neighbors n1, n2 and opposite op, then v8 sends 2 F(n1)-mates into {op, k0}, contradicting 9 > 7!
        have hv8_in_cycle (op n1 n2 : V) (hv8W : v8 ∈ W) (hopW : op ∈ W) (hn1W : n1 ∈ W) (hn2W : n2 ∈ W)
            (hrem_n1v : ({n1, v8} : B) ∈ remaining M A) (hrem_n1op : ({n1, op} : B) ∈ remaining M A)
            (hrem_vn2 : ({v8, n2} : B) ∈ remaining M A) (hW4eq : ({v8, op, n1, n2} : B) = W) : False := by
          have hrv8 : rd M A v8 = 5 := (mem_filter.mp (hW hv8W)).2
          have hrop : rd M A op = 5 := (mem_filter.mp (hW hopW)).2
          have hrn1 : rd M A n1 = 5 := (mem_filter.mp (hW hn1W)).2
          have hacv8 : ac A v8 = 3 := by have := rd_add_ac hA v8; omega
          let Fn1 := (univ : Finset I) \ used c A n1
          have hFn1_sub : Fn1 ⊆ used c A v8 := fun k hk =>
            (mem_union.mp ((no_add hA hm hcard (mem_sdiff.mp hrem_n1v).1 (mem_sdiff.mp hrem_n1v).2).symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2
          have hFn1_ge3 : 3 ≤ Fn1.card := by
            have := load_bound_nine hC h8 hc hA n1; dsimp [Fn1]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have huv8_le4 : (used c A v8).card ≤ 4 := by have := load_bound_nine hC h8 hc hA v8; omega
          have hrem_c : ((used c A v8) \ Fn1).card ≤ 1 := by rw [card_sdiff_of_subset hFn1_sub]; omega
          -- At least 2 absorbed edges of v8 have color ∈ Fn1!
          let Ai_F := (ai A v8).filter fun p => p.2 ∈ Fn1
          have hAiF_ge2 : 2 ≤ Ai_F.card := by
            have hinj : Set.InjOn Prod.snd (ai A v8 : Set Entry) := by
              intro p1 h1 p2 h2 heq
              by_contra hne
              exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).2 heq) (mem_filter.mp h1).2 (mem_filter.mp h2).2
            have hnotF : ((ai A v8).filter fun p => p.2 ∉ Fn1).card ≤ 1 := by
              rw [← card_image_of_injOn (hinj.mono (filter_subset _ _))]
              refine (card_le_card fun k hk => ?_).trans hrem_c
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
              exact mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2, rfl⟩), (mem_filter.mp hp).2⟩
            have hsp := card_filter_add_card_filter_not (s := ai A v8) (p := fun p => p.2 ∈ Fn1)
            change Ai_F.card + ((ai A v8).filter fun p => p.2 ∉ Fn1).card = ac A v8 at hsp; omega
          obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < Ai_F.card)
          have get_mate (p : Entry) (hp : p ∈ Ai_F) : ∃ z, z ∈ ({op, k0} : B) ∧ (({v8, z} : B), p.2) ∈ A ∧ p.2 ∉ used c A n1 := by
            obtain ⟨hpai, hpF⟩ := mem_filter.mp hp
            obtain ⟨hpA, hv8p⟩ := mem_filter.mp hpai
            obtain ⟨z, hzv8, hp_eq⟩ := ends (pair2 (hA.1 p hpA).1) hv8p
            have hp_pair : (({v8, z} : B), p.2) ∈ A := by rcases p with ⟨e0, j⟩; dsimp at hp_eq ⊢; rwa [← hp_eq]
            have hj_nn1 : p.2 ∉ used c A n1 := (mem_sdiff.mp hpF).2
            have hzH : z ∈ H := by
              by_contra hzR; exact hno_R_mate v8 n1 z p.2 hv8H (hWhigh hn1W) hrv8 hrn1 hrem_n1v hp_pair hj_nn1 (mem_sdiff.mpr ⟨mem_univ _, hzR⟩)
            have hzn1 : z ≠ n1 := fun h => hj_nn1 (mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp [h], rfl⟩))
            have hzn2 : z ≠ n2 := fun h => (mem_sdiff.mp hrem_vn2).2 (mem_image.mpr ⟨_, hp_pair, by rw [h]⟩)
            have hz_mem : z ∈ ({op, k0} : B) := by
              have hmem : z ∈ insert k0 W := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hk0H, hWhigh⟩)
                (by rw [card_insert_of_notMem hk0_nW, hW4, hhi5])).symm ▸ hzH
              rcases mem_insert.mp hmem with rfl | hzW
              · simp
              · rw [← hW4eq] at hzW; simp only [mem_insert, mem_singleton] at hzW
                rcases hzW with rfl | rfl | rfl | rfl
                · exact absurd rfl hzv8
                · simp
                · exact absurd rfl hzn1
                · exact absurd rfl hzn2
            exact ⟨z, hz_mem, hp_pair, hj_nn1⟩
          obtain ⟨z1, hz1, hp1_pair, hj1⟩ := get_mate p1 hp1
          obtain ⟨z2, hz2, hp2_pair, hj2⟩ := get_mate p2 hp2
          have hz12 : z1 ≠ z2 := fun h =>
            (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1).1).1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1 hp12).1 (by
              have h1 : p1.1 = {v8, z1} := by
                have hne : p1 = (({v8, z1} : B), p1.2) := by
                  by_contra h'
                  exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp hp1).1).1 _ hp1_pair h').2 rfl)
                    (mem_filter.mp (mem_filter.mp hp1).1).2 (by simp)
                exact congrArg Prod.fst hne
              have h2 : p2.1 = {v8, z2} := by
                have hne : p2 = (({v8, z2} : B), p2.2) := by
                  by_contra h'
                  exact disjoint_left.mp ((hA.2 p2 (mem_filter.mp (mem_filter.mp hp2).1).1 _ hp2_pair h').2 rfl)
                    (mem_filter.mp (mem_filter.mp hp2).1).2 (by simp)
                exact congrArg Prod.fst hne
              rw [h1, h2, h])
          have hop_hit : ∃ j ∉ used c A n1, (({v8, op} : B), j) ∈ A := by
            simp only [mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl
            · exact ⟨p1.2, hj1, hp1_pair⟩
            · rcases hz2 with rfl | rfl
              · exact ⟨p2.2, hj2, hp2_pair⟩
              · exact absurd rfl hz12
          obtain ⟨jop, hjop, hopA⟩ := hop_hit
          exact hjop (hdiag_in_used n1 v8 op jop hrn1 hrv8 hrop hrem_n1v hrem_n1op hopA)
        -- Split on where v8 lies in H = {k0, b, a, e, d}!
        have hv8_mem : v8 ∈ insert k0 ({b, a, e, d} : B) := hHeq.symm ▸ hv8H
        simp only [mem_insert, mem_singleton] at hv8_mem
        rcases hv8_mem with rfl | rfl | rfl | rfl | rfl
        · -- k0 = v8: a, b, d, e ALL send a color-disjoint edge to v8 ⇒ F(a) ∪ F(b) ⊆ used v8, 6 ≤ |used v8| ≤ 5!
          obtain ⟨ja, hja, hp_av8⟩ := hcycle_to_k0 a e b d haW heW hbW hdW
            (fun h => hk0_nW (h ▸ haW)) hea.symm hrem_ba hrem_be hrem_ad hnr_ae
            (by rw [← hWeq]; ext w; simp; tauto)
          obtain ⟨jb, hjb, hp_bv8⟩ := hcycle_to_k0 b d a e hbW hdW haW heW
            (fun h => hk0_nW (h ▸ hbW)) hdb.symm (by rw [pair_comm]; exact hrem_ba) hrem_ad hrem_be hnr_bd
            (by rw [← hWeq]; ext w; simp; tauto)
          have hrv8_4 : 4 ≤ rd M A v8 := by have := swap_rd_le7 h8 hA hm hrem_ba hp_av8 hja; omega
          have hrec_a := recolor_no_common_free7 h8 hA hm hrem_ba hp_av8 hja
          have hrec_b := recolor_no_common_free7 h8 hA hm (by rw [pair_comm]; exact hrem_ba) hp_bv8 hjb
          have hcov_ba := no_add hA hm hcard (mem_sdiff.mp hrem_ba).1 (mem_sdiff.mp hrem_ba).2
          have hFa : 3 ≤ ((univ : Finset I) \ used c A a).card := by
            have := load_bound_nine hC h8 hc hA a; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hFb : 3 ≤ ((univ : Finset I) \ used c A b).card := by
            have := load_bound_nine hC h8 hc hA b; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hdj : Disjoint ((univ : Finset I) \ used c A a) ((univ : Finset I) \ used c A b) :=
            disjoint_left.mpr fun k h1 h2 => (mem_union.mp (hcov_ba.symm ▸ mem_univ k)).elim (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).2
          have hsub_v8 : ((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ⊆ used c A v8 :=
            union_subset
              (fun k hk => (mem_union.mp (hrec_a.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2)
              (fun k hk => (mem_union.mp (hrec_b.symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2)
          have h6 : 6 ≤ (used c A v8).card := by have := card_le_card hsub_v8; rw [card_union_of_disjoint hdj] at this; omega
          have hle5 : (used c A v8).card ≤ 5 := by have := load_bound_nine hC h8 hc hA v8; omega
          omega
        · exact hv8_in_cycle d a e hbW hdW haW heW (by rw [pair_comm]; exact hrem_ba) hrem_ad hrem_be (by rw [← hWeq]; ext w; simp; tauto)
        · exact hv8_in_cycle e b d haW heW hbW hdW hrem_ba hrem_be hrem_ad (by rw [← hWeq]; ext w; simp; tauto)
        · exact hv8_in_cycle a b d heW haW hbW hdW hrem_be hrem_ba hrem_ed (by rw [← hWeq]; ext w; simp; tauto)
        · exact hv8_in_cycle b a e hdW hbW haW heW hrem_ad (by rw [pair_comm]; exact hrem_ba) (by rw [pair_comm]; exact hrem_ed) (by rw [← hWeq]; ext w; simp; tauto)
      · -- |W| = 5: 5-cycle v8 - h1 - h2 - h3 - h4 - v8!
        have hWeq : W = H := eq_of_subset_of_card_le hWhigh (by omega)
        have hv8W : v8 ∈ W := hWeq.symm ▸ hv8H
        obtain ⟨h1, hh1W, _, hh1v8, hrem_v1⟩ := forest_second_nb hdeg2 (y := v8) hv8W
        obtain ⟨h4, hh4W, hh41, hh4v8, hrem_v4⟩ := forest_second_nb hdeg2 (y := h1) hv8W
        have hrv8 : rd M A v8 = 5 := (mem_filter.mp (hW hv8W)).2
        have hrh1 : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
        have hrh4 : rd M A h4 = 5 := (mem_filter.mp (hW hh4W)).2
        have hnr_14 : ({h1, h4} : B) ∉ remaining M A := fun h =>
          forest_no_tri_high hC h8 hc hA hm hcard hrv8 hrh1 hrh4 hrem_v1 hrem_v4 h
        obtain ⟨h2, hh2W, hh2v8, hh21, hrem_12⟩ := forest_second_nb hdeg2 (y := v8) hh1W
        have hh24 : h2 ≠ h4 := fun h => hnr_14 (h ▸ hrem_12)
        have hrh2 : rd M A h2 = 5 := (mem_filter.mp (hW hh2W)).2
        have hnr_v2 : ({v8, h2} : B) ∉ remaining M A := fun h =>
          forest_no_tri_high hC h8 hc hA hm hcard hrv8 hrh1 hrh2 hrem_v1 h hrem_12
        obtain ⟨h3, hh3W, hh31, hh32, hrem_23⟩ := forest_second_nb hdeg2 (y := h1) hh2W
        have hh3v8 : h3 ≠ v8 := fun h => hnr_v2 (h ▸ (by rw [pair_comm]; exact hrem_23))
        have hrh3 : rd M A h3 = 5 := (mem_filter.mp (hW hh3W)).2
        have hnr_13 : ({h1, h3} : B) ∉ remaining M A := fun h =>
          forest_no_tri_high hC h8 hc hA hm hcard hrh2 hrh1 hrh3 (by rw [pair_comm]; exact hrem_12) hrem_23 h
        -- Could h3 = h4? If h3 = h4 then 4-cycle v8-h1-h2-h4-v8, leaving 5th vertex k5 ∈ W with ≥ 2 neighbors in {v8,h1,h2,h4} forming a triangle or we just check h3 ≠ h4!
        -- Wait: if h3 = h4, then k5 ∈ W \ {v8, h1, h2, h4} has 2 neighbors in {v8, h1, h2, h4}; they must be non-adjacent, so either {v8, h2} or {h1, h4}!
        -- Either way, h1 still has {h1, h4} ∉ rem and {h1, k5} (or {h1, h3}) ∉ rem — let's check both cleanly!
        by_cases hh34 : h3 = h4
        · -- Then {v8, h1, h2, h4} is a 4-cycle and the 5th vertex k5 has neighbors either {v8, h2} or {h1, h4}!
          obtain ⟨k5, hk5_eq⟩ := card_eq_one.mp (by
            have hsub4 : ({v8, h1, h2, h4} : B) ⊆ W := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
            rw [card_sdiff_of_subset hsub4, hW5,
                card_insert_of_notMem (by simp [hh1v8.symm, hh2v8.symm, hh4v8.symm]),
                card_insert_of_notMem (by simp [hh21.symm, hh41.symm]), card_pair hh24] :
            (W \ ({v8, h1, h2, h4} : B)).card = 1)
          have hk5W : k5 ∈ W := (mem_sdiff.mp (hk5_eq ▸ mem_singleton_self k5)).1
          have hk5_n4 : k5 ∉ ({v8, h1, h2, h4} : B) := (mem_sdiff.mp (hk5_eq ▸ mem_singleton_self k5)).2
          have hrk5 : rd M A k5 = 5 := (mem_filter.mp (hW hk5W)).2
          obtain ⟨u1, hu1W, _, hu1k, hrem_ku1⟩ := forest_second_nb hdeg2 (y := k5) hk5W
          obtain ⟨u2, hu2W, hu21, hu2k, hrem_ku2⟩ := forest_second_nb hdeg2 (y := u1) hk5W
          have hW_eq5 : W = insert k5 ({v8, h1, h2, h4} : B) := by
            have hsub4 : ({v8, h1, h2, h4} : B) ⊆ W := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
            exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hk5W, hsub4⟩)
              (by rw [card_insert_of_notMem hk5_n4,
                      card_insert_of_notMem (by simp [hh1v8.symm, hh2v8.symm, hh4v8.symm]),
                      card_insert_of_notMem (by simp [hh21.symm, hh41.symm]), card_pair hh24, hW5])).symm
          have hu1_4 : u1 ∈ ({v8, h1, h2, h4} : B) := (mem_insert.mp (hW_eq5 ▸ hu1W)).resolve_left hu1k
          have hu2_4 : u2 ∈ ({v8, h1, h2, h4} : B) := (mem_insert.mp (hW_eq5 ▸ hu2W)).resolve_left hu2k
          -- Neither {u1, u2} can be adjacent in the 4-cycle v8-h1-h2-h4-v8 (by no triangle), so {u1, u2} = {v8, h2} or {h1, h4}!
          have hrem_24 : ({h2, h4} : B) ∈ remaining M A := hh34 ▸ hrem_23
          -- In {v8, h1, h2, h4} with k5: either {k5, v8}, {k5, h2} ∈ rem (so {h1, k5} ∉ rem and {h1, h4} ∉ rem, and h1 ∈ H2,
          -- and {h2, k5} ∈ rem, {h2, h1} ∈ rem, {v8, h1}, {v8, h4} ∈ rem!) OR {k5, h1}, {k5, h4} ∈ rem (so {h2, k5} ∉ rem and {h2, v8} ∉ rem,
          -- with {h1, h2} ∈ rem, {h1, k5} ∈ rem, {h4, h2} ∈ rem, {h4, v8} ∈ rem — EXACT SAME 5-line diagonal proof on h1 or h2!)
          have hdiag_kill (p q r s t : V) (hpW : p ∈ W) (hqW : q ∈ W) (hrW : r ∈ W) (hsW : s ∈ W) (htW : t ∈ W)
              (hp_nv8 : p ≠ v8) (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t)
              (hrem_qp : ({q, p} : B) ∈ remaining M A) (hrem_qs : ({q, s} : B) ∈ remaining M A)
              (hrem_rp : ({r, p} : B) ∈ remaining M A) (hrem_rt : ({r, t} : B) ∈ remaining M A)
              (hnr_ps : ({p, s} : B) ∉ remaining M A) (hnr_pt : ({p, t} : B) ∉ remaining M A) : False := by
            have hrp : rd M A p = 5 := (mem_filter.mp (hW hpW)).2
            have hrq : rd M A q = 5 := (mem_filter.mp (hW hqW)).2
            have hrr : rd M A r = 5 := (mem_filter.mp (hW hrW)).2
            have hrs : rd M A s = 5 := (mem_filter.mp (hW hsW)).2
            have hrt : rd M A t = 5 := (mem_filter.mp (hW htW)).2
            obtain ⟨j1, hj1A⟩ := hpair_H_in_A p s (hWhigh hpW) (hWhigh hsW) hps hp_nv8 hnr_ps
            obtain ⟨j2, hj2A⟩ := hpair_H_in_A p t (hWhigh hpW) (hWhigh htW) hpt hp_nv8 hnr_pt
            have hj1_q : j1 ∈ used c A q := hdiag_in_used q p s j1 hrq hrp hrs hrem_qp hrem_qs hj1A
            have hj12 : j1 ≠ j2 := fun heq => by
              have hne : (({p, s} : B), j1) ≠ (({p, t} : B), j2) := fun h => by
                have hs1 : ({p, s} : B) = {p, t} := congrArg Prod.fst h
                have hsm : s ∈ ({p, t} : B) := by rw [← hs1]; simp
                simp only [mem_insert, mem_singleton] at hsm
                exact hsm.elim (fun h' => hps h'.symm) hst
              exact disjoint_left.mp ((hA.2 _ hj1A _ hj2A hne).2 heq) (mem_insert_self p {s}) (mem_insert_self p {t})
            have hj2_nq : j2 ∉ used c A q := by
              have hsub : insert j1 ((univ : Finset I) \ used c A q) ⊆ used c A p :=
                insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hj1A, by simp, rfl⟩), fun k hk =>
                  (mem_union.mp ((no_add hA hm hcard (mem_sdiff.mp hrem_qp).1 (mem_sdiff.mp hrem_qp).2).symm ▸ mem_univ k)).resolve_left (mem_sdiff.mp hk).2⟩
              have hFq : 3 ≤ ((univ : Finset I) \ used c A q).card := by
                have := load_bound_nine hC h8 hc hA q; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
              have hup4 : (used c A p).card ≤ 4 := by have := load_bound_nine hC h8 hc hA p; omega
              have hequ : insert j1 ((univ : Finset I) \ used c A q) = used c A p :=
                eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hj1_q])]; omega)
              have hmem : j2 ∈ insert j1 ((univ : Finset I) \ used c A q) :=
                hequ.symm ▸ mem_union_right _ (mem_pc.mpr ⟨_, hj2A, by simp, rfl⟩)
              exact (mem_sdiff.mp ((mem_insert.mp hmem).resolve_left hj12.symm)).2
            -- Recolor on {q, p} + ({p, t}, j2) gives used p ∪ used t = univ, contradicting F(r), F(p), F(t) disjoint (9 > 7)!
            have hrec := recolor_no_common_free7 h8 hA hm hrem_qp hj2A hj2_nq
            have hF (u : V) (hru : rd M A u = 5) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
              have := load_bound_nine hC h8 hc hA u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
            have hd_cov (x y : V) (hcov : used c A x ∪ used c A y = univ) :
                Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) :=
              disjoint_left.mpr fun i h1' h2' => (mem_union.mp (hcov.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
            have hcov1 := no_add hA hm hcard (mem_sdiff.mp hrem_rp).1 (mem_sdiff.mp hrem_rp).2
            have hcov2 := no_add hA hm hcard (mem_sdiff.mp hrem_rt).1 (mem_sdiff.mp hrem_rt).2
            have hge9 : 9 ≤ (((univ : Finset I) \ used c A r) ∪ ((univ : Finset I) \ used c A p) ∪ ((univ : Finset I) \ used c A t)).card := by
              rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_cov r t hcov2, hd_cov p t hrec⟩),
                  card_union_of_disjoint (hd_cov r p hcov1)]
              have := hF r hrr; have := hF p hrp; have := hF t hrt; omega
            have hle7 := card_le_univ (((univ : Finset I) \ used c A r) ∪ ((univ : Finset I) \ used c A p) ∪ ((univ : Finset I) \ used c A t))
            rw [Fintype.card_fin] at hle7; omega
          simp only [mem_insert, mem_singleton] at hu1_4 hu2_4
          rcases hu1_4 with hu1_eq | hu1_eq | hu1_eq | hu1_eq <;> rcases hu2_4 with hu2_eq | hu2_eq | hu2_eq | hu2_eq <;> (rw [hu1_eq] at hrem_ku1 hu21; rw [hu2_eq] at hrem_ku2 hu21)
          · exact hu21 rfl
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrv8 hrh1 hrem_ku1 hrem_ku2 hrem_v1
          · -- {k5, v8}, {k5, h2} ∈ rem ⇒ kill via p=h1, q=h2, r=v8, s=k5, t=h4!
            have hnr_1k : ({h1, k5} : B) ∉ remaining M A := fun h =>
              forest_no_tri_high hC h8 hc hA hm hcard hrv8 hrh1 hrk5 hrem_v1 (by rw [pair_comm]; exact hrem_ku1) h
            exact hdiag_kill h1 h2 v8 k5 h4 hh1W hh2W hv8W hk5W hh4W hh1v8
              (fun h => hk5_n4 (by simp [h])) hh41.symm (fun h => hk5_n4 (by simp [h]))
              (by rw [pair_comm]; exact hrem_12) (by rw [pair_comm]; exact hrem_ku2) hrem_v1 hrem_v4 hnr_1k hnr_14
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrv8 hrh4 hrem_ku1 hrem_ku2 hrem_v4
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrh1 hrv8 hrem_ku1 hrem_ku2 (by rw [pair_comm]; exact hrem_v1)
          · exact hu21 rfl
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrh1 hrh2 hrem_ku1 hrem_ku2 hrem_12
          · -- {k5, h1}, {k5, h4} ∈ rem ⇒ kill via p=h2, q=h1, r=h4, s=k5, t=v8!
            have hnr_2k : ({h2, k5} : B) ∉ remaining M A := fun h =>
              forest_no_tri_high hC h8 hc hA hm hcard hrh1 hrh2 hrk5 hrem_12 (by rw [pair_comm]; exact hrem_ku1) h
            exact hdiag_kill h2 h1 h4 k5 v8 hh2W hh1W hh4W hk5W hv8W hh2v8
              (fun h => hk5_n4 (by simp [h])) hh2v8 (fun h => hk5_n4 (by simp [h]))
              hrem_12 (by rw [pair_comm]; exact hrem_ku1) (by rw [pair_comm]; exact hrem_24) (by rw [pair_comm]; exact hrem_v4) hnr_2k (by rw [pair_comm]; exact hnr_v2)
          · -- {k5, h2}, {k5, v8} ∈ rem ⇒ kill via p=h1, q=h2, r=v8, s=k5, t=h4!
            have hnr_1k : ({h1, k5} : B) ∉ remaining M A := fun h =>
              forest_no_tri_high hC h8 hc hA hm hcard hrv8 hrh1 hrk5 hrem_v1 (by rw [pair_comm]; exact hrem_ku2) h
            exact hdiag_kill h1 h2 v8 k5 h4 hh1W hh2W hv8W hk5W hh4W hh1v8
              (fun h => hk5_n4 (by simp [h])) hh41.symm (fun h => hk5_n4 (by simp [h]))
              (by rw [pair_comm]; exact hrem_12) (by rw [pair_comm]; exact hrem_ku1) hrem_v1 hrem_v4 hnr_1k hnr_14
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrh2 hrh1 hrem_ku1 hrem_ku2 (by rw [pair_comm]; exact hrem_12)
          · exact hu21 rfl
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrh2 hrh4 hrem_ku1 hrem_ku2 hrem_24
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrh4 hrv8 hrem_ku1 hrem_ku2 (by rw [pair_comm]; exact hrem_v4)
          · -- {k5, h4}, {k5, h1} ∈ rem ⇒ kill via p=h2, q=h1, r=h4, s=k5, t=v8!
            have hnr_2k : ({h2, k5} : B) ∉ remaining M A := fun h =>
              forest_no_tri_high hC h8 hc hA hm hcard hrh1 hrh2 hrk5 hrem_12 (by rw [pair_comm]; exact hrem_ku2) h
            exact hdiag_kill h2 h1 h4 k5 v8 hh2W hh1W hh4W hk5W hv8W hh2v8
              (fun h => hk5_n4 (by simp [h])) hh2v8 (fun h => hk5_n4 (by simp [h]))
              hrem_12 (by rw [pair_comm]; exact hrem_ku2) (by rw [pair_comm]; exact hrem_24) (by rw [pair_comm]; exact hrem_v4) hnr_2k (by rw [pair_comm]; exact hnr_v2)
          · exact forest_no_tri_high hC h8 hc hA hm hcard hrk5 hrh4 hrh2 hrem_ku1 hrem_ku2 (by rw [pair_comm]; exact hrem_24)
          · exact hu21 rfl
        · -- Genuine 5-cycle: h3 ≠ h4! Diagonals ({h1, h3}, j1) and ({h1, h4}, j2) kill it in 10 lines!
          obtain ⟨j1, hj1A⟩ := hpair_H_in_A h1 h3 (hWhigh hh1W) (hWhigh hh3W) hh31.symm hh1v8 hnr_13
          obtain ⟨j2, hj2A⟩ := hpair_H_in_A h1 h4 (hWhigh hh1W) (hWhigh hh4W) hh41.symm hh1v8 hnr_14
          have hj1_2 : j1 ∈ used c A h2 := hdiag_in_used h2 h1 h3 j1 hrh2 hrh1 hrh3 (by rw [pair_comm]; exact hrem_12) hrem_23 hj1A
          have hj12 : j1 ≠ j2 := fun heq => by
            have hne : (({h1, h3} : B), j1) ≠ (({h1, h4} : B), j2) := fun h => by
              have hs1 : ({h1, h3} : B) = {h1, h4} := congrArg Prod.fst h
              have h3m : h3 ∈ ({h1, h4} : B) := by rw [← hs1]; simp
              simp only [mem_insert, mem_singleton] at h3m
              exact h3m.elim hh31 hh34
            exact disjoint_left.mp ((hA.2 _ hj1A _ hj2A hne).2 heq) (mem_insert_self h1 {h3}) (mem_insert_self h1 {h4})
          have hj2_n2 : j2 ∉ used c A h2 := by
            have hsub : insert j1 ((univ : Finset I) \ used c A h2) ⊆ used c A h1 :=
              insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hj1A, by simp, rfl⟩), fun k hk =>
                (mem_union.mp ((no_add hA hm hcard (mem_sdiff.mp hrem_12).1 (mem_sdiff.mp hrem_12).2).symm ▸ mem_univ k)).resolve_right (mem_sdiff.mp hk).2⟩
            have hF2 : 3 ≤ ((univ : Finset I) \ used c A h2).card := by
              have := load_bound_nine hC h8 hc hA h2; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
            have hu1_4 : (used c A h1).card ≤ 4 := by have := load_bound_nine hC h8 hc hA h1; omega
            have hequ : insert j1 ((univ : Finset I) \ used c A h2) = used c A h1 :=
              eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hj1_2])]; omega)
            have hmem : j2 ∈ insert j1 ((univ : Finset I) \ used c A h2) :=
              hequ.symm ▸ mem_union_right _ (mem_pc.mpr ⟨_, hj2A, by simp, rfl⟩)
            exact (mem_sdiff.mp ((mem_insert.mp hmem).resolve_left hj12.symm)).2
          have hrec := recolor_no_common_free7 h8 hA hm (by rw [pair_comm]; exact hrem_12) hj2A hj2_n2
          have hF (u : V) (hru : rd M A u = 5) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
            have := load_bound_nine hC h8 hc hA u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hd_cov (x y : V) (hcov : used c A x ∪ used c A y = univ) :
              Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) :=
            disjoint_left.mpr fun i h1' h2' => (mem_union.mp (hcov.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
          have hcov1 := no_add hA hm hcard (mem_sdiff.mp hrem_v1).1 (mem_sdiff.mp hrem_v1).2
          have hcov2 := no_add hA hm hcard (mem_sdiff.mp hrem_v4).1 (mem_sdiff.mp hrem_v4).2
          have hge9 : 9 ≤ (((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A h4)).card := by
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_cov v8 h4 hcov2, hd_cov h1 h4 hrec⟩),
                card_union_of_disjoint (hd_cov v8 h1 hcov1)]
            have := hF v8 hrv8; have := hF h1 hrh1; have := hF h4 hrh4; omega
          have hle7 := card_le_univ (((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A h4))
          rw [Fintype.card_fin] at hle7; omega
    · -- ∃ v0 ∈ W \ H: nb(rem, v0) = H ⇒ Z12 ⊆ R, |insert v0 Z12| ≥ 3 vertices in R have td ≤ 3 ⇒ ∑_R td ≤ 29 < 30!
      obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ H := by by_contra! hall; exact hWhigh hall
      obtain ⟨h1, _, _, _, _, hh1H, _, _, _, _, _, _, Z12, _, hZ12c, _, hZ12p, _, _⟩ :=
        nonhigh_mates_h8 hC h8 hc hA hm hcard hW hdeg2 hv0W hv0_nh
      have hv0R : v0 ∈ R := mem_sdiff.mpr ⟨mem_univ _, hv0_nh⟩
      have hrv0 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2
      have hnb_eq_H : nb (remaining M A) v0 = H := eq_of_subset_of_card_le
        (fun u hu => by
          by_contra huR
          have he : ({v0, u} : B) ∈ ER := mem_filter.mpr ⟨(mem_sdiff.mp (mem_nb.mp hu)).1,
            insert_subset_iff.mpr ⟨hv0R, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, huR⟩)⟩⟩
          have := card_pos.mpr ⟨_, he⟩; omega)
        (by rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v0, show PairDegree (remaining M A) v0 = 5 from hrv0, hH5])
      have hZ12_sub_R : Z12 ⊆ R := fun z hz => mem_sdiff.mpr ⟨mem_univ _, fun hzH => (hZ12p z hz).2.2.2.1 (hnb_eq_H.symm ▸ hzH)⟩
      have hv0_nZ12 : v0 ∉ Z12 := fun h => (hZ12p v0 h).2.2.2.2.1 rfl
      have hS_sub_R : insert v0 Z12 ⊆ R := insert_subset_iff.mpr ⟨hv0R, hZ12_sub_R⟩
      have hS_ge3 : 3 ≤ (insert v0 Z12).card := by
        rw [card_insert_of_notMem hv0_nZ12]
        rcases high_td_pd hC h8 hh1H with ⟨h1', _⟩ | ⟨h2', _⟩ <;> omega
      have hS_td3 : ∀ u ∈ insert v0 Z12, td M u ≤ 3 := fun u hu => by
        rcases mem_insert.mp hu with rfl | huZ
        · have := d_bound hC u; have := rd_add_ac hA u; omega
        · have hp := hZ12p u huZ; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2
          have hac1 : 1 ≤ ac A u := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩
          have := d_bound hC u; have := rd_add_ac hA u; have := hp.1; omega
      have hsum_R_le29 : ∑ u ∈ R, td M u ≤ 29 := by
        have hsp := sum_sdiff hS_sub_R (f := fun u => td M u)
        have h1 : ∑ u ∈ insert v0 Z12, td M u ≤ 3 * (insert v0 Z12).card := by
          calc _ ≤ ∑ _u ∈ insert v0 Z12, 3 := sum_le_sum hS_td3
            _ = 3 * (insert v0 Z12).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ u ∈ R \ insert v0 Z12, td M u ≤ 5 * (7 - (insert v0 Z12).card) := by
          calc _ ≤ ∑ _u ∈ R \ insert v0 Z12, 5 := sum_le_sum fun u _ => td_le_5 hC u
            _ = 5 * (R \ insert v0 Z12).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 5 * (7 - (insert v0 Z12).card) := by rw [card_sdiff_of_subset hS_sub_R, hR7]
        have hle7 : (insert v0 Z12).card ≤ 7 := (card_le_card hS_sub_R).trans (le_of_eq hR7)
        omega
      have htot := sum_td_all hC; rw [h13] at htot
      have hsp_all := sum_sdiff (subset_univ H) (f := fun u => td M u)
      change (∑ u ∈ R, td M u) + ∑ u ∈ H, td M u = ∑ u ∈ univ, td M u at hsp_all
      omega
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


/- ### Subcase 5: `|Triples M| = 13`, `|high M| ≤ 3` -/

set_option maxHeartbeats 1600000 in
private lemma cert_13_hi3 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hex8 : ∃ v, pd M v = 8) (h13 : (Triples M).card = 13) (hhi3 : (high M).card ≤ 3)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2) :
    MatchCertificate M := by
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hrd5 : ∀ x : V, rd M A x ≤ 5 := degree_five_of_three_high hC h8 hhi3 hc hpaired hA hm hcard
  let defv (u : V) : ℕ := 5 - td M u
  have hsum_def : ∑ u : V, defv u = 21 := by
    have h1 : ∑ u : V, (defv u + td M u) = 60 := by
      calc _ = ∑ _u : V, 5 := sum_congr rfl fun u _ => by have := td_le_5 hC u; dsimp [defv]; omega
        _ = 60 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    rw [sum_add_distrib, sum_td_all hC, h13] at h1; omega
  obtain ⟨v8, hv8_pd8⟩ := hex8
  have hv8_td1 : td M v8 = 1 := by have := d_bound hC v8; have := td_pos_of_full hC v8; omega
  have hv8H : v8 ∈ high M := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hdef_hi (u : V) (hu : u ∈ high M) : 3 ≤ defv u := by
    rcases high_td_pd hC h8 hu with ⟨h1, _⟩ | ⟨h2, _⟩ <;> dsimp [defv] <;> omega
  have hdef_v8 : defv v8 = 4 := by dsimp [defv]; omega
  have hdef_pd5 (u : V) (hp : 5 ≤ pd M u) : 2 ≤ defv u := by have := d_bound hC u; dsimp [defv]; omega
  have hdef_pd2 (u : V) (hp : 2 ≤ pd M u) : 1 ≤ defv u := by have := d_bound hC u; dsimp [defv]; omega
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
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
    by_cases hWhigh : W ⊆ high M
    · have hW3 : W.card = 3 := by have := card_le_card hWhigh; omega
      exact no_triangle_high hC h8 hc hA hm hcard hW hWhigh
        (fun v hv => (hdeg2 v hv).trans (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)) hW3
    · obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
      obtain ⟨h1, h2, hh12, hh1W, hh2W, hh1H, hh2H, hrem1, hrem2, huv0_3, hu1, hu2,
        Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, hZint⟩ :=
        nonhigh_mates_h8 hC h8 hc hA hm hcard hW hdeg2 hv0W hv0_nh
      have hrv0 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2
      have hrh1 : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
      have hrh2 : rd M A h2 = 5 := (mem_filter.mp (hW hh2W)).2
      have hv0h1 : v0 ≠ h1 := mem_pair_ne (mem_sdiff.mp hrem1).1
      have hv0h2 : v0 ≠ h2 := mem_pair_ne (mem_sdiff.mp hrem2).1
      have hdef_W (u : V) (huW : u ∈ W) : 2 ≤ defv u :=
        hdef_pd5 u (by have := rd_add_ac hA u; have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2; omega)
      have hdef_Z12 (z : V) (hz : z ∈ Z12) : 2 ≤ defv z := by
        have hp := hZ12p z hz; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2
        have hac1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩
        exact hdef_pd5 z (by have := rd_add_ac hA z; have := hp.1; omega)
      have hdef_Z34 (z : V) (hz : z ∈ Z34) : 2 ≤ defv z := by
        have hp := hZ34p z hz; obtain ⟨_, _, hpA⟩ := hp.2.2.2.2.2.2
        have hac1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA, by simp⟩⟩
        exact hdef_pd5 z (by have := rd_add_ac hA z; have := hp.1; omega)
      have hdj_3 (z : V) (hz : z ∈ Z12 ∪ Z34) : z ∉ ({v0, h1, h2} : B) := by
        simp only [mem_insert, mem_singleton]; push Not
        rcases mem_union.mp hz with h | h
        · have hp := hZ12p z h
          exact ⟨hp.2.2.2.2.1, fun he => hp.2.2.2.1 (he ▸ mem_nb.mpr hrem1), fun he => hp.2.2.2.1 (he ▸ mem_nb.mpr hrem2)⟩
        · have hp := hZ34p z h
          exact ⟨hp.2.2.2.2.1, fun he => hp.2.2.2.1 (he ▸ mem_nb.mpr hrem1), fun he => hp.2.2.2.1 (he ▸ mem_nb.mpr hrem2)⟩
      let S0 := ({v0, h1, h2} : B) ∪ (Z12 ∪ Z34)
      let Y3 := ((nb (remaining M A) v0).erase h1).erase h2
      let Rout := (univ : B) \ (S0 ∪ Y3)
      have hY3_c : Y3.card = 3 := by
        have h5 : (nb (remaining M A) v0).card = 5 := by
          rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v0]; exact hrv0
        rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, mem_nb.mpr hrem2⟩), card_erase_of_mem (mem_nb.mpr hrem1), h5]
      have hdj_S0Y3 : Disjoint S0 Y3 := disjoint_left.mpr fun u hu1 hu2 => by
        have hu_nb : u ∈ nb (remaining M A) v0 := (mem_erase.mp (mem_erase.mp hu2).2).2
        rcases mem_union.mp hu1 with h3 | hU
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl
          · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hu_nb)).1 rfl
          · exact (mem_erase.mp (mem_erase.mp hu2).2).1 rfl
          · exact (mem_erase.mp hu2).1 rfl
        · exact (mem_union.mp hU).elim (fun h => (hZ12p u h).2.2.2.1 hu_nb) (fun h => (hZ34p u h).2.2.2.1 hu_nb)
      have hS0_c : S0.card = 3 + (Z12 ∪ Z34).card := by
        dsimp [S0]; rw [card_union_of_disjoint (disjoint_left.mpr fun z h1' h2' => hdj_3 z h2' h1'),
          card_insert_of_notMem (by simp [hv0h1, hv0h2]), card_pair hh12]
      have hRout_c : Rout.card + S0.card + 3 = 12 := by
        dsimp [Rout]; rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hdj_S0Y3, card_univ, Fintype.card_fin, hY3_c]
        have hle := card_le_univ (S0 ∪ Y3); rw [card_union_of_disjoint hdj_S0Y3, Fintype.card_fin, hY3_c] at hle; omega
      have hS0_sum : ∑ u ∈ S0, defv u = defv v0 + defv h1 + defv h2 + ∑ u ∈ Z12 ∪ Z34, defv u := by
        dsimp [S0]; rw [sum_union (disjoint_left.mpr fun z h1' h2' => hdj_3 z h2' h1'),
          sum_insert (by simp [hv0h1, hv0h2]), sum_pair hh12]; ring
      have hsum_le21 (S : B) : ∑ u ∈ S, defv u ≤ 21 := (sum_le_sum_of_subset (subset_univ S)).trans (le_of_eq hsum_def)
      have hZint_le1 : (Z12 ∩ Z34).card ≤ 1 := by
        have hsub : Z12 ∩ Z34 ⊆ ((high M).erase h1).erase h2 := fun z hz =>
          mem_erase.mpr ⟨(hZint z hz).2.2, mem_erase.mpr ⟨(hZint z hz).2.1, (hZint z hz).1⟩⟩
        have hc' := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2H⟩), card_erase_of_mem hh1H] at hc'; omega
      -- Helper: for any y ∈ Y3, {h1, y} ∉ rem and {h2, y} ∉ rem (Wait: if y ∈ W we have forest_no_tri_v,
      -- AND EVEN IF y ∉ W, {v0, h1} ∈ rem, {v0, y} ∈ rem, {h1, y} ∈ rem ⇒ F(v0), F(h1), F(y) disjoint?
      -- Wait: y has rd y ≤ 5, wait: if y has rd y = 1, |used y| could be 5!
      -- CHECK! Does {v0, h1}, {v0, y}, {h1, y} ∈ rem REALLY forbid y ∈ Y3 from being adjacent to h1?
      -- CHECK!! `used v0` has size 3, `used h1 = univ \ used v0` has size 4!
      -- If `{v0, y} ∈ rem`, then `used v0 ∪ used y = univ` ⇒ `used h1 ⊆ used y`!
      -- If `{h1, y} ∈ rem`, then `used h1 ∪ used y = univ` ⇒ `used v0 ⊆ used y`!
      -- THEREFORE `used y = used v0 ∪ used h1 = univ` ⇒ **`(used c A y).card = 7`**!!
      -- Contradicting `load_bound_nine` (`rd y + |used y| ≤ 9`, wait: `y` has `{v0, y}, {h1, y} ∈ rem ⇒ rd y ≥ 2 ⇒ |used y| ≤ 7`, wait: `rd y = 2, |used y| = 7` has `pd y + td y = 9 ⇒ y ∈ high M`!!)!
      -- WHOA!! THANK GOODNESS I CHECKED THAT RIGHT HERE!!
      -- If `y ∈ Y3` has `{h1, y} ∈ rem`, then **`y ∈ high M`** (because `rd y ≥ 2` and `|used y| = 7 ⇒ pd y + td y ≥ 9`)!!
      -- AND in Case 2 (`H = {v8, h1, h2}`), `Y3 ∩ H = ∅` (whenever `v8 ∉ Y3`), so `y ∉ H` IMMEDIATELY FORBIDS `{h1, y} ∈ rem` AND `{h2, y} ∈ rem`!!
      have hY3_no_hi (y : V) (hyY3 : y ∈ Y3) (hy_nH : y ∉ high M) :
          ({h1, y} : B) ∉ remaining M A ∧ ({h2, y} : B) ∉ remaining M A := by
        have hrem_v0y : ({v0, y} : B) ∈ remaining M A := mem_nb.mp (mem_erase.mp (mem_erase.mp hyY3).2).2
        have hcov0 := no_add hA hm hcard (mem_sdiff.mp hrem_v0y).1 (mem_sdiff.mp hrem_v0y).2
        have hkill (h : V) (huh : used c A h = univ \ used c A v0) (hrem_hy : ({h, y} : B) ∈ remaining M A) : False := by
          have hcov1 := no_add hA hm hcard (mem_sdiff.mp hrem_hy).1 (mem_sdiff.mp hrem_hy).2
          have hu_univ : used c A y = univ := eq_univ_iff_forall.mpr fun k => by
            by_cases hk : k ∈ used c A v0
            · have hk_nh : k ∉ used c A h := by rw [huh]; simp [hk]
              exact (mem_union.mp (hcov1.symm ▸ mem_univ k)).resolve_left hk_nh
            · exact (mem_union.mp (hcov0.symm ▸ mem_univ k)).resolve_left hk
          have h7 : (used c A y).card = 7 := by rw [hu_univ, card_univ, Fintype.card_fin]
          have hv0_ne_h : v0 ≠ h := fun he => by
            have h1 := congrArg card huh; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv0_3] at h1
            have h2 := he ▸ huv0_3; omega
          have hry2 : 2 ≤ rd M A y := by
            change 2 ≤ PairDegree (remaining M A) y
            rw [← nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y]
            have h := card_le_card (show ({v0, h} : B) ⊆ nb (remaining M A) y by
              simp only [insert_subset_iff, singleton_subset_iff, mem_nb]
              exact ⟨by rw [pair_comm]; exact hrem_v0y, by rw [pair_comm]; exact hrem_hy⟩)
            rw [card_pair hv0_ne_h] at h; exact h
          have huc := used_card hc hA y; have hsp := rd_add_ac hA y
          exact hy_nH (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        exact ⟨hkill h1 hu1, hkill h2 hu2⟩
      -- Helper: for any non-high u ∈ W ∩ Rout with {h1, u} ∈ rem (or {h2, u} ∈ rem),
      --   used c A u = used c A v0, so nb(rem, u) misses {u, v0} ∪ Z12 ∪ Z34, hence
      --   (nb(rem, u) ∩ Y3).card ≥ 3 - (Rout.card - 1) = 4 - Rout.card, giving ≥ 4 - Rout.card vertices in Y3 with pd ≥ 2 (defv ≥ 1)!
      have hRout_W_hit_Y3 (u : V) (huW : u ∈ W) (huR : u ∈ Rout) (hu_nH : u ∉ high M)
          (hrem_hu : ({h1, u} : B) ∈ remaining M A ∨ ({h2, u} : B) ∈ remaining M A) :
          used c A u = used c A v0 ∧ 4 ≤ Rout.card + (nb (remaining M A) u ∩ Y3).card := by
        have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
        have hu_u_le3 : (used c A u).card ≤ 3 := by
          have huc := used_card hc hA u; have hsp := rd_add_ac hA u
          by_contra! hgt3; exact hu_nH (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        have huu_eq : used c A u = used c A v0 := by
          have hsub : used c A v0 ⊆ used c A u := fun k hk => by
            rcases hrem_hu with hr | hr
            · have hcov := no_add hA hm hcard (mem_sdiff.mp hr).1 (mem_sdiff.mp hr).2
              exact (mem_union.mp (hcov.symm ▸ mem_univ k)).resolve_left (by rw [hu1]; simp [hk])
            · have hcov := no_add hA hm hcard (mem_sdiff.mp hr).1 (mem_sdiff.mp hr).2
              exact (mem_union.mp (hcov.symm ▸ mem_univ k)).resolve_left (by rw [hu2]; simp [hk])
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        have hsub_nb : nb (remaining M A) u ⊆ {h1, h2} ∪ (Rout.erase u) ∪ (nb (remaining M A) u ∩ Y3) := fun w hw => by
          by_cases hwY : w ∈ Y3
          · exact mem_union_right _ (mem_inter.mpr ⟨hw, hwY⟩)
          · refine mem_union_left _ ?_
            by_cases hwS : w ∈ S0
            · refine mem_union_left _ ?_
              rcases mem_union.mp hwS with h3 | hU
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with rfl | rfl | rfl
                · exfalso
                  rcases hrem_hu with hr | hr
                  · exact forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu1 huW hrem1 (by rw [pair_comm]; exact mem_nb.mp hw) hr
                  · exact forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu2 huW hrem2 (by rw [pair_comm]; exact mem_nb.mp hw) hr
                · simp
                · simp
              · exfalso
                have hcov := no_add hA hm hcard (mem_sdiff.mp (mem_nb.mp hw)).1 (mem_sdiff.mp (mem_nb.mp hw)).2
                have hsubw : used c A u ⊆ used c A w := huu_eq ▸ (mem_union.mp hU).elim (fun h => (hZ12p w h).2.1) (fun h => (hZ34p w h).2.1)
                have hrz4 : 4 ≤ rd M A w := (mem_union.mp hU).elim (fun h => (hZ12p w h).1) (fun h => (hZ34p w h).1)
                have huw : used c A w = univ := by rw [← union_eq_right.mpr hsubw, hcov]
                have h7 : (used c A w).card = 7 := by rw [huw, card_univ, Fintype.card_fin]
                have := load_bound_nine hC h8 hc hA w; omega
            · exact mem_union_right _ (mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp hw)).1).symm,
                mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hwS hwY⟩⟩)
        have h5 : (nb (remaining M A) u).card = 5 := by
          rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) u]; exact hru5
        have hle := (card_le_card hsub_nb).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
        rw [h5, card_pair hh12, card_erase_of_mem huR] at hle
        have hpos := card_pos.mpr ⟨u, huR⟩
        exact ⟨huu_eq, by omega⟩
      -- Every y ∈ nb(rem, u) ∩ Y3 (for u ∈ Rout) has pd M y ≥ 2 ⇒ 1 ≤ defv y!
      have hY3_hit_def1 (u : V) (huR : u ∈ Rout) (y : V) (hy : y ∈ nb (remaining M A) u ∩ Y3) : 1 ≤ defv y := by
        have huv0 : u ≠ v0 := fun h => (mem_sdiff.mp huR).2 (mem_union_left _ (mem_union_left _ (by rw [h]; simp)))
        have hpd2 : 2 ≤ pd M y := by
          change 2 ≤ PairDegree (Pairs M) y
          rw [← nb_card (E := Pairs M) (fun _ he => pair2 he) y]
          have h := card_le_card (show ({u, v0} : B) ⊆ nb (Pairs M) y by
            simp only [insert_subset_iff, singleton_subset_iff, mem_nb]
            exact ⟨by rw [pair_comm]; exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1,
                   by rw [pair_comm]; exact (mem_sdiff.mp (mem_nb.mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy).2).2).2)).1⟩)
          rw [card_pair huv0] at h; exact h
        exact hdef_pd2 y hpd2
      -- Helper: any z ∈ Z12 ∪ Z34 with z ∉ high M cannot be in W!
      have hZ_nh_notW (z : V) (hz : z ∈ Z12 ∪ Z34) (hz_nH : z ∉ high M) : z ∉ W := fun hzW => by
        have hrz5 : rd M A z = 5 := (mem_filter.mp (hW hzW)).2
        have huz4 : 4 ≤ (used c A z).card := (mem_union.mp hz).elim (fun h => (hZ12p z h).2.2.1) (fun h => (hZ34p z h).2.2.1)
        have huc := used_card hc hA z; have hsp := rd_add_ac hA z
        exact hz_nH (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      -- Pick h1's 2nd hard neighbor v2 ∈ W \ {v0} and h2's 2nd hard neighbor v3 ∈ W \ {v0}!
      obtain ⟨v2, hv2W, hv2v0, hv2h1, hrem_12'⟩ := forest_second_nb hdeg2 (y := v0) hh1W
      have hv2h2 : v2 ≠ h2 := fun h => forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu1 hh2W hrem1 hrem2 (h ▸ hrem_12')
      have hv2_nZ12 : v2 ∉ Z12 := fun h => (hZ12p v2 h).2.2.2.2.2.1 hrem_12'
      have hv2_nY3 : v2 ∉ Y3 := fun h => forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu1 hv2W hrem1 (mem_nb.mp (mem_erase.mp (mem_erase.mp h).2).2) hrem_12'
      obtain ⟨v3, hv3W, hv3v0, hv3h2, hrem_23'⟩ := forest_second_nb hdeg2 (y := v0) hh2W
      have hv3h1 : v3 ≠ h1 := fun h => forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu1 hh2W hrem1 hrem2 (by rw [pair_comm, ← h]; exact hrem_23')
      have hv3_nZ34 : v3 ∉ Z34 := fun h => (hZ34p v3 h).2.2.2.2.2.1 hrem_23'
      have hv3_nY3 : v3 ∉ Y3 := fun h => forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu2 hv3W hrem2 (mem_nb.mp (mem_erase.mp (mem_erase.mp h).2).2) hrem_23'
      -- Now split into Case 1 (td h1 = 1 ∨ td h2 = 1) vs Case 2 (td h1 = 2 ∧ td h2 = 2, so H = {v8, h1, h2})!
      by_cases h12_td1 : td M h1 = 1 ∨ td M h2 = 1
      · -- === CASE 1: one of {h1, h2} has td = 1 (hence defv = 4, |Z| = 3)! ===
        have hZU_lb : ∑ u ∈ Z12 ∪ Z34, defv u ≥ 2 * (Z12 ∪ Z34).card + (Z12 ∩ Z34).card := by
          have hsp := sum_sdiff (show Z12 ∩ Z34 ⊆ Z12 ∪ Z34 from inter_subset_left.trans subset_union_left) (f := defv)
          have h1' : ∑ u ∈ Z12 ∩ Z34, defv u ≥ 3 * (Z12 ∩ Z34).card := by
            calc _ ≥ ∑ _u ∈ Z12 ∩ Z34, 3 := sum_le_sum fun u hu => hdef_hi u (hZint u hu).1
              _ = 3 * (Z12 ∩ Z34).card := by rw [sum_const, smul_eq_mul, mul_comm]
          have h2' : ∑ u ∈ (Z12 ∪ Z34) \ (Z12 ∩ Z34), defv u ≥ 2 * ((Z12 ∪ Z34).card - (Z12 ∩ Z34).card) := by
            calc _ ≥ ∑ _u ∈ (Z12 ∪ Z34) \ (Z12 ∩ Z34), 2 := sum_le_sum fun u hu =>
                      (mem_union.mp (mem_sdiff.mp hu).1).elim (hdef_Z12 u) (hdef_Z34 u)
              _ = 2 * ((Z12 ∪ Z34) \ (Z12 ∩ Z34)).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = 2 * ((Z12 ∪ Z34).card - (Z12 ∩ Z34).card) := by rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
          have hle := card_le_card (show Z12 ∩ Z34 ⊆ Z12 ∪ Z34 from inter_subset_left.trans subset_union_left); omega
        have hZU_c := card_union_add_card_inter Z12 Z34
        -- Check whether td h1 + td h2 = 2 (both td = 1) or = 3 (one td = 1, one td = 2)!
        have htd12_bd : (td M h1 = 1 ∧ td M h2 = 1) ∨ (td M h1 + td M h2 = 3) := by
          rcases high_td_pd hC h8 hh1H with ⟨h1', _⟩ | ⟨h2', _⟩ <;>
            rcases high_td_pd hC h8 hh2H with ⟨h1'', _⟩ | ⟨h2'', _⟩ <;> omega
        rcases htd12_bd with ⟨ht1, ht2⟩ | hsum3
        · -- Both h1, h2 have td = 1: defv h1 = defv h2 = 4, |Z12| = |Z34| = 3!
          have hd1 : defv h1 = 4 := by dsimp [defv]; omega
          have hd2 : defv h2 = 4 := by dsimp [defv]; omega
          by_cases hint0 : (Z12 ∩ Z34).card = 0
          · have h21 := hsum_le21 S0; have := hdef_W v0 hv0W; omega
          · -- Z12 ∩ Z34 = {h3}, H = {h1, h2, h3}, |Rout| = 1, v2 ∈ Rout adds +2 to 21 ⇒ 23 > 21!
            have hint1 : (Z12 ∩ Z34).card = 1 := by omega
            obtain ⟨h3, hh3_eq⟩ := card_eq_one.mp hint1
            have hh3_int : h3 ∈ Z12 ∩ Z34 := hh3_eq ▸ mem_singleton_self h3
            have hhi_eq : high M = {h1, h2, h3} := (eq_of_subset_of_card_le
              (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hh1H, hh2H, (hZint h3 hh3_int).1⟩)
              (by rw [card_insert_of_notMem (by simp [hh12, (hZint h3 hh3_int).2.1.symm]), card_pair (hZint h3 hh3_int).2.2.symm]; omega)).symm
            have hv2_nS0 : v2 ∉ S0 := fun h => by
              rcases mem_union.mp h with h3' | hU
              · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
                · exact hv2v0 rfl
                · exact hv2h1 rfl
                · exact hv2h2 rfl
              · have hv2Z34 : v2 ∈ Z34 := (mem_union.mp hU).resolve_left hv2_nZ12
                have hv2H : v2 ∈ high M := by
                  have huc := used_card hc hA v2; have hsp := rd_add_ac hA v2
                  have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
                  have := (hZ34p v2 hv2Z34).2.2.1; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
                rw [hhi_eq] at hv2H; simp only [mem_insert, mem_singleton] at hv2H
                rcases hv2H with rfl | rfl | rfl
                · exact hv2h1 rfl
                · exact hv2h2 rfl
                · exact hv2_nZ12 (mem_inter.mp hh3_int).1
            have h21 := hsum_le21 (insert v2 S0); rw [sum_insert hv2_nS0] at h21
            have := hdef_W v0 hv0W; have := hdef_W v2 hv2W; omega
        · -- td h1 + td h2 = 3 ⇒ defv h1 + defv h2 = 7, |Z12| + |Z34| = 5!
          have hd12 : defv h1 + defv h2 = 7 := by
            rcases high_td_pd hC h8 hh1H with ⟨h1', _⟩ | ⟨h2', _⟩ <;>
              rcases high_td_pd hC h8 hh2H with ⟨h1'', _⟩ | ⟨h2'', _⟩ <;> dsimp [defv] <;> omega
          by_cases hint0 : (Z12 ∩ Z34).card = 0
          · -- |Z12 ∪ Z34| = 5, |S0| = 8, |Rout| = 1, ∑_{S0} defv ≥ 19!
            by_cases hv2S : v2 ∈ S0
            · -- v2 ∈ Z34 \ Z12 ⇒ v2 ∈ high M ⇒ H = {h1, h2, v2} ⇒ Z12 ∩ H = ∅ ⇒ v3 ∈ Rout ⇒ insert v3 S0 ≥ 22!
              have hv2Z34 : v2 ∈ Z34 := (mem_union.mp ((mem_union.mp hv2S).resolve_left (by simp [hv2v0, hv2h1, hv2h2]))).resolve_left hv2_nZ12
              have hv2H : v2 ∈ high M := by
                have huc := used_card hc hA v2; have hsp := rd_add_ac hA v2
                have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
                have := (hZ34p v2 hv2Z34).2.2.1; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
              have hhi_eq : high M = {h1, h2, v2} := (eq_of_subset_of_card_le
                (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hh1H, hh2H, hv2H⟩)
                (by rw [card_insert_of_notMem (by simp [hh12, hv2h1.symm]), card_pair hv2h2.symm]; omega)).symm
              have hv3_nS0 : v3 ∉ S0 := fun h => by
                rcases mem_union.mp h with h3' | hU
                · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
                  · exact hv3v0 rfl
                  · exact hv3h1 rfl
                  · exact hv3h2 rfl
                · have hv3Z12 : v3 ∈ Z12 := (mem_union.mp hU).resolve_right hv3_nZ34
                  have hv3H : v3 ∈ high M := by
                    have huc := used_card hc hA v3; have hsp := rd_add_ac hA v3
                    have hrv3 : rd M A v3 = 5 := (mem_filter.mp (hW hv3W)).2
                    have := (hZ12p v3 hv3Z12).2.2.1; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
                  rw [hhi_eq] at hv3H; simp only [mem_insert, mem_singleton] at hv3H
                  rcases hv3H with rfl | rfl | rfl
                  · exact hv3h1 rfl
                  · exact hv3h2 rfl
                  · exact hv2_nZ12 hv3Z12
              have hZU_ge11 : ∑ u ∈ Z12 ∪ Z34, defv u ≥ 11 := by
                rw [← add_sum_erase (Z12 ∪ Z34) defv (mem_union_right _ hv2Z34)]
                have h1' := hdef_hi v2 hv2H
                have h2' : ∑ u ∈ (Z12 ∪ Z34).erase v2, defv u ≥ 8 := by
                  calc _ ≥ ∑ _u ∈ (Z12 ∪ Z34).erase v2, 2 := sum_le_sum fun u hu => (mem_union.mp (mem_erase.mp hu).2).elim (hdef_Z12 u) (hdef_Z34 u)
                    _ = 2 * ((Z12 ∪ Z34).erase v2).card := by rw [sum_const, smul_eq_mul, mul_comm]
                    _ = 8 := by rw [card_erase_of_mem (mem_union_right _ hv2Z34)]; omega
                omega
              have h21 := hsum_le21 (insert v3 S0); rw [sum_insert hv3_nS0] at h21
              have := hdef_W v0 hv0W; have := hdef_W v3 hv3W; omega
            · -- v2 ∈ Rout! If v2 ∈ H then 19 + 3 = 22; else v2 ∉ H hits ≥ 3 of Y3 ⇒ 19 + 2 + 3 = 24!
              have hv2R : v2 ∈ Rout := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hv2S hv2_nY3⟩
              by_cases hv2H : v2 ∈ high M
              · have h21 := hsum_le21 (insert v2 S0); rw [sum_insert hv2S] at h21
                have := hdef_W v0 hv0W; have := hdef_hi v2 hv2H; omega
              · obtain ⟨_, hhit⟩ := hRout_W_hit_Y3 v2 hv2W hv2R hv2H (Or.inl hrem_12')
                have hdj_hit : Disjoint (insert v2 S0) (nb (remaining M A) v2 ∩ Y3) :=
                  disjoint_insert_left.mpr ⟨fun h => hv2_nY3 (mem_inter.mp h).2, hdj_S0Y3.mono_right inter_subset_right⟩
                have h21 := hsum_le21 (insert v2 S0 ∪ (nb (remaining M A) v2 ∩ Y3))
                rw [sum_union hdj_hit, sum_insert hv2S] at h21
                have hhit_def : ∑ y ∈ nb (remaining M A) v2 ∩ Y3, defv y ≥ (nb (remaining M A) v2 ∩ Y3).card := by
                  calc _ ≥ ∑ _y ∈ nb (remaining M A) v2 ∩ Y3, 1 := sum_le_sum fun y hy => hY3_hit_def1 v2 hv2R y hy
                    _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
                have := hdef_W v0 hv0W; have := hdef_W v2 hv2W; omega
          · -- (Z12 ∩ Z34).card = 1 ⇒ H = {h1, h2, h3}, |Rout| = 2, ∑_{S0} defv ≥ 18, v2 ∈ Rout \ H hits ≥ 2 of Y3 ⇒ 22 > 21!
            have hint1 : (Z12 ∩ Z34).card = 1 := by omega
            obtain ⟨h3, hh3_eq⟩ := card_eq_one.mp hint1
            have hh3_int : h3 ∈ Z12 ∩ Z34 := hh3_eq ▸ mem_singleton_self h3
            have hhi_eq : high M = {h1, h2, h3} := (eq_of_subset_of_card_le
              (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hh1H, hh2H, (hZint h3 hh3_int).1⟩)
              (by rw [card_insert_of_notMem (by simp [hh12, (hZint h3 hh3_int).2.1.symm]), card_pair (hZint h3 hh3_int).2.2.symm]; omega)).symm
            have hv2_nH : v2 ∉ high M := fun h => by
              rw [hhi_eq] at h; simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl
              · exact hv2h1 rfl
              · exact hv2h2 rfl
              · exact hv2_nZ12 (mem_inter.mp hh3_int).1
            have hv2_nS0 : v2 ∉ S0 := fun h => by
              rcases mem_union.mp h with h3' | hU
              · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
                · exact hv2v0 rfl
                · exact hv2h1 rfl
                · exact hv2h2 rfl
              · exact hZ_nh_notW v2 hU hv2_nH hv2W
            have hv2R : v2 ∈ Rout := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hv2_nS0 hv2_nY3⟩
            obtain ⟨_, hhit⟩ := hRout_W_hit_Y3 v2 hv2W hv2R hv2_nH (Or.inl hrem_12')
            have hdj_hit : Disjoint (insert v2 S0) (nb (remaining M A) v2 ∩ Y3) :=
              disjoint_insert_left.mpr ⟨fun h => hv2_nY3 (mem_inter.mp h).2, hdj_S0Y3.mono_right inter_subset_right⟩
            have h21 := hsum_le21 (insert v2 S0 ∪ (nb (remaining M A) v2 ∩ Y3))
            rw [sum_union hdj_hit, sum_insert hv2_nS0] at h21
            have hhit_def : ∑ y ∈ nb (remaining M A) v2 ∩ Y3, defv y ≥ (nb (remaining M A) v2 ∩ Y3).card := by
              calc _ ≥ ∑ _y ∈ nb (remaining M A) v2 ∩ Y3, 1 := sum_le_sum fun y hy => hY3_hit_def1 v2 hv2R y hy
                _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
            have := hdef_W v0 hv0W; have := hdef_W v2 hv2W; omega
      · -- === CASE 2: td h1 = td h2 = 2, so H = {v8, h1, h2}, |Z12| = |Z34| = 2! ===
        push Not at h12_td1
        have hh1_td2 : td M h1 = 2 := by rcases high_td_pd hC h8 hh1H with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hh2_td2 : td M h2 = 2 := by rcases high_td_pd hC h8 hh2H with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hv8_n1 : v8 ≠ h1 := fun h => h12_td1.1 (h ▸ hv8_td1)
        have hv8_n2 : v8 ≠ h2 := fun h => h12_td1.2 (h ▸ hv8_td1)
        have hhi_eq : high M = {v8, h1, h2} := (eq_of_subset_of_card_le
          (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hv8H, hh1H, hh2H⟩)
          (by rw [card_insert_of_notMem (by simp [hv8_n1, hv8_n2]), card_pair hh12]; omega)).symm
        have hdef_h1 : defv h1 = 3 := by dsimp [defv]; omega
        have hdef_h2 : defv h2 = 3 := by dsimp [defv]; omega
        have hZ12_2 : Z12.card = 2 := by omega
        have hZ34_2 : Z34.card = 2 := by omega
        have hZU_c := card_union_add_card_inter Z12 Z34
        -- Helper: when v8 ∉ Y3, nb(rem, h1) and nb(rem, h2) BOTH cover Rout, so every r ∈ Rout has pd M r ≥ 2 (defv r ≥ 1)!
        have hRout_def1 (hv8_nY3 : v8 ∉ Y3) : ∀ r ∈ Rout, ({h1, r} : B) ∈ remaining M A ∧ ({h2, r} : B) ∈ remaining M A ∧ 1 ≤ defv r := by
          have hY3_nH : ∀ y ∈ Y3, y ∉ high M := fun y hy hyH => by
            rw [hhi_eq] at hyH; simp only [mem_insert, mem_singleton] at hyH
            rcases hyH with rfl | rfl | rfl
            · exact hv8_nY3 hy
            · exact (mem_erase.mp (mem_erase.mp hy).2).1 rfl
            · exact (mem_erase.mp hy).1 rfl
          have hnb1_sub : nb (remaining M A) h1 ⊆ insert v0 ((Z34 \ Z12) ∪ Rout) := fun w hw => by
            by_cases hwv : w = v0
            · exact mem_insert.mpr (Or.inl hwv)
            · refine mem_insert.mpr (Or.inr ?_)
              by_cases hwZ34 : w ∈ Z34 \ Z12
              · exact mem_union_left _ hwZ34
              · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩)
                rcases mem_union.mp h with hwS0 | hwY3
                · rcases mem_union.mp hwS0 with h3 | hU
                  · simp only [mem_insert, mem_singleton] at h3
                    rcases h3 with rfl | rfl | rfl
                    · exact hwv rfl
                    · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hw)).1 rfl
                    · exact forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu1 hh2W hrem1 hrem2 (mem_nb.mp hw)
                  · rcases mem_union.mp hU with h1' | h2'
                    · exact (hZ12p w h1').2.2.2.2.2.1 (mem_nb.mp hw)
                    · by_cases hw12 : w ∈ Z12
                      · exact (hZ12p w hw12).2.2.2.2.2.1 (mem_nb.mp hw)
                      · exact hwZ34 (mem_sdiff.mpr ⟨h2', hw12⟩)
                · exact (hY3_no_hi w hwY3 (hY3_nH w hwY3)).1 (mem_nb.mp hw)
          have hnb2_sub : nb (remaining M A) h2 ⊆ insert v0 ((Z12 \ Z34) ∪ Rout) := fun w hw => by
            by_cases hwv : w = v0
            · exact mem_insert.mpr (Or.inl hwv)
            · refine mem_insert.mpr (Or.inr ?_)
              by_cases hwZ12 : w ∈ Z12 \ Z34
              · exact mem_union_left _ hwZ12
              · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩)
                rcases mem_union.mp h with hwS0 | hwY3
                · rcases mem_union.mp hwS0 with h3 | hU
                  · simp only [mem_insert, mem_singleton] at h3
                    rcases h3 with rfl | rfl | rfl
                    · exact hwv rfl
                    · exact forest_no_tri_v hC h8 hc hA hm hcard hW huv0_3 hu1 hh2W hrem1 hrem2 (by rw [pair_comm]; exact mem_nb.mp hw)
                    · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hw)).1 rfl
                  · rcases mem_union.mp hU with h1' | h2'
                    · by_cases hw34 : w ∈ Z34
                      · exact (hZ34p w hw34).2.2.2.2.2.1 (mem_nb.mp hw)
                      · exact hwZ12 (mem_sdiff.mpr ⟨h1', hw34⟩)
                    · exact (hZ34p w h2').2.2.2.2.2.1 (mem_nb.mp hw)
                · exact (hY3_no_hi w hwY3 (hY3_nH w hwY3)).2 (mem_nb.mp hw)
          -- Compute card of insert v0 ((Z34 \ Z12) ∪ Rout) = 1 + (2 - |Z12 ∩ Z34|) + (6 - (4 - |Z12 ∩ Z34|)) = 5!
          have hcard_rhs1 : (insert v0 ((Z34 \ Z12) ∪ Rout)).card = 5 := by
            have hdj1 : Disjoint (Z34 \ Z12) Rout := disjoint_left.mpr fun w h1' h2' =>
              (mem_sdiff.mp h2').2 (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_sdiff.mp h1').1)))
            have hv0_n : v0 ∉ (Z34 \ Z12) ∪ Rout := fun h => (mem_union.mp h).elim
              (fun h1' => (hZ34p v0 (mem_sdiff.mp h1').1).2.2.2.2.1 rfl)
              (fun h2' => (mem_sdiff.mp h2').2 (mem_union_left _ (mem_union_left _ (by simp))))
            have hsdiff := card_sdiff_add_card_inter Z34 Z12; rw [inter_comm] at hsdiff
            rw [card_insert_of_notMem hv0_n, card_union_of_disjoint hdj1]; omega
          have hcard_rhs2 : (insert v0 ((Z12 \ Z34) ∪ Rout)).card = 5 := by
            have hdj2 : Disjoint (Z12 \ Z34) Rout := disjoint_left.mpr fun w h1' h2' =>
              (mem_sdiff.mp h2').2 (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_sdiff.mp h1').1)))
            have hv0_n : v0 ∉ (Z12 \ Z34) ∪ Rout := fun h => (mem_union.mp h).elim
              (fun h1' => (hZ12p v0 (mem_sdiff.mp h1').1).2.2.2.2.1 rfl)
              (fun h2' => (mem_sdiff.mp h2').2 (mem_union_left _ (mem_union_left _ (by simp))))
            have hsdiff := card_sdiff_add_card_inter Z12 Z34
            rw [card_insert_of_notMem hv0_n, card_union_of_disjoint hdj2]; omega
          have hnb1_eq : nb (remaining M A) h1 = insert v0 ((Z34 \ Z12) ∪ Rout) := eq_of_subset_of_card_le hnb1_sub
            (by rw [hcard_rhs1, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) h1]; change 5 ≤ rd M A h1; omega)
          have hnb2_eq : nb (remaining M A) h2 = insert v0 ((Z12 \ Z34) ∪ Rout) := eq_of_subset_of_card_le hnb2_sub
            (by rw [hcard_rhs2, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) h2]; change 5 ≤ rd M A h2; omega)
          intro r hr
          have hr1 : ({h1, r} : B) ∈ remaining M A := mem_nb.mp (hnb1_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hr))
          have hr2 : ({h2, r} : B) ∈ remaining M A := mem_nb.mp (hnb2_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hr))
          have hpd2 : 2 ≤ pd M r := by
            change 2 ≤ PairDegree (Pairs M) r
            rw [← nb_card (E := Pairs M) (fun _ he => pair2 he) r]
            have h := card_le_card (show ({h1, h2} : B) ⊆ nb (Pairs M) r by
              simp only [insert_subset_iff, singleton_subset_iff, mem_nb]
              exact ⟨by rw [pair_comm]; exact (mem_sdiff.mp hr1).1, by rw [pair_comm]; exact (mem_sdiff.mp hr2).1⟩)
            rw [card_pair hh12] at h; exact h
          exact ⟨hr1, hr2, hdef_pd2 r hpd2⟩
        -- Split on where v8 lies: (a) v8 ∈ Z12 ∩ Z34, (b) v8 ∈ Y3, (c) v8 ∈ (Z12 ∪ Z34) \ (Z12 ∩ Z34), (d) v8 ∈ Rout!
        by_cases hv8_int : v8 ∈ Z12 ∩ Z34
        · -- Subcase 2a: v8 ∈ Z12 ∩ Z34, |Rout| = 3, v2 ∈ Rout \ H hits ≥ 1 of Y3 ⇒ ∑ defv ≥ 21!
          -- At equality 21 = 21: ac v0 = ac v2 = 0, ≥ 2 unhit y1, y2 ∈ Y3 have defv = 0 (pd ≤ 1) ⇒ nb(Pairs M) v8 misses ≥ 5 vertices (pd v8 ≤ 7 < 8)!
          have hZint_eq : Z12 ∩ Z34 = {v8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv8_int) (by rw [card_singleton]; omega)).symm
          have hZU_3 : (Z12 ∪ Z34).card = 3 := by rw [hZint_eq, card_singleton] at hZU_c; omega
          have hRout_3 : Rout.card = 3 := by omega
          have hv8_nY3 : v8 ∉ Y3 := fun h => disjoint_left.mp hdj_S0Y3 (mem_union_right _ (mem_union_left _ (mem_inter.mp hv8_int).1)) h
          have hR_all := hRout_def1 hv8_nY3
          have hZU_ge8 : ∑ u ∈ Z12 ∪ Z34, defv u ≥ 8 := by
            rw [← add_sum_erase (Z12 ∪ Z34) defv (mem_union_left _ (mem_inter.mp hv8_int).1)]
            have h2' : ∑ u ∈ (Z12 ∪ Z34).erase v8, defv u ≥ 4 := by
              calc _ ≥ ∑ _u ∈ (Z12 ∪ Z34).erase v8, 2 := sum_le_sum fun u hu => (mem_union.mp (mem_erase.mp hu).2).elim (hdef_Z12 u) (hdef_Z34 u)
                _ = 2 * ((Z12 ∪ Z34).erase v8).card := by rw [sum_const, smul_eq_mul, mul_comm]
                _ = 4 := by rw [card_erase_of_mem (mem_union_left _ (mem_inter.mp hv8_int).1), hZU_3]
            omega
          have hv2_nH : v2 ∉ high M := fun h => by
            rw [hhi_eq] at h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · exact hv2_nZ12 (mem_inter.mp hv8_int).1
            · exact hv2h1 rfl
            · exact hv2h2 rfl
          have hv2_nS0 : v2 ∉ S0 := fun h => by
            rcases mem_union.mp h with h3' | hU
            · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
              · exact hv2v0 rfl
              · exact hv2h1 rfl
              · exact hv2h2 rfl
            · exact hZ_nh_notW v2 hU hv2_nH hv2W
          have hv2R : v2 ∈ Rout := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hv2_nS0 hv2_nY3⟩
          obtain ⟨huv2_eq, hhit⟩ := hRout_W_hit_Y3 v2 hv2W hv2R hv2_nH (Or.inl hrem_12')
          -- Sum over S0 ∪ Rout ∪ Y3 = univ = 21:
          -- S0 ≥ 16, Rout ≥ 2 + 1 + 1 = 4, (nb(rem, v2) ∩ Y3) ≥ 1 ⇒ ≥ 21!
          have hdj_S0R : Disjoint S0 Rout := disjoint_left.mpr fun w h1' h2' => (mem_sdiff.mp h2').2 (mem_union_left _ h1')
          have hdj_RY3 : Disjoint Rout Y3 := disjoint_left.mpr fun w h1' h2' => (mem_sdiff.mp h1').2 (mem_union_right _ h2')
          have hu_all : S0 ∪ Rout ∪ Y3 = univ := by
            ext w; by_cases h1 : w ∈ S0 <;> by_cases h2 : w ∈ Y3 <;> simp [Rout, h1, h2]
          have hsum_all : (∑ u ∈ S0, defv u) + (∑ u ∈ Rout, defv u) + (∑ u ∈ Y3, defv u) = 21 := by
            rw [← hsum_def, ← hu_all, sum_union (disjoint_union_left.mpr ⟨hdj_S0Y3, hdj_RY3⟩), sum_union hdj_S0R]
          have hRout_ge4 : ∑ u ∈ Rout, defv u ≥ 4 := by
            rw [← add_sum_erase Rout defv hv2R]
            have hrest : ∑ u ∈ Rout.erase v2, defv u ≥ 2 := by
              calc _ ≥ ∑ _u ∈ Rout.erase v2, 1 := sum_le_sum fun u hu => (hR_all u (mem_erase.mp hu).2).2.2
                _ = (Rout.erase v2).card := by rw [sum_const, smul_eq_mul, mul_one]
                _ = 2 := by rw [card_erase_of_mem hv2R, hRout_3]
            have := hdef_W v2 hv2W; omega
          have hY3_ge : ∑ y ∈ Y3, defv y ≥ (nb (remaining M A) v2 ∩ Y3).card := by
            calc _ ≥ ∑ y ∈ nb (remaining M A) v2 ∩ Y3, defv y := sum_le_sum_of_subset inter_subset_right
              _ ≥ ∑ _y ∈ nb (remaining M A) v2 ∩ Y3, 1 := sum_le_sum fun y hy => hY3_hit_def1 v2 hv2R y hy
              _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
          have hdef_v0_2 : defv v0 = 2 := by have := hdef_W v0 hv0W; omega
          have hdef_v2_2 : defv v2 = 2 := by
            rw [← add_sum_erase Rout defv hv2R] at hsum_all
            have hrest : ∑ u ∈ Rout.erase v2, defv u ≥ 2 := by
              calc _ ≥ ∑ _u ∈ Rout.erase v2, 1 := sum_le_sum fun u hu => (hR_all u (mem_erase.mp hu).2).2.2
                _ = (Rout.erase v2).card := by rw [sum_const, smul_eq_mul, mul_one]
                _ = 2 := by rw [card_erase_of_mem hv2R, hRout_3]
            have := hdef_W v0 hv0W; have := hdef_W v2 hv2W; omega
          have hac_v0 : ac A v0 = 0 := by
            have huc := used_card hc hA v0; dsimp [defv] at hdef_v0_2; have := td_le_5 hC v0; omega
          have hac_v2 : ac A v2 = 0 := by
            have huc := used_card hc hA v2; rw [huv2_eq, huv0_3] at huc
            dsimp [defv] at hdef_v2_2; have := td_le_5 hC v2; omega
          have hY3_sum1 : ∑ y ∈ Y3, defv y = 1 := by have := hdef_W v0 hv0W; omega
          have hY3_hit1 : (nb (remaining M A) v2 ∩ Y3).card = 1 := by omega
          let Y_unhit := Y3 \ (nb (remaining M A) v2 ∩ Y3)
          have hYun_c : Y_unhit.card = 2 := by
            dsimp [Y_unhit]; rw [card_sdiff_of_subset inter_subset_right, hY3_c, hY3_hit1]
          have hYun_0 : ∀ y ∈ Y_unhit, defv y = 0 := fun y hy => by
            have hsp := sum_sdiff (inter_subset_right : nb (remaining M A) v2 ∩ Y3 ⊆ Y3) (f := defv)
            change (∑ u ∈ Y_unhit, defv u) + ∑ u ∈ nb (remaining M A) v2 ∩ Y3, defv u = ∑ u ∈ Y3, defv u at hsp
            have hge1 : 1 ≤ ∑ u ∈ nb (remaining M A) v2 ∩ Y3, defv u := by
              calc 1 = (nb (remaining M A) v2 ∩ Y3).card := hY3_hit1.symm
                _ = ∑ _u ∈ nb (remaining M A) v2 ∩ Y3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                _ ≤ _ := sum_le_sum fun u hu => hY3_hit_def1 v2 hv2R u hu
            have h0 : ∑ u ∈ Y_unhit, defv u = 0 := by omega
            exact Nat.eq_zero_of_le_zero ((single_le_sum (f := defv) (fun _ _ => Nat.zero_le _) hy).trans (le_of_eq h0))
          -- nb(Pairs M) v8 misses {v8, v0, v2} ∪ Y_unhit (size 5) ⇒ pd M v8 ≤ 7 < 8!
          have hmiss : Disjoint (nb (Pairs M) v8) (({v8, v0, v2} : B) ∪ Y_unhit) :=
            disjoint_left.mpr fun y hyP hyM => by
              rcases mem_union.mp hyM with h3 | hY
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with hy8 | hy0 | hy2
                · rw [hy8] at hyP; exact not_self_nb v8 hyP
                · rw [hy0] at hyP
                  have hrem_08 : ({v0, v8} : B) ∈ remaining M A := by
                    refine mem_sdiff.mpr ⟨by rw [pair_comm]; exact mem_nb.mp hyP, fun himg => ?_⟩
                    obtain ⟨p, hpA, hp1⟩ := mem_image.mp himg
                    have hp_ai : p ∈ ai A v0 := mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩
                    have := card_pos.mpr ⟨p, hp_ai⟩; change 0 < ac A v0 at this; omega
                  exact (hZ12p v8 (mem_inter.mp hv8_int).1).2.2.2.1 (mem_nb.mpr hrem_08)
                · rw [hy2] at hyP
                  have hrem_28 : ({v2, v8} : B) ∈ remaining M A := by
                    refine mem_sdiff.mpr ⟨by rw [pair_comm]; exact mem_nb.mp hyP, fun himg => ?_⟩
                    obtain ⟨p, hpA, hp1⟩ := mem_image.mp himg
                    have hp_ai : p ∈ ai A v2 := mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩
                    have := card_pos.mpr ⟨p, hp_ai⟩; change 0 < ac A v2 at this; omega
                  have hcov := no_add hA hm hcard (mem_sdiff.mp hrem_28).1 (mem_sdiff.mp hrem_28).2
                  have hsub8 : used c A v2 ⊆ used c A v8 := huv2_eq ▸ (hZ12p v8 (mem_inter.mp hv8_int).1).2.1
                  have hu8 : used c A v8 = univ := by rw [← union_eq_right.mpr hsub8, hcov]
                  have hc7 : (used c A v8).card = 7 := by rw [hu8, card_univ, Fintype.card_fin]
                  have := load_bound_nine hC h8 hc hA v8; have := (hZ12p v8 (mem_inter.mp hv8_int).1).1; omega
              · have hd0 := hYun_0 y hY; dsimp [defv] at hd0
                have hp1 : pd M y ≤ 1 := by have := d_bound hC y; have := td_le_5 hC y; omega
                have hv0_nb : v0 ∈ nb (Pairs M) y := mem_nb.mpr (by rw [pair_comm]; exact (mem_sdiff.mp (mem_nb.mp (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hY).1).2).2)).1)
                have hv8_nb : v8 ∈ nb (Pairs M) y := mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyP)
                have hv80 : v8 ≠ v0 := fun h => hv0_nh (h ▸ hv8H)
                have hc2 : 2 ≤ (nb (Pairs M) y).card := by
                  have h := card_le_card (insert_subset_iff.mpr ⟨hv8_nb, singleton_subset_iff.mpr hv0_nb⟩)
                  rw [card_pair hv80] at h; exact h
                rw [nb_card (E := Pairs M) (fun _ he => pair2 he) y] at hc2
                change 2 ≤ pd M y at hc2; omega
          have hdj_3Y : Disjoint ({v8, v0, v2} : B) Y_unhit := disjoint_left.mpr fun u hu1 hu2 => by
            have huY3 : u ∈ Y3 := (mem_sdiff.mp hu2).1
            simp only [mem_insert, mem_singleton] at hu1
            rcases hu1 with rfl | rfl | rfl
            · exact hv8_nY3 huY3
            · exact disjoint_left.mp hdj_S0Y3 (mem_union_left _ (by simp)) huY3
            · exact hv2_nY3 huY3
          have hv80 : v8 ≠ v0 := fun h => hv0_nh (h ▸ hv8H)
          have hv82 : v8 ≠ v2 := fun h => hv2_nH (h ▸ hv8H)
          have hcard_miss : (({v8, v0, v2} : B) ∪ Y_unhit).card = 5 := by
            rw [card_union_of_disjoint hdj_3Y, card_insert_of_notMem (by simp [hv80, hv82]), card_pair hv2v0.symm, hYun_c]
          have hle12 := card_le_univ (nb (Pairs M) v8 ∪ (({v8, v0, v2} : B) ∪ Y_unhit))
          rw [card_union_of_disjoint hmiss, nb_card (E := Pairs M) (fun _ he => pair2 he) v8, show PairDegree (Pairs M) v8 = 8 from hv8_pd8, hcard_miss, Fintype.card_fin] at hle12; omega
        · -- Z12 ∩ Z34 = ∅ ⇒ |Z12 ∪ Z34| = 4, |S0| = 7, |Rout| = 2!
          have hZint0 : (Z12 ∩ Z34).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz => by
            have hzH := (hZint z hz).1; rw [hhi_eq] at hzH; simp only [mem_insert, mem_singleton] at hzH
            rcases hzH with rfl | rfl | rfl
            · exact hv8_int hz
            · exact (hZint z hz).2.1 rfl
            · exact (hZint z hz).2.2 rfl)
          have hZU_4 : (Z12 ∪ Z34).card = 4 := by omega
          have hRout_2 : Rout.card = 2 := by omega
          have hZU_ge8 : ∑ u ∈ Z12 ∪ Z34, defv u ≥ 8 := by
            calc _ ≥ ∑ _u ∈ Z12 ∪ Z34, 2 := sum_le_sum fun u hu => (mem_union.mp hu).elim (hdef_Z12 u) (hdef_Z34 u)
              _ = 8 := by rw [sum_const, smul_eq_mul, hZU_4]
          have hdj_S0R : Disjoint S0 Rout := disjoint_left.mpr fun w h1' h2' => (mem_sdiff.mp h2').2 (mem_union_left _ h1')
          by_cases hv8Y : v8 ∈ Y3
          · -- Subcase 2d: v8 ∈ Y3 ⇒ S0(≥16) + v8(4) + v2(∈ Rout, ≥2) = 22 > 21!
            have hv2_nH : v2 ∉ high M := fun h => by
              rw [hhi_eq] at h; simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl
              · exact hv2_nY3 hv8Y
              · exact hv2h1 rfl
              · exact hv2h2 rfl
            have hv2_nS0 : v2 ∉ S0 := fun h => by
              rcases mem_union.mp h with h3' | hU
              · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
                · exact hv2v0 rfl
                · exact hv2h1 rfl
                · exact hv2h2 rfl
              · exact hZ_nh_notW v2 hU hv2_nH hv2W
            have h21 := hsum_le21 (insert v8 (insert v2 S0))
            have hv8_nS0 : v8 ∉ S0 := fun h => disjoint_left.mp hdj_S0Y3 h hv8Y
            have hv8_ne2 : v8 ≠ v2 := fun h => hv2_nY3 (h ▸ hv8Y)
            rw [sum_insert (by simp [hv8_ne2, hv8_nS0]), sum_insert hv2_nS0] at h21
            have := hdef_W v0 hv0W; have := hdef_W v2 hv2W; omega
          · have hR_all := hRout_def1 hv8Y
            by_cases hv8U : v8 ∈ Z12 ∪ Z34
            · -- Subcase 2c: v8 ∈ Z12 ∪ Z34 ⇒ ∑_{Z12 ∪ Z34} defv ≥ 10, ∑_{S0} defv ≥ 18!
              -- The non-v8 side's 2nd hard neighbor lies in Rout \ H and hits ≥ 2 of Y3 ⇒ 18 + 2 + 1 + 2 = 23 > 21!
              have hZU_ge10 : ∑ u ∈ Z12 ∪ Z34, defv u ≥ 10 := by
                rw [← add_sum_erase (Z12 ∪ Z34) defv hv8U]
                have h2' : ∑ u ∈ (Z12 ∪ Z34).erase v8, defv u ≥ 6 := by
                  calc _ ≥ ∑ _u ∈ (Z12 ∪ Z34).erase v8, 2 := sum_le_sum fun u hu => (mem_union.mp (mem_erase.mp hu).2).elim (hdef_Z12 u) (hdef_Z34 u)
                    _ = 2 * ((Z12 ∪ Z34).erase v8).card := by rw [sum_const, smul_eq_mul, mul_comm]
                    _ = 6 := by rw [card_erase_of_mem hv8U, hZU_4]
                omega
              have hkill_u (u : V) (huW : u ∈ W) (huR : u ∈ Rout) (hu_nH : u ∉ high M)
                  (hrem_hu : ({h1, u} : B) ∈ remaining M A ∨ ({h2, u} : B) ∈ remaining M A) : False := by
                obtain ⟨_, hhit⟩ := hRout_W_hit_Y3 u huW huR hu_nH hrem_hu
                have hdj_RY3 : Disjoint Rout Y3 := disjoint_left.mpr fun w h1' h2' => (mem_sdiff.mp h1').2 (mem_union_right _ h2')
                have h21 := hsum_le21 (S0 ∪ Rout ∪ (nb (remaining M A) u ∩ Y3))
                rw [sum_union (disjoint_union_left.mpr ⟨hdj_S0Y3.mono_right inter_subset_right, hdj_RY3.mono_right inter_subset_right⟩),
                    sum_union hdj_S0R] at h21
                have hR_ge3 : ∑ r ∈ Rout, defv r ≥ 3 := by
                  rw [← add_sum_erase Rout defv huR]
                  have h1' : ∑ r ∈ Rout.erase u, defv r ≥ 1 := by
                    calc _ ≥ ∑ _r ∈ Rout.erase u, 1 := sum_le_sum fun r hr => (hR_all r (mem_erase.mp hr).2).2.2
                      _ = 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem huR, hRout_2]
                  have := hdef_W u huW; omega
                have hY_ge2 : ∑ y ∈ nb (remaining M A) u ∩ Y3, defv y ≥ 2 := by
                  calc _ ≥ ∑ _y ∈ nb (remaining M A) u ∩ Y3, 1 := sum_le_sum fun y hy => hY3_hit_def1 u huR y hy
                    _ = (nb (remaining M A) u ∩ Y3).card := by rw [sum_const, smul_eq_mul, mul_one]
                    _ ≥ 2 := by omega
                have := hdef_W v0 hv0W; omega
              rcases mem_union.mp hv8U with hv8_12 | hv8_34
              · -- v8 ∈ Z12 ⇒ v2 ∉ Z34, v2 ∈ Rout \ H!
                have hv2_nH : v2 ∉ high M := fun h => by
                  rw [hhi_eq] at h; simp only [mem_insert, mem_singleton] at h
                  rcases h with rfl | rfl | rfl <;> [exact hv2_nZ12 hv8_12; exact hv2h1 rfl; exact hv2h2 rfl]
                have hv2_nS0 : v2 ∉ S0 := fun h => by
                  rcases mem_union.mp h with h3' | hU
                  · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
                    · exact hv2v0 rfl
                    · exact hv2h1 rfl
                    · exact hv2h2 rfl
                  · exact hZ_nh_notW v2 hU hv2_nH hv2W
                exact hkill_u v2 hv2W (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hv2_nS0 hv2_nY3⟩) hv2_nH (Or.inl hrem_12')
              · -- v8 ∈ Z34 ⇒ v3 ∉ Z12, v3 ∈ Rout \ H!
                have hv3_nH : v3 ∉ high M := fun h => by
                  rw [hhi_eq] at h; simp only [mem_insert, mem_singleton] at h
                  rcases h with rfl | rfl | rfl <;> [exact hv3_nZ34 hv8_34; exact hv3h1 rfl; exact hv3h2 rfl]
                have hv3_nS0 : v3 ∉ S0 := fun h => by
                  rcases mem_union.mp h with h3' | hU
                  · simp only [mem_insert, mem_singleton] at h3'; rcases h3' with rfl | rfl | rfl
                    · exact hv3v0 rfl
                    · exact hv3h1 rfl
                    · exact hv3h2 rfl
                  · exact hZ_nh_notW v3 hU hv3_nH hv3W
                exact hkill_u v3 hv3W (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hv3_nS0 hv3_nY3⟩) hv3_nH (Or.inr hrem_23')
            · -- Subcase 2b: v8 ∈ Rout! ∑_{S0} defv ≥ 16, ∑_{Rout} defv ≥ 4 + 1 = 5 ⇒ sum = 21!
              -- At equality 21 = 21: defv v0 = 2 (ac A v0 = 0), ALL 3 of Y3 have defv = 0 (pd ≤ 1),
              -- and {v0, v8} ∉ Pairs M (v8 ∈ Rout ⇒ v8 ∉ nb(rem, v0), ac A v0 = 0),
              -- so nb(Pairs M) v8 misses {v8, v0} ∪ Y3 (size 5) ⇒ pd M v8 ≤ 7 < 8!
              have hv8_nS0 : v8 ∉ S0 := fun h => by
                rcases mem_union.mp h with h3' | hU
                · simp only [mem_insert, mem_singleton] at h3'
                  rcases h3' with rfl | rfl | rfl <;> [exact hv0_nh hv8H; exact hv8_n1 rfl; exact hv8_n2 rfl]
                · exact hv8U hU
              have hv8R : v8 ∈ Rout := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hv8_nS0 hv8Y⟩
              have hdj_RY3 : Disjoint Rout Y3 := disjoint_left.mpr fun w h1' h2' => (mem_sdiff.mp h1').2 (mem_union_right _ h2')
              have hu_all : S0 ∪ Rout ∪ Y3 = univ := by
                ext w; by_cases h1 : w ∈ S0 <;> by_cases h2 : w ∈ Y3 <;> simp [Rout, h1, h2]
              have hsum_all : (∑ u ∈ S0, defv u) + (∑ u ∈ Rout, defv u) + (∑ u ∈ Y3, defv u) = 21 := by
                rw [← hsum_def, ← hu_all, sum_union (disjoint_union_left.mpr ⟨hdj_S0Y3, hdj_RY3⟩), sum_union hdj_S0R]
              have hRout_ge5 : ∑ u ∈ Rout, defv u ≥ 5 := by
                rw [← add_sum_erase Rout defv hv8R]
                have h1' : ∑ u ∈ Rout.erase v8, defv u ≥ 1 := by
                  calc _ ≥ ∑ _u ∈ Rout.erase v8, 1 := sum_le_sum fun u hu => (hR_all u (mem_erase.mp hu).2).2.2
                    _ = 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hv8R, hRout_2]
                omega
              have hdef_v0_2 : defv v0 = 2 := by have := hdef_W v0 hv0W; omega
              have hac_v0 : ac A v0 = 0 := by
                have huc := used_card hc hA v0; dsimp [defv] at hdef_v0_2; have := td_le_5 hC v0; omega
              have hY3_0 : ∀ y ∈ Y3, defv y = 0 := fun y hy => by
                have h0 : ∑ u ∈ Y3, defv u = 0 := by have := hdef_W v0 hv0W; omega
                exact Nat.eq_zero_of_le_zero ((single_le_sum (f := defv) (fun _ _ => Nat.zero_le _) hy).trans (le_of_eq h0))
              have hmiss : Disjoint (nb (Pairs M) v8) (({v8, v0} : B) ∪ Y3) :=
                disjoint_left.mpr fun y hyP hyM => by
                  rcases mem_union.mp hyM with h2 | hY
                  · simp only [mem_insert, mem_singleton] at h2
                    rcases h2 with hy8 | hy0
                    · rw [hy8] at hyP; exact not_self_nb v8 hyP
                    · rw [hy0] at hyP
                      have hrem_08 : ({v0, v8} : B) ∈ remaining M A := by
                        refine mem_sdiff.mpr ⟨by rw [pair_comm]; exact mem_nb.mp hyP, fun himg => ?_⟩
                        obtain ⟨p, hpA, hp1⟩ := mem_image.mp himg
                        have hp_ai : p ∈ ai A v0 := mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩
                        have := card_pos.mpr ⟨p, hp_ai⟩; change 0 < ac A v0 at this; omega
                      exact hv8Y (mem_erase.mpr ⟨hv8_n2, mem_erase.mpr ⟨hv8_n1, mem_nb.mpr hrem_08⟩⟩)
                  · have hd0 := hY3_0 y hY; dsimp [defv] at hd0
                    have hp1 : pd M y ≤ 1 := by have := d_bound hC y; have := td_le_5 hC y; omega
                    have hv0_nb : v0 ∈ nb (Pairs M) y := mem_nb.mpr (by rw [pair_comm]; exact (mem_sdiff.mp (mem_nb.mp (mem_erase.mp (mem_erase.mp hY).2).2)).1)
                    have hv8_nb : v8 ∈ nb (Pairs M) y := mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyP)
                    have hv80 : v8 ≠ v0 := fun h => hv0_nh (h ▸ hv8H)
                    have hc2 : 2 ≤ (nb (Pairs M) y).card := by
                      have h := card_le_card (insert_subset_iff.mpr ⟨hv8_nb, singleton_subset_iff.mpr hv0_nb⟩)
                      rw [card_pair hv80] at h; exact h
                    rw [nb_card (E := Pairs M) (fun _ he => pair2 he) y] at hc2
                    change 2 ≤ pd M y at hc2; omega
              have hdj_2Y : Disjoint ({v8, v0} : B) Y3 := disjoint_left.mpr fun u hu1 hu2 => by
                simp only [mem_insert, mem_singleton] at hu1
                rcases hu1 with rfl | rfl
                · exact hv8Y hu2
                · exact disjoint_left.mp hdj_S0Y3 (mem_union_left _ (by simp)) hu2
              have hv80 : v8 ≠ v0 := fun h => hv0_nh (h ▸ hv8H)
              have hcard_miss : (({v8, v0} : B) ∪ Y3).card = 5 := by
                rw [card_union_of_disjoint hdj_2Y, card_pair hv80, hY3_c]
              have hle12 := card_le_univ (nb (Pairs M) v8 ∪ (({v8, v0} : B) ∪ Y3))
              rw [card_union_of_disjoint hmiss, nb_card (E := Pairs M) (fun _ he => pair2 he) v8, show PairDegree (Pairs M) v8 = 8 from hv8_pd8, hcard_miss, Fintype.card_fin] at hle12; omega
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


theorem t1314_leaf_solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro L M hC _hfit h8 hex8 h13 hne4 c hc hpaired
  change (Triples M).card = 13 at h13
  change (high M).card ≠ 4 at hne4
  have hle5 := (t1314_high_le hC h8 hex8 (by omega)).1
  by_cases h5 : (high M).card = 5
  · exact cert_13_hi5 hC h8 hex8 h13 h5 hc hpaired
  · exact cert_13_hi3 hC h8 hex8 h13 (by omega) hc hpaired


end E19SevenPairedAbsorption

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  E19SevenPairedAbsorption.t1314_leaf_solution
