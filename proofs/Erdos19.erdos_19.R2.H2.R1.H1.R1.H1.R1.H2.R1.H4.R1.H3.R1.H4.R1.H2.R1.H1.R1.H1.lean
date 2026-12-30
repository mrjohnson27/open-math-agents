import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Seven-coloring the large blocks of a dense quad frame. -/

open private Point Block Space large pairDegree largeDegree quadDegree QuadFrame QuadCore
  QuadFrame.vertexBudget QuadFrame.hasQuad QuadFrame.maxSize QuadFrame.minSize QuadFrame.linear
  QuadFrame.budget QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open E19QuadTight
open private good sum_inter_incidences Pairs Triples PairDegree pd td from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19QuadDense
open Finset
open scoped Classical

private abbrev Proper {T : Space} {k : ℕ} (c : T → Fin k) :=
  ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b

private abbrev deg (T : Space) (v : Point) := (T.filter fun a => v ∈ a).card

private abbrev tri (L : Space) (Q : Block) := (large L).erase Q

private theorem large_eq_insert {L : Space} {Q : Block} (hQL : Q ∈ L) (hQ : Q.card = 4) :
    insert Q (tri L Q) = large L :=
  insert_erase (mem_filter.mpr ⟨hQL, by omega⟩)

private theorem deg_insert {T : Space} {Q : Block} (hQ : Q ∉ T) (v : Point) :
    deg (insert Q T) v = deg T v + if v ∈ Q then 1 else 0 := by
  by_cases h : v ∈ Q
  · rw [deg,filter_insert, if_pos h, if_pos h, card_insert_of_notMem (fun e => hQ (mem_filter.mp e).1)]
  · rw [deg,filter_insert, if_neg h, if_neg h, Nat.add_zero]

private theorem same_pair_of_good {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    {v : Point} (hv : v ∈ good M) :
    (L.filter fun b => b.card = 2 ∧ v ∈ b) = (M.filter fun b => b.card = 2 ∧ v ∈ b) ∧
      largeDegree L v = 3 ∧ quadDegree L v = 0 := by
  have hvg : pairDegree M v = 5 ∧ largeDegree M v = 3 := by
    simpa only [good, pd, td, Pairs, Triples, PairDegree, filter_filter, mem_filter, mem_univ,
      true_and, pairDegree, largeDegree] using hv
  have hp : pairDegree M v ≤ pairDegree L v :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have ht : largeDegree M v ≤ largeDegree L v :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have he := QuadFrame.vertexBudget hL v
  refine ⟨(eq_of_subset_of_card_le (filter_subset_filter _ (QuadCore.subset hM)) ?_).symm, by omega, by omega⟩
  change pairDegree L v ≤ pairDegree M v
  omega

private structure Dense (T : Space) (Q : Block) : Prop where
  quad : Q.card = 4
  count : T.card = 11 ∨ T.card = 12
  triple : ∀ a ∈ T, a.card = 3
  linear : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1
  meet : ∀ a ∈ T, (a ∩ Q).card ≤ 1
  outside : ∀ v ∉ Q, deg T v = 3
  inside : ∀ v ∈ Q, 2 ≤ deg T v ∧ deg T v ≤ 4

set_option maxHeartbeats 600000 in
private theorem dense_of_frame {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 5) (hg : (good M).card = 8)
    (hq : (L.filter fun b => b.card = 4).card = 1) (hn : 12 ≤ (large L).card) :
    ∃ Q ∈ L, Q.card = 4 ∧ Dense (tri L Q) Q := by
  obtain ⟨Q, hQL, hQ⟩ := QuadFrame.hasQuad hL
  let T := tri L Q
  have hf : L.filter (fun b => b.card = 4) = {Q} :=
    eq_of_subset_of_card_le (by simp [hQL,hQ]) (by rw [hq,card_singleton]) |>.symm
  have hdis : Disjoint (good M) Q := disjoint_left.mpr (by
    intro v hvg hvQ
    have h0 := (same_pair_of_good hL hM hvg).2.2
    exact (Nat.ne_of_gt (card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL,hQ,hvQ⟩⟩)) h0)
  have hall : good M ∪ Q = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hdis,hg,hQ,card_univ,Fintype.card_fin]
  have hgood (v : Point) (hv : v ∉ Q) : v ∈ good M :=
    (mem_union.mp (hall.symm ▸ mem_univ v)).resolve_right hv
  have hpair (v : Point) : pairDegree L v ≤ 5 := by
    apply le_trans (card_le_card (t := M.filter fun b => b.card = 2 ∧ v ∈ b) ?_) (hd v)
    intro a ha
    obtain ⟨haL, ha2, hav⟩ := mem_filter.mp ha
    have hsub : ¬ a ⊆ Q := by
      intro hh
      have hi : a ∩ Q = a := inter_eq_left.mpr hh
      have hl := QuadFrame.linear hL a haL Q hQL (fun e => by rw [e,hQ] at ha2; omega)
      rw [hi,ha2] at hl
      omega
    obtain ⟨w, hwa, hwQ⟩ := not_subset.mp hsub
    have he := (same_pair_of_good hL hM (hgood w hwQ)).1
    have hwaL : a ∈ L.filter (fun b => b.card = 2 ∧ w ∈ b) :=
      mem_filter.mpr ⟨haL,ha2,hwa⟩
    have hwaM : a ∈ M.filter (fun b => b.card = 2 ∧ w ∈ b) := he ▸ hwaL
    exact mem_filter.mpr ⟨(mem_filter.mp hwaM).1,ha2,hav⟩
  have htree (a : Block) (ha : a ∈ T) : a ∈ L ∧ a.card = 3 ∧ (a ∩ Q).card ≤ 1 := by
    obtain ⟨hne, hla⟩ := mem_erase.mp ha
    obtain ⟨haL, h3⟩ := mem_filter.mp hla
    have h4 := QuadFrame.maxSize hL _ haL
    have hne4 : a.card ≠ 4 := fun eq => hne (by
      have hh : a ∈ L.filter (fun b => b.card = 4) := mem_filter.mpr ⟨haL,eq⟩
      simpa [hf] using hh)
    exact ⟨haL, by omega, QuadFrame.linear hL _ haL _ hQL hne⟩
  have hdeg (v : Point) : largeDegree L v = deg T v + if v ∈ Q then 1 else 0 := by
    have he : largeDegree L v = deg (large L) v := by simp only [large,deg,filter_filter]
    rw [he, ← large_eq_insert hQL hQ]
    exact deg_insert (T := T) (notMem_erase _ _) v
  refine ⟨Q,hQL,hQ,hQ,?_,fun a ha => (htree a ha).2.1,
    fun a ha b hb hn => QuadFrame.linear hL a (htree a ha).1 b (htree b hb).1 hn,
    fun a ha => (htree a ha).2.2,?_,?_⟩
  · have hqmem : Q ∈ large L := mem_filter.mpr ⟨hQL,by omega⟩
    have hcard : (tri L Q).card + 1 = (large L).card := card_erase_add_one hqmem
    have hb := QuadFrame.budget hL
    omega
  · intro v hv
    have he := (same_pair_of_good hL hM (hgood v hv)).2.1
    simpa [he,hv,eq_comm] using hdeg v
  · intro v hv
    have he : quadDegree L v = 1 := by
      have hfilter : L.filter (fun b => b.card = 4 ∧ v ∈ b) =
          (L.filter fun b => b.card = 4).filter fun b => v ∈ b := by simp [filter_filter]
      change (L.filter (fun b => b.card = 4 ∧ v ∈ b)).card = 1
      rw [hfilter,hf,filter_singleton,if_pos hv,card_singleton]
    have hb := QuadFrame.vertexBudget hL v
    have hp := hpair v
    have hi := hdeg v
    simp only [hv, if_true] at hi
    change largeDegree L v = deg (tri L Q) v + 1 at hi
    omega

private theorem deg_erase {T : Space} {a : Block} (ha : a ∈ T) (v : Point) :
    deg (T.erase a) v + (if v ∈ a then 1 else 0) = deg T v := by
  rw [← deg_insert (notMem_erase a T), insert_erase ha]

private theorem quad_sum {T : Space} {Q : Block} (h : Dense T Q) :
    (∑ v ∈ Q, deg T v) + 24 = 3 * T.card := by
  have hAll : ∑ v : Point, deg T v = 3 * T.card := by
    rw [← sum_inter_incidences T univ (fun a : Block => a)]
    simp only [inter_univ]
    rw [sum_congr rfl h.triple]
    simp [mul_comm]
  have hOut : ∑ v ∈ (univ : Finset Point) \ Q, deg T v = 24 := by
    rw [sum_congr rfl (fun v hv => h.outside v (mem_sdiff.mp hv).2)]
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, h.quad]
  have hpart := sum_sdiff (f := deg T) (subset_univ Q)
  omega

private theorem sum_quad_count {T : Space} {Q : Block} (h : Dense T Q) :
    (T.filter fun a => (a ∩ Q).Nonempty).card + 24 = 3 * T.card := by
  have hs := quad_sum h
  rw [← sum_inter_incidences T Q (fun a : Block => a)] at hs
  have heq : (T.filter fun a => (a ∩ Q).Nonempty).card = ∑ a ∈ T, (a ∩ Q).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro a ha
    have hb := h.meet a ha
    by_cases he : (a ∩ Q).Nonempty
    · have hc := card_pos.mpr he
      simp [he, show (a ∩ Q).card = 1 by omega]
    · simp [not_nonempty_iff_eq_empty.mp he]
  simpa only [id_eq, ← heq] using hs

private abbrev clashes (T : Space) (a : Block) := T.filter fun b => b ≠ a ∧ (a ∩ b).Nonempty

private theorem clashes_le_sum {T : Space} {a : Block} :
    (clashes T a).card ≤ ∑ v ∈ a, deg (T.erase a) v := by
  apply le_trans (card_le_card (t := a.biUnion (fun v => (T.erase a).filter fun b => v ∈ b)) ?_)
    card_biUnion_le
  intro b hb
  obtain ⟨hbT, hba, v, hv⟩ := mem_filter.mp hb
  obtain ⟨hva,hvb⟩ := mem_inter.mp hv
  exact mem_biUnion.mpr ⟨v,hva,mem_filter.mpr ⟨mem_erase.mpr ⟨hba,hbT⟩,hvb⟩⟩

private theorem color_of_deg (T : Space)
    (h : ∀ S ⊆ T, S.Nonempty → ∃ a ∈ S, (clashes S a).card < 6) :
    ∃ c : T → Fin 6, Proper c := by
  classical
  revert h
  refine Finset.strongInductionOn T ?_
  intro T ih h
  by_cases he : T.Nonempty
  · obtain ⟨a,ha,hdeg⟩ := h T (Subset.refl _) he
    let U := T.erase a
    obtain ⟨c,hc⟩ := ih U (erase_ssubset ha)
      (fun S hS hN => h S (hS.trans (erase_subset a T)) hN)
    let bad := (clashes T a).attach.image fun B =>
      c ⟨B.val, mem_erase.mpr ⟨(mem_filter.mp B.property).2.1,(mem_filter.mp B.property).1⟩⟩
    have hbad : bad.card < (univ : Finset (Fin 6)).card := by
      rw [card_univ,Fintype.card_fin]
      exact (card_image_le : bad.card ≤ (clashes T a).attach.card).trans_lt (by simpa using hdeg)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hbad
    let f (b : T) : Fin 6 := if hb : b.val = a then i else c ⟨b.val,mem_erase.mpr ⟨hb,b.property⟩⟩
    have fresh (b : T) (hb : b.val ≠ a) (hm : (a ∩ b.val).Nonempty) : f b ≠ i := by
      intro heq
      apply hi
      refine mem_image.mpr ⟨⟨b.val,mem_filter.mpr ⟨b.property,hb,hm⟩⟩,mem_attach _ _,?_⟩
      simpa [f,hb] using heq
    refine ⟨f,?_⟩
    intro b e hbe hm
    have hn : b.val ≠ e.val := fun eq => hbe (Subtype.ext eq)
    by_cases hb : b.val = a
    · have he' : e.val ≠ a := fun eq => hn (hb.trans eq.symm)
      have hm' : (a ∩ e.val).Nonempty := hb ▸ hm
      simpa [f,hb] using (fresh e he' hm').symm
    · by_cases he' : e.val = a
      · have hm' : (a ∩ b.val).Nonempty := by simpa [he', inter_comm] using hm
        simpa [f,he'] using fresh b hb hm'
      · simpa [f,hb,he'] using
          hc ⟨b.val,mem_erase.mpr ⟨hb,b.property⟩⟩
            ⟨e.val,mem_erase.mpr ⟨he',e.property⟩⟩ (fun eq => hn (congrArg (fun x : U => x.val) eq)) hm
  · exact ⟨fun _ => 0, fun a => (he ⟨a.val,a.property⟩).elim⟩

private theorem sum_base {Q : Block} (hQ : Q.card = 4) (d : Point → ℕ)
    (hd : ∀ v ∈ Q, 2 ≤ d v) (S : Block) (hS : S ⊆ Q) :
    (∑ v ∈ S, d v) + 2 * (4 - S.card) ≤ ∑ v ∈ Q, d v := by
  have hh : ∑ _v ∈ Q \ S, 2 ≤ ∑ v ∈ Q \ S, d v :=
    sum_le_sum (fun v hv => hd v (mem_sdiff.mp hv).1)
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset hS,hQ] at hh
  have he := sum_sdiff (f := d) hS
  omega

/-- With eleven triples, at most five can have six conflicts. -/
private theorem small_coloring {T : Space} {Q : Block} (h : Dense T Q) (ht : T.card = 11) :
    ∃ c : T → Fin 6, Proper c := by
  have hsum : ∑ v ∈ Q, deg T v = 9 := by have := quad_sum h; omega
  have hbound (v : Point) : deg T v ≤ 3 := by
    by_cases hv : v ∈ Q
    · have hh := sum_base h.quad (deg T) (fun x hx => (h.inside x hx).1)
          {v} (singleton_subset_iff.mpr hv)
      rw [sum_singleton,card_singleton,hsum] at hh
      omega
    · rw [h.outside v hv]
  let R := Q.filter fun v => 3 ≤ deg T v
  have hR : R.card ≤ 1 := by
    by_contra! hh
    obtain ⟨v,hv,w,hw,hn⟩ := one_lt_card.mp hh
    have hh' := sum_base h.quad (deg T) (fun x hx => (h.inside x hx).1)
      {v,w} (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (mem_filter.mp hv).1
        · obtain rfl := mem_singleton.mp hx
          exact (mem_filter.mp hw).1)
    rw [card_pair hn, sum_insert (by simpa using hn), sum_singleton, hsum] at hh'
    have hv' := (mem_filter.mp hv).2
    have hw' := (mem_filter.mp hw).2
    omega
  let O := T.filter fun a => ¬ (a ∩ Q).Nonempty
  have hO : O.card = 2 := by
    have hs := sum_quad_count h
    have he := card_filter_add_card_filter_not (s := T) (p := fun a => (a ∩ Q).Nonempty)
    change (T.filter fun a => (a ∩ Q).Nonempty).card + O.card = T.card at he
    omega
  let B := R.biUnion fun v => T.filter fun a => v ∈ a
  have hB : B.card ≤ 3 := by
    calc
      _ ≤ ∑ v ∈ R, deg T v := card_biUnion_le
      _ ≤ ∑ _v ∈ R, 3 := sum_le_sum (fun v _ => hbound v)
      _ ≤ 3 := by simp only [sum_const,smul_eq_mul]; omega
  apply color_of_deg
  intro S hST hS
  by_cases hs : S.card ≤ 6
  · obtain ⟨a,ha⟩ := hS
    refine ⟨a,ha,?_⟩
    have hh := card_le_card (s := clashes S a) (t := S.erase a) (by
      intro b hb
      exact mem_erase.mpr ⟨(mem_filter.mp hb).2.1,(mem_filter.mp hb).1⟩)
    rw [card_erase_of_mem ha] at hh
    omega
  · have hb : (O ∪ B).card ≤ 5 := (card_union_le O B).trans (by omega)
    obtain ⟨a,ha,hnot⟩ := exists_mem_notMem_of_card_lt_card (s := O ∪ B) (t := S) (by omega)
    have haT := hST ha
    obtain ⟨v,hv⟩ : (a ∩ Q).Nonempty := by
      by_contra hf
      exact hnot (mem_union_left _ (mem_filter.mpr ⟨haT,hf⟩))
    obtain ⟨hva,hvQ⟩ := mem_inter.mp hv
    have hv2 : deg T v ≤ 2 := by
      by_contra! hh
      exact hnot (mem_union_right _ (mem_biUnion.mpr
        ⟨v,mem_filter.mpr ⟨hvQ,hh⟩,mem_filter.mpr ⟨haT,hva⟩⟩))
    refine ⟨a,ha,?_⟩
    have hd (w : Point) (hw : w ∈ a) : deg (S.erase a) w ≤ 2 := by
      have hc := card_le_card (filter_subset_filter (fun e => w ∈ e) hST)
      change deg S w ≤ deg T w at hc
      have he := deg_erase ha w
      simp only [hw,if_true] at he
      have := hbound w
      omega
    have hdv : deg (S.erase a) v ≤ 1 := by
      have he := deg_erase ha v
      have hc := card_le_card (filter_subset_filter (fun e => v ∈ e) hST)
      change deg S v ≤ deg T v at hc
      simp only [hva,if_true] at he
      omega
    have hcount := clashes_le_sum (T := S) (a := a)
    rw [← sum_erase_add _ _ hva] at hcount
    have hlow : ∑ w ∈ a.erase v, deg (S.erase a) w ≤ 4 := by
      calc
        _ ≤ ∑ _w ∈ a.erase v, 2 := sum_le_sum (fun w hw => hd w (mem_of_mem_erase hw))
        _ = 4 := by simp [card_erase_of_mem hva,h.triple a haT]
    omega

private abbrev side (T : Space) (X : Block) := T.filter fun a => (a ∩ X).Nonempty

private theorem side_card {T : Space} {Q X : Block} (h : Dense T Q) (hX : X ⊆ Q) :
    (side T X).card = ∑ v ∈ X, deg T v := by
  rw [← sum_inter_incidences T X (fun a : Block => a), card_filter]
  apply sum_congr rfl
  intro a ha
  have hb := (card_le_card (inter_subset_inter (Subset.refl a) hX)).trans (h.meet a ha)
  by_cases he : (a ∩ X).Nonempty
  · have hc := card_pos.mpr he
    simp [he, show (a ∩ X).card = 1 by omega]
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem split_quad {T : Space} {Q : Block} (h : Dense T Q) (ht : T.card = 12) :
    ∃ X Y : Block, X.card = 2 ∧ Y.card = 2 ∧ Disjoint X Y ∧ X ∪ Y = Q ∧
      (side T X).card = 6 ∧ (side T Y).card = 6 := by
  have hsum : ∑ v ∈ Q, deg T v = 12 := by have := quad_sum h; omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by rw [h.quad]; decide)
  have h3 : (Q.erase a).card = 3 := by rw [card_erase_of_mem ha,h.quad]
  obtain ⟨b,c,d,hbc,hbd,hcd,he⟩ := card_eq_three.mp h3
  have hab : a ≠ b := fun eq => notMem_erase a Q (by rw [he,eq]; simp)
  have hac : a ≠ c := fun eq => notMem_erase a Q (by rw [he,eq]; simp)
  have had : a ≠ d := fun eq => notMem_erase a Q (by rw [he,eq]; simp)
  have hQ : Q = {a,b,c,d} := by rw [← insert_erase ha,he]
  have hbound (v : Point) (hv : v = a ∨ v = b ∨ v = c ∨ v = d) :=
    h.inside v (by rw [hQ]; simpa using hv)
  have ha' := hbound a (by simp)
  have hb' := hbound b (by simp)
  have hc' := hbound c (by simp)
  have hd' := hbound d (by simp)
  have htotal : deg T a + deg T b + deg T c + deg T d = 12 := by
    simpa [hQ,hab,hac,had,hbc,hbd,hcd,add_assoc] using hsum
  have build (p q r s : Point) (hpq : p ≠ q) (hrs : r ≠ s)
      (hu : ({p,q} : Block) ∪ {r,s} = Q) (hsum1 : deg T p + deg T q = 6)
      (hsum2 : deg T r + deg T s = 6) :
      ∃ X Y : Block, X.card = 2 ∧ Y.card = 2 ∧ Disjoint X Y ∧ X ∪ Y = Q ∧
        (side T X).card = 6 ∧ (side T Y).card = 6 := by
    refine ⟨{p,q},{r,s},card_pair hpq,card_pair hrs,?_,hu,?_,?_⟩
    · have hh := card_union_add_card_inter ({p,q} : Block) {r,s}
      rw [hu,h.quad,card_pair hpq,card_pair hrs] at hh
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    · rw [side_card h (hu ▸ subset_union_left), sum_insert (by simpa using hpq), sum_singleton,hsum1]
    · rw [side_card h (hu ▸ subset_union_right), sum_insert (by simpa using hrs), sum_singleton,hsum2]
  have hn : deg T a + deg T b = 6 ∨ deg T a + deg T c = 6 ∨ deg T a + deg T d = 6 := by omega
  rcases hn with e | e | e
  · exact build a b c d hab hcd (by ext v; simp [hQ]; tauto) e (by omega)
  · exact build a c b d hac hbd (by ext v; simp [hQ]; tauto) e (by omega)
  · exact build a d b c had hbc (by ext v; simp [hQ]; tauto) e (by omega)

private theorem side_disjoint {T : Space} {Q X Y : Block} (h : Dense T Q)
    (hXY : Disjoint X Y) (hU : X ∪ Y = Q) : Disjoint (side T X) (side T Y) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨haT,x,hx⟩ := mem_filter.mp ha
  obtain ⟨_,y,hy⟩ := mem_filter.mp hb
  obtain ⟨hxa,hxX⟩ := mem_inter.mp hx
  obtain ⟨hya,hyY⟩ := mem_inter.mp hy
  have hn : x ≠ y := fun e => disjoint_left.mp hXY hxX (e.symm ▸ hyY)
  have hh := card_le_card (s := ({x,y} : Block)) (t := a ∩ Q)
    (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hxa,hU ▸ mem_union_left _ hxX⟩
      · obtain rfl := mem_singleton.mp hz
        exact mem_inter.mpr ⟨hya,hU ▸ mem_union_right _ hyY⟩)
  rw [card_pair hn] at hh
  have := h.meet a haT
  omega

private theorem side_union {T : Space} {Q X Y : Block} (h : Dense T Q) (ht : T.card = 12)
    (hU : X ∪ Y = Q) : side T X ∪ side T Y = T := by
  have hcard : (side T Q).card + 24 = 3 * T.card := sum_quad_count h
  have he : side T Q = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  suffices e : side T X ∪ side T Y = side T Q from e.trans he
  ext a
  simp only [side,mem_union,mem_filter,← hU, inter_union_distrib_left,union_nonempty]
  tauto

private theorem outside_card {T : Space} {Q X : Block} (h : Dense T Q) (hX : X ⊆ Q)
    {a : Block} (ha : a ∈ side T X) : (a \ Q).card = 2 := by
  obtain ⟨haT,x,hx⟩ := mem_filter.mp ha
  have hpos : 0 < (a ∩ Q).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hX (mem_inter.mp hx).2⟩⟩
  have hs := card_sdiff_add_card_inter a Q
  have ht := h.triple a haT
  have hm := h.meet a haT
  omega

private theorem cross_inter {T : Space} {Q X Y : Block} (h : Dense T Q)
    (hXY : Disjoint X Y) (hU : X ∪ Y = Q) {a b : Block}
    (ha : a ∈ side T X) (hb : b ∈ side T Y) :
    a ∩ b ⊆ a \ Q ∧ a ∩ b ⊆ b \ Q := by
  have in_side (Z : Block) (hZ : Z ⊆ Q) (e : Block) (he : e ∈ side T Z)
      (v : Point) (hv : v ∈ e ∩ Q) : v ∈ Z := by
    obtain ⟨_,w,hw⟩ := mem_filter.mp he
    have heq := card_le_one.mp (h.meet e (mem_filter.mp he).1) v hv w
      (mem_inter.mpr ⟨(mem_inter.mp hw).1,hZ (mem_inter.mp hw).2⟩)
    exact heq ▸ (mem_inter.mp hw).2
  have hx : X ⊆ Q := hU ▸ subset_union_left
  have hy : Y ⊆ Q := hU ▸ subset_union_right
  have hn (v : Point) (hv : v ∈ a ∩ b) : v ∉ Q := by
    intro hq
    exact disjoint_left.mp hXY
      (in_side X hx a ha v (mem_inter.mpr ⟨(mem_inter.mp hv).1,hq⟩))
      (in_side Y hy b hb v (mem_inter.mpr ⟨(mem_inter.mp hv).2,hq⟩))
  exact ⟨fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).1,hn v hv⟩,
    fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hn v hv⟩⟩

private theorem cross_clash_bound {T : Space} {Q X Y : Block} (h : Dense T Q)
    (hXY : Disjoint X Y) (hU : X ∪ Y = Q) {a : Block} (ha : a ∈ side T X) :
    ((side T Y).filter fun b => (a ∩ b).Nonempty).card ≤ 4 := by
  have hDj := side_disjoint h hXY hU
  have hOutside := outside_card h (hU ▸ subset_union_left) ha
  let C := a \ Q
  let N := (side T Y).filter fun b => (a ∩ b).Nonempty
  calc
    N.card ≤ (C.biUnion (fun v => (T.erase a).filter fun b => v ∈ b)).card := by
      apply card_le_card
      intro b hb
      obtain ⟨hbY,v,hv⟩ := mem_filter.mp hb
      have hn : b ≠ a := fun e => disjoint_left.mp hDj ha (e ▸ hbY)
      exact mem_biUnion.mpr ⟨v,(cross_inter h hXY hU ha hbY).1 hv,
        mem_filter.mpr ⟨mem_erase.mpr ⟨hn,(mem_filter.mp hbY).1⟩,(mem_inter.mp hv).2⟩⟩
    _ ≤ ∑ v ∈ C, deg (T.erase a) v := card_biUnion_le
    _ ≤ ∑ _v ∈ C, 2 := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hva,hvQ⟩ := mem_sdiff.mp hv
      have he := deg_erase (mem_filter.mp ha).1 v
      simpa [hva,h.outside v hvQ] using Nat.le_of_eq (Nat.add_right_cancel
        (show deg (T.erase a) v + 1 = 2 + 1 by simpa [hva,h.outside v hvQ] using he))
    _ = 4 := by simp [C,hOutside]

private theorem shared_anchor {T A : Space} {X : Block} (hX : X.card = 2)
    (hA : A ⊆ side T X) (hn : 3 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ v ∈ X, v ∈ a ∧ v ∈ b := by
  have hh (a : A) : ∃ v, v ∈ a.val ∧ v ∈ X :=
    by
      obtain ⟨v,hv⟩ := (mem_filter.mp (hA a.property)).2
      exact ⟨v,mem_inter.mp hv⟩
  choose f hf using hh
  have hni : ¬ Function.Injective f := by
    intro hi
    have he : (univ : Finset A).image f ⊆ X := by
      rintro v hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      exact (hf a).2
    have hcard := card_le_card he
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe, hX] at hcard
    omega
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨a,b,hab,hnab⟩ := hni
  refine ⟨a.val,a.property,b.val,b.property,(fun eq => hnab (Subtype.ext eq)),
    f a,(hf a).2,(hf a).1,?_⟩
  rw [hab]
  exact (hf b).1

private theorem disjoint_outside {T : Space} {Q : Block} (h : Dense T Q)
    {a b : Block} (ha : a ∈ T) (hb : b ∈ T) (hn : a ≠ b)
    {v : Point} (hvQ : v ∈ Q) (hva : v ∈ a) (hvb : v ∈ b) :
    Disjoint (a \ Q) (b \ Q) := by
  apply disjoint_left.mpr
  intro w hw hw'
  have he := card_le_one.mp (h.linear a ha b hb hn) v (mem_inter.mpr ⟨hva,hvb⟩) w
    (mem_inter.mpr ⟨(mem_sdiff.mp hw).1,(mem_sdiff.mp hw').1⟩)
  exact (mem_sdiff.mp hw).2 (he ▸ hvQ)

set_option maxHeartbeats 700000 in
/-- Four opposite triples would use all incidences at the four outside points. -/
private theorem no_three_four {T A B : Space} {Q X Y : Block} (h : Dense T Q)
    (hX : X.card = 2) (hXY : Disjoint X Y) (hU : X ∪ Y = Q)
    (hA : A ⊆ side T X) (hB : B ⊆ side T Y)
    (h3 : 3 ≤ A.card) (h4 : 4 ≤ B.card)
    (hmeet : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).Nonempty) : False := by
  obtain ⟨a,ha,b,hb,hn,v,hv,hva,hvb⟩ := shared_anchor hX hA h3
  have hx : X ⊆ Q := hU ▸ subset_union_left
  have hy : Y ⊆ Q := hU ▸ subset_union_right
  have haT := (mem_filter.mp (hA ha)).1
  have hbT := (mem_filter.mp (hA hb)).1
  have hd := disjoint_outside h haT hbT hn (hx hv) hva hvb
  let U := (a \ Q) ∪ (b \ Q)
  have hUa : (a ∩ U).card = 2 := by
    have hs : a ∩ U = a \ Q := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpa,hpU⟩ := mem_inter.mp hp
        exact mem_sdiff.mpr ⟨hpa,(mem_union.mp hpU).elim (fun hh => (mem_sdiff.mp hh).2)
          (fun hh => (mem_sdiff.mp hh).2)⟩
      · intro hp
        exact mem_inter.mpr ⟨(mem_sdiff.mp hp).1,mem_union_left _ hp⟩
    rw [hs, outside_card h hx (hA ha)]
  have hUb : (b ∩ U).card = 2 := by
    have hs : b ∩ U = b \ Q := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpb,hpU⟩ := mem_inter.mp hp
        exact mem_sdiff.mpr ⟨hpb,(mem_union.mp hpU).elim (fun hh => (mem_sdiff.mp hh).2)
          (fun hh => (mem_sdiff.mp hh).2)⟩
      · intro hp
        exact mem_inter.mpr ⟨(mem_sdiff.mp hp).1,mem_union_right _ hp⟩
    rw [hs, outside_card h hx (hA hb)]
  have hUc : U.card = 4 := by
    rw [show U = (a \ Q) ∪ (b \ Q) from rfl, card_union_of_disjoint hd,
      outside_card h hx (hA ha), outside_card h hx (hA hb)]
  have hnet (z : Block) (hz : z ∈ B) : z \ Q ⊆ U ∧ 2 ≤ (z ∩ U).card := by
    obtain ⟨p,hp⟩ := hmeet a ha z hz
    obtain ⟨q,hq⟩ := hmeet b hb z hz
    have hp' := cross_inter h hXY hU (hA ha) (hB hz)
    have hq' := cross_inter h hXY hU (hA hb) (hB hz)
    have hpq : p ≠ q := fun e => disjoint_left.mp hd (hp'.1 hp) (e.symm ▸ hq'.1 hq)
    have hset : ({p,q} : Block) ⊆ z \ Q := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hp'.2 hp
      · obtain rfl := mem_singleton.mp hw
        exact hq'.2 hq
    have hUset : ({p,q} : Block) ⊆ U := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_union_left _ (hp'.1 hp)
      · obtain rfl := mem_singleton.mp hw
        exact mem_union_right _ (hq'.1 hq)
    have he := eq_of_subset_of_card_le hset (by rw [outside_card h hy (hB hz),card_pair hpq])
    exact ⟨he ▸ hUset, (card_pair hpq).symm.trans_le
      (card_le_card (subset_inter (fun w hw => (mem_sdiff.mp (hset hw)).1) hUset))⟩
  obtain ⟨c,hc,hcn⟩ := exists_mem_notMem_of_card_lt_card (s := ({a,b} : Space)) (t := A)
    (by rw [card_pair hn]; omega)
  have hca : c ≠ a := fun e => hcn (by simp [e])
  have hcb : c ≠ b := fun e => hcn (by simp [e])
  let C := insert c (insert a (insert b B))
  have hs : C ⊆ T := by
    apply insert_subset_iff.mpr ⟨(mem_filter.mp (hA hc)).1, ?_⟩
    exact insert_subset_iff.mpr ⟨haT, insert_subset_iff.mpr ⟨hbT, fun e he => (mem_filter.mp (hB he)).1⟩⟩
  have hsum : ∑ e ∈ C, (e ∩ U).card ≤ 12 := by
    rw [sum_inter_incidences C U (fun a : Block => a)]
    calc
      _ ≤ ∑ _w ∈ U, 3 := by
        apply sum_le_sum
        intro w hw
        have hnq : w ∉ Q := (mem_union.mp hw).elim (fun he => (mem_sdiff.mp he).2)
          (fun he => (mem_sdiff.mp he).2)
        rw [← h.outside w hnq]
        exact card_le_card (filter_subset_filter _ hs)
      _ = 12 := by simp [hUc]
  have hdj := side_disjoint h hXY hU
  have hnB (e : Block) (he : e ∈ A) : e ∉ B := fun heB => disjoint_left.mp hdj (hA he) (hB heB)
  have hbound : 2 * B.card ≤ ∑ e ∈ B, (e ∩ U).card := by
    simpa [mul_comm] using sum_le_sum (s := B) (fun e he => (hnet e he).2)
  change (∑ e ∈ insert c (insert a (insert b B)), (e ∩ U).card) ≤ 12 at hsum
  rw [sum_insert (by simp [hca,hcb,hnB c hc]),
      sum_insert (by simp [hn,hnB a ha]), sum_insert (hnB b hb), hUa,hUb] at hsum
  have hzero : (c ∩ U).card = 0 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨p,hp⟩ := hmeet c hc z hz
  have hsub := (cross_inter h hXY hU (hA hc) (hB hz)).2
  have hpos := card_pos.mpr ⟨p,mem_inter.mpr ⟨(mem_inter.mp hp).1,(hnet z hz).1 (hsub hp)⟩⟩
  omega

set_option maxHeartbeats 900000 in
/-- Each matched pair of disjoint triples takes one color. -/
private theorem large_coloring {T : Space} {Q : Block} (h : Dense T Q) (ht : T.card = 12) :
    ∃ c : T → Fin 6, Proper c := by
  obtain ⟨X,Y,hX,hY,hXY,hU,hA,hB⟩ := split_quad h ht
  let A := side T X
  let B := side T Y
  have hD : Disjoint A B := side_disjoint h hXY hU
  have hT : A ∪ B = T := side_union h ht hU
  let nbr (a : A) := B.filter fun b => Disjoint a.val b
  have hHall (S : Finset A) : S.card ≤ (S.biUnion nbr).card := by
    by_contra! hh
    let P := S.image Subtype.val
    let V := B \ S.biUnion nbr
    have hPS : P.card = S.card := card_image_of_injective _ Subtype.val_injective
    have hpA : P ⊆ A := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact x.property
    have hvB : V ⊆ B := sdiff_subset
    have hsB : S.biUnion nbr ⊆ B := by
      intro b hb
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp he).1
    have hV : V.card = 6 - (S.biUnion nbr).card := by
      rw [card_sdiff_of_subset hsB,hB]
    have hP : P.card ≤ 6 := (card_le_card hpA).trans_eq hA
    have hposP : 0 < P.card := by omega
    have hposV : 0 < V.card := by omega
    have hsum : 7 ≤ P.card + V.card := by omega
    have hclash (a : Block) (ha : a ∈ P) (b : Block) (hb : b ∈ V) : (a ∩ b).Nonempty := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      by_contra hn
      have hd : Disjoint x.val b := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
      exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hvB hb,hd⟩⟩)
    have hu' : Y ∪ X = Q := (union_comm _ _).trans hU
    have hp4 : P.card ≤ 4 := by
      obtain ⟨b,hb⟩ := card_pos.mp hposV
      refine (card_le_card (t := A.filter fun a => (b ∩ a).Nonempty) ?_).trans
        (cross_clash_bound h hXY.symm hu' (hvB hb))
      exact fun a ha => mem_filter.mpr ⟨hpA ha, by simpa [inter_comm] using hclash a ha b hb⟩
    have hv4 : V.card ≤ 4 := by
      obtain ⟨a,ha⟩ := card_pos.mp hposP
      refine (card_le_card (t := B.filter fun b => (a ∩ b).Nonempty) ?_).trans
        (cross_clash_bound h hXY hU (hpA ha))
      exact fun b hb => mem_filter.mpr ⟨hvB hb, hclash a ha b hb⟩
    by_cases hp : 4 ≤ P.card
    · exact no_three_four h hY hXY.symm hu' hvB hpA (by omega) hp
        (fun b hb a ha => by simpa [inter_comm] using hclash a ha b hb)
    · exact no_three_four h hX hXY hU hpA hvB (by omega) (by omega) hclash
  obtain ⟨f,hf,hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hHall
  let g (a : A) : B := ⟨f a, (mem_filter.mp (hfmem a)).1⟩
  have hgi : Function.Injective g := fun _ _ eq => hf (congrArg Subtype.val eq)
  let e : A ≃ B := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi, by rw [Fintype.card_coe,Fintype.card_coe,hA,hB]⟩)
  let k := equivFinOfCardEq hA
  have right (b : T) (hb : b.val ∉ A) : b.val ∈ B :=
    (mem_union.mp (hT.symm ▸ b.property)).resolve_left hb
  let c (b : T) : Fin 6 := if hb : b.val ∈ A then k ⟨b.val,hb⟩ else k (e.symm ⟨b.val,right b hb⟩)
  have cross (a b : T) (ha : a.val ∈ A) (hb : b.val ∉ A)
      (eq : c a = c b) : Disjoint a.val b.val := by
    have he : (⟨a.val,ha⟩ : A) = e.symm ⟨b.val,right b hb⟩ :=
      k.injective (by simpa only [c,dif_pos ha,dif_neg hb] using eq)
    have hg : (e ⟨a.val,ha⟩).val = b.val := by
      simpa using congrArg (fun x : A => (e x).val) he
    have hh := (mem_filter.mp (hfmem ⟨a.val,ha⟩)).2
    change Disjoint a.val (e ⟨a.val,ha⟩).val at hh
    exact hg ▸ hh
  refine ⟨c,?_⟩
  intro a b hab hm eq
  apply hab
  apply Subtype.ext
  by_cases ha : a.val ∈ A <;> by_cases hb : b.val ∈ A
  · exact congrArg (fun x : A => x.val) (k.injective (by simpa only [c,dif_pos ha,dif_pos hb] using eq))
  · exact (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (cross a b ha hb eq)) hm).elim
  · exact (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (cross b a hb ha eq.symm).symm) hm).elim
  · exact congrArg (fun x : B => x.val) (e.symm.injective (k.injective (by simpa only [c,dif_neg ha,dif_neg hb] using eq)))

theorem close {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pairDegree M v ≤ 5) (hg : (good M).card = 8)
    (hq : (L.filter fun b => b.card = 4).card = 1) (hn : 12 ≤ (large L).card) : False := by
  obtain ⟨Q,hQL,hQ,h⟩ := dense_of_frame hL hM hd hg hq hn
  let T := tri L Q
  obtain ⟨c,hc⟩ : ∃ c : T → Fin 6, Proper c :=
    h.count.elim (small_coloring h) (large_coloring h)
  let belongs (a : large M) (ha : a.val ≠ Q) : a.val ∈ T :=
    mem_erase.mpr ⟨ha,mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp a.property).1,(mem_filter.mp a.property).2⟩⟩
  let f (a : large M) : Fin 7 :=
    if ha : a.val = Q then 6 else (c ⟨a.val,belongs a ha⟩).castSucc
  apply E19QuadTight.QuadCore.noColorWithinBudget hM (k := 7) (by decide) (fun v => by have := hd v; omega)
  refine ⟨f,?_⟩
  intro a b hnab hm he
  have hnab' : a.val ≠ b.val := fun eq => hnab (Subtype.ext eq)
  by_cases ha : a.val = Q <;> by_cases hb : b.val = Q
  · exact hnab' (ha.trans hb.symm)
  · have he' : (6 : Fin 7) = (c ⟨b.val,belongs b hb⟩).castSucc := by
      simpa only [f,dif_pos ha,dif_neg hb] using he
    have hh : 6 = (c ⟨b.val,belongs b hb⟩).val := congrArg Fin.val he'
    exact (Nat.ne_of_lt (c ⟨b.val,belongs b hb⟩).isLt) hh.symm
  · have he' : (c ⟨a.val,belongs a ha⟩).castSucc = (6 : Fin 7) := by
      simpa only [f,dif_neg ha,dif_pos hb] using he
    have hh : (c ⟨a.val,belongs a ha⟩).val = 6 := congrArg Fin.val he'
    exact (Nat.ne_of_lt (c ⟨a.val,belongs a ha⟩).isLt) hh
  · apply hc ⟨a.val,belongs a ha⟩ ⟨b.val,belongs b hb⟩
      (fun eq => hnab' (congrArg (fun x : T => x.val) eq)) hm
    exact Fin.castSucc_injective _ (by simpa only [f,dif_neg ha,dif_neg hb] using he)

end E19QuadDense

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro L M hL hM hd hg hq hn
  exact (E19QuadDense.close hL hM hd hg hq hn).elim

