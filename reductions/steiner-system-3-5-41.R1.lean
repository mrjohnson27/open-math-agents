import OMAStatements.S_steiner_system_3_5_41

-- Reduction steiner-system-3-5-41.R1
-- Credit: @adamtaheri
-- AI assistance: OpenAI Codex (GPT-6).
/-
Delete point 41. A design leaves 936 five-sets and 130 derived four-sets.
H1 asks only for a packing on 40 points, with two of those four-sets missing.
H2 is the pair saturation bound for the five-sets alone.

There are eight unused triples. Every pair occurs in zero or two of them,
and point multiplicities are multiples of three. In any unused triple two
points have multiplicity three, since two stars of size at least six overlap
in at most two triples. These two small stars force all four faces of a
tetrahedron. Taking all such four-sets completes the derived design.
No group action or prescribed derived design is assumed.
-/

namespace OMA.R_steiner_system_3_5_41_R1

open Finset

def H1 : Prop :=
  let X := Finset.Icc (1 : ℕ) 40
  ∃ B Q : Finset (Finset ℕ), B.card = 936 ∧ Q.card = 128 ∧
    (∀ b ∈ B, b ⊆ X ∧ b.card = 5) ∧
    (∀ q ∈ Q, q ⊆ X ∧ q.card = 4) ∧
    ∀ t ∈ X.powersetCard 3,
      (B.filter (fun b => t ⊆ b)).card + (Q.filter (fun q => t ⊆ q)).card ≤ 1

def H2 : Prop :=
  let X := Finset.Icc (1 : ℕ) 40
  ∀ B : Finset (Finset ℕ), B.card = 936 →
    (∀ b ∈ B, b ⊆ X ∧ b.card = 5) →
    (∀ t ∈ X.powersetCard 3, (B.filter (fun b => t ⊆ b)).card ≤ 1) →
    ∀ p ∈ X.powersetCard 2, (B.filter (fun b => p ⊆ b)).card = 12

lemma ct_count (X : Finset ℕ) (B : Finset (Finset ℕ)) (k : ℕ)
    (hb : ∀ b ∈ B, b ⊆ X ∧ b.card = k)
    (p : Finset ℕ) (hpc : p.card ≤ 3) :
    ∑ t ∈ (X.powersetCard 3).filter (fun t => p ⊆ t), (B.filter (fun b => t ⊆ b)).card =
      (B.filter (fun b => p ⊆ b)).card * Nat.choose (k - p.card) (3 - p.card) := by
  let T := (X.powersetCard 3).filter (fun t => p ⊆ t)
  calc
    _ = ∑ b ∈ B, (T.filter (fun t => t ⊆ b)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ b ∈ B, if p ⊆ b then Nat.choose (k - p.card) (3 - p.card) else 0 := by
      refine Finset.sum_congr rfl fun b hbB => ?_
      obtain ⟨hbX, hbk⟩ := hb b hbB
      by_cases hpb : p ⊆ b
      · have he : T.filter (fun t => t ⊆ b) =
            (b.powersetCard 3).filter (fun t => p ⊆ t) := by
          ext t
          simp only [T, mem_filter, mem_powersetCard]
          exact ⟨fun ⟨⟨⟨_, ht⟩, hpt⟩, htb⟩ => ⟨⟨htb, ht⟩, hpt⟩,
            fun ⟨⟨htb, ht⟩, hpt⟩ => ⟨⟨⟨htb.trans hbX, ht⟩, hpt⟩, htb⟩⟩
        rw [if_pos hpb, he, card_filter_powersetCard_subset p b 3 hpb hpc, hbk]
      · rw [if_neg hpb]
        exact card_filter_eq_zero_iff.mpr fun t ht htb =>
          hpb ((mem_filter.mp ht).2.trans htb)
    _ = _ := by rw [← Finset.sum_filter, sum_const, smul_eq_mul]

lemma count_holes (X : Finset ℕ) (B Q : Finset (Finset ℕ))
    (hb : ∀ b ∈ B, b ⊆ X ∧ b.card = 5)
    (hq : ∀ q ∈ Q, q ⊆ X ∧ q.card = 4)
    (hpack : ∀ t ∈ X.powersetCard 3, (B.filter (fun b => t ⊆ b)).card +
      (Q.filter (fun q => t ⊆ q)).card ≤ 1)
    (p : Finset ℕ) (hp : p ⊆ X) (hpc : p.card ≤ 2) :
    let F := (X.powersetCard 3).filter (fun t => (B.filter (fun b => t ⊆ b)).card +
      (Q.filter (fun q => t ⊆ q)).card = 0)
    (F.filter (fun t => p ⊆ t)).card +
      (B.filter (fun b => p ⊆ b)).card * Nat.choose (5 - p.card) (3 - p.card) +
      (Q.filter (fun q => p ⊆ q)).card * Nat.choose (4 - p.card) (3 - p.card) =
      Nat.choose (X.card - p.card) (3 - p.card) := by
  intro F
  have hp3 : p.card ≤ 3 := by omega
  let T := (X.powersetCard 3).filter (fun t => p ⊆ t)
  have he : F.filter (fun t => p ⊆ t) =
      T.filter (fun t => (B.filter (fun b => t ⊆ b)).card +
        (Q.filter (fun q => t ⊆ q)).card = 0) := by
    simp only [F, T, filter_filter, and_comm]
  rw [he, Finset.card_filter, ← ct_count X B 5 hb p hp3, ← ct_count X Q 4 hq p hp3,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← card_filter_powersetCard_subset p X 3 hp hp3, ← Nat.mul_one T.card]
  apply Finset.sum_const_nat
  intro t ht
  have h := hpack t (mem_filter.mp ht).1
  split <;> omega

lemma fc_inter {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ t ∈ F, t ⊆ X ∧ t.card = 3)
    (hpair : ∀ p ∈ X.powersetCard 2, (F.filter (fun t => p ⊆ t)).card = 0 ∨
      (F.filter (fun t => p ⊆ t)).card = 2)
    {t : Finset ℕ} (ht : t ∈ F) {x y : ℕ} (hxy : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) :
    ((F.filter (fun u => x ∈ u)) ∩ (F.filter (fun u => y ∈ u))).card = 2 := by
  have hsub : ({x, y} : Finset ℕ) ⊆ t := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hx hy
  have hp : ({x, y} : Finset ℕ) ∈ X.powersetCard 2 :=
    mem_powersetCard.mpr ⟨hsub.trans (hF t ht).1, by simp [hxy]⟩
  have he : (F.filter (fun u => x ∈ u)) ∩ (F.filter (fun u => y ∈ u)) =
      F.filter (fun u => ({x, y} : Finset ℕ) ⊆ u) := by
    ext u
    simp only [mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]
    tauto
  rw [he]
  exact (hpair _ hp).resolve_left (card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hsub⟩⟩).ne'

lemma fc_low {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ t ∈ F, t ⊆ X ∧ t.card = 3) (hsize : F.card ≤ 8)
    (hpoint : ∀ x ∈ X, 3 ∣ (F.filter (fun t => x ∈ t)).card)
    (hpair : ∀ p ∈ X.powersetCard 2, (F.filter (fun t => p ⊆ t)).card = 0 ∨
      (F.filter (fun t => p ⊆ t)).card = 2)
    {t : Finset ℕ} (ht : t ∈ F) {x y : ℕ} (hxy : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) :
    (F.filter (fun u => x ∈ u)).card = 3 ∨ (F.filter (fun u => y ∈ u)).card = 3 := by
  let A := F.filter (fun u => x ∈ u)
  let B := F.filter (fun u => y ∈ u)
  change A.card = 3 ∨ B.card = 3
  have ha : 3 ∣ A.card := hpoint x ((hF _ ht).1 hx)
  have hb : 3 ∣ B.card := hpoint y ((hF _ ht).1 hy)
  have hap : 0 < A.card := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hx⟩⟩
  have hbp : 0 < B.card := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hy⟩⟩
  have hi : (A ∩ B).card = 2 := fc_inter hF hpair ht hxy hx hy
  have hu : (A ∪ B).card ≤ 8 :=
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hsize
  have hc := card_union_add_card_inter A B
  omega

lemma fc_other {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ t ∈ F, t ⊆ X ∧ t.card = 3)
    (hpair : ∀ p ∈ X.powersetCard 2, (F.filter (fun t => p ⊆ t)).card = 0 ∨
      (F.filter (fun t => p ⊆ t)).card = 2)
    {t : Finset ℕ} (ht : t ∈ F) {x y : ℕ} (hxy : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) :
    ∃ u ∈ F, u ≠ t ∧ x ∈ u ∧ y ∈ u := by
  let S := (F.filter (fun u => x ∈ u)) ∩ (F.filter (fun u => y ∈ u))
  have hS : S.card = 2 := fc_inter hF hpair ht hxy hx hy
  have htS : t ∈ S :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨ht, hx⟩, mem_filter.mpr ⟨ht, hy⟩⟩
  have he : 0 < (S.erase t).card := by rw [card_erase_of_mem htS, hS]; decide
  obtain ⟨u, hu⟩ := card_pos.mp he
  obtain ⟨hne, hmem⟩ := mem_erase.mp hu
  obtain ⟨h1, h2⟩ := mem_inter.mp hmem
  exact ⟨u, (mem_filter.mp h1).1, hne, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩

lemma fc_third {t : Finset ℕ} (ht : t.card = 3) {x y : ℕ} (hxy : x ≠ y)
    (hx : x ∈ t) (hy : y ∈ t) :
    ∃ a, x ≠ a ∧ y ≠ a ∧ t = {x, y, a} := by
  have hy' : y ∈ t.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hc : ((t.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, ht]
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  have hmem : a ∈ (t.erase x).erase y := by rw [ha]; simp
  obtain ⟨hay, ha'⟩ := mem_erase.mp hmem
  refine ⟨a, (mem_erase.mp ha').1.symm, hay.symm, ?_⟩
  rw [← ha, insert_erase hy', insert_erase hx]

lemma fc_fill {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ t ∈ F, t ⊆ X ∧ t.card = 3)
    (hpair : ∀ p ∈ X.powersetCard 2, (F.filter (fun t => p ⊆ t)).card = 0 ∨
      (F.filter (fun t => p ⊆ t)).card = 2)
    {x y a b : ℕ} (hxa : x ≠ a) (hya : y ≠ a) (hxb : x ≠ b) (hyb : y ≠ b)
    (hab : a ≠ b) (ht : {x, y, a} ∈ F) (hu : {x, y, b} ∈ F)
    (hd : (F.filter (fun u => x ∈ u)).card = 3) : {x, a, b} ∈ F := by
  let t : Finset ℕ := {x, y, a}
  let u : Finset ℕ := {x, y, b}
  let S := F.filter (fun v => x ∈ v)
  have hta : a ∈ t := by simp [t]
  have hub : b ∈ u := by simp [u]
  have hua : a ∉ u := by simp [u, hxa.symm, hya.symm, hab]
  have htb : b ∉ t := by simp [t, hxb.symm, hyb.symm, hab.symm]
  have hne : t ≠ u := fun h => hua (h ▸ hta)
  have hsub : ({t, u} : Finset (Finset ℕ)) ⊆ S := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨ht, by simp [t]⟩, mem_filter.mpr ⟨hu, by simp [u]⟩⟩
  have hc : (S \ {t, u}).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub, show S.card = 3 from hd]
    simp [hne]
  obtain ⟨v, hv, hvt, hvx, hva⟩ := fc_other hF hpair ht hxa (by simp) hta
  obtain ⟨w, hw, hwu, hwx, hwb⟩ := fc_other hF hpair hu hxb (by simp) hub
  have hvu : v ≠ u := fun h => hua (h ▸ hva)
  have hwt : w ≠ t := fun h => htb (h ▸ hwb)
  have hv' : v ∈ S \ {t, u} := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨hv, hvx⟩, by simp only [mem_insert, mem_singleton]; exact not_or.mpr ⟨hvt, hvu⟩⟩
  have hw' : w ∈ S \ {t, u} := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨hw, hwx⟩, by simp only [mem_insert, mem_singleton]; exact not_or.mpr ⟨hwt, hwu⟩⟩
  have hvw := card_le_one.mp hc v hv' w hw'
  have hsub' : ({x, a, b} : Finset ℕ) ⊆ v := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hvx, hva, hvw.symm ▸ hwb⟩
  have he := eq_of_subset_of_card_le hsub' (by rw [(hF v hv).2]; simp [hxa, hxb, hab])
  rw [he]
  exact hv

lemma fc_cover {F : Finset (Finset ℕ)} {x y a b : ℕ}
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) (hxb : x ≠ b) (hyb : y ≠ b)
    (hab : a ≠ b) (ht : {x, y, a} ∈ F) (hu : {x, y, b} ∈ F)
    (hv : {x, a, b} ∈ F) (hw : {y, a, b} ∈ F) :
    ({x, y, a, b} : Finset ℕ).powersetCard 3 ⊆ F := by
  intro s hs
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · by_cases ha : a ∈ s
      · have he : ({x, y, a} : Finset ℕ) = s := eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hx, hy, ha]) (by simp [hc, hxy, hxa, hya])
        exact he ▸ ht
      · have h : s ⊆ ({x, y, b} : Finset ℕ) := by
          intro k hk
          have h' := hsub hk
          have hka : k ≠ a := fun e => ha (e ▸ hk)
          simpa only [mem_insert, mem_singleton, hka, false_or] using h'
        rw [eq_of_subset_of_card_le h (by simp [hc, hxy, hxb, hyb])]
        exact hu
    · have h : s ⊆ ({x, a, b} : Finset ℕ) := by
        intro k hk
        have h' := hsub hk
        have hky : k ≠ y := fun e => hy (e ▸ hk)
        simpa only [mem_insert, mem_singleton, hky, false_or] using h'
      rw [eq_of_subset_of_card_le h (by simp [hc, hxa, hxb, hab])]
      exact hv
  · have h : s ⊆ ({y, a, b} : Finset ℕ) := by
      intro k hk
      have h' := hsub hk
      have hkx : k ≠ x := fun e => hx (e ▸ hk)
      simpa only [mem_insert, mem_singleton, hkx, false_or] using h'
    rw [eq_of_subset_of_card_le h (by simp [hc, hya, hyb, hab])]
    exact hw

lemma close_faces (X : Finset ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ t ∈ F, t ⊆ X ∧ t.card = 3) (hsize : F.card ≤ 8)
    (hpoint : ∀ x ∈ X, 3 ∣ (F.filter (fun t => x ∈ t)).card)
    (hpair : ∀ p ∈ X.powersetCard 2, (F.filter (fun t => p ⊆ t)).card = 0 ∨
      (F.filter (fun t => p ⊆ t)).card = 2) :
    ∀ t ∈ F, ∃ q ∈ X.powersetCard 4, t ⊆ q ∧ q.powersetCard 3 ⊆ F := by
  intro t ht
  have hlow : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ (F.filter (fun u => x ∈ u)).card = 3 ∧
      (F.filter (fun u => y ∈ u)).card = 3 := by
    obtain ⟨i, j, k, hij, hik, hjk, he⟩ := card_eq_three.mp (hF t ht).2
    have hi : i ∈ t := by rw [he]; simp
    have hj : j ∈ t := by rw [he]; simp
    have hk : k ∈ t := by rw [he]; simp
    rcases fc_low hF hsize hpoint hpair ht hij hi hj with di | dj
    · rcases fc_low hF hsize hpoint hpair ht hjk hj hk with dj | dk
      · exact ⟨i, hi, j, hj, hij, di, dj⟩
      · exact ⟨i, hi, k, hk, hik, di, dk⟩
    · rcases fc_low hF hsize hpoint hpair ht hik hi hk with di | dk
      · exact ⟨i, hi, j, hj, hij, di, dj⟩
      · exact ⟨j, hj, k, hk, hjk, dj, dk⟩
  obtain ⟨x, hx, y, hy, hxy, dx, dy⟩ := hlow
  obtain ⟨u, hu, hne, hux, huy⟩ := fc_other hF hpair ht hxy hx hy
  obtain ⟨a, hxa, hya, rfl⟩ := fc_third (hF t ht).2 hxy hx hy
  obtain ⟨b, hxb, hyb, rfl⟩ := fc_third (hF u hu).2 hxy hux huy
  have hab : a ≠ b := by intro h; apply hne; rw [h]
  have hv := fc_fill hF hpair hxa hya hxb hyb hab ht hu dx
  have hw := fc_fill hF hpair hya hxa hyb hxb hab
    (by rw [insert_comm y x]; exact ht) (by rw [insert_comm y x]; exact hu) dy
  refine ⟨{x, y, a, b}, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_,
    fc_cover hxy hxa hya hxb hyb hab ht hu hv hw⟩
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨(hF _ ht).1 hx, (hF _ ht).1 hy, (hF _ ht).1 (by simp), (hF _ hu).1 (by simp)⟩
  · simp [hxy, hxa, hxb, hya, hyb, hab]
  · simp [insert_subset_iff]

-- Each pair selects a unique four-set once every missing triple is in a tetrahedron.
lemma pair_unique (X : Finset ℕ) (G R : Finset (Finset ℕ))
    (gpair : ∀ p ∈ X.powersetCard 2, (G.filter (fun t => p ⊆ t)).card = 2)
    (shape : ∀ q ∈ R, (q ⊆ X ∧ q.card = 4) ∧ q.powersetCard 3 ⊆ G)
    (gcov : ∀ t ∈ G, ∃ q ∈ R, t ⊆ q)
    (p : Finset ℕ) (hp : p ∈ X.powersetCard 2) : ∃! q, q ∈ R ∧ p ⊆ q := by
  have h2 := (mem_powersetCard.mp hp).2
  have hG := gpair p hp
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (G.filter (fun t => p ⊆ t)).card by omega)
  obtain ⟨hgt, hpt⟩ := mem_filter.mp ht
  obtain ⟨q, hq, htq⟩ := gcov t hgt
  have hpq : p ⊆ q := hpt.trans htq
  refine ⟨q, ⟨hq, hpq⟩, ?_⟩
  rintro r ⟨hr, hpr⟩
  have cq := (shape q hq).1.2
  have cr := (shape r hr).1.2
  have children : (q.powersetCard 3).filter (fun t => p ⊆ t) =
      G.filter (fun t => p ⊆ t) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      exact mem_filter.mpr ⟨(shape q hq).2 (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    · rw [card_filter_powersetCard_subset p q 3 hpq (by omega), cq, h2, hG]
      decide
  apply eq_of_subset_of_card_le _ (by omega)
  intro a ha
  by_cases hap : a ∈ p
  · exact hpq hap
  have h : insert a p ∈ G.filter (fun t => p ⊆ t) := by
    exact mem_filter.mpr ⟨(shape r hr).2 (mem_powersetCard.mpr
      ⟨insert_subset ha hpr, by rw [card_insert_of_notMem hap, h2]⟩), subset_insert _ _⟩
  rw [← children] at h
  exact (mem_powersetCard.mp (mem_filter.mp h).1).1 (mem_insert_self _ _)

-- Adjoin the new point to each derived block and check both kinds of triple.
lemma extend_blocks (X : Finset ℕ) (z : ℕ) (hz : z ∉ X)
    (B R : Finset (Finset ℕ))
    (hb : ∀ b ∈ B, b ⊆ X ∧ b.card = 5)
    (hr : ∀ r ∈ R, r ⊆ X ∧ r.card = 4)
    (hpair : ∀ p ∈ X.powersetCard 2, ∃! r, r ∈ R ∧ p ⊆ r)
    (hone : ∀ t ∈ X.powersetCard 3, (B.filter (fun b => t ⊆ b)).card ≤ 1)
    (hcomp : ∀ t ∈ X.powersetCard 3,
      ((B.filter (fun b => t ⊆ b)).card = 0 ↔ ∃ r ∈ R, t ⊆ r)) :
    ∃ D : Finset (Finset ℕ), (∀ b ∈ D, b ⊆ insert z X ∧ b.card = 5) ∧
      ∀ t : Finset ℕ, t ⊆ insert z X → t.card = 3 →
        ∃! b : Finset ℕ, b ∈ D ∧ t ⊆ b := by
  refine ⟨B ∪ R.image (insert z), ?_, ?_⟩
  · intro b h
    rcases mem_union.mp h with h | h
    · exact ⟨(hb b h).1.trans (subset_insert _ _), (hb b h).2⟩
    · obtain ⟨r, hmem, rfl⟩ := mem_image.mp h
      have hn : z ∉ r := fun e => hz ((hr r hmem).1 e)
      exact ⟨insert_subset_insert z (hr r hmem).1, by rw [card_insert_of_notMem hn, (hr r hmem).2]⟩
  intro t ht hc
  have chooseNew (p : Finset ℕ) (hp : p ∈ X.powersetCard 2) (hpt : p ⊆ t)
      (nold : ∀ b ∈ B, ¬t ⊆ b) (r : Finset ℕ) (hrr : r ∈ R) (hs : t ⊆ insert z r) :
      ∃! b : Finset ℕ, b ∈ B ∪ R.image (insert z) ∧ t ⊆ b := by
    refine ⟨insert z r, ⟨mem_union_right _ (mem_image_of_mem _ hrr), hs⟩, ?_⟩
    rintro b ⟨h, he⟩
    rcases mem_union.mp h with h | h
    · exact (nold b h he).elim
    · obtain ⟨r', hm, rfl⟩ := mem_image.mp h
      have hn : z ∉ p := fun e => hz ((mem_powersetCard.mp hp).1 e)
      have sub (s : Finset ℕ) (hg : t ⊆ insert z s) : p ⊆ s := by
        simpa only [erase_eq_of_notMem hn] using subset_insert_iff.mp (hpt.trans hg)
      exact congrArg (insert z) ((hpair p hp).unique ⟨hm, sub r' he⟩ ⟨hrr, sub r hs⟩)
  by_cases hzt : z ∈ t
  · have hp : t.erase z ∈ X.powersetCard 2 := mem_powersetCard.mpr
      ⟨subset_insert_iff.mp ht, by rw [card_erase_of_mem hzt, hc]⟩
    obtain ⟨r, ⟨hrr, hs⟩, _⟩ := hpair (t.erase z) hp
    exact chooseNew _ hp (erase_subset _ _) (fun b h htb => hz ((hb b h).1 (htb hzt)))
      r hrr (subset_insert_iff.mpr hs)
  have htX : t ⊆ X := by simpa only [erase_eq_of_notMem hzt] using subset_insert_iff.mp ht
  have htx : t ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨htX, hc⟩
  by_cases hzero : (B.filter (fun b => t ⊆ b)).card = 0
  · obtain ⟨r, hm, hs⟩ := (hcomp t htx).mp hzero
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < t.card by omega)
    have hp : t.erase a ∈ X.powersetCard 2 := mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans htX, by rw [card_erase_of_mem ha, hc]⟩
    exact chooseNew _ hp (erase_subset _ _) (card_filter_eq_zero_iff.mp hzero) r hm
      (hs.trans (subset_insert _ _))
  obtain ⟨b, bh⟩ := card_pos.mp (Nat.pos_of_ne_zero hzero)
  obtain ⟨hB, hs⟩ := mem_filter.mp bh
  refine ⟨b, ⟨mem_union_left _ hB, hs⟩, ?_⟩
  rintro b' ⟨hm, hs'⟩
  rcases mem_union.mp hm with hm | hm
  · exact card_le_one.mp (hone t htx) _ (mem_filter.mpr ⟨hm, hs'⟩) _ bh
  · obtain ⟨r, hr', rfl⟩ := mem_image.mp hm
    have htr : t ⊆ r := by simpa only [erase_eq_of_notMem hzt] using subset_insert_iff.mp hs'
    exact (hzero ((hcomp t htx).mpr ⟨r, hr', htr⟩)).elim

theorem main : H1 → H2 → type_of% @OMA.S_steiner_system_3_5_41.main := by
  intro h1 h2
  let X := Finset.Icc (1 : ℕ) 40
  have cx : X.card = 40 := by simp [X]
  obtain ⟨B, Q, cb, cq, hb, hq, hpack⟩ := h1
  have hone : ∀ t ∈ X.powersetCard 3, (B.filter (fun b => t ⊆ b)).card ≤ 1 :=
    fun t ht => le_trans (Nat.le_add_right _ _) (hpack t ht)
  have sat := h2 B cb hb hone
  let F := (X.powersetCard 3).filter (fun t => (B.filter (fun b => t ⊆ b)).card +
    (Q.filter (fun q => t ⊆ q)).card = 0)
  have hF : ∀ t ∈ F, t ⊆ X ∧ t.card = 3 :=
    fun t ht => mem_powersetCard.mp (mem_filter.mp ht).1
  have small : F.card ≤ 8 := by
    have e := count_holes X B Q hb hq hpack ∅ (empty_subset _) (by simp)
    have h40 : Nat.choose 40 3 = 9880 := by decide
    change (F.filter (fun t => ∅ ⊆ t)).card + _ + _ = _ at e
    simp only [empty_subset, filter_true, card_empty, Nat.sub_zero, cb, cq, cx, h40] at e
    change F.card + 936 * 10 + 128 * 4 = 9880 at e
    omega
  have points : ∀ x ∈ X, 3 ∣ (F.filter (fun t => x ∈ t)).card := by
    intro x hx
    have e := count_holes X B Q hb hq hpack {x} (singleton_subset_iff.mpr hx) (by simp)
    change (F.filter (fun t => {x} ⊆ t)).card + _ + _ = _ at e
    simp only [singleton_subset_iff, card_singleton, cx] at e
    change (F.filter (fun t => x ∈ t)).card +
      (B.filter (fun b => x ∈ b)).card * 6 + (Q.filter (fun q => x ∈ q)).card * 3 = 741 at e
    omega
  have pairs : ∀ p ∈ X.powersetCard 2, (F.filter (fun t => p ⊆ t)).card = 0 ∨
      (F.filter (fun t => p ⊆ t)).card = 2 := by
    intro p hp
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    have e := count_holes X B Q hb hq hpack p hs (by omega)
    change (F.filter (fun t => p ⊆ t)).card + _ + _ = _ at e
    rw [sat p hp, hc, cx] at e
    change (F.filter (fun t => p ⊆ t)).card + 12 * 3 +
      (Q.filter (fun q => p ⊆ q)).card * 2 = 38 at e
    omega
  have close := close_faces X F hF small points pairs
  -- G is the entire leave of the five-sets, including the faces already in Q.
  let G := (X.powersetCard 3).filter (fun t => (B.filter (fun b => t ⊆ b)).card = 0)
  have gpair : ∀ p ∈ X.powersetCard 2, (G.filter (fun t => p ⊆ t)).card = 2 := by
    intro p hp
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    have e := count_holes X B ∅ hb (by simp) (by simpa using hone) p hs (by omega)
    simp only [filter_empty, card_empty, Nat.add_zero, Nat.zero_mul] at e
    rw [sat p hp, hc, cx] at e
    change (G.filter (fun t => p ⊆ t)).card + 12 * 3 = 38 at e
    omega
  let R := (X.powersetCard 4).filter (fun q => q.powersetCard 3 ⊆ G)
  have shape : ∀ q ∈ R, (q ⊆ X ∧ q.card = 4) ∧ q.powersetCard 3 ⊆ G :=
    fun q h => ⟨mem_powersetCard.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have gcov : ∀ t ∈ G, ∃ q ∈ R, t ⊆ q := by
    intro t ht
    obtain ⟨htX, hzero⟩ := mem_filter.mp ht
    by_cases hz : (Q.filter (fun q => t ⊆ q)).card = 0
    · obtain ⟨q, hqX, htq, hqF⟩ := close t (mem_filter.mpr ⟨htX, by rw [hzero, hz]⟩)
      refine ⟨q, mem_filter.mpr ⟨hqX, ?_⟩, htq⟩
      intro u hu
      obtain ⟨hs, he⟩ := mem_filter.mp (hqF hu)
      exact mem_filter.mpr ⟨hs, (Nat.add_eq_zero_iff.mp he).1⟩
    · obtain ⟨q, h⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      obtain ⟨hQ, htq⟩ := mem_filter.mp h
      refine ⟨q, mem_filter.mpr ⟨mem_powersetCard.mpr (hq q hQ), ?_⟩, htq⟩
      intro u hu
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
      have huX : u ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hs.trans (hq q hQ).1, hc⟩
      have hpos : 0 < (Q.filter (fun r => u ⊆ r)).card :=
        card_pos.mpr ⟨q, mem_filter.mpr ⟨hQ, hs⟩⟩
      have hle := hpack u huX
      exact mem_filter.mpr ⟨huX, by omega⟩
  have hcomp : ∀ t ∈ X.powersetCard 3,
      ((B.filter (fun b => t ⊆ b)).card = 0 ↔ ∃ r ∈ R, t ⊆ r) := by
    intro t ht
    refine ⟨fun e => gcov t (mem_filter.mpr ⟨ht, e⟩), ?_⟩
    rintro ⟨r, hr, hs⟩
    exact (mem_filter.mp ((shape r hr).2
      (mem_powersetCard.mpr ⟨hs, (mem_powersetCard.mp ht).2⟩))).2
  have insert_eq : insert 41 X = Finset.Icc 1 41 := by
    ext a
    simp only [X, mem_insert, mem_Icc]
    omega
  have he := extend_blocks X 41 (by simp [X]) B R hb (fun r hr => (shape r hr).1)
    (pair_unique X G R gpair shape gcov) hone hcomp
  rw [insert_eq] at he
  exact he

end OMA.R_steiner_system_3_5_41_R1
