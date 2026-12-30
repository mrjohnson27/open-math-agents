import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-! Every linear triple packing on Fin 12 with at most 10 triples, a degree-<=1 point,
and at most 3 points of triple degree >= 3 is 5-colorable. -/

namespace E19FiveColorThreeHigh

open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev td (H : S) (v : V) : ℕ := (H.filter fun a => v ∈ a).card

private lemma td_le_five {H : S} (h3 : ∀ a ∈ H, a.card = 3)
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1) (v : V) : td H v ≤ 5 := by
  let st := H.filter fun a => v ∈ a
  have hdisj : (st : Set B).PairwiseDisjoint fun a => a.erase v := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro x hxa hxb
    have hxa' := mem_erase.mp hxa
    have hxb' := mem_erase.mp hxb
    have hsub : ({v, x} : B) ⊆ a ∩ b := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨hxa'.2, hxb'.2⟩
    have hc := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    rw [card_pair hxa'.1.symm] at hc
    omega
  have hsum : (st.biUnion fun a => a.erase v).card = ∑ a ∈ st, (a.erase v).card :=
    card_biUnion hdisj
  have h2 : ∑ a ∈ st, (a.erase v).card = 2 * st.card := by
    calc ∑ a ∈ st, (a.erase v).card
        = ∑ _a ∈ st, 2 := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
      _ = 2 * st.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsub : st.biUnion (fun a => a.erase v) ⊆ univ.erase v := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, mem_univ _⟩
  have hcap := card_le_card hsub
  rw [hsum, h2, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcap
  change st.card ≤ 5
  omega

private lemma block_meet_card {H : S}
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1) {t : B} (ht : t ∈ H) :
    ((H.erase t).filter fun u => (t ∩ u).Nonempty).card = ∑ v ∈ t, (td H v - 1) := by
  let N := (H.erase t).filter fun u => (t ∩ u).Nonempty
  let F (v : V) := (H.erase t).filter fun u => v ∈ u
  have hU : N = t.biUnion F := by
    ext u
    simp only [N, F, mem_filter, mem_biUnion, Finset.Nonempty, mem_inter]
    tauto
  have hdisj : (t : Set V).PairwiseDisjoint F := by
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro u hux huy
    have hu1 := mem_filter.mp hux
    have hu2 := mem_filter.mp huy
    have hsub : ({x, y} : B) ⊆ t ∩ u := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hx, hu1.2⟩
      · exact mem_inter.mpr ⟨hy, hu2.2⟩
    have hc := (card_le_card hsub).trans (hlin t ht u (mem_erase.mp hu1.1).2 (mem_erase.mp hu1.1).1.symm)
    rw [card_pair hxy] at hc
    omega
  change N.card = ∑ v ∈ t, (td H v - 1)
  rw [hU, card_biUnion hdisj]
  refine sum_congr rfl fun v hv => ?_
  have hfeq : F v = (H.filter fun u => v ∈ u).erase t := by
    ext u; simp [F, and_comm, and_left_comm]
  rw [hfeq, card_erase_of_mem (mem_filter.mpr ⟨ht, hv⟩)]

private lemma sum_td_eq {H : S} (h3 : ∀ a ∈ H, a.card = 3) :
    ∑ v : V, td H v = 3 * H.card := by
  have h1 : ∑ v : V, td H v = ∑ a ∈ H, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ H, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3 a ha]
    _ = 3 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma star_meet_le_two {H : S} (h3 : ∀ a ∈ H, a.card = 3)
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : V} {A : S} (hAH : A ⊆ H) (hAa : ∀ u ∈ A, a ∈ u) (hAb : ∀ u ∈ A, b ∉ u)
    {t : B} (htH : t ∈ H) (htb : b ∈ t) (hta : a ∉ t) :
    (A.filter fun u => (t ∩ u).Nonempty).card ≤ 2 := by
  let Q := A.filter fun u => (t ∩ u).Nonempty
  have hex (u : Q) : ∃ x ∈ t.erase b, x ∈ u.1 := by
    obtain ⟨x, hx⟩ := (mem_filter.mp u.2).2
    obtain ⟨hxt, hxu⟩ := mem_inter.mp hx
    have hxb : x ≠ b := fun h => hAb u.1 (mem_filter.mp u.2).1 (h ▸ hxu)
    exact ⟨x, mem_erase.mpr ⟨hxb, hxt⟩, hxu⟩
  choose f hf1 hf2 using hex
  have hinj : Function.Injective f := by
    intro u v heq
    apply Subtype.ext
    by_contra hne
    have hxa : f u ≠ a := fun h => hta (h ▸ (mem_erase.mp (hf1 u)).2)
    have hsub : ({a, f u} : B) ⊆ u.1 ∩ v.1 := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hAa u.1 (mem_filter.mp u.2).1, hAa v.1 (mem_filter.mp v.2).1⟩
      · exact mem_inter.mpr ⟨hf2 u, heq ▸ hf2 v⟩
    have hc := (card_le_card hsub).trans
      (hlin u.1 (hAH (mem_filter.mp u.2).1) v.1 (hAH (mem_filter.mp v.2).1) hne)
    rw [card_pair hxa.symm] at hc
    omega
  have hle : Q.card ≤ (t.erase b).card := by
    have := Fintype.card_le_of_injective (fun u : Q => (⟨f u, hf1 u⟩ : ↑(t.erase b)))
      (fun u v h => hinj (congrArg Subtype.val h))
    simpa only [Fintype.card_coe] using this
  rw [card_erase_of_mem htb, h3 t htH] at hle
  exact hle

/-- Two stars cover H ⇒ H is 5-colorable (via Hall's marriage theorem). -/
private lemma five_color_of_two_stars {H : S} (h3 : ∀ a ∈ H, a.card = 3)
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : V} (hcov : ∀ t ∈ H, a ∈ t ∨ b ∈ t) :
    ∃ c : ↑H → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  by_cases hab : a = b
  · subst hab
    have hle : H.card ≤ 5 := by
      have := td_le_five h3 hlin a
      have heq : H.filter (fun t => a ∈ t) = H := filter_true_of_mem fun t ht => (hcov t ht).elim id id
      simpa [td, heq] using this
    let e : ↑H ≃ Fin H.card := Fintype.equivFinOfCardEq (Fintype.card_coe H)
    refine ⟨fun t => ⟨(e t).1, lt_of_lt_of_le (e t).2 hle⟩, fun A B hAB _ h => hAB ?_⟩
    exact e.injective (Fin.ext (by simpa using congrArg Fin.val h))
  let M := H.filter fun t => a ∈ t ∧ b ∈ t
  let A := H.filter fun t => a ∈ t ∧ b ∉ t
  let Bset := H.filter fun t => b ∈ t ∧ a ∉ t
  have hMle1 : M.card ≤ 1 := by
    refine card_le_one.mpr fun t ht u hu => ?_
    by_contra hne
    have hsub : ({a, b} : B) ⊆ t ∩ u := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ht).2.1, (mem_filter.mp hu).2.1⟩
      · exact mem_inter.mpr ⟨(mem_filter.mp ht).2.2, (mem_filter.mp hu).2.2⟩
    have hc := (card_le_card hsub).trans (hlin t (mem_filter.mp ht).1 u (mem_filter.mp hu).1 hne)
    rw [card_pair hab] at hc
    omega
  have hAM_le5 : A.card + M.card ≤ 5 := by
    have hdisj : Disjoint A M := disjoint_left.mpr fun t ht1 ht2 => (mem_filter.mp ht1).2.2 (mem_filter.mp ht2).2.2
    have hsub : A ∪ M ⊆ H.filter fun t => a ∈ t := by
      intro t ht
      rcases mem_union.mp ht with h | h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card hsub).trans (td_le_five h3 hlin a)
  have hBM_le5 : Bset.card + M.card ≤ 5 := by
    have hdisj : Disjoint Bset M := disjoint_left.mpr fun t ht1 ht2 => (mem_filter.mp ht1).2.2 (mem_filter.mp ht2).2.1
    have hsub : Bset ∪ M ⊆ H.filter fun t => b ∈ t := by
      intro t ht
      rcases mem_union.mp ht with h | h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card hsub).trans (td_le_five h3 hlin b)
  let k := 5 - M.card
  have hk4 : 4 ≤ k := by omega
  have hAk : A.card ≤ k := by omega
  have hBk : Bset.card ≤ k := by omega
  let eA : ↑A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let cA : B → Fin k := fun u =>
    if hu : u ∈ A then ⟨(eA ⟨u, hu⟩).1, lt_of_lt_of_le (eA ⟨u, hu⟩).2 hAk⟩ else ⟨0, by omega⟩
  have hcA_inj : Set.InjOn cA A := by
    intro u hu v hv heq
    have hu' : u ∈ A := hu
    have hv' : v ∈ A := hv
    dsimp only [cA] at heq
    rw [dif_pos hu', dif_pos hv'] at heq
    have heqv := congrArg Fin.val heq
    dsimp only at heqv
    have := eA.injective (Fin.ext heqv)
    exact congrArg Subtype.val this
  let L : B → Finset (Fin k) := fun t => univ \ (A.filter fun u => (t ∩ u).Nonempty).image cA
  have hHall : ∀ X ⊆ Bset, X.card ≤ (X.biUnion L).card := by
    intro X hX
    by_cases hXe : X.card = 0
    · omega
    by_cases hXsmall : X.card ≤ k - 2
    · obtain ⟨t, htX⟩ := card_pos.mp (Nat.pos_of_ne_zero hXe)
      have htB := mem_filter.mp (hX htX)
      have hmeet : (A.filter fun u => (t ∩ u).Nonempty).card ≤ 2 :=
        star_meet_le_two h3 hlin (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2.1)
          (fun u hu => (mem_filter.mp hu).2.2) htB.1 htB.2.1 htB.2.2
      have hLt : k - 2 ≤ (L t).card := by
        dsimp [L]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have := (card_image_le (f := cA)).trans hmeet
        omega
      exact hXsmall.trans (hLt.trans (card_le_card (subset_biUnion_of_mem L htX)))
    · by_contra! hlt
      obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := X.biUnion L) (t := (univ : Finset (Fin k))) (by
          rw [card_univ, Fintype.card_fin]
          have := (card_le_card hX).trans hBk
          omega)
      obtain ⟨t0, ht0X⟩ := card_pos.mp (Nat.pos_of_ne_zero hXe)
      have hγ_not0 : γ ∉ L t0 := fun h => hγ (mem_biUnion.mpr ⟨t0, ht0X, h⟩)
      have hγ_im0 : γ ∈ (A.filter fun u => (t0 ∩ u).Nonempty).image cA := by
        by_contra h
        exact hγ_not0 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      obtain ⟨u0, hu0_mem, hcAu0⟩ := mem_image.mp hγ_im0
      have hu0A : u0 ∈ A := (mem_filter.mp hu0_mem).1
      have hXsub : X ⊆ Bset.filter fun t => (u0 ∩ t).Nonempty := by
        intro t htX
        have hγ_not : γ ∉ L t := fun h => hγ (mem_biUnion.mpr ⟨t, htX, h⟩)
        have hγ_im : γ ∈ (A.filter fun u => (t ∩ u).Nonempty).image cA := by
          by_contra h; exact hγ_not (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        obtain ⟨u, hu_mem, hcAu⟩ := mem_image.mp hγ_im
        have hu_eq : u = u0 := hcA_inj (mem_filter.mp hu_mem).1 hu0A (hcAu.trans hcAu0.symm)
        rw [hu_eq] at hu_mem
        refine mem_filter.mpr ⟨hX htX, ?_⟩
        simpa [inter_comm] using (mem_filter.mp hu_mem).2
      have hmeet_u0 : (Bset.filter fun t => (u0 ∩ t).Nonempty).card ≤ 2 :=
        star_meet_le_two h3 hlin (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2.1)
          (fun t ht => (mem_filter.mp ht).2.2) (mem_filter.mp hu0A).1 (mem_filter.mp hu0A).2.1
          (mem_filter.mp hu0A).2.2
      have := (card_le_card hXsub).trans hmeet_u0
      omega
  let L' : ↑Bset → Finset (Fin k) := fun t => L t.1
  have hHall' : ∀ X : Finset ↑Bset, X.card ≤ (X.biUnion L').card := by
    intro X
    let Xval : S := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXsub : Xval ⊆ Bset := fun t ht => by
      obtain ⟨u, _, rfl⟩ := mem_map.mp ht
      exact u.2
    have hbi : X.biUnion L' = Xval.biUnion L := by
      ext γ
      simp only [mem_biUnion, mem_map, Function.Embedding.coeFn_mk, L', Xval]
      constructor
      · rintro ⟨u, hu, hγ⟩; exact ⟨u.1, ⟨u, hu, rfl⟩, hγ⟩
      · rintro ⟨t, ⟨u, hu, rfl⟩, hγ⟩; exact ⟨u, hu, hγ⟩
    rw [hbi, ← card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact hHall Xval hXsub
  obtain ⟨fB, hfB_inj, hfB_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective L').mp hHall'
  let col : ↑H → Fin 5 := fun t =>
    if ha : a ∈ t.1 then
      if hb : b ∈ t.1 then ⟨4, by decide⟩
      else ⟨(cA t.1).1, by have := (cA t.1).2; omega⟩
    else ⟨(fB ⟨t.1, mem_filter.mpr ⟨t.2, (hcov t.1 t.2).resolve_left ha, ha⟩⟩).1,
      by have := (fB ⟨t.1, mem_filter.mpr ⟨t.2, (hcov t.1 t.2).resolve_left ha, ha⟩⟩).2; omega⟩
  refine ⟨col, fun t1 t2 hne hinter => ?_⟩
  have h12 : t1.1 ≠ t2.1 := fun h => hne (Subtype.ext h)
  dsimp only [col]
  by_cases ha1 : a ∈ t1.1 <;> by_cases hb1 : b ∈ t1.1 <;>
    by_cases ha2 : a ∈ t2.1 <;> by_cases hb2 : b ∈ t2.1
  · exfalso
    have hm1 : t1.1 ∈ M := mem_filter.mpr ⟨t1.2, ha1, hb1⟩
    have hm2 : t2.1 ∈ M := mem_filter.mpr ⟨t2.2, ha2, hb2⟩
    exact h12 (card_le_one.mp hMle1 t1.1 hm1 t2.1 hm2)
  · simp only [dif_pos ha1, dif_pos hb1, dif_pos ha2, dif_neg hb2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    have hmpos : 1 ≤ M.card := card_pos.mpr ⟨t1.1, mem_filter.mpr ⟨t1.2, ha1, hb1⟩⟩
    have := (cA t2.1).2; omega
  · simp only [dif_pos ha1, dif_pos hb1, dif_neg ha2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    have hmpos : 1 ≤ M.card := card_pos.mpr ⟨t1.1, mem_filter.mpr ⟨t1.2, ha1, hb1⟩⟩
    have := (fB ⟨t2.1, mem_filter.mpr ⟨t2.2, (hcov t2.1 t2.2).resolve_left ha2, ha2⟩⟩).2; omega
  · exact ((hcov t2.1 t2.2).elim ha2 hb2).elim
  · simp only [dif_pos ha1, dif_neg hb1, dif_pos ha2, dif_pos hb2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    have hmpos : 1 ≤ M.card := card_pos.mpr ⟨t2.1, mem_filter.mpr ⟨t2.2, ha2, hb2⟩⟩
    have := (cA t1.1).2; omega
  · simp only [dif_pos ha1, dif_neg hb1, dif_pos ha2, dif_neg hb2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    exact h12 (hcA_inj (mem_filter.mpr ⟨t1.2, ha1, hb1⟩) (mem_filter.mpr ⟨t2.2, ha2, hb2⟩) (Fin.ext hval))
  · simp only [dif_pos ha1, dif_neg hb1, dif_neg ha2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    let u2 : ↑Bset := ⟨t2.1, mem_filter.mpr ⟨t2.2, (hcov t2.1 t2.2).resolve_left ha2, ha2⟩⟩
    have hnot : fB u2 ∉ (A.filter fun u => (t2.1 ∩ u).Nonempty).image cA := (mem_sdiff.mp (hfB_mem u2)).2
    apply hnot
    refine mem_image.mpr ⟨t1.1, mem_filter.mpr ⟨mem_filter.mpr ⟨t1.2, ha1, hb1⟩, ?_⟩, Fin.ext hval⟩
    simpa [inter_comm] using hinter
  · exact ((hcov t2.1 t2.2).elim ha2 hb2).elim
  · simp only [dif_neg ha1, dif_pos ha2, dif_pos hb2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    have hmpos : 1 ≤ M.card := card_pos.mpr ⟨t2.1, mem_filter.mpr ⟨t2.2, ha2, hb2⟩⟩
    have := (fB ⟨t1.1, mem_filter.mpr ⟨t1.2, (hcov t1.1 t1.2).resolve_left ha1, ha1⟩⟩).2; omega
  · simp only [dif_neg ha1, dif_pos ha2, dif_neg hb2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    let u1 : ↑Bset := ⟨t1.1, mem_filter.mpr ⟨t1.2, (hcov t1.1 t1.2).resolve_left ha1, ha1⟩⟩
    have hnot : fB u1 ∉ (A.filter fun u => (t1.1 ∩ u).Nonempty).image cA := (mem_sdiff.mp (hfB_mem u1)).2
    apply hnot
    exact mem_image.mpr ⟨t2.1, mem_filter.mpr ⟨mem_filter.mpr ⟨t2.2, ha2, hb2⟩, hinter⟩, Fin.ext hval.symm⟩
  · simp only [dif_neg ha1, dif_neg ha2]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    have hsubeq := hfB_inj (Fin.ext hval)
    exact h12 (congrArg (Subtype.val : ↑Bset → B) hsubeq)
  · exact ((hcov t2.1 t2.2).elim ha2 hb2).elim
  · exact ((hcov t1.1 t1.2).elim ha1 hb1).elim
  · exact ((hcov t1.1 t1.2).elim ha1 hb1).elim
  · exact ((hcov t1.1 t1.2).elim ha1 hb1).elim
  · exact ((hcov t1.1 t1.2).elim ha1 hb1).elim

private lemma two_color_of_no_triangle {R : S} (hcard : R.card ≤ 4)
    (hnotri : ∀ t1 ∈ R, ∀ t2 ∈ R, ∀ t3 ∈ R, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      (t1 ∩ t2).Nonempty → (t1 ∩ t3).Nonempty → ¬ (t2 ∩ t3).Nonempty) :
    ∃ c : B → Fin 2, ∀ t1 ∈ R, ∀ t2 ∈ R, t1 ≠ t2 → (t1 ∩ t2).Nonempty → c t1 ≠ c t2 := by
  by_cases hE : ∃ t1 ∈ R, ∃ t2 ∈ R, t1 ≠ t2 ∧ (t1 ∩ t2).Nonempty
  · obtain ⟨x, hx, y, hy, hxy, hixy⟩ := hE
    let N := (R.erase x).filter fun u => (x ∩ u).Nonempty
    let M := R \ N
    have hNind : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → ¬ (u ∩ v).Nonempty := fun u hu v hv huv =>
      hnotri x hx u (mem_erase.mp (mem_filter.mp hu).1).2 v (mem_erase.mp (mem_filter.mp hv).1).2
        (mem_erase.mp (mem_filter.mp hu).1).1.symm (mem_erase.mp (mem_filter.mp hv).1).1.symm huv
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hyN : y ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.symm, hy⟩, hixy⟩
    by_cases hMind : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → ¬ (u ∩ v).Nonempty
    · refine ⟨fun t => if t ∈ N then 0 else 1, fun t1 ht1 t2 ht2 h12 hi => ?_⟩
      by_cases h1 : t1 ∈ N <;> by_cases h2 : t2 ∈ N
      · exact (hNind t1 h1 t2 h2 h12 hi).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · exact (hMind t1 (mem_sdiff.mpr ⟨ht1, h1⟩) t2 (mem_sdiff.mpr ⟨ht2, h2⟩) h12 hi).elim
    · push_neg at hMind
      obtain ⟨u, huM, v, hvM, huv, hiuv⟩ := hMind
      have hux : u ≠ x := by
        rintro rfl
        exact (mem_sdiff.mp hvM).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨huv.symm, (mem_sdiff.mp hvM).1⟩, hiuv⟩)
      have hvx : v ≠ x := by
        rintro rfl
        exact (mem_sdiff.mp huM).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨huv, (mem_sdiff.mp huM).1⟩, by simpa [inter_comm] using hiuv⟩)
      have huy : u ≠ y := fun h => (mem_sdiff.mp huM).2 (h ▸ hyN)
      have hvy : v ≠ y := fun h => (mem_sdiff.mp hvM).2 (h ▸ hyN)
      have hR4 : R = {x, y, u, v} := by
        apply (eq_of_subset_of_card_le (by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨hx, hy, (mem_sdiff.mp huM).1, (mem_sdiff.mp hvM).1⟩) ?_).symm
        rw [card_insert_of_notMem (by simp [hxy, hux.symm, hvx.symm]),
            card_insert_of_notMem (by simp [huy.symm, hvy.symm]),
            card_pair huv]
        exact hcard
      have hnotboth : ¬ ((y ∩ u).Nonempty ∧ (y ∩ v).Nonempty) := fun ⟨h1, h2⟩ =>
        hnotri y hy u (mem_sdiff.mp huM).1 v (mem_sdiff.mp hvM).1 huy.symm hvy.symm huv h1 h2 hiuv
      have hnxu : ¬ (x ∩ u).Nonempty := fun h =>
        (mem_sdiff.mp huM).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨hux, (mem_sdiff.mp huM).1⟩, h⟩)
      have hnxv : ¬ (x ∩ v).Nonempty := fun h =>
        (mem_sdiff.mp hvM).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨hvx, (mem_sdiff.mp hvM).1⟩, h⟩)
      by_cases hyu : (y ∩ u).Nonempty
      · have hyv : ¬ (y ∩ v).Nonempty := fun h => hnotboth ⟨hyu, h⟩
        refine ⟨fun t => if t = x ∨ t = u then 0 else 1, fun t1 ht1 t2 ht2 h12 hi => ?_⟩
        rw [hR4] at ht1 ht2
        simp only [mem_insert, mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl | rfl
        all_goals first
          | exact (h12 rfl).elim
          | exact (hnxu hi).elim
          | exact (hnxu (by simpa [inter_comm] using hi)).elim
          | exact (hyv hi).elim
          | exact (hyv (by simpa [inter_comm] using hi)).elim
          | (simp [hxy, hux, hvx, huy, hvy, huv, hxy.symm, hux.symm, hvx.symm, huy.symm, hvy.symm, huv.symm])
      · refine ⟨fun t => if t = x ∨ t = v then 0 else 1, fun t1 ht1 t2 ht2 h12 hi => ?_⟩
        rw [hR4] at ht1 ht2
        simp only [mem_insert, mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl | rfl
        all_goals first
          | exact (h12 rfl).elim
          | exact (hnxv hi).elim
          | exact (hnxv (by simpa [inter_comm] using hi)).elim
          | exact (hyu hi).elim
          | exact (hyu (by simpa [inter_comm] using hi)).elim
          | (simp [hxy, hux, hvx, huy, hvy, huv, hxy.symm, hux.symm, hvx.symm, huy.symm, hvy.symm, huv.symm])
  · exact ⟨fun _ => 0, fun t1 ht1 t2 ht2 h12 hi => (hE ⟨t1, ht1, t2, ht2, h12, hi⟩).elim⟩

/-- Core 3-high-degree case: M = {m_ab, m_ac, m_bc}, |A| ≤ 3, |B| = 2, |C| = 2,
every vertex outside {a,b,c} has td ≤ 2. -/
private lemma five_color_of_three_stars {H : S} (h3 : ∀ t ∈ H, t.card = 3)
    (hlin : ∀ t ∈ H, ∀ u ∈ H, t ≠ u → (t ∩ u).card ≤ 1)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hlow : ∀ v : V, v ≠ a → v ≠ b → v ≠ c → td H v ≤ 2)
    (hcov : ∀ t ∈ H, a ∈ t ∨ b ∈ t ∨ c ∈ t)
    (hnoabc : ¬ ∃ t ∈ H, a ∈ t ∧ b ∈ t ∧ c ∈ t)
    {mab mac mbc : B} (hmab : mab ∈ H ∧ a ∈ mab ∧ b ∈ mab)
    (hmac : mac ∈ H ∧ a ∈ mac ∧ c ∈ mac) (hmbc : mbc ∈ H ∧ b ∈ mbc ∧ c ∈ mbc)
    (hB2 : (H.filter fun t => b ∈ t ∧ a ∉ t ∧ c ∉ t).card = 2)
    (hC2 : (H.filter fun t => c ∈ t ∧ a ∉ t ∧ b ∉ t).card = 2)
    (hA2 : 2 ≤ (H.filter fun t => a ∈ t ∧ b ∉ t ∧ c ∉ t).card)
    (hA3 : (H.filter fun t => a ∈ t ∧ b ∉ t ∧ c ∉ t).card ≤ 3) :
    ∃ col : ↑H → Fin 5, ∀ t1 t2, t1 ≠ t2 → (t1.1 ∩ t2.1).Nonempty → col t1 ≠ col t2 := by
  let A := H.filter fun t => a ∈ t ∧ b ∉ t ∧ c ∉ t
  let Bs := H.filter fun t => b ∈ t ∧ a ∉ t ∧ c ∉ t
  let Cs := H.filter fun t => c ∈ t ∧ a ∉ t ∧ b ∉ t
  have hc_not_mab : c ∉ mab := fun hc => hnoabc ⟨mab, hmab.1, hmab.2.1, hmab.2.2, hc⟩
  have hb_not_mac : b ∉ mac := fun hb => hnoabc ⟨mac, hmac.1, hmac.2.1, hb, hmac.2.2⟩
  have ha_not_mbc : a ∉ mbc := fun ha => hnoabc ⟨mbc, hmbc.1, ha, hmbc.2.1, hmbc.2.2⟩
  -- Key counting lemma: a triple t in one star cannot meet 3 distinct triples outside its star!
  have meet_outside_le2 {x : V} (hx : x = a ∨ x = b ∨ x = c) {t : B} (ht : t ∈ H) (hxt : x ∈ t)
      (hother : ∀ y, (y = a ∨ y = b ∨ y = c) → y ≠ x → y ∉ t)
      {u1 u2 u3 : B} (hu1 : u1 ∈ H ∧ x ∉ u1) (hu2 : u2 ∈ H ∧ x ∉ u2) (hu3 : u3 ∈ H ∧ x ∉ u3)
      (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
      (hm1 : (t ∩ u1).Nonempty) (hm2 : (t ∩ u2).Nonempty) (hm3 : (t ∩ u3).Nonempty) : False := by
    let Q : S := {u1, u2, u3}
    have hQ3 : Q.card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    have hQsub : Q ⊆ (H.filter fun u => x ∉ u).filter fun u => (t ∩ u).Nonempty := by
      simp only [Q, insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨hu1, hm1⟩, ⟨hu2, hm2⟩, ⟨hu3, hm3⟩⟩
    let Fset := (H.filter fun u => x ∉ u).filter fun u => (t ∩ u).Nonempty
    have hex (u : Fset) : ∃ v ∈ t.erase x, v ∈ u.1 := by
      obtain ⟨v, hv⟩ := (mem_filter.mp u.2).2
      obtain ⟨hvt, hvu⟩ := mem_inter.mp hv
      have hvx : v ≠ x := fun h => (mem_filter.mp (mem_filter.mp u.2).1).2 (h ▸ hvu)
      exact ⟨v, mem_erase.mpr ⟨hvx, hvt⟩, hvu⟩
    choose f hf1 hf2 using hex
    have hinj : Function.Injective f := by
      intro p q heq
      apply Subtype.ext
      by_contra hne
      have hv := hf1 p
      have hvx : f p ≠ x := (mem_erase.mp hv).1
      have hvt : f p ∈ t := (mem_erase.mp hv).2
      have hneS : f p ≠ a ∧ f p ≠ b ∧ f p ≠ c := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; rcases hx with rfl | rfl | rfl
          · exact hvx h
          · exact hother a (Or.inl rfl) hab (h ▸ hvt)
          · exact hother a (Or.inl rfl) hac (h ▸ hvt)
        · intro h; rcases hx with rfl | rfl | rfl
          · exact hother b (Or.inr (Or.inl rfl)) hab.symm (h ▸ hvt)
          · exact hvx h
          · exact hother b (Or.inr (Or.inl rfl)) hbc (h ▸ hvt)
        · intro h; rcases hx with rfl | rfl | rfl
          · exact hother c (Or.inr (Or.inr rfl)) hac.symm (h ▸ hvt)
          · exact hother c (Or.inr (Or.inr rfl)) hbc.symm (h ▸ hvt)
          · exact hvx h
      have hsub : ({t, p.1, q.1} : S) ⊆ H.filter (f p ∈ ·) := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
        exact ⟨⟨ht, hvt⟩, ⟨(mem_filter.mp (mem_filter.mp p.2).1).1, hf2 p⟩,
          ⟨(mem_filter.mp (mem_filter.mp q.2).1).1, heq ▸ hf2 q⟩⟩
      have htp : t ≠ p.1 := fun h => (mem_filter.mp (mem_filter.mp p.2).1).2 (h ▸ hxt)
      have htq : t ≠ q.1 := fun h => (mem_filter.mp (mem_filter.mp q.2).1).2 (h ▸ hxt)
      have hc := (card_le_card hsub).trans (hlow (f p) hneS.1 hneS.2.1 hneS.2.2)
      rw [card_insert_of_notMem (by simp [htp, htq]), card_pair hne] at hc
      omega
    have hle : Fset.card ≤ (t.erase x).card := by
      have := Fintype.card_le_of_injective (fun u : Fset => (⟨f u, hf1 u⟩ : ↑(t.erase x)))
        (fun u v h => hinj (congrArg Subtype.val h))
      simpa only [Fintype.card_coe] using this
    rw [card_erase_of_mem hxt, h3 t ht] at hle
    have hQle : Q.card ≤ Fset.card := card_le_card hQsub
    omega
  -- At most one triple in a star can meet the opposite m-triple!
  have uniq_hit_opp {x y z : V} (hyz : y ≠ z) {m : B} (hm : m ∈ H) (hxm : x ∉ m)
      (hym : y ∈ m) (hzm : z ∈ m) {t1 t2 : B} (ht1 : t1 ∈ H ∧ x ∈ t1 ∧ y ∉ t1 ∧ z ∉ t1)
      (ht2 : t2 ∈ H ∧ x ∈ t2 ∧ y ∉ t2 ∧ z ∉ t2) (hne : t1 ≠ t2)
      (hm1 : (t1 ∩ m).Nonempty) (hm2 : (t2 ∩ m).Nonempty) : False := by
    obtain ⟨v1, hv1⟩ := hm1
    obtain ⟨v2, hv2⟩ := hm2
    have h1 := mem_inter.mp hv1
    have h2 := mem_inter.mp hv2
    have hv1' : v1 ∈ (m.erase y).erase z :=
      mem_erase.mpr ⟨fun h => ht1.2.2.2 (h ▸ h1.1), mem_erase.mpr ⟨fun h => ht1.2.2.1 (h ▸ h1.1), h1.2⟩⟩
    have hv2' : v2 ∈ (m.erase y).erase z :=
      mem_erase.mpr ⟨fun h => ht2.2.2.2 (h ▸ h2.1), mem_erase.mpr ⟨fun h => ht2.2.2.1 (h ▸ h2.1), h2.2⟩⟩
    have hcard1 : ((m.erase y).erase z).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, hzm⟩), card_erase_of_mem hym, h3 m hm]
    have hv12 : v1 = v2 := card_le_one.mp (le_of_eq hcard1) v1 hv1' v2 hv2'
    subst hv12
    have hvx : v1 ≠ x := fun h => hxm (h ▸ h1.2)
    have hsub : ({x, v1} : B) ⊆ t1 ∩ t2 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨ht1.2.1, ht2.2.1⟩
      · exact mem_inter.mpr ⟨h1.1, h2.1⟩
    have hc := (card_le_card hsub).trans (hlin t1 ht1.1 t2 ht2.1 hne)
    rw [card_pair hvx.symm] at hc; omega
  -- Helper: build 5-coloring from valid (a1, b1, c1) with triangle-free remainder
  have build (a1 b1 c1 : B) (ha1 : a1 ∈ A) (hb1 : b1 ∈ Bs) (hc1 : c1 ∈ Cs)
      (hda : ¬ (a1 ∩ mbc).Nonempty) (hdb : ¬ (b1 ∩ mac).Nonempty) (hdc : ¬ (c1 ∩ mab).Nonempty)
      (hnt : ∀ t1 ∈ A.erase a1 ∪ Bs.erase b1 ∪ Cs.erase c1,
             ∀ t2 ∈ A.erase a1 ∪ Bs.erase b1 ∪ Cs.erase c1,
             ∀ t3 ∈ A.erase a1 ∪ Bs.erase b1 ∪ Cs.erase c1,
             t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
             (t1 ∩ t2).Nonempty → (t1 ∩ t3).Nonempty → ¬ (t2 ∩ t3).Nonempty) :
      ∃ col : ↑H → Fin 5, ∀ t1 t2, t1 ≠ t2 → (t1.1 ∩ t2.1).Nonempty → col t1 ≠ col t2 := by
    let R := A.erase a1 ∪ Bs.erase b1 ∪ Cs.erase c1
    have hA3' : A.card ≤ 3 := hA3
    have hRc : R.card ≤ 4 := by
      have h1 : (A.erase a1).card ≤ 2 := by rw [card_erase_of_mem ha1]; omega
      have h2 : (Bs.erase b1).card = 1 := by rw [card_erase_of_mem hb1, hB2]
      have h3' : (Cs.erase c1).card = 1 := by rw [card_erase_of_mem hc1, hC2]
      exact (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
    obtain ⟨cR, hcR⟩ := two_color_of_no_triangle hRc hnt
    have hpart (t : B) (ht : t ∈ H) :
        t = mab ∨ t = mac ∨ t = mbc ∨ t ∈ A ∨ t ∈ Bs ∨ t ∈ Cs := by
      have uniq_pair {x y : V} (hxy : x ≠ y) {u v : B} (hu : u ∈ H) (hv : v ∈ H)
          (hxu : x ∈ u) (hyu : y ∈ u) (hxv : x ∈ v) (hyv : y ∈ v) : u = v := by
        by_contra hne
        have hsub : ({x, y} : B) ⊆ u ∩ v := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨‹_›, ‹_›⟩
        have hc := (card_le_card hsub).trans (hlin u hu v hv hne)
        rw [card_pair hxy] at hc; omega
      by_cases ha : a ∈ t
      · by_cases hb : b ∈ t
        · exact Or.inl (uniq_pair hab ht hmab.1 ha hb hmab.2.1 hmab.2.2)
        · by_cases hc : c ∈ t
          · exact Or.inr (Or.inl (uniq_pair hac ht hmac.1 ha hc hmac.2.1 hmac.2.2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨ht, ha, hb, hc⟩))))
      · by_cases hb : b ∈ t
        · by_cases hc : c ∈ t
          · exact Or.inr (Or.inr (Or.inl (uniq_pair hbc ht hmbc.1 hb hc hmbc.2.1 hmbc.2.2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨ht, hb, ha, hc⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨ht, (hcov t ht).resolve_left ha |>.resolve_left hb, ha, hb⟩)))))
    let col : ↑H → Fin 5 := fun t =>
      if t.1 = mab ∨ t.1 = c1 then 0
      else if t.1 = mac ∨ t.1 = b1 then 1
      else if t.1 = mbc ∨ t.1 = a1 then 2
      else if cR t.1 = 0 then 3 else 4
    refine ⟨col, fun t1 t2 hne hi => ?_⟩
    have h12 : t1.1 ≠ t2.1 := fun h => hne (Subtype.ext h)
    have hRmem (t : B) (ht : t ∈ H) (h0 : ¬ (t = mab ∨ t = c1)) (h1 : ¬ (t = mac ∨ t = b1))
        (h2 : ¬ (t = mbc ∨ t = a1)) : t ∈ R := by
      push_neg at h0 h1 h2
      rcases hpart t ht with rfl | rfl | rfl | hA | hB | hC
      · exact (h0.1 rfl).elim
      · exact (h1.1 rfl).elim
      · exact (h2.1 rfl).elim
      · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨h2.2, hA⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨h1.2, hB⟩))
      · exact mem_union_right _ (mem_erase.mpr ⟨h0.2, hC⟩)
    dsimp only [col]
    by_cases h10 : t1.1 = mab ∨ t1.1 = c1
    · rw [if_pos h10]
      by_cases h20 : t2.1 = mab ∨ t2.1 = c1
      · exfalso
        rcases h10 with h10 | h10 <;> rcases h20 with h20 | h20
        · exact h12 (h10.trans h20.symm)
        · exact hdc (by rw [← h20, ← h10]; simpa [inter_comm] using hi)
        · exact hdc (by rw [← h10, ← h20]; exact hi)
        · exact h12 (h10.trans h20.symm)
      · rw [if_neg h20]; split_ifs <;> decide
    · rw [if_neg h10]
      by_cases h11 : t1.1 = mac ∨ t1.1 = b1
      · rw [if_pos h11]
        by_cases h20 : t2.1 = mab ∨ t2.1 = c1
        · rw [if_pos h20]; decide
        · rw [if_neg h20]
          by_cases h21 : t2.1 = mac ∨ t2.1 = b1
          · exfalso
            rcases h11 with h11 | h11 <;> rcases h21 with h21 | h21
            · exact h12 (h11.trans h21.symm)
            · exact hdb (by rw [← h21, ← h11]; simpa [inter_comm] using hi)
            · exact hdb (by rw [← h11, ← h21]; exact hi)
            · exact h12 (h11.trans h21.symm)
          · rw [if_neg h21]; split_ifs <;> decide
      · rw [if_neg h11]
        by_cases h12' : t1.1 = mbc ∨ t1.1 = a1
        · rw [if_pos h12']
          by_cases h20 : t2.1 = mab ∨ t2.1 = c1
          · rw [if_pos h20]; decide
          · rw [if_neg h20]
            by_cases h21 : t2.1 = mac ∨ t2.1 = b1
            · rw [if_pos h21]; decide
            · rw [if_neg h21]
              by_cases h22 : t2.1 = mbc ∨ t2.1 = a1
              · exfalso
                rcases h12' with h12' | h12' <;> rcases h22 with h22 | h22
                · exact h12 (h12'.trans h22.symm)
                · exact hda (by rw [← h22, ← h12']; simpa [inter_comm] using hi)
                · exact hda (by rw [← h12', ← h22]; exact hi)
                · exact h12 (h12'.trans h22.symm)
              · rw [if_neg h22]; split_ifs <;> decide
        · rw [if_neg h12']
          by_cases h20 : t2.1 = mab ∨ t2.1 = c1
          · rw [if_pos h20]; split_ifs <;> decide
          · rw [if_neg h20]
            by_cases h21 : t2.1 = mac ∨ t2.1 = b1
            · rw [if_pos h21]; split_ifs <;> decide
            · rw [if_neg h21]
              by_cases h22 : t2.1 = mbc ∨ t2.1 = a1
              · rw [if_pos h22]; split_ifs <;> decide
              · rw [if_neg h22]
                have h1R := hRmem t1.1 t1.2 h10 h11 h12'
                have h2R := hRmem t2.1 t2.2 h20 h21 h22
                have hneR := hcR t1.1 h1R t2.1 h2R h12 hi
                by_cases c1 : cR t1.1 = 0 <;> by_cases c2 : cR t2.1 = 0
                · exact (hneR (c1.trans c2.symm)).elim
                · rw [if_pos c1, if_neg c2]; decide
                · rw [if_neg c1, if_pos c2]; decide
                · exfalso
                  have h1' : cR t1.1 = 1 := by omega
                  have h2' : cR t2.1 = 1 := by omega
                  exact hneR (h1'.trans h2'.symm)
  -- Enumerate Bs = {b1, b2} and Cs = {c1, c2}!
  obtain ⟨b1, b2, hb12, hBseq0⟩ := card_eq_two.mp hB2
  obtain ⟨c1, c2, hc12, hCseq0⟩ := card_eq_two.mp hC2
  have hBseq : Bs = {b1, b2} := hBseq0
  have hCseq : Cs = {c1, c2} := hCseq0
  have hb1 : b1 ∈ Bs := by rw [hBseq]; simp
  have hb2 : b2 ∈ Bs := by rw [hBseq]; simp
  have hc1 : c1 ∈ Cs := by rw [hCseq]; simp
  have hc2 : c2 ∈ Cs := by rw [hCseq]; simp
  -- Disjointness between A, Bs, Cs, and {mab, mac, mbc}
  have hAB_ne {u v : B} (hu : u ∈ A) (hv : v ∈ Bs) : u ≠ v :=
    fun h => (mem_filter.mp hv).2.2.1 (h ▸ (mem_filter.mp hu).2.1)
  have hAC_ne {u v : B} (hu : u ∈ A) (hv : v ∈ Cs) : u ≠ v :=
    fun h => (mem_filter.mp hv).2.2.1 (h ▸ (mem_filter.mp hu).2.1)
  have hBC_ne {u v : B} (hu : u ∈ Bs) (hv : v ∈ Cs) : u ≠ v :=
    fun h => (mem_filter.mp hv).2.2.2 (h ▸ (mem_filter.mp hu).2.1)
  -- Helper: check if (a1, b*, c*) gives triangle-free remainder; by contradiction, assume NO valid choice works!
  by_contra hfail
  have no_valid (a1 b' c' : B) (ha1 : a1 ∈ A) (hb' : b' ∈ Bs) (hc' : c' ∈ Cs)
      (hda : ¬ (a1 ∩ mbc).Nonempty) (hdb : ¬ (b' ∩ mac).Nonempty) (hdc : ¬ (c' ∩ mab).Nonempty) :
      ∃ t1 ∈ A.erase a1 ∪ Bs.erase b' ∪ Cs.erase c',
      ∃ t2 ∈ A.erase a1 ∪ Bs.erase b' ∪ Cs.erase c',
      ∃ t3 ∈ A.erase a1 ∪ Bs.erase b' ∪ Cs.erase c',
      t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
      (t1 ∩ t2).Nonempty ∧ (t1 ∩ t3).Nonempty ∧ (t2 ∩ t3).Nonempty := by
    by_contra hnt
    exact hfail (build a1 b' c' ha1 hb' hc' hda hdb hdc
      fun t1 ht1 t2 ht2 t3 ht3 h12 h13 h23 m12 m13 m23 =>
        hnt ⟨t1, ht1, t2, ht2, t3, ht3, h12, h13, h23, m12, m13, m23⟩)
  -- Convenient wrappers for meet_outside_le2 for A, Bs, Cs!
  have hA_le2 {u : B} (hu : u ∈ A) {v1 v2 v3 : B}
      (hv1 : v1 ∈ H ∧ a ∉ v1) (hv2 : v2 ∈ H ∧ a ∉ v2) (hv3 : v3 ∈ H ∧ a ∉ v3)
      (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
      (m1 : (u ∩ v1).Nonempty) (m2 : (u ∩ v2).Nonempty) (m3 : (u ∩ v3).Nonempty) : False :=
    meet_outside_le2 (Or.inl rfl) (mem_filter.mp hu).1 (mem_filter.mp hu).2.1
      (fun y hy hyne => by
        rcases hy with rfl | rfl | rfl
        · exact (hyne rfl).elim
        · exact (mem_filter.mp hu).2.2.1
        · exact (mem_filter.mp hu).2.2.2)
      hv1 hv2 hv3 h12 h13 h23 m1 m2 m3
  have hB_le2 {u : B} (hu : u ∈ Bs) {v1 v2 v3 : B}
      (hv1 : v1 ∈ H ∧ b ∉ v1) (hv2 : v2 ∈ H ∧ b ∉ v2) (hv3 : v3 ∈ H ∧ b ∉ v3)
      (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
      (m1 : (u ∩ v1).Nonempty) (m2 : (u ∩ v2).Nonempty) (m3 : (u ∩ v3).Nonempty) : False :=
    meet_outside_le2 (Or.inr (Or.inl rfl)) (mem_filter.mp hu).1 (mem_filter.mp hu).2.1
      (fun y hy hyne => by
        rcases hy with rfl | rfl | rfl
        · exact (mem_filter.mp hu).2.2.1
        · exact (hyne rfl).elim
        · exact (mem_filter.mp hu).2.2.2)
      hv1 hv2 hv3 h12 h13 h23 m1 m2 m3
  have hC_le2 {u : B} (hu : u ∈ Cs) {v1 v2 v3 : B}
      (hv1 : v1 ∈ H ∧ c ∉ v1) (hv2 : v2 ∈ H ∧ c ∉ v2) (hv3 : v3 ∈ H ∧ c ∉ v3)
      (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
      (m1 : (u ∩ v1).Nonempty) (m2 : (u ∩ v2).Nonempty) (m3 : (u ∩ v3).Nonempty) : False :=
    meet_outside_le2 (Or.inr (Or.inr rfl)) (mem_filter.mp hu).1 (mem_filter.mp hu).2.1
      (fun y hy hyne => by
        rcases hy with rfl | rfl | rfl
        · exact (mem_filter.mp hu).2.2.1
        · exact (mem_filter.mp hu).2.2.2
        · exact (hyne rfl).elim)
      hv1 hv2 hv3 h12 h13 h23 m1 m2 m3
  -- Helper: any triangle in {a2, a3, b', c'} (with A' ⊆ {a2, a3}) must be one of the 4 explicit triangles!
  -- Actually let's handle |A| = 2 and |A| = 3 separately — both become tiny!
  -- First pick valid b_ok ∈ {b1, b2} (disjoint from mac) and c_ok ∈ {c1, c2} (disjoint from mab)
  have hB_notboth : ¬ ((b1 ∩ mac).Nonempty ∧ (b2 ∩ mac).Nonempty) := fun ⟨h1, h2⟩ =>
    uniq_hit_opp hac hmac.1 hb_not_mac hmac.2.1 hmac.2.2 (mem_filter.mp hb1) (mem_filter.mp hb2) hb12 h1 h2
  have hC_notboth : ¬ ((c1 ∩ mab).Nonempty ∧ (c2 ∩ mab).Nonempty) := fun ⟨h1, h2⟩ =>
    uniq_hit_opp hab hmab.1 hc_not_mab hmab.2.1 hmab.2.2 (mem_filter.mp hc1) (mem_filter.mp hc2) hc12 h1 h2
  rcases Nat.eq_or_lt_of_le hA2 with hAeq2 | hAgt2
  · -- Case |A| = 2: A = {a1, a2}, remainder has ONLY 3 elements {a', b', c'}!
    obtain ⟨a1, a2, ha12, hAseq0⟩ := card_eq_two.mp hAeq2.symm
    have hAseq : A = {a1, a2} := hAseq0
    have ha1 : a1 ∈ A := by rw [hAseq]; simp
    have ha2 : a2 ∈ A := by rw [hAseq]; simp
    have hA_notboth : ¬ ((a1 ∩ mbc).Nonempty ∧ (a2 ∩ mbc).Nonempty) := fun ⟨h1, h2⟩ =>
      uniq_hit_opp hbc hmbc.1 ha_not_mbc hmbc.2.1 hmbc.2.2 (mem_filter.mp ha1) (mem_filter.mp ha2) ha12 h1 h2
    -- Helper: for any valid choice (a*, b*, c*), the 3 remaining elements {a', b', c'} MUST form a triangle!
    have tri3 (a_use a_rem b_use b_rem c_use c_rem : B)
        (hAs : A = {a_use, a_rem}) (hBs' : Bs = {b_use, b_rem}) (hCs' : Cs = {c_use, c_rem})
        (hane : a_use ≠ a_rem) (hbne : b_use ≠ b_rem) (hcne : c_use ≠ c_rem)
        (hda : ¬ (a_use ∩ mbc).Nonempty) (hdb : ¬ (b_use ∩ mac).Nonempty) (hdc : ¬ (c_use ∩ mab).Nonempty) :
        (a_rem ∩ b_rem).Nonempty ∧ (a_rem ∩ c_rem).Nonempty ∧ (b_rem ∩ c_rem).Nonempty := by
      have ha_u : a_use ∈ A := hAs.symm ▸ by simp
      have ha_r : a_rem ∈ A := hAs.symm ▸ by simp
      have hb_u : b_use ∈ Bs := hBs'.symm ▸ by simp
      have hb_r : b_rem ∈ Bs := hBs'.symm ▸ by simp
      have hc_u : c_use ∈ Cs := hCs'.symm ▸ by simp
      have hc_r : c_rem ∈ Cs := hCs'.symm ▸ by simp
      obtain ⟨t1, ht1, t2, ht2, t3, ht3, h12, h13, h23, m12, m13, m23⟩ :=
        no_valid a_use b_use c_use ha_u hb_u hc_u hda hdb hdc
      have hReq : A.erase a_use ∪ Bs.erase b_use ∪ Cs.erase c_use = {a_rem, b_rem, c_rem} := by
        rw [hAs, hBs', hCs', erase_insert (by simp [hane]), erase_insert (by simp [hbne]),
            erase_insert (by simp [hcne])]
        ext x; simp [or_assoc]
      rw [hReq] at ht1 ht2 ht3
      simp only [mem_insert, mem_singleton] at ht1 ht2 ht3
      rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl <;> rcases ht3 with rfl | rfl | rfl
      all_goals first
        | exact (h12 rfl).elim
        | exact (h13 rfl).elim
        | exact (h23 rfl).elim
        | exact ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m13, by simpa [inter_comm] using m23⟩
        | exact ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m12, by simpa [inter_comm] using m23⟩
        | exact ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m23, by simpa [inter_comm] using m13⟩
        | exact ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m12, by simpa [inter_comm] using m13⟩
        | exact ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m23, by simpa [inter_comm] using m12⟩
        | exact ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m13, by simpa [inter_comm] using m12⟩
    -- Notice: if b_rem meets BOTH a_rem AND c_rem, then b_rem CANNOT meet mac (else 3 outside hits!)
    -- So b_rem is ALSO disjoint from mac! Thus we can swap b_use <-> b_rem!
    -- Pick ANY valid (a_use, b_use, c_use):
    have ex_a : ∃ a_use a_rem, A = {a_use, a_rem} ∧ a_use ≠ a_rem ∧ ¬ (a_use ∩ mbc).Nonempty := by
      by_cases h : (a1 ∩ mbc).Nonempty
      · exact ⟨a2, a1, by rw [hAseq, pair_comm], ha12.symm, fun h2 => hA_notboth ⟨h, h2⟩⟩
      · exact ⟨a1, a2, hAseq, ha12, h⟩
    have ex_b : ∃ b_use b_rem, Bs = {b_use, b_rem} ∧ b_use ≠ b_rem ∧ ¬ (b_use ∩ mac).Nonempty := by
      by_cases h : (b1 ∩ mac).Nonempty
      · exact ⟨b2, b1, by rw [hBseq, pair_comm], hb12.symm, fun h2 => hB_notboth ⟨h, h2⟩⟩
      · exact ⟨b1, b2, hBseq, hb12, h⟩
    have ex_c : ∃ c_use c_rem, Cs = {c_use, c_rem} ∧ c_use ≠ c_rem ∧ ¬ (c_use ∩ mab).Nonempty := by
      by_cases h : (c1 ∩ mab).Nonempty
      · exact ⟨c2, c1, by rw [hCseq, pair_comm], hc12.symm, fun h2 => hC_notboth ⟨h, h2⟩⟩
      · exact ⟨c1, c2, hCseq, hc12, h⟩
    obtain ⟨au, ar, hAs, hane, hda⟩ := ex_a
    obtain ⟨bu, br, hBs', hbne, hdb⟩ := ex_b
    obtain ⟨cu, cr, hCs', hcne, hdc⟩ := ex_c
    have har : ar ∈ A := hAs.symm ▸ by simp
    have hbr : br ∈ Bs := hBs'.symm ▸ by simp
    have hcr : cr ∈ Cs := hCs'.symm ▸ by simp
    have hbu : bu ∈ Bs := hBs'.symm ▸ by simp
    have hcu : cu ∈ Cs := hCs'.symm ▸ by simp
    obtain ⟨hab_r, hac_r, hbc_r⟩ := tri3 au ar bu br cu cr hAs hBs' hCs' hane hbne hcne hda hdb hdc
    -- Since br meets ar AND cr, br CANNOT meet mac (else 3 outside hits for br)!
    have hdb_r : ¬ (br ∩ mac).Nonempty := fun hm =>
      hB_le2 hbr ⟨(mem_filter.mp har).1, (mem_filter.mp har).2.2.1⟩
        ⟨(mem_filter.mp hcr).1, (mem_filter.mp hcr).2.2.2⟩ ⟨hmac.1, hb_not_mac⟩
        (hAC_ne har hcr) (fun h => (mem_filter.mp har).2.2.2 (h ▸ hmac.2.2))
        (fun h => (mem_filter.mp hcr).2.2.1 (h ▸ hmac.2.1))
        (by simpa [inter_comm] using hab_r) hbc_r hm
    -- Swap bu <-> br: now ar must ALSO meet bu!
    have hBs_swap : Bs = {br, bu} := by rw [hBs']; ext x; simp [or_comm]
    obtain ⟨hab_u, _, _⟩ := tri3 au ar br bu cu cr hAs hBs_swap hCs' hane hbne.symm hcne hda hdb_r hdc
    -- Now ar meets br, bu, AND cr — THREE distinct triples outside A! Contradiction!
    exact hA_le2 har ⟨(mem_filter.mp hbr).1, (mem_filter.mp hbr).2.2.1⟩
      ⟨(mem_filter.mp hbu).1, (mem_filter.mp hbu).2.2.1⟩
      ⟨(mem_filter.mp hcr).1, (mem_filter.mp hcr).2.2.1⟩
      hbne.symm (hBC_ne hbr hcr) (hBC_ne hbu hcr) hab_r hab_u hac_r
  · -- Case |A| = 3: A = {a1, a2, a3}!
    have hA3' : A.card ≤ 3 := hA3
    have hAgt2' : 2 < A.card := hAgt2
    have hAeq3 : A.card = 3 := by omega
    obtain ⟨a1, a2, a3, ha12, ha13, ha23, hAseq⟩ := card_eq_three.mp hAeq3
    have ha1 : a1 ∈ A := hAseq.symm ▸ by simp
    have ha2 : a2 ∈ A := hAseq.symm ▸ by simp
    have ha3 : a3 ∈ A := hAseq.symm ▸ by simp
    -- Helper: for any valid (a_use, b_use, c_use) with A = {a_use, x, y}, Bs = {b_use, br}, Cs = {c_use, cr},
    -- the triangle in {x, y, br, cr} is one of 4 triangles: {x,y,br}, {x,y,cr}, {x,br,cr}, {y,br,cr}!
    have tri4 (au x y bu br cu cr : B)
        (hAs : A = {au, x, y}) (hBs' : Bs = {bu, br}) (hCs' : Cs = {cu, cr})
        (hux : au ≠ x) (huy : au ≠ y) (hxy : x ≠ y) (hbne : bu ≠ br) (hcne : cu ≠ cr)
        (hda : ¬ (au ∩ mbc).Nonempty) (hdb : ¬ (bu ∩ mac).Nonempty) (hdc : ¬ (cu ∩ mab).Nonempty) :
        ((x ∩ br).Nonempty ∧ (y ∩ br).Nonempty) ∨
        ((x ∩ cr).Nonempty ∧ (y ∩ cr).Nonempty) ∨
        ((x ∩ br).Nonempty ∧ (x ∩ cr).Nonempty ∧ (br ∩ cr).Nonempty) ∨
        ((y ∩ br).Nonempty ∧ (y ∩ cr).Nonempty ∧ (br ∩ cr).Nonempty) := by
      have hau : au ∈ A := hAs.symm ▸ by simp
      have hbu : bu ∈ Bs := hBs'.symm ▸ by simp
      have hcu : cu ∈ Cs := hCs'.symm ▸ by simp
      obtain ⟨t1, ht1, t2, ht2, t3, ht3, h12, h13, h23, m12, m13, m23⟩ :=
        no_valid au bu cu hau hbu hcu hda hdb hdc
      have hReq : A.erase au ∪ Bs.erase bu ∪ Cs.erase cu = {x, y, br, cr} := by
        rw [hAs, hBs', hCs', erase_insert (by simp [hux, huy]),
            erase_insert (by simp [hbne]), erase_insert (by simp [hcne])]
        ext w; simp [or_assoc]
      rw [hReq] at ht1 ht2 ht3
      simp only [mem_insert, mem_singleton] at ht1 ht2 ht3
      rcases ht1 with rfl | rfl | rfl | rfl <;>
        rcases ht2 with rfl | rfl | rfl | rfl <;>
        rcases ht3 with rfl | rfl | rfl | rfl
      all_goals first
        | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim
        | exact Or.inl ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m23⟩
        | exact Or.inl ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m23⟩
        | exact Or.inl ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m13⟩
        | exact Or.inl ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m12⟩
        | exact Or.inl ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m12⟩
        | exact Or.inl ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m13⟩
        | exact Or.inr (Or.inl ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m23⟩)
        | exact Or.inr (Or.inl ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m23⟩)
        | exact Or.inr (Or.inl ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m13⟩)
        | exact Or.inr (Or.inl ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m12⟩)
        | exact Or.inr (Or.inl ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m12⟩)
        | exact Or.inr (Or.inl ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m13⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m13, by simpa [inter_comm] using m23⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m12, by simpa [inter_comm] using m23⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m23, by simpa [inter_comm] using m13⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m12, by simpa [inter_comm] using m13⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m23, by simpa [inter_comm] using m12⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m13, by simpa [inter_comm] using m12⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m13, by simpa [inter_comm] using m23⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m12, by simpa [inter_comm] using m23⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by simpa [inter_comm] using m12, by simpa [inter_comm] using m23, by simpa [inter_comm] using m13⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m12, by simpa [inter_comm] using m13⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by simpa [inter_comm] using m13, by simpa [inter_comm] using m23, by simpa [inter_comm] using m12⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by simpa [inter_comm] using m23, by simpa [inter_comm] using m13, by simpa [inter_comm] using m12⟩))
    -- Pick valid au ∈ A (avoiding mbc), bu ∈ Bs (avoiding mac), cu ∈ Cs (avoiding mab)!
    have ex_a : ∃ au x y, A = {au, x, y} ∧ au ≠ x ∧ au ≠ y ∧ x ≠ y ∧ ¬ (au ∩ mbc).Nonempty := by
      by_cases h1 : (a1 ∩ mbc).Nonempty
      · have h2 : ¬ (a2 ∩ mbc).Nonempty := fun h =>
          uniq_hit_opp hbc hmbc.1 ha_not_mbc hmbc.2.1 hmbc.2.2 (mem_filter.mp ha1) (mem_filter.mp ha2) ha12 h1 h
        exact ⟨a2, a1, a3, by rw [hAseq]; ext w; simp [or_comm, or_left_comm], ha12.symm, ha23, ha13, h2⟩
      · exact ⟨a1, a2, a3, hAseq, ha12, ha13, ha23, h1⟩
    have ex_b : ∃ bu br, Bs = {bu, br} ∧ bu ≠ br ∧ ¬ (bu ∩ mac).Nonempty := by
      by_cases h : (b1 ∩ mac).Nonempty
      · exact ⟨b2, b1, by rw [hBseq, pair_comm], hb12.symm, fun h2 => hB_notboth ⟨h, h2⟩⟩
      · exact ⟨b1, b2, hBseq, hb12, h⟩
    have ex_c : ∃ cu cr, Cs = {cu, cr} ∧ cu ≠ cr ∧ ¬ (cu ∩ mab).Nonempty := by
      by_cases h : (c1 ∩ mab).Nonempty
      · exact ⟨c2, c1, by rw [hCseq, pair_comm], hc12.symm, fun h2 => hC_notboth ⟨h, h2⟩⟩
      · exact ⟨c1, c2, hCseq, hc12, h⟩
    obtain ⟨au, x, y, hAs, hux, huy, hxy, hda⟩ := ex_a
    obtain ⟨bu, br, hBs', hbne, hdb⟩ := ex_b
    obtain ⟨cu, cr, hCs', hcne, hdc⟩ := ex_c
    have hau : au ∈ A := hAs.symm ▸ by simp
    have hxA : x ∈ A := hAs.symm ▸ by simp
    have hyA : y ∈ A := hAs.symm ▸ by simp
    have hbu : bu ∈ Bs := hBs'.symm ▸ by simp
    have hbr : br ∈ Bs := hBs'.symm ▸ by simp
    have hcu : cu ∈ Cs := hCs'.symm ▸ by simp
    have hcr : cr ∈ Cs := hCs'.symm ▸ by simp
    have hBs_swap : Bs = {br, bu} := by rw [hBs']; ext w; simp [or_comm]
    have hCs_swap : Cs = {cr, cu} := by rw [hCs']; ext w; simp [or_comm]
    -- Helper: if b' ∈ Bs meets BOTH x and y, then b' avoids mac (so b' is usable!) AND b' meets no c' ∈ Cs!
    have b_heavy_props {b' : B} (hb' : b' ∈ Bs) (hbx : (x ∩ b').Nonempty) (hby : (y ∩ b').Nonempty) :
        ¬ (b' ∩ mac).Nonempty ∧ ∀ c' ∈ Cs, ¬ (b' ∩ c').Nonempty := by
      refine ⟨fun hm => hB_le2 hb' ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.1⟩
        ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.1⟩ ⟨hmac.1, hb_not_mac⟩
        hxy (fun h => (mem_filter.mp hxA).2.2.2 (h ▸ hmac.2.2))
        (fun h => (mem_filter.mp hyA).2.2.2 (h ▸ hmac.2.2))
        (by simpa [inter_comm] using hbx) (by simpa [inter_comm] using hby) hm,
        fun c' hc' hm => hB_le2 hb' ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.1⟩
        ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.1⟩
        ⟨(mem_filter.mp hc').1, (mem_filter.mp hc').2.2.2⟩
        hxy (hAC_ne hxA hc') (hAC_ne hyA hc')
        (by simpa [inter_comm] using hbx) (by simpa [inter_comm] using hby) hm⟩
    have c_heavy_props {c' : B} (hc' : c' ∈ Cs) (hcx : (x ∩ c').Nonempty) (hcy : (y ∩ c').Nonempty) :
        ¬ (c' ∩ mab).Nonempty ∧ ∀ b' ∈ Bs, ¬ (b' ∩ c').Nonempty := by
      refine ⟨fun hm => hC_le2 hc' ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.2⟩
        ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.2⟩ ⟨hmab.1, hc_not_mab⟩
        hxy (fun h => (mem_filter.mp hxA).2.2.1 (h ▸ hmab.2.2))
        (fun h => (mem_filter.mp hyA).2.2.1 (h ▸ hmab.2.2))
        (by simpa [inter_comm] using hcx) (by simpa [inter_comm] using hcy) hm,
        fun b' hb' hm => hC_le2 hc' ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.2⟩
        ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.2⟩
        ⟨(mem_filter.mp hb').1, (mem_filter.mp hb').2.2.2⟩
        hxy (hAB_ne hxA hb') (hAB_ne hyA hb')
        (by simpa [inter_comm] using hcx) (by simpa [inter_comm] using hcy) (by simpa [inter_comm] using hm)⟩
    -- Helper: if BOTH b1, b2 meet BOTH x and y, then x and y are full on Bs → switch au to x!
    have not_both_B_heavy : ¬ (((x ∩ bu).Nonempty ∧ (y ∩ bu).Nonempty) ∧
        ((x ∩ br).Nonempty ∧ (y ∩ br).Nonempty)) := by
      rintro ⟨⟨hxu, hyu⟩, ⟨hxr, hyr⟩⟩
      -- x meets bu and br, so x avoids mbc, and x avoids ALL Cs!
      have hx_mbc : ¬ (x ∩ mbc).Nonempty := fun hm =>
        hA_le2 hxA ⟨(mem_filter.mp hbu).1, (mem_filter.mp hbu).2.2.1⟩
          ⟨(mem_filter.mp hbr).1, (mem_filter.mp hbr).2.2.1⟩ ⟨hmbc.1, ha_not_mbc⟩
          hbne (fun h => (mem_filter.mp hbu).2.2.2 (h ▸ hmbc.2.2))
          (fun h => (mem_filter.mp hbr).2.2.2 (h ▸ hmbc.2.2)) hxu hxr hm
      have hy_noC (c' : B) (hc' : c' ∈ Cs) : ¬ (y ∩ c').Nonempty := fun hm =>
        hA_le2 hyA ⟨(mem_filter.mp hbu).1, (mem_filter.mp hbu).2.2.1⟩
          ⟨(mem_filter.mp hbr).1, (mem_filter.mp hbr).2.2.1⟩
          ⟨(mem_filter.mp hc').1, (mem_filter.mp hc').2.2.1⟩
          hbne (hBC_ne hbu hc') (hBC_ne hbr hc') hyu hyr hm
      have hbr_noau : ¬ (au ∩ br).Nonempty := fun hm =>
        hB_le2 hbr ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.1⟩
          ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.1⟩
          ⟨(mem_filter.mp hau).1, (mem_filter.mp hau).2.2.1⟩
          hxy hux.symm huy.symm (by simpa [inter_comm] using hxr)
          (by simpa [inter_comm] using hyr) (by simpa [inter_comm] using hm)
      have hbr_noC : ¬ (br ∩ cr).Nonempty := (b_heavy_props hbr hxr hyr).2 cr hcr
      have hAs_swap : A = {x, au, y} := by rw [hAs]; ext w; simp [or_comm, or_left_comm]
      rcases tri4 x au y bu br cu cr hAs_swap hBs' hCs' hux.symm hxy huy hbne hcne hx_mbc hdb hdc with
        ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
      · exact hbr_noau h1
      · exact hy_noC cr hcr h2
      · exact hbr_noau h1
      · exact hy_noC cr hcr h2
    have not_both_C_heavy : ¬ (((x ∩ cu).Nonempty ∧ (y ∩ cu).Nonempty) ∧
        ((x ∩ cr).Nonempty ∧ (y ∩ cr).Nonempty)) := by
      rintro ⟨⟨hxu, hyu⟩, ⟨hxr, hyr⟩⟩
      have hx_mbc : ¬ (x ∩ mbc).Nonempty := fun hm =>
        hA_le2 hxA ⟨(mem_filter.mp hcu).1, (mem_filter.mp hcu).2.2.1⟩
          ⟨(mem_filter.mp hcr).1, (mem_filter.mp hcr).2.2.1⟩ ⟨hmbc.1, ha_not_mbc⟩
          hcne (fun h => (mem_filter.mp hcu).2.2.2 (h ▸ hmbc.2.1))
          (fun h => (mem_filter.mp hcr).2.2.2 (h ▸ hmbc.2.1)) hxu hxr hm
      have hy_noB (b' : B) (hb' : b' ∈ Bs) : ¬ (y ∩ b').Nonempty := fun hm =>
        hA_le2 hyA ⟨(mem_filter.mp hcu).1, (mem_filter.mp hcu).2.2.1⟩
          ⟨(mem_filter.mp hcr).1, (mem_filter.mp hcr).2.2.1⟩
          ⟨(mem_filter.mp hb').1, (mem_filter.mp hb').2.2.1⟩
          hcne (hBC_ne hb' hcu).symm (hBC_ne hb' hcr).symm hyu hyr hm
      have hcr_noau : ¬ (au ∩ cr).Nonempty := fun hm =>
        hC_le2 hcr ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.2⟩
          ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.2⟩
          ⟨(mem_filter.mp hau).1, (mem_filter.mp hau).2.2.2⟩
          hxy hux.symm huy.symm (by simpa [inter_comm] using hxr)
          (by simpa [inter_comm] using hyr) (by simpa [inter_comm] using hm)
      have hAs_swap : A = {x, au, y} := by rw [hAs]; ext w; simp [or_comm, or_left_comm]
      rcases tri4 x au y bu br cu cr hAs_swap hBs' hCs' hux.symm hxy huy hbne hcne hx_mbc hdb hdc with
        ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h2, _, _⟩
      · exact hy_noB br hbr h2
      · exact hcr_noau h1
      · exact hcr_noau h1
      · exact hy_noB br hbr h2
    -- Now normalize (bu, br) so br is NOT heavy (if br is heavy, swap bu <-> br since br avoids mac!),
    -- and normalize (cu, cr) so cr is NOT heavy!
    have norm_b : ∃ b_u b_r, Bs = {b_u, b_r} ∧ b_u ≠ b_r ∧ ¬ (b_u ∩ mac).Nonempty ∧
        ¬ ((x ∩ b_r).Nonempty ∧ (y ∩ b_r).Nonempty) := by
      by_cases h : (x ∩ br).Nonempty ∧ (y ∩ br).Nonempty
      · refine ⟨br, bu, hBs_swap, hbne.symm, (b_heavy_props hbr h.1 h.2).1, fun h2 => not_both_B_heavy ⟨h2, h⟩⟩
      · exact ⟨bu, br, hBs', hbne, hdb, h⟩
    have norm_c : ∃ c_u c_r, Cs = {c_u, c_r} ∧ c_u ≠ c_r ∧ ¬ (c_u ∩ mab).Nonempty ∧
        ¬ ((x ∩ c_r).Nonempty ∧ (y ∩ c_r).Nonempty) := by
      by_cases h : (x ∩ cr).Nonempty ∧ (y ∩ cr).Nonempty
      · refine ⟨cr, cu, hCs_swap, hcne.symm, (c_heavy_props hcr h.1 h.2).1, fun h2 => not_both_C_heavy ⟨h2, h⟩⟩
      · exact ⟨cu, cr, hCs', hcne, hdc, h⟩
    obtain ⟨bu', br', hBs1, hbne1, hdb1, hbr_nh⟩ := norm_b
    obtain ⟨cu', cr', hCs1, hcne1, hdc1, hcr_nh⟩ := norm_c
    have hbu1 : bu' ∈ Bs := hBs1.symm ▸ by simp
    have hbr1 : br' ∈ Bs := hBs1.symm ▸ by simp
    have hcu1 : cu' ∈ Cs := hCs1.symm ▸ by simp
    have hcr1 : cr' ∈ Cs := hCs1.symm ▸ by simp
    -- Apply tri4 to (au, x, y, bu', br', cu', cr'): since br', cr' are NOT heavy,
    -- we MUST get a triangle {z, br', cr'} for some z ∈ {x, y}!
    have htri1 := tri4 au x y bu' br' cu' cr' hAs hBs1 hCs1 hux huy hxy hbne1 hcne1 hda hdb1 hdc1
    have htri_xy : ((x ∩ br').Nonempty ∧ (x ∩ cr').Nonempty ∧ (br' ∩ cr').Nonempty) ∨
        ((y ∩ br').Nonempty ∧ (y ∩ cr').Nonempty ∧ (br' ∩ cr').Nonempty) :=
      htri1.resolve_left hbr_nh |>.resolve_left hcr_nh
    -- Notice: br' meets z ∈ {x, y} AND cr', so br' CANNOT meet mac (else 3 outside hits)!
    -- AND cr' meets z ∈ {x, y} AND br', so cr' CANNOT meet mab (else 3 outside hits)!
    have hbr_nomac : ¬ (br' ∩ mac).Nonempty := by
      rcases htri_xy with ⟨h1, _, h3'⟩ | ⟨h1, _, h3'⟩
      · exact fun hm => hB_le2 hbr1 ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.1⟩
          ⟨(mem_filter.mp hcr1).1, (mem_filter.mp hcr1).2.2.2⟩ ⟨hmac.1, hb_not_mac⟩
          (hAC_ne hxA hcr1) (fun h => (mem_filter.mp hxA).2.2.2 (h ▸ hmac.2.2))
          (fun h => (mem_filter.mp hcr1).2.2.1 (h ▸ hmac.2.1))
          (by simpa [inter_comm] using h1) h3' hm
      · exact fun hm => hB_le2 hbr1 ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.1⟩
          ⟨(mem_filter.mp hcr1).1, (mem_filter.mp hcr1).2.2.2⟩ ⟨hmac.1, hb_not_mac⟩
          (hAC_ne hyA hcr1) (fun h => (mem_filter.mp hyA).2.2.2 (h ▸ hmac.2.2))
          (fun h => (mem_filter.mp hcr1).2.2.1 (h ▸ hmac.2.1))
          (by simpa [inter_comm] using h1) h3' hm
    -- Now check bu' (swap bu' <-> br')!
    have hBs1_swap : Bs = {br', bu'} := by rw [hBs1]; ext w; simp [or_comm]
    -- Can cr' meet bu' as well? NO! Because cr' already meets z ∈ {x, y} AND br' (2 outside hits)!
    have hcr_nobu : ¬ (bu' ∩ cr').Nonempty := by
      rcases htri_xy with ⟨_, h2, h3'⟩ | ⟨_, h2, h3'⟩
      · exact fun hm => hC_le2 hcr1 ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.2⟩
          ⟨(mem_filter.mp hbr1).1, (mem_filter.mp hbr1).2.2.2⟩
          ⟨(mem_filter.mp hbu1).1, (mem_filter.mp hbu1).2.2.2⟩
          (hAB_ne hxA hbr1) (hAB_ne hxA hbu1) hbne1.symm
          (by simpa [inter_comm] using h2) (by simpa [inter_comm] using h3') (by simpa [inter_comm] using hm)
      · exact fun hm => hC_le2 hcr1 ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.2⟩
          ⟨(mem_filter.mp hbr1).1, (mem_filter.mp hbr1).2.2.2⟩
          ⟨(mem_filter.mp hbu1).1, (mem_filter.mp hbu1).2.2.2⟩
          (hAB_ne hyA hbr1) (hAB_ne hyA hbu1) hbne1.symm
          (by simpa [inter_comm] using h2) (by simpa [inter_comm] using h3') (by simpa [inter_comm] using hm)
    -- Apply tri4 to (au, x, y, br', bu', cu', cr'): cr' is not heavy AND ¬(bu' ∩ cr'), so bu' MUST BE HEAVY!
    have hbu_heavy : (x ∩ bu').Nonempty ∧ (y ∩ bu').Nonempty := by
      rcases tri4 au x y br' bu' cu' cr' hAs hBs1_swap hCs1 hux huy hxy hbne1.symm hcne1 hda hbr_nomac hdc1 with
        h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h
      · exact (hcr_nh h).elim
      · exact (hcr_nobu h).elim
      · exact (hcr_nobu h).elim
    -- Symmetrically, cu' MUST BE HEAVY!
    have hcr_nomab : ¬ (cr' ∩ mab).Nonempty := by
      rcases htri_xy with ⟨_, h2, h3'⟩ | ⟨_, h2, h3'⟩
      · exact fun hm => hC_le2 hcr1 ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.2⟩
          ⟨(mem_filter.mp hbr1).1, (mem_filter.mp hbr1).2.2.2⟩ ⟨hmab.1, hc_not_mab⟩
          (hAB_ne hxA hbr1) (fun h => (mem_filter.mp hxA).2.2.1 (h ▸ hmab.2.2))
          (fun h => (mem_filter.mp hbr1).2.2.1 (h ▸ hmab.2.1))
          (by simpa [inter_comm] using h2) (by simpa [inter_comm] using h3') hm
      · exact fun hm => hC_le2 hcr1 ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.2⟩
          ⟨(mem_filter.mp hbr1).1, (mem_filter.mp hbr1).2.2.2⟩ ⟨hmab.1, hc_not_mab⟩
          (hAB_ne hyA hbr1) (fun h => (mem_filter.mp hyA).2.2.1 (h ▸ hmab.2.2))
          (fun h => (mem_filter.mp hbr1).2.2.1 (h ▸ hmab.2.1))
          (by simpa [inter_comm] using h2) (by simpa [inter_comm] using h3') hm
    have hbr_nocu : ¬ (br' ∩ cu').Nonempty := by
      rcases htri_xy with ⟨h1, _, h3'⟩ | ⟨h1, _, h3'⟩
      · exact fun hm => hB_le2 hbr1 ⟨(mem_filter.mp hxA).1, (mem_filter.mp hxA).2.2.1⟩
          ⟨(mem_filter.mp hcr1).1, (mem_filter.mp hcr1).2.2.2⟩
          ⟨(mem_filter.mp hcu1).1, (mem_filter.mp hcu1).2.2.2⟩
          (hAC_ne hxA hcr1) (hAC_ne hxA hcu1) hcne1.symm
          (by simpa [inter_comm] using h1) h3' hm
      · exact fun hm => hB_le2 hbr1 ⟨(mem_filter.mp hyA).1, (mem_filter.mp hyA).2.2.1⟩
          ⟨(mem_filter.mp hcr1).1, (mem_filter.mp hcr1).2.2.2⟩
          ⟨(mem_filter.mp hcu1).1, (mem_filter.mp hcu1).2.2.2⟩
          (hAC_ne hyA hcr1) (hAC_ne hyA hcu1) hcne1.symm
          (by simpa [inter_comm] using h1) h3' hm
    have hCs1_swap : Cs = {cr', cu'} := by rw [hCs1]; ext w; simp [or_comm]
    have hcu_heavy : (x ∩ cu').Nonempty ∧ (y ∩ cu').Nonempty := by
      rcases tri4 au x y bu' br' cr' cu' hAs hBs1 hCs1_swap hux huy hxy hbne1 hcne1.symm hda hdb1 hcr_nomab with
        h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact (hbr_nh h).elim
      · exact h
      · exact (hbr_nocu h).elim
      · exact (hbr_nocu h).elim
    -- CONTRADICTION! z ∈ {x, y} meets bu', cu', AND br' — THREE distinct triples outside A!
    rcases htri_xy with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact hA_le2 hxA ⟨(mem_filter.mp hbu1).1, (mem_filter.mp hbu1).2.2.1⟩
        ⟨(mem_filter.mp hcu1).1, (mem_filter.mp hcu1).2.2.1⟩
        ⟨(mem_filter.mp hbr1).1, (mem_filter.mp hbr1).2.2.1⟩
        (hBC_ne hbu1 hcu1) hbne1 (hBC_ne hbr1 hcu1).symm hbu_heavy.1 hcu_heavy.1 h1
    · exact hA_le2 hyA ⟨(mem_filter.mp hbu1).1, (mem_filter.mp hbu1).2.2.1⟩
        ⟨(mem_filter.mp hcu1).1, (mem_filter.mp hcu1).2.2.1⟩
        ⟨(mem_filter.mp hbr1).1, (mem_filter.mp hbr1).2.2.1⟩
        (hBC_ne hbu1 hcu1) hbne1 (hBC_ne hbr1 hcu1).symm hbu_heavy.2 hcu_heavy.2 h1

theorem five_color_of_three_high_td {T : S} (h3 : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (hdeg1 : ∃ x : V, td T x ≤ 1)
    (hT : T.card ≤ 10)
    (hS : (univ.filter fun v : V => 3 ≤ td T v).card ≤ 3) :
    ∃ c : ↑T → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  -- Strong induction on H.card for any H ⊆ T
  suffices hmain : ∀ n : ℕ, ∀ H : S, H.card = n →
      (∀ a ∈ H, a.card = 3) →
      (∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1) →
      (∃ x : V, td H x ≤ 1) → H.card ≤ 10 →
      (univ.filter fun v : V => 3 ≤ td H v).card ≤ 3 →
      ∃ c : ↑H → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B by
    exact hmain T.card T rfl h3 hlin hdeg1 hT hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hcard h3H hlinH hdeg1H hH10 hSH
    -- Step 1: peel any triple of degree ≤ 4 in G(H)
    by_cases hpeel : ∃ t ∈ H, ((H.erase t).filter fun u => (t ∩ u).Nonempty).card ≤ 4
    · obtain ⟨t, htH, htdeg⟩ := hpeel
      have hsub : H.erase t ⊆ H := erase_subset t H
      have htd_le (v : V) : td (H.erase t) v ≤ td H v :=
        card_le_card (filter_subset_filter _ hsub)
      have hlt : (H.erase t).card < n := by rw [card_erase_of_mem htH, hcard]; have := card_pos.mpr ⟨t, htH⟩; omega
      obtain ⟨c0, hc0⟩ := ih (H.erase t).card hlt (H.erase t) rfl
        (fun a ha => h3H a (hsub ha)) (fun a ha b hb => hlinH a (hsub ha) b (hsub hb))
        (by obtain ⟨x, hx⟩ := hdeg1H; exact ⟨x, (htd_le x).trans hx⟩)
        (by omega)
        ((card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans (htd_le v)⟩).trans hSH)
      let N := (H.erase t).attach.filter fun u => (t ∩ u.1).Nonempty
      have hNcard : (N.image c0).card ≤ 4 := by
        refine card_image_le.trans ?_
        have hbij : N.card = ((H.erase t).filter fun u => (t ∩ u).Nonempty).card := by
          refine card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, (mem_filter.mp hu).1⟩,
              mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hu).2⟩, rfl⟩)
        omega
      obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := N.image c0) (t := (univ : Finset (Fin 5))) (by rw [card_univ, Fintype.card_fin]; omega)
      refine ⟨fun u => if hu : u.1 = t then γ else c0 ⟨u.1, mem_erase.mpr ⟨hu, u.2⟩⟩, ?_⟩
      intro u1 u2 hne hi
      have h12 : u1.1 ≠ u2.1 := fun h => hne (Subtype.ext h)
      dsimp only
      by_cases h1 : u1.1 = t <;> by_cases h2 : u2.1 = t
      · exact (h12 (h1.trans h2.symm)).elim
      · rw [dif_pos h1, dif_neg h2]
        intro heq
        apply hγ
        refine mem_image.mpr ⟨⟨u2.1, mem_erase.mpr ⟨h2, u2.2⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, h1 ▸ hi⟩, heq.symm⟩
      · rw [dif_neg h1, dif_pos h2]
        intro heq
        apply hγ
        refine mem_image.mpr ⟨⟨u1.1, mem_erase.mpr ⟨h1, u1.2⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, by simpa [h2, inter_comm] using hi⟩, heq⟩
      · rw [dif_neg h1, dif_neg h2]
        exact hc0 ⟨u1.1, mem_erase.mpr ⟨h1, u1.2⟩⟩ ⟨u2.1, mem_erase.mpr ⟨h2, u2.2⟩⟩
          (fun h => h12 (congrArg (Subtype.val : ↑(H.erase t) → B) h)) hi
    -- Step 2: every t ∈ H has deg_H(t) ≥ 5, i.e., ∑ v ∈ t, (td H v - 1) ≥ 5
    push_neg at hpeel
    have hdeg5 : ∀ t ∈ H, 5 ≤ ∑ v ∈ t, (td H v - 1) := fun t ht => by
      rw [← block_meet_card hlinH ht]
      exact hpeel t ht
    let High := univ.filter fun v : V => 3 ≤ td H v
    have hHigh_meet : ∀ t ∈ H, (t ∩ High).Nonempty := by
      intro t ht
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      have hsum : ∑ v ∈ t, (td H v - 1) ≤ 3 := by
        calc ∑ v ∈ t, (td H v - 1)
            ≤ ∑ _v ∈ t, 1 := sum_le_sum fun v hv => by
                have hnot : v ∉ High := fun h => by
                  have : v ∈ t ∩ High := mem_inter.mpr ⟨hv, h⟩
                  rw [hem] at this; exact notMem_empty v this
                have : td H v < 3 := by
                  by_contra hge; exact hnot (mem_filter.mpr ⟨mem_univ _, by omega⟩)
                omega
          _ = 3 := by rw [sum_const, smul_eq_mul, h3H t ht]
      have := hdeg5 t ht; omega
    -- If High has ≤ 2 vertices, OR some vertex of High has td H = 3, then 2 vertices cover H!
    by_cases h2cov : ∃ a b : V, ∀ t ∈ H, a ∈ t ∨ b ∈ t
    · obtain ⟨a, b, hcov⟩ := h2cov
      exact five_color_of_two_stars h3H hlinH hcov
    -- Otherwise |High| = 3 and EVERY v ∈ High has td H v ≥ 4!
    have hHigh3 : High.card = 3 := by
      by_contra hne
      have hSH' : High.card ≤ 3 := hSH
      have hle2 : High.card ≤ 2 := by omega
      rcases Nat.eq_zero_or_pos High.card with h0 | hpos
      · have hHe : High = ∅ := card_eq_zero.mp h0
        have hHempty : H = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨v, hv⟩ := hHigh_meet t ht
          rw [hHe, inter_empty] at hv; exact notMem_empty v hv
        exact h2cov ⟨0, 0, fun t ht => by rw [hHempty] at ht; exact (notMem_empty t ht).elim⟩
      · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
        · obtain ⟨a, ha⟩ := card_eq_one.mp h1.symm
          exact h2cov ⟨a, a, fun t ht => by
            obtain ⟨v, hv⟩ := hHigh_meet t ht
            rw [ha] at hv
            exact Or.inl ((mem_singleton.mp (mem_inter.mp hv).2) ▸ (mem_inter.mp hv).1)⟩
        · have h2 : High.card = 2 := by omega
          obtain ⟨a, b, _, hab⟩ := card_eq_two.mp h2
          exact h2cov ⟨a, b, fun t ht => by
            obtain ⟨v, hv⟩ := hHigh_meet t ht
            rw [hab] at hv
            rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | hv'
            · exact Or.inl (mem_inter.mp hv).1
            · exact Or.inr ((mem_singleton.mp hv') ▸ (mem_inter.mp hv).1)⟩
    obtain ⟨a, b, c, hab, hac, hbc, hHigheq⟩ := card_eq_three.mp hHigh3
    have hcov3 : ∀ t ∈ H, a ∈ t ∨ b ∈ t ∨ c ∈ t := fun t ht => by
      obtain ⟨v, hv⟩ := hHigh_meet t ht
      rw [hHigheq] at hv
      have hvt := (mem_inter.mp hv).1
      rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | hv'
      · exact Or.inl hvt
      · rcases mem_insert.mp hv' with rfl | hv''
        · exact Or.inr (Or.inl hvt)
        · exact Or.inr (Or.inr ((mem_singleton.mp hv'') ▸ hvt))
    have hlow : ∀ v : V, v ≠ a → v ≠ b → v ≠ c → td H v ≤ 2 := by
      intro v hva hvb hvc
      by_contra! hge
      have hvH : v ∈ High := mem_filter.mpr ⟨mem_univ _, hge⟩
      rw [hHigheq] at hvH
      simp [hva, hvb, hvc] at hvH
    have hge4 : 4 ≤ td H a ∧ 4 ≤ td H b ∧ 4 ≤ td H c := by
      have one_ge4 (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hxyz : High = {x, y, z}) : 4 ≤ td H x := by
        have hx3 : 3 ≤ td H x := (mem_filter.mp (hxyz.symm ▸ by simp : x ∈ High)).2
        by_contra! hlt
        have hx_eq3 : td H x = 3 := by omega
        apply h2cov
        refine ⟨y, z, fun t ht => ?_⟩
        by_contra hno
        push_neg at hno
        have hxt : x ∈ t := by
          obtain ⟨v, hv⟩ := hHigh_meet t ht
          rw [hxyz] at hv
          rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | hv'
          · exact (mem_inter.mp hv).1
          · rcases mem_insert.mp hv' with rfl | hv''
            · exact (hno.1 (mem_inter.mp hv).1).elim
            · exact (hno.2 ((mem_singleton.mp hv'') ▸ (mem_inter.mp hv).1)).elim
        have hsum : ∑ v ∈ t, (td H v - 1) ≤ 4 := by
          rw [← add_sum_erase _ _ hxt, hx_eq3]
          have h2 : ∑ v ∈ t.erase x, (td H v - 1) ≤ 2 := by
            calc ∑ v ∈ t.erase x, (td H v - 1)
                ≤ ∑ _v ∈ t.erase x, 1 := sum_le_sum fun v hv => by
                    have hvx := (mem_erase.mp hv).1
                    have hvt := (mem_erase.mp hv).2
                    have hvy : v ≠ y := fun h => hno.1 (h ▸ hvt)
                    have hvz : v ≠ z := fun h => hno.2 (h ▸ hvt)
                    have hnot : v ∉ High := by rw [hxyz]; simp [hvx, hvy, hvz]
                    have : td H v < 3 := by
                      by_contra hge; exact hnot (mem_filter.mpr ⟨mem_univ _, by omega⟩)
                    omega
              _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hxt, h3H t ht]
          omega
        have := hdeg5 t ht; omega
      exact ⟨one_ge4 a b c hab hac hHigheq,
        one_ge4 b a c hab.symm hbc (by rw [hHigheq]; ext w; simp [or_comm, or_left_comm]),
        one_ge4 c a b hac.symm hbc.symm (by rw [hHigheq]; ext w; simp [or_comm, or_left_comm])⟩
    -- Sum of td outside High is ≤ 8*2 + 1 = 17!
    have hsum_out : ∑ v ∈ univ \ High, td H v ≤ 17 := by
      obtain ⟨x0, hx0⟩ := hdeg1H
      have hx0_out : x0 ∈ univ \ High := mem_sdiff.mpr ⟨mem_univ _, fun h => by
        have := (mem_filter.mp h).2; omega⟩
      rw [← add_sum_erase _ _ hx0_out]
      have hrest : ∑ v ∈ (univ \ High).erase x0, td H v ≤ 16 := by
        calc ∑ v ∈ (univ \ High).erase x0, td H v
            ≤ ∑ _v ∈ (univ \ High).erase x0, 2 := sum_le_sum fun v hv => by
                have hnot := (mem_sdiff.mp (mem_erase.mp hv).2).2
                by_contra! hge; exact hnot (mem_filter.mpr ⟨mem_univ _, hge⟩)
          _ = 2 * ((univ \ High).erase x0).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 16 := by
                rw [card_erase_of_mem hx0_out, card_sdiff_of_subset (subset_univ _),
                    card_univ, Fintype.card_fin, hHigh3]
      omega
    have hsum_split : td H a + td H b + td H c + ∑ v ∈ univ \ High, td H v = 3 * H.card := by
      have hs := sum_sdiff (subset_univ High) (f := td H)
      rw [sum_td_eq h3H] at hs
      have hSHsum : ∑ v ∈ High, td H v = td H a + td H b + td H c := by
        rw [hHigheq, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
        omega
      omega
    -- Show ¬ ∃ t ∈ H, a ∈ t ∧ b ∈ t ∧ c ∈ t (else |H| ≥ 10 and sum_td ≥ 12 + 18 impossible!)
    have hnoabc : ¬ ∃ t ∈ H, a ∈ t ∧ b ∈ t ∧ c ∈ t := by
      rintro ⟨t0, ht0, ha0, hb0, hc0⟩
      -- Any other triple shares at most 1 vertex with {a, b, c}!
      let Sa := (H.erase t0).filter (a ∈ ·)
      let Sb := (H.erase t0).filter (b ∈ ·)
      let Sc := (H.erase t0).filter (c ∈ ·)
      have hdisj (x y : V) (hxy : x ≠ y) (hx0 : x ∈ t0) (hy0 : y ∈ t0) :
          Disjoint ((H.erase t0).filter (x ∈ ·)) ((H.erase t0).filter (y ∈ ·)) := by
        rw [disjoint_left]
        intro u hu1 hu2
        have hsub : ({x, y} : B) ⊆ t0 ∩ u := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact mem_inter.mpr ⟨hx0, (mem_filter.mp hu1).2⟩
          · exact mem_inter.mpr ⟨hy0, (mem_filter.mp hu2).2⟩
        have hc := (card_le_card hsub).trans
          (hlinH t0 ht0 u (mem_erase.mp (mem_filter.mp hu1).1).2 (mem_erase.mp (mem_filter.mp hu1).1).1.symm)
        rw [card_pair hxy] at hc; omega
      have hsub : insert t0 (Sa ∪ Sb ∪ Sc) ⊆ H := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact ht0
        · rcases mem_union.mp hu with hu | hu
          · rcases mem_union.mp hu with hu | hu
            · exact (mem_erase.mp (mem_filter.mp hu).1).2
            · exact (mem_erase.mp (mem_filter.mp hu).1).2
          · exact (mem_erase.mp (mem_filter.mp hu).1).2
      have hnt0 : t0 ∉ Sa ∪ Sb ∪ Sc := by simp [Sa, Sb, Sc]
      have hdab := hdisj a b hab ha0 hb0
      have hdac := hdisj a c hac ha0 hc0
      have hdbc := hdisj b c hbc hb0 hc0
      have hcard_ge := card_le_card hsub
      rw [card_insert_of_notMem hnt0, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdac, hdbc⟩),
          card_union_of_disjoint hdab] at hcard_ge
      have hsa : Sa.card = td H a - 1 := by
        have : Sa = (H.filter (a ∈ ·)).erase t0 := by ext u; simp only [Sa, mem_filter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_filter.mpr ⟨ht0, ha0⟩)]
      have hsb : Sb.card = td H b - 1 := by
        have : Sb = (H.filter (b ∈ ·)).erase t0 := by ext u; simp only [Sb, mem_filter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_filter.mpr ⟨ht0, hb0⟩)]
      have hsc : Sc.card = td H c - 1 := by
        have : Sc = (H.filter (c ∈ ·)).erase t0 := by ext u; simp only [Sc, mem_filter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_filter.mpr ⟨ht0, hc0⟩)]
      change Sa.card + Sb.card + Sc.card + 1 ≤ H.card at hcard_ge
      omega
    -- Count pairs in M = {t ∈ H | |t ∩ High| = 2}!
    let Mab := H.filter fun t => a ∈ t ∧ b ∈ t
    let Mac := H.filter fun t => a ∈ t ∧ c ∈ t
    let Mbc := H.filter fun t => b ∈ t ∧ c ∈ t
    have hM1 {x y : V} (hxy : x ≠ y) : (H.filter fun t => x ∈ t ∧ y ∈ t).card ≤ 1 := by
      refine card_le_one.mpr fun t ht u hu => ?_
      by_contra hne
      have hsub : ({x, y} : B) ⊆ t ∩ u := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht).2.1, (mem_filter.mp hu).2.1⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp ht).2.2, (mem_filter.mp hu).2.2⟩
      have hc := (card_le_card hsub).trans (hlinH t (mem_filter.mp ht).1 u (mem_filter.mp hu).1 hne)
      rw [card_pair hxy] at hc; omega
    have hMab1 := hM1 hab
    have hMac1 := hM1 hac
    have hMbc1 := hM1 hbc
    -- Exact identity: td a + td b + td c = |H| + |Mab| + |Mac| + |Mbc|!
    have hinc : td H a + td H b + td H c = H.card + Mab.card + Mac.card + Mbc.card := by
      have h1 : td H a + td H b + td H c = ∑ t ∈ H, ((if a ∈ t then 1 else 0) + (if b ∈ t then 1 else 0) + (if c ∈ t then 1 else 0)) := by
        simp only [td, card_filter, sum_add_distrib]
      have h2 : H.card + Mab.card + Mac.card + Mbc.card =
          ∑ t ∈ H, (1 + (if a ∈ t ∧ b ∈ t then 1 else 0) + (if a ∈ t ∧ c ∈ t then 1 else 0) + (if b ∈ t ∧ c ∈ t then 1 else 0)) := by
        simp only [Mab, Mac, Mbc, card_filter, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      rw [h1, h2]
      refine sum_congr rfl fun t ht => ?_
      by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;> by_cases hc : c ∈ t
      · exact (hnoabc ⟨t, ht, ha, hb, hc⟩).elim
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
      · exact ((hcov3 t ht).elim ha fun h => h.elim hb hc).elim
    -- From hinc, hsum_split, hsum_out, hH10, hge4: Mab = Mac = Mbc = 1 AND td a + td b + td c ≤ 13!
    have hMab1' : Mab.card ≤ 1 := hMab1
    have hMac1' : Mac.card ≤ 1 := hMac1
    have hMbc1' : Mbc.card ≤ 1 := hMbc1
    have hM_all1 : Mab.card = 1 ∧ Mac.card = 1 ∧ Mbc.card = 1 := by omega
    obtain ⟨mab, hmab_eq⟩ := card_eq_one.mp hM_all1.1
    obtain ⟨mac, hmac_eq⟩ := card_eq_one.mp hM_all1.2.1
    obtain ⟨mbc, hmbc_eq⟩ := card_eq_one.mp hM_all1.2.2
    have hmab : mab ∈ H ∧ a ∈ mab ∧ b ∈ mab := mem_filter.mp (show mab ∈ Mab by rw [hmab_eq]; simp)
    have hmac : mac ∈ H ∧ a ∈ mac ∧ c ∈ mac := mem_filter.mp (show mac ∈ Mac by rw [hmac_eq]; simp)
    have hmbc : mbc ∈ H ∧ b ∈ mbc ∧ c ∈ mbc := mem_filter.mp (show mbc ∈ Mbc by rw [hmbc_eq]; simp)
    have htd_le5 : td H a ≤ 5 ∧ td H b ≤ 5 ∧ td H c ≤ 5 :=
      ⟨td_le_five h3H hlinH a, td_le_five h3H hlinH b, td_le_five h3H hlinH c⟩
    -- Since td a + td b + td c ≤ 13 and all ≥ 4, at least two of {a, b, c} have td = 4!
    have hA_card (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
        {mxy mxz : B} (hmxy : mxy ∈ H ∧ x ∈ mxy ∧ y ∈ mxy) (hmxz : mxz ∈ H ∧ x ∈ mxz ∧ z ∈ mxz)
        (hno : ¬ ∃ t ∈ H, x ∈ t ∧ y ∈ t ∧ z ∈ t) :
        (H.filter fun t => x ∈ t ∧ y ∉ t ∧ z ∉ t).card + 2 = td H x := by
      have hne_m : mxy ≠ mxz := fun h => hno ⟨mxy, hmxy.1, hmxy.2.1, hmxy.2.2, h ▸ hmxz.2.2⟩
      have hU : H.filter (x ∈ ·) = insert mxy (insert mxz (H.filter fun t => x ∈ t ∧ y ∉ t ∧ z ∉ t)) := by
        ext t
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨htH, hxt⟩
          by_cases hyt : y ∈ t
          · left
            by_contra hne
            have hsub : ({x, y} : B) ⊆ t ∩ mxy := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨hxt, hmxy.2.1⟩
              · exact mem_inter.mpr ⟨hyt, hmxy.2.2⟩
            have hc := (card_le_card hsub).trans (hlinH t htH mxy hmxy.1 hne)
            rw [card_pair hxy] at hc; omega
          · by_cases hzt : z ∈ t
            · right; left
              by_contra hne
              have hsub : ({x, z} : B) ⊆ t ∩ mxz := by
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact mem_inter.mpr ⟨hxt, hmxz.2.1⟩
                · exact mem_inter.mpr ⟨hzt, hmxz.2.2⟩
              have hc := (card_le_card hsub).trans (hlinH t htH mxz hmxz.1 hne)
              rw [card_pair hxz] at hc; omega
            · exact Or.inr (Or.inr ⟨htH, hxt, hyt, hzt⟩)
        · rintro (rfl | rfl | ⟨htH, hxt, _, _⟩)
          · exact ⟨hmxy.1, hmxy.2.1⟩
          · exact ⟨hmxz.1, hmxz.2.1⟩
          · exact ⟨htH, hxt⟩
      have h1 : mxy ∉ H.filter fun t => x ∈ t ∧ y ∉ t ∧ z ∉ t := fun h => (mem_filter.mp h).2.2.1 hmxy.2.2
      have h2 : mxz ∉ H.filter fun t => x ∈ t ∧ y ∉ t ∧ z ∉ t := fun h => (mem_filter.mp h).2.2.2 hmxz.2.2
      unfold td
      rw [hU, card_insert_of_notMem (by simp [hne_m, h1]), card_insert_of_notMem h2]
    have hAa := hA_card a b c hab hac hbc hmab hmac hnoabc
    have hBb := hA_card b a c hab.symm hbc hac ⟨hmab.1, hmab.2.2, hmab.2.1⟩ hmbc
      (fun ⟨t, ht, hb', ha', hc'⟩ => hnoabc ⟨t, ht, ha', hb', hc'⟩)
    have hCc := hA_card c a b hac.symm hbc.symm hab ⟨hmac.1, hmac.2.2, hmac.2.1⟩ ⟨hmbc.1, hmbc.2.2, hmbc.2.1⟩
      (fun ⟨t, ht, hc', ha', hb'⟩ => hnoabc ⟨t, ht, ha', hb', hc'⟩)
    -- WLOG by checking which of td a, td b, td c is ≤ 4 (at least two are 4!)
    by_cases hbc4 : td H b = 4 ∧ td H c = 4
    · exact five_color_of_three_stars h3H hlinH hab hac hbc hlow hcov3 hnoabc hmab hmac hmbc
        (by omega) (by omega) (by omega) (by omega)
    · by_cases hac4 : td H a = 4 ∧ td H c = 4
      · exact five_color_of_three_stars h3H hlinH hab.symm hbc hac
          (fun v h1 h2 h3 => hlow v h2 h1 h3)
          (fun t ht => by rcases hcov3 t ht with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
          (fun ⟨t, ht, hb', ha', hc'⟩ => hnoabc ⟨t, ht, ha', hb', hc'⟩)
          ⟨hmab.1, hmab.2.2, hmab.2.1⟩ hmbc hmac
          (by simpa [and_comm] using show (H.filter fun t => a ∈ t ∧ b ∉ t ∧ c ∉ t).card = 2 by omega)
          (by simpa [and_comm, and_left_comm] using show (H.filter fun t => c ∈ t ∧ a ∉ t ∧ b ∉ t).card = 2 by omega)
          (by omega) (by omega)
      · have hab4 : td H a = 4 ∧ td H b = 4 := by omega
        exact five_color_of_three_stars h3H hlinH hac.symm hbc.symm hab
          (fun v h1 h2 h3 => hlow v h2 h3 h1)
          (fun t ht => by rcases hcov3 t ht with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
          (fun ⟨t, ht, hc', ha', hb'⟩ => hnoabc ⟨t, ht, ha', hb', hc'⟩)
          ⟨hmac.1, hmac.2.2, hmac.2.1⟩ ⟨hmbc.1, hmbc.2.2, hmbc.2.1⟩ hmab
          (by simpa [and_comm, and_left_comm] using show (H.filter fun t => a ∈ t ∧ b ∉ t ∧ c ∉ t).card = 2 by omega)
          (by simpa [and_comm, and_left_comm] using show (H.filter fun t => b ∈ t ∧ a ∉ t ∧ c ∉ t).card = 2 by omega)
          (by omega) (by omega)

end E19FiveColorThreeHigh

/-! If a core with maximum pair degree at most seven admits a paired six-coloring
of its triples, then optimal pair absorption leaves residual pair degree at most six
and a forest of hard tight edges, yielding a MatchCertificate. -/

namespace E19SixPairedAbsorption

open Finset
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

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples
  Core.degreeNine Core.noFive Compatible Compatible.mk Absorbed Seed Seed.mk MatchCertificate
  Load HardEdges Tight ForestOn
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

def PairedSix (M : S) : Prop :=
  ∃ c : Paint M 6, Proper c ∧ ∀ i : I, ((Triples M).attach.filter fun a => c a = i).card ≤ 2

private def Valid {M : S} (c : Paint M 6) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 6) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 6) (A : Assign) (x : V) := tc c x ∪ pc A x
private def classes (A : Assign) : I → S := fun i => (A.filter fun p => p.2 = i).image Prod.fst
private def remaining (M : S) (A : Assign) : S := Pairs M \ A.image Prod.fst
private def rd (M : S) (A : Assign) (x : V) := PairDegree (remaining M A) x
private def score (M : S) (A : Assign) : ℕ := ∑ x : V, (121 - rd M A x * rd M A x)
private def nb (E : S) (x : V) : B := univ.filter fun y => ({x, y} : B) ∈ E

private lemma mem_tc {M : S} {c : Paint M 6} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x, y} : B) ∈ E := by
  simp [nb]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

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
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hu
  rcases mem_union.mp hu with ht | hq
  · obtain ⟨T, hxT, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hxT hx
  · obtain ⟨q, hq, hxq, hqi⟩ := mem_pc.mp hq
    obtain ⟨hn, hqA⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 p hp q hqA hn.symm).2 hqi.symm) hx hxq

private lemma absorbed_eq (A : Assign) :
    (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e
  simp only [mem_biUnion, mem_univ, true_and, classes, mem_image, mem_filter]
  constructor
  · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩

private lemma class_mem {A : Assign} {i : I} {e : B} :
    e ∈ classes A i ↔ (e, i) ∈ A := by
  simp only [classes, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a, j⟩, ⟨hp, hj⟩, rfl⟩; subst hj; exact hp
  · intro hp; exact ⟨(e, i), ⟨hp, rfl⟩, rfl⟩

private lemma pair2 {M : S} {e : B} (he : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp he).2

private lemma mem_pair_ne {M : S} {x y : V} (he : ({x, y} : B) ∈ Pairs M) : x ≠ y := by
  intro h; subst h
  have := pair2 he
  simp at this

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x, y} : B)) ?_ ?_ ?_
  · intro y hy; exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z hz h
    have hxy : x ≠ y := by
      intro eq; subst eq; have := h2 _ (mem_nb.mp hy); simp at this
    have hxz : x ≠ z := by
      intro eq; subst eq; have := h2 _ (mem_nb.mp hz); simp at this
    have : y ∈ ({x, z} : B) := by rw [← h]; simp
    simpa [hxy.symm] using this
  · intro e he
    obtain ⟨heE, hxe⟩ := mem_filter.mp he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h2 e heE)
    rcases mem_insert.mp hxe with rfl | hb
    · exact ⟨b, mem_nb.mpr heE, rfl⟩
    · obtain rfl := mem_singleton.mp hb
      exact ⟨a, mem_nb.mpr (by simpa [pair_comm] using heE), pair_comm _ _⟩

private lemma residual_split {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := by
  have hsub : (A.image Prod.fst).filter (fun e => x ∈ e) ⊆ (Pairs M).filter (fun e => x ∈ e) := by
    intro e he
    obtain ⟨heA, hxe⟩ := mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp heA
    exact mem_filter.mpr ⟨(hA.1 p hp).1, hxe⟩
  have hsdiff : ((Pairs M).filter fun e => x ∈ e) \ ((A.image Prod.fst).filter fun e => x ∈ e) =
      (remaining M A).filter fun e => x ∈ e := by
    ext e; simp only [remaining, mem_sdiff, mem_filter]; tauto
  have hcard : ((A.image Prod.fst).filter fun e => x ∈ e).card = ac A x := by
    refine (card_bij (fun p _ => p.1) ?_ ?_ ?_).symm
    · intro p hp; exact mem_filter.mpr ⟨mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩, (mem_filter.mp hp).2⟩
    · intro p hp q hq h
      by_contra hn
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hn).1 h
    · intro e he
      obtain ⟨heA, hxe⟩ := mem_filter.mp he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp heA
      exact ⟨p, mem_filter.mpr ⟨hp, hxe⟩, rfl⟩
  have htot := card_sdiff_add_card_eq_card hsub
  rw [hsdiff, hcard] at htot
  exact htot

private lemma best {M : S} (c : Paint M 6) :
    ∃ A : Assign, Valid c A ∧
      (∀ D, Valid c D → score M D ≤ score M A) ∧
      ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card := by
  let F : Finset Assign := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hsub (D : Assign) (hD : Valid c D) : D ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hD⟩
    intro p hp; exact mem_product.mpr ⟨(hD.1 p hp).1, mem_univ _⟩
  have hne : F.Nonempty := ⟨∅, hsub ∅ ⟨by simp, by simp⟩⟩
  let m := F.sup' hne (score M)
  let G := F.filter fun D => score M D = m
  obtain ⟨A0, hA0, hA0m⟩ := exists_mem_eq_sup' hne (score M)
  have hGne : G.Nonempty := ⟨A0, mem_filter.mpr ⟨hA0, hA0m.symm⟩⟩
  obtain ⟨A, hAG, hAmax⟩ := exists_mem_eq_sup' hGne Finset.card
  obtain ⟨hAF, hAm⟩ := mem_filter.mp hAG
  refine ⟨A, (mem_filter.mp hAF).2, ?_, ?_⟩
  · intro D hD
    rw [hAm]
    exact le_sup' (score M) (hsub D hD)
  · intro D hD hs
    have hDG : D ∈ G := mem_filter.mpr ⟨hsub D hD, hs.trans hAm⟩
    have := le_sup' Finset.card hDG
    omega

private lemma d_bound {L M : S} (hC : Core L M) (x : V) :
    pd M x + 2 * td M x ≤ 11 := by
  have hdisj : ((M.filter fun e => x ∈ e) : Set B).PairwiseDisjoint (fun e => e.erase x) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro y hya hyb
    have hxy : y ≠ x := (mem_erase.mp hya).1
    have hsub : ({x, y} : B) ⊆ a ∩ b := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hya).2, (mem_erase.mp hyb).2⟩
    have hc := (card_le_card hsub).trans
      (Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1) hab)
    rw [card_pair hxy.symm] at hc; omega
  have hpart : (M.filter fun e => x ∈ e) =
      ((Pairs M).filter fun e => x ∈ e) ∪ ((Triples M).filter fun e => x ∈ e) := by
    ext e; simp only [Pairs, Triples, mem_filter, mem_union]
    constructor
    · rintro ⟨heM, hxe⟩
      have hge := Core.size hC e (Core.subset hC heM)
      by_cases h2 : e.card = 2
      · exact Or.inl ⟨⟨heM, h2⟩, hxe⟩
      · exact Or.inr ⟨⟨heM, by omega⟩, hxe⟩
    · rintro (⟨⟨heM, _⟩, hxe⟩ | ⟨⟨heM, _⟩, hxe⟩) <;> exact ⟨heM, hxe⟩
  have hdu : Disjoint ((Pairs M).filter fun e => x ∈ e) ((Triples M).filter fun e => x ∈ e) := by
    rw [disjoint_left]; intro e h1 h2
    have c1 := (mem_filter.mp (mem_filter.mp h1).1).2
    have c2 := (mem_filter.mp (mem_filter.mp h2).1).2
    omega
  have hbi : ((M.filter fun e => x ∈ e).biUnion fun e => e.erase x).card ≤ 11 := by
    have hsub : (M.filter fun e => x ∈ e).biUnion (fun e => e.erase x) ⊆ univ.erase x := by
      intro y hy
      obtain ⟨e, _, hye⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hye).1, mem_univ _⟩
    have hcap := card_le_card hsub
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hcap
    exact hcap
  rw [card_biUnion hdisj, hpart, sum_union hdu] at hbi
  have hp : ∑ e ∈ (Pairs M).filter (fun e => x ∈ e), (e.erase x).card = pd M x := by
    calc ∑ e ∈ (Pairs M).filter (fun e => x ∈ e), (e.erase x).card
        = ∑ _e ∈ (Pairs M).filter (fun e => x ∈ e), 1 := sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_filter.mp he).2, pair2 (mem_filter.mp he).1]
      _ = pd M x := by simp [pd, PairDegree]
  have ht : ∑ e ∈ (Triples M).filter (fun e => x ∈ e), (e.erase x).card = 2 * td M x := by
    calc ∑ e ∈ (Triples M).filter (fun e => x ∈ e), (e.erase x).card
        = ∑ _e ∈ (Triples M).filter (fun e => x ∈ e), 2 := sum_congr rfl fun e he => by
            have hge := (mem_filter.mp (mem_filter.mp he).1).2
            have hle := Core.maxSize hC e (Core.subset hC (mem_filter.mp (mem_filter.mp he).1).1)
            rw [card_erase_of_mem (mem_filter.mp he).2]; omega
      _ = 2 * td M x := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

private lemma deg_erase_edge {M : S} {A : Assign} {x y : V} (hxy : x ≠ y)
    (he : ({x, y} : B) ∈ remaining M A) :
    ∀ w : V, PairDegree ((remaining M A).erase {x, y}) w =
      if w = x ∨ w = y then rd M A w - 1 else rd M A w := by
  intro w
  by_cases hw : w = x ∨ w = y
  · rw [if_pos hw]
    have hmem : ({x, y} : B) ∈ (remaining M A).filter (w ∈ ·) :=
      mem_filter.mpr ⟨he, by rcases hw with rfl | rfl <;> simp⟩
    have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
        ((remaining M A).filter (w ∈ ·)).erase {x, y} := by
      ext e; simp only [mem_filter, mem_erase]; tauto
    unfold PairDegree rd
    rw [heq, card_erase_of_mem hmem]
  · rw [if_neg hw]
    have hnot : w ∉ ({x, y} : B) := by simp [hw]
    have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
        (remaining M A).filter (w ∈ ·) := by
      ext e; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hnot (h ▸ h2), h1⟩, h2⟩⟩
    unfold PairDegree rd
    rw [heq]

private lemma rd_le_eleven {M : S} (hC_sub : ∀ e ∈ Pairs M, e.card = 2) (A : Assign) (x : V) :
    rd M A x ≤ 11 := by
  unfold rd
  rw [← nb_card (E := remaining M A) (fun e he => hC_sub e (mem_sdiff.mp he).1) x]
  have hsub : nb (remaining M A) x ⊆ univ.erase x := by
    intro y hy
    have hne : x ≠ y := by
      intro h; subst h; have := hC_sub _ (mem_sdiff.mp (mem_nb.mp hy)).1; simp at this
    exact mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  have h := card_le_card hsub
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at h
  exact h

private lemma no_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    used c A x ∪ used c A y = univ := by
  by_contra hne
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := used c A x ∪ used c A y) (t := (univ : Finset I))
    (lt_of_le_of_ne (card_le_univ _) (fun h => hne (eq_of_subset_of_card_le (subset_univ _) (by omega))))
  have heP := (mem_sdiff.mp he).1
  have heN := (mem_sdiff.mp he).2
  have hxy : x ≠ y := mem_pair_ne heP
  have hA' : Valid c (insert ({x, y}, i) A) :=
    valid_ins hA heP heN fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact fun h => hi (mem_union_left _ h)
      · exact fun h => hi (mem_union_right _ h)
  have hrem : remaining M (insert ({x, y}, i) A) = (remaining M A).erase {x, y} := by
    ext e; simp only [remaining, image_insert, mem_sdiff, mem_insert, mem_erase]; tauto
  have hdeg := deg_erase_edge hxy he
  have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hry : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrx11 := rd_le_eleven (M := M) (fun _ => pair2) A x
  have hry11 := rd_le_eleven (M := M) (fun _ => pair2) A y
  have hsc : score M A < score M (insert ({x, y}, i) A) := by
    unfold score
    refine sum_lt_sum (fun w _ => ?_) ⟨x, mem_univ x, ?_⟩
    · have hw : rd M (insert ({x, y}, i) A) w = if w = x ∨ w = y then rd M A w - 1 else rd M A w := by
        unfold rd; rw [hrem]; exact hdeg w
      rw [hw]
      split_ifs with h
      · have hle : rd M A w ≤ 11 := rd_le_eleven (M := M) (fun _ => pair2) A w
        have hpos : 1 ≤ rd M A w := by rcases h with rfl | rfl <;> assumption
        have hsq : (rd M A w - 1) * (rd M A w - 1) ≤ rd M A w * rd M A w :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        omega
      · exact le_rfl
    · have hx : rd M (insert ({x, y}, i) A) x = rd M A x - 1 := by
        change PairDegree (remaining M (insert ({x, y}, i) A)) x = rd M A x - 1
        rw [hrem, hdeg x, if_pos (Or.inl rfl)]
      rw [hx]
      have hsq : (rd M A x - 1) * (rd M A x - 1) < rd M A x * rd M A x :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.sub_lt hrx Nat.zero_lt_one) (Nat.sub_lt hrx Nat.zero_lt_one)
      have h121 : rd M A x * rd M A x ≤ 121 := by nlinarith
      omega
  have := hm _ hA'
  omega

/-- Swap optimality: swapping `({y, z}, i) ∈ A` for `({x, y}, i)` when `i ∉ used x` forces `rd x ≤ rd z + 1`. -/
private lemma swap_rd_le {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    rd M A x ≤ rd M A z + 1 := by
  have heP := (mem_sdiff.mp he).1
  have heN := (mem_sdiff.mp he).2
  have hxy : x ≠ y := mem_pair_ne heP
  have hyz : y ≠ z := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := by
    intro h; subst h
    exact heN (mem_image.mpr ⟨({y, x}, i), hp, by simp [pair_comm]⟩)
  let A1 := A.erase ({y, z}, i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnotA1 : ({x, y} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    exact heN (mem_image.mpr ⟨q, (mem_erase.mp hq).2, hq1⟩)
  have hA2 : Valid c (insert ({x, y}, i) A1) :=
    valid_ins hA1 heP hnotA1 fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact fun h => hix (used_sub (erase_subset _ _) w h)
      · exact erase_free hA hp (by simp)
  have hrem : remaining M (insert ({x, y}, i) A1) = insert {y, z} ((remaining M A).erase {x, y}) := by
    ext e
    simp only [remaining, A1, image_insert, mem_sdiff, mem_insert, mem_erase, mem_image]
    constructor
    · rintro ⟨heM, hno⟩
      by_cases hyze : e = {y, z}
      · exact Or.inl hyze
      · refine Or.inr ⟨fun h => hno (Or.inl h), heM, fun ⟨q, hq, hq1⟩ => hno (Or.inr ⟨q, ⟨?_, hq⟩, hq1⟩)⟩
        intro hqp; subst hqp; exact hyze hq1.symm
    · rintro (rfl | ⟨hne, heM, hno⟩)
      · refine ⟨(hA.1 _ hp).1, ?_⟩
        rintro (h | ⟨q, ⟨hqne, hqA⟩, hq1⟩)
        · exact heN (mem_image.mpr ⟨({y, z}, i), hp, h⟩)
        · exact (hA.2 q hqA _ hp hqne).1 hq1
      · refine ⟨heM, ?_⟩
        rintro (h | ⟨q, ⟨_, hqA⟩, hq1⟩)
        · exact hne h
        · exact hno ⟨q, hqA, hq1⟩
  have hyz_not : ({y, z} : B) ∉ (remaining M A).erase {x, y} := fun h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_image.mpr ⟨({y, z}, i), hp, rfl⟩)
  have hrd (w : V) : rd M (insert ({x, y}, i) A1) w =
      if w = x then rd M A x - 1 else if w = z then rd M A z + 1 else rd M A w := by
    have hstep : PairDegree (insert {y, z} ((remaining M A).erase {x, y})) w =
        (if w ∈ ({y, z} : B) then 1 else 0) + PairDegree ((remaining M A).erase {x, y}) w := by
      unfold PairDegree
      rw [filter_insert]
      split_ifs with hw
      · rw [card_insert_of_notMem (fun h => hyz_not (mem_filter.mp h).1)]; omega
      · omega
    change PairDegree (remaining M (insert ({x, y}, i) A1)) w = _
    rw [hrem, hstep, deg_erase_edge hxy he w]
    have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
    have hry : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
    by_cases hwx : w = x
    · subst hwx; simp [hxy, hxz]
    · by_cases hwz : w = z
      · subst hwz; simp [hxz.symm, hyz.symm]; omega
      · by_cases hwy : w = y
        · subst hwy; simp [hxy.symm, hyz]; omega
        · simp [hwx, hwz, hwy]
  have hsc := hm _ hA2
  have hsum_eq (f : V → ℕ) :
      ∑ w : V, f w = f x + f z + ∑ w ∈ (univ.erase x).erase z, f w := by
    rw [← add_sum_erase univ f (mem_univ x), ← add_sum_erase (univ.erase x) f (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩)]
    omega
  unfold score at hsc
  rw [hsum_eq, hsum_eq] at hsc
  have hrest : ∑ w ∈ (univ.erase x).erase z, (121 - rd M (insert ({x, y}, i) A1) w * rd M (insert ({x, y}, i) A1) w) =
      ∑ w ∈ (univ.erase x).erase z, (121 - rd M A w * rd M A w) := by
    refine sum_congr rfl fun w hw => ?_
    have hwz := (mem_erase.mp hw).1
    have hwx := (mem_erase.mp (mem_erase.mp hw).2).1
    rw [hrd w, if_neg hwx, if_neg hwz]
  rw [hrest, hrd x, if_pos rfl, hrd z, if_neg hxz.symm, if_pos rfl] at hsc
  have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrz10 : rd M A z ≤ 10 := by
    unfold rd
    rw [← nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) z]
    have hsub : nb (remaining M A) z ⊆ (univ.erase z).erase y := by
      intro w hw
      have hne1 : z ≠ w := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hw)).1
      have hne2 : w ≠ y := by
        intro h; subst h
        exact (mem_sdiff.mp (mem_nb.mp hw)).2 (mem_image.mpr ⟨({w, z}, i), hp, pair_comm _ _⟩)
      exact mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1.symm, mem_univ _⟩⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyz, mem_univ y⟩), card_erase_of_mem (mem_univ z),
        card_univ, Fintype.card_fin] at h
    exact h
  have hrx11 : rd M A x ≤ 11 := rd_le_eleven (M := M) (fun _ => pair2) A x
  have hrxm : rd M A x - 1 ≤ 11 := by omega
  have hsqx : rd M A x * rd M A x ≤ 121 := by nlinarith
  have hsqz : (rd M A z + 1) * (rd M A z + 1) ≤ 121 := by nlinarith
  have hsqx' : (rd M A x - 1) * (rd M A x - 1) ≤ 121 := by nlinarith
  have hsqz' : rd M A z * rd M A z ≤ 121 := by nlinarith
  zify [hsqx, hsqz, hsqx', hsqz', hrx] at hsc
  nlinarith

/-- Recolor-and-Add lemma: if `{x, y} ∈ remaining M A`, `({y, z}, i) ∈ A`, and `i ∉ used c A x`,
then `used c A y ∪ used c A z = univ` (otherwise recoloring `({y, z}, i)` to a common free color
and adding `({x, y}, i)` strictly increases `score M A`). -/
private lemma recolor_no_common_free {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  by_contra hne
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := used c A y ∪ used c A z) (t := (univ : Finset I))
    (lt_of_le_of_ne (card_le_univ _) (fun h => hne (eq_of_subset_of_card_le (subset_univ _) (by omega))))
  have hjy : j ∉ used c A y := fun h => hj (mem_union_left _ h)
  have hjz : j ∉ used c A z := fun h => hj (mem_union_right _ h)
  have hji : j ≠ i := fun h => hjy (h ▸ mem_union_right _ (mem_pc.mpr ⟨({y, z}, i), hp, by simp, rfl⟩))
  have heP := (mem_sdiff.mp he).1
  have heN := (mem_sdiff.mp he).2
  have hxy : x ≠ y := mem_pair_ne heP
  have hyz : y ≠ z := mem_pair_ne (hA.1 _ hp).1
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
    intro h
    rw [image_insert] at h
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
    ext e
    simp only [A3, A2, A1, image_insert, mem_insert, mem_image, mem_erase]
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
  have hdeg := deg_erase_edge hxy he
  have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hry : 1 ≤ rd M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrx11 := rd_le_eleven (M := M) (fun _ => pair2) A x
  have hsc : score M A < score M A3 := by
    unfold score
    refine sum_lt_sum (fun w _ => ?_) ⟨x, mem_univ x, ?_⟩
    · have hw : rd M A3 w = if w = x ∨ w = y then rd M A w - 1 else rd M A w := by
        unfold rd; rw [hrem]; exact hdeg w
      rw [hw]
      split_ifs with h
      · have hsq : (rd M A w - 1) * (rd M A w - 1) ≤ rd M A w * rd M A w :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        omega
      · exact le_rfl
    · have hx : rd M A3 x = rd M A x - 1 := by
        change PairDegree (remaining M A3) x = rd M A x - 1
        rw [hrem, hdeg x, if_pos (Or.inl rfl)]
      rw [hx]
      have hsq : (rd M A x - 1) * (rd M A x - 1) < rd M A x * rd M A x :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.sub_lt hrx Nat.zero_lt_one) (Nat.sub_lt hrx Nat.zero_lt_one)
      have h121 : rd M A x * rd M A x ≤ 121 := by nlinarith
      omega
  have := hm A3 hA3
  omega

/-- Linear-packing sharp bound on triple incidences inside a set `Y` of size 7:
for a paired 6-coloring `c` and a set `F` of colors, `2 * ∑_{T : c T ∈ F} |T ∩ Y| ≤ 6 * |F| + 21`. -/
private lemma triple_incidences_bound_7 {L M : S} (hC : Core L M) {c : Paint M 6}
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (F : Finset I) (Y : B) (hY : Y.card = 7) :
    2 * (∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ F), (T.1 ∩ Y).card) ≤ 6 * F.card + 21 := by
  let TF := (Triples M).attach.filter fun T => c T ∈ F
  have hTF_card : TF.card ≤ 2 * F.card := by
    have hfib := card_eq_sum_card_fiberwise (s := TF) (t := F) (f := c)
      (fun T hT => (mem_filter.mp hT).2)
    rw [hfib]
    calc ∑ i ∈ F, (TF.filter fun T => c T = i).card
        ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i _ =>
            (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpaired i)
      _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Ordered distinct pairs in T ∩ Y are disjoint across T ∈ TF by linearity!
  let opairs (s : B) : Finset (V × V) := s.offDiag
  have hdisj : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => opairs (T.1 ∩ Y) := by
    intro T1 _ T2 _ h12
    rw [Function.onFun, disjoint_left]
    intro p hp1 hp2
    obtain ⟨h1a, h1b, hne⟩ := mem_offDiag.mp hp1
    obtain ⟨h2a, h2b, _⟩ := mem_offDiag.mp hp2
    have hsub : ({p.1, p.2} : B) ⊆ T1.1 ∩ T2.1 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp h1a).1, (mem_inter.mp h2a).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h1b).1, (mem_inter.mp h2b).1⟩
    have hc := (card_le_card hsub).trans
      (Core.linear hC T1.1 (Core.subset hC (mem_filter.mp T1.2).1) T2.1 (Core.subset hC (mem_filter.mp T2.2).1)
        (fun h => h12 (Subtype.ext h)))
    rw [card_pair hne] at hc; omega
  have hop_sub : TF.biUnion (fun T => opairs (T.1 ∩ Y)) ⊆ opairs Y := by
    intro p hp
    obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpT
    exact mem_offDiag.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2, hne⟩
  have hsum_op : ∑ T ∈ TF, (T.1 ∩ Y).card * ((T.1 ∩ Y).card - 1) ≤ 42 := by
    have h1 := card_le_card hop_sub
    rw [card_biUnion hdisj] at h1
    have hcard_op (s : B) : (opairs s).card = s.card * (s.card - 1) := by
      dsimp [opairs]
      rw [offDiag_card]
      cases hs : s.card with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_succ, Nat.add_sub_cancel]
    simp only [hcard_op] at h1
    rw [hY] at h1
    exact h1
  -- Pointwise: 4 * n ≤ 6 + n * (n - 1) for every n : ℕ!
  have hpt (n : ℕ) : 4 * n ≤ 6 + n * (n - 1) := by
    rcases n with _ | _ | _ | n <;> simp [Nat.mul_add, Nat.add_mul] <;> nlinarith
  have h4 : 4 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 6 * TF.card + ∑ T ∈ TF, (T.1 ∩ Y).card * ((T.1 ∩ Y).card - 1) := by
    rw [mul_sum]
    calc ∑ T ∈ TF, 4 * (T.1 ∩ Y).card
        ≤ ∑ T ∈ TF, (6 + (T.1 ∩ Y).card * ((T.1 ∩ Y).card - 1)) := sum_le_sum fun T _ => hpt _
      _ = ∑ _T ∈ TF, 6 + ∑ T ∈ TF, (T.1 ∩ Y).card * ((T.1 ∩ Y).card - 1) := sum_add_distrib
      _ = 6 * TF.card + ∑ T ∈ TF, (T.1 ∩ Y).card * ((T.1 ∩ Y).card - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
  change 2 * (∑ T ∈ TF, (T.1 ∩ Y).card) ≤ 6 * F.card + 21
  omega


/-- On a 7-vertex set `Y`, any 4-colored linear triple family inside `Y` has size at most 5. -/
private lemma card_le_five_of_four_color_on_seven {L M : S} (hC : Core L M)
    {c : Paint M 6} (hc : Proper c)
    {Y : B} (hY7 : Y.card = 7) {F : Finset I} (hF4 : F.card = 4)
    (T3 : Finset ↑(Triples M)) (hT3_sub : ∀ T ∈ T3, T.1 ⊆ Y ∧ c T ∈ F) :
    T3.card ≤ 5 := by
  by_contra! hgt5
  have hlt : F.card < T3.card := by omega
  obtain ⟨T1, hT1, T2, hT2, h12, hceq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun T hT => (hT3_sub T hT).2)
  have hdj : Disjoint T1.1 T2.1 := by
    rw [disjoint_left]; intro w hw1 hw2
    exact hc T1 T2 h12 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ hceq
  have h3t (T : ↑(Triples M)) : T.1.card = 3 := by
    have hge := (mem_filter.mp T.2).2
    have hle := Core.maxSize hC T.1 (Core.subset hC (mem_filter.mp T.2).1)
    omega
  have hU6 : (T1.1 ∪ T2.1).card = 6 := by rw [card_union_of_disjoint hdj, h3t T1, h3t T2]
  have hUsub : T1.1 ∪ T2.1 ⊆ Y := union_subset (hT3_sub T1 hT1).1 (hT3_sub T2 hT2).1
  have hdiff1 : (Y \ (T1.1 ∪ T2.1)).card = 1 := by rw [card_sdiff_of_subset hUsub, hY7, hU6]
  obtain ⟨g, hg_eq⟩ := card_eq_one.mp hdiff1
  have hgY : g ∈ Y := (mem_sdiff.mp (hg_eq.symm ▸ mem_singleton_self g)).1
  have hgnU : g ∉ T1.1 ∪ T2.1 := (mem_sdiff.mp (hg_eq.symm ▸ mem_singleton_self g)).2
  let Rest := (T3.erase T1).erase T2
  have hRest_ge4 : 4 ≤ Rest.card := by
    dsimp [Rest]
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hT2⟩), card_erase_of_mem hT1]
    omega
  have hRest_g (T : ↑(Triples M)) (hT : T ∈ Rest) : g ∈ T.1 := by
    have hT3m : T ∈ T3 := mem_of_mem_erase (mem_of_mem_erase hT)
    have hne1 : T ≠ T1 := (mem_erase.mp (mem_of_mem_erase hT)).1
    have hne2 : T ≠ T2 := (mem_erase.mp hT).1
    have hl1 : (T.1 ∩ T1.1).card ≤ 1 :=
      Core.linear hC T.1 (Core.subset hC (mem_filter.mp T.2).1) T1.1 (Core.subset hC (mem_filter.mp T1.2).1) (fun h => hne1 (Subtype.ext h))
    have hl2 : (T.1 ∩ T2.1).card ≤ 1 :=
      Core.linear hC T.1 (Core.subset hC (mem_filter.mp T.2).1) T2.1 (Core.subset hC (mem_filter.mp T2.2).1) (fun h => hne2 (Subtype.ext h))
    have hle2 : (T.1 ∩ (T1.1 ∪ T2.1)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (by omega)
    have hdiff_pos : 0 < (T.1 \ (T1.1 ∪ T2.1)).card := by
      have hsp := card_sdiff_add_card_inter T.1 (T1.1 ∪ T2.1)
      have := h3t T; omega
    obtain ⟨w, hw⟩ := card_pos.mp hdiff_pos
    have hwY : w ∈ Y \ (T1.1 ∪ T2.1) :=
      mem_sdiff.mpr ⟨(hT3_sub T hT3m).1 (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
    rw [hg_eq] at hwY
    exact (mem_singleton.mp hwY) ▸ (mem_sdiff.mp hw).1
  have hdisj_er : (Rest : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1.erase g := by
    intro A1 hA1 B1 hB1 hAB
    rw [Function.onFun, disjoint_left]; intro w hwA hwB
    have hwg : w ≠ g := (mem_erase.mp hwA).1
    have hsub : ({g, w} : B) ⊆ A1.1 ∩ B1.1 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hRest_g A1 hA1, hRest_g B1 hB1⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hwA).2, (mem_erase.mp hwB).2⟩
    have hc' := (card_le_card hsub).trans
      (Core.linear hC A1.1 (Core.subset hC (mem_filter.mp A1.2).1) B1.1 (Core.subset hC (mem_filter.mp B1.2).1) (fun h => hAB (Subtype.ext h)))
    rw [card_pair hwg.symm] at hc'; omega
  have hbi_sub : Rest.biUnion (fun T => T.1.erase g) ⊆ Y.erase g :=
    biUnion_subset.mpr fun T hT => erase_subset_erase g (hT3_sub T (mem_of_mem_erase (mem_of_mem_erase hT))).1
  have hbi_card := card_le_card hbi_sub
  rw [card_biUnion hdisj_er, card_erase_of_mem hgY, hY7] at hbi_card
  have hsum : ∑ T ∈ Rest, (T.1.erase g).card = 2 * Rest.card := by
    calc _ = ∑ _T ∈ Rest, 2 := sum_congr rfl fun T hT => by rw [card_erase_of_mem (hRest_g T hT), h3t T]
      _ = 2 * Rest.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every block of `M` through `z` covers `pd M z + 2 * td M z` distinct other vertices. -/
private lemma m_neighbors_card {L M : S} (hC : Core L M) (z : V) :
    let NB := (nb (Pairs M) z) ∪ (((Triples M).filter (z ∈ ·)).biUnion (·.erase z))
    NB ⊆ univ.erase z ∧ NB.card = pd M z + 2 * td M z := by
  intro NB
  have h3t (t : B) (ht : t ∈ Triples M) : t.card = 3 := by
    have hge := (mem_filter.mp ht).2
    have hle := Core.maxSize hC t (Core.subset hC (mem_filter.mp ht).1)
    omega
  have hdisj_t : (((Triples M).filter (z ∈ ·)) : Set B).PairwiseDisjoint (·.erase z) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]; intro w hwa hwb
    have hsub : ({z, w} : B) ⊆ a ∩ b := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
    have hc' := (card_le_card hsub).trans
      (Core.linear hC a (Core.subset hC (mem_filter.mp (mem_filter.mp ha).1).1)
        b (Core.subset hC (mem_filter.mp (mem_filter.mp hb).1).1) hab)
    rw [card_pair (mem_erase.mp hwa).1.symm] at hc'; omega
  have hdj_pt : Disjoint (nb (Pairs M) z) (((Triples M).filter (z ∈ ·)).biUnion (·.erase z)) := by
    rw [disjoint_left]; intro w hwp hwt
    obtain ⟨t, ht, hwt'⟩ := mem_biUnion.mp hwt
    have hp := mem_nb.mp hwp
    have hne : ({z, w} : B) ≠ t := fun h => by
      have c1 := pair2 hp; have c2 := h3t t (mem_filter.mp ht).1; rw [h] at c1; omega
    have hsub : ({z, w} : B) ⊆ ({z, w} : B) ∩ t := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_inter.mpr ⟨by simp, (mem_filter.mp ht).2⟩
      · exact mem_inter.mpr ⟨by simp, (mem_erase.mp hwt').2⟩
    have hc' := (card_le_card hsub).trans
      (Core.linear hC {z, w} (Core.subset hC (mem_filter.mp hp).1)
        t (Core.subset hC (mem_filter.mp (mem_filter.mp ht).1).1) hne)
    rw [card_pair (mem_pair_ne hp)] at hc'; omega
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with hwp | hwt
    · exact mem_erase.mpr ⟨(mem_pair_ne (mem_nb.mp hwp)).symm, mem_univ _⟩
    · obtain ⟨_, _, hwt'⟩ := mem_biUnion.mp hwt
      exact mem_erase.mpr ⟨(mem_erase.mp hwt').1, mem_univ _⟩
  · dsimp [NB]
    rw [card_union_of_disjoint hdj_pt, nb_card (fun _ => pair2) z, card_biUnion hdisj_t]
    have hs : ∑ t ∈ (Triples M).filter (z ∈ ·), (t.erase z).card = 2 * td M z := by
      calc _ = ∑ _t ∈ (Triples M).filter (z ∈ ·), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, h3t t (mem_filter.mp ht).1]
        _ = 2 * td M z := by rw [sum_const, smul_eq_mul, mul_comm]
    exact congrArg (pd M z + ·) hs

set_option maxHeartbeats 1600000 in
/-- Under a paired 6-coloring and `pd ≤ 8`, optimal absorption leaves `rd ≤ 6` everywhere. -/
private lemma degree_six_of_paired_six {L M : S} (hC : Core L M)
    (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 6} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A) :
    ∀ x : V, rd M A x ≤ 6 := by
  intro x
  by_contra! hgt
  have hrx_le8 : rd M A x ≤ 8 := by have := residual_split hA x; have := h8 x; omega
  have htd_pos (v : V) : 1 ≤ td M v := by
    have hfull : (Triples M).biUnion id = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      have htr : Triples M = Triples L := Core.triples hC
      rw [htr, Core.full hC, card_univ, Fintype.card_fin]
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hfull.symm ▸ mem_univ v)
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩
  have hload9 (v : V) : pd M v + td M v ≤ 9 := by
    have := h8 v; have := d_bound hC v; have := htd_pos v; omega
  let F := (univ : Finset I) \ used c A x
  let Y := nb (remaining M A) x
  have hY_card : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
  let Z_out := (univ : B) \ insert x Y
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let TF := (Triples M).attach.filter fun T => c T ∈ F
  have hF_eq : F.card = 6 - (used c A x).card := by
    dsimp [F]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hTF_card : TF.card ≤ 2 * F.card := by
    have hby : TF = F.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
      ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    rw [hby, card_biUnion]
    · calc _ ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i _ => hpaired i
        _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- Double count incidences on Y × F:
  have hinc : Y.card * F.card ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
    have hpt (y : V) (hy : y ∈ Y) :
        F.card ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
      have hcov : F ⊆ ((TF.filter fun T => y ∈ T.1).image c) ∪ ((P.filter fun p => y ∈ p.1).image Prod.snd) := by
        intro i hi
        have hiy : i ∈ used c A y := by
          have hu := no_add hA hm (mem_nb.mp hy)
          exact (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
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
  -- Every p ∈ P connects Y to Z_out with rd M A z ≥ rd M A x - 1:
  have hp_mate (p : Entry) (hp : p ∈ P) :
      ∃ z ∈ Z_out, z ∈ p.1 ∧ (p.1 ∩ Y).card = 1 ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨a, b, hab, hp1⟩ := card_eq_two.mp (pair2 (hA.1 p hpA).1)
    have hex : ∃ z : V, p.1 = {y, z} ∧ y ≠ z := by
      rw [hp1] at hyp
      rcases mem_insert.mp hyp with rfl | hb
      · exact ⟨b, hp1, hab⟩
      · obtain rfl := mem_singleton.mp hb
        exact ⟨a, by rw [hp1, pair_comm], hab.symm⟩
    obtain ⟨z, hpyz, hyz⟩ := hex
    have hp_pair : (({y, z} : B), p.2) ∈ A := by
      rcases p with ⟨e, i⟩; dsimp at hpyz ⊢; rwa [← hpyz]
    have hrz := swap_rd_le hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiF).2
    have hzx : z ≠ x := fun h =>
      (mem_sdiff.mp hiF).2 (mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by rw [h]; simp, rfl⟩))
    have huz_le3 : (used c A z).card ≤ 3 := by
      rw [used_card hc hA z]; have := residual_split hA z; have := hload9 z; omega
    have hux_le2 : (used c A x).card ≤ 2 := by
      rw [used_card hc hA x]; have := residual_split hA x; have := hload9 x; omega
    have hznotY : z ∉ Y := fun hzY => by
      have hu := no_add hA hm (mem_nb.mp hzY)
      have hc6 : (used c A x ∪ used c A z).card = 6 := by rw [hu, card_univ, Fintype.card_fin]
      have hle := card_union_le (used c A x) (used c A z)
      omega
    have hcard1 : (p.1 ∩ Y).card = 1 := by
      have heq : p.1 ∩ Y = {y} := by
        ext w; rw [hpyz]; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hznotY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [heq, card_singleton]
    exact ⟨z, mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hznotY]⟩, by rw [hpyz]; simp, hcard1, hrz⟩
  have hP_sum_Y : ∑ p ∈ P, (p.1 ∩ Y).card = P.card := by
    calc _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => (hp_mate p hp).choose_spec.2.2.1
      _ = P.card := by simp
  have hP_sum_Z : P.card = ∑ z ∈ Z_out, (P.filter fun p => z ∈ p.1).card := by
    have h1 : P.card = ∑ p ∈ P, (p.1 ∩ Z_out).card := by
      calc P.card = ∑ _p ∈ P, 1 := by simp
        _ = ∑ p ∈ P, (p.1 ∩ Z_out).card := sum_congr rfl fun p hp => by
              obtain ⟨z, hzZ, hzp, hc1, _⟩ := hp_mate p hp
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
  -- Case 1: rd M A x = 8!
  by_cases hrx8 : rd M A x = 8
  · have hux1 : (used c A x).card = 1 := by
      rw [used_card hc hA x]; have := residual_split hA x; have := h8 x; have := htd_pos x; have := hload9 x; omega
    have hF5 : F.card = 5 := by omega
    have hZ3 : Z_out.card = 3 := by
      dsimp [Z_out]; rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hxY, hY_card, hrx8, card_univ, Fintype.card_fin]
    have hTF_le30 : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 30 := by
      calc _ ≤ ∑ _T ∈ TF, 3 := sum_le_sum fun T _ => by
                have h3 : T.1.card = 3 := by
                  have hge := (mem_filter.mp T.2).2
                  have hle := Core.maxSize hC T.1 (Core.subset hC (mem_filter.mp T.2).1)
                  omega
                exact (card_le_card inter_subset_left).trans (le_of_eq h3)
        _ = 3 * TF.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 30 := by omega
    have hP_le3 : P.card ≤ 3 := by
      rw [hP_sum_Z]
      calc _ ≤ ∑ _z ∈ Z_out, 1 := sum_le_sum fun z hz => by
                by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
                · obtain ⟨p, hp⟩ := hne
                  obtain ⟨z', hz'Z, hz'p, hc1, hrz⟩ := hp_mate p (mem_filter.mp hp).1
                  have hzz' : z = z' := by
                    by_contra hne'
                    have hp2 := pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
                    have hsub : ({z, z'} : B) ⊆ p.1 ∩ Z_out := by
                      simp [insert_subset_iff, (mem_filter.mp hp).2, hz, hz'p, hz'Z]
                    have hge2 : 2 ≤ (p.1 ∩ Z_out).card := by
                      have := card_le_card hsub; rwa [card_pair hne'] at this
                    have hdj : Disjoint (p.1 ∩ Y) (p.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
                      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
                    have hle2 : (p.1 ∩ Y).card + (p.1 ∩ Z_out).card ≤ 2 := by
                      rw [← card_union_of_disjoint hdj]
                      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (le_of_eq hp2)
                    omega
                  have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
                    card_le_card (filter_subset_filter _ (filter_subset _ _))
                  have := residual_split hA z; have := h8 z; rw [hzz'] at *; omega
                · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
        _ = Z_out.card := by simp
        _ = 3 := hZ3
    rw [hY_card, hrx8, hF5, hP_sum_Y] at hinc; omega
  -- Case 2: rd M A x = 7!
  have hrx7 : rd M A x = 7 := by omega
  have hY7 : Y.card = 7 := by omega
  have hZ4 : Z_out.card = 4 := by
    dsimp [Z_out]; rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hxY, hY7, card_univ, Fintype.card_fin]
  have hPz_info (z : V) (hz : z ∈ Z_out) (hne : (P.filter fun p => z ∈ p.1).Nonempty) :
      6 ≤ rd M A z ∧ (P.filter fun p => z ∈ p.1).card ≤ ac A z ∧ ac A z ≤ 2 ∧
      (P.filter fun p => z ∈ p.1).card ≤ 2 := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
    obtain ⟨z', hz'Z, hz'p, hc1, hrz⟩ := hp_mate p hpP
    have hzz' : z = z' := by
      by_contra hne'
      have hp2 := pair2 (hA.1 p (mem_filter.mp hpP).1).1
      have hsub : ({z, z'} : B) ⊆ p.1 ∩ Z_out := by
        simp [insert_subset_iff, hzp, hz, hz'p, hz'Z]
      have hge2 : 2 ≤ (p.1 ∩ Z_out).card := by
        have := card_le_card hsub; rwa [card_pair hne'] at this
      have hdj : Disjoint (p.1 ∩ Y) (p.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
      have hle2 : (p.1 ∩ Y).card + (p.1 ∩ Z_out).card ≤ 2 := by
        rw [← card_union_of_disjoint hdj]
        exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (le_of_eq hp2)
      omega
    subst hzz'
    have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have := residual_split hA z; have := h8 z
    exact ⟨by omega, hle_ac, by omega, by omega⟩
  have hP_le8 : P.card ≤ 8 := by
    rw [hP_sum_Z]
    calc _ ≤ ∑ _z ∈ Z_out, 2 := sum_le_sum fun z hz => by
              by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
              · exact (hPz_info z hz hne).2.2.2
              · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
      _ = 2 * Z_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 8 := by rw [hZ4]
  have hF_ge4 : 4 ≤ F.card := by
    have := residual_split hA x; have := hload9 x; have := used_card hc hA x; omega
  -- Subcase 2a: F.card ≥ 5!
  by_cases hF5 : 5 ≤ F.card
  · have htb := triple_incidences_bound_7 hC hpaired F Y hY7
    change 2 * (∑ T ∈ TF, (T.1 ∩ Y).card) ≤ 6 * F.card + 21 at htb
    rw [hY7, hP_sum_Y] at hinc; omega
  -- Subcase 2b: F.card = 4!
  have hF4 : F.card = 4 := by omega
  rw [hY7, hF4, hP_sum_Y] at hinc
  have hTF_le8 : TF.card ≤ 8 := by omega
  -- Every T ∈ TF avoids x (since c T ∈ F and F = univ \ used c A x):
  have hTF_no_x (T : ↑(Triples M)) (hT : T ∈ TF) : x ∉ T.1 := fun hxT =>
    (mem_sdiff.mp (mem_filter.mp hT).2).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
  have h3t (T : ↑(Triples M)) : T.1.card = 3 := by
    have hge := (mem_filter.mp T.2).2
    have hle := Core.maxSize hC T.1 (Core.subset hC (mem_filter.mp T.2).1)
    omega
  -- Partition TF by |T ∩ Y| ∈ {0, 1, 2, 3}:
  let T3 := TF.filter fun T => (T.1 ∩ Y).card = 3
  let T2 := TF.filter fun T => (T.1 ∩ Y).card = 2
  let T1 := TF.filter fun T => (T.1 ∩ Y).card = 1
  let T0 := TF.filter fun T => (T.1 ∩ Y).card = 0
  have hT3_le5 : T3.card ≤ 5 := card_le_five_of_four_color_on_seven hC hc hY7 hF4 T3 fun T hT => by
    obtain ⟨hTF, hc3⟩ := mem_filter.mp hT
    have heq : T.1 ∩ Y = T.1 := eq_of_subset_of_card_le inter_subset_left (by rw [hc3, h3t T])
    exact ⟨heq ▸ inter_subset_right, (mem_filter.mp hTF).2⟩
  -- Pointwise split: |T ∩ Y| + |T ∩ Z_out| = 3 for every T ∈ TF:
  have hT_split (T : ↑(Triples M)) (hT : T ∈ TF) : (T.1 ∩ Y).card + (T.1 ∩ Z_out).card = 3 := by
    have hdj : Disjoint (T.1 ∩ Y) (T.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
    have hun : (T.1 ∩ Y) ∪ (T.1 ∩ Z_out) = T.1 := by
      ext w; simp only [Z_out, mem_union, mem_inter, mem_sdiff, mem_univ, mem_insert, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hw
        by_cases hwY : w ∈ Y
        · exact Or.inl ⟨hw, hwY⟩
        · exact Or.inr ⟨hw, by push Not; exact ⟨fun h => hTF_no_x T hT (h ▸ hw), hwY⟩⟩
    rw [← card_union_of_disjoint hdj, hun, h3t T]
  -- Sums over T3, T2, T1, T0:
  have hsum_TF_Y : ∑ T ∈ TF, (T.1 ∩ Y).card = 3 * T3.card + 2 * T2.card + T1.card := by
    have hpt (T : ↑(Triples M)) (hT : T ∈ TF) :
        (T.1 ∩ Y).card = (if (T.1 ∩ Y).card = 3 then 3 else 0) +
          (if (T.1 ∩ Y).card = 2 then 2 else 0) + (if (T.1 ∩ Y).card = 1 then 1 else 0) := by
      have hle : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3t T))
      interval_cases (T.1 ∩ Y).card <;> decide
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    dsimp [T3, T2, T1]; ring
  have hsum_TF_Z : ∑ T ∈ TF, (T.1 ∩ Z_out).card = T2.card + 2 * T1.card + 3 * T0.card := by
    have hpt (T : ↑(Triples M)) (hT : T ∈ TF) :
        (T.1 ∩ Z_out).card = (if (T.1 ∩ Y).card = 2 then 1 else 0) +
          (if (T.1 ∩ Y).card = 1 then 2 else 0) + (if (T.1 ∩ Y).card = 0 then 3 else 0) := by
      have hs := hT_split T hT
      have hle : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3t T))
      interval_cases h : (T.1 ∩ Y).card <;> simp_all <;> omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    dsimp [T2, T1, T0]; ring
  have hcard_TF_sum : TF.card = T3.card + T2.card + T1.card + T0.card := by
    have h1 : TF.card = ∑ _T ∈ TF, 1 := by simp
    have hpt (T : ↑(Triples M)) (_ : T ∈ TF) :
        (1 : ℕ) = (if (T.1 ∩ Y).card = 3 then 1 else 0) +
          (if (T.1 ∩ Y).card = 2 then 1 else 0) +
          (if (T.1 ∩ Y).card = 1 then 1 else 0) +
          (if (T.1 ∩ Y).card = 0 then 1 else 0) := by
      have hle : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3t T))
      interval_cases (T.1 ∩ Y).card <;> decide
    rw [h1, sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    rfl
  -- Hence P.card ≥ 7, so EVERY z ∈ Z_out has |P_z| ≥ 1!
  have hP_ge7 : 7 ≤ P.card := by omega
  have hPz_ge1 (z : V) (hz : z ∈ Z_out) : 1 ≤ (P.filter fun p => z ∈ p.1).card := by
    by_contra! h0
    have hzero : (P.filter fun p => z ∈ p.1).card = 0 := by omega
    have hrest : ∑ w ∈ Z_out.erase z, (P.filter fun p => w ∈ p.1).card ≤ 6 := by
      calc _ ≤ ∑ _w ∈ Z_out.erase z, 2 := sum_le_sum fun w hw => by
                by_cases hne : (P.filter fun p => w ∈ p.1).Nonempty
                · exact (hPz_info w (mem_of_mem_erase hw) hne).2.2.2
                · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
        _ = 2 * (Z_out.erase z).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 6 := by rw [card_erase_of_mem hz, hZ4]
    rw [← add_sum_erase _ _ hz, hzero, zero_add] at hP_sum_Z; omega
  -- For EVERY z ∈ Z_out, (TF.filter (z ∈ ·.1)).card ≤ 1!
  have htdF_le1 (z : V) (hz : z ∈ Z_out) : (TF.filter fun T => z ∈ T.1).card ≤ 1 := by
    have hne : (P.filter fun p => z ∈ p.1).Nonempty := card_pos.mp (hPz_ge1 z hz)
    obtain ⟨hrz6, hPz_ac, hac2, hPz_le2⟩ := hPz_info z hz hne
    have htdF_le_td : (TF.filter fun T => z ∈ T.1).card ≤ td M z := by
      have hsub : (TF.filter fun T => z ∈ T.1).image Subtype.val ⊆ (Triples M).filter (z ∈ ·) := fun t ht => by
        obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
        exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
      rw [← card_image_of_injective _ Subtype.val_injective]
      exact card_le_card hsub
    by_contra! hge2
    -- Then td M z = 2, ac A z = 1, rd M A z = 6, pd M z = 7, so pd M z + 2 * td M z = 11!
    have htdz2 : td M z = 2 := by have := residual_split hA z; have := d_bound hC z; have := h8 z; have := hPz_ge1 z hz; omega
    have hacz1 : ac A z = 1 := by have := residual_split hA z; have := d_bound hC z; have := h8 z; have := hPz_ge1 z hz; omega
    have hpdz7 : pd M z = 7 := by have := residual_split hA z; have := d_bound hC z; have := h8 z; have := hPz_ge1 z hz; omega
    have htdF2 : (TF.filter fun T => z ∈ T.1).card = 2 := by omega
    have hPz1 : (P.filter fun p => z ∈ p.1).card = 1 := by have := hPz_ge1 z hz; omega
    -- Hence NB(z) = univ.erase z, so x ∈ NB(z) (since x ≠ z)!
    obtain ⟨hNB_sub, hNB_card⟩ := m_neighbors_card hC z
    have hNB_eq : nb (Pairs M) z ∪ ((Triples M).filter (z ∈ ·)).biUnion (·.erase z) = univ.erase z :=
      eq_of_subset_of_card_le hNB_sub (by rw [hNB_card, hpdz7, htdz2, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin])
    have hxz : x ≠ z := fun h => (mem_sdiff.mp hz).2 (by simp [h])
    have hxNB : x ∈ nb (Pairs M) z ∪ ((Triples M).filter (z ∈ ·)).biUnion (·.erase z) :=
      hNB_eq.symm ▸ mem_erase.mpr ⟨hxz, mem_univ _⟩
    rcases mem_union.mp hxNB with hxp | hxt
    · -- {z, x} ∈ Pairs M; cannot be in rem (z ∈ Z_out) and cannot be in A (ac z = 1 saturated by P to Y)!
      have hzxP : ({x, z} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp hxp
      have hnot_rem : ({x, z} : B) ∉ remaining M A := fun hr => (mem_sdiff.mp hz).2 (mem_insert_of_mem (mem_nb.mpr hr))
      have hin_im : ({x, z} : B) ∈ A.image Prod.fst := by
        by_contra hni; exact hnot_rem (mem_sdiff.mpr ⟨hzxP, hni⟩)
      obtain ⟨q, hqA, hq1⟩ := mem_image.mp hin_im
      have hq_ai : q ∈ ai A z := mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩
      obtain ⟨p, hp⟩ := hne
      have hp_ai : p ∈ ai A z := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      have hqp : q = p := card_le_one.mp (le_of_eq hacz1) q hq_ai p hp_ai
      have hx_in_p : x ∈ p.1 := by rw [← hqp, hq1]; simp
      exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hp).1).2.1).2
        (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, hx_in_p, rfl⟩))
    · -- x ∈ t for some triple t ∈ (Triples M).filter (z ∈ ·); yet all 2 triples through z are in TF (avoiding x)!
      obtain ⟨t, ht, hxt'⟩ := mem_biUnion.mp hxt
      have himg_eq : (TF.filter fun T => z ∈ T.1).image Subtype.val = (Triples M).filter (z ∈ ·) :=
        eq_of_subset_of_card_le
          (fun u hu => by obtain ⟨T, hT, rfl⟩ := mem_image.mp hu; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
          (by rw [card_image_of_injective _ Subtype.val_injective, htdF2]; change td M z ≤ 2; omega)
      obtain ⟨T, hT, hTeq⟩ := mem_image.mp (himg_eq.symm ▸ ht)
      exact hTF_no_x T (mem_filter.mp hT).1 (hTeq.symm ▸ (mem_erase.mp hxt').2)
  -- Let Q = {z ∈ Z_out | |P_z| = 2 ∧ td_F(z) = 1}. Any two distinct vertices in Q share a triple in TF!
  let Q := Z_out.filter fun z => (P.filter fun p => z ∈ p.1).card = 2 ∧ (TF.filter fun T => z ∈ T.1).card = 1
  have hQ_share (z1 : V) (hz1 : z1 ∈ Q) (z2 : V) (hz2 : z2 ∈ Q) (h12 : z1 ≠ z2) :
      ∃ T ∈ TF, z1 ∈ T.1 ∧ z2 ∈ T.1 := by
    obtain ⟨hz1Z, hPz1, hTFz1⟩ := mem_filter.mp hz1
    obtain ⟨hz2Z, hPz2, hTFz2⟩ := mem_filter.mp hz2
    obtain ⟨hrz1, hle1, hac1_le, _⟩ := hPz_info z1 hz1Z (card_pos.mp (by omega))
    obtain ⟨hrz2, hle2, hac2_le, _⟩ := hPz_info z2 hz2Z (card_pos.mp (by omega))
    have hac1 : ac A z1 = 2 := by omega
    have hac2 : ac A z2 = 2 := by omega
    have hpd1 : pd M z1 = 8 := by have := residual_split hA z1; have := h8 z1; omega
    have htd1 : td M z1 = 1 := by have := d_bound hC z1; have := htd_pos z1; omega
    have htd2 : td M z2 = 1 := by have := residual_split hA z2; have := h8 z2; have := d_bound hC z2; have := htd_pos z2; omega
    -- All 3 colors of used c A z1 lie in F, and similarly for z2:
    have hused_subF (z : V) (hPz : (P.filter fun p => z ∈ p.1).card = 2) (hTFz : (TF.filter fun T => z ∈ T.1).card = 1)
        (hacz : ac A z = 2) (htdz : td M z = 1) : used c A z ⊆ F := by
      have hai_eq : P.filter (fun p => z ∈ p.1) = ai A z :=
        eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) (by rw [hPz]; exact le_of_eq hacz)
      have hti_eq : TF.filter (fun T => z ∈ T.1) = ti (M := M) z :=
        eq_of_subset_of_card_le (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩)
          (by rw [hTFz, ti_card, htdz])
      intro i hi
      rcases mem_union.mp hi with ht | hp
      · obtain ⟨T, hzT, hTi⟩ := mem_tc.mp ht
        have hTm : T ∈ TF.filter (fun T => z ∈ T.1) := hti_eq.symm ▸ mem_filter.mpr ⟨mem_attach _ _, hzT⟩
        exact hTi ▸ (mem_filter.mp (mem_filter.mp hTm).1).2
      · obtain ⟨p, hpA, hzp, hpi⟩ := mem_pc.mp hp
        have hpm : p ∈ P.filter (fun p => z ∈ p.1) := hai_eq.symm ▸ mem_filter.mpr ⟨hpA, hzp⟩
        exact hpi ▸ (mem_filter.mp (mem_filter.mp hpm).1).2.1
    have hu1F := hused_subF z1 hPz1 hTFz1 hac1 htd1
    have hu2F := hused_subF z2 hPz2 hTFz2 hac2 htd2
    -- {z1, z2} ∉ Pairs M:
    have hnot_pair : ({z1, z2} : B) ∉ Pairs M := fun hp => by
      by_cases hin : ({z1, z2} : B) ∈ A.image Prod.fst
      · obtain ⟨q, hqA, hq1⟩ := mem_image.mp hin
        have hai_eq : P.filter (fun p => z1 ∈ p.1) = ai A z1 :=
          eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) (by rw [hPz1]; exact le_of_eq hac1)
        have hqai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩
        have hqP : q ∈ P := (mem_filter.mp (hai_eq.symm ▸ hqai)).1
        obtain ⟨y, hy⟩ := (mem_filter.mp hqP).2.2
        have hye := (mem_inter.mp hy).1; rw [hq1] at hye
        rcases mem_insert.mp hye with rfl | hb
        · exact (mem_sdiff.mp hz1Z).2 (mem_insert_of_mem (mem_inter.mp hy).2)
        · exact (mem_sdiff.mp hz2Z).2 (mem_insert_of_mem ((mem_singleton.mp hb) ▸ (mem_inter.mp hy).2))
      · have hrem : ({z1, z2} : B) ∈ remaining M A := mem_sdiff.mpr ⟨hp, hin⟩
        have hu := no_add hA hm hrem
        have hc6 : (used c A z1 ∪ used c A z2).card = 6 := by rw [hu, card_univ, Fintype.card_fin]
        have hle4 : (used c A z1 ∪ used c A z2).card ≤ 4 := (card_le_card (union_subset hu1F hu2F)).trans (le_of_eq hF4)
        omega
    -- x ∉ NB(z1), and |NB(z1)| = 10 = |(univ.erase z1).erase x|, so z2 ∈ NB(z1)!
    obtain ⟨T1, hT1_eq⟩ := card_eq_one.mp hTFz1
    have hT1m : T1 ∈ TF.filter (fun T => z1 ∈ T.1) := hT1_eq.symm ▸ mem_singleton_self T1
    have hT1F : T1 ∈ TF := (mem_filter.mp hT1m).1
    have hz1T1 : z1 ∈ T1.1 := (mem_filter.mp hT1m).2
    have ht_eq : (Triples M).filter (z1 ∈ ·) = {T1.1} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨T1.2, hz1T1⟩))
        (by rw [card_singleton]; change td M z1 ≤ 1; omega)).symm
    obtain ⟨hNB_sub, hNB_card⟩ := m_neighbors_card hC z1
    have hxz1 : x ≠ z1 := fun h => (mem_sdiff.mp hz1Z).2 (by simp [h])
    have hx_not_NB : x ∉ nb (Pairs M) z1 ∪ ((Triples M).filter (z1 ∈ ·)).biUnion (·.erase z1) := fun hxNB => by
      rcases mem_union.mp hxNB with hxp | hxt
      · have hxzP : ({x, z1} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp hxp
        have hnot_rem : ({x, z1} : B) ∉ remaining M A := fun hr => (mem_sdiff.mp hz1Z).2 (mem_insert_of_mem (mem_nb.mpr hr))
        have hin : ({x, z1} : B) ∈ A.image Prod.fst := by by_contra hni; exact hnot_rem (mem_sdiff.mpr ⟨hxzP, hni⟩)
        obtain ⟨q, hqA, hq1⟩ := mem_image.mp hin
        have hai_eq : P.filter (fun p => z1 ∈ p.1) = ai A z1 :=
          eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) (by rw [hPz1]; exact le_of_eq hac1)
        have hqai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩
        have hqP : q ∈ P := (mem_filter.mp (hai_eq.symm ▸ hqai)).1
        exact (mem_sdiff.mp (mem_filter.mp hqP).2.1).2
          (mem_union_right _ (mem_pc.mpr ⟨q, hqA, by rw [hq1]; simp, rfl⟩))
      · rw [ht_eq, singleton_biUnion] at hxt
        exact hTF_no_x T1 hT1F (mem_erase.mp hxt).2
    have hNB_sub' : nb (Pairs M) z1 ∪ ((Triples M).filter (z1 ∈ ·)).biUnion (·.erase z1) ⊆ (univ.erase z1).erase x :=
      fun w hw => mem_erase.mpr ⟨fun h => hx_not_NB (h ▸ hw), hNB_sub hw⟩
    have hNB_eq' : nb (Pairs M) z1 ∪ ((Triples M).filter (z1 ∈ ·)).biUnion (·.erase z1) = (univ.erase z1).erase x :=
      eq_of_subset_of_card_le hNB_sub' (by
        have hcard10 : (nb (Pairs M) z1 ∪ ((Triples M).filter (z1 ∈ ·)).biUnion (·.erase z1)).card = 10 := by
          change _ = 10; rw [hNB_card, hpd1, htd1]
        rw [hcard10, card_erase_of_mem (mem_erase.mpr ⟨hxz1, mem_univ _⟩),
            card_erase_of_mem (mem_univ z1), card_univ, Fintype.card_fin])
    have hz2x : z2 ≠ x := fun h => (mem_sdiff.mp hz2Z).2 (by simp [h])
    have hz2NB : z2 ∈ nb (Pairs M) z1 ∪ ((Triples M).filter (z1 ∈ ·)).biUnion (·.erase z1) :=
      hNB_eq'.symm ▸ mem_erase.mpr ⟨hz2x, mem_erase.mpr ⟨h12.symm, mem_univ _⟩⟩
    rcases mem_union.mp hz2NB with hz2p | hz2t
    · exact (hnot_pair (mem_nb.mp hz2p)).elim
    · rw [ht_eq, singleton_biUnion] at hz2t
      exact ⟨T1, hT1F, hz1T1, (mem_erase.mp hz2t).2⟩
  -- Bound S_Z := ∑ z ∈ Z_out, td_F(z) ≤ Q.card + (8 - P.card):
  have hSZ_eq : ∑ z ∈ Z_out, (TF.filter fun T => z ∈ T.1).card = T2.card + 2 * T1.card + 3 * T0.card := by
    rw [← hsum_TF_Z]
    have h1 (T : ↑(Triples M)) : (T.1 ∩ Z_out).card = (Z_out.filter (· ∈ T.1)).card := by congr 1; ext z; simp [and_comm]
    simp only [h1, card_filter]; rw [Finset.sum_comm]
  have hSZ_ub : ∑ z ∈ Z_out, (TF.filter fun T => z ∈ T.1).card + P.card ≤ Q.card + 8 := by
    rw [hP_sum_Z, ← sum_add_distrib]
    have hpt (z : V) (hz : z ∈ Z_out) :
        (TF.filter fun T => z ∈ T.1).card + (P.filter fun p => z ∈ p.1).card ≤
          (if z ∈ Q then 1 else 0) + 2 := by
      have h1 := htdF_le1 z hz
      have h2 := hPz_ge1 z hz
      have h3 := (hPz_info z hz (card_pos.mp h2)).2.2.2
      by_cases hzQ : z ∈ Q
      · rw [if_pos hzQ]; omega
      · rw [if_neg hzQ]
        by_cases hp2 : (P.filter fun p => z ∈ p.1).card = 2
        · have ht0 : (TF.filter fun T => z ∈ T.1).card = 0 := by
            by_contra hne
            exact hzQ (mem_filter.mpr ⟨hz, hp2, by omega⟩)
          omega
        · omega
    calc _ ≤ ∑ z ∈ Z_out, ((if z ∈ Q then 1 else 0) + 2) := sum_le_sum hpt
      _ = (∑ z ∈ Z_out, if z ∈ Q then 1 else 0) + ∑ _z ∈ Z_out, 2 := sum_add_distrib
      _ = Q.card + 8 := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one,
                show Z_out.filter (· ∈ Q) = Q by ext z; simp only [mem_filter, Q]; tauto,
                sum_const, smul_eq_mul, mul_comm, hZ4]; omega
  -- Finish by cases on Q.card:
  by_cases hQ1 : Q.card ≤ 1
  · omega
  · -- 2 ≤ Q.card: pick z1 ≠ z2 ∈ Q, they share a triple T* ∈ TF, and EVERY z ∈ Q lies in T*!
    obtain ⟨z1, hz1, z2, hz2, h12⟩ := one_lt_card.mp (by omega : 1 < Q.card)
    obtain ⟨Tstar, hTstarF, hz1T, hz2T⟩ := hQ_share z1 hz1 z2 hz2 h12
    have hQ_sub : Q ⊆ Tstar.1 ∩ Z_out := fun z hz => by
      refine mem_inter.mpr ⟨?_, (mem_filter.mp hz).1⟩
      by_cases hz_eq : z = z1
      · exact hz_eq ▸ hz1T
      · obtain ⟨Tz, hTzF, hz1Tz, hzTz⟩ := hQ_share z1 hz1 z hz (Ne.symm hz_eq)
        have hTzeq : Tz = Tstar := card_le_one.mp (le_of_eq (mem_filter.mp hz1).2.2)
          Tz (mem_filter.mpr ⟨hTzF, hz1Tz⟩) Tstar (mem_filter.mpr ⟨hTstarF, hz1T⟩)
        exact hTzeq ▸ hzTz
    have hQ_le_TZ : Q.card ≤ (Tstar.1 ∩ Z_out).card := card_le_card hQ_sub
    have hTstar_sp := hT_split Tstar hTstarF
    by_cases hQ2 : Q.card = 2
    · -- Tstar ∈ T1 ∪ T0, so 1 ≤ T1.card + T0.card!
      have h10 : 1 ≤ T1.card + T0.card := by
        by_cases h0 : (Tstar.1 ∩ Y).card = 0
        · have : 1 ≤ T0.card := card_pos.mpr ⟨Tstar, mem_filter.mpr ⟨hTstarF, h0⟩⟩; omega
        · have : 1 ≤ T1.card := card_pos.mpr ⟨Tstar, mem_filter.mpr ⟨hTstarF, by omega⟩⟩; omega
      omega
    · -- Q.card = 3, so Tstar ∈ T0 (1 ≤ T0.card)!
      have hQ3 : Q.card = 3 := by omega
      have hT0_pos : 1 ≤ T0.card := card_pos.mpr ⟨Tstar, mem_filter.mpr ⟨hTstarF, by omega⟩⟩
      omega

set_option maxHeartbeats 1600000 in
/-- Helper for `forest_of_paired_six`: if a mate `v9` of `u` (across hard edge `{w, u}`) has `td M v9 ≤ 1`,
swapping `{w, u}` with `({u, v9}, i0)` keeps `score` optimal and yields an absorbed edge `({v9, q}, j) ∈ A`
with `j ∈ Sy`, `rd M A q = 5`, `td M q ≤ 2`, and `used c A q = insert j Sx`. -/
private lemma swap_z_extra_mate {L M : S} (hC : Core L M)
    (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {Sx : Finset I} (hSx3 : Sx.card = 3)
    {u w v9 : V} {i0 : I}
    (hru6 : rd M A u = 6) (hrw6 : rd M A w = 6) (hrv9 : rd M A v9 = 5)
    (htdv9 : td M v9 ≤ 1) (hi0 : i0 ∈ Sx)
    (huS : used c A u = Sx) (hwS : used c A w = univ \ Sx)
    (hv9u : used c A v9 = insert i0 (univ \ Sx))
    (hewu : ({w, u} : B) ∈ remaining M A) (huv9 : (({u, v9} : B), i0) ∈ A)
    (hnowv9 : ∀ j : I, (({w, v9} : B), j) ∉ A) :
    ∃ q : V, ∃ j ∈ (univ : Finset I) \ Sx,
      (({v9, q} : B), j) ∈ A ∧ rd M A q = 5 ∧ td M q ≤ 2 ∧ used c A q = insert j Sx := by
  let Sy : Finset I := univ \ Sx
  have hSy3 : Sy.card = 3 := by
    dsimp [Sy]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSx3]
  have htd_pos (v : V) : 1 ≤ td M v := by
    have hfull : (Triples M).biUnion id = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      have htr : Triples M = Triples L := Core.triples hC
      rw [htr, Core.full hC, card_univ, Fintype.card_fin]
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hfull.symm ▸ mem_univ v)
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩
  have hload9 (v : V) : pd M v + td M v ≤ 9 := by
    have := h8 v; have := d_bound hC v; have := htd_pos v; omega
  have hv9_ac3 : ac A v9 = 3 := by
    have := used_card hc hA v9; rw [hv9u, card_insert_of_notMem (by simp [hi0]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, hSx3] at this
    have := htd_pos v9; omega
  have hi_not_w : i0 ∉ used c A w := by rw [hwS]; simp [hi0]
  have hwv9 : w ≠ v9 := fun h => by rw [h] at hrw6; omega
  have hwu : w ≠ u := mem_pair_ne (mem_sdiff.mp hewu).1
  have huv9_ne : u ≠ v9 := mem_pair_ne (hA.1 _ huv9).1
  let D := insert (({w, u} : B), i0) (A.erase (({u, v9} : B), i0))
  have hD : Valid c D :=
    valid_ins (valid_sub hA (erase_subset _ _)) (mem_sdiff.mp hewu).1
      (fun h => by obtain ⟨q, hq, hq1⟩ := mem_image.mp h; exact (mem_sdiff.mp hewu).2 (mem_image.mpr ⟨q, (mem_erase.mp hq).2, hq1⟩))
      (fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact fun h => hi_not_w (used_sub (erase_subset _ _) x h)
        · exact erase_free hA huv9 (by simp))
  have hremD : remaining M D = insert {u, v9} ((remaining M A).erase {w, u}) := by
    ext e; simp only [remaining, D, image_insert, mem_sdiff, mem_insert, mem_erase, mem_image]
    constructor
    · rintro ⟨heM, hno⟩
      by_cases heuv : e = {u, v9}
      · exact Or.inl heuv
      · refine Or.inr ⟨fun h => hno (Or.inl h), heM, fun ⟨q, hq, hq1⟩ => hno (Or.inr ⟨q, ⟨?_, hq⟩, hq1⟩)⟩
        intro hqp; subst hqp; exact heuv hq1.symm
    · rintro (rfl | ⟨hne, heM, hno⟩)
      · refine ⟨(hA.1 _ huv9).1, ?_⟩
        rintro (h | ⟨q, ⟨hqne, hqA⟩, hq1⟩)
        · exact (mem_sdiff.mp hewu).2 (mem_image.mpr ⟨_, huv9, h⟩)
        · exact (hA.2 q hqA _ huv9 hqne).1 hq1
      · refine ⟨heM, ?_⟩
        rintro (h | ⟨q, ⟨_, hqA⟩, hq1⟩)
        · exact hne h
        · exact hno ⟨q, hqA, hq1⟩
  have huv9_not : ({u, v9} : B) ∉ (remaining M A).erase {w, u} := fun h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_image.mpr ⟨_, huv9, rfl⟩)
  have hrdD_all (x : V) : rd M D x =
      if x = w then rd M A w - 1 else if x = v9 then rd M A v9 + 1 else rd M A x := by
    have hstep : PairDegree (insert {u, v9} ((remaining M A).erase {w, u})) x =
        (if x ∈ ({u, v9} : B) then 1 else 0) + PairDegree ((remaining M A).erase {w, u}) x := by
      unfold PairDegree; rw [filter_insert]
      split_ifs with hx'
      · rw [card_insert_of_notMem (fun h => huv9_not (mem_filter.mp h).1)]; omega
      · omega
    change PairDegree (remaining M D) x = _
    rw [hremD, hstep, deg_erase_edge hwu hewu x]
    have hrw : 1 ≤ rd M A w := card_pos.mpr ⟨{w, u}, mem_filter.mpr ⟨hewu, by simp⟩⟩
    have hru : 1 ≤ rd M A u := card_pos.mpr ⟨{w, u}, mem_filter.mpr ⟨hewu, by simp⟩⟩
    by_cases hxw : x = w
    · subst hxw; simp [hwu, hwv9]
    · by_cases hxv9 : x = v9
      · subst hxv9; simp [hwv9.symm, huv9_ne.symm]; omega
      · by_cases hxu : x = u
        · subst hxu; simp [hwu.symm, huv9_ne]; omega
        · simp [hxw, hxv9, hxu]
  have hDw_rd : rd M D w = 5 := by rw [hrdD_all w, if_pos rfl]; omega
  have hDv9_rd : rd M D v9 = 6 := by rw [hrdD_all v9, if_neg hwv9.symm, if_pos rfl]; omega
  have hDr_rd (x : V) (hxw : x ≠ w) (hxv9 : x ≠ v9) : rd M D x = rd M A x := by
    rw [hrdD_all x, if_neg hxw, if_neg hxv9]
  have hDv9_ac : ac D v9 = 2 := by
    have := residual_split hA v9; have := residual_split hD v9; omega
  have hscore_eq : score M D = score M A := by
    have hsA := add_sum_erase univ (fun x => 121 - rd M A x * rd M A x) (mem_univ w)
    have hsD := add_sum_erase univ (fun x => 121 - rd M D x * rd M D x) (mem_univ w)
    have hv9_er : v9 ∈ univ.erase w := mem_erase.mpr ⟨hwv9.symm, mem_univ _⟩
    have hsA2 := add_sum_erase (univ.erase w) (fun x => 121 - rd M A x * rd M A x) hv9_er
    have hsD2 := add_sum_erase (univ.erase w) (fun x => 121 - rd M D x * rd M D x) hv9_er
    have hrest_eq : ∑ x ∈ (univ.erase w).erase v9, (121 - rd M D x * rd M D x) =
        ∑ x ∈ (univ.erase w).erase v9, (121 - rd M A x * rd M A x) :=
      sum_congr rfl fun x hx => by
        rw [hDr_rd x (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_erase.mp hx).1]
    change ∑ x : V, (121 - rd M D x * rd M D x) = ∑ x : V, (121 - rd M A x * rd M A x)
    rw [← hsD, ← hsD2, ← hsA, ← hsA2, hrest_eq, hDw_rd, hDv9_rd, hrw6, hrv9]; ring
  have hmD : ∀ E, Valid c E → score M E ≤ score M D := fun E hE => hscore_eq.symm ▸ hm E hE
  have huv9_remD : ({u, v9} : B) ∈ remaining M D := by
    rw [hremD]; exact mem_insert_self _ _
  have hDu_used : used c D u = Sx := by
    rw [← huS]
    ext j; simp only [used, mem_union, mem_pc]
    constructor
    · rintro (ht | ⟨q, hqD, huq, rfl⟩)
      · exact Or.inl ht
      · rcases mem_insert.mp hqD with rfl | hqer
        · exact Or.inr ⟨_, huv9, by simp, rfl⟩
        · exact Or.inr ⟨q, mem_of_mem_erase hqer, huq, rfl⟩
    · rintro (ht | ⟨q, hqA, huq, rfl⟩)
      · exact Or.inl ht
      · by_cases hq : q = (({u, v9} : B), i0)
        · rw [hq]; exact Or.inr ⟨(({w, u} : B), i0), mem_insert_self _ _, by simp, rfl⟩
        · exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hq, hqA⟩), huq, rfl⟩
  have hDv9_used : used c D v9 = Sy := by
    have hsub : used c D v9 ⊆ Sy := fun j hj => by
      have hjA : j ∈ used c A v9 := by
        rcases mem_union.mp hj with ht | hp
        · exact mem_union_left _ ht
        · obtain ⟨q, hqD, hv9q, rfl⟩ := mem_pc.mp hp
          rcases mem_insert.mp hqD with rfl | hqer
          · exfalso; simp only [mem_insert, mem_singleton] at hv9q
            rcases hv9q with h | h; exact hwv9 h.symm; exact huv9_ne h.symm
          · exact mem_union_right _ (mem_pc.mpr ⟨q, mem_of_mem_erase hqer, hv9q, rfl⟩)
      rw [hv9u] at hjA
      rcases mem_insert.mp hjA with rfl | hjSy
      · exfalso
        rcases mem_union.mp hj with ht | hp
        · obtain ⟨T, hv9T, hTi⟩ := mem_tc.mp ht
          exact disjoint_left.mp ((hA.1 _ huv9).2 T hTi) hv9T (by simp)
        · obtain ⟨q, hqD, hv9q, hqi⟩ := mem_pc.mp hp
          rcases mem_insert.mp hqD with rfl | hqer
          · simp only [mem_insert, mem_singleton] at hv9q
            rcases hv9q with h | h; exact hwv9 h.symm; exact huv9_ne h.symm
          · exact disjoint_left.mp ((hA.2 _ (mem_of_mem_erase hqer) _ huv9 (mem_erase.mp hqer).1).2 hqi) hv9q (by simp)
      · exact hjSy
    refine eq_of_subset_of_card_le hsub ?_
    rw [used_card hc hD v9, hSy3]; have := htd_pos v9; omega
  have hpos_D : 0 < (ai D v9).card := by change 0 < ac D v9; omega
  obtain ⟨p, hpD_ai⟩ := card_pos.mp hpos_D
  obtain ⟨hpD, hv9p⟩ := mem_filter.mp hpD_ai
  have hpA : p ∈ A := by
    rcases mem_insert.mp hpD with rfl | hper
    · exfalso; simp only [mem_insert, mem_singleton] at hv9p
      rcases hv9p with h | h; exact hwv9 h.symm; exact huv9_ne h.symm
    · exact mem_of_mem_erase hper
  obtain ⟨a, b, hab, hp1⟩ := card_eq_two.mp (pair2 (hD.1 p hpD).1)
  have hex : ∃ q : V, p.1 = {v9, q} ∧ v9 ≠ q := by
    rw [hp1] at hv9p
    rcases mem_insert.mp hv9p with rfl | hb
    · exact ⟨b, hp1, hab⟩
    · obtain rfl := mem_singleton.mp hb; exact ⟨a, by rw [hp1, pair_comm], hab.symm⟩
  obtain ⟨q, hpq, hv9q⟩ := hex
  have hpD_pair : (({v9, q} : B), p.2) ∈ D := by rcases p with ⟨e, j⟩; dsimp at hpq ⊢; rwa [← hpq]
  have hpA_pair : (({v9, q} : B), p.2) ∈ A := by rcases p with ⟨e, j⟩; dsimp at hpq ⊢; rwa [← hpq]
  have hjSy : p.2 ∈ Sy := hDv9_used ▸ mem_union_right _ (mem_pc.mpr ⟨_, hpD_pair, by simp, rfl⟩)
  have hj_not_u : p.2 ∉ used c D u := by rw [hDu_used]; exact (mem_sdiff.mp hjSy).2
  have hq_ne_w : q ≠ w := fun h => hnowv9 p.2 (by rw [pair_comm, ← h]; exact hpA_pair)
  have hrq5_D : 5 ≤ rd M D q := by
    have := swap_rd_le hD hmD huv9_remD hpD_pair hj_not_u
    have hu6 : rd M D u = 6 := by rw [hDr_rd u hwu.symm huv9_ne]; exact hru6
    omega
  have hrq5_A : 5 ≤ rd M A q := by rw [← hDr_rd q hq_ne_w hv9q.symm]; exact hrq5_D
  have hrecD : used c D v9 ∪ used c D q = univ :=
    recolor_no_common_free hD hmD huv9_remD hpD_pair hj_not_u
  have hq_ne_u : q ≠ u := fun h => by
    subst h; exact hj_not_u (mem_union_right _ (mem_pc.mpr ⟨_, hpD_pair, by simp, rfl⟩))
  have hDq_used : used c D q = used c A q := by
    ext j; simp only [used, mem_union, mem_pc]
    constructor
    · rintro (ht | ⟨r, hrD, hqr, rfl⟩)
      · exact Or.inl ht
      · rcases mem_insert.mp hrD with rfl | hrer
        · exfalso; simp only [mem_insert, mem_singleton] at hqr
          rcases hqr with h | h; exact hq_ne_w h; exact hq_ne_u h
        · exact Or.inr ⟨r, mem_of_mem_erase hrer, hqr, rfl⟩
    · rintro (ht | ⟨r, hrA, hqr, rfl⟩)
      · exact Or.inl ht
      · by_cases hr : r = (({u, v9} : B), i0)
        · exfalso; rw [hr] at hqr; simp only [mem_insert, mem_singleton] at hqr
          rcases hqr with h | h; exact hq_ne_u h; exact hv9q h.symm
        · exact Or.inr ⟨r, mem_insert_of_mem (mem_erase.mpr ⟨hr, hrA⟩), hqr, rfl⟩
  rw [hDv9_used, hDq_used] at hrecD
  have hsub_q : insert p.2 Sx ⊆ used c A q := fun j hj => by
    rcases mem_insert.mp hj with rfl | hj0
    · exact mem_union_right _ (mem_pc.mpr ⟨_, hpA_pair, by simp, rfl⟩)
    · have hmem : j ∈ Sy ∪ used c A q := hrecD.symm ▸ mem_univ j
      exact (mem_union.mp hmem).resolve_left (fun h => (mem_sdiff.mp h).2 hj0)
  have hcard_ins : (insert p.2 Sx).card = 4 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hjSy).2, hSx3]
  have huq_ge4 : 4 ≤ (used c A q).card := hcard_ins ▸ card_le_card hsub_q
  have hspq := residual_split hA q; have hloadq := hload9 q; have hucq := used_card hc hA q; have hdbq := d_bound hC q
  have hacq_pos : 1 ≤ ac A q := card_pos.mpr ⟨_, mem_filter.mpr ⟨hpA_pair, by simp⟩⟩
  have htdq2 : td M q ≤ 2 := by omega
  have hrq_eq5 : rd M A q = 5 := by omega
  have huq_eq : used c A q = insert p.2 Sx := (eq_of_subset_of_card_le hsub_q (by omega)).symm
  exact ⟨q, p.2, hjSy, hpA_pair, hrq_eq5, htdq2, huq_eq⟩

set_option maxHeartbeats 1600000 in
/-- Under a paired 6-coloring and `pd ≤ 8`, optimal absorption leaves a forest of hard tight edges. -/
private lemma forest_of_paired_six {L M : S} (hC : Core L M)
    (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hrd6 : ∀ x : V, rd M A x ≤ 6) :
    ForestOn (HardEdges M (remaining M A) 6) (Tight (remaining M A) 6) := by
  intro W hW hWne
  by_contra hno
  push Not at hno
  have htd_pos (v : V) : 1 ≤ td M v := by
    have hfull : (Triples M).biUnion id = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      have htr : Triples M = Triples L := Core.triples hC
      rw [htr, Core.full hC, card_univ, Fintype.card_fin]
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hfull.symm ▸ mem_univ v)
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩
  have hload9 (v : V) : pd M v + td M v ≤ 9 := by
    have := h8 v; have := d_bound hC v; have := htd_pos v; omega
  -- Every x ∈ W has rd M A x = 6, pd M x + td M x = 9, (used c A x).card = 3, 1 ≤ ac A x, td M x ≤ 2:
  have hW_props (x : V) (hxW : x ∈ W) :
      rd M A x = 6 ∧ (used c A x).card = 3 ∧ td M x ≤ 2 ∧ 1 ≤ ac A x ∧ pd M x + td M x = 9 := by
    have hrx6 : rd M A x = 6 := (mem_filter.mp (hW hxW)).2
    obtain ⟨e, he⟩ := card_pos.mp (by have := hno x hxW; omega :
      0 < ((HardEdges M (remaining M A) 6).filter fun e => x ∈ e ∧ e ⊆ W).card)
    obtain ⟨heH, hxe, heW⟩ := mem_filter.mp he
    obtain ⟨heR, hload⟩ := mem_filter.mp heH
    obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp heR).1)
    rw [heuv, sum_pair huv] at hload
    have hle_load (w : V) (hwW : w ∈ W) : Load M (12 - 6) w ≤ 3 := by
      change td M w + (pd M w - 6) ≤ 3
      have hrw : rd M A w = 6 := (mem_filter.mp (hW hwW)).2
      have := residual_split hA w; have := hload9 w; omega
    have hlu := hle_load u (heW (by rw [heuv]; simp))
    have hlv := hle_load v (heW (by rw [heuv]; simp))
    have hlx : Load M (12 - 6) x = 3 := by
      rw [heuv] at hxe
      rcases mem_insert.mp hxe with rfl | hv'
      · omega
      · rw [mem_singleton.mp hv']; omega
    change td M x + (pd M x - 6) = 3 at hlx
    have hsp := residual_split hA x
    have hdb := d_bound hC x
    have hpx := h8 x
    have huc := used_card hc hA x
    have htp := htd_pos x
    refine ⟨hrx6, by omega, by omega, by omega, by omega⟩
  -- For any hard edge {x, y} with x, y ∈ W, used c A x and used c A y are complementary 3-sets!
  have hcomp_used {x y : V} (hxW : x ∈ W) (hyW : y ∈ W)
      (he : ({x, y} : B) ∈ remaining M A) : used c A y = univ \ used c A x := by
    have hu := no_add hA hm he
    have hcx := (hW_props x hxW).2.1
    have hcy := (hW_props y hyW).2.1
    have hdisj : Disjoint (used c A x) (used c A y) := by
      have h := card_union_add_card_inter (used c A x) (used c A y)
      rw [hu, card_univ, Fintype.card_fin, hcx, hcy] at h
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    ext i; simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hy hx; exact disjoint_left.mp hdisj hx hy
    · intro hnx
      have hmem : i ∈ used c A x ∪ used c A y := hu.symm ▸ mem_univ i
      exact (mem_union.mp hmem).resolve_left hnx
  obtain ⟨x0, hx0W⟩ := hWne
  let S0 : Finset I := used c A x0
  let S1 : Finset I := univ \ S0
  have hS0_3 : S0.card = 3 := (hW_props x0 hx0W).2.1
  have hS1_3 : S1.card = 3 := by
    dsimp [S1]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS0_3]
  have hS0_eq : univ \ S1 = S0 := by ext i; simp [S1]
  let W0 : B := W.filter fun x => used c A x = S0
  let W1 : B := W.filter fun x => used c A x = S1
  have hx0_W0 : x0 ∈ W0 := mem_filter.mpr ⟨hx0W, rfl⟩
  have hnb_pair (u : V) (huW : u ∈ W) :
      ∃ v1 v2 : V, v1 ≠ v2 ∧ v1 ∈ W ∧ v2 ∈ W ∧
        ({u, v1} : B) ∈ remaining M A ∧ ({u, v2} : B) ∈ remaining M A := by
    have hge2 := hno u huW
    obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by omega : 1 <
      ((HardEdges M (remaining M A) 6).filter fun e => u ∈ e ∧ e ⊆ W).card)
    have hget (e : B) (he : e ∈ (HardEdges M (remaining M A) 6).filter fun e => u ∈ e ∧ e ⊆ W) :
        ∃ v ∈ W, e = {u, v} ∧ ({u, v} : B) ∈ remaining M A := by
      obtain ⟨heH, hue, heW⟩ := mem_filter.mp he
      have heR := (mem_filter.mp heH).1
      obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp heR).1)
      rw [heab] at hue
      rcases mem_insert.mp hue with rfl | hb
      · exact ⟨b, heW (by rw [heab]; simp), heab, heab ▸ heR⟩
      · obtain rfl := mem_singleton.mp hb
        have he' : e = {u, a} := by rw [heab, pair_comm]
        exact ⟨a, heW (by rw [heab]; simp), he', he' ▸ heR⟩
    obtain ⟨v1, hv1W, he1_eq, hr1⟩ := hget e1 he1
    obtain ⟨v2, hv2W, he2_eq, hr2⟩ := hget e2 he2
    exact ⟨v1, v2, fun h => he12 (by rw [he1_eq, he2_eq, h]), hv1W, hv2W, hr1, hr2⟩
  have hW1_ge2 : 2 ≤ W1.card := by
    obtain ⟨v1, v2, hv12, hv1W, hv2W, hr1, hr2⟩ := hnb_pair x0 hx0W
    have hv1_W1 : v1 ∈ W1 := mem_filter.mpr ⟨hv1W, hcomp_used hx0W hv1W hr1⟩
    have hv2_W1 : v2 ∈ W1 := mem_filter.mpr ⟨hv2W, hcomp_used hx0W hv2W hr2⟩
    have hsub : ({v1, v2} : B) ⊆ W1 := by simp [insert_subset_iff, hv1_W1, hv2_W1]
    exact (card_pair hv12) ▸ card_le_card hsub
  have hW0_ge2 : 2 ≤ W0.card := by
    obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < W1.card)
    obtain ⟨hy0W, hy0S⟩ := mem_filter.mp hy0
    obtain ⟨u1, u2, hu12, hu1W, hu2W, hr1, hr2⟩ := hnb_pair y0 hy0W
    have hu1_W0 : u1 ∈ W0 := mem_filter.mpr ⟨hu1W, (hcomp_used hy0W hu1W hr1).trans (by rw [hy0S, hS0_eq])⟩
    have hu2_W0 : u2 ∈ W0 := mem_filter.mpr ⟨hu2W, (hcomp_used hy0W hu2W hr2).trans (by rw [hy0S, hS0_eq])⟩
    have hsub : ({u1, u2} : B) ⊆ W0 := by simp [insert_subset_iff, hu1_W0, hu2_W0]
    exact (card_pair hu12) ▸ card_le_card hsub
  -- Any absorbed edge ({u, z}, i) ∈ A at u ∈ W (with used c A u = Sx) forces rd z = 5, td z ≤ 2, used z = insert i (univ \ Sx)!
  have mate_of_edge {Sx : Finset I} (hSx3 : Sx.card = 3)
      {u z : V} {i : I} (huW : u ∈ W) (huS : used c A u = Sx)
      (hp_pair : (({u, z} : B), i) ∈ A) :
      i ∈ Sx ∧ rd M A z = 5 ∧ td M z ≤ 2 ∧ used c A z = insert i (univ \ Sx) := by
    obtain ⟨v, _, _, hvW, _, heuv, _⟩ := hnb_pair u huW
    have hiSx : i ∈ Sx := huS ▸ mem_union_right _ (mem_pc.mpr ⟨({u, z}, i), hp_pair, by simp, rfl⟩)
    have hvS : used c A v = univ \ Sx := (hcomp_used huW hvW heuv).trans (by rw [huS])
    have hi_not_v : i ∉ used c A v := by rw [hvS]; simp [hiSx]
    have hevu : ({v, u} : B) ∈ remaining M A := by simpa [pair_comm] using heuv
    have hrz5 : 5 ≤ rd M A z := by
      have hrv6 := (hW_props v hvW).1
      have := swap_rd_le hA hm hevu hp_pair hi_not_v; omega
    have hrec : used c A u ∪ used c A z = univ :=
      recolor_no_common_free hA hm hevu hp_pair hi_not_v
    have hsub_z : insert i (univ \ Sx) ⊆ used c A z := fun j hj => by
      rcases mem_insert.mp hj with rfl | hjc
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
      · have hmem : j ∈ used c A u ∪ used c A z := hrec.symm ▸ mem_univ j
        rw [huS] at hmem
        exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hjc).2
    have hcard_ins : (insert i (univ \ Sx)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hiSx]), card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, hSx3]
    have huz_ge4 : 4 ≤ (used c A z).card := hcard_ins ▸ card_le_card hsub_z
    have hspz := residual_split hA z
    have hdz := d_bound hC z
    have hloadz := hload9 z
    have hucz := used_card hc hA z
    have hacz_pos : 1 ≤ ac A z := card_pos.mpr ⟨({u, z}, i), mem_filter.mpr ⟨hp_pair, by simp⟩⟩
    have htdz2 : td M z ≤ 2 := by omega
    have hrz_eq5 : rd M A z = 5 := by omega
    have huz4 : (used c A z).card = 4 := by omega
    have huz_eq : used c A z = insert i (univ \ Sx) :=
      (eq_of_subset_of_card_le hsub_z (by omega)).symm
    exact ⟨hiSx, hrz_eq5, htdz2, huz_eq⟩
  have mate_of_W {Sx : Finset I} (hSx3 : Sx.card = 3) (u : V) (huW : u ∈ W) (huS : used c A u = Sx) :
      ∃ z : V, ∃ i ∈ Sx, (({u, z} : B), i) ∈ A ∧ rd M A z = 5 ∧ td M z ≤ 2 ∧
        used c A z = insert i (univ \ Sx) := by
    have hac_pos : 1 ≤ (ai A u).card := (hW_props u huW).2.2.2.1
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (ai A u).card)
    obtain ⟨hpA, hup⟩ := mem_filter.mp hp
    obtain ⟨a, b, hab, hp1⟩ := card_eq_two.mp (pair2 (hA.1 p hpA).1)
    have hex : ∃ z : V, p.1 = {u, z} ∧ u ≠ z := by
      rw [hp1] at hup
      rcases mem_insert.mp hup with rfl | hb
      · exact ⟨b, hp1, hab⟩
      · obtain rfl := mem_singleton.mp hb
        exact ⟨a, by rw [hp1, pair_comm], hab.symm⟩
    obtain ⟨z, hpuz, _⟩ := hex
    have hp_pair : (({u, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hpuz ⊢; rwa [← hpuz]
    obtain ⟨hiSx, hrz5, htdz2, huz_eq⟩ := mate_of_edge hSx3 huW huS hp_pair
    exact ⟨z, p.2, hiSx, hp_pair, hrz5, htdz2, huz_eq⟩
  choose z0 i0 hi0S hz0A hz0_rd hz0_td hz0_u using fun u : ↑W0 =>
    mate_of_W hS0_3 u.1 (mem_filter.mp u.2).1 (mem_filter.mp u.2).2
  choose z1 i1 hi1S hz1A hz1_rd hz1_td hz1_u using fun v : ↑W1 =>
    mate_of_W hS1_3 v.1 (mem_filter.mp v.2).1 (mem_filter.mp v.2).2
  have hz0_inj : Function.Injective z0 := fun u1 u2 heq => Subtype.ext <| by
    have hi_eq : i0 u1 = i0 u2 := by
      have hmem : i0 u2 ∈ used c A (z0 u1) := by rw [heq, hz0_u u2]; simp
      rw [hz0_u u1] at hmem
      rcases mem_insert.mp hmem with h | hc'
      · exact h.symm
      · exact ((mem_sdiff.mp hc').2 (hi0S u2)).elim
    have hp1 : (({u1.1, z0 u1} : B), i0 u1) ∈ A := hz0A u1
    have hp2 : (({u2.1, z0 u1} : B), i0 u1) ∈ A := by rw [heq, hi_eq]; exact hz0A u2
    have hpeq : (({u1.1, z0 u1} : B), i0 u1) = (({u2.1, z0 u1} : B), i0 u1) := by
      by_contra hne
      exact disjoint_left.mp ((hA.2 _ hp1 _ hp2 hne).2 rfl) (show z0 u1 ∈ ({u1.1, z0 u1} : B) by simp) (by simp)
    have hset : ({u1.1, z0 u1} : B) = {u2.1, z0 u1} := congrArg Prod.fst hpeq
    have hu1_ne : u1.1 ≠ z0 u1 := mem_pair_ne (hA.1 _ hp1).1
    have : u1.1 ∈ ({u2.1, z0 u1} : B) := by rw [← hset]; simp
    simpa [hu1_ne] using this
  have hz1_inj : Function.Injective z1 := fun v1 v2 heq => Subtype.ext <| by
    have hi_eq : i1 v1 = i1 v2 := by
      have hmem : i1 v2 ∈ used c A (z1 v1) := by rw [heq, hz1_u v2]; simp
      rw [hz1_u v1] at hmem
      rcases mem_insert.mp hmem with h | hc'
      · exact h.symm
      · exact ((mem_sdiff.mp hc').2 (hi1S v2)).elim
    have hp1 : (({v1.1, z1 v1} : B), i1 v1) ∈ A := hz1A v1
    have hp2 : (({v2.1, z1 v1} : B), i1 v1) ∈ A := by rw [heq, hi_eq]; exact hz1A v2
    have hpeq : (({v1.1, z1 v1} : B), i1 v1) = (({v2.1, z1 v1} : B), i1 v1) := by
      by_contra hne
      exact disjoint_left.mp ((hA.2 _ hp1 _ hp2 hne).2 rfl) (show z1 v1 ∈ ({v1.1, z1 v1} : B) by simp) (by simp)
    have hset : ({v1.1, z1 v1} : B) = {v2.1, z1 v1} := congrArg Prod.fst hpeq
    have hv1_ne : v1.1 ≠ z1 v1 := mem_pair_ne (hA.1 _ hp1).1
    have : v1.1 ∈ ({v2.1, z1 v1} : B) := by rw [← hset]; simp
    simpa [hv1_ne] using this
  let Z0 : B := W0.attach.image z0
  let Z1 : B := W1.attach.image z1
  have hZ0_card : Z0.card = W0.card := by rw [card_image_of_injective _ hz0_inj, card_attach]
  have hZ1_card : Z1.card = W1.card := by rw [card_image_of_injective _ hz1_inj, card_attach]
  have hsig_W0 (x : V) (hx : x ∈ W0) : rd M A x = 6 ∧ (used c A x ∩ S0).card = 3 := by
    obtain ⟨hxW, hxS⟩ := mem_filter.mp hx
    exact ⟨(hW_props x hxW).1, by rw [hxS, inter_self, hS0_3]⟩
  have hsig_W1 (x : V) (hx : x ∈ W1) : rd M A x = 6 ∧ (used c A x ∩ S0).card = 0 := by
    obtain ⟨hxW, hxS⟩ := mem_filter.mp hx
    have hem : S1 ∩ S0 = ∅ := by ext i; simp [S1]
    exact ⟨(hW_props x hxW).1, by rw [hxS, hem, card_empty]⟩
  have hsig_Z0 (x : V) (hx : x ∈ Z0) : rd M A x = 5 ∧ (used c A x ∩ S0).card = 1 := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    refine ⟨hz0_rd u, ?_⟩
    have heq : used c A (z0 u) ∩ S0 = {i0 u} := by
      rw [hz0_u u]; ext j; simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun h => h h2), fun h => ⟨Or.inl h, h ▸ hi0S u⟩⟩
    rw [heq, card_singleton]
  have hsig_Z1 (x : V) (hx : x ∈ Z1) : rd M A x = 5 ∧ (used c A x ∩ S0).card = 3 := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    refine ⟨hz1_rd v, ?_⟩
    have heq : used c A (z1 v) ∩ S0 = S0 := by
      rw [hz1_u v, hS0_eq]; ext j; simp only [mem_inter, mem_insert]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
    rw [heq, hS0_3]
  have hd_W0W1 : Disjoint W0 W1 := disjoint_left.mpr fun x h1 h2 => by have := (hsig_W0 x h1).2; have := (hsig_W1 x h2).2; omega
  have hd_W0Z0 : Disjoint W0 Z0 := disjoint_left.mpr fun x h1 h2 => by have := (hsig_W0 x h1).1; have := (hsig_Z0 x h2).1; omega
  have hd_W0Z1 : Disjoint W0 Z1 := disjoint_left.mpr fun x h1 h2 => by have := (hsig_W0 x h1).1; have := (hsig_Z1 x h2).1; omega
  have hd_W1Z0 : Disjoint W1 Z0 := disjoint_left.mpr fun x h1 h2 => by have := (hsig_W1 x h1).1; have := (hsig_Z0 x h2).1; omega
  have hd_W1Z1 : Disjoint W1 Z1 := disjoint_left.mpr fun x h1 h2 => by have := (hsig_W1 x h1).1; have := (hsig_Z1 x h2).1; omega
  have hd_Z0Z1 : Disjoint Z0 Z1 := disjoint_left.mpr fun x h1 h2 => by have := (hsig_Z0 x h1).2; have := (hsig_Z1 x h2).2; omega
  let D2 : B := W0 ∪ W1 ∪ Z0 ∪ Z1
  have hD2_card : D2.card = W0.card + W1.card + Z0.card + Z1.card := by
    dsimp [D2]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_W0Z1, hd_W1Z1⟩, hd_Z0Z1⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_W0Z0, hd_W1Z0⟩),
        card_union_of_disjoint hd_W0W1]
  have hD2_ge8 : 8 ≤ D2.card := by omega
  have hD2_td2 : ∀ x ∈ D2, td M x ≤ 2 := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact (hW_props x (mem_filter.mp hx).1).2.2.1
        · exact (hW_props x (mem_filter.mp hx).1).2.2.1
      · obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact hz0_td u
    · obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact hz1_td v
  -- From Core.degreeNine, find v9 with td M v9 ≤ 1:
  obtain ⟨v9, hv9L⟩ := Core.degreeNine hC
  have hv9_td1 : td M v9 ≤ 1 := by
    have hdisj : ((L.filter fun e => v9 ∈ e) : Set B).PairwiseDisjoint (fun e => e.erase v9) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]; intro y hya hyb
      have hxy : y ≠ v9 := (mem_erase.mp hya).1
      have hsub : ({v9, y} : B) ⊆ a ∩ b := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hya).2, (mem_erase.mp hyb).2⟩
      have hc' := (card_le_card hsub).trans (Core.linear hC a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair hxy.symm] at hc'; omega
    have hbi : ((L.filter fun e => v9 ∈ e).biUnion fun e => e.erase v9).card ≤ 11 := by
      have hsub : (L.filter fun e => v9 ∈ e).biUnion (fun e => e.erase v9) ⊆ univ.erase v9 := by
        intro y hy; obtain ⟨e, _, hye⟩ := mem_biUnion.mp hy
        exact mem_erase.mpr ⟨(mem_erase.mp hye).1, mem_univ _⟩
      have hcap := card_le_card hsub
      rw [card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin] at hcap; exact hcap
    have hpart : (L.filter fun e => v9 ∈ e) =
        (L.filter fun e => e.card = 2 ∧ v9 ∈ e) ∪ ((Triples L).filter fun e => v9 ∈ e) := by
      ext e; simp only [Triples, mem_filter, mem_union]
      constructor
      · rintro ⟨heL, hve⟩
        have hge := Core.size hC e heL
        by_cases h2 : e.card = 2
        · exact Or.inl ⟨heL, h2, hve⟩
        · exact Or.inr ⟨⟨heL, by omega⟩, hve⟩
      · rintro (⟨heL, _, hve⟩ | ⟨⟨heL, _⟩, hve⟩) <;> exact ⟨heL, hve⟩
    have hdu : Disjoint (L.filter fun e => e.card = 2 ∧ v9 ∈ e) ((Triples L).filter fun e => v9 ∈ e) := by
      rw [disjoint_left]; intro e h1 h2
      have c1 := (mem_filter.mp h1).2.1; have c2 := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    rw [card_biUnion hdisj, hpart, sum_union hdu] at hbi
    have hp : ∑ e ∈ L.filter (fun e => e.card = 2 ∧ v9 ∈ e), (e.erase v9).card = 9 := by
      calc _ = ∑ _e ∈ L.filter (fun e => e.card = 2 ∧ v9 ∈ e), 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2.2, (mem_filter.mp he).2.1]
        _ = 9 := by rw [sum_const, smul_eq_mul, mul_one, hv9L]
    have ht : ∑ e ∈ (Triples L).filter (fun e => v9 ∈ e), (e.erase v9).card = 2 * td M v9 := by
      calc _ = ∑ _e ∈ (Triples L).filter (fun e => v9 ∈ e), 2 := sum_congr rfl fun e he => by
                have hge := (mem_filter.mp (mem_filter.mp he).1).2
                have hle := Core.maxSize hC e (mem_filter.mp (mem_filter.mp he).1).1
                rw [card_erase_of_mem (mem_filter.mp he).2]; omega
        _ = 2 * td M v9 := by
              rw [sum_const, smul_eq_mul, mul_comm]; unfold td PairDegree
              have htr : Triples M = Triples L := Core.triples hC; rw [htr]
    omega
  -- Helper: any 9-vertex set D9 with v9 ∈ D9 and ∀ x ∈ D9, td M x ≤ 2 kills the core via five_color_of_three_high_td!
  have hkill_of_D9 (D9 : B) (hD9_ge9 : 9 ≤ D9.card) (hv9_D9 : v9 ∈ D9) (hD9_td2 : ∀ x ∈ D9, td M x ≤ 2) : False := by
    let R := (univ : B) \ D9
    have hR_le3 : R.card ≤ 3 := by
      dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    have hHigh_le3 : (univ.filter fun v : V => 3 ≤ td M v).card ≤ 3 := by
      refine (card_le_card ?_).trans hR_le3
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => by have := hD9_td2 v h; have := (mem_filter.mp hv).2; omega⟩
    have h3T : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
      have hge := (mem_filter.mp ha).2; have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1); omega
    have hlinT : Linear (Triples M) := fun a ha b hb =>
      Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)
    have hT_le10 : (Triples M).card ≤ 10 := by
      have hsum_all : ∑ v : V, td M v = 3 * (Triples M).card := by
        have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
          simp only [td, PairDegree, card_filter]; rw [Finset.sum_comm]
        rw [h1]
        calc _ = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
                  have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
                  rw [this, h3T a ha]
          _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsplit := sum_sdiff (subset_univ D9) (f := td M)
      have hsumD9 : ∑ x ∈ D9, td M x ≤ 2 * D9.card - 1 := by
        have hadd := add_sum_erase D9 (td M) hv9_D9
        have hrest : ∑ x ∈ D9.erase v9, td M x ≤ 2 * (D9.erase v9).card := by
          calc _ ≤ ∑ _x ∈ D9.erase v9, 2 := sum_le_sum fun x hx => hD9_td2 x (mem_of_mem_erase hx)
            _ = 2 * (D9.erase v9).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have her_card : (D9.erase v9).card = D9.card - 1 := card_erase_of_mem hv9_D9
        omega
      have hsumR : ∑ v ∈ R, td M v ≤ 5 * R.card := by
        calc _ ≤ ∑ _v ∈ R, 5 := sum_le_sum fun v _ => by have := d_bound hC v; omega
          _ = 5 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hR_eq : R.card + D9.card = 12 := by
        dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have := card_le_univ D9; rw [Fintype.card_fin] at this; omega
      change ∑ v ∈ R, td M v + ∑ v ∈ D9, td M v = ∑ v : V, td M v at hsplit
      omega
    exact Core.noFive hC (E19FiveColorThreeHigh.five_color_of_three_high_td h3T hlinT ⟨v9, hv9_td1⟩ hT_le10 hHigh_le3)
  -- Case 1: v9 ∉ D2!
  by_cases hv9_D2 : v9 ∈ D2
  swap
  · exact hkill_of_D9 (insert v9 D2) (by rw [card_insert_of_notMem hv9_D2]; omega) (mem_insert_self _ _) (fun x hx => by
      rcases mem_insert.mp hx with rfl | hxD; omega; exact hD2_td2 x hxD)
  -- Helper: if v9 ∈ W0 (or W1), ac A v9 = 2 yields an extra mate q ∉ D2 with td M q ≤ 2!
  -- Helper: if v9 ∈ Z0 (or Z1), swapping v9 into W gives an absorbed edge ({v9, q}, j) with q ∉ D2, td M q ≤ 2!
  -- Case 2: v9 ∈ W0!
  rcases mem_union.mp hv9_D2 with hv9_123 | hv9_Z1
  · rcases mem_union.mp hv9_123 with hv9_12 | hv9_Z0
    · rcases mem_union.mp hv9_12 with hv9_W0 | hv9_W1
      · -- v9 ∈ W0: ac A v9 = 2, so there is p ∈ ai A v9 distinct from ({v9, z0 ⟨v9, _⟩}, i0 ⟨v9, _⟩)!
        have hacv9 : (ai A v9).card = 2 := by
          change ac A v9 = 2; have := (hW_props v9 (mem_filter.mp hv9_W0).1); have := residual_split hA v9; have := htd_pos v9; omega
        let u0 : ↑W0 := ⟨v9, hv9_W0⟩
        let p0 : Entry := (({v9, z0 u0} : B), i0 u0)
        have hp0_ai : p0 ∈ ai A v9 := mem_filter.mpr ⟨hz0A u0, by simp [p0]⟩
        have hpos : 0 < ((ai A v9).erase p0).card := by rw [card_erase_of_mem hp0_ai, hacv9]; decide
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        have hp_ne : p ≠ p0 := (mem_erase.mp hp).1
        obtain ⟨hpA, hv9p⟩ := mem_filter.mp (mem_of_mem_erase hp)
        obtain ⟨a, b, hab, hp1⟩ := card_eq_two.mp (pair2 (hA.1 p hpA).1)
        have hex : ∃ q : V, p.1 = {v9, q} ∧ v9 ≠ q := by
          rw [hp1] at hv9p
          rcases mem_insert.mp hv9p with rfl | hb
          · exact ⟨b, hp1, hab⟩
          · obtain rfl := mem_singleton.mp hb; exact ⟨a, by rw [hp1, pair_comm], hab.symm⟩
        obtain ⟨q, hpq, _⟩ := hex
        have hp_pair : (({v9, q} : B), p.2) ∈ A := by rcases p with ⟨e, j⟩; dsimp at hpq ⊢; rwa [← hpq]
        obtain ⟨hjS0, hrq5, htdq2, huq⟩ := mate_of_edge hS0_3 (mem_filter.mp hv9_W0).1 (mem_filter.mp hv9_W0).2 hp_pair
        have hq_not_D2 : q ∉ D2 := fun hqD => by
          have hq_sig : (used c A q ∩ S0).card = 1 := by
            have heq : used c A q ∩ S0 = {p.2} := by
              rw [huq]; ext j; simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun h => h h2), fun h => ⟨Or.inl h, h ▸ hjS0⟩⟩
            rw [heq, card_singleton]
          rcases mem_union.mp hqD with h1 | hZ1
          · rcases mem_union.mp h1 with h2 | hZ0
            · rcases mem_union.mp h2 with hW0 | hW1
              · have := (hsig_W0 q hW0).1; omega
              · have := (hsig_W1 q hW1).1; omega
            · obtain ⟨u, _, hqu⟩ := mem_image.mp hZ0
              have hi_eq : p.2 = i0 u := by
                have hmem : i0 u ∈ used c A q := by rw [← hqu, hz0_u u]; simp
                rw [huq] at hmem
                exact (mem_insert.mp hmem).resolve_right (fun h => (mem_sdiff.mp h).2 (hi0S u)) |>.symm
              have hp2 : (({u.1, q} : B), p.2) ∈ A := by rw [← hqu, hi_eq]; exact hz0A u
              have hpeq : (({v9, q} : B), p.2) = (({u.1, q} : B), p.2) := by
                by_contra hne
                exact disjoint_left.mp ((hA.2 _ hp_pair _ hp2 hne).2 rfl) (show q ∈ ({v9, q} : B) by simp) (by simp)
              have hset : ({v9, q} : B) = {u.1, q} := congrArg Prod.fst hpeq
              have hv9_ne_q : v9 ≠ q := mem_pair_ne (hA.1 _ hp_pair).1
              have hv9_eq_u : v9 = u.1 := by
                have : v9 ∈ ({u.1, q} : B) := by rw [← hset]; simp
                simpa [hv9_ne_q] using this
              have hu_eq : u = u0 := Subtype.ext hv9_eq_u.symm
              apply hp_ne; rcases p with ⟨e, j⟩; dsimp at hpq hi_eq ⊢
              exact Prod.ext (hpq.trans (by rw [← hqu, hu_eq])) (hi_eq.trans (congrArg i0 hu_eq))
          · have := (hsig_Z1 q hZ1).2; omega
        exact hkill_of_D9 (insert q D2) (by rw [card_insert_of_notMem hq_not_D2]; have := hD2_ge8; omega)
          (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_left _ hv9_W0))))
          (fun x hx => by rcases mem_insert.mp hx with rfl | hxD; exact htdq2; exact hD2_td2 x hxD)
      · -- v9 ∈ W1: symmetric!
        have hacv9 : (ai A v9).card = 2 := by
          change ac A v9 = 2; have := (hW_props v9 (mem_filter.mp hv9_W1).1); have := residual_split hA v9; have := htd_pos v9; omega
        let v0 : ↑W1 := ⟨v9, hv9_W1⟩
        let p0 : Entry := (({v9, z1 v0} : B), i1 v0)
        have hp0_ai : p0 ∈ ai A v9 := mem_filter.mpr ⟨hz1A v0, by simp [p0]⟩
        have hpos : 0 < ((ai A v9).erase p0).card := by rw [card_erase_of_mem hp0_ai, hacv9]; decide
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        have hp_ne : p ≠ p0 := (mem_erase.mp hp).1
        obtain ⟨hpA, hv9p⟩ := mem_filter.mp (mem_of_mem_erase hp)
        obtain ⟨a, b, hab, hp1⟩ := card_eq_two.mp (pair2 (hA.1 p hpA).1)
        have hex : ∃ q : V, p.1 = {v9, q} ∧ v9 ≠ q := by
          rw [hp1] at hv9p
          rcases mem_insert.mp hv9p with rfl | hb
          · exact ⟨b, hp1, hab⟩
          · obtain rfl := mem_singleton.mp hb; exact ⟨a, by rw [hp1, pair_comm], hab.symm⟩
        obtain ⟨q, hpq, _⟩ := hex
        have hp_pair : (({v9, q} : B), p.2) ∈ A := by rcases p with ⟨e, j⟩; dsimp at hpq ⊢; rwa [← hpq]
        obtain ⟨hjS1, hrq5, htdq2, huq⟩ := mate_of_edge hS1_3 (mem_filter.mp hv9_W1).1 (mem_filter.mp hv9_W1).2 hp_pair
        have hq_not_D2 : q ∉ D2 := fun hqD => by
          have hq_sig : (used c A q ∩ S0).card = 3 := by
            have heq : used c A q ∩ S0 = S0 := by
              rw [huq, hS0_eq]; ext j; simp only [mem_inter, mem_insert]
              exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
            rw [heq, hS0_3]
          rcases mem_union.mp hqD with h1 | hZ1
          · rcases mem_union.mp h1 with h2 | hZ0
            · rcases mem_union.mp h2 with hW0 | hW1
              · have := (hsig_W0 q hW0).1; omega
              · have := (hsig_W1 q hW1).1; omega
            · have := (hsig_Z0 q hZ0).2; omega
          · obtain ⟨v, _, hqv⟩ := mem_image.mp hZ1
            have hi_eq : p.2 = i1 v := by
              have hmem : i1 v ∈ used c A q := by rw [← hqv, hz1_u v]; simp
              rw [huq] at hmem
              exact (mem_insert.mp hmem).resolve_right (fun h => (mem_sdiff.mp h).2 (hi1S v)) |>.symm
            have hp2 : (({v.1, q} : B), p.2) ∈ A := by rw [← hqv, hi_eq]; exact hz1A v
            have hpeq : (({v9, q} : B), p.2) = (({v.1, q} : B), p.2) := by
              by_contra hne
              exact disjoint_left.mp ((hA.2 _ hp_pair _ hp2 hne).2 rfl) (show q ∈ ({v9, q} : B) by simp) (by simp)
            have hset : ({v9, q} : B) = {v.1, q} := congrArg Prod.fst hpeq
            have hv9_ne_q : v9 ≠ q := mem_pair_ne (hA.1 _ hp_pair).1
            have hv9_eq_v : v9 = v.1 := by
              have : v9 ∈ ({v.1, q} : B) := by rw [← hset]; simp
              simpa [hv9_ne_q] using this
            have hv_eq : v = v0 := Subtype.ext hv9_eq_v.symm
            apply hp_ne; rcases p with ⟨e, j⟩; dsimp at hpq hi_eq ⊢
            exact Prod.ext (hpq.trans (by rw [← hqv, hv_eq])) (hi_eq.trans (congrArg i1 hv_eq))
        exact hkill_of_D9 (insert q D2) (by rw [card_insert_of_notMem hq_not_D2]; have := hD2_ge8; omega)
          (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_right _ hv9_W1))))
          (fun x hx => by rcases mem_insert.mp hx with rfl | hxD; exact htdq2; exact hD2_td2 x hxD)
    · -- Case 3: v9 ∈ Z0!
      obtain ⟨u, _, hz0u⟩ := mem_image.mp hv9_Z0
      have huv9_A : (({u.1, v9} : B), i0 u) ∈ A := hz0u ▸ hz0A u
      have hv9_u : used c A v9 = insert (i0 u) (univ \ S0) := hz0u ▸ hz0_u u
      have hv9_rd5 : rd M A v9 = 5 := hz0u ▸ hz0_rd u
      obtain ⟨w, _, _, hwW, _, heuw, _⟩ := hnb_pair u.1 (mem_filter.mp u.2).1
      have hwS1 : used c A w = univ \ S0 := (hcomp_used (mem_filter.mp u.2).1 hwW heuw).trans (by rw [(mem_filter.mp u.2).2])
      have hewu : ({w, u.1} : B) ∈ remaining M A := by simpa [pair_comm] using heuw
      have hnowv9 : ∀ j : I, (({w, v9} : B), j) ∉ A := fun j hj => by
        obtain ⟨_, _, _, hv9_alt⟩ := mate_of_edge hS1_3 hwW hwS1 hj
        have h3 : (used c A v9 ∩ S0).card = 3 := by
          have heq : used c A v9 ∩ S0 = S0 := by
            rw [hv9_alt, hS0_eq]; ext r; simp only [mem_inter, mem_insert]
            exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
          rw [heq, hS0_3]
        have := (hsig_Z0 v9 hv9_Z0).2; omega
      obtain ⟨q, j, hjS1, hpA_pair, hrq_eq5, htdq2, huq_eq⟩ :=
        swap_z_extra_mate hC h8 hc hA hm hS0_3
          (hW_props u.1 (mem_filter.mp u.2).1).1 (hW_props w hwW).1 hv9_rd5 hv9_td1
          (hi0S u) (mem_filter.mp u.2).2 hwS1 hv9_u hewu huv9_A hnowv9
      have hv9q : v9 ≠ q := mem_pair_ne (hA.1 _ hpA_pair).1
      have hq_not_D2 : q ∉ D2 := fun hqD => by
        have hq_sig : (used c A q ∩ S0).card = 3 := by
          have heq : used c A q ∩ S0 = S0 := by
            rw [huq_eq]; ext r; simp only [mem_inter, mem_insert]
            exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
          rw [heq, hS0_3]
        rcases mem_union.mp hqD with h1 | hZ1
        · rcases mem_union.mp h1 with h2 | hZ0
          · rcases mem_union.mp h2 with hW0 | hW1
            · have := (hsig_W0 q hW0).1; omega
            · have := (hsig_W1 q hW1).1; omega
          · have := (hsig_Z0 q hZ0).2; omega
        · obtain ⟨v, _, hqv⟩ := mem_image.mp hZ1
          have hi_eq : j = i1 v := by
            have hmem : i1 v ∈ used c A q := by rw [← hqv, hz1_u v]; simp
            rw [huq_eq] at hmem
            exact (mem_insert.mp hmem).resolve_right (fun h => (mem_sdiff.mp (hi1S v)).2 h) |>.symm
          have hp2 : (({v.1, q} : B), j) ∈ A := by rw [← hqv, hi_eq]; exact hz1A v
          have hpeq : (({v9, q} : B), j) = (({v.1, q} : B), j) := by
            by_contra hne
            exact disjoint_left.mp ((hA.2 _ hpA_pair _ hp2 hne).2 rfl) (show q ∈ ({v9, q} : B) by simp) (by simp)
          have hset : ({v9, q} : B) = {v.1, q} := congrArg Prod.fst hpeq
          have hv9_eq_v : v9 = v.1 := by
            have : v9 ∈ ({v.1, q} : B) := by rw [← hset]; simp
            simpa [hv9q] using this
          exact disjoint_left.mp hd_W1Z0 (hv9_eq_v ▸ v.2) hv9_Z0
      exact hkill_of_D9 (insert q D2) (by rw [card_insert_of_notMem hq_not_D2]; have := hD2_ge8; omega)
        (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hv9_Z0)))
        (fun x hx => by rcases mem_insert.mp hx with rfl | hxD; exact htdq2; exact hD2_td2 x hxD)
  · -- Case 4: v9 ∈ Z1! Symmetric to Case 3!
    obtain ⟨v, _, hz1v⟩ := mem_image.mp hv9_Z1
    have hvv9_A : (({v.1, v9} : B), i1 v) ∈ A := hz1v ▸ hz1A v
    have hv9_u : used c A v9 = insert (i1 v) (univ \ S1) := hz1v ▸ hz1_u v
    have hv9_rd5 : rd M A v9 = 5 := hz1v ▸ hz1_rd v
    obtain ⟨w, _, _, hwW, _, hevw, _⟩ := hnb_pair v.1 (mem_filter.mp v.2).1
    have hwS0 : used c A w = univ \ S1 := (hcomp_used (mem_filter.mp v.2).1 hwW hevw).trans (by rw [(mem_filter.mp v.2).2])
    have hewv : ({w, v.1} : B) ∈ remaining M A := by simpa [pair_comm] using hevw
    have hnowv9 : ∀ j : I, (({w, v9} : B), j) ∉ A := fun j hj => by
      obtain ⟨hjS0, _, _, hv9_alt⟩ := mate_of_edge hS0_3 hwW (hwS0.trans hS0_eq) hj
      have h1 : (used c A v9 ∩ S0).card = 1 := by
        have heq : used c A v9 ∩ S0 = {j} := by
          rw [hv9_alt]; ext r; simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun h => h h2), fun h => ⟨Or.inl h, h ▸ hjS0⟩⟩
        rw [heq, card_singleton]
      have := (hsig_Z1 v9 hv9_Z1).2; omega
    obtain ⟨q, j, hjS0', hpA_pair, hrq_eq5, htdq2, huq_eq⟩ :=
      swap_z_extra_mate hC h8 hc hA hm hS1_3
        (hW_props v.1 (mem_filter.mp v.2).1).1 (hW_props w hwW).1 hv9_rd5 hv9_td1
        (hi1S v) (mem_filter.mp v.2).2 hwS0 hv9_u hewv hvv9_A hnowv9
    have hjS0 : j ∈ S0 := hS0_eq ▸ hjS0'
    have hv9q : v9 ≠ q := mem_pair_ne (hA.1 _ hpA_pair).1
    have hq_not_D2 : q ∉ D2 := fun hqD => by
      have hq_sig : (used c A q ∩ S0).card = 1 := by
        have heq : used c A q ∩ S0 = {j} := by
          rw [huq_eq]; ext r; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun h => (mem_sdiff.mp h).2 h2), fun h => ⟨Or.inl h, h ▸ hjS0⟩⟩
        rw [heq, card_singleton]
      rcases mem_union.mp hqD with h1 | hZ1
      · rcases mem_union.mp h1 with h2 | hZ0
        · rcases mem_union.mp h2 with hW0 | hW1
          · have := (hsig_W0 q hW0).1; omega
          · have := (hsig_W1 q hW1).1; omega
        · obtain ⟨u, _, hqu⟩ := mem_image.mp hZ0
          have hi_eq : j = i0 u := by
            have hmem : i0 u ∈ used c A q := by rw [← hqu, hz0_u u]; simp
            rw [huq_eq] at hmem
            exact (mem_insert.mp hmem).resolve_right (fun h => (mem_sdiff.mp h).2 (hi0S u)) |>.symm
          have hp2 : (({u.1, q} : B), j) ∈ A := by rw [← hqu, hi_eq]; exact hz0A u
          have hpeq : (({v9, q} : B), j) = (({u.1, q} : B), j) := by
            by_contra hne
            exact disjoint_left.mp ((hA.2 _ hpA_pair _ hp2 hne).2 rfl) (show q ∈ ({v9, q} : B) by simp) (by simp)
          have hset : ({v9, q} : B) = {u.1, q} := congrArg Prod.fst hpeq
          have hv9_eq_u : v9 = u.1 := by
            have : v9 ∈ ({u.1, q} : B) := by rw [← hset]; simp
            simpa [hv9q] using this
          exact disjoint_left.mp hd_W0Z1 (hv9_eq_u ▸ u.2) hv9_Z1
      · have := (hsig_Z1 q hZ1).2; omega
    exact hkill_of_D9 (insert q D2) (by rw [card_insert_of_notMem hq_not_D2]; have := hD2_ge8; omega)
      (mem_insert_of_mem (mem_union_right _ hv9_Z1))
      (fun x hx => by rcases mem_insert.mp hx with rfl | hxD; exact htdq2; exact hD2_td2 x hxD)

theorem certificate_of_paired_six {L M : S} (hC : Core L M)
    (h8 : ∀ v, pd M v ≤ 8) (hp6 : PairedSix M) : MatchCertificate M := by
  obtain ⟨c, hc, hpaired⟩ := hp6
  obtain ⟨A, hA, hm, _⟩ := best c
  have hrd6 := degree_six_of_paired_six hC h8 hc hpaired hA hm
  have hfor := forest_of_paired_six hC h8 hc hA hm hrd6
  refine ⟨6, by decide, c, classes A, hc, Seed.mk ?_ ?_ ?_⟩
  · refine Compatible.mk ?_ ?_ ?_ ?_
    · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
    · intro i e he f hf hne
      exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hne (congrArg Prod.fst h))).2 rfl
    · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
    · intro i j hij
      rw [disjoint_left]; intro e hi hj
      exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hij (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 6
    rw [absorbed_eq]
    exact hrd6 x
  · intro W hW hWne
    change W ⊆ Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 6 at hW
    change ∃ x ∈ W, ((HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 6).filter
      fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
    rw [absorbed_eq] at hW ⊢
    exact hfor W hW hWne

end E19SixPairedAbsorption

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro L M hC h8 _ hp6
  exact E19SixPairedAbsorption.certificate_of_paired_six hC h8 hp6
