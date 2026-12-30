import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-!
Each row with at least two entries covers the pairs of columns in that row.
These rows partition the fifteen column pairs. Enumerate the partitions by
selecting a row through the first remaining pair. The column sizes determine
the number of singleton rows. The kernel checks a coloring for each result.
-/

namespace E19SixColumnCertificate

open Finset

private def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private theorem encode_bit_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert i A hi ih =>
    rw [show encode (insert i A) = 2 ^ i.val ||| encode A from fold_insert hi,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem encode_bit {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [encode_bit_nat]
  exact ⟨fun ⟨j, hj, h⟩ => (Fin.ext h : j = i) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

private theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode A &&& encode B = encode (A ∩ B) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, encode_bit_nat, encode_bit_nat, encode_bit_nat]
  constructor
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩
    exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩

private theorem zero_inter_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) = 0 ↔ Disjoint A B := by
  rw [encode_inter, disjoint_left]
  constructor
  · intro h i hi hj
    have ht := (encode_bit (A ∩ B) i).mpr (mem_inter.mpr ⟨hi, hj⟩)
    simp [h] at ht
  · intro h
    have he : A ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      h (mem_inter.mp hi).1 (mem_inter.mp hi).2
    simp [he, encode]

private abbrev Col := Fin 6
private abbrev Pt := Fin 12
private abbrev Edge := Col × Col

private def indices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i < j).map (i, ·)

private theorem mem_indices {n : ℕ} {i j : Fin n} :
    (i, j) ∈ indices n ↔ i < j := by
  simp [indices, List.mem_flatMap, List.mem_map]

private def edges : List Edge := indices 6

private def covers (r : ℕ) (e : Edge) : Bool :=
  r.testBit e.1.val && r.testBit e.2.val

private def big (r : ℕ) : Bool := 2 ≤ r.bitIndices.length
private def candidates : List ℕ := (List.range 64).filter big

private def partitions : ℕ → List Edge → List (List ℕ)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n + 1, e :: es => candidates.flatMap fun r =>
      if covers r e && edges.all (fun f => !covers r f || (e :: es).contains f) then
        (partitions n (es.filter fun f => !covers r f)).map (r :: ·)
      else []

private theorem candidates_have_edge :
    candidates.all (fun r => edges.any (covers r)) = true := by decide +kernel

private theorem partitions_complete (n : ℕ) (es : List Edge) (L : List ℕ)
    (hlen : L.length ≤ n)
    (hsub : es ⊆ edges)
    (hrows : ∀ r ∈ L, r ∈ candidates ∧ ∀ e ∈ edges, covers r e = true → e ∈ es)
    (hc : ∀ e ∈ es, ∃ r ∈ L, covers r e = true)
    (hu : ∀ e ∈ edges, ∀ r ∈ L, ∀ s ∈ L, covers r e = true → covers s e = true → r = s)
    (hd : L.Nodup) :
    ∃ K ∈ partitions n es, L.Perm K := by
  induction n generalizing es L with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    cases es with
    | nil => exact ⟨[], by simp [partitions], .nil⟩
    | cons e es => obtain ⟨r, hr, _⟩ := hc e (by simp); simp at hr
  | succ n ih =>
    cases es with
    | nil =>
      have he : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by
        obtain ⟨e, he, hcov⟩ := List.any_eq_true.mp
          (List.all_eq_true.mp candidates_have_edge r (hrows r hr).1)
        simpa using (hrows r hr).2 e he hcov
      subst L
      exact ⟨[], by simp [partitions], .nil⟩
    | cons e es =>
      obtain ⟨r, hr, hre⟩ := hc e (by simp)
      let M := L.erase r
      have hp : L.Perm (r :: M) := List.perm_cons_erase hr
      have hd' := hp.nodup_iff.mp hd
      have hnot : r ∉ M := (List.nodup_cons.mp hd').1
      have hs : M ⊆ L := fun x hx => hp.mem_iff.mpr (by simp [hx])
      have hcase : (covers r e && edges.all (fun f => !covers r f || (e :: es).contains f)) = true := by
        rw [Bool.and_eq_true]
        refine ⟨hre, List.all_eq_true.mpr ?_⟩
        intro f hf
        rw [Bool.or_eq_true]
        cases hrf : covers r f
        · exact Or.inl rfl
        · exact Or.inr (List.contains_iff_mem.mpr ((hrows r hr).2 f hf hrf))
      have hrem : ∀ s ∈ M, ∀ f ∈ edges, covers s f = true → covers r f = false := by
        intro s hs' f hf hsf
        cases hrf : covers r f
        · rfl
        · exact (hnot ((hu f hf r hr s (hs hs') hrf hsf).symm ▸ hs')).elim
      have hslen := hp.length_eq
      simp only [List.length_cons] at hslen
      obtain ⟨K, hK, hpK⟩ := ih (es.filter fun f => !covers r f) M (by omega)
        (fun _ hf => hsub (List.mem_cons_of_mem _ (List.mem_filter.mp hf).1))
        (by
          intro s hs'
          refine ⟨(hrows s (hs hs')).1, fun f hf hsf => List.mem_filter.mpr ⟨?_, by simp [hrem s hs' f hf hsf]⟩⟩
          rcases List.mem_cons.mp ((hrows s (hs hs')).2 f hf hsf) with rfl | h
          · have hh := hrem s hs' f hf hsf
            rw [hre] at hh
            contradiction
          · exact h)
        (by
          intro f hf
          obtain ⟨s, hs', hsf⟩ := hc f (List.mem_cons_of_mem _ (List.mem_filter.mp hf).1)
          refine ⟨s, ?_, hsf⟩
          rcases List.mem_cons.mp (hp.mem_iff.mp hs') with rfl | h
          · simp [hsf] at hf
          · exact h)
        (fun f hf a ha b hb => hu f hf a (hs ha) b (hs hb))
        (List.nodup_cons.mp hd').2
      refine ⟨r :: K, ?_, hp.trans (hpK.cons r)⟩
      rw [partitions]
      refine List.mem_flatMap.mpr ⟨r, (hrows r hr).1, ?_⟩
      rw [if_pos hcase]
      exact List.mem_map_of_mem hK

private def rowKey (r : ℕ) : ℕ := 2 * r + if big r then 128 else 0

private def rowLE (a b : ℕ) : Bool :=
  rowKey b < rowKey a || (rowKey b == rowKey a && b ≤ a)

private def sortRows (L : List ℕ) : List ℕ := L.insertionSort (fun a b => rowLE a b = true)

private theorem key_inj_small {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (h : rowKey a = rowKey b) : a = b := by
  unfold rowKey at h
  split at h <;> split at h <;> omega

private theorem rowLE_spec (a b : ℕ) :
    rowLE a b = true ↔ rowKey b < rowKey a ∨ rowKey b = rowKey a ∧ b ≤ a := by
  simp [rowLE]

private theorem sorted_sortRows (L : List ℕ) : (sortRows L).Pairwise (fun a b => rowLE a b) := by
  let _ : IsTrans ℕ (fun a b => rowLE a b = true) := ⟨by
    intro a b c hab hbc
    rw [rowLE_spec] at *
    omega⟩
  let _ : Std.Total (fun a b => rowLE a b = true) := ⟨by
    intro a b
    simp only [rowLE_spec]
    omega⟩
  exact List.pairwise_insertionSort _ _

private theorem sortRows_eq {L K : List ℕ} (h : L.Perm K)
    (hL : L.Pairwise (fun a b => rowLE a b)) : L = sortRows K := by
  apply (h.trans (List.perm_insertionSort (fun a b => rowLE a b = true) K).symm).eq_of_pairwise _ hL (sorted_sortRows K)
  intro a b _ _ hab hba
  rw [rowLE_spec] at hab hba
  omega

private def finishRows (L : List ℕ) (sizes : List ℕ) : List ℕ :=
  sortRows (L ++ (List.finRange 6).flatMap fun i =>
    List.replicate (sizes[i.val]?.getD 0 - L.countP (fun r => r.testBit i.val)) (2 ^ i.val))

private def profiles : List (List ℕ) :=
  [[4,3,3,3,3,3], [5,3,3,3,3,3], [4,4,3,3,3,3], [5,4,3,3,3,3],
   [5,5,3,3,3,3], [4,4,4,3,3,3], [5,4,4,3,3,3], [5,5,4,3,3,3],
   [4,4,4,4,3,3], [5,4,4,4,3,3], [4,4,4,4,4,3], [4,4,4,4,4,4]]

private def fits (L sizes : List ℕ) : Bool :=
  (List.finRange 6).all fun i =>
    L.countP (fun r => r.testBit i.val) ≤ sizes[i.val]?.getD 0

private def matrices : List (List ℕ) :=
  (partitions 12 edges).flatMap fun L =>
    (profiles.filter (fits L)).filterMap fun sizes =>
      let R := finishRows L sizes
      if R.length = 12 then some R else none

private def colMask (R : List ℕ) (i : Col) : ℕ :=
  encode (univ.filter fun v : Pt => (R[v.val]?.getD 0).testBit i.val)

private def blocks (R : List ℕ) : List ℕ :=
  (List.finRange 6).map (colMask R) ++
    ((indices 12).filter fun (i, j) => (R[i.val]?.getD 0 &&& R[j.val]?.getD 0) == 0).map
      fun (i, j) => encode ({i, j} : Finset Pt)

private abbrev Painted := ℕ × Fin 12

private def painted (R : List ℕ) (w : ℕ) : List Painted :=
  ((blocks R).zipIdx).map fun (A, k) => (A, Fin.ofNat 12 (w >>> (4 * k) &&& 15))

private def compatible (A B : Painted) : Bool :=
  A.1 &&& B.1 == 0 || A.2 != B.2

private def checkPaint : List Painted → Bool
  | [] => true
  | A :: rest => rest.all (compatible A) && checkPaint rest

private theorem checkPaint_sound {L : List Painted} (h : checkPaint L = true) :
    L.Pairwise (fun A B => compatible A B) := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [checkPaint, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

private def column (R : Pt → Finset Col) (i : Col) : Finset Pt :=
  univ.filter fun v => i ∈ R v

private def complete (R : Pt → Finset Col) : Finset (Finset Pt) :=
  (univ.image (column R)) ∪
    ((univ : Finset Pt).powersetCard 2).filter fun p =>
      ∀ v ∈ p, ∀ w ∈ p, v ≠ w → Disjoint (R v) (R w)

private def rows (R : Pt → Finset Col) : List ℕ := List.ofFn fun v => encode (R v)

private theorem row_at (R : Pt → Finset Col) (v : Pt) :
    (rows R)[v.val]?.getD 0 = encode (R v) := by
  have h : v.val < (rows R).length := by rw [rows, List.length_ofFn]; exact v.isLt
  rw [List.getElem?_eq_getElem h]
  simp only [Option.getD_some, rows, List.getElem_ofFn]

private theorem candidate_facts :
    ∀ A : Finset Col, encode A < 64 ∧ big (encode A) = decide (2 ≤ A.card) ∧
      encode A = ∑ i ∈ A, 2 ^ i.val := by decide +kernel

private theorem small_row {A : Finset Col} (hA : A.Nonempty) (hb : big (encode A) = false) :
    ∃ i : Col, encode A = 2 ^ i.val := by
  rw [(candidate_facts A).2.1, decide_eq_false_iff_not] at hb
  have hh := card_pos.mpr hA
  obtain ⟨i, rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
  exact ⟨i, by simp [encode]⟩

private theorem covers_encode (A : Finset Col) (e : Edge) :
    covers (encode A) e = true ↔ e.1 ∈ A ∧ e.2 ∈ A := by
  simp only [covers, Bool.and_eq_true, encode_bit]

private theorem pair_unique {R : Pt → Finset Col}
    (hlinear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1)
    {i j : Col} (hij : i ≠ j) {v w : Pt}
    (hv : i ∈ R v ∧ j ∈ R v) (hw : i ∈ R w ∧ j ∈ R w) : v = w := by
  by_contra hne
  have h := hlinear v w hne
  have hsub : ({i,j} : Finset Col) ⊆ R v ∩ R w := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_inter.mpr ⟨hv.1, hw.1⟩
    · obtain rfl := mem_singleton.mp hk
      exact mem_inter.mpr ⟨hv.2, hw.2⟩
  have ht := card_le_card hsub
  rw [card_pair hij] at ht
  omega

private theorem count_col (R : Pt → Finset Col) (i : Col) :
    (rows R).countP (fun r => r.testBit i.val) = (column R i).card := by
  rw [rows, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  let p : Pt → Bool := fun v => (encode (R v)).testBit i.val
  change ((List.finRange 12).filter p).length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter p), List.toFinset_filter,
    List.toFinset_finRange]
  congr 1
  ext v
  simp [p, column, encode_bit]

private def singletons (K sizes : List ℕ) : List ℕ :=
  (List.finRange 6).flatMap fun i =>
    List.replicate (sizes[i.val]?.getD 0 - K.countP (fun r => r.testBit i.val)) (2 ^ i.val)

private theorem count_singletons (K sizes : List ℕ) (i : Col) :
    (singletons K sizes).count (2 ^ i.val) =
      sizes[i.val]?.getD 0 - K.countP (fun r => r.testBit i.val) := by
  have hl : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [singletons, hl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.count_append, List.count_replicate,
    List.count_nil]
  fin_cases i <;> simp

private theorem mem_singletons {K sizes : List ℕ} {r : ℕ} (h : r ∈ singletons K sizes) :
    ∃ i : Col, r = 2 ^ i.val := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  exact ⟨i, (List.mem_replicate.mp hi).2⟩

private theorem sizes_at (R : Pt → Finset Col) (i : Col) :
    (List.ofFn fun j => (column R j).card)[i.val]?.getD 0 = (column R i).card := by
  have h : i.val < (List.ofFn fun j => (column R j).card).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getElem?_eq_getElem h]
  simp only [Option.getD_some, List.getElem_ofFn]

private theorem reconstruct (R : Pt → Finset Col) (K : List ℕ)
    (hcovered : ∀ v, (R v).Nonempty)
    (hp : ((rows R).filter big).Perm K) :
    (rows R).Perm (K ++ singletons K (List.ofFn fun i => (column R i).card)) := by
  let S := (rows R).filter fun r => !big r
  have hs : ∀ r ∈ S, ∃ i : Col, r = 2 ^ i.val := by
    intro r hr
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact small_row (hcovered v) (by simpa using hb)
  apply (List.filter_append_perm big (rows R)).symm.trans
  apply hp.append
  apply List.perm_iff_count.mpr
  intro r
  by_cases hr : ∃ i : Col, r = 2 ^ i.val
  · obtain ⟨i, rfl⟩ := hr
    rw [count_singletons, sizes_at]
    have hsplit := List.countP_eq_countP_filter_add (rows R) (fun r => r.testBit i.val) big
    rw [count_col R i, hp.countP_eq] at hsplit
    change _ = _ + S.countP (fun r => r.testBit i.val) at hsplit
    have heq : S.countP (fun r => r.testBit i.val) = S.count (2 ^ i.val) := by
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro t ht
      obtain ⟨j, rfl⟩ := hs t ht
      simp only [Nat.testBit_two_pow, decide_eq_true_eq, beq_iff_eq]
      fin_cases i <;> fin_cases j <;> decide
    change S.count (2 ^ i.val) = _
    omega
  · rw [List.count_eq_zero_of_not_mem (fun h => hr (hs r h)),
      List.count_eq_zero_of_not_mem (fun h => hr (mem_singletons h))]

private theorem rows_mem_matrices (R : Pt → Finset Col)
    (hcovered : ∀ v, (R v).Nonempty)
    (hlinear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1)
    (hmeet : ∀ i j : Col, i ≠ j → ∃ v, i ∈ R v ∧ j ∈ R v)
    (horder : Antitone fun v => rowKey (encode (R v)))
    (hprofile : (List.ofFn fun i => (column R i).card) ∈ profiles) :
    rows R ∈ matrices := by
  let L := (rows R).filter big
  have hL : ∀ r ∈ L, ∃ v, encode (R v) = r := fun r hr =>
    List.mem_ofFn.mp (List.mem_filter.mp hr).1
  have hu : ∀ e ∈ edges, ∀ r ∈ L, ∀ s ∈ L, covers r e = true → covers s e = true → r = s := by
    rintro ⟨i,j⟩ he r hr s hs hr' hs'
    obtain ⟨v, rfl⟩ := hL r hr
    obtain ⟨w, rfl⟩ := hL s hs
    exact congrArg (fun x => encode (R x)) (pair_unique hlinear (ne_of_lt (mem_indices.mp he))
      ((covers_encode _ _).mp hr') ((covers_encode _ _).mp hs'))
  have hd : L.Nodup := by
    change List.Pairwise (· ≠ ·) ((rows R).filter big)
    rw [List.pairwise_filter, List.pairwise_iff_getElem]
    intro a b ha hb hab hba hbb he
    simp only [rows, List.getElem_ofFn] at hba hbb he
    have hn : (⟨a, by simpa [rows] using ha⟩ : Pt) ≠ ⟨b, by simpa [rows] using hb⟩ :=
      fun h => (Nat.ne_of_lt hab) (congrArg Fin.val h)
    have hcard : 2 ≤ (R ⟨a, by simpa only [rows, List.length_ofFn] using ha⟩).card := by
      rw [(candidate_facts _).2.1, decide_eq_true_eq] at hba
      exact hba
    obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (by omega : 1 < (R ⟨a, _⟩).card)
    have hbi := (encode_bit _ i).mp (he ▸ (encode_bit _ i).mpr hi)
    have hbj := (encode_bit _ j).mp (he ▸ (encode_bit _ j).mpr hj)
    exact hn (pair_unique hlinear hij ⟨hi, hj⟩ ⟨hbi, hbj⟩)
  obtain ⟨K, hK, hp⟩ := partitions_complete 12 edges L
    ((List.length_filter_le _ _).trans (by simp [rows])) (fun _ h => h)
    (by
      intro r hr
      obtain ⟨v, rfl⟩ := hL r hr
      exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (candidate_facts _).1,
        (List.mem_filter.mp hr).2⟩, fun _ h _ => h⟩)
    (by
      rintro ⟨i,j⟩ he
      have hij := ne_of_lt (mem_indices.mp he)
      obtain ⟨v, hi, hj⟩ := hmeet i j hij
      refine ⟨encode (R v), List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨v, rfl⟩, ?_⟩,
        (covers_encode _ _).mpr ⟨hi, hj⟩⟩
      rw [(candidate_facts _).2.1]
      exact decide_eq_true (one_lt_card_iff.mpr ⟨i,j,hi,hj,hij⟩))
    hu hd
  let S := List.ofFn fun i => (column R i).card
  have hfinish : rows R = finishRows K S := by
    apply sortRows_eq (reconstruct R K hcovered hp)
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [rows, List.getElem_ofFn]
    have hle := horder (show (⟨a, by simpa [rows] using ha⟩ : Pt) ≤ ⟨b, by simpa [rows] using hb⟩ from hab.le)
    apply (rowLE_spec _ _).mpr
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (key_inj_small (candidate_facts _).1 (candidate_facts _).1 h).le⟩
  have hf : fits K S = true := List.all_eq_true.mpr (by
    intro i _
    rw [decide_eq_true_eq, sizes_at, ← count_col, ← hp.countP_eq]
    exact List.filter_sublist.countP_le)
  apply List.mem_flatMap.mpr
  refine ⟨K, hK, List.mem_filterMap.mpr ⟨S, List.mem_filter.mpr ⟨hprofile, hf⟩, ?_⟩⟩
  rw [← hfinish]
  simp [rows]

private def profileOK (S : List ℕ) : Prop :=
  S.Pairwise (· ≥ ·) ∧ S.countP (· == 5) ≤ 2 ∧
    (S.map fun d => d.choose 2 - 1).sum ≤ 30 ∧ S.any (fun d => 4 ≤ d) = true

private instance (S : List ℕ) : Decidable (profileOK S) := by unfold profileOK; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_profiles :
    ∀ a b c d e f : Fin 3,
      let S : List ℕ := [3+a.val, 3+b.val, 3+c.val, 3+d.val, 3+e.val, 3+f.val]
      profileOK S → S ∈ profiles := by decide +kernel

private theorem count_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = (univ.filter fun i => p (f i)).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  rfl

private theorem profile_mem (s : Col → ℕ) (hsize : ∀ i, 3 ≤ s i ∧ s i ≤ 5)
    (horder : Antitone s) (hlarge : ∃ i, 4 ≤ s i)
    (hpent : (univ.filter fun i => s i = 5).card ≤ 2)
    (hex : (∑ i, ((s i).choose 2 - 1)) ≤ 30) : List.ofFn s ∈ profiles := by
  let t (i : Col) : Fin 3 := ⟨s i - 3, by have := (hsize i).2; omega⟩
  have ht (i : Col) : 3 + (t i).val = s i := by
    have := (hsize i).1
    change 3 + (s i - 3) = s i
    omega
  have hp : profileOK (List.ofFn s) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn]
      exact horder hab.le
    · rw [count_ofFn]
      simpa only [beq_iff_eq] using hpent
    · rw [List.map_ofFn, List.sum_ofFn]
      exact hex
    · obtain ⟨i, hi⟩ := hlarge
      exact List.any_eq_true.mpr ⟨s i, List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true hi⟩
  have hh := checked_profiles (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  simp only [ht] at hh
  exact hh hp

open scoped Classical

private theorem block_in_masks (R : Pt → Finset Col) {A : Finset Pt}
    (hA : A ∈ complete R) : encode A ∈ blocks (rows R) := by
  rcases mem_union.mp hA with h | h
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h
    have he : colMask (rows R) i = encode (column R i) := by
      unfold colMask column
      congr 1
      ext v
      simp only [mem_filter, row_at, encode_bit]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, he⟩)
  · obtain ⟨hc, hd⟩ := mem_filter.mp h
    obtain ⟨i, j, hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hc).2
    apply List.mem_append_right
    have aux (a b : Pt) (hab : a < b) (hdis : Disjoint (R a) (R b)) :
        encode ({a,b} : Finset Pt) ∈
          (((indices 12).filter fun (i,j) => (rows R)[i.val]?.getD 0 &&& (rows R)[j.val]?.getD 0 == 0).map
            fun (i,j) => encode ({i,j} : Finset Pt)) := by
      refine List.mem_map.mpr ⟨(a,b), List.mem_filter.mpr ⟨mem_indices.mpr hab, ?_⟩, rfl⟩
      change ((rows R)[a.val]?.getD 0 &&& (rows R)[b.val]?.getD 0 == 0) = true
      rw [row_at, row_at, beq_iff_eq, zero_inter_iff]
      exact hdis
    have hdis := hd i (mem_insert_self _ _) j (mem_insert_of_mem (mem_singleton_self _)) hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact aux i j hij hdis
    · rw [Finset.pair_comm]
      exact aux j i hji hdis.symm

private theorem painted_mem (R : List ℕ) (w A : ℕ) (h : A ∈ blocks R) :
    ∃ c : Fin 12, (A, c) ∈ painted R w := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  have hz := List.mk_mem_zipIdx_iff_getElem?.mpr hk
  exact ⟨_, List.mem_map.mpr ⟨(A,k), hz, rfl⟩⟩

private theorem painted_colorable (R : Pt → Finset Col) (w : ℕ)
    (h : checkPaint (painted (rows R) w) = true) :
    ∃ c : complete R → Fin 12, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let c (A : complete R) := (painted_mem (rows R) w (encode A.val)
    (block_in_masks R A.property)).choose
  have hm (A : complete R) : (encode A.val, c A) ∈ painted (rows R) w :=
    (painted_mem (rows R) w (encode A.val) (block_in_masks R A.property)).choose_spec
  refine ⟨c, ?_⟩
  intro A B hab hmeet
  have henc : encode A.val ≠ encode B.val := by
    intro he
    apply hab
    apply Subtype.ext
    ext i
    rw [← encode_bit, he, encode_bit]
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hm A)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hm B)
  have hne : i ≠ j := by
    intro he
    exact henc (congrArg Prod.fst (hi.symm.trans (he ▸ hj)))
  have hp := List.pairwise_iff_get.mp (checkPaint_sound h)
  have hc : compatible (encode A.val, c A) (encode B.val, c B) = true := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simpa only [hi, hj] using hp i j hlt
    · have hrev : compatible (encode B.val, c B) (encode A.val, c A) = true := by
        simpa only [hi, hj] using hp j i hlt
      simpa [compatible, Nat.and_comm, ne_comm] using hrev
  simp only [compatible, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with hd | hn
  · obtain ⟨v, hv⟩ := hmeet
    exact ((disjoint_left.mp ((zero_inter_iff _ _).mp hd))
      (mem_inter.mp hv).1 (mem_inter.mp hv).2).elim
  · exact hn

private def witnesses0 : List (List ℕ × ℕ) := [
  ([62, 33, 17, 9, 5, 3, 32, 16, 8, 4, 2, 2], 42126936739508954891204904551077865223203107248550416),
  ([49, 44, 34, 26, 20, 9, 6, 5, 3, 32, 16, 8], 7500020194914634987434088493273917569643024),
  ([49, 42, 36, 28, 18, 9, 6, 5, 3, 32, 16, 8], 7325798696424360540996021524753353207460368),
  ([49, 44, 34, 24, 22, 10, 9, 5, 3, 32, 16, 4], 4582745499537968328587289446325497598587408),
  ([49, 42, 36, 24, 22, 12, 9, 5, 3, 32, 16, 2], 10285443325402316509009179287345775003316752),
  ([49, 40, 38, 28, 18, 10, 9, 5, 3, 32, 16, 4], 7283133483807012256629366386230382967403024),
  ([49, 40, 38, 26, 20, 12, 9, 5, 3, 32, 16, 2], 11330799802787849863609178892485866858754576),
  ([49, 46, 24, 20, 18, 9, 5, 3, 32, 8, 4, 2], 18741132060375057949109065357007655687421178384),
]

private def witnesses1 : List (List ℕ × ℕ) := [
  ([50, 44, 33, 25, 20, 10, 6, 5, 3, 32, 16, 8], 7151571326576051656940189564304744634397200),
  ([52, 42, 33, 25, 18, 12, 6, 5, 3, 32, 16, 8], 7326113723440584510885717708616472043205136),
  ([52, 40, 34, 33, 25, 18, 14, 5, 3, 16, 8, 4], 9349417671677033444652105198664844785758736),
  ([50, 40, 36, 33, 25, 20, 14, 5, 3, 16, 8, 2], 10629980769966324474812565589879410130170384),
  ([48, 44, 34, 33, 25, 22, 10, 5, 3, 16, 8, 4], 6482935179757423522004378610771899763143184),
  ([48, 42, 36, 33, 25, 22, 12, 5, 3, 16, 8, 2], 5881940328816332646059419785233208270139920),
  ([48, 46, 33, 25, 20, 18, 5, 3, 8, 8, 4, 2], 18567317295786940284198746655118974104097796624),
  ([54, 40, 33, 25, 12, 10, 5, 3, 16, 4, 2, 1], 1662975700039662110763731315919739852120404496),
]

private def witnesses2 : List (List ℕ × ℕ) := [
  ([54, 40, 33, 25, 12, 10, 5, 3, 16, 16, 4, 2], 43602886008121161477191502563187072709311083024),
  ([50, 41, 36, 28, 17, 10, 6, 5, 3, 32, 16, 8], 7151231540966065839191449874023191730729488),
  ([52, 41, 34, 26, 17, 12, 6, 5, 3, 32, 16, 8], 7497955904000787168675424738039970451960336),
  ([52, 41, 34, 24, 18, 17, 14, 5, 3, 32, 8, 4], 6405628916349879851813227711430024880206352),
  ([50, 41, 36, 24, 20, 17, 14, 5, 3, 32, 8, 2], 13537863672622353567429539031739220807135760),
  ([48, 41, 38, 28, 18, 17, 10, 5, 3, 32, 8, 4], 2407694812277726586134185644886957655077392),
  ([48, 41, 38, 26, 20, 17, 12, 5, 3, 32, 8, 2], 6155526353255792989659936147141314907222544),
  ([54, 41, 24, 17, 12, 10, 5, 3, 32, 4, 2, 1], 1591855760613886035326062649781716107891323408),
]

private def witnesses3 : List (List ℕ × ℕ) := [
  ([54, 41, 24, 17, 12, 10, 5, 3, 32, 16, 4, 2], 1207427910686971101765307814655095890959938064),
  ([57, 36, 34, 20, 18, 14, 5, 3, 8, 2, 1, 1], 57619530069723181917444791135764228800262672),
  ([57, 36, 34, 20, 18, 14, 5, 3, 8, 8, 1, 1], 3302574478973697385270130791497337628934812176),
  ([57, 36, 34, 20, 18, 14, 5, 3, 16, 8, 8, 1], 49643316294120982036953173463059521606121697808),
  ([57, 36, 34, 22, 12, 10, 5, 3, 16, 2, 1, 1], 100801022882466851541924261403446809648706064),
  ([57, 36, 34, 22, 12, 10, 5, 3, 16, 8, 1, 1], 2199853414415897161836750768509892121731543568),
  ([57, 36, 34, 22, 12, 10, 5, 3, 16, 16, 8, 1], 6991503902192545372357761082207080567968903696),
  ([57, 38, 20, 18, 12, 10, 5, 3, 32, 2, 1, 1], 140284284479800160871820507988668486857798160),
]

private def witnesses4 : List (List ℕ × ℕ) := [
  ([57, 38, 20, 18, 12, 10, 5, 3, 32, 8, 1, 1], 3348880137302958811838629359824259411696955920),
  ([57, 38, 20, 18, 12, 10, 5, 3, 32, 16, 8, 1], 12024422620036974291420063162157726842146271760),
  ([52, 40, 34, 33, 26, 17, 13, 6, 3, 16, 8, 4], 6564226353080028618986144016040641235792400),
  ([52, 42, 33, 24, 18, 17, 13, 6, 3, 32, 8, 4], 7242749975002204133108241506596026391474704),
  ([58, 36, 33, 20, 17, 13, 6, 3, 8, 2, 2, 1], 138216691293066451750686581788317526254694928),
  ([58, 36, 33, 20, 17, 13, 6, 3, 8, 8, 2, 1], 3011181661069802937040562873127302079622427152),
  ([58, 36, 33, 20, 17, 13, 6, 3, 16, 8, 8, 2], 64385859475619918755661308571213389659794321936),
  ([56, 36, 34, 33, 22, 17, 13, 10, 3, 16, 8, 4], 14643609418597040856475029265158102035214864),
]

private def witnesses5 : List (List ℕ × ℕ) := [
  ([48, 42, 36, 33, 24, 22, 17, 13, 3, 8, 4, 2], 5605334030262978286419281290984595345650192),
  ([56, 38, 33, 20, 18, 17, 13, 10, 3, 32, 8, 4], 8979866404844212736615636493525706282906128),
  ([48, 40, 38, 33, 26, 20, 17, 13, 3, 8, 4, 2], 398630944919647644735425794330237573804560),
  ([54, 40, 33, 24, 17, 13, 10, 3, 4, 4, 2, 1], 3288545032564931652014111175081195986434142736),
  ([54, 40, 33, 24, 17, 13, 10, 3, 16, 4, 4, 2], 48310662965946901076680251876081360930520445456),
  ([49, 40, 36, 34, 26, 20, 13, 6, 3, 16, 8, 1], 16121967575689866695675974366000051559608848),
  ([49, 42, 36, 24, 20, 18, 13, 6, 3, 32, 8, 1], 3181027810496796620601027518331269309280784),
  ([49, 40, 36, 34, 24, 22, 13, 10, 3, 16, 4, 1], 16209400345496344901370717082220922907406864),
]

private def witnesses6 : List (List ℕ × ℕ) := [
  ([49, 42, 36, 24, 22, 13, 3, 4, 2, 2, 1, 1], 169532793581439400390101811381454306725343760),
  ([49, 42, 36, 24, 22, 13, 3, 8, 4, 2, 1, 1], 1643811666889656457268506093106172884321317392),
  ([49, 42, 36, 24, 22, 13, 3, 16, 8, 4, 2, 1], 20571106390171388075966128262700423169323577872),
  ([49, 40, 38, 24, 20, 18, 13, 10, 3, 32, 4, 1], 11811298002525528257780113407060176436212240),
  ([49, 40, 38, 26, 20, 13, 3, 4, 2, 2, 1, 1], 162579804498247564888269308002107645928682000),
  ([49, 40, 38, 26, 20, 13, 3, 8, 4, 2, 1, 1], 1617765795232329664383681400507161329446171152),
  ([49, 40, 38, 26, 20, 13, 3, 16, 8, 4, 2, 1], 17720933295231287793169956929184441542406058512),
  ([50, 44, 33, 24, 21, 10, 9, 6, 3, 32, 16, 4], 8627680924691786968607151020199789655765520),
]

private def witnesses7 : List (List ℕ × ℕ) := [
  ([48, 44, 34, 33, 26, 21, 9, 6, 3, 16, 8, 4], 6482935180084477376787703919121335716164112),
  ([58, 36, 33, 21, 12, 9, 6, 3, 16, 2, 2, 1], 211976974700637341168177161361724696608125456),
  ([58, 36, 33, 21, 12, 9, 6, 3, 16, 8, 2, 1], 1105980084247053438364723954210633214460178960),
  ([58, 36, 33, 21, 12, 9, 6, 3, 16, 16, 8, 2], 36935041083602450317633929314200240547880514064),
  ([56, 36, 34, 33, 21, 18, 14, 9, 3, 16, 8, 4], 14785762098040044262280179390771347336737296),
  ([50, 40, 36, 33, 24, 21, 14, 9, 3, 16, 4, 2], 7901559212840170342696170735461145320370704),
  ([56, 38, 33, 21, 18, 12, 10, 9, 3, 32, 16, 4], 916087242224995406360848853637310696403472),
  ([48, 40, 38, 33, 26, 21, 12, 9, 3, 16, 4, 2], 4706639856300761868305931750605754159346192),
]

private def witnesses8 : List (List ℕ × ℕ) := [
  ([48, 46, 33, 24, 21, 18, 9, 3, 8, 4, 4, 2], 1662040253791048331515602545853918461086151184),
  ([50, 41, 36, 24, 21, 12, 10, 6, 3, 32, 16, 1], 4414008655003608527795466041348218846196240),
  ([48, 41, 36, 34, 26, 21, 12, 6, 3, 16, 8, 1], 8491475779304835896678799501858996311306768),
  ([48, 41, 36, 34, 24, 21, 18, 14, 3, 8, 4, 1], 7603048854024587883528395907052724511060496),
  ([50, 41, 36, 24, 21, 14, 3, 4, 2, 2, 1, 1], 169532793581015212808000440117854743148376592),
  ([50, 41, 36, 24, 21, 14, 3, 8, 4, 2, 1, 1], 2258753605925633386466715671298486692578865680),
  ([50, 41, 36, 24, 21, 14, 3, 16, 8, 4, 2, 1], 44101293418742952594952106822375401950524224016),
  ([48, 41, 38, 24, 21, 18, 12, 10, 3, 32, 4, 1], 7614884935881734900988202235148875003605520),
]

private def witnesses9 : List (List ℕ × ℕ) := [
  ([48, 41, 38, 26, 21, 12, 3, 4, 2, 2, 1, 1], 170246352869481893534049715020231953398116880),
  ([48, 41, 38, 26, 21, 12, 3, 8, 4, 2, 1, 1], 1834968053970943228128451006273137958618149392),
  ([48, 41, 38, 26, 21, 12, 3, 16, 8, 4, 2, 1], 12747688188895478327468053395734027949948809744),
  ([50, 40, 37, 28, 17, 10, 9, 6, 3, 32, 16, 4], 9894809955376823375415496731894737207046672),
  ([48, 42, 37, 28, 18, 17, 9, 6, 3, 32, 8, 4], 8761487301345036982882856053847668647277072),
  ([58, 37, 20, 17, 12, 9, 6, 3, 32, 2, 2, 1], 252931769546483760176741990209335518859375120),
  ([58, 37, 20, 17, 12, 9, 6, 3, 32, 8, 2, 1], 1461437014111241352584675034979463022104556048),
  ([58, 37, 20, 17, 12, 9, 6, 3, 32, 16, 8, 2], 30912356856502774556978763041346534650097709584),
]

private def witnesses10 : List (List ℕ × ℕ) := [
  ([56, 37, 34, 20, 18, 17, 14, 9, 3, 32, 8, 4], 6460073421518667395455964020558195909210640),
  ([50, 40, 37, 24, 20, 17, 14, 9, 3, 32, 4, 2], 9781659400617142926945754506959249669894672),
  ([56, 37, 34, 22, 17, 12, 10, 9, 3, 32, 16, 4], 2309883702604889030211999590586301904335376),
  ([48, 42, 37, 24, 22, 17, 12, 9, 3, 32, 4, 2], 13504672695446668818579572133129752067453456),
  ([50, 40, 37, 25, 20, 12, 10, 6, 3, 32, 16, 1], 16047431109713081864790426549943914466652688),
  ([48, 42, 37, 25, 20, 18, 12, 6, 3, 32, 8, 1], 9019411035052269597795605698852697404617232),
  ([48, 40, 37, 34, 25, 20, 18, 14, 3, 8, 4, 1], 5087995190722102500848497533309660865770000),
  ([50, 40, 37, 25, 20, 14, 3, 4, 2, 2, 1, 1], 161890569864114350994904796111404425719067152),
]

private def witnesses11 : List (List ℕ × ℕ) := [
  ([50, 40, 37, 25, 20, 14, 3, 8, 4, 2, 1, 1], 2219033591116764241063714399995298639372366352),
  ([50, 40, 37, 25, 20, 14, 3, 16, 8, 4, 2, 1], 51966514800442507835626157286209873263428121104),
  ([48, 40, 37, 34, 25, 22, 12, 10, 3, 16, 4, 1], 16209490508091578380936271734834301697798672),
  ([48, 42, 37, 25, 22, 12, 3, 4, 2, 2, 1, 1], 160489786611835135245954866662238620120003088),
  ([48, 42, 37, 25, 22, 12, 3, 8, 4, 2, 1, 1], 1975130082016079443404012654935075039661535760),
  ([48, 42, 37, 25, 22, 12, 3, 16, 8, 4, 2, 1], 12748472199468863852852664681722506593313239568),
  ([50, 45, 24, 20, 17, 10, 6, 3, 32, 8, 4, 1], 7676211171818356068914623495961811139914117648),
  ([48, 45, 34, 26, 20, 17, 6, 3, 8, 8, 4, 1], 19994155643957103915777580230290024904470573584),
]

private def witnesses12 : List (List ℕ × ℕ) := [
  ([48, 45, 34, 24, 22, 17, 10, 3, 8, 4, 4, 1], 31237302409783220989728812773545498264445661712),
  ([53, 40, 34, 26, 12, 9, 6, 3, 16, 4, 1, 1], 2568911479550907127677746606588620117720183312),
  ([53, 40, 34, 26, 12, 9, 6, 3, 16, 16, 4, 1], 36073487368711075478815892855702093199138107920),
  ([53, 42, 24, 18, 12, 9, 6, 3, 32, 4, 1, 1], 477601033180621666878974044975197569978479120),
  ([53, 42, 24, 18, 12, 9, 6, 3, 32, 16, 4, 1], 52638511882589229084390098716289230959203856912),
  ([53, 40, 34, 24, 18, 14, 9, 3, 4, 4, 1, 1], 3458288789181922761389038809880542988995932688),
  ([53, 40, 34, 24, 18, 14, 9, 3, 16, 4, 4, 1], 35540046319951874693540780424802808472720912912),
  ([60, 34, 33, 18, 17, 10, 9, 7, 4, 4, 2, 1], 135259703813380711885931770041845168225923600),
]

private def witnesses13 : List (List ℕ × ℕ) := [
  ([60, 34, 33, 18, 17, 10, 9, 7, 8, 4, 4, 1], 1882384016327164812229217991998177603554128400),
  ([60, 34, 33, 18, 17, 10, 9, 7, 16, 8, 4, 4], 43532919935118727885645445194427185096671113744),
  ([50, 40, 36, 33, 28, 17, 10, 9, 7, 16, 4, 2], 7979168405456864435647304049543803512828432),
  ([50, 44, 33, 24, 20, 17, 10, 9, 7, 32, 4, 2], 5583536724882500083308008230570453636493840),
  ([52, 40, 34, 33, 26, 17, 12, 9, 7, 16, 4, 2], 4765221435079833431366773860081431200674320),
  ([48, 44, 34, 33, 26, 20, 17, 9, 7, 8, 4, 2], 7030290211408453038376626261365353497244176),
  ([52, 42, 33, 24, 18, 17, 12, 9, 7, 32, 4, 2], 7537795634508303160350656057951337204429328),
  ([48, 42, 36, 33, 28, 18, 17, 9, 7, 8, 4, 2], 7205918685847106773578541354285306075165200),
]

private def witnesses14 : List (List ℕ × ℕ) := [
  ([58, 36, 33, 20, 17, 12, 9, 7, 2, 2, 2, 1], 140989438496419388894280153070270717447385616),
  ([58, 36, 33, 20, 17, 12, 9, 7, 8, 2, 2, 1], 2707626541163548545013202635973189418267980304),
  ([58, 36, 33, 20, 17, 12, 9, 7, 16, 8, 2, 2], 2634399205287376869469172282515363078438400528),
  ([49, 40, 36, 34, 28, 18, 10, 9, 7, 16, 4, 1], 2094207146860136352660597466997530201174544),
  ([49, 44, 34, 24, 20, 18, 10, 9, 7, 32, 4, 1], 11779589730291064423610070548292134696661520),
  ([49, 40, 36, 34, 26, 20, 12, 9, 7, 16, 2, 1], 15507057388843991797011178744179291111830032),
  ([49, 44, 34, 26, 20, 9, 7, 4, 2, 2, 1, 1], 54675409689571529101887682692356098942579216),
  ([49, 44, 34, 26, 20, 9, 7, 8, 4, 2, 1, 1], 3373919173810132770527792163634262898237518352),
]

private def witnesses15 : List (List ℕ × ℕ) := [
  ([49, 44, 34, 26, 20, 9, 7, 16, 8, 4, 2, 1], 52686492303929995470446151044034985905119048208),
  ([49, 42, 36, 24, 20, 18, 12, 9, 7, 32, 2, 1], 16030801531861396335782303475650609999524368),
  ([49, 42, 36, 28, 18, 9, 7, 4, 2, 2, 1, 1], 194378570246577538664244228712382849940206096),
  ([49, 42, 36, 28, 18, 9, 7, 8, 4, 2, 1, 1], 1302130399089521888608611949653827064914260496),
  ([49, 42, 36, 28, 18, 9, 7, 16, 8, 4, 2, 1], 20572847721786098548410761301213049339577119248),
  ([52, 40, 34, 33, 25, 18, 12, 10, 7, 16, 4, 1], 10456997368703773512384638814781964444512784),
  ([48, 44, 34, 33, 25, 20, 18, 10, 7, 8, 4, 1], 15470139403126599432609133107687692879278608),
  ([50, 40, 36, 33, 25, 20, 12, 10, 7, 16, 2, 1], 14113375112034213657192771846116304999428624),
]

private def witnesses16 : List (List ℕ × ℕ) := [
  ([50, 44, 33, 25, 20, 10, 7, 4, 2, 2, 1, 1], 69892829388504821825704795792394001033998864),
  ([50, 44, 33, 25, 20, 10, 7, 8, 4, 2, 1, 1], 4132973210543471551496525701495636324580078096),
  ([50, 44, 33, 25, 20, 10, 7, 16, 8, 4, 2, 1], 19836720433925221923930536081754113439633256976),
  ([48, 42, 36, 33, 25, 20, 18, 12, 7, 8, 2, 1], 4893032688582308909727672468842251854033424),
  ([52, 42, 33, 25, 18, 12, 7, 4, 2, 2, 1, 1], 188540433204247216384705987147939310004875792),
  ([52, 42, 33, 25, 18, 12, 7, 8, 4, 2, 1, 1], 4132994822451057766567514448267531272909500944),
  ([52, 42, 33, 25, 18, 12, 7, 16, 8, 4, 2, 1], 20907390445242013135943467091037593577150755344),
  ([52, 41, 34, 24, 18, 17, 12, 10, 7, 32, 4, 1], 14049713391308195851658163906123611791176208),
]

private def witnesses17 : List (List ℕ × ℕ) := [
  ([48, 41, 36, 34, 28, 18, 17, 10, 7, 8, 4, 1], 14784090093434845078630160811896267823395344),
  ([50, 41, 36, 24, 20, 17, 12, 10, 7, 32, 2, 1], 3504110477184921190723989882610187366576656),
  ([50, 41, 36, 28, 17, 10, 7, 4, 2, 2, 1, 1], 238788408849281431912012927846867557099516432),
  ([50, 41, 36, 28, 17, 10, 7, 8, 4, 2, 1, 1], 3462334039308393472182359578258941846651941392),
  ([50, 41, 36, 28, 17, 10, 7, 16, 8, 4, 2, 1], 20196461501917633015367282020464775124885975568),
  ([48, 41, 36, 34, 26, 20, 17, 12, 7, 8, 2, 1], 11551337093616084396249224274860641229222416),
  ([52, 41, 34, 26, 17, 12, 7, 4, 2, 2, 1, 1], 181769194894452590669289974390736804153405968),
  ([52, 41, 34, 26, 17, 12, 7, 8, 4, 2, 1, 1], 1550008398074606636960578618192323833987609104),
]

private def witnesses18 : List (List ℕ × ℕ) := [
  ([52, 41, 34, 26, 17, 12, 7, 16, 8, 4, 2, 1], 20568955045938205855570654518644690402619437584),
  ([57, 36, 34, 20, 18, 12, 10, 7, 2, 1, 1, 1], 75998378149724854556089650437783886123774480),
  ([57, 36, 34, 20, 18, 12, 10, 7, 8, 1, 1, 1], 3391655462717446779610832765646407621447791120),
  ([57, 36, 34, 20, 18, 12, 10, 7, 16, 8, 1, 1], 61094931307751921540134647003410902306591617552),
  ([60, 34, 33, 18, 17, 11, 6, 5, 8, 4, 2, 1], 83042013158727144776620721769138304572469776),
  ([60, 34, 33, 18, 17, 11, 6, 5, 8, 8, 4, 1], 1263769058878431509778357036885441478579728912),
  ([60, 34, 33, 18, 17, 11, 6, 5, 16, 8, 8, 4], 1925838425283193145956668716034251138494902800),
  ([50, 40, 36, 33, 28, 17, 11, 6, 5, 16, 8, 2], 13302158061552642515244757764608136427352592),
]

private def witnesses19 : List (List ℕ × ℕ) := [
  ([50, 44, 33, 24, 20, 17, 11, 6, 5, 32, 8, 2], 9246331221303168651800591462356863669252624),
  ([56, 36, 34, 33, 22, 17, 12, 11, 5, 16, 8, 2], 9063263120157356286676975172645709034041872),
  ([48, 44, 34, 33, 24, 22, 17, 11, 5, 8, 4, 2], 6535899678650193080388673138988450349068816),
  ([56, 38, 33, 20, 18, 17, 12, 11, 5, 32, 8, 2], 9966770111473289938907737585732170657575440),
  ([48, 40, 38, 33, 28, 18, 17, 11, 5, 8, 4, 2], 6071818297757725415284326514533704899244560),
  ([54, 40, 33, 24, 17, 12, 11, 5, 4, 2, 2, 1], 2725778887068882303659243213310728627459207696),
  ([54, 40, 33, 24, 17, 12, 11, 5, 16, 4, 2, 2], 29622498638971190599407247264175886041957544464),
  ([49, 40, 36, 34, 28, 18, 11, 6, 5, 16, 8, 1], 2105014005062147264076790835906194626064912),
]

private def witnesses20 : List (List ℕ × ℕ) := [
  ([49, 44, 34, 24, 20, 18, 11, 6, 5, 32, 8, 1], 6156079558414877580578807638226903376343568),
  ([49, 40, 36, 34, 24, 22, 12, 11, 5, 16, 2, 1], 7756177915137632952974814134029584468029968),
  ([49, 44, 34, 24, 22, 11, 5, 4, 2, 2, 1, 1], 80328969999960353839268767922719512807617040),
  ([49, 44, 34, 24, 22, 11, 5, 8, 4, 2, 1, 1], 3353966107354584214263209221817402737537856016),
  ([49, 44, 34, 24, 22, 11, 5, 16, 8, 4, 2, 1], 52685077742996633246867841387800592526427304464),
  ([49, 40, 38, 24, 20, 18, 12, 11, 5, 32, 2, 1], 4533146759616122523826715452930543005741584),
  ([49, 40, 38, 28, 18, 11, 5, 4, 2, 2, 1, 1], 206777806317743909208584724488181756323967504),
  ([49, 40, 38, 28, 18, 11, 5, 8, 4, 2, 1, 1], 1844539885833210689547454892809265121869443600),
]

private def witnesses21 : List (List ℕ × ℕ) := [
  ([49, 40, 38, 28, 18, 11, 5, 16, 8, 4, 2, 1], 41041045668716760493199181729534323561149510160),
  ([56, 36, 34, 33, 21, 18, 12, 11, 6, 16, 8, 1], 10329406357131013294097600308255562390581776),
  ([48, 44, 34, 33, 24, 21, 18, 11, 6, 8, 4, 1], 16035266002507829381863034168927304954425872),
  ([50, 40, 36, 33, 24, 21, 12, 11, 6, 16, 2, 1], 7544071457910815203993166881190578767540752),
  ([50, 44, 33, 24, 21, 11, 6, 4, 2, 2, 1, 1], 93591719095605771680895868922286079936311824),
  ([50, 44, 33, 24, 21, 11, 6, 8, 4, 2, 1, 1], 2369603989757818931397607110099735491728650768),
  ([50, 44, 33, 24, 21, 11, 6, 16, 8, 4, 2, 1], 19859794294869588451344787262899550542531670544),
  ([48, 40, 38, 33, 24, 21, 18, 12, 11, 4, 2, 1], 7685979876049291829506931805657500793188880),
]

private def witnesses22 : List (List ℕ × ℕ) := [
  ([56, 38, 33, 21, 18, 12, 11, 4, 2, 2, 1, 1], 103898853268401878404619288905333374912311824),
  ([56, 38, 33, 21, 18, 12, 11, 8, 4, 2, 1, 1], 787000040003120887925372532731623487604797968),
  ([56, 38, 33, 21, 18, 12, 11, 16, 8, 4, 2, 1], 30052051677399567041936207886824165317132169744),
  ([56, 37, 34, 20, 18, 17, 12, 11, 6, 32, 8, 1], 5889381432783729462226682241838878278562320),
  ([48, 40, 37, 34, 28, 18, 17, 11, 6, 8, 4, 1], 15443047080917569782967391654782049826648592),
  ([50, 40, 37, 24, 20, 17, 12, 11, 6, 32, 2, 1], 3504323148178083590887025293869857646064144),
  ([50, 40, 37, 28, 17, 11, 6, 4, 2, 2, 1, 1], 205117201877064916109070658281984903892709904),
  ([50, 40, 37, 28, 17, 11, 6, 8, 4, 2, 1, 1], 3462671598911167195439967501631233458080854544),
]

private def witnesses23 : List (List ℕ × ℕ) := [
  ([50, 40, 37, 28, 17, 11, 6, 16, 8, 4, 2, 1], 61156222520829911794139726649313396633021723152),
  ([48, 40, 37, 34, 24, 22, 17, 12, 11, 4, 2, 1], 15786475490780398760294578748874064546509328),
  ([56, 37, 34, 22, 17, 12, 11, 4, 2, 2, 1, 1], 100931609143869629541975000611077031751594512),
  ([56, 37, 34, 22, 17, 12, 11, 8, 4, 2, 1, 1], 1852761759139717941445057738847706171135242768),
  ([56, 37, 34, 22, 17, 12, 11, 16, 8, 4, 2, 1], 32573812392717372164055785779366899547507012112),
  ([53, 40, 34, 24, 18, 12, 11, 6, 4, 1, 1, 1], 1295570483877305393011737117251429153088221712),
  ([53, 40, 34, 24, 18, 12, 11, 6, 16, 4, 1, 1], 53211644103084609955249104050296371503015670288),
  ([60, 34, 33, 19, 10, 9, 6, 5, 16, 4, 2, 1], 103691549532639773677016133092674681028489744),
]

private def witnesses24 : List (List ℕ × ℕ) := [
  ([60, 34, 33, 19, 10, 9, 6, 5, 16, 8, 4, 1], 1166834727252395936163374700615739157081502224),
  ([60, 34, 33, 19, 10, 9, 6, 5, 16, 16, 8, 4], 8442959184764058752378161404257180003314446864),
  ([52, 42, 33, 24, 19, 12, 9, 6, 5, 32, 16, 2], 15698788011256619088132488647230836884910608),
  ([48, 42, 36, 33, 28, 19, 9, 6, 5, 16, 8, 2], 15824652503349942823494719092076773050167824),
  ([56, 36, 34, 33, 20, 19, 14, 9, 5, 16, 8, 2], 9121473740867393173659698946630176463925776),
  ([52, 40, 34, 33, 24, 19, 14, 9, 5, 16, 4, 2], 5757696820063720930971003403719556554043920),
  ([56, 38, 33, 20, 19, 12, 10, 9, 5, 32, 16, 2], 3182393336157260386116499644542924342178320),
  ([48, 40, 38, 33, 28, 19, 10, 9, 5, 16, 4, 2], 12049936247439026118210058480600473140474384),
]

private def witnesses25 : List (List ℕ × ℕ) := [
  ([48, 46, 33, 24, 20, 19, 9, 5, 8, 4, 2, 2], 32285339761528944215461054598924121303827100176),
  ([52, 41, 34, 24, 19, 12, 10, 6, 5, 32, 16, 1], 7859933415553486454616866211346576907186704),
  ([48, 41, 36, 34, 28, 19, 10, 6, 5, 16, 8, 1], 13241541120685758502464778689102138486043152),
  ([48, 41, 36, 34, 24, 20, 19, 14, 5, 8, 2, 1], 14337293938206160133548832755118849486238224),
  ([52, 41, 34, 24, 19, 14, 5, 4, 2, 2, 1, 1], 258734940539395692385863034575549606292369936),
  ([52, 41, 34, 24, 19, 14, 5, 8, 4, 2, 1, 1], 1636771888028242213819468343371973341614453264),
  ([52, 41, 34, 24, 19, 14, 5, 16, 8, 4, 2, 1], 21233731012781997964349403331141935372587774480),
  ([48, 41, 38, 24, 20, 19, 12, 10, 5, 32, 2, 1], 7353069251274544469730429865306435645354512),
]

private def witnesses26 : List (List ℕ × ℕ) := [
  ([48, 41, 38, 28, 19, 10, 5, 4, 2, 2, 1, 1], 228972028525099434018945139378142871471534608),
  ([48, 41, 38, 28, 19, 10, 5, 8, 4, 2, 1, 1], 4116318983314969360919185027887529585747964432),
  ([48, 41, 38, 28, 19, 10, 5, 16, 8, 4, 2, 1], 14411912975160441865782748584835240298408063504),
  ([56, 36, 34, 33, 20, 19, 13, 10, 6, 16, 8, 1], 15955592343741621931576954672971999712915984),
  ([52, 40, 34, 33, 24, 19, 13, 10, 6, 16, 4, 1], 8845366947817207214855151619069855361413648),
  ([48, 42, 36, 33, 24, 20, 19, 13, 6, 8, 2, 1], 3786440915725421381648356942395345630147088),
  ([52, 42, 33, 24, 19, 13, 6, 4, 2, 2, 1, 1], 115893400049853580714587721361853490966835728),
  ([52, 42, 33, 24, 19, 13, 6, 8, 4, 2, 1, 1], 1480710227766488394053926648821568935424176656),
]

private def witnesses27 : List (List ℕ × ℕ) := [
  ([52, 42, 33, 24, 19, 13, 6, 16, 8, 4, 2, 1], 19837041870189045424808139575275850210345234960),
  ([48, 40, 38, 33, 24, 20, 19, 13, 10, 4, 2, 1], 12852565218514552602446664111242413576827408),
  ([56, 38, 33, 20, 19, 13, 10, 4, 2, 2, 1, 1], 99859017131826953397034470959774928280498704),
  ([56, 38, 33, 20, 19, 13, 10, 8, 4, 2, 1, 1], 893715319572119069326715439816676792847315472),
  ([56, 38, 33, 20, 19, 13, 10, 16, 8, 4, 2, 1], 24634184643210242549027739263386620504971686416),
  ([56, 37, 34, 20, 19, 12, 10, 9, 6, 32, 16, 1], 3610848643125645558510114359780459507102224),
  ([48, 40, 37, 34, 28, 19, 10, 9, 6, 16, 4, 1], 14729362210420638170319960115023248234918416),
  ([48, 42, 37, 24, 20, 19, 12, 9, 6, 32, 2, 1], 15683173846571931143853842901984494159671824),
]

private def witnesses28 : List (List ℕ × ℕ) := [
  ([48, 42, 37, 28, 19, 9, 6, 4, 2, 2, 1, 1], 121486356731714796713308769639913161485464080),
  ([48, 42, 37, 28, 19, 9, 6, 8, 4, 2, 1, 1], 1210819479436827025726575811377964647269544464),
  ([48, 42, 37, 28, 19, 9, 6, 16, 8, 4, 2, 1], 34706014693563066946009929055821022092567261712),
  ([48, 40, 37, 34, 24, 20, 19, 14, 9, 4, 2, 1], 13259138822041913276825200612009346856137232),
  ([56, 37, 34, 20, 19, 14, 9, 4, 2, 2, 1, 1], 94109718814545686284072411750875504995217936),
  ([56, 37, 34, 20, 19, 14, 9, 8, 4, 2, 1, 1], 2647709047774501697533356510350179961599701520),
  ([56, 37, 34, 20, 19, 14, 9, 16, 8, 4, 2, 1], 46281857511854527301951906248793432769265152528),
  ([48, 45, 34, 24, 20, 19, 10, 6, 8, 4, 1, 1], 54405049391689800443343420641607600334133539344),
]

private def witnesses29 : List (List ℕ × ℕ) := [
  ([60, 35, 18, 17, 10, 9, 6, 5, 32, 4, 2, 1], 141408985354798441119168970439964189137318416),
  ([60, 35, 18, 17, 10, 9, 6, 5, 32, 8, 4, 1], 3378968880586322449721208101340327794240139792),
  ([60, 35, 18, 17, 10, 9, 6, 5, 32, 16, 8, 4], 62981721508672708440599357218999214387276034576),
  ([52, 40, 35, 26, 17, 12, 9, 6, 5, 32, 16, 2], 11510936958590529000970019560530829645197840),
  ([48, 44, 35, 26, 20, 17, 9, 6, 5, 32, 8, 2], 7642618725211200230565728716818184184017424),
  ([56, 36, 35, 20, 18, 17, 14, 9, 5, 32, 8, 2], 12741707618274800277445354326533746912932368),
  ([52, 40, 35, 24, 18, 17, 14, 9, 5, 32, 4, 2], 6585514524848891639444522857034592076182032),
  ([56, 36, 35, 22, 17, 12, 10, 9, 5, 32, 16, 2], 9774072862614821790407255595227485979292176),
]

private def witnesses30 : List (List ℕ × ℕ) := [
  ([48, 44, 35, 24, 22, 17, 10, 9, 5, 32, 4, 2], 11780453394210913409384117203144453427311120),
  ([52, 40, 35, 25, 18, 12, 10, 6, 5, 32, 16, 1], 12650539919027675409509594792052827545154064),
  ([48, 44, 35, 25, 20, 18, 10, 6, 5, 32, 8, 1], 8513261685640494258231785089391821348680208),
  ([48, 40, 36, 35, 25, 20, 18, 14, 5, 8, 2, 1], 14336954277013825651821987124433246278136336),
  ([52, 40, 35, 25, 18, 14, 5, 4, 2, 2, 1, 1], 125035761502362884771179692633310140885643792),
  ([52, 40, 35, 25, 18, 14, 5, 8, 4, 2, 1, 1], 861848627007859678991350808613509339897147920),
  ([52, 40, 35, 25, 18, 14, 5, 16, 8, 4, 2, 1], 17610850316383876029833019754190810758335705616),
  ([48, 40, 36, 35, 25, 22, 12, 10, 5, 16, 2, 1], 3677462165540797416190368089963791127949840),
]

private def witnesses31 : List (List ℕ × ℕ) := [
  ([48, 44, 35, 25, 22, 10, 5, 4, 2, 2, 1, 1], 228815122381306806849297920240049422326837776),
  ([48, 44, 35, 25, 22, 10, 5, 8, 4, 2, 1, 1], 3359532655511594078258649578458093643806028304),
  ([48, 44, 35, 25, 22, 10, 5, 16, 8, 4, 2, 1], 15128922580634872637072263027312445434656731664),
  ([56, 36, 35, 20, 18, 17, 13, 10, 6, 32, 8, 1], 8717809022274781406663301842973049343980048),
  ([52, 40, 35, 24, 18, 17, 13, 10, 6, 32, 4, 1], 1602487367480172962134482456083839182975504),
  ([48, 40, 36, 35, 26, 20, 17, 13, 6, 8, 2, 1], 3785440911819519296458759168082169725989392),
  ([52, 40, 35, 26, 17, 13, 6, 4, 2, 2, 1, 1], 226112734988709927299037943256707813417955856),
  ([52, 40, 35, 26, 17, 13, 6, 8, 4, 2, 1, 1], 3462671598828086206783947144917013485646524944),
]

private def witnesses32 : List (List ℕ × ℕ) := [
  ([52, 40, 35, 26, 17, 13, 6, 16, 8, 4, 2, 1], 60442832864511364043805091962084056184892174864),
  ([48, 40, 36, 35, 24, 22, 17, 13, 10, 4, 2, 1], 15786514448259303795139089145018014288327184),
  ([56, 36, 35, 22, 17, 13, 10, 4, 2, 2, 1, 1], 101252813678508004174444469021331797738533392),
  ([56, 36, 35, 22, 17, 13, 10, 8, 4, 2, 1, 1], 1852846492125061273348650363548790504289481232),
  ([56, 36, 35, 22, 17, 13, 10, 16, 8, 4, 2, 1], 42341561438129137083380866925509315031742034448),
  ([56, 36, 35, 21, 18, 12, 10, 9, 6, 32, 16, 1], 3611183598270921212844708950687840063468048),
  ([48, 44, 35, 24, 21, 18, 10, 9, 6, 32, 4, 1], 13432830819570586196965333816088721918013968),
  ([48, 40, 36, 35, 26, 21, 12, 9, 6, 16, 2, 1], 3676993347865133550485766191950462956352016),
]

private def witnesses33 : List (List ℕ × ℕ) := [
  ([48, 44, 35, 26, 21, 9, 6, 4, 2, 2, 1, 1], 233252358506805154832221128070877144962839056),
  ([48, 44, 35, 26, 21, 9, 6, 8, 4, 2, 1, 1], 2638067172142780570565223221542950301164909072),
  ([48, 44, 35, 26, 21, 9, 6, 16, 8, 4, 2, 1], 36869699661058505215349277393031476634828681744),
  ([48, 40, 36, 35, 24, 21, 18, 14, 9, 4, 2, 1], 3356402497534385356325333075071865271366160),
  ([56, 36, 35, 21, 18, 14, 9, 4, 2, 2, 1, 1], 254581450761487257878566457090402692866781712),
  ([56, 36, 35, 21, 18, 14, 9, 8, 4, 2, 1, 1], 2325415367822315239614456122822924917504487952),
  ([56, 36, 35, 21, 18, 14, 9, 16, 8, 4, 2, 1], 24822823037290388328842029591498020092112024080),
  ([56, 39, 20, 18, 17, 12, 10, 9, 32, 4, 2, 1], 11846488379031244571724606941049135201476948496),
]

private def witnesses34 : List (List ℕ × ℕ) := [
  ([48, 40, 39, 28, 18, 17, 10, 9, 4, 4, 2, 1], 54460224149063493077139567585448449222240383504),
  ([48, 40, 39, 26, 20, 17, 12, 9, 4, 2, 2, 1], 19870885597903388444319881164453222338350297616),
  ([48, 40, 39, 25, 20, 18, 12, 10, 4, 2, 1, 1], 55558846892017445438163455420092923673511735824),
  ([52, 43, 24, 18, 17, 12, 6, 5, 32, 8, 2, 1], 47549553471681242699909734367794559233675244048),
  ([48, 43, 36, 28, 18, 17, 6, 5, 8, 8, 2, 1], 18042727770796831901387506335126031059987477008),
  ([48, 43, 36, 24, 22, 17, 12, 5, 8, 2, 2, 1], 49450888229887360820595397902519508026405433872),
  ([48, 43, 36, 24, 21, 18, 12, 6, 8, 2, 1, 1], 35905786627687239575800992111759685477979140624),
  ([51, 40, 36, 28, 10, 9, 6, 5, 16, 2, 1, 1], 885968216677756503840881087855160751595729424),
]

private def witnesses35 : List (List ℕ × ℕ) := [
  ([51, 40, 36, 28, 10, 9, 6, 5, 16, 16, 2, 1], 60383995962327570653703678287887951099313009168),
  ([51, 44, 24, 20, 10, 9, 6, 5, 32, 2, 1, 1], 2217662523145580302031802120975263740791632400),
  ([51, 44, 24, 20, 10, 9, 6, 5, 32, 16, 2, 1], 34660299344530442844080572884105924577577939472),
  ([51, 40, 36, 24, 20, 14, 9, 5, 2, 2, 1, 1], 3107314093836348211353734302540116514206659088),
  ([51, 40, 36, 24, 20, 14, 9, 5, 16, 2, 2, 1], 29470731722255127591810115121063257028682854928),
  ([51, 40, 36, 24, 20, 13, 10, 6, 2, 1, 1, 1], 1256482668852410637864842515879525307154444816),
  ([51, 40, 36, 24, 20, 13, 10, 6, 16, 2, 1, 1], 12713316934762697276414653134100306234948465168),
]

private def witnessTail35 : List (List ℕ × ℕ) := witnesses35
private def witnessTail34 : List (List ℕ × ℕ) := witnesses34 ++ witnessTail35
private def witnessTail33 : List (List ℕ × ℕ) := witnesses33 ++ witnessTail34
private def witnessTail32 : List (List ℕ × ℕ) := witnesses32 ++ witnessTail33
private def witnessTail31 : List (List ℕ × ℕ) := witnesses31 ++ witnessTail32
private def witnessTail30 : List (List ℕ × ℕ) := witnesses30 ++ witnessTail31
private def witnessTail29 : List (List ℕ × ℕ) := witnesses29 ++ witnessTail30
private def witnessTail28 : List (List ℕ × ℕ) := witnesses28 ++ witnessTail29
private def witnessTail27 : List (List ℕ × ℕ) := witnesses27 ++ witnessTail28
private def witnessTail26 : List (List ℕ × ℕ) := witnesses26 ++ witnessTail27
private def witnessTail25 : List (List ℕ × ℕ) := witnesses25 ++ witnessTail26
private def witnessTail24 : List (List ℕ × ℕ) := witnesses24 ++ witnessTail25
private def witnessTail23 : List (List ℕ × ℕ) := witnesses23 ++ witnessTail24
private def witnessTail22 : List (List ℕ × ℕ) := witnesses22 ++ witnessTail23
private def witnessTail21 : List (List ℕ × ℕ) := witnesses21 ++ witnessTail22
private def witnessTail20 : List (List ℕ × ℕ) := witnesses20 ++ witnessTail21
private def witnessTail19 : List (List ℕ × ℕ) := witnesses19 ++ witnessTail20
private def witnessTail18 : List (List ℕ × ℕ) := witnesses18 ++ witnessTail19
private def witnessTail17 : List (List ℕ × ℕ) := witnesses17 ++ witnessTail18
private def witnessTail16 : List (List ℕ × ℕ) := witnesses16 ++ witnessTail17
private def witnessTail15 : List (List ℕ × ℕ) := witnesses15 ++ witnessTail16
private def witnessTail14 : List (List ℕ × ℕ) := witnesses14 ++ witnessTail15
private def witnessTail13 : List (List ℕ × ℕ) := witnesses13 ++ witnessTail14
private def witnessTail12 : List (List ℕ × ℕ) := witnesses12 ++ witnessTail13
private def witnessTail11 : List (List ℕ × ℕ) := witnesses11 ++ witnessTail12
private def witnessTail10 : List (List ℕ × ℕ) := witnesses10 ++ witnessTail11
private def witnessTail9 : List (List ℕ × ℕ) := witnesses9 ++ witnessTail10
private def witnessTail8 : List (List ℕ × ℕ) := witnesses8 ++ witnessTail9
private def witnessTail7 : List (List ℕ × ℕ) := witnesses7 ++ witnessTail8
private def witnessTail6 : List (List ℕ × ℕ) := witnesses6 ++ witnessTail7
private def witnessTail5 : List (List ℕ × ℕ) := witnesses5 ++ witnessTail6
private def witnessTail4 : List (List ℕ × ℕ) := witnesses4 ++ witnessTail5
private def witnessTail3 : List (List ℕ × ℕ) := witnesses3 ++ witnessTail4
private def witnessTail2 : List (List ℕ × ℕ) := witnesses2 ++ witnessTail3
private def witnessTail1 : List (List ℕ × ℕ) := witnesses1 ++ witnessTail2
private def witnessTail0 : List (List ℕ × ℕ) := witnesses0 ++ witnessTail1
private def witnesses := witnessTail0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem matrices_eq : matrices = witnesses.map Prod.fst := beq_iff_eq.mp (by decide +kernel : (matrices == witnesses.map Prod.fst) = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors0 : witnesses0.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors1 : witnesses1.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors2 : witnesses2.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors3 : witnesses3.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors4 : witnesses4.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors5 : witnesses5.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors6 : witnesses6.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors7 : witnesses7.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors8 : witnesses8.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors9 : witnesses9.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors10 : witnesses10.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors11 : witnesses11.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors12 : witnesses12.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors13 : witnesses13.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors14 : witnesses14.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors15 : witnesses15.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors16 : witnesses16.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors17 : witnesses17.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors18 : witnesses18.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors19 : witnesses19.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors20 : witnesses20.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors21 : witnesses21.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors22 : witnesses22.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors23 : witnesses23.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors24 : witnesses24.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors25 : witnesses25.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors26 : witnesses26.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors27 : witnesses27.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors28 : witnesses28.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors29 : witnesses29.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors30 : witnesses30.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors31 : witnesses31.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors32 : witnesses32.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors33 : witnesses33.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors34 : witnesses34.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colors35 : witnesses35.all (fun (R, w) => checkPaint (painted R w)) = true := by decide +kernel

private theorem checked_append {L K : List (List ℕ × ℕ)}
    (hL : L.all (fun (R, w) => checkPaint (painted R w)) = true)
    (hK : K.all (fun (R, w) => checkPaint (painted R w)) = true) :
    (L ++ K).all (fun (R, w) => checkPaint (painted R w)) = true := by
  rw [List.all_append, hL, hK]
  rfl

private theorem tailColors35 : witnessTail35.all (fun (R, w) => checkPaint (painted R w)) = true :=
  colors35

private theorem tailColors34 : witnessTail34.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses34 witnessTail35 colors34 tailColors35

private theorem tailColors33 : witnessTail33.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses33 witnessTail34 colors33 tailColors34

private theorem tailColors32 : witnessTail32.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses32 witnessTail33 colors32 tailColors33

private theorem tailColors31 : witnessTail31.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses31 witnessTail32 colors31 tailColors32

private theorem tailColors30 : witnessTail30.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses30 witnessTail31 colors30 tailColors31

private theorem tailColors29 : witnessTail29.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses29 witnessTail30 colors29 tailColors30

private theorem tailColors28 : witnessTail28.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses28 witnessTail29 colors28 tailColors29

private theorem tailColors27 : witnessTail27.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses27 witnessTail28 colors27 tailColors28

private theorem tailColors26 : witnessTail26.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses26 witnessTail27 colors26 tailColors27

private theorem tailColors25 : witnessTail25.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses25 witnessTail26 colors25 tailColors26

private theorem tailColors24 : witnessTail24.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses24 witnessTail25 colors24 tailColors25

private theorem tailColors23 : witnessTail23.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses23 witnessTail24 colors23 tailColors24

private theorem tailColors22 : witnessTail22.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses22 witnessTail23 colors22 tailColors23

private theorem tailColors21 : witnessTail21.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses21 witnessTail22 colors21 tailColors22

private theorem tailColors20 : witnessTail20.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses20 witnessTail21 colors20 tailColors21

private theorem tailColors19 : witnessTail19.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses19 witnessTail20 colors19 tailColors20

private theorem tailColors18 : witnessTail18.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses18 witnessTail19 colors18 tailColors19

private theorem tailColors17 : witnessTail17.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses17 witnessTail18 colors17 tailColors18

private theorem tailColors16 : witnessTail16.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses16 witnessTail17 colors16 tailColors17

private theorem tailColors15 : witnessTail15.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses15 witnessTail16 colors15 tailColors16

private theorem tailColors14 : witnessTail14.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses14 witnessTail15 colors14 tailColors15

private theorem tailColors13 : witnessTail13.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses13 witnessTail14 colors13 tailColors14

private theorem tailColors12 : witnessTail12.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses12 witnessTail13 colors12 tailColors13

private theorem tailColors11 : witnessTail11.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses11 witnessTail12 colors11 tailColors12

private theorem tailColors10 : witnessTail10.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses10 witnessTail11 colors10 tailColors11

private theorem tailColors9 : witnessTail9.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses9 witnessTail10 colors9 tailColors10

private theorem tailColors8 : witnessTail8.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses8 witnessTail9 colors8 tailColors9

private theorem tailColors7 : witnessTail7.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses7 witnessTail8 colors7 tailColors8

private theorem tailColors6 : witnessTail6.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses6 witnessTail7 colors6 tailColors7

private theorem tailColors5 : witnessTail5.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses5 witnessTail6 colors5 tailColors6

private theorem tailColors4 : witnessTail4.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses4 witnessTail5 colors4 tailColors5

private theorem tailColors3 : witnessTail3.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses3 witnessTail4 colors3 tailColors4

private theorem tailColors2 : witnessTail2.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses2 witnessTail3 colors2 tailColors3

private theorem tailColors1 : witnessTail1.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses1 witnessTail2 colors1 tailColors2

private theorem tailColors0 : witnessTail0.all (fun (R, w) => checkPaint (painted R w)) = true :=
  @checked_append witnesses0 witnessTail1 colors0 tailColors1

private theorem colors_ok : witnesses.all (fun (R, w) => checkPaint (painted R w)) = true := tailColors0

end E19SixColumnCertificate

open Finset E19SixColumnCertificate in
set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro R h hmeet
  change ∃ c : complete R → Fin 12, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
  rcases h with ⟨hcovered, hsize, horder, hrows, hlinear, hlarge, hpent, hex, _⟩
  change Antitone (fun v => 2 * (∑ i ∈ R v, 2 ^ i.val) +
    if 2 ≤ (R v).card then 128 else 0) at hrows
  have hs : Antitone (fun v => rowKey (encode (R v))) := by
    intro v w hvw
    have hkey (x : Pt) : rowKey (encode (R x)) =
        2 * (∑ i ∈ R x, 2 ^ i.val) + if 2 ≤ (R x).card then 128 else 0 := by
      rw [rowKey, (candidate_facts (R x)).2.1, (candidate_facts (R x)).2.2]
      simp
    simpa only [hkey] using hrows hvw
  have hp := profile_mem (fun i => (column R i).card) hsize horder hlarge hpent hex
  have hm := rows_mem_matrices R hcovered hlinear
    (fun i j hij => by
      obtain ⟨v, hv⟩ := hmeet i j hij
      exact ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, (mem_filter.mp (mem_inter.mp hv).2).2⟩)
    hs hp
  rw [matrices_eq] at hm
  obtain ⟨⟨M,w⟩, hw, he⟩ := List.mem_map.mp hm
  change M = rows R at he
  subst M
  exact painted_colorable R w (List.all_eq_true.mp colors_ok (rows R, w) hw)
