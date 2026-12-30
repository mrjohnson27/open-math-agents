import OMAStatements.S_oeis_a308632

-- Reduction oeis-a308632.R1 of A308632: Largest aggressor for the maximum number of peaceable coexisting queens as given in A250000.
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a308632_R1

open OMA.S_oeis_a308632
open Finset
open scoped Classical

-- Small boards, including the two zero entries.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 7 → a n ≤ A250000 n + 2

-- Constructive lower bound. Use even rows against odd rows, each with its
-- own group of (n+1)/4 even columns. Opposite sums have different parities.
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → 8 ≤ A250000 n ∧ n ^ 2 ≤ 11 * A250000 n

-- Sufficient census conjecture on balanced boards. Count black armies that
-- uniquely determine their opposing white army. Pool all resulting white
-- armies with the same rows, columns and coordinate sums.
def H3 : Prop :=
  ∀ n m : ℕ, 8 ≤ n → m = A250000 n → 8 ≤ m →
    ∀ (X Y : Finset (Fin n)) (Z : Finset ℕ),
    let R := fun B : Finset (Fin n × Fin n) =>
      univ.filter (fun p : Fin n × Fin n => ∀ q ∈ B, ¬ OnLine p q)
    let family := ((univ : Finset (Fin n × Fin n)).powersetCard m).filter (fun B =>
      (R B).card = m ∧ (R B).image Prod.fst = X ∧ (R B).image Prod.snd = Y ∧
      (R B).image (fun p => p.1.val + p.2.val) = Z)
    family.card + 10 * m < (m + 3).choose 3

-- Compare @LDJAI's obstruction by adding a single queen. For any outside
-- square, at most m of the original black squares can survive the addition.
lemma surviving {n m : ℕ} (hm : m = A250000 n) (W D : Finset (Fin n × Fin n))
    (hw : W.card = m) (peace : ∀ w ∈ W, ∀ q ∈ D, ¬ OnLine w q)
    (p : Fin n × Fin n) (hp : p ∉ W) :
    (D.filter fun q => ¬ OnLine p q).card ≤ m := by
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have co : Coexist n (m + 1) (m + 1) := by
    refine ⟨insert p W, B, ?_, hcard, ?_⟩
    · rw [card_insert_of_notMem hp, hw]
    intro w hw' q hq
    obtain ⟨hd, hn⟩ := mem_filter.mp (hB hq)
    rcases mem_insert.mp hw' with rfl | hw'
    · exact hn
    · exact peace w hw' q hd
  have bound : BddAbove {k : ℕ | Coexist n k k} := by
    refine ⟨Fintype.card (Fin n × Fin n), ?_⟩
    rintro k ⟨A, _, hA, _, _⟩
    exact hA.symm.le.trans A.card_le_univ
  have step : m + 1 ≤ A250000 n := le_csSup bound co
  omega

-- Refine @ajghergich's count of balanced subboards. Every choice with
-- an extra legal white square p is completely determined by p, so even
-- across all such choices the cost is at most the number of outside squares.
lemma count_forced (census : H3) {n m : ℕ} (hn : 8 ≤ n) (hm : m = A250000 n)
    (large : 8 ≤ m) (area : n ^ 2 ≤ 11 * m) (W D : Finset (Fin n × Fin n))
    (hw : W.card = m) (hd : D.card = m + 3)
    (peace : ∀ w ∈ W, ∀ q ∈ D, ¬ OnLine w q) : False := by
  let R := fun B : Finset (Fin n × Fin n) =>
    univ.filter (fun p : Fin n × Fin n => ∀ q ∈ B, ¬ OnLine p q)
  let X := W.image Prod.fst
  let Y := W.image Prod.snd
  let Z := W.image (fun p => p.1.val + p.2.val)
  let family := ((univ : Finset (Fin n × Fin n)).powersetCard m).filter (fun B =>
    (R B).card = m ∧ (R B).image Prod.fst = X ∧ (R B).image Prod.snd = Y ∧
    (R B).image (fun p => p.1.val + p.2.val) = Z)
  let keep := fun p : Fin n × Fin n => D.filter (fun q => ¬ OnLine p q)
  have small : family.card + 10 * m < (m + 3).choose 3 := census n m hn hm large X Y Z
  have cover : D.powersetCard m ⊆ family ∪ (univ \ W).image keep := by
    intro B hB
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
    have hW : W ⊆ R B := by
      intro w h
      exact mem_filter.mpr ⟨mem_univ w, fun q hq => peace w h q (sub hq)⟩
    apply mem_union.mpr
    by_cases h : R B ⊆ W
    · left
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩, ?_⟩
      rw [Finset.Subset.antisymm h hW]
      exact ⟨hw, rfl, rfl, rfl⟩
    right
    obtain ⟨p, hp, outside⟩ := Finset.not_subset.mp h
    have legal := (mem_filter.mp hp).2
    have incl : B ⊆ keep p := by
      intro q hq
      exact mem_filter.mpr ⟨sub hq, legal q hq⟩
    have cap : (keep p).card ≤ B.card := by
      rw [sz]
      exact surviving hm W D hw peace p outside
    exact mem_image.mpr ⟨p, mem_sdiff.mpr ⟨mem_univ _, outside⟩,
      (eq_of_subset_of_card_le incl cap).symm⟩
  have count : (m + 3).choose 3 ≤ family.card + (n ^ 2 - m) := by
    calc
      (m + 3).choose 3 = (D.powersetCard m).card := by
        rw [card_powersetCard, hd, Nat.choose_symm_add (a := m) (b := 3)]
      _ ≤ (family ∪ (univ \ W).image keep).card := card_le_card cover
      _ ≤ family.card + ((univ \ W).image keep).card := card_union_le _ _
      _ ≤ family.card + (univ \ W).card := Nat.add_le_add le_rfl card_image_le
      _ = family.card + (n ^ 2 - m) := by
        rw [card_sdiff_of_subset (subset_univ W), hw]
        simp [pow_two]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308632.main := by
  intro small density census n hn
  by_cases hs : n ≤ 7
  · exact small n hn hs
  have hn8 : 8 ≤ n := by omega
  obtain ⟨large, area⟩ := density n hn8
  rw [a, if_neg (by omega : A250000 n ≠ 0)]
  apply csSup_le'
  intro b hb
  change Coexist n (A250000 n) b at hb
  change b ≤ A250000 n + 2
  by_contra! h
  obtain ⟨W, B, hw, hB, peace⟩ := hb
  obtain ⟨D, sub, hd⟩ := exists_subset_card_eq (show A250000 n + 3 ≤ B.card by omega)
  exact count_forced census hn8 rfl large area W D hw hd
    (fun w hW q hq => peace w hW q (sub hq))

end OMA.R_oeis_a308632_R1
