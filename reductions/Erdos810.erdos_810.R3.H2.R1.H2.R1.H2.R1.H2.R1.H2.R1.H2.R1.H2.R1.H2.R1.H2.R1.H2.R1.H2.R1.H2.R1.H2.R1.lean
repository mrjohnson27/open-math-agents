import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-
# Erdős 810 via overlapping tests for three and four corners

For each fully marked forbidden rectangle a test pays one unit for three
corners and two for four on a nested sequence. Tests can overlap
arbitrarily. We charge the increase from adding a test to the
previously seen cells outside it.
One pair per rectangle suffices for every test at once. A reciprocal degree bound
then extracts a safe set. The converse preserves K and k. H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- A finite bound for any family of four-sets, with arbitrary test sets. -/
def H1 : Prop :=
  ∀ (X : Type) [DecidableEq X] (T : Finset X) (F : Finset (Finset X)),
    (∀ R ∈ F, R ⊆ T ∧ R.card = 4) →
    ∀ (N : ℕ) (S : ℕ → Finset X), (∀ j < N, S j ⊆ T) →
    ∃ U : Finset X, U ⊆ T ∧ (∀ R ∈ F, ¬ R ⊆ U) ∧
      let C := fun j : ℕ => (range (j+1)).biUnion S
      (∑ j ∈ range N, ((2 * (j : ℝ) + 1) * (S j).card -
        (2 * N - (2 * (j : ℝ) + 1)) *
        ∑ R ∈ F, ((((R ∩ C j).card - 2 : ℕ) : ℝ) -
          (((R ∩ (C j \ S j)).card - 2 : ℕ) : ℝ)))) ≤ (N : ℝ)^2 * U.card

/-- At each level compare the prefix union to that union minus the
current set. The test sets need not be nested. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2 * q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n))
      (N : ℕ) (S : ℕ → Finset (Fin n × Fin n)),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      0 < N ∧ (∀ j < N, S j ⊆ T) ∧
      let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
        (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
          (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
      let C := fun j : ℕ => (range (j+1)).biUnion S
      (N : ℝ)^2 * (n : ℝ)^2 ≤ (K : ℝ) *
        ∑ j ∈ range N, ((2 * (j : ℝ) + 1) * (S j).card -
          (2 * N - (2 * (j : ℝ) + 1)) *
          ∑ R ∈ F with R ⊆ T, ((((R ∩ C j).card - 2 : ℕ) : ℝ) -
          (((R ∩ (C j \ S j)).card - 2 : ℕ) : ℝ)))

variable {X : Type} [DecidableEq X]

/-- Caro–Wei with multiplicity. Repeated copies of a pair count separately. -/
theorem reciprocal (F : Finset (Finset X)) (P : Finset X → Finset X)
    (pair : ∀ R ∈ F, (P R).card = 2) (T : Finset X) :
    ∃ U : Finset X, U ⊆ T ∧ (∀ R ∈ F, ¬ P R ⊆ U) ∧
      (∑ x ∈ T, 1 / (1 + ((F.filter fun R => x ∈ P R).card : ℝ))) ≤ U.card := by
  let d := fun x => (F.filter fun R => x ∈ P R).card
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · refine ⟨∅,Subset.rfl,fun R hr sub => ?_,by simp⟩
      have := card_le_card sub
      rw [pair R hr,card_empty] at this
      omega
    obtain ⟨v,hv,small⟩ := exists_min_image T d ht
    let A := F.filter fun R => v ∈ P R
    let B := T ∩ insert v (A.biUnion fun R => (P R).erase v)
    have sub : B ⊆ T := inter_subset_left
    have vb : v ∈ B := mem_inter.mpr ⟨hv,mem_insert_self _ _⟩
    have bound : B.card ≤ 1 + d v := by
      have le : (A.biUnion fun R => (P R).erase v).card ≤ A.card := by
        apply card_biUnion_le.trans
        calc
          _ ≤ ∑ _R ∈ A, 1 := by
            apply sum_le_sum
            intro R hr
            obtain ⟨hR,h⟩ := mem_filter.mp hr
            rw [card_erase_of_mem h,pair R hR]
          _ = A.card := by simp
      exact (card_le_card inter_subset_right).trans
        ((card_insert_le _ _).trans (by change _ ≤ 1 + A.card; omega))
    have unit : ∑ x ∈ B, 1 / (1 + (d x : ℝ)) ≤ 1 := by
      calc
        _ ≤ ∑ _x ∈ B, 1 / (1 + (d v : ℝ)) := by
          apply sum_le_sum
          intro x hx
          apply one_div_le_one_div_of_le (by positivity)
          exact add_le_add_right (Nat.cast_le.mpr (small x (sub hx))) _
        _ ≤ 1 := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
          exact_mod_cast bound
    obtain ⟨U,hu,free,sz⟩ := ih (T \ B) (sdiff_ssubset sub ⟨v,vb⟩)
    have out : v ∉ U := fun h => (mem_sdiff.mp (hu h)).2 vb
    refine ⟨insert v U,insert_subset hv (Subset.trans hu sdiff_subset),?_,?_⟩
    · intro R hr rs
      by_cases h : v ∈ P R
      · obtain ⟨x,hx,ne⟩ := exists_mem_ne (show 1 < (P R).card by rw [pair R hr]; decide) v
        have g := mem_sdiff.mp (hu ((mem_insert.mp (rs hx)).resolve_left ne))
        exact g.2 (mem_inter.mpr ⟨g.1,mem_insert_of_mem
          (mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hr,h⟩,mem_erase.mpr ⟨ne,hx⟩⟩)⟩)
      · exact free R hr fun x hx => (mem_insert.mp (rs hx)).resolve_left (fun e => h (e ▸ hx))
    · rw [card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,← sum_sdiff sub]
      exact add_le_add sz unit

/-- Erase a most frequent member. In a chain it occurs at every test
which meets the current set. -/
theorem peel (N : ℕ) (S : ℕ → Finset X)
    (chain : ∀ i j, i < j → j < N → S i ⊆ S j)
    (R : Finset X) (h : R.Nonempty) :
    ∃ A : Finset X, A ⊆ R ∧ A.card = R.card - 1 ∧
      ∀ j < N, (A ∩ S j).card = (R ∩ S j).card - 1 := by
  let I := fun x => (range N).filter fun j => x ∈ S j
  obtain ⟨x,hx,top⟩ := exists_max_image R (fun x => (I x).card) h
  refine ⟨R.erase x,erase_subset _ _,card_erase_of_mem hx,?_⟩
  intro j hj
  have eq : R.erase x ∩ S j = (R ∩ S j).erase x := by ext; simp
  rw [eq]
  rcases (R ∩ S j).eq_empty_or_nonempty with he | ⟨y,hy⟩
  · simp [he]
  obtain ⟨ry,sy⟩ := mem_inter.mp hy
  apply card_erase_of_mem
  refine mem_inter.mpr ⟨hx,?_⟩
  by_contra miss
  have sub : I x ⊆ I y := by
    intro i hi
    obtain ⟨hn,xi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hn,?_⟩
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (miss (chain i j lt hj xi)).elim
    · exact sy
    · exact chain j i gt (mem_range.mp hn) sy
  have equal := eq_of_subset_of_card_le sub (top y ry)
  have hit : j ∈ I y := mem_filter.mpr ⟨mem_range.mpr hj,sy⟩
  rw [← equal] at hit
  exact miss (mem_filter.mp hit).2

theorem common_pair (N : ℕ) (S : ℕ → Finset X)
    (chain : ∀ i j, i < j → j < N → S i ⊆ S j)
    (R : Finset X) (four : R.card = 4) :
    ∃ P : Finset X, P ⊆ R ∧ P.card = 2 ∧
      ∀ j < N, (P ∩ S j).card = (R ∩ S j).card - 2 := by
  obtain ⟨A,ar,ca,ha⟩ := peel N S chain R (card_pos.mp (by omega))
  obtain ⟨P,pa,cp,hp⟩ := peel N S chain A (card_pos.mp (by omega))
  refine ⟨P,Subset.trans pa ar,by omega,fun j hj => ?_⟩
  rw [hp j hj,ha j hj,Nat.sub_sub]

/-- The smallest sum of k distinct positive odd numbers is k². -/
theorem odds (J : Finset ℕ) :
    (J.card : ℝ)^2 ≤ ∑ j ∈ J, (2 * (j : ℝ) + 1) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl | ne
    · simp
    let v := J.max' ne
    have hv : v ∈ J := max'_mem _ _
    have sub : J.erase v ⊆ range v := by
      intro j hj
      obtain ⟨n,h⟩ := mem_erase.mp hj
      exact mem_range.mpr (lt_of_le_of_ne (le_max' J j h) n)
    have lt : ((J.erase v).card : ℝ) ≤ v := by
      exact_mod_cast (card_le_card sub).trans_eq (card_range _)
    have step := ih _ (erase_ssubset hv)
    rw [← sum_erase_add _ _ hv,← card_erase_add_one hv]
    push_cast
    linarith

theorem single_cell (N : ℕ) (J : Finset ℕ) (sub : J ⊆ range N) (d : ℝ) (hd : 0 ≤ d) :
    (∑ j ∈ J, (2 * (j : ℝ) + 1 - (2 * N - (2 * (j : ℝ) + 1)) * d)) ≤
      (N : ℝ)^2 * (1 / (1+d)) := by
  have whole (n : ℕ) : (∑ j ∈ range n, (2 * (j : ℝ) + 1)) = (n : ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  have card : ((range N \ J).card : ℝ) = N - (J.card : ℝ) := by
    rw [card_sdiff_of_subset sub,card_range,Nat.cast_sub (by simpa using card_le_card sub)]
  have o := odds (range N \ J)
  rw [card] at o
  have t := sum_sdiff (f := fun j : ℕ => 2 * (j : ℝ) + 1) sub
  rw [whole] at t
  have e : (∑ j ∈ J, (2 * (j : ℝ) + 1)) ≤ 2*N*J.card - (J.card : ℝ)^2 := by
    linarith
  rw [sum_sub_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have pos : 0 < 1+d := by linarith
  rw [← mul_div_assoc,mul_one,le_div_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (1+d)),
    sq_nonneg ((N : ℝ) - (1+d)*J.card)]

/-- Previously seen corners matter only up to the first two exemptions. -/
theorem charge (R P C S : Finset X) (pr : P ⊆ R) (cs : S ⊆ C)
    (four : R.card = 4) (pair : P.card = 2) (tight : (P ∩ C).card = (R ∩ C).card - 2) :
    ((P ∩ S).card : ℝ) ≤ (((R ∩ C).card - 2 : ℕ) : ℝ) -
      (((R ∩ (C \ S)).card - 2 : ℕ) : ℝ) := by
  have rem : (R \ P).card = 2 := by rw [card_sdiff_of_subset pr,four,pair]
  have sub : R ∩ (C \ S) ⊆ (P ∩ (C \ S)) ∪ (R \ P) := by
    intro x hx
    obtain ⟨hr,hc⟩ := mem_inter.mp hx
    by_cases h : x ∈ P
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hc⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hr,h⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have a : (P ∩ C) ∩ S = P ∩ S := by
    rw [inter_assoc,inter_eq_right.mpr cs]
  have b : (P ∩ C) \ S = P ∩ (C \ S) := by ext; simp [and_assoc]
  have t := card_inter_add_card_sdiff (P ∩ C) S
  rw [a,b] at t
  rw [le_sub_iff_add_le]
  exact_mod_cast (by omega : (P ∩ S).card + ((R ∩ (C \ S)).card - 2) ≤ (R ∩ C).card - 2)

/-- Count the same charged incidences by cells and by rectangles. -/
theorem incidence (F : Finset (Finset X)) (P : Finset X → Finset X) (S : Finset X) :
    (∑ x ∈ S, ((F.filter fun R => x ∈ P R).card : ℝ)) =
    ∑ R ∈ F, ((P R ∩ S).card : ℝ) := by
  calc
    _ = ∑ x ∈ S, ∑ R ∈ F, if x ∈ P R then (1 : ℝ) else 0 := by simp [sum_boole]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro R _
      rw [sum_boole,filter_mem_eq_inter,inter_comm]

theorem tally (N : ℕ) (S : ℕ → Finset X) (T : Finset X) (sub : ∀ j < N, S j ⊆ T)
    (d : X → ℝ) (hd : ∀ x, 0 ≤ d x) :
    (∑ j ∈ range N, ((2 * (j : ℝ) + 1) * (S j).card -
      (2 * N - (2 * (j : ℝ) + 1)) * ∑ x ∈ S j, d x)) ≤
    (N : ℝ)^2 * ∑ x ∈ T, 1 / (1+d x) := by
  let g := fun (x : X) (j : ℕ) => 2 * (j : ℝ) + 1 - (2 * N - (2 * (j : ℝ) + 1)) * d x
  calc
    _ = ∑ j ∈ range N, ∑ x ∈ T, if x ∈ S j then g x j else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [sum_ite_mem T (S j) (fun x => g x j),inter_eq_right.mpr (sub j (mem_range.mp hj))]
      simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro x _
      rw [← sum_filter (fun j => x ∈ S j) (g x)]
      exact single_cell N _ (filter_subset _ _) _ (hd x)

/-- A single charged pair per four-set handles the whole sequence. -/
theorem extract : H1 := by
  intro X _ T F valid N S sub
  let C := fun j : ℕ => (range (j+1)).biUnion S
  have chain : ∀ i j, i < j → j < N → C i ⊆ C j := by
    intro i j lt _ x hx
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by have := mem_range.mp hk; omega),h⟩
  have cs (j) : S j ⊆ C j :=
    fun _ hx => mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_self _),hx⟩
  have get (R : Finset X) : ∃ P : Finset X, R ∈ F →
      P ⊆ R ∧ P.card = 2 ∧ ∀ j < N, (P ∩ C j).card = (R ∩ C j).card - 2 := by
    by_cases h : R ∈ F
    · obtain ⟨P,hp⟩ := common_pair N C chain R (valid R h).2
      exact ⟨P,fun _ => hp⟩
    · exact ⟨∅,fun hr => (h hr).elim⟩
  choose P hp using get
  let d := fun x => ((F.filter fun R => x ∈ P R).card : ℝ)
  obtain ⟨U,ut,free,big⟩ := reciprocal F P (fun R hr => (hp R hr).2.1) T
  refine ⟨U,ut,fun R hr su => free R hr (Subset.trans (hp R hr).1 su),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left big (sq_nonneg (N : ℝ)))
  apply le_trans _ (tally N S T sub d (fun _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro j hj
  have jn := mem_range.mp hj
  have pos : 0 ≤ 2 * (N : ℝ) - (2 * (j : ℝ) + 1) := by
    have l : (j : ℝ) + 1 ≤ N := by exact_mod_cast jn
    linarith
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ pos
  unfold d
  rw [incidence]
  apply sum_le_sum
  intro R hr
  obtain ⟨pr,two,ok⟩ := hp R hr
  exact charge R (P R) (C j) (S j) pr (cs j) (valid R hr).2 two (ok j jn)

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,N,S,lr,lc,hn,sub,cost⟩ := boards q hq
  let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
    (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
  have good (R) (hr : R ∈ F.filter (fun R => R ⊆ T)) : R ⊆ T ∧ R.card = 4 :=
    ⟨(mem_filter.mp hr).2,(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hr).1).1).2⟩
  obtain ⟨U,ut,avoid,sz⟩ := take _ T _ good N S sub
  have big : n^2 ≤ K*U.card := by
    have h : (n : ℝ)^2 ≤ (K : ℝ)*U.card := by
      apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ) < N) 2)
      calc
        _ ≤ _ := cost
        _ ≤ (K : ℝ)*((N : ℝ)^2*U.card) := mul_le_mul_of_nonneg_left sz (by positivity)
        _ = _ := by ring
    exact_mod_cast h
  let A := fun _ _ : ↥U => (0 : ℝ)
  refine ⟨L,U,A,lr,lc,?_,?_,?_⟩
  · have pos : 0 < n := Nat.mul_pos (by decide) (hk.trans_le hq)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at big
    exact (Nat.pow_pos pos).not_ge big
  · intro R hr ru
    exact (avoid R (mem_filter.mpr ⟨hr,Subset.trans ru ut⟩) ru).elim
  · have z : (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2) = 0 := by simp [A]
    rw [z,mul_zero,add_zero]
    exact OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.budget big

/-- Reverse implication with the very same K, threshold and Latin square. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,A,lr,lc,pos,cover,cost⟩ := boards q hq
  let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
    (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
  obtain ⟨U,_,avoid,sz⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.recover OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.extract T F A cover
  have big : n^2 ≤ K*U.card := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.transfer (Nat.cast_pos.mpr pos) sz cost
  have empty : (F.filter fun R => R ⊆ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro R h
    exact avoid R (mem_filter.mp h).1 (mem_filter.mp h).2
  refine ⟨L,U,1,fun _ => U,lr,lc,by decide,fun _ _ => Subset.rfl,?_⟩
  let C := fun j : ℕ => (range (j+1)).biUnion (fun _ => U)
  change ((1 : ℕ) : ℝ)^2 * (n : ℝ)^2 ≤ (K : ℝ) *
    ∑ j ∈ range 1, ((2 * (j : ℝ) + 1) * U.card - (2 * ((1 : ℕ) : ℝ) - (2 * (j : ℝ) + 1)) *
      ∑ R ∈ F with R ⊆ U,
        ((((R ∩ C j).card - 2 : ℕ) : ℝ) - (((R ∩ (C j \ U)).card - 2 : ℕ) : ℝ)))
  rw [empty]
  simp
  exact_mod_cast big

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
