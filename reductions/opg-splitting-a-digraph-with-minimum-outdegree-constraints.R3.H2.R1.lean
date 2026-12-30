import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3
import Mathlib

/-!
Repeated Hall matchings and an elementary counting argument give a
deletion-resistant expansion test for a digraph split. No upper bound on
the indegree of every vertex is needed.
-/

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3_H2_R1
open Classical Finset

variable {V I : Type} [DecidableEq V]

/-- Chain the one-vertex estimates across an arbitrary interval of sets. -/
lemma growth (C : Finset V → Finset (V → Bool)) (S T : Finset V)
    (sub : S ⊆ T)
    (step : ∀ A ⊆ T, ∀ v ∈ A, 3 * (C (A.erase v)).card ≤ 4 * (C A).card) :
    3 ^ (T.card - S.card) * (C S).card ≤ 4 ^ (T.card - S.card) * (C T).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ S
    · have e := Subset.antisymm h sub
      rw [e]; simp
    obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp h
    have hs : S ⊆ T.erase v := by
      intro a ha
      exact mem_erase.mpr ⟨fun h => hn (h ▸ ha),sub ha⟩
    have hp := ih (T.erase v) (erase_ssubset hv) hs
      (fun A hA => step A (hA.trans (erase_subset _ _)))
    have eq : T.card - S.card = (T.erase v).card - S.card + 1 := by
      have h' := card_erase_add_one hv
      have h'' := card_le_card hs
      omega
    rw [eq,pow_succ,pow_succ]
    have h' := Nat.mul_le_mul_left 3 hp
    have h'' := Nat.mul_le_mul_left (4^((T.erase v).card - S.card)) (step T Subset.rfl v hv)
    nlinarith only [h',h'']

variable [Fintype V]

/-- For colorings constant on E i, freely overwrite all its entries except
the color of v. Outside E i all previously imposed constraints still hold.
The map is injective since v records the overwritten common color. -/
lemma overwrite (E : I → Finset V) (C : Finset V → Finset (V → Bool))
    (ok : ∀ A c, c ∈ C A ↔ ∀ i, E i ⊆ A → ∃ u ∈ E i, ∃ v ∈ E i, c u ≠ c v)
    (A : Finset V) (i : I) (v : V) :
    ((C A).filter (fun c => ∀ u ∈ E i, c u = c v)).card * 2^((E i).erase v).card ≤
      (C (A \ E i)).card := by
  let T := (E i).erase v
  let B := (C A).filter (fun c => ∀ u ∈ E i, c u = c v)
  let f := fun p : (V → Bool) × Finset V => fun z => if z ∈ T then decide (z ∈ p.2) else p.1 z
  have sm : (B ×ˢ T.powerset).card ≤ (C (A \ E i)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hb,_⟩ := mem_product.mp hp
      obtain ⟨hc,_⟩ := mem_filter.mp hb
      apply (ok _ _).mpr
      intro j hj
      obtain ⟨u,hu,w,hw,hneq⟩ := (ok _ _).mp hc j (fun _ hz => (mem_sdiff.mp (hj hz)).1)
      have hm (z) (hz : z ∈ E j) : z ∉ T :=
        fun h => (mem_sdiff.mp (hj hz)).2 (mem_of_mem_erase h)
      refine ⟨u,hu,w,hw,?_⟩
      simpa only [f,if_neg (hm u hu),if_neg (hm w hw)] using hneq
    · intro p hp q hq he
      obtain ⟨hb,hp⟩ := mem_product.mp hp
      obtain ⟨hb',hq⟩ := mem_product.mp hq
      have eq (z) (hz : z ∉ T) : p.1 z = q.1 z := by
        simpa only [f,if_neg hz] using congrFun he z
      apply Prod.ext
      · funext z
        by_cases hz : z ∈ T
        · have hz' := mem_of_mem_erase hz
          exact ((mem_filter.mp hb).2 z hz').trans
            ((eq v (notMem_erase _ _)).trans ((mem_filter.mp hb').2 z hz').symm)
        exact eq z hz
      · ext z
        by_cases hz : z ∈ T
        · have h := congrFun he z
          simpa [f,hz] using h
        exact iff_of_false (fun h => hz (mem_powerset.mp hp h)) (fun h => hz (mem_powerset.mp hq h))
  rw [card_product,card_powerset] at sm
  exact sm

set_option maxHeartbeats 850000 in
lemma ratio [Fintype I] (E : I → Finset V) (C : Finset V → Finset (V → Bool))
    (ok : ∀ A c, c ∈ C A ↔ ∀ i, E i ⊆ A → ∃ u ∈ E i, ∃ v ∈ E i, c u ≠ c v)
    (r L : ℕ) (size : ∀ i, (E i).card = r+1)
    (load : ∀ v, (univ.filter fun i => v ∈ E i).card ≤ L)
    (rate : 4*L*4^r ≤ 2^r*3^r)
    (A : Finset V) (v : V) (hv : v ∈ A) :
    3 * (C (A.erase v)).card ≤ 4 * (C A).card := by
  induction A using Finset.strongInductionOn generalizing v with
  | _ A ih =>
    let T := A.erase v
    let J := univ.filter fun i => v ∈ E i ∧ E i ⊆ A
    let B := fun i => (C T).filter fun c => ∀ u ∈ E i, c u = c v
    have sub : C T ⊆ C A ∪ J.biUnion B := by
      intro c hc
      by_cases good : c ∈ C A
      · exact mem_union_left _ good
      apply mem_union_right
      rw [ok] at good
      push Not at good
      obtain ⟨i,hi,mono⟩ := good
      have hvi : v ∈ E i := by
        by_contra hn
        have hsub : E i ⊆ T := fun a ha =>
          mem_erase.mpr ⟨fun h => hn (h ▸ ha),hi ha⟩
        obtain ⟨u,hu,w,hw,hneq⟩ := (ok _ _).mp hc i hsub
        exact hneq (mono u hu w hw)
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hvi,hi⟩,
        mem_filter.mpr ⟨hc,fun u hu => mono u hu v hvi⟩⟩
    have jl : J.card ≤ L := by
      apply le_trans _ (load v)
      exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
    have one (i) (hi : i ∈ J) : (B i).card * (2^r*3^r) ≤ 4^r * (C T).card := by
      obtain ⟨hvi,his⟩ := (mem_filter.mp hi).2
      have ht : T \ E i = A \ E i := by
        ext u
        simp only [T,mem_sdiff,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h =>
          ⟨⟨fun h' => h.2 (h'.symm ▸ hvi),h.1⟩,h.2⟩⟩
      have st : A \ E i ⊆ T := ht ▸ sdiff_subset
      have bound := overwrite E C ok T i v
      have hh := card_erase_add_one hvi
      have hc := size i
      rw [ht,show ((E i).erase v).card = r by omega] at bound
      have g := growth C (A \ E i) T st (by
        intro R hr
        exact ih R (Finset.ssubset_of_subset_of_ssubset hr (erase_ssubset hv)))
      have eq : T.card - (A \ E i).card = r := by
        have h := card_sdiff_add_card_eq_card his
        have h' : T.card + 1 = A.card := card_erase_add_one hv
        omega
      rw [eq] at g
      rw [← mul_assoc,mul_comm _ (3^r)]
      exact (Nat.mul_le_mul_left _ bound).trans g
    have many : (J.biUnion B).card * (2^r*3^r) ≤ L * (4^r * (C T).card) := by
      calc
        _ ≤ (∑ i ∈ J, (B i).card) * (2^r*3^r) :=
          Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ i ∈ J, (B i).card * (2^r*3^r) := sum_mul ..
        _ ≤ ∑ _i ∈ J, 4^r * (C T).card := sum_le_sum one
        _ = J.card * (4^r * (C T).card) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ jl
    have small : 4 * (J.biUnion B).card ≤ (C T).card := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r*3^r by positivity)
      nlinarith only [Nat.mul_le_mul_left 4 many,Nat.mul_le_mul_right (C T).card rate]
    have cover := (card_le_card sub).trans (card_union_le _ _)
    change 3 * (C T).card ≤ _
    omega

/-- A nonmonochromatic coloring for all uniform blocks, from counts alone. -/
theorem color [Fintype I] (E : I → Finset V)
    (r L : ℕ) (size : ∀ i, (E i).card = r+1)
    (load : ∀ v, (univ.filter fun i => v ∈ E i).card ≤ L)
    (rate : 4*L*4^r ≤ 2^r*3^r) :
    ∃ c : V → Bool, ∀ i, ∃ u ∈ E i, ∃ v ∈ E i, c u ≠ c v := by
  let C := fun A => univ.filter (fun c : V → Bool =>
    ∀ i, E i ⊆ A → ∃ u ∈ E i, ∃ v ∈ E i, c u ≠ c v)
  have ok : ∀ A c, c ∈ C A ↔ ∀ i, E i ⊆ A → ∃ u ∈ E i, ∃ v ∈ E i, c u ≠ c v := by
    intro A c
    simp [C]
  have step := ratio E C ok r L size load rate
  have cmp := growth C ∅ univ (empty_subset _) (fun A _ => step A)
  have base : 0 < (C ∅).card := by
    refine card_pos.mpr ⟨fun _ => false,(ok _ _).mpr ?_⟩
    intro i hi
    have := card_le_card hi
    rw [size,card_empty] at this
    omega
  have pos : 0 < (C univ).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at cmp
    exact (by positivity : 0 < 3 ^ ((univ : Finset V).card - (∅ : Finset V).card) *
      (C ∅).card).not_ge cmp
  obtain ⟨c,hc⟩ := card_pos.mp pos
  exact ⟨c,fun i => (ok _ _).mp hc i (subset_univ _)⟩

lemma rate (d m : ℕ) (hm : 2 ≤ m) (hd : d ≤ m) :
    4 * (d * (16*m+1) * (2^m+1)) * 4^(16*m) ≤ 2^(16*m)*3^(16*m) := by
  have hp := m.lt_two_pow_self
  have h1 : d ≤ 2^m := by omega
  have h2 : 16*m+1 ≤ 2^(4+m) := by rw [pow_add]; omega
  have h4 : 2^m+1 ≤ 2^(m+1) := by rw [pow_succ]; omega
  have h3 : 4 * (d * (16*m+1) * (2^m+1)) ≤ 2^(9*m) := by
    calc
      _ ≤ 2^2 * (2^m * 2^(4+m) * 2^(m+1)) := Nat.mul_le_mul_left 4
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h4)
      _ = 2^(2 + (m + (4+m) + (m+1))) := by rw [← pow_add,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ h3).trans
  rw [pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) m

/-- Repeated matchings in a graph with K copies of each column. The
expansion condition allows all previously sampled entries to be removed
without losing Hall's condition. -/
lemma sample {J : Type} [Fintype J] [DecidableEq J]
    (N : V → Finset V) (K : ℕ)
    (robust : ∀ A U : Finset V, (∀ v ∈ A, (N v \ U).card < (Fintype.card J)) → A.card ≤ K * U.card)
    (s : Finset J) :
    ∃ f : J → V → V,
      (∀ j ∈ s, ∀ v, f j v ∈ N v) ∧
      (∀ j ∈ s, ∀ u, (univ.filter fun v => f j v = u).card ≤ K) ∧
      (∀ v, Set.InjOn (fun j => f j v) s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ v => v,by simp,by simp,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨f,hm,hl,hi⟩ := ih
    let R := fun v => N v \ s.image (fun i => f i v)
    let T := fun v => R v ×ˢ (univ : Finset (Fin K))
    have cap : s.card < Fintype.card J := by
      have := card_le_univ (insert j s)
      rw [card_insert_of_notMem hj] at this
      omega
    have hall (A : Finset V) : A.card ≤ (A.biUnion T).card := by
      let U := A.biUnion R
      have h := robust A U (by
        intro v hv
        have sub : N v \ U ⊆ s.image (fun i => f i v) := by
          intro u hu
          obtain ⟨hn,hnu⟩ := mem_sdiff.mp hu
          by_contra h
          exact hnu (mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨hn,h⟩⟩)
        exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) cap)
      have eq : A.biUnion T = U ×ˢ (univ : Finset (Fin K)) := by
        ext p
        simp [U,T]
      rw [eq,card_product,card_univ,Fintype.card_fin,mul_comm]
      exact h
    obtain ⟨g,gin,gm⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
    have pick (v) : (g v).1 ∈ R v := (mem_product.mp (gm v)).1
    have ne (v i) (h : i ∈ s) : (g v).1 ≠ f i v :=
      fun he => (mem_sdiff.mp (pick v)).2 (mem_image.mpr ⟨i,h,he.symm⟩)
    let F : J → V → V := fun i v => if i = j then (g v).1 else f i v
    refine ⟨F,?_,?_,?_⟩
    · intro i h v
      rcases mem_insert.mp h with rfl|h
      · simpa [F] using (mem_sdiff.mp (pick v)).1
      have hne : i ≠ j := fun he => hj (he ▸ h)
      simpa [F,hne] using hm i h v
    · intro i h u
      rcases mem_insert.mp h with rfl|h
      · rw [← Fintype.card_fin K,← card_univ]
        apply card_le_card_of_injOn (fun v => (g v).2)
        · exact fun v _ => mem_univ _
        intro a ha b hb he
        apply gin
        apply Prod.ext _ he
        have h1 := (mem_filter.mp ha).2
        have h2 := (mem_filter.mp hb).2
        simp [F] at h1 h2
        exact h1.trans h2.symm
      have hne : i ≠ j := fun he => hj (he ▸ h)
      simpa [F,hne] using hl i h u
    · intro v i hi' k hk he
      simp only [F] at he
      rcases mem_insert.mp hi' with h|h <;> rcases mem_insert.mp hk with h'|h'
      · exact h.trans h'.symm
      · have hk' : k ≠ j := fun x => hj (x ▸ h')
        rw [if_pos h,if_neg hk'] at he
        exact (ne v k h' he).elim
      · have hi'' : i ≠ j := fun x => hj (x ▸ h)
        rw [if_neg hi'',if_pos h'] at he
        exact (ne v i h he.symm).elim
      · have hk' : k ≠ j := fun x => hj (x ▸ h')
        have hi'' : i ≠ j := fun x => hj (x ▸ h)
        rw [if_neg hi'',if_neg hk'] at he
        exact hi v h h' he

/-- Group d(r+1) samples per row into d disjoint blocks. Each column
appears in at most d(r+1)K blocks over all rows. -/
lemma blocks (N : V → Finset V) (K d r : ℕ)
    (robust : ∀ A U : Finset V, (∀ v ∈ A, (N v \ U).card < d*(r+1)) → A.card ≤ K * U.card) :
    ∃ E : V × Fin d → Finset V,
      (∀ i, (E i).card = r+1) ∧ (∀ i, E i ⊆ N i.1) ∧
      (∀ v i j u, u ∈ E (v,i) → u ∈ E (v,j) → i = j) ∧
      (∀ u, (univ.filter fun i => u ∈ E i).card ≤ d*(r+1)*K) := by
  let J := Fin d × Fin (r+1)
  have size : Fintype.card J = d*(r+1) := by simp [J]
  obtain ⟨f,hm,hl,hi⟩ := sample N K (by rw [size]; exact robust) (univ : Finset J)
  let E := fun i : V × Fin d => univ.image fun z : Fin (r+1) => f (i.2,z) i.1
  refine ⟨E,?_,?_,?_,?_⟩
  · intro i
    have inj : Function.Injective (fun z : Fin (r+1) => f (i.2,z) i.1) := by
      intro a b he
      have eq : (i.2,a) = (i.2,b) := hi i.1 (mem_univ _) (mem_univ _) he
      exact congrArg Prod.snd eq
    unfold E
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    exact hm _ (mem_univ _) _
  · intro v i j u hu hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,he⟩ := mem_image.mp hv
    have eq : (j,w) = (i,z) := hi v (mem_univ _) (mem_univ _) he
    exact congrArg Prod.fst eq.symm
  · intro u
    let B := fun z : J => (univ.filter (fun v => f z v = u)).image (fun v => (v,z.1))
    have sub : (univ.filter fun i => u ∈ E i) ⊆ univ.biUnion B := by
      rintro ⟨v,i⟩ h
      obtain ⟨z,_,he⟩ := mem_image.mp (mem_filter.mp h).2
      exact mem_biUnion.mpr ⟨(i,z),mem_univ _,
        mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩
    calc
      _ ≤ (univ.biUnion B).card := card_le_card sub
      _ ≤ ∑ z, (B z).card := card_biUnion_le
      _ ≤ ∑ _z : J, K := sum_le_sum fun z hz => card_image_le.trans (hl z hz u)
      _ = _ := by simp [size]

/-- Every row has d representatives of each color, independently of
the color assigned to its own vertex. -/
theorem split_all : ∀ (V : Type) [Fintype V] [DecidableEq V] (N : V → Finset V) (K d r : ℕ),
    4*(d*(r+1)*K)*4^r ≤ 2^r*3^r →
    (∀ A U : Finset V, (∀ v ∈ A, (N v \ U).card < d*(r+1)) → A.card ≤ K * U.card) →
    ∃ B : Finset V, ∀ v, d ≤ (B ∩ N v).card ∧ d ≤ (Bᶜ ∩ N v).card := by
  intro V _ _ N K d r cost robust
  obtain ⟨E,size,sub,dis,load⟩ := blocks N K d r robust
  obtain ⟨c,hc⟩ := color E r _ size load cost
  let B := univ.filter (fun v => c v = true)
  have many (v) (A : Finset V) (hA : ∀ i, ∃ u ∈ E (v,i), u ∈ A) :
      d ≤ (A ∩ N v).card := by
    choose f hf h using hA
    rw [← Fintype.card_fin d,← card_univ]
    apply card_le_card_of_injOn f
    · intro i _
      exact mem_inter.mpr ⟨h i,sub _ (hf i)⟩
    · intro i _ j _ he
      exact dis v i j (f j) (he ▸ hf i) (hf j)
  refine ⟨B,?_⟩
  intro v
  constructor
  · apply many
    intro i
    obtain ⟨u,hu,w,hw,hneq⟩ := hc (v,i)
    by_cases h : c u = true
    · exact ⟨u,hu,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨w,hw,mem_filter.mpr ⟨mem_univ _,by
      have hu' : c u = false := Bool.eq_false_iff.mpr h
      cases hw' : c w with
      | false => exact (hneq (hu'.trans hw'.symm)).elim
      | true => rfl⟩⟩
  · apply many
    intro i
    obtain ⟨u,hu,w,hw,hneq⟩ := hc (v,i)
    by_cases h : c u = true
    · exact ⟨w,hw,mem_compl.mpr (fun hm => hneq (h.trans (mem_filter.mp hm).2.symm))⟩
    exact ⟨u,hu,mem_compl.mpr (fun hm => h (mem_filter.mp hm).2)⟩

set_option maxHeartbeats 700000 in
/-- Minimize the target set of a failed expansion inequality. Every
nonempty deletion W then removes more than K|W| eligible rows. In
particular each target has many incident rows exactly at the threshold. -/
lemma critical (N : V → Finset V) (K t f : ℕ) (large : ∀ v, f ≤ (N v).card)
    (A T : Finset V) (big : (K+1)*T.card < A.card)
    (near : ∀ v ∈ A, (N v \ T).card < t) :
    ∃ S U : Finset V, Disjoint S U ∧ f < U.card + t ∧ K * U.card < S.card ∧
      (∀ v ∈ S, (N v \ U).card < t) ∧
      (∀ W ⊆ U, W.Nonempty →
        K * W.card < (S.filter fun v => t ≤ (N v \ (U \ W)).card).card) ∧
      (∀ u ∈ U, K < (S.filter fun v => u ∈ N v ∧ (N v \ U).card + 1 = t).card) := by
  let Bad := fun U : Finset V => ∃ S : Finset V, Disjoint S U ∧
    K * U.card < S.card ∧ ∀ v ∈ S, (N v \ U).card < t
  have count (X Y : Finset V) : X.card ≤ (X \ Y).card + Y.card := by
    have h : X ⊆ (X \ Y) ∪ Y := by
      intro v hv
      by_cases hy : v ∈ Y
      · exact mem_union_right _ hy
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hy⟩)
    exact (card_le_card h).trans (card_union_le _ _)
  have ex : Bad T := by
    refine ⟨A \ T,disjoint_left.mpr (fun _ ha => (mem_sdiff.mp ha).2),?_,
      fun v hv => near v (mem_sdiff.mp hv).1⟩
    rw [add_mul,one_mul] at big
    have := count A T
    omega
  have hn : (univ.filter Bad).Nonempty := ⟨T,mem_filter.mpr ⟨mem_univ _,ex⟩⟩
  obtain ⟨U,hu,hmin⟩ := (univ.filter Bad).exists_min_image Finset.card hn
  obtain ⟨S,dis,sz,hr⟩ := (mem_filter.mp hu).2
  have tight (W) (hw : W ⊆ U) (hne : W.Nonempty) :
      K * W.card < (S.filter fun v => t ≤ (N v \ (U \ W)).card).card := by
    let B := S.filter fun v => t ≤ (N v \ (U \ W)).card
    have hsmall : (S \ B).card ≤ K * (U \ W).card := by
      by_contra! h
      have hb : Bad (U \ W) := by
        refine ⟨S \ B,dis.mono sdiff_subset sdiff_subset,h,?_⟩
        intro v hv
        exact lt_of_not_ge (fun he => (mem_sdiff.mp hv).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,he⟩))
      have c := hmin (U \ W) (mem_filter.mpr ⟨mem_univ _,hb⟩)
      have := card_sdiff_add_card_eq_card hw
      have := card_pos.mpr hne
      omega
    have eq := congrArg (fun z => K*z) (card_sdiff_add_card_eq_card hw)
    change K * W.card < B.card
    nlinarith only [count S B,hsmall,sz,eq]
  refine ⟨S,U,dis,?_,sz,hr,tight,?_⟩
  · obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have h := hr v hv
    have := count (N v) U
    have := large v
    omega
  · intro u hu
    have h := tight {u} (singleton_subset_iff.mpr hu) (singleton_nonempty u)
    rw [card_singleton,mul_one] at h
    apply lt_of_lt_of_le h
    apply card_le_card
    intro v hv
    obtain ⟨hs,he⟩ := mem_filter.mp hv
    have h' := hr v hs
    have sub : N v \ (U \ {u}) ⊆ insert u (N v \ U) := by
      intro z hz
      obtain ⟨hn,hm⟩ := mem_sdiff.mp hz
      by_cases hzu : z = u
      · exact mem_insert.mpr (.inl hzu)
      exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨hn,fun hu =>
        hm (mem_sdiff.mpr ⟨hu,fun h => hzu (mem_singleton.mp h)⟩)⟩))
    have hle := (card_le_card sub).trans (card_insert_le _ _)
    refine mem_filter.mpr ⟨hs,?_,by omega⟩
    by_contra hnu
    have small : N v \ (U \ {u}) ⊆ N v \ U := by
      intro z hz
      rcases mem_insert.mp (sub hz) with h|h
      · subst z; exact (hnu (mem_sdiff.mp hz).1).elim
      exact h
    exact h'.not_ge (he.trans (card_le_card small))

/-- A sufficient condition for all rows to have d neighbors of each color.
Deleting up to d(r+1)-1 entries per row leaves expansion by a factor 1/K. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : V → Finset V) (K d r : ℕ),
    4*(d*(r+1)*K)*4^r ≤ 2^r*3^r →
    (∀ A U : Finset V, (∀ v ∈ A, (N v \ U).card < d*(r+1)) → A.card ≤ K * U.card) →
    ∃ B : Finset V, ∀ v, d ≤ (B ∩ N v).card ∧ d ≤ (Bᶜ ∩ N v).card

/-- Remaining splitting problem. At every scale m from d to M there must
be disjoint sets S,U with more than 2^m times as many sources as targets.
Almost every arc from S enters U. Deleting any nonempty W from U makes
more than 2^m |W| of these sources fail the concentration test. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ M : ℕ, d ≤ M ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    let N := fun v => univ.filter (fun w => D.Adj v w)
    let f := (M+1)*(d*(16*M+1))
    (∀ v, ¬ D.Adj v v) → (∀ v, f ≤ (N v).card) →
    (∀ m : ℕ, d ≤ m → m ≤ M →
      let K := 2^m
      let t := d*(16*m+1)
      ∃ S U : Finset V, Disjoint S U ∧ f < U.card + t ∧ K * U.card < S.card ∧
        (∀ v ∈ S, (N v \ U).card < t) ∧
        (∀ W ⊆ U, W.Nonempty →
          K * W.card < (S.filter fun v => t ≤ (N v \ (U \ W)).card).card) ∧
        (∀ u ∈ U, K < (S.filter fun v => u ∈ N v ∧ (N v \ U).card + 1 = t).card)) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

theorem solved : H1 := split_all

theorem main : H1 → H2 → OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3.H2 := by
  intro h₁ h₂ d hd
  obtain ⟨M,_,pack⟩ := h₂ d hd
  let f := (M+1)*(d*(16*M+1))
  refine ⟨f,?_⟩
  intro V _ _ hn D _ loop deg
  let N := fun v => univ.filter (fun w => D.Adj v w)
  by_contra no
  apply no
  apply pack V D loop deg
  intro m hm _ K t
  by_cases h : ∀ A U : Finset V, (∀ v ∈ A, (N v \ U).card < t) → A.card ≤ (K+1)*U.card
  · obtain ⟨B,hB⟩ := h₁ V N (K+1) d (16*m) (rate d m (hd.trans hm) hm) h
    have eq (A : Finset V) (v) : A.filter (fun w => D.Adj v w) = A ∩ N v := by
      ext w
      simp [N]
    have hb (v) : d ≤ (B.filter (fun w => D.Adj v w)).card := by
      rw [eq]; exact (hB v).1
    have hc (v) : d ≤ (Bᶜ.filter (fun w => D.Adj v w)).card := by
      rw [eq]; exact (hB v).2
    obtain ⟨v⟩ := hn
    have pos : 0 < d := by omega
    exact (no ⟨B,card_pos.mp (pos.trans_le ((hb v).trans (card_filter_le _ _))),
      card_pos.mp (pos.trans_le ((hc v).trans (card_filter_le _ _))),
      fun z _ => hb z,fun z _ => hc z⟩).elim
  push Not at h
  obtain ⟨A,T,near,big⟩ := h
  exact critical N K t f deg A T big near

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3_H2_R1
