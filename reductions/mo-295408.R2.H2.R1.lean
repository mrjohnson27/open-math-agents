import OMAReductions.R_mo_295408_R2

-- Reduction mo-295408.R2.H2.R1 of step mo-295408.R2.H2
-- Credit: @Aranduil

/-!
Remove the most frequent label, retaining all other labels in their
original blocks, and delete the resulting empty blocks. This gives
ordinary multiset partitions with rectangular bounds on both the
number of blocks and the size of each block. Cancel all the partitions
fitting the smaller square. When at most 2n+1 entries survive, use a
linear map extending all the other rows at the expense of the unique
long row. This uses injectivity of a deletion incidence matrix below
the middle layer, proved by swapping two occurrences. We also prove
the two-block case for all multiplicities by a separate argument
using perfect matchings.
-/

namespace OMA.R_mo_295408_R2_H2_R1

open OMA.S_mo_295408 Finset

/-- At most two remaining labels and more than 2n+1 entries. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (X : Multiset ℕ), 3 ≤ n → n < m →
    2*n + 1 < X.card → (∃ u v, ∀ x ∈ X, x = u ∨ x = v) →
    (∀ x, X.count x + X.card ≤ n*m) →
    ∀ A B : Finset (Multiset (Multiset ℕ)),
    (∀ P, P ∈ A ↔ P.join = X ∧ P.card ≤ n ∧
       (∀ s ∈ P, 0 < s.card ∧ s.card ≤ m) ∧ (∃ s ∈ P, n < s.card)) →
    (∀ P, P ∈ B ↔ P.join = X ∧ P.card ≤ m ∧
       (∀ s ∈ P, 0 < s.card ∧ s.card ≤ n) ∧ n < P.card) →
    A.card ≤ B.card

/-- At least three remaining labels and more than 2n+1 entries. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X : Multiset ℕ), 3 ≤ n → n < m →
    2*n + 1 < X.card → (¬ ∃ u v, ∀ x ∈ X, x = u ∨ x = v) →
    (∀ x, X.count x + X.card ≤ n*m) →
    ∀ A B : Finset (Multiset (Multiset ℕ)),
    (∀ P, P ∈ A ↔ P.join = X ∧ P.card ≤ n ∧
       (∀ s ∈ P, 0 < s.card ∧ s.card ≤ m) ∧ (∃ s ∈ P, n < s.card)) →
    (∀ P, P ∈ B ↔ P.join = X ∧ P.card ≤ m ∧
       (∀ s ∈ P, 0 < s.card ∧ s.card ≤ n) ∧ n < P.card) →
    A.card ≤ B.card

-- The next four lemmas adapt the indexing and realization arguments from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/058dec0fd35de282b00d1966a2b09b58a2e84bb3/proofs/mo-295408.R2.H1.lean (via LTS Wiki)
-- Credit: @Aranduil
lemma count_positions (xs : List ℕ) (u : ℕ) :
    (∑ i : Fin xs.length, if xs.get i = u then 1 else 0) = xs.count u := by
  have h := Multiset.count_map xs.get (univ : Finset (Fin xs.length)).val u
  rw [Fin.univ_val_map, List.ofFn_get, ← Finset.filter_val] at h
  rw [Multiset.coe_count, Finset.card_val] at h
  rw [Finset.sum_boole]
  simpa only [Nat.cast_id,eq_comm] using h.symm

lemma count_row (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) (j : Fin k) (u : ℕ) :
    (partAt xs f j).count u = ∑ i ∈ univ.filter (fun i => f i = j), if xs.get i = u then 1 else 0 := by
  rw [partAt, Multiset.count_map, Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [← Finset.filter_val]
  congr 1
  ext i
  simp [eq_comm]

lemma bag_count {α : Type} [Fintype α] (f : α → ℕ) (u : ℕ) :
    (univ.val.map f).count u = Fintype.card {i // f i = u} := by
  classical
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

lemma realize {k b : ℕ} (xs : List ℕ) (A : Fin k × Fin b → ℕ)
    (colors : univ.val.map A = (xs : Multiset ℕ)) :
    univ.val.map (fun i => univ.val.map (fun j => A (i,j))) ∈ equalPartitions xs k b := by
  classical
  have source : univ.val.map xs.get = (xs : Multiset ℕ) := by rw [Fin.univ_val_map, List.ofFn_get]
  have same (u : ℕ) : Fintype.card {z // xs.get z = u} = Fintype.card {z // A z = u} := by
    rw [← bag_count, ← bag_count, colors, source]
  let fibers (u : ℕ) := Fintype.equivOfCardEq (same u)
  let e := Equiv.ofFiberEquiv fibers
  have compat (i : Fin xs.length) : A (e i) = xs.get i := Equiv.ofFiberEquiv_map fibers _
  let f (z : Fin xs.length) := (e z).1
  have roweq (i : Fin k) : partAt xs f i = univ.val.map (fun j => A (i,j)) := by
    let emb : Fin b ↪ Fin xs.length :=
      ⟨fun j => e.symm (i,j), fun _ _ he => (Prod.mk.inj (e.symm.injective he)).2⟩
    have fiber : univ.map emb = univ.filter (fun z => f z = i) := by
      ext z
      simp only [mem_map, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨j,rfl⟩
        change (e (e.symm (i,j))).1 = i
        rw [Equiv.apply_symm_apply]
      · intro hz
        refine ⟨(e z).2, ?_⟩
        apply e.injective
        change e (e.symm (i,(e z).2)) = e z
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hz.symm rfl
    rw [partAt, ← fiber, Finset.map_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j _
    change xs.get (e.symm (i,j)) = A (i,j)
    simpa using (compat (e.symm (i,j))).symm
  apply mem_image.mpr
  refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro j
    rw [roweq]
    simp
  · rw [funext roweq]

lemma enumerate {α : Type} (P : Multiset α) {k : ℕ} (h : P.card = k) :
    ∃ f : Fin k → α, univ.val.map f = P := by
  have e (l : List α) : ∃ f : Fin l.length → α, univ.val.map f = (l : Multiset α) :=
    ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩
  rw [← h, ← Multiset.length_toList]
  simpa only [Multiset.coe_toList] using e P.toList

lemma count_tuple {α : Type} [Fintype α] (f : α → ℕ) (x : ℕ) :
    (univ.val.map f).count x = ∑ i, if f i = x then 1 else 0 := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.sum_boole]
  simp [eq_comm]

/-- A characterization independent of any ordering of the labels. -/
lemma rectangular {xs : List ℕ} {k b : ℕ} {P : Multiset (Multiset ℕ)} :
    P ∈ equalPartitions xs k b ↔
      P.card = k ∧ (∀ s ∈ P, s.card = b) ∧ P.join = (xs : Multiset ℕ) := by
  constructor
  · intro hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨by simp, ?_, ?_⟩
    · intro s hs
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
      exact (Finset.mem_filter.mp hf).2 j
    · ext u
      rw [Multiset.join, Multiset.count_sum, Multiset.coe_count]
      change (∑ j, (partAt xs f j).count u) = _
      simp_rw [count_row]
      rw [Finset.sum_fiberwise, count_positions]
  · rintro ⟨hP,hs,hj⟩
    obtain ⟨f, rfl⟩ := enumerate P hP
    have rows (i : Fin k) := enumerate (f i) (hs (f i) (Multiset.mem_map.mpr ⟨i, by simp,rfl⟩))
    choose g hg using rows
    let A : Fin k × Fin b → ℕ := fun ij => g ij.1 ij.2
    have ha : univ.val.map A = (xs : Multiset ℕ) := by
      rw [← hj]
      ext u
      rw [count_tuple, Fintype.sum_prod_type, Multiset.join, Multiset.count_sum]
      change _ = ∑ i, (f i).count u
      apply Finset.sum_congr rfl
      intro i _
      rw [← hg i, count_tuple]
    have h := realize xs A ha
    change univ.val.map (fun i => univ.val.map (g i)) ∈ equalPartitions xs k b at h
    simpa only [hg] using h

/-- Delete all occurrences of one entry. The original size recovers the entry count. -/
lemma restore {α : Type} [DecidableEq α] (x : α) (s : Multiset α) {n : ℕ} (h : s.card = n) :
    Multiset.replicate (n - (s.filter (· ≠ x)).card) x + s.filter (· ≠ x) = s := by
  have e := Multiset.filter_add_not (fun z => z = x) s
  rw [Multiset.filter_eq'] at e
  have hc := congrArg Multiset.card e
  rw [Multiset.card_add, Multiset.card_replicate, h] at hc
  change s.count x + (s.filter (· ≠ x)).card = n at hc
  rw [show n - (s.filter (· ≠ x)).card = s.count x by omega]
  exact e

lemma deleted_zero (P : Multiset (Multiset ℕ)) :
    (P.filter (· ≠ 0)).join = P.join := by
  induction P using Multiset.induction with
  | empty => simp
  | cons s P ih => by_cases hs : s = 0 <;> simp [hs, ih]

lemma clear_padding {α : Type} [DecidableEq α] (u : α) (n : ℕ) :
    (Multiset.replicate n u).filter (· ≠ u) = 0 := by
  ext x
  by_cases e : x = u <;> simp [Multiset.mem_replicate, e]

lemma recover {k b u : ℕ} {xs : List ℕ} {P : Multiset (Multiset ℕ)}
    (hp : P ∈ equalPartitions xs k b) :
    let R := (P.map (Multiset.filter (· ≠ u))).filter (· ≠ 0)
    (Multiset.replicate (k - R.card) 0 + R).map
      (fun s : Multiset ℕ => Multiset.replicate (b - s.card) u + s) = P := by
  obtain ⟨hc, hs, _⟩ := rectangular.mp hp
  dsimp only
  rw [restore 0 _ (by simpa using hc), Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id P]
  exact Multiset.map_congr rfl fun s h => restore u s (hs s h)

lemma cap_card {P : Multiset (Multiset ℕ)} {b : ℕ} (h : ∀ s ∈ P, s.card = b) :
    P.join.card = P.card * b := by
  have e : P.map Multiset.card = P.map (fun _ => b) :=
    Multiset.map_congr rfl h
  rw [Multiset.card_join, e, Multiset.map_const']
  simp

/-- Deleting all copies of u and all empty blocks leaves only two upper bounds,
and conversely every partition within those bounds can be padded uniquely. -/
lemma project (xs : List ℕ) (u k b : ℕ) (hl : xs.length = k*b) :
    let X := (xs : Multiset ℕ).filter (· ≠ u)
    let cut := fun P : Multiset (Multiset ℕ) =>
      (P.map (Multiset.filter (· ≠ u))).filter (· ≠ 0)
    let F := (equalPartitions xs k b).image cut
    F.card = countPartitions xs k b ∧
      ∀ R, R ∈ F ↔ R.join = X ∧ R.card ≤ k ∧ ∀ s ∈ R, 0 < s.card ∧ s.card ≤ b := by
  intro X cut F
  refine ⟨Finset.card_image_of_injOn ?_, ?_⟩
  · intro P hp Q hq e
    have left := recover (u := u) hp
    have right := recover (u := u) hq
    let fill := fun R : Multiset (Multiset ℕ) =>
      (Multiset.replicate (k - R.card) 0 + R).map
        (fun s : Multiset ℕ => Multiset.replicate (b - s.card) u + s)
    exact left.symm.trans ((congrArg fill e).trans right)
  intro R
  constructor
  · intro hr
    obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hc, hs, hj⟩ := rectangular.mp hp
    refine ⟨?_, ?_, ?_⟩
    · unfold cut X
      rw [deleted_zero, ← Multiset.filter_join, hj]
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        (by rw [Multiset.card_map, hc])
    · intro s h
      obtain ⟨hm,ne⟩ := Multiset.mem_filter.mp h
      obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨Multiset.card_pos.mpr ne, (Multiset.card_le_card
        (Multiset.filter_le _ _)).trans_eq (hs _ ht)⟩
  · rintro ⟨hj,hc,hs⟩
    let S := Multiset.replicate (k - R.card) 0 + R
    let pad := fun s : Multiset ℕ => Multiset.replicate (b - s.card) u + s
    let P := S.map pad
    have sk : S.card = k := by
      simp only [S, Multiset.card_add, Multiset.card_replicate]
      omega
    have pk : P.card = k := by rw [show P = _ from rfl, Multiset.card_map, sk]
    have sr : S.filter (· ≠ 0) = R := by
      rw [show S = Multiset.replicate (k - R.card) 0 + R from rfl,
        Multiset.filter_add, clear_padding, zero_add]
      exact Multiset.filter_eq_self.mpr fun s h => Multiset.card_pos.mp (hs s h).1
    have sj : S.join = X := by rw [← deleted_zero, sr, hj]
    have bd (s : Multiset ℕ) (h : s ∈ S) : s.card ≤ b := by
      rcases Multiset.mem_add.mp h with e|e
      · rw [(Multiset.mem_replicate.mp e).2, Multiset.card_zero]
        exact Nat.zero_le _
      · exact (hs s e).2
    have sizes : ∀ s ∈ P, s.card = b := by
      intro t ht
      obtain ⟨s,h,rfl⟩ := Multiset.mem_map.mp ht
      unfold pad
      rw [Multiset.card_add, Multiset.card_replicate, Nat.sub_add_cancel (bd s h)]
    have trim : P.map (Multiset.filter (· ≠ u)) = S := by
      unfold P
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id S]
      apply Multiset.map_congr rfl
      intro s h
      change (pad s).filter (· ≠ u) = s
      unfold pad
      rw [Multiset.filter_add, clear_padding, zero_add]
      apply Multiset.filter_eq_self.mpr
      intro x hx
      have m := Multiset.mem_join.mpr ⟨s,h,hx⟩
      rw [sj] at m
      exact (Multiset.mem_filter.mp m).2
    have eq : P.join = (xs : Multiset ℕ) := by
      have hp := restore u P.join ((cap_card sizes).trans (congrArg (· * b) pk))
      have hx := restore u (xs : Multiset ℕ) (by simpa using hl : (xs : Multiset ℕ).card = k * b)
      rw [Multiset.filter_join, trim, sj] at hp
      exact hp.symm.trans hx
    refine Finset.mem_image.mpr ⟨P, rectangular.mpr ⟨pk,sizes,eq⟩, ?_⟩
    unfold cut
    rw [trim, sr]

lemma parts_le {R : Multiset (Multiset ℕ)} (h : ∀ s ∈ R, 0 < s.card) :
    R.card ≤ R.join.card := by
  induction R using Multiset.induction with
  | empty => simp
  | cons s R ih =>
    have hs := h s (by simp)
    have hr := ih fun t ht => h t (by simp [ht])
    rw [Multiset.card_cons, Multiset.join_cons, Multiset.card_add]
    omega

lemma cancel_square (xs : List ℕ) {n m : ℕ} (hm : n < m)
    (hl : xs.length = n*m) (u : ℕ)
    (h : let X := (xs : Multiset ℕ).filter (· ≠ u)
         ∀ A B : Finset (Multiset (Multiset ℕ)),
         (∀ P, P ∈ A ↔ P.join = X ∧ P.card ≤ n ∧
           (∀ s ∈ P, 0 < s.card ∧ s.card ≤ m) ∧ (∃ s ∈ P, n < s.card)) →
         (∀ P, P ∈ B ↔ P.join = X ∧ P.card ≤ m ∧
           (∀ s ∈ P, 0 < s.card ∧ s.card ≤ n) ∧ n < P.card) →
         A.card ≤ B.card) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  let X := (xs : Multiset ℕ).filter (· ≠ u)
  let cut := fun P : Multiset (Multiset ℕ) =>
    (P.map (Multiset.filter (· ≠ u))).filter (· ≠ 0)
  let L := (equalPartitions xs n m).image cut
  let R := (equalPartitions xs m n).image cut
  obtain ⟨lc, lm⟩ := project xs u n m hl
  obtain ⟨rc, rm⟩ := project xs u m n (hl.trans (Nat.mul_comm n m))
  rw [← lc, ← rc]
  change L.card ≤ R.card
  have compare : (L \ R).card ≤ (R \ L).card := by
    apply h
    · intro P
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨l,r⟩
        obtain ⟨hj,hc,hs⟩ := (lm P).mp l
        refine ⟨hj,hc,hs,?_⟩
        by_contra! bounded
        exact r ((rm P).mpr ⟨hj,hc.trans hm.le,fun s hs' => ⟨(hs s hs').1, bounded s hs'⟩⟩)
      · rintro ⟨hj,hc,hs,s,mem,hbig⟩
        exact ⟨(lm P).mpr ⟨hj,hc,hs⟩, fun hr => hbig.not_ge (((rm P).mp hr).2.2 s mem).2⟩
    · intro P
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨r,l⟩
        obtain ⟨hj,hc,hs⟩ := (rm P).mp r
        refine ⟨hj,hc,hs,?_⟩
        by_contra! bounded
        exact l ((lm P).mpr ⟨hj,bounded,fun s hs' =>
          ⟨(hs s hs').1, (hs s hs').2.trans hm.le⟩⟩)
      · rintro ⟨hj,hc,hs,big⟩
        exact ⟨(rm P).mpr ⟨hj,hc,hs⟩,fun hl' => big.not_ge ((lm P).mp hl').2.1⟩
  have left := Finset.card_sdiff_add_card_inter L R
  have right := Finset.card_sdiff_add_card_inter R L
  rw [Finset.inter_comm R L] at right
  omega

/-- The deletion incidence operator on a bounded multiset layer has
trivial kernel strictly below the middle. Swap two occurrences to pass
to the preceding layer, then all the summands of one equation coincide. -/
lemma layer (k : ℕ) (X : Multiset ℕ) (f : Multiset ℕ → ℚ)
    (room : 2*k < X.card)
    (eqs : ∀ T ≤ X, T.card = k+1 → (T.map (fun x => f (T.erase x))).sum = 0)
    (S : Multiset ℕ) (hs : S ≤ X) (size : S.card = k) : f S = 0 := by
  induction k generalizing X f S with
  | zero =>
    have hpos : 0 < X.card := by omega
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have e := eqs {x} (Multiset.singleton_le.mpr hx) (by simp)
    rw [Multiset.card_eq_zero.mp size]
    simpa using e
  | succ k ih =>
    obtain ⟨U,hu⟩ := Multiset.le_iff_exists_add.mp hs
    have hpos : 0 < U.card := by rw [hu,Multiset.card_add] at room; omega
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem hx
    have xeq : X = x ::ₘ (S + D) := by rw [hu, Multiset.add_cons]
    have big : x ::ₘ S ≤ X := by
      rw [xeq,Multiset.cons_le_cons_iff]
      exact Multiset.le_iff_exists_add.mpr ⟨D,rfl⟩
    have c := eqs (x ::ₘ S) big (by simp [size])
    have all (y : ℕ) (hy : y ∈ x ::ₘ S) : f ((x ::ₘ S).erase y) = f S := by
      rcases Multiset.mem_cons.mp hy with rfl|hy
      · rw [Multiset.erase_cons_head]
      rw [Multiset.erase_cons_tail_of_mem hy]
      let R := S.erase y
      let Y := R + D
      have decomp : X = x ::ₘ y ::ₘ Y := by
        unfold Y R
        rw [← Multiset.cons_add, Multiset.cons_erase hy, ← xeq]
      let g := fun W : Multiset ℕ => f (x ::ₘ W) - f (y ::ₘ W)
      have vanish : g R = 0 := by
        apply ih Y g (by rw [decomp, Multiset.card_cons, Multiset.card_cons] at room; omega)
        · intro T ht st
          have sx : x ::ₘ T ≤ X := by
            rw [decomp, Multiset.cons_le_cons_iff]
            exact ht.trans (Multiset.le_cons_self _ _)
          have sy : y ::ₘ T ≤ X := by
            rw [decomp]
            exact ((Multiset.cons_le_cons_iff _).mpr ht).trans (Multiset.le_cons_self _ _)
          have eq (z : ℕ) (hz : z ::ₘ T ≤ X) :
              f T + (T.map (fun a => f (z ::ₘ T.erase a))).sum = 0 := by
            have hz' := eqs _ hz (by rw [Multiset.card_cons,st])
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head] at hz'
            have e : T.map (fun a => f ((z ::ₘ T).erase a)) =
                T.map (fun a => f (z ::ₘ T.erase a)) :=
              Multiset.map_congr rfl fun a h => by rw [Multiset.erase_cons_tail_of_mem h]
            rw [e] at hz'
            exact hz'
          unfold g
          rw [Multiset.sum_map_sub]
          exact sub_eq_zero.mpr (add_left_cancel ((eq x sx).trans (eq y sy).symm))
        · exact Multiset.le_iff_exists_add.mpr ⟨D,rfl⟩
        · rw [show R = S.erase y from rfl, Multiset.card_erase_of_mem hy, size]
          rfl
      unfold g R at vanish
      rw [Multiset.cons_erase hy] at vanish
      exact sub_eq_zero.mp vanish
    have same : (x ::ₘ S).map (fun y => f ((x ::ₘ S).erase y)) =
        (x ::ₘ S).map (fun _ => f S) := Multiset.map_congr rfl all
    rw [same, Multiset.map_const', Multiset.sum_replicate, Multiset.card_cons, nsmul_eq_mul] at c
    exact (mul_eq_zero.mp c).resolve_left (by positivity)

/-- Simultaneous one-letter deletions in all blocks commute. Keeping
multiplicities lets us take a linear combination without ordering rows. -/
lemma simultaneous :
    ∃ G : Multiset (Multiset ℕ) → Multiset (Multiset (Multiset ℕ)),
      G 0 = {0} ∧ ∀ s R, G (s ::ₘ R) =
        s.bind (fun x => (G R).map (fun Q => s.erase x ::ₘ Q)) := by
  let op := fun (s : Multiset ℕ) (D : Multiset (Multiset (Multiset ℕ))) =>
    s.bind (fun x => D.map (fun Q => s.erase x ::ₘ Q))
  let F : List (Multiset ℕ) → Multiset (Multiset (Multiset ℕ)) :=
    List.rec (motive := fun _ => _) {0} (fun s _ D => op s D)
  have step (s L) : F (s :: L) = op s (F L) := rfl
  have swap (s t D) : op s (op t D) = op t (op s D) := by
    unfold op
    simp_rw [Multiset.map_bind, Multiset.map_map]
    rw [Multiset.bind_bind]
    refine Multiset.bind_congr fun y _ => Multiset.bind_congr fun x _ =>
      Multiset.map_congr rfl fun Q _ => ?_
    exact Multiset.cons_swap _ _ _
  have well {A B} (h : List.Perm A B) : F A = F B := by
    induction h with
    | nil => rfl
    | cons x _ ih => rw [step, step, ih]
    | swap x y l => exact swap _ _ _
    | trans _ _ i j => exact i.trans j
  refine ⟨fun P => F P.toList, by simp only [Multiset.toList_zero]; rfl, ?_⟩
  intro s R
  change F (s ::ₘ R).toList = F (s :: R.toList)
  refine well (A := (s ::ₘ R).toList) (B := s :: R.toList) ?_
  apply Multiset.coe_eq_coe.mp
  change ((s ::ₘ R).toList : Multiset (Multiset ℕ)) = s ::ₘ (R.toList : Multiset (Multiset ℕ))
  simp only [Multiset.coe_toList]

lemma deletion_expansion {G : Multiset (Multiset ℕ) → Multiset (Multiset (Multiset ℕ))}
    (step : ∀ s R, G (s ::ₘ R) = s.bind (fun x => (G R).map (fun Q => s.erase x ::ₘ Q)))
    (f : Multiset (Multiset ℕ) → ℚ) (s : Multiset ℕ) (R : Multiset (Multiset ℕ)) :
    ((G (s ::ₘ R)).map f).sum =
      (s.map (fun x => ((G R).map (fun Q => f (s.erase x ::ₘ Q))).sum)).sum := by
  rw [step, Multiset.map_bind, Multiset.sum_bind]
  simp only [Multiset.map_map,Function.comp_def]

lemma sub_size {X Y : Multiset ℕ} (h : Y ≤ X) :
    (X - Y).card + Y.card = X.card := by
  rw [← Multiset.card_add, tsub_add_cancel_of_le h]

lemma row_le {s t X : Multiset ℕ} (h : s + t ≤ X) : s ≤ X :=
  (Multiset.le_iff_exists_add.mpr ⟨t,rfl⟩).trans h

/-- Apply the incidence lemma one row at a time. Even when all the other
rows have been extended, there is still room to apply it to this row. -/
lemma many_rows {G : Multiset (Multiset ℕ) → Multiset (Multiset (Multiset ℕ))}
    (zero : G 0 = {0})
    (step : ∀ s R, G (s ::ₘ R) = s.bind (fun x => (G R).map (fun Q => s.erase x ::ₘ Q)))
    {n : ℕ} (X : Multiset ℕ) (f : Multiset (Multiset ℕ) → ℚ)
    (R : Multiset (Multiset ℕ)) (sub : R.join ≤ X)
    (sizes : ∀ s ∈ R, 0 < s.card ∧ s.card < n) (room : 2*R.join.card < X.card)
    (eqs : ∀ M : Multiset (Multiset ℕ), M.join ≤ X → M.join.card = R.join.card + M.card →
      M.card = R.card → (∀ t ∈ M, 1 < t.card ∧ t.card ≤ n) →
      ((G M).map f).sum = 0) : f R = 0 := by
  induction R using Multiset.induction generalizing X f with
  | empty =>
    have e := eqs 0 (by simp) (by simp) rfl (by simp)
    simpa [zero] using e
  | cons s R ih =>
    rw [Multiset.join_cons] at sub
    rw [Multiset.join_cons, Multiset.card_add] at room
    have hs := sizes s (by simp)
    have hr (t) (h : t ∈ R) := sizes t (by simp [h])
    have nr := parts_le (R := R) fun t h => (hr t h).1
    have sx : s ≤ X := row_le sub
    have xs := sub_size sx
    apply ih (X - s) (fun Q => f (s ::ₘ Q))
    · rw [le_tsub_iff_right sx,add_comm]
      exact sub
    · exact hr
    · omega
    intro M hM hsz hnum hr'
    have both : M.join + s ≤ X := (le_tsub_iff_right sx).mp hM
    have mx := row_le both
    have xm := sub_size mx
    let g := fun t : Multiset ℕ => ((G M).map (fun Q => f (t ::ₘ Q))).sum
    refine layer s.card (X - M.join) g (by omega) ?_ s ?_ rfl
    · intro t ht size
      have ok : (t ::ₘ M).join ≤ X := by
        rw [Multiset.join_cons]
        exact (le_tsub_iff_right mx).mp ht
      have e := eqs (t ::ₘ M) ok (by
        rw [Multiset.join_cons, Multiset.card_add, Multiset.join_cons,
          Multiset.card_add, Multiset.card_cons]
        omega) (by simp [hnum]) (by
          intro u hu
          rcases Multiset.mem_cons.mp hu with rfl|e
          · omega
          · exact hr' u e)
      rw [deletion_expansion step] at e
      exact e
    · rw [le_tsub_iff_right mx, add_comm]
      exact both

/-- Transfer a family of deletion sums to a cardinality inequality by
taking the rank of the corresponding incidence map. -/
lemma rank_transfer {α β γ : Type} (A : Finset α) (B : Finset β)
    (D : β → Multiset γ) (decode : γ → α)
    (detect : ∀ F : γ → ℚ, (∀ c d, decode c = decode d → F c = F d) →
      (∀ b ∈ B, ((D b).map F).sum = 0) →
      ∀ a ∈ A, ∃ t, decode t = a ∧ F t = 0) : A.card ≤ B.card := by
  classical
  let eval (w : A → ℚ) (t : γ) : ℚ := if h : decode t ∈ A then w ⟨decode t,h⟩ else 0
  let transfer : (A → ℚ) →ₗ[ℚ] (B → ℚ) := {
    toFun := fun w b => ((D b).map (eval w)).sum
    map_add' := by
      intro w v
      funext b
      have e : eval (w + v) = fun t => eval w t + eval v t := by
        funext t
        by_cases h : decode t ∈ A <;> simp [eval,h]
      simp only [e,Multiset.sum_map_add, Pi.add_apply]
    map_smul' := by
      intro c w
      funext b
      have e : eval (c • w) = fun t => c * eval w t := by
        funext t
        by_cases h : decode t ∈ A <;> simp [eval,h]
      change ((D b).map (eval (c • w))).sum = c * ((D b).map (eval w)).sum
      rw [e]
      induction D b using Multiset.induction with
      | empty => simp
      | cons x M ih => simp [ih,mul_add]
  }
  have inj : Function.Injective transfer := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have eq (b) (h : b ∈ B) : ((D b).map (eval w)).sum = 0 := congrFun hw ⟨b,h⟩
    funext a
    have sym (x y : γ) (h : decode x = decode y) : eval w x = eval w y := by
      simp only [eval,h]
    obtain ⟨t,ht,he⟩ := detect (eval w) sym eq a a.property
    simpa [eval,ht] using he
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

/-- The only admissible remainder with a row of size n and total size
at most n is a single such row. Replace it by n singleton rows. No other
remainder has that many rows, so this recoding is reversible. -/
lemma encode {n : ℕ} (R : Multiset (Multiset ℕ)) (hr : R.card < n)
    (pos : ∀ s ∈ R, 0 < s.card) (le : R.join.card ≤ n) :
    ∃ T : Multiset (Multiset ℕ), T.join = R.join ∧
      (∀ s ∈ T, 0 < s.card ∧ s.card < n) ∧
      (if T.card = n then ({T.join} : Multiset (Multiset ℕ)) else T) = R := by
  by_cases small : ∀ s ∈ R, s.card < n
  · exact ⟨R,rfl,fun s h => ⟨pos s h,small s h⟩,if_neg hr.ne⟩
  push Not at small
  obtain ⟨s,hs,large⟩ := small
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hs
  rw [Multiset.join_cons, Multiset.card_add] at le
  have rest := parts_le (R := W) fun t h => pos t (by simp [h])
  have z : W = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [Multiset.card_cons] at hr
  have size : s.card = n := by omega
  let T := s.map (fun x => ({x} : Multiset ℕ))
  have jt : T.join = s := Multiset.sum_map_singleton s
  have ct : T.card = n := by simp [T,size]
  refine ⟨T,by simp [jt,z],?_,?_⟩
  · intro t h
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h
    rw [Multiset.card_singleton]
    omega
  · rw [if_pos ct,jt,z]
    rfl

/-- Add singletons to any set of extended rows to restore the missing
labels. The number of rows becomes exactly the size of the long block. -/
lemma singleton_fill {X : Multiset ℕ} {n m a : ℕ} (hn : 0 < n) (ha : n < a)
    (ham : a ≤ m) (M : Multiset (Multiset ℕ)) (sub : M.join ≤ X)
    (size : M.join.card + a = X.card + M.card)
    (caps : ∀ s ∈ M, 1 < s.card ∧ s.card ≤ n) :
    ∃ Q : Multiset (Multiset ℕ), (Q.join = X ∧ Q.card ≤ m ∧
       (∀ s ∈ Q, 0 < s.card ∧ s.card ≤ n) ∧ n < Q.card) ∧
       Q.filter (fun s => 1 < s.card) = M := by
  let U := (X - M.join).map (fun x => ({x} : Multiset ℕ))
  have ju : U.join = X - M.join := Multiset.sum_map_singleton _
  have count : (U + M).card = a := by
    have := sub_size sub
    rw [Multiset.card_add,show U.card = (X - M.join).card from Multiset.card_map _ _]
    omega
  have ones (s) (h : s ∈ U) : s.card = 1 := by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h
    exact Multiset.card_singleton _
  refine ⟨U + M,⟨by rw [Multiset.join_add,ju,tsub_add_cancel_of_le sub],
    count.trans_le ham,?_,ha.trans_eq count.symm⟩,?_⟩
  · intro s h
    rcases Multiset.mem_add.mp h with e|e
    · rw [ones s e]
      omega
    · exact ⟨lt_trans Nat.zero_lt_one (caps s e).1,(caps s e).2⟩
  · rw [Multiset.filter_add]
    have z : U.filter (fun s => 1 < s.card) = 0 :=
      Multiset.filter_eq_nil.mpr fun s h => by rw [ones s h]; omega
    rw [z,zero_add]
    exact Multiset.filter_eq_self.mpr fun s h => (caps s h).1

lemma one_long {n m : ℕ} (hn : 0 < n) (X : Multiset ℕ)
    (bound : X.card ≤ 2*n+1) (A B : Finset (Multiset (Multiset ℕ)))
    (ha : ∀ P, P ∈ A ↔ P.join = X ∧ P.card ≤ n ∧
       (∀ s ∈ P, 0 < s.card ∧ s.card ≤ m) ∧ (∃ s ∈ P, n < s.card))
    (hb : ∀ P, P ∈ B ↔ P.join = X ∧ P.card ≤ m ∧
       (∀ s ∈ P, 0 < s.card ∧ s.card ≤ n) ∧ n < P.card) :
    A.card ≤ B.card := by
  obtain ⟨G,zero,step⟩ := simultaneous
  let D (P : Multiset (Multiset ℕ)) := G (P.filter (fun s => 1 < s.card))
  let decode (T : Multiset (Multiset ℕ)) :=
    (X - T.join) ::ₘ (if T.card = n then ({T.join} : Multiset (Multiset ℕ)) else T)
  apply rank_transfer A B D decode
  intro F _ hF P hP
  obtain ⟨hj,hc,hs,s,mem,large⟩ := (ha P).mp hP
  have limit := (hs s mem).2
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem mem
  rw [Multiset.card_cons] at hc
  rw [Multiset.join_cons] at hj
  have mass := congrArg Multiset.card hj
  rw [Multiset.card_add] at mass
  obtain ⟨T,tj,ts,tc⟩ :=
    encode R (by omega : R.card < n) (fun t h => (hs t (by simp [h])).1) (by omega)
  refine ⟨T, ?_, ?_⟩
  · unfold decode
    rw [tc,tj,← hj,add_tsub_cancel_right]
  · have fit : T.join ≤ X := by
      rw [tj,← hj,add_comm]
      exact Multiset.le_iff_exists_add.mpr ⟨s,rfl⟩
    have size := congrArg Multiset.card tj
    apply many_rows zero step X F T fit ts (by omega)
    intro M hM hsz _ hcaps
    obtain ⟨Q,hQ,e⟩ := singleton_fill hn large limit M hM (by omega) hcaps
    have vanish := hF Q ((hb Q).mpr hQ)
    unfold D at vanish
    rw [e] at vanish
    exact vanish

lemma two_split {α : Type} {M : Multiset α} (size : 0 < M.card) :
    ∃ x R, M = x ::ₘ R := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp size
  exact ⟨x,Multiset.exists_cons_of_mem hx⟩

/-- A symmetric function of a half of X is detected by summing it over
all transversals of each perfect matching of X. Fixing one pair descends
to a smaller perfect matching. Three choices of that pair then suffice. -/
lemma matching_detection {G : Multiset (Multiset ℕ) → Multiset (Multiset (Multiset ℕ))}
    (zero : G 0 = {0})
    (step : ∀ s R, G (s ::ₘ R) = s.bind (fun x => (G R).map (fun Q => s.erase x ::ₘ Q)))
    (m : ℕ) (X : Multiset ℕ) (size : X.card = 2*m) (F : Multiset ℕ → ℚ)
    (sym : ∀ A B, A+B = X → A.card = m → F A = F B)
    (eqs : ∀ P : Multiset (Multiset ℕ), P.join = X → (∀ s ∈ P, s.card = 2) →
      ((G P).map (fun Q => F Q.join)).sum = 0)
    (A B : Multiset ℕ) (hj : A+B = X) (ha : A.card = m) : F A = 0 := by
  induction m generalizing X F A B with
  | zero =>
    have e := eqs 0 (by rw [Multiset.join_zero]; exact (Multiset.card_eq_zero.mp size).symm)
      (by simp)
    rw [Multiset.card_eq_zero.mp ha]
    simpa [zero] using e
  | succ m ih =>
    have sums (x y : ℕ) (R S : Multiset ℕ) (hr : R.card = m)
        (eq : (x ::ₘ R) + (y ::ₘ S) = X) :
        F (x ::ₘ R) + F (y ::ₘ R) = 0 := by
      let g (L : Multiset ℕ) := F (x ::ₘ L) + F (y ::ₘ L)
      rw [Multiset.cons_add,Multiset.add_cons] at eq
      have total := congrArg Multiset.card eq
      rw [Multiset.card_cons, Multiset.card_cons, size] at total
      apply ih (R + S) (by omega) g _ _ R S rfl hr
      · intro U V huv hu
        have a := sym (x ::ₘ U) (y ::ₘ V) (by
          rw [Multiset.cons_add,Multiset.add_cons,huv,eq]) (by simp [hu])
        have b := sym (y ::ₘ U) (x ::ₘ V) (by
          rw [Multiset.cons_add,Multiset.add_cons,Multiset.cons_swap,huv,eq]) (by simp [hu])
        unfold g
        rw [a,b,add_comm]
      · intro P hp hrows
        let pair : Multiset ℕ := x ::ₘ y ::ₘ 0
        have e := eqs (pair ::ₘ P) (by
          unfold pair
          rw [Multiset.join_cons,hp,Multiset.cons_add,Multiset.cons_add,zero_add,eq]) (by
            intro s h
            rcases Multiset.mem_cons.mp h with rfl|hs
            · simp [pair]
            · exact hrows s hs)
        rw [deletion_expansion step] at e
        have ey : pair.erase y = x ::ₘ 0 := by
          unfold pair
          rw [Multiset.erase_cons_tail_of_mem (by simp : y ∈ (y ::ₘ (0 : Multiset ℕ))),
            Multiset.erase_cons_head]
        have ex : pair.erase x = y ::ₘ 0 := Multiset.erase_cons_head _ _
        conv_lhs at e => arg 1; arg 2; unfold pair
        simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
          add_zero,ex,ey,Multiset.join_cons,Multiset.cons_add,zero_add] at e
        unfold g
        rw [Multiset.sum_map_add, add_comm]
        exact e
    have sizeAB := congrArg Multiset.card hj
    rw [Multiset.card_add,ha,size] at sizeAB
    obtain ⟨x,R,rfl⟩ := two_split (M := A) (by omega)
    rw [Multiset.card_cons] at ha
    obtain ⟨y,S,rfl⟩ := two_split (M := B) (by omega)
    have h₁ := sums x y R S (by omega) hj
    rw [Multiset.card_cons] at sizeAB
    by_cases small : m = 0
    · have h₂ := sym _ _ hj (by rw [Multiset.card_cons,ha])
      have r : R = 0 := Multiset.card_eq_zero.mp (by omega)
      have s : S = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [s,← r] at h₂
      linarith
    obtain ⟨z,T,rfl⟩ := two_split (M := S) (by omega)
    have h₂ := sums x z R (y ::ₘ T) (by omega) (by
      rw [Multiset.cons_swap z y, hj])
    have h₃ := sums y z R (x ::ₘ T) (by omega) (by
      rw [Multiset.cons_add,Multiset.add_cons,Multiset.add_cons,Multiset.cons_swap z x,
        Multiset.cons_swap y x]
      rw [Multiset.cons_add,Multiset.add_cons,Multiset.add_cons] at hj
      exact hj)
    linarith

/-- The two-block inequality holds for all multiplicities. -/
lemma two_blocks {m : ℕ} (xs : List ℕ) (hl : xs.length = 2*m) :
    countPartitions xs 2 m ≤ countPartitions xs m 2 := by
  obtain ⟨G,zero,step⟩ := simultaneous
  let X := (xs : Multiset ℕ)
  let pair (s : Multiset ℕ) := s ::ₘ (X - s) ::ₘ 0
  let D := fun P => (G P).map Multiset.join
  apply rank_transfer (equalPartitions xs 2 m) (equalPartitions xs m 2) D pair
  intro F sym eqs P hp
  obtain ⟨hc,hs,hj⟩ := rectangular.mp hp
  obtain ⟨A,hA⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.card)
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hA
  rw [Multiset.card_cons] at hc
  obtain ⟨B,S,rfl⟩ := two_split (M := R) (by omega)
  rw [Multiset.card_cons] at hc
  have z : S = 0 := Multiset.card_eq_zero.mp (by omega)
  subst S
  rw [Multiset.join_cons, Multiset.join_cons, Multiset.join_zero, add_zero] at hj
  change A + B = X at hj
  have eq (s t : Multiset ℕ) (h : s + t = X) : pair s = s ::ₘ t ::ₘ 0 := by
    unfold pair
    rw [← h,add_tsub_cancel_left]
  refine ⟨A,eq A B hj,?_⟩
  · refine matching_detection zero step m X hl F ?_ ?_ A B hj
      (hs A (by simp))
    · intro s t h _
      apply sym
      rw [eq s t h,eq t s ((add_comm t s).trans h),Multiset.cons_swap]
    · intro Q j caps
      have total := cap_card caps
      rw [j, show X.card = 2*m from hl] at total
      have e := eqs Q (rectangular.mpr ⟨by omega,caps,j⟩)
      rw [show D Q = _ from rfl,Multiset.map_map] at e
      exact e

/-- One row has only one possible partition. -/
lemma one_block {m : ℕ} (xs : List ℕ) (hl : xs.length = 1*m) :
    countPartitions xs 1 m ≤ countPartitions xs m 1 := by
  have lone (P : Multiset (Multiset ℕ)) (h : P ∈ equalPartitions xs 1 m) :
      P = {(xs : Multiset ℕ)} := by
    obtain ⟨hc,_,hj⟩ := rectangular.mp h
    obtain ⟨A,hA⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.card)
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hA
    rw [Multiset.card_cons] at hc
    have z := Multiset.card_eq_zero.mp (by omega : R.card = 0)
    rw [z, Multiset.join_cons, Multiset.join_zero, add_zero] at hj
    rw [z,hj]
    rfl
  have c : countPartitions xs 1 m ≤ 1 :=
    Finset.card_le_one_iff.mpr fun {P Q} p q => (lone P p).trans (lone Q q).symm
  apply c.trans
  apply Finset.card_pos.mpr
  refine ⟨(xs : Multiset ℕ).map (fun x => ({x} : Multiset ℕ)),
    rectangular.mpr ⟨by simp [hl],?_,Multiset.sum_map_singleton _⟩⟩
  intro s h
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_singleton _

/-- Unconditional multiplicity criterion for weak Foulkes. -/
lemma abundant {n m : ℕ} (xs : List ℕ) (u : ℕ) (hn : 0 < n) (hm : n < m)
    (hl : xs.length = n*m) (hu : ((xs : Multiset ℕ).filter (· ≠ u)).card ≤ 2*n+1) :
    countPartitions xs n m ≤ countPartitions xs m n :=
  cancel_square xs hm hl u (one_long hn _ hu)

theorem main : H1 → H2 → OMA.R_mo_295408_R2.H2 := by
  intro three many n m xs hn hm hl _ _
  by_cases few : n < 3
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · exact one_block xs hl
    · exact two_blocks xs hl
  let M := (xs : Multiset ℕ)
  have nonempty : M.toFinset.Nonempty := by
    have size : M.card = n*m := hl
    have hpos : 0 < M.card := by rw [size]; exact Nat.mul_pos hn (hn.trans hm)
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨u,_,maxu⟩ := M.toFinset.exists_max_image (fun x => M.count x) nonempty
  let X := M.filter (· ≠ u)
  have split : M.count u + X.card = n*m := by
    have e := Multiset.filter_add_not (fun z => z = u) M
    rw [Multiset.filter_eq'] at e
    have c := congrArg Multiset.card e
    rw [Multiset.card_add, Multiset.card_replicate] at c
    exact c.trans (show M.card = n*m from hl)
  have bound (x : ℕ) : X.count x + X.card ≤ n*m := by
    have le : X.count x ≤ M.count u := by
      by_cases h : x ∈ M
      · exact (Multiset.le_iff_count.mp (Multiset.filter_le _ M) x).trans
          (maxu x (Multiset.mem_toFinset.mpr h))
      · have : x ∉ X := fun e => h (Multiset.mem_filter.mp e).1
        simp [this]
    omega
  by_cases small : X.card ≤ 2*n+1
  · exact abundant xs u hn hm hl small
  apply cancel_square xs hm hl u
  by_cases two : ∃ a b, ∀ x ∈ X, x = a ∨ x = b
  · exact three n m X (by omega) hm (by omega) two bound
  · exact many n m X (by omega) hm (by omega) two bound

end OMA.R_mo_295408_R2_H2_R1
