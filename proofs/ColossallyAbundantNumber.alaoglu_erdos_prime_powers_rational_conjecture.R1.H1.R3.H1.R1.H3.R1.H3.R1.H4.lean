import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices (A.submatrix id (Subtype.val : {j // P j} → n)) * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Rank ===
section
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Factor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lens.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Groups Matrix
open scoped Kronecker
variable {m n R S : Type} [CommRing R] [CommRing S]
namespace Lens
structure Pair (m R : Type) where
  N : Matrix m m R
  d : R
theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.ext {m R : Type} {x y : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R} : Eq.{1} x.N y.N → Eq.{1} x.d y.d → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.ext_iff {m R : Type} {x y : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R} : Eq.{1} x y ↔ Eq.{1} x.N y.N ∧ Eq.{1} x.d y.d := by cases x; cases y; simp
namespace Pair
def map (f : R →+* S) (P : Pair m R) : Pair m S := ⟨P.N.map f, f P.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map_N : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map f P).N (Matrix.map.{0, 0, 0, 0} P.N ⇑f) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map_d : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map f P).d (f P.d) := by intros; rfl
def sum (P : Pair m R) (Q : Pair n R) : Pair (m ⊕ n) R :=
  ⟨fromBlocks (Q.d • P.N) 0 0 (P.d • Q.N), P.d * Q.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.sum_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).N (Matrix.fromBlocks.{0, 0, 0, 0, 0} (HSMul.hSMul.{0, 0, 0} Q.d P.N) 0 0 (HSMul.hSMul.{0, 0, 0} P.d Q.N)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.sum_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
def tens (P : Pair m R) (Q : Pair n R) : Pair (m × n) R :=
  ⟨P.N ⊗ₖ Q.N, P.d * Q.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.tens_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.tens_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).N (Matrix.kroneckerMap.{0, 0, 0, 0, 0, 0, 0} (fun x1 x2 => HMul.hMul.{0, 0, 0} x1 x2) P.N Q.N) := by intros; rfl
def image [Fintype m] (P : Pair m R) (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    Pair n R :=
  ⟨f * P.N * s, b * P.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.image_N : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).N (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} f P.N) s) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.image_d : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).d (HMul.hMul.{0, 0, 0} b P.d) := by intros; rfl
@[simp]
lemma map_sum (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.sum Q).map f = (P.map f).sum (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _)
  ext (i|i) (j|j) <;> first | exact _root_.map_mul f _ _ | exact _root_.map_zero f
@[simp]
lemma map_tens (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.tens Q).map f = (P.map f).tens (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _); ext; exact _root_.map_mul f _ _
@[simp]
lemma map_image [Fintype m] (g : R →+* S) (P : Pair m R)
    (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    (P.image f s b).map g = (P.map g).image (f.map g) (s.map g) (g b) := by
  refine Pair.ext ?_ (_root_.map_mul g _ _)
  simp only [map_N, image_N, Matrix.map_mul]
variable [DecidableEq m] [DecidableEq n]
def pure : Pair m R := ⟨1, 1⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure_N {m R : Type} [CommRing R] [DecidableEq m] : (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure (m := m) (R := R)).N = 1 := rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure_d {m R : Type} [CommRing R] [DecidableEq m] : (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure (m := m) (R := R)).d = 1 := rfl
@[simp]
lemma map_pure (f : R →+* S) :
    (pure (m := m)).map f = pure :=
  Pair.ext (Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)) (_root_.map_one f)
@[simp]
lemma sum_pure : (pure (m := m) (R := R)).sum (pure (m := n)) = pure := by
  apply Pair.ext <;> simp [fromBlocks_one]
@[simp]
lemma tens_pure : (pure (m := m) (R := R)).tens (pure (m := n)) = pure := by
  apply Pair.ext <;> simp
variable [Fintype m] [Fintype n]
def dual (P : Pair m R) : Pair m R :=
  ⟨P.d • P.N.adjugateᵀ, P.N.det⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.dual_d : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} P.dual.d (Matrix.det.{0, 0} P.N) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.dual_N : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} P.dual.N (HSMul.hSMul.{0, 0, 0} P.d (Matrix.transpose.{0, 0, 0} (Matrix.adjugate.{0, 0} P.N))) := by intros; rfl
@[simp]
lemma dual_pure : (pure (m := m) (R := R)).dual = pure := by
  apply Pair.ext <;> simp
@[simp]
lemma map_dual (f : R →+* S) (P : Pair m R) : P.dual.map f = (P.map f).dual := by
  refine Pair.ext ?_ (f.map_det _)
  simp only [map_N, dual_N, map_d]
  rw [Matrix.map_smul' _ _ _ (_root_.map_mul f)]
  exact congrArg (fun x => f P.d • xᵀ) (f.map_adjugate _)
end Pair
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
structure Along (g : GL m R) (c : R) (P P' : Pair m R) : Prop where
  N : P'.N = c • (g.val * P.N)
  d : P'.d = c * P.d
variable {P P' : Pair m R} {Q Q' : Pair n R}
variable {g : GL m R} {h : GL n R} {c c' : R}
lemma Along.rfl : Along 1 1 P P := ⟨by simp, by simp⟩
lemma Along.comp {P'' : Pair m R} {g' : GL m R}
    (a : Along g' c' P' P'') (b : Along g c P P') :
    Along (g' * g) (c' * c) P P'' where
  N := by rw [a.N, b.N, mul_smul_comm, Units.val_mul, mul_assoc, mul_smul]
  d := by rw [a.d, b.d, mul_assoc]
lemma Along.map (a : Along g c P P') (f : R →+* S) :
    Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    rfl
  d := by rw [Pair.map_d, a.d, _root_.map_mul]; rfl
lemma Along.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f)) : Along g c P P' where
  N := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    exact a.N
  d := hf (a.d.trans (_root_.map_mul f _ _).symm)
lemma Along.sum (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glSum (g, h)) (c * c') (P.sum Q) (P'.sum Q') where
  N := by
    simp only [Pair.sum_N, a.N, b.N, a.d, b.d, glSum_val, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, fromBlocks_smul, smul_zero, mul_smul_comm, smul_smul]
    rw [mul_comm (c' * _) c, ← mul_assoc, mul_right_comm c P.d]
  d := by rw [Pair.sum_d, a.d, b.d, Pair.sum_d, mul_mul_mul_comm]
lemma Along.tens (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glTens (g, h)) (c * c') (P.tens Q) (P'.tens Q') where
  N := by
    rw [Pair.tens_N, Pair.tens_N, a.N, b.N, glTens_val, ← mul_kronecker_mul,
        smul_kronecker, kronecker_smul, mul_smul]
  d := by rw [Pair.tens_d, a.d, b.d, Pair.tens_d, mul_mul_mul_comm]
lemma Along.image (a : Along g c P P') {f f' : Matrix n m R} (s : Matrix m n R) (b : R)
    (hf : f' * g.val = h.val * f) :
    Along h c (P.image f s b) (P'.image f' s b) where
  N := by
    rw [Pair.image_N, Pair.image_N, a.N, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hf, Matrix.mul_assoc h.val, Matrix.mul_assoc]
  d := by rw [Pair.image_d, Pair.image_d, a.d, mul_left_comm]
lemma Along.dual (a : Along g c P P') :
    Along (glDual g) (c • g.val).det P.dual P'.dual where
  N := by
    have : c • (c • g.val).adjugate = (c • g.val).det • (g⁻¹).val := by
      apply g.isUnit.mul_left_cancel
      rw [Matrix.mul_smul, ← Matrix.smul_mul, mul_adjugate, Matrix.mul_smul, Units.mul_inv]
    rw [Pair.dual_N, Pair.dual_N, a.d, a.N, ← Matrix.smul_mul,
      adjugate_mul_distrib, transpose_mul, mul_comm c P.d, mul_smul, ← Matrix.smul_mul,
      ← transpose_smul, this, transpose_smul, Matrix.smul_mul, smul_comm, Matrix.mul_smul]
    rfl
  d := by rw [Pair.dual_d, Pair.dual_d, a.N, ← Matrix.smul_mul, det_mul]
structure Focused (P : Pair m R) : Prop where
  N : P.N = P.d • (1 : Matrix m m R)
  d : P.d ≠ 0
omit [Fintype m] in
lemma Focused.map (a : Focused P) (f : R →+* S) (hf : f P.d ≠ 0) : Focused (P.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f),
        Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
    rfl
  d := hf
lemma focused_iff : Focused P ↔ ∃ c : R, c ≠ 0 ∧ Along 1 c .pure P := by
  constructor
  · exact fun a => ⟨_, a.d, by simpa using a.N, by simp⟩
  rintro ⟨c, hc, a⟩
  have : P.d = c := by simpa using a.d
  subst c
  exact ⟨by simpa using a.N, hc⟩
variable [NoZeroDivisors R]
lemma Focused.sum (a : Focused P) (b : Focused Q) : Focused (P.sum Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glSum ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glSum
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.sum_pure] using a.sum b⟩
lemma Focused.tens (a : Focused P) (b : Focused Q) : Focused (P.tens Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glTens ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glTens
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.tens_pure] using a.tens b⟩
omit [Fintype n] in
lemma Focused.image (a : Focused P) {f : Matrix n m R} {s : Matrix m n R} {b : R}
    (hb : b ≠ 0) (hf : f * s = b • (1 : Matrix n n R)) :
    Focused (P.image f s b) where
  N := by
    rw [Pair.image_N, Pair.image_d, a.N, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hf, smul_smul, mul_comm]
  d := mul_ne_zero hb a.d
variable [Nontrivial R]
lemma det_smul_ne_zero (g : GL m R) (hc : c ≠ 0) : (c • g.val).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
lemma Focused.dual (a : Focused P) : Focused P.dual := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  exact ⟨_, det_smul_ne_zero (1 : GL m R) hc, by simpa using a.dual⟩
end Lens
namespace Lens
open MvPolynomial
variable {u v : Type} {K : IntermediateField ℚ ℂ} {I : Type*}
def beval (x : u → R) : MvPolynomial u ℤ →+* R := eval₂Hom (Int.castRingHom _) x
def reval (K : IntermediateField ℚ ℂ) (x : u → ℂ) :
    MvPolynomial u K →+* ℂ := eval₂Hom (algebraMap K ℂ) x
lemma Pair.map_beval (P : Pair m (MvPolynomial u ℤ)) (f : R →+* S) (x : u → R) :
    (P.map (beval x)).map f = P.map (beval (f ∘ x)) := by
  change P.map (f.comp (beval x)) = _
  congr 1
  ext <;> simp [beval]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v]
structure LensAt (Y : RSys K I u) (A : RSys K I m) (a : u → ℤ) where
  B : Pair m (MvPolynomial u ℤ)
  R : Pair m (MvPolynomial u K)
  focus : Focused (B.map (beval a))
  alongP : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along A.P c (B.map (beval x))
    (R.map (reval K (Y.P.val *ᵥ x)))
  alongT (i : I) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along (A.T i) c (B.map (beval x))
    (B.map (beval ((Y.T i).val *ᵥ x)))
variable {Y : RSys K I u} {A : RSys K I m} {A' : RSys K I n} {a : u → ℤ}
namespace LensAt
def unit (Y : RSys K I u) (a : u → ℤ) : LensAt Y (RSys.unit K I) a where
  B := .pure
  R := .pure
  focus := by rw [Pair.map_pure, focused_iff]; exact ⟨_, one_ne_zero, .rfl⟩
  alongP := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
  alongT _ := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
def sum (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.sum A') a where
  B := L.B.sum L'.B
  R := L.R.sum L'.R
  focus := by rw [Pair.map_sum]; exact L.focus.sum L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
def tens (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.tens A') a where
  B := L.B.tens L'.B
  R := L.R.tens L'.R
  focus := by rw [Pair.map_tens]; exact L.focus.tens L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
def dual (L : LensAt Y A a) : LensAt Y A.dual a where
  B := L.B.dual
  R := L.R.dual
  focus := by rw [Pair.map_dual]; exact L.focus.dual
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero A.P hc, fun x => (h x).dual⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero (A.T i) hc, fun x => (h x).dual⟩
omit [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v] in
private lemma map_rename {T S : Type} [CommRing T] [CommRing S]
    (P : Pair m (MvPolynomial u T)) (f : u → v) (g : T →+* S) (x : v → S) :
    (P.map (rename f).toRingHom).map (eval₂Hom g x) =
      P.map (eval₂Hom g (x ∘ f)) := by
  change P.map ((eval₂Hom g x).comp (rename f).toRingHom) = _
  congr 1
  ext <;> simp
def enlarge (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) (f : u → v)
    (ha : b ∘ f = a)
    (hP : ∀ x, (Z.P.val *ᵥ x) ∘ f = Y.P.val *ᵥ (x ∘ f))
    (hT : ∀ i x, ((Z.T i).val *ᵥ x) ∘ f = (Y.T i).val *ᵥ (x ∘ f)) :
    LensAt Z A b where
  B := L.B.map (rename f).toRingHom
  R := L.R.map (rename f).toRingHom
  focus := by rw [beval, map_rename, ha]; exact L.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [beval, reval, map_rename, hP]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [beval, map_rename, hT]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
private lemma glSum_mulVec (g : GL u ℂ) (h : GL v ℂ) (x : u ⊕ v → ℂ) :
    (glSum (g, h)).val *ᵥ x =
      Sum.elim (g.val *ᵥ (x ∘ Sum.inl)) (h.val *ᵥ (x ∘ Sum.inr)) := by
  rw [glSum_val, ← fromBlocks_mulVec_sumElim_diag]
  congr 1
  funext i
  cases i <;> rfl
def inl (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Y.sum Z) A (Sum.elim a b) :=
  enlarge L _ _ Sum.inl rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
def inr (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Z.sum Y) A (Sum.elim b a) :=
  enlarge L _ _ Sum.inr rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
end LensAt
end Lens
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}
lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl
lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩
lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAI.NumberTheory.Transcendence.PolyAction
namespace MvPolynomial
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι : Type*} [Fintype ι] {d : ℕ}
lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}
lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Span ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp
open Matrix Lens PolyAction
open scoped Kronecker
variable {ι ν R S : Type} [CommRing R] [CommRing S] {J : ℕ}
section signature
variable [Fintype ι]
def input (P : Pair ι R) (z : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block z * P.N) (P.d • (z ∘ Sum.inr))
def signature (P : Pair ι R) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) : R :=
  P.d ^ (J - m.val.degree) * evalVec J (input P z) m
lemma map_signature (f : R →+* S) (P : Pair ι R) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    f (signature P z m) = signature (P.map f) (f ∘ z) m := by
  have h : f ∘ input P z = input (P.map f) (f ∘ z) := by
    apply coord_ext
    · exact Matrix.map_mul
    · intro; exact _root_.map_mul _ _ _
  rw [signature, signature, _root_.map_mul, _root_.map_pow, map_evalVec, ← h]; rfl
lemma signature_along [DecidableEq ι] {P Q : Pair ι R} {g : GL ι R} {c : R}
    (h : Along g c P Q) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) :
    signature Q z m = c ^ J * signature P (translate z g.val) m := by
  have : input Q z = c • input P (translate z g.val) := by
    apply coord_ext
    · change block z * Q.N = c • (block z * g.val * P.N)
      rw [h.N, Matrix.mul_smul, Matrix.mul_assoc]
    · intro j
      change Q.d * _ = c * (P.d * _)
      rw [h.d, mul_assoc]; rfl
  rw [signature, signature, h.d, this, mul_pow, evalVec_smul, mul_mul_mul_comm,
    ← pow_add, Nat.sub_add_cancel m.2]
lemma signature_focus [DecidableEq ι] {P : Pair ι R} (h : Focused P) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    signature P z m = P.d ^ J * evalVec J z m := by
  have : input P z = P.d • z := by
    refine coord_ext ?_ (fun _ => rfl)
    change block z * P.N = P.d • block z
    rw [h.N, Matrix.mul_smul, Matrix.mul_one]
  rw [signature, this, evalVec_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel m.2]
end signature
variable [DecidableEq ι] [DecidableEq ν]
variable (ν) in
def shape (P : Pair ι R) : Matrix (Coord ι ν) (Coord ι ν) R :=
  fromBlocks (1 ⊗ₖ P.Nᵀ) 0 0 (P.d • (1 : Matrix ν ν R))
lemma map_shape (f : R →+* S) (P : Pair ι R) : (shape ν P).map f = shape ν (P.map f) := by
  ext (_|_) (_|_) <;> simp [shape, one_apply, apply_ite f]
variable [Fintype ι] [Fintype ν]
lemma shape_mulVec (P : Pair ι R) (z : Coord ι ν → R) :
    shape ν P *ᵥ z = input P z := by
  ext (⟨i, j⟩|i)
  · simp [shape, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      one_apply, ite_mul, input, block, mul_apply, mul_comm]
  · simp [shape, mulVec, dotProduct, one_apply, ite_mul, input]
def row (P : Pair ι R) (m : Mon (Coord ι ν) J) : Mon (Coord ι ν) J → R :=
  P.d ^ (J - m.val.degree) • affMat J (shape ν P) 0 m
lemma dot_row (P : Pair ι R) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) :
    evalVec J z ⬝ᵥ row P m = signature P z m := by
  rw [row, dotProduct_comm, smul_dotProduct]
  change _ * (affMat J (shape ν P) 0 *ᵥ evalVec J z) m = _
  rw [affMat_mulVec_evalVec_linear, shape_mulVec]
  rfl
lemma map_row (f : R →+* S) (P : Pair ι R) (m n : Mon (Coord ι ν) J) :
    f (row P m n) = row (P.map f) m n := by
  have : f (affMat J (shape ν P) 0 m n) = affMat J (shape ν (P.map f)) 0 m n := by
    rw [← map_shape, ← map_affMat_linear]
    rfl
  rw [row, Pi.smul_apply, smul_eq_mul, _root_.map_mul, _root_.map_pow, this]
  rfl
variable {κ : Type} (B : Pair ι (MvPolynomial κ ℤ))
variable (ν) in
def factor : ℕ :=
  B.d.totalDegree + Finset.univ.sup (fun i => Finset.univ.sup
    (fun j => (shape ν B i j).totalDegree))
variable (ν) in
def order (J : ℕ) : ℕ := J * factor ν B
def carrier (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun n => coeffVec _ (row B m n))
lemma degree_row (m n : Mon (Coord ι ν) J) : (row B m n).totalDegree ≤ order ν B J := by
  rw [order, factor, mul_add]
  refine (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (totalDegree_affMat_le ?_ (by simp) _ _))
  intro i j
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
variable [Fintype κ]
lemma carrier_mulVec (m : Mon (Coord ι ν) J) (w : κ → R) :
    (carrier B m).map (Int.castRingHom R) *ᵥ evalVec (order ν B J) w =
      row (B.map (beval w)) m := by
  funext n
  rw [← map_row]
  exact map_coeffVec_dotProduct (Int.castRingHom R) w (degree_row B m n)
def lift {α : Type} [DecidableEq α] (j : α × Mon (Coord ι ν) J) :
    Matrix (α × Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun i n => if i.1 = j.1 then carrier B j.2 i.2 n else 0)
variable {α : Type} [DecidableEq α]
omit [Fintype κ] in
lemma lift_vecMul [Fintype α] (j : α × Mon (Coord ι ν) J)
    (v : α × Mon (Coord ι ν) J → R) :
    v ᵥ* (lift B j).map (Int.castRingHom R) =
      (fun i => v (j.1, i)) ᵥ* (carrier B j.2).map (Int.castRingHom R) := by
  funext n
  simp [lift, vecMul, dotProduct, Fintype.sum_prod_type, apply_ite Int.cast,
    mul_ite]
variable (ν) in
omit [Fintype κ] in
open scoped MvPolynomialNorm in
lemma lift_bound : ∃ C : ℕ, ∀ {α : Type} [DecidableEq α] {J : ℕ}
    (j i : α × Mon (Coord ι ν) J) (n),
      |(lift B j i n : ℝ)| ≤ Real.exp (J * (C : ℝ)) := by
  obtain ⟨r, hr⟩ := (Set.finite_range
    (fun ij : Coord ι ν × Coord ι ν => ‖shape ν B ij.1 ij.2‖)).bddAbove
  let D := max 1 (max ‖B.d‖ r)
  have hD : 1 ≤ D := le_max_left ..
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : ‖B.d‖ ≤ D := le_max_of_le_right (le_max_left ..)
  have hshape (i j) : ‖shape ν B i j‖ ≤ D :=
    (hr (Set.mem_range.mpr ⟨(i, j), rfl⟩)).trans (le_max_of_le_right (le_max_right ..))
  obtain ⟨C, hC⟩ := exists_nat_gt (D * ((Fintype.card (Coord ι ν) + 1 : ℝ) * D))
  use C
  intro α _ J j i n
  rw [lift, of_apply]
  split
  case isFalse => simpa using Real.exp_nonneg _
  rw [← Int.norm_eq_abs, Real.exp_nat_mul]
  refine (MvPolynomial.norm_coeff_le _ _).trans ?_
  rw [row, Pi.smul_apply, smul_eq_mul]
  refine (norm_mul_le ..).trans ?_
  refine (mul_le_mul ?_ (norm_affMat_le hD hshape (by simp [hD']) _ _)
    (norm_nonneg _) (pow_nonneg hD' J)).trans ?_
  · exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le ..)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC.le.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) _
lemma carrier_signature (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) (w : κ → R) :
    (evalVec J z ᵥ* (carrier B m).map (Int.castRingHom R)) ⬝ᵥ evalVec (order ν B J) w =
      signature (B.map (beval w)) z m := by
  rw [← dotProduct_mulVec, carrier_mulVec, dot_row]
variable {k : Type} [Field k]
private lemma row_ext {σ : Type} [Fintype σ] {v v' : Mon σ J → k}
    (hc : J < Nat.card k) (h : ∀ z, v ⬝ᵥ evalVec J z = v' ⬝ᵥ evalVec J z) : v = v' := by
  have hall (x) : v ⬝ᵥ x = v' ⬝ᵥ x := by
    have hx := Submodule.mem_top (R := k) (x := x)
    rw [← span_evalVec_open 1 one_ne_zero (.inr (by simpa))] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨_, _, rfl⟩ := hx; exact h _
    | zero => simp
    | add _ _ _ _ i j => rw [dotProduct_add, i, j, dotProduct_add]
    | smul _ _ _ i => rw [dotProduct_smul, i, dotProduct_smul]
  classical
  funext i
  simpa using hall (Pi.single i 1)
lemma active [Fintype α] (hc : J < Nat.card k) {w : κ → k}
    (h : Focused (B.map (beval w))) (j : α × Mon (Coord ι ν) J) :
    (lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w =
      Pi.single j ((B.map (beval w)).d ^ J) := by
  have hr : row (B.map (beval w)) j.2 = Pi.single j.2 ((B.map (beval w)).d ^ J) := by
    apply row_ext hc
    intro z
    rw [dotProduct_comm, dot_row, signature_focus h, single_dotProduct]
  have hd (v : α × Mon (Coord ι ν) J → k) :
      v ⬝ᵥ ((lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w) =
        v ⬝ᵥ Pi.single j ((B.map (beval w)).d ^ J) := by
    rw [dotProduct_mulVec, lift_vecMul, ← dotProduct_mulVec, carrier_mulVec, hr,
      dotProduct_single, dotProduct_single]
  funext i
  simpa only [single_dotProduct, one_mul] using hd (Pi.single i 1)
lemma shift [Fintype α] (hc : order ν B J < Nat.card k) {M : Matrix κ κ k}
    {g : GL ι k} {c : k}
    (h : ∀ w, Along g c (B.map (beval w)) (B.map (beval (M *ᵥ w))))
    (j : α × Mon (Coord ι ν) J) (z : Coord ι ν → k) (v : α → k) :
    (((fun i => v i.1 * evalVec J z i.2) ᵥ* (lift B j).map (Int.castRingHom k)) ᵥ*
      affMat (order ν B J) M 0) =
    c ^ J • ((fun i => v i.1 * evalVec J (translate z g.val) i.2) ᵥ*
      (lift B j).map (Int.castRingHom k)) := by
  apply row_ext hc
  intro w
  rw [← dotProduct_mulVec, affMat_mulVec_evalVec_linear, lift_vecMul, lift_vecMul]
  change ((v j.1 • evalVec J z) ᵥ* _) ⬝ᵥ _ = (c ^ J •
    ((v j.1 • evalVec J (translate z g.val)) ᵥ* _)) ⬝ᵥ _
  rw [smul_vecMul, smul_vecMul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    carrier_signature, carrier_signature, signature_along (h w), smul_comm (c ^ J)]
  rfl
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Code ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
def seed (i : Fin (H.e + 1)) : Fin H.e → MvPolynomial (Coord ι ν) ℤ :=
  Fin.lastCases H.u (fun t => Pi.single t H.d) i
@[simp] lemma seed_top : H.seed (Fin.last _) = H.u := by simp [seed]
@[simp] lemma seed_low (t : Fin H.e) : H.seed t.castSucc = Pi.single t H.d := by simp [seed]
def dBase : ℕ :=
  max H.d.totalDegree (max
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.seed i j).totalDegree)
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.c i j).totalDegree))
def deg (J N : ℕ) : ℕ :=
  J + (N + 1) * H.dBase
abbrev Track (J N : ℕ) :=
  Fin H.e × Mon (Coord ι ν) (H.deg J N)
abbrev Space (J N : ℕ) :=
  Option (Fin H.e ⊕ Fin H.e) × H.Track J N
abbrev ArgA (J : ℕ) := Fin (H.e + 1) × Mon (Coord ι ν) J
abbrev ArgB (J : ℕ) := Fin H.e × Mon (Coord ι ν) J
def runP (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) (r : Fin H.e) :
    MvPolynomial (Coord ι ν) ℤ :=
  monomial m.val 1 * (H.d ^ (N-l) * ((H.c ^ l) *ᵥ H.seed i) r)
private lemma totalDegree_running (l : ℕ) (i : Fin (H.e+1)) (r : Fin H.e) :
    (((H.c ^ l) *ᵥ H.seed i) r).totalDegree ≤ (l+1) * H.dBase := by
  induction l generalizing r with
  | zero =>
    rw [pow_zero, one_mulVec, zero_add, one_mul, dBase]
    refine le_max_of_le_right (le_max_of_le_left ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ r) le_rfl)
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, Nat.add_comm (l+1) 1, add_mul, one_mul]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (ih j))
    unfold dBase
    refine le_max_of_le_right (le_max_of_le_right ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ r) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
lemma totalDegree_runP {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (r : Fin H.e) :
    (H.runP N l i m r).totalDegree ≤ H.deg J N := by
  unfold runP deg
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans m.le) ?_)
  rw [show N+1 = (N-l) + (l+1) by omega, add_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    (H.totalDegree_running ..))
def column (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.Track J N → ℤ :=
  fun p => coeffVec _ (H.runP N l i m p.1) p.2
variable {R : Type*} [CommRing R]
def probe (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.Track J N → R :=
  fun p => b p.1 * evalVec _ z p.2
lemma probe_dot_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l i m p : R)) =
      (aeval z H.d ^ (N-l) *
        ((b ᵥ* (H.c.map (aeval z) ^ l)) ⬝ᵥ (aeval z ∘ H.seed i))) *
      evalVec J z m := by
  rw [dotProduct, Fintype.sum_prod_type, ← dotProduct_mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [probe, column, mul_assoc, ← Finset.mul_sum]
  have hs : (∑ i', evalVec (H.deg J N) z i' * ↑(coeffVec _ (H.runP N l i m r) i')) =
      aeval z (H.runP N l i m r) := by
    change (evalVec (H.deg J N) z ⬝ᵥ _) = _
    rw [dotProduct_comm]
    exact map_coeffVec_dotProduct (Int.castRingHom R) z (H.totalDegree_runP hl i m r)
  rw [hs, runP, map_mul, aeval_monomial, map_one, one_mul, map_mul, _root_.map_pow]
  let f := (aeval z (R := ℤ)).toRingHom
  rw [show aeval z (((H.c ^ l) *ᵥ H.seed i) r) = _ from f.map_mulVec _ _ _, Matrix.map_pow]
  unfold f evalVec
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  ring
lemma aeval_seed_low (z : Coord ι ν → R) (t : Fin H.e) :
    aeval z ∘ H.seed t.castSucc = Pi.single t (aeval z H.d) := by
  rw [seed_low]
  funext j
  simp [Pi.single_apply, apply_ite (aeval z)]
def fstLane : Fin H.e := ⟨0, H.e_pos⟩
lemma probe_dot_zero {l : ℕ} (hl : l ≤ N) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R)
    (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l 0 m p : R)) =
      (aeval z H.d ^ (N-l+1) * ((b ᵥ* (H.c.map (aeval z) ^ l)) H.fstLane)) *
      evalVec J z m := by
  rw [probe_dot_column _ hl, show (0 : Fin (H.e+1)) = H.fstLane.castSucc from rfl,
    aeval_seed_low, dotProduct_single, pow_succ]
  ring
def tagRow {R' : Type*} (χ : H.Track J N → R')
    (η ψ : Fin H.e → H.Track J N → R') :
    H.Space J N → R' :=
  fun p => p.1.elim χ (Sum.elim η ψ) p.2
def diff (i : Fin (H.e+1)) (j : Fin H.e) : Fin (H.e+1) :=
  ⟨i.val - 1 - j.val, by omega⟩
def matA (J N l : ℕ) : Matrix (H.Space J N) (H.ArgA J) ℤ :=
  .of fun p im =>
    H.tagRow
      (H.column N l im.1 im.2)
      (fun j => if j.val < im.1.val then H.column N l (H.diff im.1 j) im.2 else 0)
      0
      p
def matB (J N l : ℕ) : Matrix (H.Space J N) (H.ArgB J) ℤ :=
  .of fun p im =>
    H.tagRow
      0
      (Pi.single im.1 ((-(l:ℤ)) • H.column N l 0 im.2))
      (Pi.single im.1 (H.column N l 0 im.2))
      p
variable (χ : H.Track J N → R) (η ψ : Fin H.e → H.Track J N → R)
lemma row_matA (l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matA J N l).map (Int.castRingHom R))) (i,m) =
      χ ⬝ᵥ (fun p => (H.column N l i m p : R)) +
      ∑ j, if j.val < i.val then
        η j ⬝ᵥ (fun p => (H.column N l (H.diff i j) m p : R)) else 0 := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matA, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp
lemma row_matB (l : ℕ) (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matB J N l).map (Int.castRingHom R))) (i,m) =
      -(l:R) * (η i ⬝ᵥ (fun p => (H.column N l 0 m p : R))) +
      ψ i ⬝ᵥ (fun p => (H.column N l 0 m p : R)) := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matB, Pi.single_apply, ite_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
def wpowers : Fin H.e → ℂ := fun r => H.w ^ r.val
def evalTrack : H.Track J N → ℂ :=
  ((aeval x H.d ^ (N+1))⁻¹) • H.probe x H.wpowers
def ev (t : ℂ) : H.Space J N → ℂ :=
  H.tagRow H.evalTrack
    (fun j => ((t-H.w) * t ^ j.val) • H.evalTrack)
    (fun j => t ^ (H.e+1+j.val) • H.evalTrack - t ^ j.val • (H.D ∘ H.evalTrack))
lemma wpowers_mul (l : ℕ) :
    H.wpowers ᵥ* (H.c.map (aeval x) ^ l) =
      (aeval x H.d * y) ^ l • H.wpowers := by
  have hone : H.wpowers ᵥ* (H.c.map (aeval x)) = (aeval x H.d * y) • H.wpowers := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, wpowers, H.y_mul]
    exact dotProduct_comm ..
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hone, smul_smul, ← pow_succ]
lemma wpowers_seed (i : Fin (H.e+1)) :
    H.wpowers ⬝ᵥ (aeval x ∘ H.seed i) = aeval x H.d * H.w ^ i.val := by
  induction i using Fin.lastCases with
  | last =>
    rw [seed_top, Fin.val_last, H.w_pow, dotProduct_comm]
    rfl
  | cast j =>
    rw [aeval_seed_low, dotProduct_single]
    exact mul_comm ..
lemma evalTrack_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.evalTrack ⬝ᵥ (fun p => (H.column N l i m p : ℂ)) =
      y^l * evalVec J x m * H.w ^ i.val := by
  rw [evalTrack, smul_dotProduct, smul_eq_mul, probe_dot_column _ hl, wpowers_mul,
    smul_dotProduct, smul_eq_mul, wpowers_seed, mul_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ H.d_ne)]
  rw [pow_succ _ N, show aeval x H.d ^ N = aeval x H.d ^ (N-l) * aeval x H.d ^ l by
    rw [← pow_add, Nat.sub_add_cancel hl]]
  ring
private lemma telescope {n m : ℕ} (h : n ≤ m) (a w t : ℂ) :
    a * w^n +
      (∑ j : Fin m, if j.val < n then
        ((t-w) * t^j.val) * (a * w^(n-1-j.val)) else 0) =
    a * t^n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j < n then ((t-w) * t^j) * (a * w^(n-1-j)) else 0),
    ← Finset.sum_filter, show {j ∈ Finset.range m | j < n} = Finset.range n by
      ext; simp; omega, ← eq_sub_iff_add_eq',
    ← mul_sub, ← geom_sum₂_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma ev_matA {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matA J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val * evalVec J x m) := by
  rw [ev, row_matA]
  simp only [smul_dotProduct, smul_eq_mul, evalTrack_column _ hl, diff]
  rw [telescope (Nat.le_of_lt_succ i.isLt)]
  ring
private lemma dyPow (l : ℕ) : H.D (y^l) = (l:ℂ) * H.w * y^l := by
  have : H.D y = H.w * y := (eq_div_iff H.y_ne).mp H.w_eq |>.symm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, H.D.leibniz, ih, this, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring
private lemma dDot {ι' : Type*} [Fintype ι'] (u : ι' → ℂ) (v : ι' → ℤ) :
    (H.D ∘ u) ⬝ᵥ (fun p => (v p : ℂ)) = H.D (u ⬝ᵥ (fun p => (v p : ℂ))) := by
  simp [dotProduct, H.D.leibniz, mul_comm]
lemma ev_matB {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matB J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val *
        ((t^(H.e+1) - (l:ℂ) * t) * evalVec J x m - H.D (evalVec J x m))) := by
  rw [ev, row_matB, sub_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, dDot, evalTrack_column _ hl, Fin.val_zero,
    pow_zero, mul_one]
  rw [H.D.leibniz, dyPow, smul_eq_mul, smul_eq_mul]
  ring
lemma linearIndependent_scale {ι' : Type*} {v : ι' → ℂ}
    (h : LinearIndependent ℚ v) {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℚ (c • v) :=
  h.map' (LinearMap.mulLeft ℚ c) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))
lemma linearIndependent_evalTrack :
    LinearIndependent ℚ (H.evalTrack (J := J) (N := N)) := by
  unfold evalTrack
  refine linearIndependent_scale ?_ (inv_ne_zero (pow_ne_zero _ H.d_ne))
  have hmem : (aeval x (R:=ℚ)).range ≤ (argField x).toSubalgebra := by
    rw [aeval_range]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ..)
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨r,m⟩
  let p r := fromCoeffs (fun m => c (r,m))
  let b (r : Fin H.e) : argField x := ⟨aeval x (p r), hmem ⟨_, rfl⟩⟩
  have hb : b r = 0 := by
    apply Fintype.linearIndependent_iff.mp H.linearIndependent
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change aeval x (p i) * H.wpowers i = _
    rw [show p i = fromCoeffs _ from rfl, aeval_fromCoeffs, dotProduct, Finset.sum_mul]
    simp only [Algebra.smul_def, probe]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : p r = 0 := H.indep (by rw [map_zero]; exact congrArg Subtype.val hb)
  unfold p at hz
  simpa using congrArg (fun p => coeffVec _ p m) hz
private lemma triangular {α β : Type*} [Fintype α] [Fintype β]
    {v : β → ℂ} (hv : LinearIndependent ℚ v)
    (P : α × β → Polynomial ℂ) (n : α → ℕ) (inj : Function.Injective n)
    (hc : ∀ a b, (P (a,b)).coeff (n a) = v b)
    (hz : ∀ a b m, n a < m → (P (a,b)).coeff m = 0) :
    LinearIndependent ℚ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h p
  by_contra hp
  let s := Finset.univ.filter fun q => c q ≠ 0
  obtain ⟨⟨a,b⟩, hmem, hmax⟩ :=
    s.exists_max_image (fun q => n q.1) ⟨p, by simpa [s]⟩
  apply (Finset.mem_filter.mp hmem).2
  refine Fintype.linearIndependent_iff.mp hv (fun b => c (a,b)) ?_ b
  have eqn := congrArg (fun f : Polynomial ℂ => f.coeff (n a)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero] at eqn
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at eqn
  · simpa only [hc] using eqn
  · intro a' _ hne
    apply Finset.sum_eq_zero
    intro b' _
    by_cases h' : c (a',b') = 0
    · rw [h', zero_smul]
    · rw [hz _ _ _ (lt_of_le_of_ne (hmax (a',b') (by simpa [s])) (inj.ne hne)), smul_zero]
private lemma specializeIndependent {α : Type*} [Fintype α]
    {P : α → Polynomial ℂ} (hp : LinearIndependent ℚ P)
    {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (fun i => (P i).eval t) := by
  classical
  let S := ⋃ c : {c : α → ℚ // c ≠ 0}, {t | (∑ i, c.val i • P i).IsRoot t}
  have hS : S.Countable := Set.countable_iUnion fun c =>
    (Polynomial.finite_setOfPred_isRoot (fun h => c.property
      (funext (Fintype.linearIndependent_iff.mp hp c.val h)))).countable
  obtain ⟨t,ht,h⟩ := Set.not_subset.mp (fun h => hs (hS.mono h))
  refine ⟨t, ht, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  by_contra hn
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c, fun hz => hn (congrFun hz i)⟩, ?_⟩
  change Polynomial.evalRingHom t (∑ i, c i • P i) = 0
  simp only [map_sum, map_rat_smul]
  exact hc
lemma exists_ev (J N : ℕ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (H.ev (J:=J) (N:=N) t) := by
  let n : Option (Fin H.e ⊕ Fin H.e) → ℕ :=
    fun o => o.elim 0 (Sum.elim (fun j => j.val+1) (fun j => H.e+1+j.val))
  let P : H.Space J N → Polynomial ℂ :=
    fun ap =>
      Polynomial.monomial (n ap.1) (H.evalTrack ap.2) -
      H.tagRow 0
        (fun j p => Polynomial.monomial j.val (H.w * H.evalTrack p))
        (fun j p => Polynomial.monomial j.val (H.D (H.evalTrack p))) ap
  have hp : LinearIndependent ℚ P := by
    apply triangular H.linearIndependent_evalTrack P n
    · rintro (_|j|j) (_|k|k) <;> simp [n] <;> omega
    · rintro (_|j|j) p <;> simp [P, n, tagRow, Polynomial.coeff_monomial]
    · rintro (_|j|j) p m h <;> simp [n] at h <;>
        simp [P, n, tagRow, Polynomial.coeff_monomial, Polynomial.coeff_C, h.ne] <;> omega
  obtain ⟨t,ht,h⟩ := specializeIndependent hp hs
  have he : H.ev t = fun i => (P i).eval t := by
    funext i
    rcases i with ⟨(_|j|j),p⟩ <;>
      simp [ev, P, n, tagRow, Polynomial.eval_monomial] <;> ring
  exact ⟨t,ht,he.symm ▸ h⟩
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Probe Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
abbrev Island := Option (Fin (2*H.e))
abbrev Lane (i : H.Island) := Fin (i.elim (H.e+1) (fun _ => H.e))
abbrev Key (_H : Witness G x y) (J : ℕ) := Mon (Coord ι ν) J
abbrev Arg (J : ℕ) (i : H.Island) := H.Lane i × H.Key J
structure Schedule where
  s : ℕ
  b : ℕ
  L : ℕ
  stride : ℕ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  J : ℕ
  N : ℕ
  le : L * stride + 2*H.e ≤ N
def mat (J N l : ℕ) (i : H.Island) : Matrix (H.Space J N) (H.Arg J i) ℤ :=
  match i with
  | none => H.matA J N l
  | some _ => H.matB J N l
variable {H}
namespace Schedule
noncomputable instance _inst_e4eb_nz_s_1 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.s := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_s
noncomputable instance _inst_e4eb_nz_b_2 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.b := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_b
noncomputable instance _inst_e4eb_nz_L_3 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.L := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_L
noncomputable instance _inst_e4eb_nz_stride_4 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.stride := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_stride
variable (S : H.Schedule)
def time (i : H.Island) (k : Fin S.L) : ℕ :=
  k.val * S.stride + i.elim 0 (fun a => a.val + 1)
lemma time_le (i : H.Island) (k : Fin S.L) : S.time i k ≤ S.N := by
  apply le_trans _ S.le
  unfold time
  apply Nat.add_le_add (Nat.mul_le_mul_right _ k.isLt.le)
  cases i with
  | none => exact Nat.zero_le _
  | some a => exact a.isLt
lemma time_some (a : Fin (2*H.e)) (k : Fin S.L) :
    S.time (some a) k = (S.time none k + 1) + a.val := by
  simp [time]; omega
abbrev board [DecidableEq ν] : Board where
  s := S.s
  b := S.b
  n := 1
  m := 1
  U := 1
  L := S.L
  stride := S.stride
  ib := 2*H.e
  r := 1
  c := 1
  I := H.Arg S.J
  W := H.Space S.J S.N
  M := H.Key S.J
  T i k := H.mat S.J S.N (S.time i k) i
  nz_ib := ⟨(Nat.mul_pos (by decide) H.e_pos).ne'⟩
  neI i := by
    have hl : 0 < i.elim (H.e+1) (fun _ => H.e) := by
      cases i
      · exact Nat.zero_lt_succ _
      · exact H.e_pos
    exact ⟨⟨⟨0,hl⟩,0⟩⟩
end Schedule
variable (H)
section Height
open scoped MvPolynomialNorm
private lemma column_bound {B : ℝ} (hb : 0 ≤ B)
    (hd : ‖H.d‖ ≤ B)
    (hc : ∀ i, ∑ j, ‖H.c i j‖ ≤ B)
    (hs : ∀ i j, ‖H.seed i j‖ ≤ B)
    {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : H.Key J) (p : H.Track J N) :
    ‖H.column N l i m p‖ ≤ B ^ (N+1) := by
  have hrun (k : ℕ) (r : Fin H.e) :
      ‖((H.c ^ k) *ᵥ H.seed i) r‖ ≤ B ^ (k+1) := by
    induction k generalizing r with
    | zero => simpa using hs i r
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ' B]
      apply le_trans _ (mul_le_mul_of_nonneg_right (hc r) (by positivity))
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)))
  rw [column, coeffVec_apply, runP]
  refine (MvPolynomial.norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
  rw [norm_monomial, norm_one, one_mul, show N+1 = (N-l)+(l+1) by omega, pow_add]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hd _))
    (hrun _ _) (norm_nonneg _) (by positivity))
private lemma mat_bound_of_column {B : ℝ} (hb : 0 ≤ B) (l : ℕ)
    (h : ∀ i (m : H.Key J) p, ‖H.column N l i m p‖ ≤ B)
    (i : H.Island) (w : H.Space J N) (j : H.Arg J i) :
    ‖H.mat J N l i w j‖ ≤ ((l:ℝ)+1) * B := by
  have h0 : ‖(0:ℤ)‖ ≤ ((l:ℝ)+1) * B := by rw [norm_zero]; positivity
  have hle : B ≤ ((l:ℝ)+1) * B := le_mul_of_one_le_left hb (by simp)
  cases i with
  | none =>
    change ‖H.matA J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact (h _ _ _).trans hle
    · change ‖(if r.val < j.1.val then H.column N l (H.diff j.1 r) j.2 else 0) p‖ ≤ _
      split
      · exact (h _ _ _).trans hle
      · exact h0
    · exact h0
  | some a =>
    change ‖H.matB J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ)
        a' ((-(l : ℤ)) • H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Int.norm_natCast]
        exact mul_le_mul (by simp) (h _ _ _) (norm_nonneg _) (by positivity)
      · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ) a' (H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · exact (h _ _ _).trans hle
      · exact h0
lemma exists_mat_bound :
    ∃ A : ℕ, ∀ J N l, l ≤ N → ∀ i w j,
      |(H.mat J N l i w j : ℝ)| ≤ Real.exp (↑((N+1)*A) : ℝ) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖H.c i j‖)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin (H.e+1) × Fin H.e => ‖H.seed ij.1 ij.2‖)).bddAbove
  obtain ⟨a,ha⟩ := exists_nat_ge (max ‖H.d‖ (max c s))
  have hb := ha.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  use 1+a
  intro J N l hl i w j
  rw [← Int.norm_eq_abs]
  refine (H.mat_bound_of_column (by positivity) l
    (H.column_bound (Real.exp_pos a).le ((le_max_left ..).trans hb)
      (fun i => (hc ⟨i,rfl⟩).trans ((le_max_of_le_right (le_max_left ..)).trans hb))
      (fun i j => (hs ⟨(i,j),rfl⟩).trans ((le_max_of_le_right (le_max_right ..)).trans hb))
      hl) i w j).trans ?_
  · rw [mul_add, mul_one, Nat.cast_add, Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.add_one_le_exp l).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ_of_le hl))
end Height
private lemma choose_diff (n k b : ℕ) :
    (n+1) * ((n+b).choose k - n.choose k) ≤ (n+b).choose k * k * b := by
  cases k with
  | zero => simp
  | succ k =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, mul_add _ b 1, mul_one, add_comm (_ * b)]
      have h : (n+b+1).choose (k+1) - n.choose (k+1) =
          (n+b).choose k + ((n+b).choose (k+1) - n.choose (k+1)) := by
        rw [Nat.choose_succ_succ, Nat.add_sub_assoc]
        exact Nat.choose_le_choose _ (Nat.le_add_right ..)
      rw [h, mul_add]
      apply Nat.add_le_add
      · rw [← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose _ (Nat.le_succ _))))
private lemma choose_gap {n k b c : ℕ} (h : k * b * (c+1) ≤ n+1) :
    ((n+b).choose k - n.choose k) * c ≤ n.choose k := by
  have h1 : ((n+b).choose k - n.choose k) * (c+1) ≤ (n+b).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (choose_diff n k b)).trans ?_
    rw [mul_assoc _ k b, mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_comm ..)
  rw [mul_add, mul_one] at h1
  omega
def Grows (f : ℕ → ℕ) : Prop := ∃ A : ℕ, ∀ᶠ s in atTop, f s ≤ s^A
namespace Grows
lemma const (c : ℕ) : Grows (fun _ => c) :=
  ⟨1, (eventually_ge_atTop c).mono (by simp)⟩
lemma base : Grows (fun s => s) := ⟨1, by simp⟩
variable {f g : ℕ → ℕ}
lemma mono (hf : Grows f) (h : ∀ s, g s ≤ f s) : Grows g :=
  let ⟨A,hf⟩ := hf
  ⟨A,hf.mono fun s => le_trans (h s)⟩
lemma max' (hf : Grows f) (hg : Grows g) : Grows (fun s => max (f s) (g s)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use max a b
  filter_upwards [ha,hb,eventually_ge_atTop 1] with s hs ht hp
  exact max_le (hs.trans (Nat.pow_le_pow_right hp (le_max_left ..)))
    (ht.trans (Nat.pow_le_pow_right hp (le_max_right ..)))
lemma mul (hf : Grows f) (hg : Grows g) : Grows (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a+b
  filter_upwards [ha,hb] with s hs ht
  rw [pow_add]
  exact Nat.mul_le_mul hs ht
lemma add (hf : Grows f) (hg : Grows g) : Grows (fun s => f s + g s) :=
  ((const 2).mul (hf.max' hg)).mono (by intro s; omega)
lemma pow (hf : Grows f) (k : ℕ) : Grows (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma cardMon (hf : Grows f) (σ : Type) [Fintype σ] :
    Grows (fun s => Fintype.card (Mon σ (f s))) :=
  ((hf.add (const 1)).pow (Fintype.card σ)).mono fun _ => Mon.card_le ..
end Grows
private lemma pow_lt_exp (C : ℕ) : ∀ᶠ s : ℕ in atTop, ((s ^ C : ℕ) : ℝ) < Real.exp s := by
  have h := (Real.tendsto_exp_div_pow_atTop C).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with s hs hp
  rw [Function.comp_apply, lt_div_iff₀ (by positivity), one_mul] at hs
  rwa [Nat.cast_pow]
variable [DecidableEq ν]
abbrev dim (_H : Witness G x y) (J : ℕ) := Fintype.card (Mon (Coord ι ν) J)
private lemma boardModel (S : H.Schedule) (C : ℕ)
    (he : H.e ≤ C)
    (hL : S.L = S.board.s ^ 100000000) (hl : S.L ≤ S.b)
    (hs : 10^1000 ≤ S.stride) (hs' : S.stride ≤ S.b) (hb : S.b ≤ S.s ^ C)
    (hg : Fintype.card (Coord ι ν) * ((S.N+1)*H.dBase) * (S.s^100 + 1) ≤ S.J)
    (hw : (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) ≤ S.b)
    (ht : ∀ l ≤ S.N, ∀ i w j, |(H.mat S.J S.N l i w j : ℝ)| ≤ Real.exp S.b) :
    S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) := by
  have hc : Nat.card S.board.W = (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) := by
    change Nat.card (H.Space S.J S.N) = _
    simp [Space, Track, Nat.card_eq_fintype_card, dim]
    ring
  refine {
    e_pos := H.e_pos
    e_le := he
    d_le := ?_
    d_gap := ?_
    b_low := hL.ge.trans hl
    b_high := hb
    L_eq := hL
    stride_low := hs
    stride_high := hs'
    ib_eq := rfl
    card_M := Nat.card_eq_fintype_card
    card_W := hc
    card_A := ?_
    card_B := ?_
    width := hc.le.trans hw
    T_le := fun i k => ht _ (S.time_le i k) i
  }
  · unfold dim deg
    rw [Mon.card, Mon.card]
    exact Nat.choose_le_choose _ (by omega)
  · unfold dim deg
    rw [Mon.card, Mon.card, add_right_comm S.J]
    exact choose_gap (hg.trans (by omega))
  · change Nat.card (H.ArgA _) = _
    simp [ArgA, Nat.card_eq_fintype_card, dim]
  · intro i
    change Nat.card (H.ArgB _) = _
    simp [ArgB, Nat.card_eq_fintype_card, dim]
private lemma exists_schedule_aux (stride : ℕ) (hp : 0 < stride) (hs : 10^1000 ≤ stride)
    (L : ℕ → ℕ) (hl : Grows L) (hLp : ∀ s, 0 < s → 0 < L s)
    (hL : ∀ s, L s = s ^ 100000000)
    (D : ℕ) (r : ℕ → ℕ) (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s := by
  obtain ⟨A,ha⟩ := H.exists_mat_bound
  let N s := L s * stride + 2*H.e
  let delta s := (N s + 1) * H.dBase
  let J s := Fintype.card (Coord ι ν) * delta s * (s ^ 100 + 1)
  let width s := (2*H.e^2+H.e) * H.dim (H.deg (J s) (N s))
  have hn : Grows N := (hl.mul (.const _)).add (.const _)
  have hd : Grows delta := (hn.add (.const _)).mul (.const _)
  have hj : Grows J :=
    ((Grows.const _).mul hd).mul ((Grows.base.pow _).add (.const _))
  have hw : Grows width :=
    (Grows.const _).mul ((hj.add hd).cardMon (Coord ι ν))
  obtain ⟨a,hbudget⟩ :=
    (hl.max' (.const stride)).max' (((hn.add (.const 1)).mul (.const A)).max'
      (hw.max' (hr J hj)))
  let C := max a (max D H.e)
  refine ⟨C, le_max_of_le_right (le_max_left ..), ?_⟩
  filter_upwards [hbudget, eventually_gt_atTop 0, pow_lt_exp a] with s hbud sp hbin
  simp only [max_le_iff] at hbud
  obtain ⟨⟨hbl,hbs⟩,hbA,hbw,hbr⟩ := hbud
  let S : H.Schedule := {
    s := s
    b := s^a
    L := L s
    stride := stride
    nz_s := ⟨sp.ne'⟩
    nz_b := ⟨(pow_pos sp a).ne'⟩
    nz_L := ⟨(hLp _ sp).ne'⟩
    nz_stride := ⟨hp.ne'⟩
    J := J s
    N := N s
    le := le_rfl
  }
  refine ⟨S,rfl,?_,hbr,hbin⟩
  apply H.boardModel S C (le_max_of_le_right (le_max_right ..)) (hL S.board.s) hbl hs hbs
    (Nat.pow_le_pow_right sp (le_max_left ..)) le_rfl hbw
  intro l hl i w j
  exact (ha _ _ _ hl i w j).trans
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr hbA))
lemma exists_schedule (D : ℕ) (r : ℕ → ℕ)
    (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s :=
  H.exists_schedule_aux (10^1000) (pow_pos (by decide) _) le_rfl
    (fun s => s ^ 100000000) (Grows.base.pow _) (fun _ hs => pow_pos hs _) (fun _ => rfl)
    D r hr
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Light ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Lens Arith Drive Groups Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
section
variable (D : Derivation ℚ ℂ ℂ)
private def Jet (P : MvPolynomial Unit ℂ) (z : ℂ) : Prop :=
  constantCoeff P = z ∧ constantCoeff (pderiv () P) = D z
private lemma jet_mul {P Q : MvPolynomial Unit ℂ} {z w : ℂ} (hP : Jet D P z)
    (hQ : Jet D Q w) : Jet D (P * Q) (z * w) := by
  simp [Jet, hP.1, hP.2, hQ.1, hQ.2, Derivation.leibniz]
private lemma jet_monoEval {τ : Type} {p : τ → MvPolynomial Unit ℂ} {z : τ → ℂ}
    (hp : ∀ i, Jet D (p i) (z i)) (m : τ →₀ ℕ) :
    Jet D (monoEval m p) (monoEval m z) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [Jet]
  | add _ _ i j => rw [monoEval_add, monoEval_add]; exact jet_mul D i j
  | single a b =>
    rw [monoEval_single, monoEval_single]
    induction b with
    | zero => simp [Jet]
    | succ b i => rw [pow_succ, pow_succ]; exact jet_mul D i (hp _)
private lemma derivative_mem {τ : Type} [Fintype τ] {F : IntermediateField ℚ ℂ}
    (z : τ → ℂ) (v : Mon τ J → ℂ)
    (h : ∀ t ∈ F, evalVec J (z + t • (D ∘ z)) ⬝ᵥ v ∈ F) :
    (D ∘ evalVec J z) ⬝ᵥ v ∈ F := by
  let p : τ → MvPolynomial Unit ℂ := fun i => C (z i) + X () * C (D (z i))
  have hp (i) : Jet D (p i) (z i) := by simp [Jet, p]
  let P := ∑ m, C (v m) * evalVec J p m
  rw [dotProduct_comm]
  have : v ⬝ᵥ (D ∘ evalVec J z) = coeff (Finsupp.single () 1) P := by
    refine (Finset.sum_congr rfl ?_).trans (coeff_sum ..).symm
    intro m _
    have := (jet_monoEval D hp m.val).2
    rw [constantCoeff_eq, coeff_pderiv] at this
    rw [coeff_C_mul]
    congr 1
    simpa [evalVec_eq] using this.symm
  rw [this]
  apply coeff_mem_of_eval_mem F.toSubmodule
  intro x
  let r := algebraMap ℚ ℂ ∘ x
  have e : (fun i => eval r (p i)) = z + r () • (D ∘ z) := by funext; simp [p]
  specialize h (r ()) (F.algebraMap_mem _)
  change eval r P ∈ F
  simp only [P, _root_.map_sum, _root_.map_mul, eval_C, map_evalVec, e]
  rwa [dotProduct_comm] at h
end
private lemma segment {F : IntermediateField ℚ ℂ} {a b t : ℂ}
    (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) (p : H.Lane i) {l : ℕ} (hl : l ≤ N) :
    ∃ v : H.Key J → ℂ,
      (fun m => (H.ev t ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) (p, m)) =
        b ^ l • v ∧
      ∀ u, evalVec J x ⬝ᵥ u ∈ F → (H.D ∘ evalVec J x) ⬝ᵥ u ∈ F → v ⬝ᵥ u ∈ F := by
  have hyp : y ^ l = b ^ l * a ^ l := by rw [hy, mul_pow, mul_comm]
  have h := F.mul_mem (pow_mem ha l) (pow_mem ht p.val)
  cases i with
  | none =>
    refine ⟨(a ^ l * t ^ p.val) • evalVec J x, ?_, ?_⟩
    · funext m
      refine (H.ev_matA hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu _
      rw [smul_dotProduct]
      exact F.mul_mem h hu
  | some i =>
    refine ⟨(a ^ l * t ^ p.val) • ((t^(H.e+1) - (l:ℂ)*t) • evalVec J x -
      H.D ∘ evalVec J x), ?_, ?_⟩
    · funext m
      refine (H.ev_matB hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu hu'
      rw [smul_dotProduct, sub_dotProduct, smul_dotProduct]
      exact F.mul_mem h (F.sub_mem (F.mul_mem (F.sub_mem (pow_mem ht _)
        (F.mul_mem (F.natCast_mem _) ht)) hu) hu')
private lemma derivative_translate {F : IntermediateField ℚ ℂ}
    (P : Matrix ι ι ℂ) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (hx : x = translate z P)
    (v : Mon (Coord ι ν) J → ℂ)
    (h : ∀ w, (∀ i, w i ∈ F) → evalVec J (translate w P) ⬝ᵥ v ∈ F) :
    (H.D ∘ evalVec J x) ⬝ᵥ v ∈ F := by
  apply derivative_mem
  intro t ht
  let u := H.L.map (Int.castRingHom ℂ) *ᵥ z
  have : x + t • (H.D ∘ x) = translate (z + t • u) P := by
    have e : H.D ∘ x = translate u P :=
      H.D_x.trans ((congrArg ((H.L.map (Int.castRingHom ℂ)).mulVec) hx).trans (H.equivariance _ _))
    refine (congrArg₂ (fun v w => v + t • w) hx e).trans (coord_ext ?_ (fun _ => rfl))
    change block z * P + t • (block u * P) = (block z + t • block u) * P
    rw [Matrix.add_mul, Matrix.smul_mul]
  rw [this]
  exact h _ (fun _ => F.add_mem (hz _) (F.mul_mem ht (F.sum_mem (fun _ _ =>
    F.mul_mem (F.intCast_mem _) (hz _)))))
open Amp
variable [DecidableEq ν] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F K : IntermediateField ℚ ℂ} {σ : Scale}
private def SmallPair (F : IntermediateField ℚ ℂ) (Q : Pair ι ℂ) :=
  Q.d ∈ F ∧ ∀ i j, Q.N i j ∈ F
private def Samples (F : IntermediateField ℚ ℂ) (P : GL ι ℂ) (M : GL κ ℂ) (c : ℂ)
    (B : Pair ι (MvPolynomial κ ℤ)) : Prop :=
  ∀ r : κ → ℚ, ∃ Q, SmallPair F Q ∧ Along P c
    (B.map (beval ((M⁻¹).val *ᵥ (algebraMap ℚ ℂ ∘ r)))) Q
variable {P : GL ι ℂ} {M : GL κ ℂ} {c : ℂ} {B : Pair ι (MvPolynomial κ ℤ)}
omit [DecidableEq ι] [DecidableEq ν] in
private lemma signature_mem {Q : Pair ι ℂ} (h : SmallPair F Q)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (m : Mon (Coord ι ν) J) :
    signature Q z m ∈ F := by
  have hi : ∀ i, input Q z i ∈ F := by
    rintro (⟨i,j⟩|i)
    · exact F.sum_mem (fun _ _ => F.mul_mem (hz _) (h.2 _ _))
    · exact F.mul_mem h.1 (hz _)
  rw [signature, evalVec_prod]
  exact F.mul_mem (pow_mem h.1 _) (prod_mem (fun _ _ => pow_mem (hi _) _))
private def response (B : Pair ι (MvPolynomial κ ℤ)) (M : GL κ ℂ) (c : ℂ)
    (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℂ :=
  c ^ J • ((carrier B m).map (Int.castRingHom ℂ) *
    affMat (order ν B J) (M⁻¹).val 0)
private lemma response_small (h : Samples F P M c B) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (n) :
    (evalVec J (translate z P.val) ᵥ* response B M c m) n ∈ F := by
  apply mem_of_sum_evalVec_mem F.toSubmodule
  intro r
  simp only [Algebra.smul_def, map_evalVec]
  change evalVec _ (algebraMap ℚ ℂ ∘ r) ⬝ᵥ (evalVec J _ ᵥ* response B M c m) ∈ F
  obtain ⟨Q, hs, ha⟩ := h r
  rw [dotProduct_comm, response, vecMul_smul, smul_dotProduct, smul_eq_mul,
    ← vecMul_vecMul, ← dotProduct_mulVec, affMat_mulVec_evalVec_linear, carrier_signature,
    ← signature_along ha]
  exact signature_mem hs z hz m
private lemma response_mul (m : Mon (Coord ι ν) J) :
    response B M c m * affMat (order ν B J) M.val 0 =
      c ^ J • (carrier B m).map (Int.castRingHom ℂ) := by
  rw [response, Matrix.smul_mul, Matrix.mul_assoc, ← affMat_mul_linear, Units.inv_mul,
    affMat_one, Matrix.mul_one]
private lemma response_law (h : Samples F P M c B)
    {a b t : ℂ} (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F)
    (hx : x = translate z P.val) (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) {l : ℕ} (hl : l ≤ N) (j : H.Arg J i) :
    ∃ u, (∀ n, u n ∈ F) ∧ b ^ l • (u ᵥ* affMat (order ν B J) M.val 0) =
      ((c ^ J • H.ev t) ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ) := by
  obtain ⟨v, hv, hv'⟩ := H.segment (J := J) hy ha ht i j.1 hl
  refine ⟨v ᵥ* response B M c j.2, fun n => ?_, ?_⟩
  · let u := fun i => response B M c j.2 i n
    have hs (w : Coord ι ν → ℂ) (hw : ∀ i, w i ∈ F) :
        evalVec J (translate w P.val) ⬝ᵥ u ∈ F := response_small h _ w hw n
    have hx' : evalVec J x ⬝ᵥ u ∈ F := (congrArg (evalVec J) hx).symm ▸ hs z hz
    exact hv' u hx' (H.derivative_translate _ z hz hx _ hs)
  · rw [vecMul_vecMul, response_mul, vecMul_smul, smul_vecMul, smul_vecMul, lift_vecMul, hv,
      smul_vecMul, smul_comm]
variable {focus : κ → ℤ}
private lemma samples_of_lens {I : Type*} {Y : RSys qbar I κ} {A : RSys qbar I ι}
    (σ : Scale) (L : LensAt Y A focus) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, t ∈ σ.S) ∧
      ∀ F : IntermediateField ℚ ℂ, (∀ t ∈ T, t ∈ F) → ∃ c : ℂ, c ≠ 0 ∧
        Samples F (GeneralLinearGroup.map σ.ι.toRingHom A.P)
          (GeneralLinearGroup.map σ.ι.toRingHom Y.P) c L.B := by
  let g := algebraMap qbar ℂ
  let p : Option (ι × ι) → MvPolynomial κ qbar :=
    fun i => i.elim L.R.d (fun ij => L.R.N ij.1 ij.2)
  refine ⟨g '' (⋃ i, ((p i).coeffs : Set qbar)), (Set.finite_iUnion
    (fun _ => Finset.finite_toSet _)).image _, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact σ.S.algebraMap_mem _
  intro F hF
  obtain ⟨c, hc, h⟩ := L.alongP
  refine ⟨σ.ι c, (map_ne_zero _).mpr hc, ?_⟩
  intro r
  let f := σ.ι.toRingHom
  let r' := algebraMap ℚ ℂ ∘ r
  have hr : f ∘ r' = r' := by ext; simp [r']
  specialize h ((Y.P⁻¹).val *ᵥ r')
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
  have ha := h.map f
  have e : f ∘ ((Y.P⁻¹).val *ᵥ r') =
      (GeneralLinearGroup.map f Y.P)⁻¹.val *ᵥ r' := by
    funext i
    change f (((Y.P⁻¹).val *ᵥ r') i) = (((Y.P⁻¹).val.map f) *ᵥ r') i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, Matrix.map_apply, show f (r' j) = r' j from congrFun hr j]
  rw [Pair.map_beval, e] at ha
  refine ⟨_, ?_, ha⟩
  have hm (i) : f (eval₂ g r' (p i)) ∈ F := by
    rw [eval₂_eq, _root_.map_sum]
    refine F.sum_mem (fun m hm => ?_)
    rw [_root_.map_mul, _root_.map_prod]
    refine F.mul_mem ?_ (prod_mem (fun j _ => ?_))
    · change σ.ι (algebraMap qbar ℂ _) ∈ _
      rw [σ.ι.commutes]
      exact hF _ ⟨_, Set.mem_iUnion.mpr ⟨i, coeff_mem_coeffs m (mem_support_iff.mp hm)⟩, rfl⟩
    · rw [_root_.map_pow, show f (r' j) = r' j from congrFun hr j]
      exact pow_mem (F.algebraMap_mem _) _
  exact ⟨hm none, fun i j => hm (some (i,j))⟩
def LightCoordination : Prop :=
  ∀ (σ : Scale) (β : qbar) (T : Set ℂ), T.Finite → (∀ t ∈ T, t ∈ σ.S) →
    ∃ K F : IntermediateField ℚ ℂ, NumberField K ∧ (β : ℂ) ∈ K ∧ ¬ (F : Set ℂ).Countable ∧
      (∀ t ∈ T, t ∈ F) ∧
      ∀ z ∈ F, ∃ v, σ.Light v ∧ σ.Rep v z ∧ ∀ᶠ r in σ.ultra, v r ∈ K
variable {H} {base : IntermediateField ℚ ℂ}
structure Kit (V : Vertex base κ) (focus : κ → ℤ)
    (B : Pair ι (MvPolynomial κ ℤ)) (K : IntermediateField ℚ ℂ) (S : H.Schedule) where
  σ : Scale
  β : qbar
  mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ S.b, V.HasDecks False 1 c
  card : Nat.card κ ≤ S.b
  cardMon : Nat.card (Mon κ (order ν B S.J)) ≤ S.b
  bound : order ν B S.J ≤ S.b
  focus_le (r) : (focus r).natAbs ≤ S.b
  bound_lift (i : H.Island) (j a : H.Arg S.J i) (n) :
    |(Amp.lift B j a n : ℝ)| ≤ Real.exp S.b
  ev : H.Space S.J S.N → ℂ
  u : (i : H.Island) → Fin S.L → H.Arg S.J i → Mon κ (order ν B S.J) → ℂ
  indep : LinearIndependent ℚ ev
  light (i k j n) : ∃ v, σ.Light v ∧ σ.Rep v (u i k j n) ∧ ∀ᶠ r in σ.ultra, v r ∈ K
  law (i k j) :
    σ.ι (Complex.exp β) ^ S.time i k •
        (u i k j ᵥ* affMat (order ν B S.J) (V.P.val.map σ.ι) 0) =
      (ev ᵥ* (H.mat S.J S.N (S.time i k) i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ)
variable {V : Vertex base κ}
def Kit.make [NumberField base] [NumberField K] {S : H.Schedule}
    (W : Kit V focus B K S) : Lift.Seed S.board where
  F := base
  K := K
  α := W.σ
  β := W.β
  ι := κ
  V := V
  d := order ν B S.J
  x := focus
  M _ := Amp.lift B
  ev := W.ev
  u := W.u
  β_mem := W.mem
  decks := W.decks
  card_ι := W.card
  card_Mon := W.cardMon
  d_le := W.bound
  x_le := W.focus_le
  M_le := W.bound_lift
  ev_indep := W.indep
  u_light := W.light
  law := W.law
lemma kit_exists (H : Witness G x y) (lc : LightCoordination) (hv : V.Ready False)
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (L : LensAt (V.sys pr) A focus)
    (σ : Scale) (β : qbar) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ σ.S)
    (hx : x = translate z (A.P.val.map σ.ι))
    (a : ℂ) (ha : a ∈ σ.S) (hy : y = a * σ.ι (Complex.exp β)) :
    ∃ (K : IntermediateField ℚ ℂ) (r : ℕ → ℕ), NumberField K ∧
      (∀ f, Grows f → Grows (fun s => r (f s))) ∧
      ∀ S : H.Schedule, r S.J ≤ S.b → Nonempty (Kit V focus L.B K S) := by
  obtain ⟨T, hT, hTs, h⟩ := samples_of_lens σ L
  obtain ⟨K, F, hK, hm, hunc, hF, hl⟩ := lc σ β (insert a (T ∪ Set.range z))
    ((hT.union (Set.finite_range _)).insert _) (by
      rintro _ (rfl|ht|⟨_, rfl⟩)
      exacts [ha, hTs _ ht, hz _])
  obtain ⟨c, hc, hs⟩ := h F (fun _ ht => hF _ (.inr (.inl ht)))
  have hz' (i) : z i ∈ F := hF _ (.inr (.inr ⟨i, rfl⟩))
  have ha' : a ∈ F := hF _ (.inl rfl)
  obtain ⟨d, _, hd⟩ := hv 1
  obtain ⟨C, hC⟩ := lift_bound ν L.B
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i => (focus i).natAbs)).bddAbove
  let o := order ν L.B
  refine ⟨K, fun J => max (max (max d (Nat.card κ)) (Fintype.card (Mon κ (o J))))
    (max (o J) (max D (J*C))), hK, ?_, ?_⟩
  · intro f hf
    have ho : Grows (fun s => o (f s)) := hf.mul (.const _)
    exact .max' (.max' (.const _) (ho.cardMon κ)) (ho.max' (.max' (.const _) (hf.mul (.const _))))
  intro S hb
  simp only [sup_le_iff] at hb
  obtain ⟨⟨⟨hd', hk'⟩, hn⟩, ho', hD', hC'⟩ := hb
  obtain ⟨t, ht, he⟩ := H.exists_ev S.J S.N hunc
  choose u hu hu' using fun i k => H.response_law (J := S.J) hs z hz' hx hy ha' ht i (S.time_le i k)
  refine ⟨⟨σ, β, hm, ⟨d, hd', hd⟩, hk', ?_, ho', ?_, ?_, _, u,
    linearIndependent_scale he (pow_ne_zero S.J hc),
    fun i k j n => hl _ (hu i k j n), hu'⟩⟩
  · rwa [Nat.card_eq_fintype_card]
  · exact fun _ => (hD (Set.mem_range_self _)).trans hD'
  · intro i j a n
    exact (hC j a n).trans (Real.exp_le_exp.mpr (by exact_mod_cast hC'))
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lens.Generate ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lens
open Groups Drive Matrix MvPolynomial
variable {m n u : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] {K : IntermediateField ℚ ℂ}
section
variable {I : Type*} {Y : RSys K I u} {A : RSys K I m} {D : RSys K I n} {a : u → ℤ}
omit [DecidableEq m] [DecidableEq n] in
private lemma integral {p : Matrix n m ℂ} (hp : IsRationalPoint ℚ p) :
    ∃ (r : ℤ) (f : Matrix n m ℤ), r ≠ 0 ∧ f.map (Int.castRingHom ℂ) = (r : ℂ) • p := by
  obtain ⟨p, rfl⟩ := isRationalPoint_matrix_iff_range.mp hp
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : n × m => p ij.1 ij.2)
  choose f hf using hr
  refine ⟨r, of (fun i j => f (i, j)), nonZeroDivisors.ne_zero r.property, ?_⟩
  ext i j
  simpa [zsmul_eq_mul] using congrArg (algebraMap ℚ ℂ) (hf (i, j))
section
variable {R S : Type} [CommRing R] [CommRing S]
private def push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) : Pair n (MvPolynomial u R) :=
  P.image (f.map C) (s.map (Int.castRingHom _)) b
omit [DecidableEq m] [DecidableEq n] [Fintype n] [DecidableEq u] [Fintype u] in
private lemma map_push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) (g : R →+* S) (x : u → S) :
    (push P f s b).map (eval₂Hom g x) =
      (P.map (eval₂Hom g x)).image (f.map g) (s.map (Int.castRingHom _)) b := by
  rw [push, Pair.map_image, map_intCast]
  congr 1
  · ext; simp
  · ext; exact map_intCast (eval₂Hom g x) _
end
lemma LensAt.of_surjective (L : LensAt Y A a) {p : Matrix n m ℂ}
    (hp : A.IsHom D p) (hp' : Function.Surjective p.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨j, hj, hj'⟩ := hp.rat.exists_rightInverse hp'
  obtain ⟨r, f, hr, hf⟩ := integral hp.rat
  obtain ⟨t, s, ht, hs⟩ := integral hj
  obtain ⟨q, hq⟩ := isRationalPoint_matrix_iff_range.mp hp.rat_dR
  let f' := (r : K) • q
  refine ⟨⟨push L.B f s (r * t), push L.R f' s (r * t), ?_, ?_, ?_⟩⟩
  · rw [beval, map_push, Int.cast_id, show ⇑(Int.castRingHom ℤ) = id from funext fun _ => Int.cast_id,
      Matrix.map_id, Matrix.map_id]
    apply L.focus.image (mul_ne_zero hr ht)
    apply Matrix.map_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    dsimp only
    rw [Matrix.map_mul, hf, hs, Matrix.smul_mul, Matrix.mul_smul, hj', smul_smul,
      Matrix.map_smul' _ _ _ (_root_.map_mul _), _root_.map_mul, Matrix.map_one]
    all_goals simp
  · obtain ⟨c, hc, h⟩ := L.alongP
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, reval, map_push, map_push]
    refine (h x).image _ _ ?_
    have : f'.map (algebraMap K ℂ) = (r : ℂ) • q.map (algebraMap K ℂ) := by
      ext; simp [f']
    rw [hf, this, hq, RSys.dR, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ _ A.P.val,
      Units.inv_mul, Matrix.mul_one]
  · intro i
    obtain ⟨c, hc, h⟩ := L.alongT i
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, beval, map_push, map_push]
    refine (h x).image _ _ ?_
    rw [hf, Matrix.smul_mul, Matrix.mul_smul, hp.comm]
private lemma hom_dual {p : Matrix n m ℂ} (hp : A.IsHom D p) :
    D.dual.IsHom A.dual pᵀ where
  rat := isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat j i
  rat_dR := by
    have : D.dual.dR A.dual pᵀ = (A.dR D p)ᵀ := by
      rw [RSys.dR, RSys.dR, transpose_mul, transpose_mul, Matrix.mul_assoc]
      rfl
    rw [this]
    exact isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat_dR j i
  comm i := by
    simp only [RSys.dual_T, glDual_val, ← transpose_mul]
    congr 1
    calc
      _ = ((D.T i)⁻¹).val * ((p * (A.T i).val) * ((A.T i)⁻¹).val) := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [hp.comm, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma LensAt.of_injective (L : LensAt Y A a) {j : Matrix m n ℂ}
    (hj : D.IsHom A j) (hj' : Function.Injective j.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨p, _, hp⟩ := hj.rat.exists_leftInverse hj'
  have : Function.Surjective jᵀ.mulVec := mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨pᵀ, by rw [← transpose_mul, hp, transpose_one]⟩
  obtain ⟨M⟩ := L.dual.of_surjective (hom_dual hj) this
  exact ⟨M.dual⟩
lemma LensAt.of_subquotient (L : LensAt Y A a) (h : D.Subquotient A) :
    Nonempty (LensAt Y D a) := by
  obtain ⟨_, _, _, _, hj, hj', hp, hp'⟩ := h
  obtain ⟨L'⟩ := L.of_injective hj hj'
  exact L'.of_surjective hp hp'
end
variable {S : Set Nat.Primes}
private def variablePair (m R : Type) [CommRing R] : Pair m (MvPolynomial (m × m) R) :=
  ⟨of (fun i j => X (j, i)), 1⟩
private lemma variablePair_along {R : Type} [CommRing R] (f : R →+* ℂ) (g : GL m ℂ)
    (x : m × m → ℂ) :
    Along g 1 ((variablePair m ℤ).map (beval x))
      ((variablePair m R).map (eval₂Hom f ((glCopies m g).val *ᵥ x))) := by
  constructor
  · rw [one_smul]
    ext i j
    simp [variablePair, beval, mul_apply, glCopies_mulVec]
    rfl
  · simp [variablePair]
lemma lens_copies (V : Vertex K m) (S : Set Nat.Primes) :
    ∃ a, Nonempty (LensAt ((V.copies m).sys S) (V.sys S) a) := by
  refine ⟨(fun p => (1 : Matrix m m ℤ) p.2 p.1),
    ⟨⟨variablePair m ℤ, variablePair m qbar, ?_, ?_, ?_⟩⟩⟩
  · constructor
    · ext; simp [variablePair, beval]
    · simp [variablePair]
  · exact ⟨1, one_ne_zero, variablePair_along _ V.P⟩
  · intro i
    simp only [Vertex.sys_T, Vertex.copies_galC]
    exact ⟨1, one_ne_zero, variablePair_along _ _⟩
def Extracted (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ A => ∃ (i : FI) (V : Vertex K i), V.Ready Q ∧ Continuous V.gal ∧
    ∃ a, Nonempty (LensAt (V.sys S) A a)
variable [Closure] {Q : Prop}
lemma extracted_sys {V : Vertex K m} (hv : V.Ready Q) (h : Continuous V.gal) (S : Set Nat.Primes) :
    Extracted K S Q (V.sys S) :=
  ⟨.of (m × m), V.copies m, hv.copies m, Vertex.continuous_gal_copies h, lens_copies V S⟩
lemma extracted_tensorClosed (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    (Extracted K S Q).TensorClosed where
  unit :=
    ⟨.of Empty, Vertex.unit K Empty, Closure.empty _, continuous_const,
      0, ⟨LensAt.unit _ _⟩⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).sum (M.some.inr _ _)⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).tens (M.some.inr _ _)⟩
  dual := by
    rintro _ _ _ _ ⟨i, V, hv, hv', a, L⟩
    exact ⟨_, V, hv, hv', _, ⟨L.some.dual⟩⟩
  subquotient := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ h
    exact ⟨_, V, hv, hv', _, L.some.of_subquotient h⟩
end OAI.NumberTheory.Transcendence.Exponential.Lens
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Probes ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {k : Type} [Field k] {l : ℕ}
structure Good (z : Coord ι ν → k) : Prop where
  d_ne : aeval z H.d ≠ 0
  unit : IsUnit (H.c.map (aeval z))
  surj : Function.Surjective (vecMul · (bFrame H.fstLane (H.c.map (aeval z))))
def pointRow {α : Type*} (J : ℕ) (z : Coord ι ν → k) :
    (α → k) →ₗ[k] (α × Mon (Coord ι ν) J → k) where
  toFun v im := v im.1 * evalVec J z im.2
  map_add' v w := by funext; exact add_mul ..
  map_smul' c v := by funext; exact mul_assoc ..
omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
lemma pointRow_apply {α : Type*} (z : Coord ι ν → k) (v : α → k) (i : α)
    (m : Mon (Coord ι ν) J) :
    pointRow J z v (i,m) = v i * evalVec J z m := rfl
structure Sample (pt : Mon (Coord ι ν) J → Coord ι ν → k) : Prop where
  good (j) : H.Good (pt j)
  basis : ∃ b : Module.Basis (Mon (Coord ι ν) J) k (Mon (Coord ι ν) J → k),
    ∀ j, b j = evalVec J (pt j)
variable {pt : Mon (Coord ι ν) J → Coord ι ν → k} {z : Coord ι ν → k}
lemma Sample.expand {α : Type*} {H : Witness G x y} (hs : H.Sample pt)
    (r : α × Mon (Coord ι ν) J → k) :
    ∃ v : Mon (Coord ι ν) J → α → k, ∑ j, pointRow J (pt j) (v j) = r := by
  obtain ⟨b,hb⟩ := hs.basis
  refine ⟨fun j i => b.repr (fun m => r (i,m)) j, ?_⟩
  funext im
  rcases im with ⟨i,m⟩
  rw [Finset.sum_apply]
  simp only [pointRow_apply, ← hb]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using congrFun (b.sum_repr (fun m => r (i,m))) m
def chiSet (J N : ℕ) : Finset (H.Space J N) :=
  {none} ×ˢ Finset.univ
lemma card_chiSet :
    (H.chiSet J N).card =
    H.e * Fintype.card (Mon (Coord ι ν) (H.deg J N)) := by
  simp [chiSet, Track]
def pullA (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgA J → k) :=
  vecMulLinear <| (H.matA J N l).map (Int.castRingHom k)
def pullB (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgB J → k) :=
  vecMulLinear <| (H.matB J N l).map (Int.castRingHom k)
lemma pullB_zero (r : H.Space J N → k) (h : ∀ w, w ∉ H.chiSet J N → r w = 0) :
    H.pullB J N l r = 0 := by
  funext p
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w ∈ H.chiSet J N
  · rcases w with ⟨t,a⟩
    simp [chiSet] at hw
    subst t
    exact mul_eq_zero_of_right _ (Int.cast_zero)
  · exact mul_eq_zero_of_left (h w hw) _
def Reachable (N l : ℕ) (u : H.ArgA J → k) : Prop :=
  ∃ r, (∀ w, w ∉ H.chiSet J N → r w = 0) ∧ H.pullA J N l r = u
def defect (z : Coord ι ν → k) : (Fin (H.e+1) → k) →ₗ[k] k where
  toFun v := v (Fin.last _) - ((v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.u)) / aeval z H.d
  map_add' v w := by
    rw [Pi.add_apply, show (v+w) ∘ Fin.castSucc = v ∘ Fin.castSucc + w ∘ Fin.castSucc from rfl,
      add_dotProduct, add_div]
    ring
  map_smul' c v := by
    rw [Pi.smul_apply, show (c • v) ∘ Fin.castSucc = c • (v ∘ Fin.castSucc) from rfl,
      smul_dotProduct]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring
private lemma findRow (hz : H.Good z) (N l : ℕ) (w : Fin H.e → k) :
    ∃ b, (aeval z H.d ^ (N-l+1)) • (b ᵥ* (H.c.map (aeval z) ^ l)) = w := by
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr (hz.unit.pow l)
    ((aeval z H.d ^ (N-l+1))⁻¹ • w)
  beta_reduce at hb
  exact ⟨b, by rw [hb, smul_inv_smul₀ (pow_ne_zero _ hz.d_ne)]⟩
lemma reachable_of_defect (J : ℕ) (hz : H.Good z) (hl : l ≤ N)
    (v : Fin (H.e+1) → k) (h : H.defect z v = 0) :
    H.Reachable N l (pointRow J z v) := by
  obtain ⟨b,hb⟩ := H.findRow hz N l (v ∘ Fin.castSucc)
  refine ⟨H.tagRow (H.probe z b) 0 0, ?_, ?_⟩
  · rintro ⟨(_|j|j),p⟩ hw
    · simp [chiSet] at hw
    all_goals rfl
  · funext p
    rcases p with ⟨i,m⟩
    rw [pullA, vecMulLinear_apply, row_matA, probe_dot_column _ hl, pointRow_apply]
    simp only [Pi.zero_apply, zero_dotProduct, ite_self, Finset.sum_const_zero, add_zero]
    congr 1
    apply (mul_right_cancel₀ hz.d_ne)
    have HH : (v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.seed i) = v i * aeval z H.d := by
      induction i using Fin.lastCases with
      | last => rw [seed_top]; exact ((eq_div_iff hz.d_ne).mp (sub_eq_zero.mp h)).symm
      | cast j => rw [aeval_seed_low, dotProduct_single]; rfl
    rw [← HH, ← hb, smul_dotProduct, smul_eq_mul, pow_succ]
    ring
def topLane : Fin (H.e+1) → k := Pi.single (Fin.last _) 1
lemma defect_topLane : H.defect z H.topLane = 1 := by
  have hc : H.topLane ∘ Fin.castSucc = (0 : Fin H.e → k) := by
    funext j
    simp [topLane]
  change (_ : k) - (_ : k) = _
  rw [hc, zero_dotProduct, zero_div, sub_zero, topLane, Pi.single_eq_same]
private lemma defect_single (i : Fin H.e) :
    H.defect z (Pi.single i.castSucc 1) = -(aeval z (H.u i) / aeval z H.d) := by
  have hc : (Pi.single i.castSucc 1) ∘ Fin.castSucc = (Pi.single i 1 : Fin H.e → k) := by
    funext j
    simp [Pi.single_apply]
  change (_ : k) - (_ : k) = _
  rw [hc, single_dotProduct, one_mul]
  simp
def oblique (z : Coord ι ν → k) (i : Fin H.e) : Fin (H.e+1) → k :=
  Pi.single i.castSucc 1 + (aeval z (H.u i) / aeval z H.d) • H.topLane
lemma reachable_oblique (J : ℕ) (hz : H.Good z) (hl : l ≤ N) (i : Fin H.e) :
    H.Reachable N l (pointRow J z (H.oblique z i)) := by
  apply H.reachable_of_defect J hz hl
  rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul, mul_one,
      neg_add_cancel]
lemma reachable_shift (J N : ℕ) (i : Fin H.e) {z z' : Coord ι ν → k} (hz' : H.Good z')
    (h : aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d) :
    ∃ a : k, ∀ l ≤ N, H.Reachable N l
      (pointRow J z' H.topLane + a • pointRow J z' (H.oblique z i)) := by
  have hn : H.defect z' (H.oblique z i) ≠ 0 := by
    rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul,
      mul_one, add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr h
  use -(H.defect z' (H.oblique z i))⁻¹
  intro l hl
  rw [← map_smul, ← map_add]
  apply H.reachable_of_defect J hz' hl
  rw [map_add, defect_topLane, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hn]
  exact add_neg_cancel 1
lemma reachable_fill (hs : H.Sample pt) (hl : l ≤ N) (r : H.ArgA J → k) :
    ∃ t : Mon (Coord ι ν) J → k,
      H.Reachable N l (r - ∑ j, t j • pointRow J (pt j) H.topLane) := by
  obtain ⟨v,rfl⟩ := hs.expand r
  let t j := H.defect (pt j) (v j)
  refine ⟨t, ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hp (j) :
      H.Reachable N l (pointRow J (pt j) (v j) - t j • pointRow J (pt j) H.topLane) := by
    rw [← map_smul, ← map_sub]
    apply H.reachable_of_defect J (hs.good j) hl
    rw [map_sub, map_smul, defect_topLane, smul_eq_mul, mul_one, sub_self]
  choose u hu he using hp
  refine ⟨∑ j, u j, ?_, by simp only [map_sum, he]⟩
  intro w hw
  simp only [Finset.sum_apply, hu _ _ hw, Finset.sum_const_zero]
private lemma pull_top (J : ℕ) (hz : H.Good z) (hl : l ≤ N) :
    pointRow J z H.topLane ∈ LinearMap.range (H.pullA J N l) := by
  have := H.e_pos
  let j : Fin H.e := ⟨H.e-1, by omega⟩
  obtain ⟨b,hb⟩ := H.findRow hz N l (fun _ => 1)
  refine ⟨H.tagRow 0 (Pi.single j (H.probe z b)) 0, ?_⟩
  funext p
  rcases p with ⟨i,m⟩
  rw [pullA, vecMulLinear_apply, row_matA, zero_dotProduct, zero_add, pointRow_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, topLane]
    induction i using Fin.lastCases with
    | last =>
      have hd : H.diff (Fin.last _) j = 0 := Fin.ext (by simp [diff, j])
      rw [Fin.val_last, if_pos j.isLt, hd, probe_dot_zero _ hl, Pi.single_eq_same]
      exact congrArg (· * evalVec J z m) (congrFun hb H.fstLane)
    | cast i =>
      rw [if_neg (by simp [j]; omega)]
      simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h, zero_dotProduct, ite_self]
lemma surj_pullA (hs : H.Sample pt) (hl : l ≤ N) :
    Function.Surjective (H.pullA (k:=k) J N l) := by
  intro r
  obtain ⟨t,v,-,hv⟩ := H.reachable_fill hs hl r
  change r ∈ LinearMap.range (H.pullA J N l)
  rw [← (eq_sub_iff_add_eq.mp hv)]
  exact add_mem (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (H.pull_top J (hs.good j) hl))
private lemma solveShifted {e : ℕ} (i : Fin e) {C : Matrix (Fin e) (Fin e) k}
    (hc : IsUnit C) (hf : Function.Surjective (vecMul · (bFrame i C)))
    (l : ℕ) (v : Fin (2*e) → k) :
    ∃ p q : Fin e → k, ∀ a,
      -((l+a.val : ℕ) : k) * ((p ᵥ* (C ^ (l+a.val))) i) +
        (q ᵥ* (C ^ (l+a.val))) i = v a := by
  obtain ⟨w,hw⟩ := hf v
  let p₀ := w ∘ Sum.inr
  let q₀ := w ∘ Sum.inl
  obtain ⟨p,hp⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) p₀
  obtain ⟨q,hq⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) (q₀ + (l:k) • p₀)
  beta_reduce at hp hq hw
  refine ⟨p,q,fun a => ?_⟩
  have hv : (q₀ ᵥ* (C ^ a.val)) i + (- (a.val:k)) * ((p₀ ᵥ* (C ^ a.val)) i) = v a := by
    rw [← hw]
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, bFrame, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [pow_add, ← vecMul_vecMul, hp, ← vecMul_vecMul, hq, add_vecMul, smul_vecMul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, ← hv]
  ring
private lemma pullB_point (J : ℕ) (hz : H.Good z)
    (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N) (v : Fin (2*H.e) → Fin H.e → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = pointRow J z (v a) := by
  choose p q hpq using fun i =>
    solveShifted H.fstLane hz.unit hz.surj l
      (fun a => v a i / (aeval z H.d ^ (N-(l+a.val)+1)))
  refine ⟨H.tagRow 0 (fun i => H.probe z (p i)) (fun i => H.probe z (q i)), ?_⟩
  intro a
  funext im
  rcases im with ⟨i,m⟩
  rw [pullB, vecMulLinear_apply, row_matB, probe_dot_zero _ (hl a), probe_dot_zero _ (hl a),
    pointRow_apply, ← (eq_div_iff (pow_ne_zero _ hz.d_ne)).mp (hpq i a)]
  ring
lemma surj_pullB (hs : H.Sample pt) (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N)
    (r : Fin (2*H.e) → H.ArgB J → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = r a := by
  choose v hv using fun a => hs.expand (r a)
  choose u hu using fun j => H.pullB_point J (hs.good j) hl (fun a => v a j)
  refine ⟨∑ j, u j, fun a => ?_⟩
  rw [map_sum, ← hv]
  exact Finset.sum_congr rfl (fun j _ => hu j a)
def frameIndex : Fin (2*H.e) ≃ (Fin H.e ⊕ Fin H.e) :=
  Fintype.equivOfCardEq (by simp [two_mul])
def frameDet : MvPolynomial (Coord ι ν) ℤ :=
  ((bFrame H.fstLane H.c).submatrix H.frameIndex id).det
def goodPoly : MvPolynomial (Coord ι ν) ℤ :=
  H.d * H.c.det * H.frameDet
lemma aeval_frameDet :
    aeval z H.frameDet =
      ((bFrame H.fstLane (H.c.map (aeval z))).submatrix H.frameIndex id).det := by
  let f := (aeval z (R:=ℤ)).toRingHom
  rw [show bFrame H.fstLane (H.c.map (aeval z)) = _ from bFrame_map _ _ f]
  exact RingHom.map_det f _
lemma goodPoly_ne : H.goodPoly ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (fun e => H.d_ne (by rw [e, map_zero])) H.det_ne)
  suffices aeval x H.frameDet ≠ 0 from fun e => this (by rw [e, map_zero])
  rw [aeval_frameDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit]
  intro r
  obtain ⟨v,hv⟩ := H.frame.surjective (r ∘ H.frameIndex.symm)
  refine ⟨v, funext fun i => ?_⟩
  exact (congrFun hv (H.frameIndex i)).trans (by simp)
lemma good_of_aeval_ne (h : aeval z H.goodPoly ≠ 0) : H.Good z := by
  have hdet : aeval z H.c.det = (H.c.map (aeval z)).det :=
    RingHom.map_det (aeval z (R:=ℤ)).toRingHom H.c
  rw [goodPoly, map_mul, map_mul, hdet, aeval_frameDet] at h
  obtain ⟨h,hf⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hd,hc⟩ := mul_ne_zero_iff.mp h
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det] at hc hf
  refine ⟨hd,hc,?_⟩
  intro r
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr hf r
  refine ⟨b ∘ H.frameIndex.symm, Eq.trans ?_ hb⟩
  funext i
  simp only [vecMul, dotProduct, Function.comp_apply, submatrix_apply, id_eq]
  rw [← H.frameIndex.sum_comp]
  simp
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Sampling ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Arith
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable (i : Fin H.e)
def success (z z' : Coord ι ν → R) : R :=
  (aeval z H.goodPoly * aeval z' H.goodPoly) *
    (aeval z (H.u i) * aeval z' H.d - aeval z' (H.u i) * aeval z H.d)
private lemma mapAE {τ : Type*} (f : R →+* S) (z : τ → R) (p : MvPolynomial τ ℤ) :
    f (aeval z p) = aeval (f ∘ z) p :=
  AlgHom.congr_fun (comp_aeval z f.toIntAlgHom) p
private lemma degreeMap {τ : Type*} (f : R →+* S) (p : MvPolynomial τ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)
lemma map_success (f : R →+* S) (z z' : Coord ι ν → R) :
    f (H.success i z z') = H.success i (f ∘ z) (f ∘ z') := by
  simp only [success, map_mul, map_sub, mapAE]
variable {k : Type} [Field k]
lemma good_of_success {z z' : Coord ι ν → k} (h : H.success i z z' ≠ 0) :
    H.Good z ∧ H.Good z' ∧
      aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d := by
  unfold success at h
  obtain ⟨hg,hn⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hne,hne'⟩ := mul_ne_zero_iff.mp hg
  have hz := H.good_of_aeval_ne hne
  have hz' := H.good_of_aeval_ne hne'
  exact ⟨hz,hz',mt (div_eq_div_iff hz.d_ne hz'.d_ne).mp (sub_ne_zero.mp hn)⟩
def pointPoly (g : Matrix ι ι R) : MvPolynomial (Coord ι ν) R :=
  H.success i X (translate X (g.map C))
omit [DecidableEq ι] [Fintype ν] in
private lemma evalShift (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z ∘ translate X (g.map C) = translate z g := by
  rw [map_translate]
  congr 1
  · ext; simp
  · ext; simp
lemma eval_pointPoly (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z (H.pointPoly i g) = H.success i z (translate z g) := by
  rw [pointPoly, map_success, evalShift, show eval z ∘ X = z by ext; simp]
lemma exists_pointPoly_ne :
    ∃ i, ∃ g ∈ G, H.pointPoly i g.val ≠ 0 := by
  obtain ⟨i,g,hg,hm⟩ := H.moves
  have hx : aeval x H.goodPoly ≠ 0 :=
    (map_ne_zero_iff _ (H.indep.restrictScalars Int.cast_injective)).mpr H.goodPoly_ne
  refine ⟨i,g,hg,?_⟩
  unfold pointPoly success
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · apply ne_zero_of_map (f := eval x)
    rw [mapAE, show eval x ∘ X = x by ext; simp]
    exact hx
  · apply ne_zero_of_map (f := eval (translate x g⁻¹.val))
    rw [mapAE, evalShift, ← translate_mul, Units.inv_mul, translate_one]
    exact hx
  · apply ne_zero_of_map (f := eval x)
    simp only [map_sub, map_mul, mapAE, evalShift, show eval x ∘ X = x by ext; simp]
    exact sub_ne_zero.mpr hm
private def unknownMat : Matrix ι ι (MvPolynomial (ι × ι) R) :=
  .of fun i j => X (i,j)
private lemma specPointPoly (g : Matrix ι ι R) :
    MvPolynomial.map (aeval (R:=ℤ) (fun ij => g ij.1 ij.2)).toRingHom
        (H.pointPoly i unknownMat) =
      H.pointPoly i g := by
  unfold pointPoly
  rw [map_success, map_translate, show MvPolynomial.map _ ∘ X = X from
    funext (fun _ => MvPolynomial.map_X _ _)]
  congr 2
  ext i j : 2
  simp [unknownMat]
lemma exists_test :
    ∃ (i : Fin H.e) (f : MvPolynomial (ι × ι) ℤ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (g : Matrix ι ι k),
        aeval (fun ij => g ij.1 ij.2) f ≠ 0 → H.pointPoly i g ≠ 0) := by
  obtain ⟨i,g,hg,hn⟩ := H.exists_pointPoly_ne
  obtain ⟨d,hd⟩ : ∃ d, coeff d (H.pointPoly i g.val) ≠ 0 := by
    by_contra! h
    apply hn
    ext d
    change coeff d (H.pointPoly i g.val) = coeff d 0
    rw [h, coeff_zero_apply]
  refine ⟨i, coeff d (H.pointPoly i unknownMat), ⟨g,hg,?_⟩, ?_⟩
  · erw [← H.specPointPoly i g.val, coeff_map_apply] at hd
    exact hd
  · intro k _ g' h e
    have : coeff d (H.pointPoly i g') = 0 := by rw [e, coeff_zero_apply]
    erw [← H.specPointPoly i g', coeff_map_apply] at this
    exact h this
lemma exists_margin :
    ∃ d : ℕ, ∀ {k : Type} [Field k] (g : Matrix ι ι k), H.pointPoly i g ≠ 0 →
      ∀ J, d + J < Nat.card k →
      ∃ pt : Mon (Coord ι ν) J → Coord ι ν → k, H.Sample pt ∧
        ∀ j, H.success i (pt j) (translate (pt j) g) ≠ 0 := by
  use (H.pointPoly i (unknownMat (R:=ℤ))).totalDegree
  intro k _ g hn J hj
  have hdeg : (H.pointPoly i g).totalDegree + J < Nat.card k := by
    rw [← H.specPointPoly i g]
    exact lt_of_le_of_lt (Nat.add_le_add_right (degreeMap _ _) J) hj
  obtain ⟨pt,hpt,hb⟩ := exists_basis_evalVec (span_evalVec_open _ hn (Or.inr hdeg))
  simp only [Set.mem_ofPred, eval_pointPoly] at hpt
  exact ⟨pt, ⟨fun j => (H.good_of_success i (hpt j)).1, hb⟩, hpt⟩
private def matPoly (z z' : Coord ι ν → R) : MvPolynomial (ι × ι) R :=
  H.success i (C ∘ z) (translate (C ∘ z') unknownMat)
private lemma evalMatPoly (z z' : Coord ι ν → R) (g : Matrix ι ι R) :
    eval (fun ij => g ij.1 ij.2) (H.matPoly i z z') =
      H.success i z (translate z' g) := by
  rw [matPoly, map_success, map_translate]
  congr 1
  · ext; simp
  · congr 1
    · ext; simp
    · ext; simp [unknownMat]
private lemma exists_matPolyDegree :
    ∃ d, ∀ {k : Type} [Field k] (z z' : Coord ι ν → k),
      (H.matPoly i z z').totalDegree ≤ d := by
  let p := H.matPoly i (X (R:=ℤ) ∘ Sum.inl) (X ∘ Sum.inr)
  use p.totalDegree
  intro k _ z z'
  let f := (aeval (R:=ℤ) (Sum.elim z z')).toRingHom
  have hp : MvPolynomial.map f p = H.matPoly i z z' := by
    unfold p matPoly
    rw [map_success, map_translate]
    congr 1
    · ext t : 1; simp [f]
    · congr 1
      · ext t : 1; simp [f]
      · ext s t : 2; simp [unknownMat]
  rw [← hp]
  exact degreeMap _ _
private lemma left_cover (d : ℕ)
    (hd : ∀ z z' : Coord ι ν → k, (H.matPoly i z z').totalDegree ≤ d)
    {Γ : Type} [Group Γ] (ρ : Γ →* GL ι k) (z : Coord ι ν → k) (σ₀ : Γ)
    (hn : H.success i z (translate z (ρ σ₀).val) ≠ 0) :
    ∃ τ : Mon (ι × ι) d → Γ, ∀ σ, ∃ j,
      H.success i z (translate z (ρ ((τ j * σ)⁻¹)).val) ≠ 0 := by
  obtain ⟨τ,hτ⟩ := exists_eval_sample
    (fun σ (ij : ι × ι) => (ρ (σ⁻¹)).val ij.1 ij.2) d
  use τ
  intro σ
  by_contra! hz
  specialize hτ _ (hd z (translate z (ρ σ⁻¹).val))
  simp only [evalMatPoly, ← translate_mul, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev] at hτ
  exact hn (by simpa using hτ hz (σ₀⁻¹ * σ⁻¹))
open MeasureTheory
open scoped Often
private lemma oftenLeftCover {α : Type} [Fintype α] [Nonempty α]
    (Γ : Subgroup GQ) (ho : IsOpen (Γ : Set GQ))
    (s : Set Γ) (hs : IsClopen s)
    (h : ∃ τ : α → Γ, ∀ σ, ∃ j, τ j * σ ∈ s) :
    Often ((↑(Γ.index * Fintype.card α) : ℝ)⁻¹) (fun σ => ∃ h : σ ∈ Γ, (⟨σ,h⟩ : Γ) ∈ s) := by
  obtain ⟨τ,hτ⟩ := h
  let t := Subtype.val '' s
  let pre (j : α) := ((τ j).val * ·) ⁻¹' t
  refine ⟨t, ⟨(Γ.isClosed_of_isOpen ho).isClosedMap_subtype_val _ hs.isClosed,
    ho.isOpenMap_subtype_val _ hs.isOpen⟩, ?_, ?_⟩
  · have hsub : (Γ : Set GQ) ⊆ ⋃ j, pre j := by
      intro σ hσ
      obtain ⟨j,hj⟩ := hτ ⟨σ,hσ⟩
      exact Set.mem_iUnion.mpr ⟨j,_,hj,rfl⟩
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv, div_le_iff₀' (by positivity),
      ← Often.mass_subgroup Γ ho]
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le pre).trans ?_)
    simp [Measure.real_def, pre, measure_preimage_mul]
  · rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨_,hσ⟩
def Passes (K : IntermediateField ℚ ℂ) (C J : ℕ)
    (ρ : GK K →* GL ι k) : Prop :=
  ∃ (pt : Mon (Coord ι ν) J → Coord ι ν → k) (i : Fin H.e), H.Sample pt ∧
    ∀ j, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ GK K,
      H.success i (pt j) (translate (pt j) (ρ ((⟨σ,h⟩ : GK K)⁻¹)).val) ≠ 0
lemma motion_test (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ (f : MvPolynomial (ι × ι) ℤ) (d D : ℕ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (ρ : GK K →* GL ι k),
        IsLocallyConstant ρ →
        (∃ σ, aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0) →
        ∀ C J, D ≤ C → d + J < Nat.card k → H.Passes K C J ρ) := by
  obtain ⟨i,f,hf,hpoly⟩ := H.exists_test
  obtain ⟨d,hs⟩ := H.exists_margin i
  obtain ⟨d',hd⟩ := H.exists_matPolyDegree i
  refine ⟨f,d,(GK K).index * Fintype.card (Mon (ι × ι) d'),hf,?_⟩
  rintro k _ ρ hl ⟨σ,hσ⟩ C J hC hJ
  obtain ⟨pt,hpt,hne⟩ := hs _ (hpoly _ hσ) J hJ
  refine ⟨pt,i,hpt,?_⟩
  intro j
  let t := {g : GL ι k | H.success i (pt j) (translate (pt j) g.val) ≠ 0}
  have hl' : IsLocallyConstant (ρ ∘ Inv.inv) := hl.comp_continuous continuous_inv
  have hc : IsClopen ((ρ ∘ Inv.inv) ⁻¹' t) := ⟨⟨hl' tᶜ⟩, hl' t⟩
  refine (oftenLeftCover _ (isOpen_GK K) _ hc (H.left_cover i d' hd ρ _ σ (hne j))).mono ?_
    (fun _ => id)
  have : 0 < (GK K).index := by rw [index_GK]; exact Module.finrank_pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast hC)
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lens.Residual ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lens
open Groups Drive Matrix Arith.Local
variable {m u R S : Type} [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u]
variable [CommRing R] [CommRing S]
def Sends (B : Pair m (MvPolynomial u ℤ)) (g : GL u R) (h : GL m R) (c : R) : Prop :=
  ∀ x, Along h c (B.map (beval x)) (B.map (beval (g.val *ᵥ x)))
variable {B : Pair m (MvPolynomial u ℤ)} {g g' : GL u R} {h h' : GL m R} {c c' : R}
lemma Sends.mul (a : Sends B g h c) (b : Sends B g' h' c') :
    Sends B (g * g') (h * h') (c * c') := by
  intro x
  rw [Units.val_mul, ← mulVec_mulVec]
  exact (a _).comp (b _)
omit [DecidableEq m] [Fintype m] in
lemma Pair.map_beval_mulVec (B : Pair m (MvPolynomial u ℤ)) (f : R →+* S)
    (g : GL u R) (x : u → R) :
    (B.map (beval (g.val *ᵥ x))).map f =
      B.map (beval ((GeneralLinearGroup.map f g).val *ᵥ (f ∘ x))) := by
  rw [Pair.map_beval]
  exact congrArg (fun y => B.map (beval y)) (funext (f.map_mulVec _ _))
lemma Sends.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c)) :
    Sends B g h c := by
  intro x
  apply Along.of_map f hf
  rw [Pair.map_beval, Pair.map_beval_mulVec]
  exact a _
lemma Sends.map (a : Sends B g h c) (f : R →+* S) (hf : Function.Surjective f) :
    Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, f ∘ x = y := ⟨_, funext fun i => (hf (y i)).choose_spec⟩
  have := (a x).map f
  rw [Pair.map_beval, Pair.map_beval_mulVec] at this
  exact this
lemma Sends.read {x : u → R} (a : Sends B g h c) (hx : Focused (B.map (beval x))) :
    (B.map (beval (g.val *ᵥ x))).N = (c * (B.map (beval x)).d) • h.val := by
  rw [(a x).N, hx.N, Matrix.mul_smul, Matrix.mul_one, smul_smul]
lemma Sends.unique [IsDomain R] {x : u → R} (a : Sends B g h c) (b : Sends B g h' c')
    (hc : c ≠ 0) (hx : Focused (B.map (beval x))) : h = h' ∧ c = c' := by
  obtain rfl : c = c' := mul_right_cancel₀ hx.d ((a x).d.symm.trans (b x).d)
  exact ⟨Units.ext (smul_right_injective _ (mul_ne_zero hc hx.d)
    ((a.read hx).symm.trans (b.read hx))), rfl⟩
section
variable {Γ : Type} [Group Γ]
lemma sends_hom [IsDomain R] (g : Γ →* GL u R) (h : Γ → GL m R)
    {x : u → R} (hx : Focused (B.map (beval x)))
    (hh : ∀ σ, ∃ c : Rˣ, Sends B (g σ) (h σ) c) :
    ∃ (ρ : Γ →* GL m R) (χ : Γ →* Rˣ), (∀ σ, ρ σ = h σ) ∧
      ∀ σ, Sends B (g σ) (ρ σ) (χ σ) := by
  choose c hc using hh
  have mul (σ τ) : h (σ * τ) = h σ * h τ ∧
      (c (σ * τ) : R) = (c σ : R) * c τ :=
    (hc _).unique (by rw [_root_.map_mul]; exact (hc _).mul (hc _)) (Units.ne_zero _) hx
  exact ⟨MonoidHom.mk' h (fun _ _ => (mul _ _).1),
    MonoidHom.mk' c (fun _ _ => Units.ext (mul _ _).2), fun _ => rfl, hc⟩
private lemma lift_hom {M N : Type} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) (h : Γ →* Nˣ)
    (hh : ∀ σ, ∃ x, f x = (h σ).val) :
    ∃ ρ : Γ →* Mˣ, ∀ σ, f (ρ σ).val = (h σ).val := by
  choose x hx using hh
  exact ⟨MonoidHom.toHomUnits {
    toFun := x
    map_one' := hf (by simp [hx])
    map_mul' := fun _ _ => hf (by simp [hx]) }, hx⟩
lemma sends_descend [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    (g : Γ →* GL u R) (h : Γ → GL m S)
    {x : u → R} (hx : Focused (B.map (beval x))) (hu : IsUnit (B.map (beval x)).d)
    (hh : ∀ σ, ∃ c : Sˣ, Sends B (GeneralLinearGroup.map f (g σ)) (h σ) c) :
    ∃ ρ : Γ →* GL m R, (∀ σ, GeneralLinearGroup.map f (ρ σ) = h σ) ∧
      ∀ σ, ∃ c : Rˣ, Sends B (g σ) (ρ σ) c := by
  have hx' := hx.map f (hu.map f).ne_zero
  rw [Pair.map_beval] at hx'
  obtain ⟨r, χ, hr, a⟩ := sends_hom ((GeneralLinearGroup.map f).comp g) h hx' hh
  simp only [MonoidHom.comp_apply] at a
  have liftc (σ) : ∃ t, f t = (χ σ).val := by
    obtain ⟨t, ht⟩ := hu.dvd (a := (B.map (beval ((g σ).val *ᵥ x))).d)
    have eq := (a σ (f ∘ x)).d
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_d, Pair.map_d f, ht,
      _root_.map_mul, mul_comm] at eq
    exact ⟨t, (hu.map f).mul_right_cancel eq⟩
  obtain ⟨c, hc⟩ := lift_hom f.toMonoidHom hf χ liftc
  change ∀ σ, f (c σ).val = _ at hc
  have lifth (σ) : ∃ A : Matrix m m R, A.map f = (r σ).val := by
    let v := c σ * hu.unit
    have eq := (a σ).read hx'
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_N, Pair.map_d, ← hc,
      ← _root_.map_mul] at eq
    refine ⟨v⁻¹.val • (B.map (beval ((g σ).val *ᵥ x))).N, ?_⟩
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), eq, smul_smul, ← _root_.map_mul]
    change f (v⁻¹.val * v.val) • _ = _
    rw [Units.inv_mul, _root_.map_one, one_smul]
  obtain ⟨ρ, hρ⟩ := lift_hom f.mapMatrix.toMonoidHom (Matrix.map_injective hf) r lifth
  have e (σ) : GeneralLinearGroup.map f (ρ σ) = r σ := Units.ext (hρ σ)
  exact ⟨ρ, fun σ => (e σ).trans (hr σ),
    fun σ => ⟨c σ, .of_map f hf (by rw [e, hc]; exact a σ)⟩⟩
end
namespace LensAt
variable {K : IntermediateField ℚ ℂ} {P : Set Nat.Primes}
variable {V : Vertex K u} {A : RSys qbar (↥P × ↥(GK K)) m} {a : u → ℤ}
variable (L : LensAt (V.sys P) A a)
def denom : ℤ := (L.B.map (beval a)).d
lemma denom_ne_zero : L.denom ≠ 0 := L.focus.d
lemma focus_cast {R : Type} [CommRing R] (hd : (L.denom : R) ≠ 0) :
    Focused (L.B.map (beval (fun i => (a i : R)))) ∧
    (L.B.map (beval (fun i => (a i : R)))).d = L.denom := by
  change Focused (L.B.map (beval (Int.castRingHom R ∘ a))) ∧
    (L.B.map (beval (Int.castRingHom R ∘ a))).d = _
  rw [← Pair.map_beval]
  exact ⟨L.focus.map _ hd, rfl⟩
lemma sends (p : P) (σ : GK K) :
    ∃ c : ℂˣ, Sends L.B (V.galC p σ) (A.T (p, σ)) c := by
  obtain ⟨c, hc, h⟩ := L.alongT (p, σ)
  exact ⟨Units.mk0 c hc, h⟩
include L in
lemma T_hom (p : P) : ∃ ρ : GK K →* GL m ℂ, ∀ σ, ρ σ = A.T (p, σ) := by
  obtain ⟨ρ, _, h, _⟩ := sends_hom (V.galC p) _
    (L.focus_cast (Int.cast_ne_zero.mpr L.denom_ne_zero)).1 (L.sends p)
  exact ⟨ρ, h⟩
lemma residual (hv : Continuous V.gal) (p : Nat.Primes) (hp : p ∈ P)
    (hd : (L.denom : ZMod p) ≠ 0) :
    ∃ ρ : GK K →* GL m (ZMod p), IsLocallyConstant ρ ∧
      (∀ σ, ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c) ∧
      ∀ (σ) (g : GL m ℤ_[p.val]), GeneralLinearGroup.map (stdEmbInt _) g = A.T (⟨p, hp⟩, σ) →
      ∀ f : MvPolynomial (m × m) ℤ,
        IsUnit (MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f) →
          MvPolynomial.aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0 := by
  have hu : IsUnit (L.denom : ℤ_[p.val]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]
    exact hd
  obtain ⟨hx, hx'⟩ := L.focus_cast hu.ne_zero
  let g := (GeneralLinearGroup.map (ZHat.proj p)).comp V.gal
  obtain ⟨r, hr, h⟩ := sends_descend (stdEmbInt _) (stdEmbInt_injective _) g
    (fun σ => A.T (⟨p, hp⟩, σ)) hx (hx'.symm ▸ hu) (L.sends ⟨p, hp⟩)
  let ρ := (GeneralLinearGroup.map PadicInt.toZMod).comp r
  have sends (σ) : ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c := by
    obtain ⟨c, hc⟩ := h σ
    have : V.galMod p σ = GeneralLinearGroup.map PadicInt.toZMod (g σ) := by
      ext; exact ZHat.mod_prime p _
    rw [this]
    exact ⟨(c.isUnit.map PadicInt.toZMod).unit, hc.map _ (ZMod.ringHom_surjective _)⟩
  refine ⟨ρ, ?_, sends, ?_⟩
  · have : IsLocallyConstant (V.galMod p) :=
      (IsLocallyConstant.iff_continuous _).mpr (V.continuous_galMod hv p)
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro σ
    filter_upwards [this σ] with τ he
    obtain ⟨c, hc⟩ := sends τ
    obtain ⟨_, hc'⟩ := sends σ
    rw [he] at hc
    exact (hc.unique hc' c.ne_zero (L.focus_cast hd).1).1
  · intro σ x hx f hf
    obtain rfl : x = r σ := Units.ext (Matrix.map_injective (stdEmbInt_injective _)
      (congrArg Units.val (hx.trans (hr σ).symm)))
    have := (hf.map PadicInt.toZMod).ne_zero
    rw [MvPolynomial.map_aeval, show PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p.val]) =
      algebraMap ℤ _ from Subsingleton.elim _ _] at this
    exact this
end LensAt
end OAI.NumberTheory.Transcendence.Exponential.Lens
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Contradiction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Groups Drive Arith Probe Lens PolyAction Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)}
variable {base K : IntermediateField ℚ ℂ}
namespace Witness
variable {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
variable {x : Coord ι ν → ℂ} {y : ℂ} {H : Witness G x y} {S : H.Schedule}
section
variable {Γ : Type} [Group Γ] {p : Nat.Primes}
variable {pt : H.Key S.J → Coord ι ν → ZMod p}
private def spot (ρ : Γ →* GL ι (ZMod p)) (σ : Γ) (z : Coord ι ν → ZMod p) :=
  translate z (ρ σ⁻¹).val
omit [Fintype ν] [DecidableEq ν] in
private lemma spot_one (ρ : Γ →* GL ι (ZMod p)) : spot (ν := ν) ρ 1 = id := by
  funext z
  simp [spot]
private def packet (hp : H.Sample pt) (ρ : Γ →* GL ι (ZMod p)) (i : Fin H.e) :
    S.board.Packet p Γ where
  F := H.chiSet S.J S.N
  d σ j := pointRow S.J (spot ρ σ (pt j)) H.topLane
  b σ j := pointRow S.J (spot ρ σ (pt j)) (H.oblique (pt j) i)
  surj_A k r := H.surj_pullA hp (S.time_le none k) r
  surj_B k r := by
    have hl (a : Fin (2*H.e)) : S.time none k + 1 + a.val ≤ S.N := by
      rw [← S.time_some]; exact S.time_le _ _
    obtain ⟨u, hu⟩ := H.surj_pullB hp hl r
    exact ⟨u, fun a => by
      specialize hu a
      rw [← S.time_some] at hu
      exact hu⟩
  zero_B _ v hv _ := H.pullB_zero v hv
  fill_A k r := by
    rw [spot_one]
    exact H.reachable_fill hp (S.time_le none k) r
  absorbed_A k j := by
    rw [spot_one]
    exact H.reachable_oblique S.J (hp.good j) (S.time_le none k) i
end
variable {V : Vertex base κ} {pr : Set Nat.Primes}
variable {A : RSys qbar (↥pr × ↥(GK base)) ι} {focus : κ → ℤ}
variable [NumberField base] [NumberField K]
private lemma admits (L : LensAt (V.sys pr) A focus)
    (W : Kit V focus L.B K S)
    (F : IntermediateField ℚ ℂ) (hF : GK F ≤ GK base)
    (p : Nat.Primes) (C : ℕ) (hd : (L.denom : ZMod p) ≠ 0)
    (hJ : S.J < Nat.card (ZMod p)) (hb : S.b < Nat.card (ZMod p))
    (ρ : GK F →* GL ι (ZMod p))
    (hs : ∀ σ, ∃ c : (ZMod p)ˣ,
      Sends L.B (V.galMod p (Subgroup.inclusion hF σ)) (ρ σ) c)
    (hp : H.Passes F C S.J ρ) :
    Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  constructor
  · obtain ⟨hf, _⟩ := L.focus_cast hd
    exact ⟨Units.mk0 _ (pow_ne_zero S.J hf.d), fun _ j => Amp.active _ hJ hf j⟩
  obtain ⟨pt, i, hp, ho⟩ := hp
  refine ⟨packet hp ρ i, H.card_chiSet, ?_, ?_⟩
  · intro j
    apply (ho j).mono le_rfl
    rintro σ ⟨hσ, h⟩
    obtain ⟨_, hg, he⟩ := H.good_of_success i h
    obtain ⟨a, ha⟩ := H.reachable_shift S.J S.N i hg he
    exact ⟨hσ, a, fun k => ha _ (S.time_le none k)⟩
  · intro σ
    obtain ⟨c, hc⟩ := hs σ⁻¹
    rw [_root_.map_inv (Subgroup.inclusion hF), _root_.map_inv (V.galMod p)] at hc
    have horder := W.bound.trans_lt hb
    have hr (v : H.Lane none → ZMod p) (z : Coord ι ν → ZMod p) :
        W.make.Rel (Subgroup.inclusion hF σ) (c ^ S.J) none
          (pointRow S.J (spot ρ 1 z) v) (pointRow S.J (spot ρ σ z) v) := by
      rw [spot_one]
      intro j
      exact Amp.shift _ horder hc j z v
    exact ⟨_, fun j => ⟨hr H.topLane (pt j), hr (H.oblique (pt j) i) (pt j)⟩⟩
private lemma threshold {α : Type} (f : α → ℕ) {P : α → Prop} (h : ∀ᶠ t in cofinite, P t) :
    ∃ n, ∀ t, n < f t → P t := by
  obtain ⟨n, hn⟩ := ((eventually_cofinite.mp h).image f).bddAbove
  exact ⟨n, fun t ht => by_contradiction fun h => ht.not_ge (hn ⟨t, h, rfl⟩)⟩
private lemma prepare (H : Witness G x y) (K F : IntermediateField ℚ ℂ)
    [NumberField K] [NumberField F]
    (hF : GK F ≤ GK base) (hv : Continuous V.gal)
    (L : LensAt (V.sys pr) A focus)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : Motion G pr (fun t : ↥pr × ↥(GK F) => A.T (t.1, Subgroup.inclusion hF t.2))) :
    ∃ (E : IntermediateField ℚ ℂ) (D d m : ℕ), NumberField E ∧
      ∀ (S : H.Schedule) (W : Kit V focus L.B K S) (C : ℕ), D ≤ C →
      ∀ p : Nat.Primes, m < p.val → (E →+* ℚ_[p]) → S.b < p.val → d + S.J < p.val →
        Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  obtain ⟨f, d, D, hf, h⟩ := H.motion_test F
  obtain ⟨E₁, _, h₁⟩ := hpr
  obtain ⟨E₂, _, h₂⟩ := hm f hf
  obtain ⟨m₁, hm₁⟩ := threshold (fun p : Nat.Primes => p.val) h₁
  obtain ⟨m₂, hm₂⟩ := threshold (fun p : pr => p.val.val) h₂
  refine ⟨E₁ ⊔ E₂, D, d, max (max m₁ m₂) L.denom.natAbs, inferInstance, ?_⟩
  intro S W C hC p hp ep hb hJ
  simp only [max_lt_iff] at hp
  have hpr := hm₁ p hp.1.1 (ep.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  obtain ⟨σ, g, hg, hu⟩ := hm₂ ⟨p, hpr⟩ hp.1.2
    (ep.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  have hd : (L.denom : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => hp.2.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero e L.denom_ne_zero)
  obtain ⟨ρ, hl, hs, hr⟩ := L.residual hv p hpr hd
  rw [← Nat.card_zmod p.val] at hb hJ
  refine admits L W F hF p C hd (lt_of_le_of_lt (Nat.le_add_left ..) hJ) hb
    (ρ.comp (Subgroup.inclusion hF)) (fun _ => hs _) ?_
  refine h (ρ.comp (Subgroup.inclusion hF)) (hl.comp_continuous
    (show Continuous (Subgroup.inclusion hF) from continuous_subtype_val.subtype_mk _))
    ⟨σ, ?_⟩ C S.J hC hJ
  rw [MonoidHom.comp_apply]
  exact hr (Subgroup.inclusion hF σ) g hg f hu
end Witness
theorem cancels_of_extracted (np : NoPacket) (lc : Witness.LightCoordination)
    [NumberField base]
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (he : Extracted base pr False A)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : base ≤ F),
      Motion G pr (fun t : ↥pr × ↥(GK F) =>
        A.T (t.1, Subgroup.inclusion (GK_antitone hF) t.2))) :
    Cancels G A.P := by
  intro scale M hM ν _ z hz β a ha x y hx hy H
  let : DecidableEq ν := Classical.typeDecidableEq ν
  have hx' : x = translate (glueCoords M.val z) (A.P.val.map scale.ι) := hx
  have hz' : ∀ i, glueCoords M.val z i ∈ scale.S := by
    rintro (⟨i,j⟩|i)
    exacts [hM i j, hz i]
  obtain ⟨κ, V, hv, hv', focus, L⟩ := he
  let lens := L.some
  obtain ⟨K, r, hK, hr, kw⟩ := H.kit_exists lc hv lens scale β _ hz' hx' a ha hy
  let F := base ⊔ K
  have ge : base ≤ F := le_sup_left
  obtain ⟨E, D, d, m, hE, admitPkt⟩ := H.prepare K F (GK_antitone ge) hv' lens hpr (hm F ge)
  obtain ⟨C, hC, build⟩ := H.exists_schedule D (fun J => max (r J) (max m (d + J)))
    (fun _ h => (hr _ h).max' (.max' (.const _) (.add (.const _) h)))
  apply np E C
  filter_upwards [build] with s h no
  obtain ⟨S, hs, model, hbudget, hsmall⟩ := h
  simp only [sup_le_iff] at hbudget
  obtain ⟨W⟩ := kw S hbudget.1
  refine no S.board hs _ _ _ model W.make (GK F) (GK_antitone ge)
    (GK_antitone (show K ≤ F from le_sup_right)) ?_
  intro p hp ep
  have hb : S.b < p.val := by
    have : Real.exp s ≤ (p.val : ℝ) := by
      rw [← Real.exp_log (show (0:ℝ) < p.val from Nat.cast_pos.mpr p.2.pos)]
      exact Real.exp_le_exp.mpr hp.1
    exact_mod_cast hsmall.trans_le this
  exact admitPkt S W C hC p (hbudget.2.1.trans_lt hb) ep hb (hbudget.2.2.trans_lt hb)
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
variable {K : IntermediateField ℚ ℂ} {I : Type*}
abbrev Op (K : IntermediateField ℚ ℂ) (I : Type*) :=
  ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ
structure Op.Natural (A : Op K I) : Prop where
  comm {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ} :
    X.IsHom Y f → f * A X = A Y * f
variable {A B : Op K I}
namespace Op.Natural
theorem T (i : I) : Natural (K := K) (fun X => (X.T i).val) where
  comm h := h.comm i
theorem zero : Natural (K := K) (I := I) (fun _ => 0) where
  comm _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
theorem one : Natural (K := K) (I := I) (fun _ => 1) where
  comm _ := by rw [Matrix.mul_one, Matrix.one_mul]
theorem add (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X + B X) where
  comm h := by rw [Matrix.mul_add, Matrix.add_mul, hA.comm h, hB.comm h]
theorem neg (hA : A.Natural) : Natural (fun X => -A X) where
  comm h := by rw [Matrix.mul_neg, Matrix.neg_mul, hA.comm h]
theorem sub (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X - B X) where
  comm h := by rw [Matrix.mul_sub, Matrix.sub_mul, hA.comm h, hB.comm h]
theorem mul (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X * B X) where
  comm h := by rw [← Matrix.mul_assoc, hA.comm h, Matrix.mul_assoc, hB.comm h, Matrix.mul_assoc]
theorem smul (hA : A.Natural) (c : ℂ) : Natural (fun X => c • A X) where
  comm h := by rw [Matrix.mul_smul, Matrix.smul_mul, hA.comm h]
theorem pow (hA : A.Natural) (k : ℕ) : Natural (fun X => A X ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul hA
theorem inv
    (F : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → GL n ℂ)
    (h : Natural (fun X => (F X).val)) :
    Natural (fun X => ((F X)⁻¹).val) where
  comm {n m _ _ _ _ X Y f} hf := by
    have aux := congrArg (fun a => ((F Y)⁻¹).val * (a * ((F X)⁻¹).val)) (h.comm hf)
    rw [Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc (F Y).val,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at aux
    exact aux.symm
theorem T_inv (i : I) : Natural (K := K) (fun X => ((X.T i)⁻¹).val) :=
  inv (fun X => X.T i) (T i)
end Op.Natural
namespace Subquotient
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m}
theorem exists_sandwich (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ),
    ∀ {A : Op K I}, A.Natural →
      A X = L.map (algebraMap ℚ ℂ) * A Y * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  obtain ⟨i', hi'rat, hi'inv⟩ := hi.rat.exists_leftInverse hi'
  obtain ⟨p', hp'rat, hp'inv⟩ := hp.rat.exists_rightInverse hp'
  have hL : IsRationalPoint ℚ (p * i') := fun σ hσ => by
    rw [twist_matrix_mul, hp.rat σ hσ, hi'rat σ hσ]
  have hR : IsRationalPoint ℚ (i * p') := fun σ hσ => by
    rw [twist_matrix_mul, hi.rat σ hσ, hp'rat σ hσ]
  obtain ⟨L, hL⟩ := isRationalPoint_matrix_iff_range.mp hL
  obtain ⟨R, hR⟩ := isRationalPoint_matrix_iff_range.mp hR
  refine ⟨L, R, fun {A} hA => ?_⟩
  rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (A Y), ← hA.comm hi,
    Matrix.mul_assoc i, Matrix.mul_assoc, ← Matrix.mul_assoc i', hi'inv, Matrix.one_mul,
    ← Matrix.mul_assoc, hA.comm hp, Matrix.mul_assoc, hp'inv, Matrix.mul_one]
theorem exists_sandwich_T (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ), ∀ i,
      (X.T i).val = L.map (algebraMap ℚ ℂ) * (Y.T i).val * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  exact ⟨L, R, fun i => hLR (.T i)⟩
theorem op_eq (h : X.Subquotient Y) (hA : A.Natural) (hB : B.Natural) (hY : A Y = B Y) :
    A X = B X := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  rw [hLR hA, hLR hB, hY]
theorem T_eq (h : X.Subquotient Y) {i j} (hY : Y.T i = Y.T j) :
    X.T i = X.T j :=
  Units.ext (h.op_eq (.T i) (.T j) (congrArg Units.val hY))
theorem T_one (h : X.Subquotient Y) {i} (hY : Y.T i = 1) : X.T i = 1 :=
  Units.ext (h.op_eq (.T i) .one (congrArg Units.val hY))
theorem T_mul (h : X.Subquotient Y) {i j k} (hY : Y.T k = Y.T i * Y.T j) :
    X.T k = X.T i * X.T j :=
  Units.ext (h.op_eq (.T k) (.mul (.T i) (.T j)) (congrArg Units.val hY))
theorem T_commute (h : X.Subquotient Y) {i j} (hY : Commute (Y.T i) (Y.T j)) :
    Commute (X.T i) (X.T j) :=
  Units.ext (h.op_eq (.mul (.T i) (.T j)) (.mul (.T j) (.T i)) (congrArg Units.val hY.eq))
theorem T_scalar (h : X.Subquotient Y) {i} {c : ℂˣ} (hY : Y.T i = c • 1) :
    X.T i = c • 1 :=
  Units.ext (h.op_eq (.T i) (.smul .one c.val) (congrArg Units.val hY))
end Subquotient
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Restrict ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.Groups
variable {K L : IntermediateField ℚ ℂ}
section
variable {X : Type} [HasSigma X]
lemma Fixes.weaken {σ : GalC} (h : Fixes σ L) (hKL : K ≤ L) : Fixes σ K :=
  fun x => h ⟨_, hKL x.prop⟩
lemma fixes_top_iff {σ : GalC} :
    Fixes σ (⊤ : IntermediateField ℚ ℂ) ↔ σ = .refl ℂ :=
  ⟨fun h => RingEquiv.ext (fun x => h ⟨x, trivial⟩), by rintro rfl x; rfl⟩
lemma IsRationalPoint.weaken {x : X} (h : IsRationalPoint K x) (hKL : K ≤ L) :
    IsRationalPoint L x :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma DefinedOver.weaken {s : Set X} (h : DefinedOver K s) (hKL : K ≤ L) :
    DefinedOver L s :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma isRationalPoint_top (x : X) :
    IsRationalPoint (⊤ : IntermediateField ℚ ℂ) x := by
  intro σ hσ
  rw [fixes_top_iff.mp hσ, twist_refl]
lemma definedOver_top (s : Set X) :
    DefinedOver (⊤ : IntermediateField ℚ ℂ) s := by
  intro σ hσ x hx
  rwa [fixes_top_iff.mp hσ, twist_refl]
end
namespace RSys
variable {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
lemma IsHom.restrict {f : Matrix m n ℂ} (h : X.IsHom Y f)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsHom (Y.restrict L r) f where
  rat := h.rat
  rat_dR := h.rat_dR.weaken hKL
  comm j := h.comm (r j)
lemma IsSub.restrict {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsSub S where
  defined := h.defined
  defined_dR := h.defined_dR.weaken hKL
  stable j := h.stable (r j)
lemma Subquotient.restrict (h : X.Subquotient Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).Subquotient (Y.restrict L r) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  exact ⟨u, Z.restrict L r, i, p, hi.restrict hKL r, hi', hp.restrict hKL r, hp'⟩
lemma GeneratedBy.restrict (h : X.GeneratedBy Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).GeneratedBy (Y.restrict L r) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.restrict hKL r⟩
section
variable (X Y L) (r : J → I)
lemma restrict_trivialSys :
    (trivialSys K I n).restrict L r = trivialSys L J n := rfl
lemma restrict_unit :
    (unit K I).restrict L r = unit L J := rfl
lemma restrict_sum :
    (X.sum Y).restrict L r = (X.restrict L r).sum (Y.restrict L r) := rfl
lemma restrict_tens :
    (X.tens Y).restrict L r = (X.restrict L r).tens (Y.restrict L r) := rfl
lemma restrict_dual :
    X.dual.restrict L r = (X.restrict L r).dual := rfl
lemma restrict_eval (e : TensorExpr) :
    (X.eval e).restrict L r = (X.restrict L r).eval e := rfl
lemma restrict_reindex (e : n ≃ m) :
    (X.reindex e).restrict L r = (X.restrict L r).reindex e := rfl
lemma restrict_changeFrames (b d) :
    (X.changeFrames b d).restrict L r = (X.restrict L r).changeFrames b d := rfl
lemma restrict_dR (f : Matrix m n ℂ) :
    (X.restrict L r).dR (Y.restrict L r) f = X.dR Y f := rfl
lemma restrict_dRSub (S : Submodule ℂ (n → ℂ)) :
    (X.restrict L r).dRSub S = X.dRSub S := rfl
@[simp]
lemma restrict_jump (σ : GalC) :
    (X.restrict L r).jump σ = X.jump σ := rfl
lemma restrict_restrict (M : IntermediateField ℚ ℂ) {J' : Type*} (r' : J' → J) :
    (X.restrict L r).restrict M r' = X.restrict M (r ∘ r') := rfl
lemma restrict_id :
    X.restrict K id = X := rfl
end
lemma Pred.TensorClosed.pre_restrict {p : Pred L J} (h : p.TensorClosed)
    (hKL : K ≤ L) (r : J → I) :
    Pred.TensorClosed (K := K) (fun {_} _ _ X => p (X.restrict L r)) where
  unit := h.unit
  sum {_ _} _ _ _ _ {_ _} ha hb := h.sum ha hb
  tens {_ _} _ _ _ _ {_ _} ha hb := h.tens ha hb
  dual {_} _ _ {_} ha := h.dual ha
  subquotient {_ _} _ _ _ _ {_ _} hb hsub := h.subquotient hb (hsub.restrict hKL r)
lemma Pred.Generate.restrict {p : Pred K I} {q : Pred L J} (h : p.Generate X)
    (hKL : K ≤ L) (r : J → I)
    (hp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃A : RSys K I n⦄,
      p A → q.Generate (A.restrict L r)) :
    q.Generate (X.restrict L r) :=
  generate_le (fun _ _ _ _ ha => hp ha) (q.tensorClosed_generate.pre_restrict hKL r) _ _ _ _ h
variable (X)
lemma group_restrict_le (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).group ≤ X.group :=
  (X.restrict L r).group_le X.zClosed_group X.definedOver_group
    (fun j => X.T_mem_group (r j))
    (fun _ hσ => X.jump_mem_group (hσ.weaken hKL))
lemma torsor_restrict_subset (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).torsor ⊆ X.torsor :=
  fun _ h => X.group_restrict_le hKL r h
section Top
variable (X : RSys ⊤ I n) (Y : RSys ⊤ I m)
lemma isHom_top_iff (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.T i).val = (Y.T i).val * f :=
  ⟨fun h => ⟨h.rat, h.comm⟩,
   fun h => ⟨h.1, isRationalPoint_top _, h.2⟩⟩
lemma isSub_top_iff (S : Submodule ℂ (n → ℂ)) :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ i, MatStable (X.T i).val S :=
  ⟨fun h => ⟨h.defined, h.stable⟩,
   fun h => ⟨h.1, definedOver_top _, h.2⟩⟩
lemma group_top_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) :
    X.group ≤ G := by
  refine X.group_le hG hQ hT (fun σ hσ => ?_)
  rw [fixes_top_iff.mp hσ, jump, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma group_top_eq :
    X.group = zSubgroupClosureOver ℚ (Set.range X.T) :=
  le_antisymm
    (X.group_top_le (zClosed_zSubgroupClosureOver ..)
      (definedOver_zSubgroupClosureOver _ _)
      (fun i => subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)))
    (zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr X.T_mem_group)
      X.zClosed_group X.definedOver_group)
end Top
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Gen ===
section
section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
lemma twist_glSum (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glSum (x, y)) = glSum (twist σ x, twist σ y) :=
  map_glSum σ.toRingHom x y
lemma twist_glTens (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glTens (x, y)) = glTens (twist σ x, twist σ y) :=
  map_glTens σ.toRingHom x y
lemma twist_glDual (σ : GalC) (x : GL n ℂ) :
    twist σ (glDual x) = glDual (twist σ x) :=
  map_glDual σ.toRingHom x
lemma twist_glReindex (σ : GalC) (e : n ≃ m) (x : GL n ℂ) :
    twist σ (glReindex e x) = glReindex e (twist σ x) :=
  map_glReindex σ.toRingHom e x
lemma TensorExpr.twist_eval (σ : GalC) (e : TensorExpr) (x : GL n ℂ) :
    twist σ (e.eval x) = e.eval (twist σ x) :=
  e.map_eval σ.toRingHom x
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : RSys K I n) (Y : RSys K I m)
@[simp]
lemma trivialSys_jump (σ) :
    (trivialSys K I n).jump σ = 1 := by
  simp [jump]
@[simp]
lemma unit_jump (σ) :
    (unit K I).jump σ = 1 := by
  simp [jump]
@[simp]
lemma sum_jump (σ) :
    (X.sum Y).jump σ = glSum (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [sum_P, twist_glSum, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma tens_jump (σ) :
    (X.tens Y).jump σ = glTens (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [tens_P, twist_glTens, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma dual_jump (σ) :
    X.dual.jump σ = glDual (X.jump σ) := by
  unfold jump
  rw [dual_P, twist_glDual, ← map_inv, ← map_mul]
@[simp]
lemma eval_jump (e : TensorExpr) (σ) :
    (X.eval e).jump σ = e.eval (X.jump σ) := by
  unfold jump
  rw [eval_P, TensorExpr.twist_eval, ← map_inv, ← map_mul]
@[simp]
lemma reindex_jump (e : n ≃ m) (σ) :
    (X.reindex e).jump σ = glReindex e (X.jump σ) := by
  unfold jump
  rw [reindex_P, twist_glReindex, ← map_inv, ← map_mul]
@[simp]
lemma trivialSys_gen (i) :
    (trivialSys K I n).gen i = 1 := by
  cases i
  · rfl
  · exact trivialSys_jump ..
@[simp]
lemma unit_gen (i) :
    (unit K I).gen i = 1 := by
  cases i
  · rfl
  · exact unit_jump ..
@[simp]
lemma sum_gen (i) :
    (X.sum Y).gen i = glSum (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact sum_jump ..
@[simp]
lemma tens_gen (i) :
    (X.tens Y).gen i = glTens (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact tens_jump ..
@[simp]
lemma dual_gen (i) :
    X.dual.gen i = glDual (X.gen i) := by
  cases i
  · rfl
  · exact dual_jump ..
@[simp]
lemma eval_gen (e : TensorExpr) (i) :
    (X.eval e).gen i = e.eval (X.gen i) := by
  cases i
  · rfl
  · exact eval_jump ..
@[simp]
lemma reindex_gen (e : n ≃ m) (i) :
    (X.reindex e).gen i = glReindex e (X.gen i) := by
  cases i
  · rfl
  · exact reindex_jump ..
@[simp]
lemma jump_refl : X.jump (.refl _) = 1 := by simp [jump]
lemma jump_trans (σ τ : GalC) :
    X.jump (σ.trans τ) = X.jump τ * twist τ (X.jump σ) := by
  simp only [jump, twist_trans, twist_mul, twist_inv, mul_assoc, mul_inv_cancel_left]
lemma jump_symm (σ : GalC) :
    X.jump σ.symm = twist σ.symm (X.jump σ)⁻¹ := by
  simp [jump]
@[simp]
lemma jump_one : X.jump 1 = 1 := X.jump_refl
lemma jump_mul (σ τ : GalC) :
    X.jump (σ * τ) = X.jump σ * twist σ (X.jump τ) :=
  X.jump_trans τ σ
lemma jump_inv (σ : GalC) :
    X.jump σ⁻¹ = twist σ⁻¹ (X.jump σ)⁻¹ :=
  X.jump_symm σ
lemma P_mul_jump (σ : GalC) :
    X.P * X.jump σ = twist σ X.P := by
  rw [jump, mul_inv_cancel_left]
lemma changeFrames_jump {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) {σ : GalC} (hσ : Fixes σ K) :
    (X.changeFrames b d).jump σ = b * X.jump σ * b⁻¹ := by
  simp only [jump, changeFrames_P, twist_mul, twist_inv, hd _ hσ, hb _ (.rat _),
    _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
lemma changeFrames_gen {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) (i : Gen K I) :
    (X.changeFrames b d).gen i = b * X.gen i * b⁻¹ := by
  cases i with
  | inl _ => rfl
  | inr σ => exact X.changeFrames_jump hb hd σ.property
def Gen.res (hKL : K ≤ L) (r : J → I) : Gen L J → Gen K I :=
  Sum.map r (fun σ => ⟨σ, σ.property.weaken hKL⟩)
@[simp]
lemma Gen.res_inl (hKL : K ≤ L) (r : J → I) (j : J) :
    Gen.res hKL r (.inl j) = .inl (r j) := rfl
@[simp]
lemma Gen.res_inr (hKL : K ≤ L) (r : J → I) (σ : {σ : GalC // Fixes σ L}) :
    Gen.res hKL r (.inr σ) = .inr ⟨σ, σ.property.weaken hKL⟩ := rfl
lemma restrict_gen (hKL : K ≤ L) (r : J → I) (i : Gen L J) :
    (X.restrict L r).gen i = X.gen (Gen.res hKL r i) := by
  cases i <;> rfl
structure Reads (r : Gen K I → J) (U : RSys L J n) (X : RSys K I n) : Prop where
  read (i) : U.T (r i) = X.gen i
variable {X Y} {r : Gen K I → J} {U : RSys L J n} {V : RSys L J m}
namespace Reads
lemma inl (h : Reads r U X) (i) :
    U.T (r (.inl i)) = X.T i :=
  h.read (.inl i)
lemma inr (h : Reads r U X) (σ : GalC) (hσ : Fixes σ K) :
    U.T (r (.inr ⟨σ, hσ⟩)) = X.jump σ :=
  h.read (.inr ⟨σ, hσ⟩)
lemma group_le (h : Reads r U X) : X.group ≤ U.group :=
  X.group_minimal U.zClosed_group U.definedOver_group fun i =>
    h.read i ▸ U.T_mem_group (r i)
lemma trivialSys :
    Reads r (trivialSys L J n) (trivialSys K I n) where
  read i := by rw [trivialSys_T, trivialSys_gen]
lemma unit :
    Reads r (unit L J) (unit K I) where
  read i := by rw [unit_T, unit_gen]
lemma sum (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.sum V) (X.sum Y) where
  read i := by rw [sum_T, sum_gen, h.read, h'.read]
lemma tens (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.tens V) (X.tens Y) where
  read i := by rw [tens_T, tens_gen, h.read, h'.read]
lemma dual (h : Reads r U X) :
    Reads r U.dual X.dual where
  read i := by rw [dual_T, dual_gen, h.read]
lemma eval (h : Reads r U X) (e : TensorExpr) :
    Reads r (U.eval e) (X.eval e) where
  read i := by rw [eval_T, eval_gen, h.read]
lemma reindex (h : Reads r U X) (e : n ≃ m) :
    Reads r (U.reindex e) (X.reindex e) where
  read i := by rw [reindex_T, reindex_gen, h.read]
lemma changeFrames (h : Reads r U X) {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) (d') :
    Reads r (U.changeFrames b d') (X.changeFrames b d) where
  read i := by rw [changeFrames_T, changeFrames_gen _ hb hd, h.read]
variable {M : IntermediateField ℚ ℂ} {A : Type*}
lemma restrict (h : Reads r U X) (hKM : K ≤ M) (s : A → I) :
    Reads (r ∘ Gen.res hKM s) U (X.restrict M s) where
  read i := by rw [restrict_gen _ hKM, Function.comp_apply, h.read]
lemma trans {s : Gen M A → I} {Y : RSys M A n}
    (h : Reads r U X) (h' : Reads s X Y) :
    Reads (fun i => r (.inl (s i))) U Y where
  read i := (h.inl _).trans (h'.read i)
lemma restrict_iff (M : IntermediateField ℚ ℂ) (s : A → J) (r : Gen K I → A) :
    Reads r (U.restrict M s) X ↔ Reads (s ∘ r) U X :=
  ⟨fun h => ⟨h.read⟩, fun h => ⟨h.read⟩⟩
lemma congr_T {W : RSys M A n} {s : Gen K I → A} (h : Reads r U X)
    (hw : ∀ i, W.T (s i) = U.T (r i)) :
    Reads s W X where
  read i := (hw i).trans (h.read i)
end Reads
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Rect ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
variable {l m n p : Type*} {R : Type*} [CommRing R]
section
variable [Fintype m]
lemma mat_cancel_left {A : Matrix l m R} (hA : Injective A.mulVec) {B C : Matrix m n R}
    (h : A * B = A * C) : B = C := by
  have hc (j : n) : B.col j = C.col j := hA (congrArg (fun M => col M j) h)
  exact Matrix.ext fun _ j => congrFun (hc j) _
lemma mbij_one [DecidableEq m] : Bijective (1 : Matrix m m R).mulVec :=
  (glLinear (1 : GL m R)).bijective
lemma minj_one [DecidableEq m] : Injective (1 : Matrix m m R).mulVec := mbij_one.1
lemma msurj_one [DecidableEq m] : Surjective (1 : Matrix m m R).mulVec := mbij_one.2
lemma mbij_gl [DecidableEq m] (a : GL m R) : Bijective a.val.mulVec :=
  (glLinear a).bijective
lemma minj_gl [DecidableEq m] (a : GL m R) : Injective a.val.mulVec := (mbij_gl a).1
lemma msurj_gl [DecidableEq m] (a : GL m R) : Surjective a.val.mulVec := (mbij_gl a).2
variable [Fintype n]
lemma mat_cancel_right {B : Matrix m n R} (hB : Surjective B.mulVec) {A C : Matrix l m R}
    (h : A * B = C * B) : A = C := by
  apply mulVec_injective
  funext y
  obtain ⟨x, rfl⟩ := hB y
  rw [mulVec_mulVec, mulVec_mulVec, h]
variable {A : Matrix l m R} {B : Matrix m n R}
lemma mat_mul_mulVec (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).mulVec = A.mulVec ∘ B.mulVec :=
  funext fun _ => (mulVec_mulVec ..).symm
lemma minj_mul (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma msurj_mul (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma mbij_mul (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma minj_of_mul (h : Injective (A * B).mulVec) : Injective B.mulVec := by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma msurj_of_mul (h : Surjective (A * B).mulVec) : Surjective A.mulVec := by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma minj_of_leftInverse [DecidableEq n] {C : Matrix n m R}
    (h : C * B = 1) : Injective B.mulVec :=
  minj_of_mul (A := C) (by rw [h]; exact minj_one)
lemma msurj_of_rightInverse [DecidableEq m] {C : Matrix n m R}
    (h : B * C = 1) : Surjective B.mulVec :=
  msurj_of_mul (B := C) (by rw [h]; exact msurj_one)
lemma exists_mat_inverse [DecidableEq m] [DecidableEq n] (h : Bijective B.mulVec) :
    ∃ C : Matrix n m R, C * B = 1 ∧ B * C = 1 := by
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.2
  refine ⟨C, mat_cancel_left h.1 ?_, hC⟩
  rw [← Matrix.mul_assoc, hC, Matrix.one_mul, Matrix.mul_one]
end
section
variable [Fintype m] [Fintype n]
variable {A : Matrix l m R} {B : Matrix m n R}
lemma minj_mul_iff_left (h : Bijective B.mulVec) :
    Injective (A * B).mulVec ↔ Injective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff' _ h
lemma minj_mul_iff_right (h : Injective A.mulVec) :
    Injective (A * B).mulVec ↔ Injective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff h _
lemma msurj_mul_iff_left (h : Surjective B.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff _ h
lemma msurj_mul_iff_right (h : Bijective A.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff' h _
lemma mbij_mul_iff_left (h : Bijective B.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff _ h
lemma mbij_mul_iff_right (h : Bijective A.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff' h _
end
section
variable [Fintype m] [DecidableEq m]
lemma gl_inv_mul_cancel_left (g : GL m R) (A : Matrix m n R) :
    (g⁻¹).val * (g.val * A) = A := by
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma gl_mul_inv_cancel_left (g : GL m R) (A : Matrix m n R) :
    g.val * ((g⁻¹).val * A) = A :=
  gl_inv_mul_cancel_left (g⁻¹) A
lemma gl_mul_inv_cancel_right (A : Matrix n m R) (g : GL m R) :
    A * g.val * (g⁻¹).val = A := by
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma gl_inv_mul_cancel_right (A : Matrix n m R) (g : GL m R) :
    A * (g⁻¹).val * g.val = A :=
  gl_mul_inv_cancel_right A (g⁻¹)
lemma gl_inv_mul_eq {g : GL m R} {A B : Matrix m n R} :
    (g⁻¹).val * A = B ↔ A = g.val * B :=
  ⟨by rintro rfl; rw [gl_mul_inv_cancel_left], by rintro rfl; rw [gl_inv_mul_cancel_left]⟩
lemma gl_mul_inv_eq {g : GL m R} {A B : Matrix n m R} :
    A * (g⁻¹).val = B ↔ A = B * g.val :=
  ⟨by rintro rfl; rw [gl_inv_mul_cancel_right], by rintro rfl; rw [gl_mul_inv_cancel_right]⟩
lemma eq_gl_inv_mul {g : GL m R} {A B : Matrix m n R} :
    A = (g⁻¹).val * B ↔ g.val * A = B :=
  eq_comm.trans (gl_inv_mul_eq.trans eq_comm)
lemma eq_gl_mul_inv {g : GL m R} {A B : Matrix n m R} :
    A = B * (g⁻¹).val ↔ A * g.val = B :=
  eq_comm.trans (gl_mul_inv_eq.trans eq_comm)
lemma gl_inv_mulVec_cancel (g : GL m R) (v : m → R) : (g⁻¹).val *ᵥ g.val *ᵥ v = v := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
lemma gl_mulVec_inv_cancel (g : GL m R) (v : m → R) : g.val *ᵥ (g⁻¹).val *ᵥ v = v :=
  gl_inv_mulVec_cancel (g⁻¹) v
end
section
variable {x x' x'' y y' y'' z z' : Type*} [Fintype x'] [Fintype y]
variable {f : Matrix y x R} {f' : Matrix y' x' R}
variable {A : Matrix x' x R} {B : Matrix y' y R}
lemma msq_mulVec [Fintype x] (h : f' * A = B * f) (v : x → R) :
    f' *ᵥ A *ᵥ v = B *ᵥ f *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
lemma msq_comp [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hg : g' * B = C * g) (hf : f' * A = B * f) :
    g' * f' * A = C * (g * f) := by
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
lemma msq_mul [Fintype x''] [Fintype y']
    {f'' : Matrix y'' x'' R} {A' : Matrix x'' x' R} {B' : Matrix y'' y' R}
    (h' : f'' * A' = B' * f') (h : f' * A = B * f) :
    f'' * (A' * A) = B' * B * f :=
  (msq_comp h'.symm h.symm).symm
lemma msq_cancel_left [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hg : g' * B = C * g) (hi : Injective g'.mulVec) (h : g' * f' * A = C * (g * f)) :
    f' * A = B * f := by
  apply mat_cancel_left hi
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hg, Matrix.mul_assoc]
lemma msq_cancel_right [Fintype x] [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hs : Surjective f.mulVec) (h : g' * f' * A = C * (g * f)) :
    g' * B = C * g := by
  apply mat_cancel_right hs
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hf, ← Matrix.mul_assoc, h]
lemma msq_map {S : Type*} [CommRing S] (φ : R →+* S) (h : f' * A = B * f) :
    f'.map φ * A.map φ = B.map φ * f.map φ := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]
lemma msq_id [Fintype x] [DecidableEq x] [DecidableEq x'] (A : Matrix x' x R) :
    (1 : Matrix x' x' R) * A = A * (1 : Matrix x x R) := by
  rw [Matrix.one_mul, Matrix.mul_one]
lemma msq_zero (A : Matrix x' x R) (B : Matrix y' y R) :
    (0 : Matrix y' x' R) * A = B * (0 : Matrix y x R) := by
  rw [Matrix.zero_mul, Matrix.mul_zero]
lemma msq_fromRows [Fintype z] {g : Matrix z x R} {g' : Matrix z' x' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hg : g' * A = C * g) :
    fromRows f' g' * A = fromBlocks B 0 0 C * fromRows f g := by
  rw [fromRows_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    zero_add, hf, hg]
lemma msq_fromCols [Fintype z'] {g : Matrix y z R} {g' : Matrix y' z' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hg : g' * C = B * g) :
    fromCols f' g' * fromBlocks A 0 0 C = B * fromCols f g := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero,
    zero_add, hf, hg]
variable {w w' : Type*} [Fintype z'] [Fintype w]
variable {g : Matrix w z R} {g' : Matrix w' z' R}
variable {C : Matrix z' z R} {D : Matrix w' w R}
lemma msq_sum (hf : f' * A = B * f) (hg : g' * C = D * g) :
    fromBlocks f' 0 0 g' * fromBlocks A 0 0 C = fromBlocks B 0 0 D * fromBlocks f 0 0 g := by
  simp only [fromBlocks_multiply, hf, hg, Matrix.zero_mul, Matrix.mul_zero]
lemma msq_tens (hf : f' * A = B * f) (hg : g' * C = D * g) :
    (f' ⊗ₖ g') * (A ⊗ₖ C) = (B ⊗ₖ D) * (f ⊗ₖ g) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hf, hg]
end
section
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma msq_inv (h : f' * a.val = b.val * f) :
    f * (a⁻¹).val = (b⁻¹).val * f' := by
  rw [gl_mul_inv_eq, Matrix.mul_assoc, h, gl_inv_mul_cancel_left]
lemma msq_dual (h : f' * a.val = b.val * f) :
    f'ᵀ * (glDual b).val = (glDual a).val * fᵀ := by
  rw [glDual_val, glDual_val, ← transpose_mul, ← transpose_mul, msq_inv h]
end
section
variable [Fintype n] (A : Matrix l m R) (B : Matrix m n R)
lemma mat_mem_ker {v : n → R} : v ∈ B.mulVecLin.ker ↔ B *ᵥ v = 0 := .rfl
lemma mat_mem_range {v : m → R} : v ∈ B.mulVecLin.range ↔ ∃ w, B *ᵥ w = v := .rfl
lemma mat_range_eq_top : B.mulVecLin.range = ⊤ ↔ Surjective B.mulVec :=
  LinearMap.range_eq_top
lemma mat_ker_eq_bot : B.mulVecLin.ker = ⊥ ↔ Injective B.mulVec :=
  LinearMap.ker_eq_bot
lemma mat_range_le {S : Submodule R (m → R)} :
    B.mulVecLin.range ≤ S ↔ ∀ j, B.col j ∈ S := by
  rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rfl
lemma mat_col_mem_range (j : n) : B.col j ∈ B.mulVecLin.range :=
  (mat_range_le B).mp le_rfl j
lemma mat_mulVecLin_injective : Injective (mulVecLin (m := m) (n := n) (R := R)) :=
  fun _ _ h => mulVec_injective (congrArg DFunLike.coe h)
variable [Fintype m]
lemma mat_range_le_ker : B.mulVecLin.range ≤ A.mulVecLin.ker ↔ A * B = 0 := by
  rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, ← mulVecLin_zero,
    mat_mulVecLin_injective.eq_iff]
lemma mat_range_mul :
    (A * B).mulVecLin.range = B.mulVecLin.range.map A.mulVecLin := by
  rw [mulVecLin_mul, LinearMap.range_comp]
lemma mat_ker_mul :
    (A * B).mulVecLin.ker = A.mulVecLin.ker.comap B.mulVecLin := by
  rw [mulVecLin_mul, LinearMap.ker_comp]
lemma mat_range_mul_le : (A * B).mulVecLin.range ≤ A.mulVecLin.range := by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range ..
lemma mat_le_ker_mul : B.mulVecLin.ker ≤ (A * B).mulVecLin.ker := by
  rw [mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp ..
variable {A B}
lemma mat_range_mul_of_surjective (h : Surjective B.mulVec) :
    (A * B).mulVecLin.range = A.mulVecLin.range := by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_of_range_eq_top _ ((mat_range_eq_top B).mpr h)
lemma mat_ker_mul_of_injective (h : Injective A.mulVec) :
    (A * B).mulVecLin.ker = B.mulVecLin.ker := by
  rw [mulVecLin_mul]
  exact LinearMap.ker_comp_of_ker_eq_bot _ ((mat_ker_eq_bot A).mpr h)
variable {C : Matrix l n R}
lemma mat_range_lift (h : C.mulVecLin.range ≤ A.mulVecLin.range) :
    ∃ B : Matrix m n R, A * B = C := by
  choose v hv using show ∀ j, ∃ w, A *ᵥ w = C.col j from (mat_range_le C).mp h
  exact ⟨(of v)ᵀ, Matrix.ext fun i j => congrFun (hv j) i⟩
lemma mat_range_lift_eq [DecidableEq m] [Fintype l] {D : Matrix m l R}
    (hD : D * A = 1) (h : C.mulVecLin.range ≤ A.mulVecLin.range) :
    A * (D * C) = C := by
  obtain ⟨B, rfl⟩ := mat_range_lift h
  rw [← Matrix.mul_assoc D, hD, Matrix.one_mul]
lemma mat_ker_desc_eq [DecidableEq m] {D : Matrix n m R}
    (hD : B * D = 1) (h : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    C * D * B = C := by
  classical
  have hr : (D * B - (1 : Matrix n n R)).mulVecLin.range ≤ B.mulVecLin.ker := by
    rw [mat_range_le_ker, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hD, Matrix.one_mul, sub_self]
  have := (mat_range_le_ker ..).mp (hr.trans h)
  rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
lemma mat_ker_desc (hB : Surjective B.mulVec) (h : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    ∃ A : Matrix l m R, A * B = C := by
  classical
  obtain ⟨D, hD⟩ := mulVec_surjective_iff_exists_right_inverse.mp hB
  exact ⟨_, mat_ker_desc_eq hD h⟩
end
section
variable [Fintype n] [DecidableEq n]
def glSub (a : GL n R) : Submodule R (n → R) ≃o Submodule R (n → R) :=
  Submodule.orderIsoMapComap (glLinear a)
variable (a b : GL n R) (S : Submodule R (n → R))
lemma glSub_eq_map : glSub a S = S.map a.val.mulVecLin := rfl
lemma mem_glSub {v : n → R} : v ∈ glSub a S ↔ (a⁻¹).val *ᵥ v ∈ S :=
  Submodule.mem_map_equiv (e := glLinear a) S
lemma glSub_eq_comap : glSub a S = S.comap (a⁻¹).val.mulVecLin :=
  Submodule.ext fun _ => mem_glSub ..
lemma glSub_inv : glSub (a⁻¹) = (glSub a).symm :=
  OrderIso.ext (funext (glSub_eq_comap (a⁻¹)))
lemma glSub_symm : (glSub a).symm = glSub (a⁻¹) := (glSub_inv a).symm
lemma gl_mem_glSub {v : n → R} : a.val *ᵥ v ∈ glSub a S ↔ v ∈ S := by
  rw [mem_glSub, gl_inv_mulVec_cancel]
lemma glSub_one : glSub 1 S = S := by
  rw [glSub_eq_map, Units.val_one, mulVecLin_one, Submodule.map_id]
lemma glSub_mul : glSub (a * b) S = glSub a (glSub b S) := by
  rw [glSub_eq_map, glSub_eq_map, glSub_eq_map, Units.val_mul, mulVecLin_mul, Submodule.map_comp]
end
section
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma msq_glSub_map (h : f' * a.val = b.val * f) (S : Submodule R (n → R)) :
    glSub b (S.map f.mulVecLin) = (glSub a S).map f'.mulVecLin := by
  rw [glSub_eq_map, glSub_eq_map, ← Submodule.map_comp, ← Submodule.map_comp,
    ← mulVecLin_mul, ← mulVecLin_mul, h]
lemma msq_glSub_comap (h : f' * a.val = b.val * f) (S : Submodule R (m → R)) :
    glSub a (S.comap f.mulVecLin) = (glSub b S).comap f'.mulVecLin := by
  rw [glSub_eq_comap, glSub_eq_comap, ← Submodule.comap_comp, ← Submodule.comap_comp,
    ← mulVecLin_mul, ← mulVecLin_mul, msq_inv h]
lemma msq_glSub_range (h : f' * a.val = b.val * f) :
    glSub b f.mulVecLin.range = f'.mulVecLin.range := by
  rw [glSub_eq_map, ← mat_range_mul, ← h, mat_range_mul_of_surjective (msurj_gl a)]
lemma msq_glSub_ker (h : f' * a.val = b.val * f) :
    glSub a f.mulVecLin.ker = f'.mulVecLin.ker := by
  rw [glSub_eq_comap, ← mat_ker_mul, msq_inv h, mat_ker_mul_of_injective (minj_gl _)]
end
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Stable ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
variable {n m R : Type*} [CommRing R] [Fintype n]
variable {A B : Matrix n n R} {S T : Submodule R (n → R)}
lemma matStable_iff_le_comap :
    MatStable A S ↔ S ≤ S.comap A.mulVecLin := .rfl
lemma matStable_iff_map_le :
    MatStable A S ↔ S.map A.mulVecLin ≤ S :=
  matStable_iff_le_comap.trans Submodule.map_le_iff_le_comap.symm
lemma MatStable.map_le (h : MatStable A S) : S.map A.mulVecLin ≤ S :=
  matStable_iff_map_le.mp h
lemma MatStable.le_comap (h : MatStable A S) : S ≤ S.comap A.mulVecLin := h
lemma MatStable.mem (h : MatStable A S) {v : n → R} (hv : v ∈ S) : A *ᵥ v ∈ S := h hv
lemma MatStable.mul (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A * B) S :=
  fun v hv => (mulVec_mulVec v A B) ▸ h (h' hv)
lemma MatStable.add (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A + B) S := by
  intro v hv
  rw [add_mulVec]
  exact S.add_mem (h hv) (h' hv)
lemma MatStable.smul (h : MatStable A S) (r : R) :
    MatStable (r • A) S := by
  intro v hv
  rw [smul_mulVec]
  exact S.smul_mem r (h hv)
lemma matStable_one [DecidableEq n] : MatStable 1 S := by
  intro v hv
  rwa [one_mulVec]
lemma matStable_zero : MatStable 0 S := by
  intro v _
  rw [zero_mulVec]
  exact S.zero_mem
def matStabilizer [DecidableEq n] (S : Submodule R (n → R)) :
    Subalgebra R (Matrix n n R) where
  carrier := {A | MatStable A S}
  add_mem' := MatStable.add
  mul_mem' := MatStable.mul
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact matStable_one.smul r
lemma mem_matStabilizer [DecidableEq n] : A ∈ matStabilizer S ↔ MatStable A S := .rfl
lemma matStable_top : MatStable A ⊤ := fun _ _ => trivial
lemma matStable_bot : MatStable A ⊥ :=
  Module.End.invtSubmodule.bot_mem A.mulVecLin
lemma MatStable.inf (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊓ T) :=
  Module.End.invtSubmodule.inf_mem (f := A.mulVecLin) h h'
lemma MatStable.sup (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊔ T) :=
  Module.End.invtSubmodule.sup_mem (f := A.mulVecLin) h h'
lemma MatStable.iInf {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨅ i, U i) := by
  rw [matStable_iff_map_le]
  exact le_iInf fun i => (Submodule.map_mono (iInf_le U i)).trans (h i).map_le
lemma MatStable.iSup {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨆ i, U i) := by
  rw [matStable_iff_le_comap]
  exact iSup_le fun i => (h i).le_comap.trans (Submodule.comap_mono (le_iSup U i))
lemma matStable_span_iff {s : Set (n → R)} :
    MatStable A (Submodule.span R s) ↔ ∀ v ∈ s, A *ᵥ v ∈ Submodule.span R s := by
  rw [matStable_iff_le_comap, Submodule.span_le]
  exact ⟨fun h _ hv => h hv, fun h _ hv => h _ hv⟩
lemma matStable_span_singleton_iff {v : n → R} :
    MatStable A (R ∙ v) ↔ A *ᵥ v ∈ R ∙ v := by
  simp only [matStable_span_iff, Set.mem_singleton_iff, forall_eq]
section
variable [Fintype m] {C : Matrix m m R} {f : Matrix m n R}
variable {U : Submodule R (m → R)}
lemma MatStable.map (h : MatStable A S) (hf : f * A = C * f) :
    MatStable C (S.map f.mulVecLin) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, h hv, msq_mulVec hf v⟩
lemma MatStable.comap (h : MatStable C U) (hf : f * A = C * f) :
    MatStable A (U.comap f.mulVecLin) := by
  intro v hv
  change f *ᵥ A *ᵥ v ∈ U
  rw [msq_mulVec hf]
  exact h hv
lemma matStable_range_iff :
    MatStable C f.mulVecLin.range ↔
      (C * f).mulVecLin.range ≤ f.mulVecLin.range := by
  rw [matStable_iff_map_le, mat_range_mul]
omit [Fintype m] in
lemma matStable_ker_iff :
    MatStable A f.mulVecLin.ker ↔
      f.mulVecLin.ker ≤ (f * A).mulVecLin.ker := by
  rw [matStable_iff_le_comap, mat_ker_mul]
lemma matStable_range (h : f * A = C * f) :
    MatStable C f.mulVecLin.range := by
  rw [matStable_range_iff, ← h]
  exact mat_range_mul_le ..
lemma matStable_ker (h : f * A = C * f) :
    MatStable A f.mulVecLin.ker := by
  rw [matStable_ker_iff, h]
  exact mat_le_ker_mul ..
lemma matStable_range_iff_exists :
    MatStable C f.mulVecLin.range ↔ ∃ A : Matrix n n R, f * A = C * f :=
  ⟨fun h => mat_range_lift (matStable_range_iff.mp h),
    fun ⟨_, h⟩ => matStable_range h⟩
lemma matStable_ker_iff_exists (hf : Surjective f.mulVec) :
    MatStable A f.mulVecLin.ker ↔ ∃ C : Matrix m m R, f * A = C * f := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := mat_ker_desc hf (matStable_ker_iff.mp h)
    exact ⟨C, hC.symm⟩
  · rintro ⟨_, h⟩
    exact matStable_ker h
end
section
variable [DecidableEq n] {g : GL n R}
lemma MatStable.inv (h : MatStable g.val S) : MatStable (g⁻¹).val S := by
  let f := S.mapQ S g.val.mulVecLin h.le_comap
  have hf (v) : f (S.mkQ ((g⁻¹).val *ᵥ v)) = S.mkQ v :=
    congrArg (⇑S.mkQ) (gl_mulVec_inv_cancel g v)
  have hi : Injective f := by
    apply OrzechProperty.injective_of_surjective_endomorphism
    intro w
    obtain ⟨v, rfl⟩ := S.mkQ_surjective w
    exact ⟨_, hf v⟩
  intro v hv
  rw [← S.ker_mkQ, LinearMap.mem_ker] at hv ⊢
  exact hi (by rw [hf, hv, map_zero])
lemma MatStable.mem_iff (h : MatStable g.val S) {v : n → R} :
    g.val *ᵥ v ∈ S ↔ v ∈ S :=
  ⟨fun hv => gl_inv_mulVec_cancel g v ▸ h.inv hv, fun hv => h hv⟩
lemma MatStable.comap_eq (h : MatStable g.val S) :
    S.comap g.val.mulVecLin = S :=
  Submodule.ext fun _ => h.mem_iff
lemma MatStable.glSub_eq (h : MatStable g.val S) :
    glSub g S = S :=
  (glSub_eq_comap g S).trans h.inv.comap_eq
lemma MatStable.map_eq (h : MatStable g.val S) :
    S.map g.val.mulVecLin = S := h.glSub_eq
lemma matStable_iff_glSub :
    MatStable g.val S ↔ glSub g S = S :=
  ⟨fun h => h.glSub_eq, fun h => matStable_iff_map_le.mpr h.le⟩
open scoped Pointwise
lemma glSub_eq_smul (g : GL n R) (S : Submodule R (n → R)) :
    glSub g S = g • S := rfl
def glSubStabilizer (S : Submodule R (n → R)) : Subgroup (GL n R) :=
  MulAction.stabilizer _ S
lemma mem_glSubStabilizer :
    g ∈ glSubStabilizer S ↔ MatStable g.val S :=
  matStable_iff_glSub.symm
end
lemma exists_gl_of_range_eq [DecidableEq n]
    {i j : Matrix m n R} (hi : Injective i.mulVec) (hj : Injective j.mulVec)
    (h : i.mulVecLin.range = j.mulVecLin.range) :
    ∃ a : GL n R, i * a.val = j := by
  obtain ⟨A, hA⟩ := mat_range_lift h.ge
  obtain ⟨B, hB⟩ := mat_range_lift h.le
  refine ⟨⟨A, B, mat_cancel_left hi ?_, mat_cancel_left hj ?_⟩, hA⟩
  · rw [← Matrix.mul_assoc, hA, hB, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hB, hA, Matrix.mul_one]
variable [Fintype m] [DecidableEq m]
lemma exists_gl_of_ker_eq {p q : Matrix m n R}
    (hp : Surjective p.mulVec) (hq : Surjective q.mulVec)
    (h : p.mulVecLin.ker = q.mulVecLin.ker) :
    ∃ b : GL m R, b.val * p = q := by
  obtain ⟨A, hA⟩ := mat_ker_desc hp h.le
  obtain ⟨B, hB⟩ := mat_ker_desc hq h.ge
  refine ⟨⟨A, B, mat_cancel_right hq ?_, mat_cancel_right hp ?_⟩, hA⟩
  · rw [Matrix.mul_assoc, hB, hA, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hA, hB, Matrix.one_mul]
variable [DecidableEq n] {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma exists_msq_of_glSub_range (hi : Injective f.mulVec) (hi' : Injective f'.mulVec)
    (h : glSub b f.mulVecLin.range = f'.mulVecLin.range) :
    ∃ a : GL n R, f' * a.val = b.val * f :=
  exists_gl_of_range_eq hi' (minj_mul (minj_gl b) hi) (by rw [mat_range_mul]; exact h.symm)
lemma exists_msq_of_glSub_ker (hs : Surjective f.mulVec) (hs' : Surjective f'.mulVec)
    (h : glSub a f.mulVecLin.ker = f'.mulVecLin.ker) :
    ∃ b : GL m R, f' * a.val = b.val * f := by
  have he : f.mulVecLin.ker = (f' * a.val).mulVecLin.ker := by
    rw [mat_ker_mul, ← h]
    exact ((glSub a).symm_apply_apply _).symm
  obtain ⟨b, hb⟩ := exists_gl_of_ker_eq hs (msurj_mul hs' (msurj_gl a)) he
  exact ⟨b, hb.symm⟩
lemma MatStable.lift_gl (h : MatStable b.val f.mulVecLin.range)
    (hi : Injective f.mulVec) :
    ∃ a : GL n R, f * a.val = b.val * f :=
  exists_msq_of_glSub_range hi hi h.glSub_eq
lemma MatStable.desc_gl (h : MatStable a.val f.mulVecLin.ker)
    (hs : Surjective f.mulVec) :
    ∃ b : GL m R, f * a.val = b.val * f :=
  exists_msq_of_glSub_ker hs hs h.glSub_eq
variable {G : Type*} [Monoid G]
lemma exists_lift_gl (ρ : G →* GL m R)
    (hi : Injective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.range) :
    ∃ σ : G →* GL n R, ∀ g, f * (σ g).val = (ρ g).val * f := by
  choose σ hσ using fun g => (h g).lift_gl hi
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_mul, Units.val_mul, Units.val_mul]
    exact (msq_mul (hσ _) (hσ _)).symm
lemma exists_desc_gl (ρ : G →* GL n R)
    (hs : Surjective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.ker) :
    ∃ σ : G →* GL m R, ∀ g, f * (ρ g).val = (σ g).val * f := by
  choose σ hσ using fun g => (h g).desc_gl hs
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_mul, Units.val_mul, Units.val_mul]
    exact msq_mul (hσ _) (hσ _)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.KroneckerRank ===
section
section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.RectField ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox
variable {l m n p R K : Type*} [CommRing R] [Field K]
section
lemma basisMap_toMatrix [DecidableEq n] (e : n ≃ m) :
    basisMap R e = e.symm.toPEquiv.toMatrix := by
  classical
  ext i j
  simp only [basisMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, e.symm_apply_eq]
lemma msq_basisMap [Fintype m] [Fintype p] (e : m ≃ l) (d : n ≃ p)
    (A : Matrix m n R) :
    basisMap R e * A = reindex e d A * basisMap R d := by
  rw [basisMap_mul, mul_basisMap]
  ext
  simp
lemma msq_glReindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (a : GL n R) :
    basisMap R e * a.val = (glReindex e a).val * basisMap R e :=
  msq_basisMap e e _
variable [Fintype m]
lemma basisMap_transpose_mulVec (f : n → m) (v : m → R) :
    (basisMap R f)ᵀ *ᵥ v = v ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, basisMap_apply]
lemma basisMap_mulVec_equiv (e : m ≃ n) (v : m → R) :
    basisMap R e *ᵥ v = v ∘ e.symm := by
  simpa only [basisMap_transpose, Equiv.symm_symm] using basisMap_transpose_mulVec e.symm v
lemma basisMap_symm_mul [DecidableEq n] (e : n ≃ m) :
    basisMap R e.symm * basisMap R e = 1 := by
  rw [← basisMap_transpose, basisMap_left_inv e.injective]
lemma basisMap_mul_symm [DecidableEq n] (e : m ≃ n) :
    basisMap R e * basisMap R e.symm = 1 :=
  basisMap_symm_mul e.symm
lemma mbij_basisMap [Fintype n] (e : m ≃ n) :
    Bijective (basisMap R e).mulVec := by
  classical
  exact ⟨minj_of_leftInverse (basisMap_symm_mul e),
    msurj_of_rightInverse (basisMap_mul_symm e)⟩
end
variable [Fintype m] [Fintype n]
lemma minj_transpose {A : Matrix m n K} :
    Injective Aᵀ.mulVec ↔ Surjective A.mulVec := by
  rw [injective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_transpose]
lemma msurj_transpose {A : Matrix m n K} :
    Surjective Aᵀ.mulVec ↔ Injective A.mulVec :=
  (minj_transpose (A := Aᵀ)).symm
lemma minj_iff_leftInverse [DecidableEq n] {A : Matrix m n K} :
    Injective A.mulVec ↔ ∃ B : Matrix n m K, B * A = 1 := by
  refine ⟨?_, fun ⟨_, h⟩ => minj_of_leftInverse h⟩
  rw [← msurj_transpose, mulVec_surjective_iff_exists_right_inverse]
  rintro ⟨C, hC⟩
  exact ⟨Cᵀ, by simpa using congrArg transpose hC⟩
section
variable [Fintype l] [Fintype p]
variable {A : Matrix m n K} {B : Matrix l p K}
lemma minj_kronecker (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A ⊗ₖ B).mulVec := by
  rw [injective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma msurj_kronecker (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A ⊗ₖ B).mulVec := by
  rw [surjective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma mbij_kronecker (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A ⊗ₖ B).mulVec :=
  ⟨minj_kronecker hA.1 hB.1, msurj_kronecker hA.2 hB.2⟩
end
section
variable [Fintype p] {A : Matrix l n R} {B : Matrix m p R}
omit [Fintype m]
lemma fromBlocks_mulVec_eq (A : Matrix l n R) (B : Matrix m p R) :
    (fromBlocks A 0 0 B).mulVec =
      vecSumEquiv l m R ∘ Prod.map A.mulVec B.mulVec ∘ (vecSumEquiv n p R).symm := by
  funext x
  obtain ⟨w, rfl⟩ := (vecSumEquiv n p R).surjective x
  rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact fromBlocks_mulVec_vecSumEquiv ..
lemma minj_sum (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).injective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.injective)
lemma msurj_sum (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).surjective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.surjective)
lemma mbij_sum (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).bijective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.bijective)
end
open Module (finrank)
lemma exists_minj_range (S : Submodule K (m → K)) (h : finrank K S = Fintype.card n) :
    ∃ A : Matrix m n K, Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := K) (n → K) S (by rw [Module.finrank_pi, h])
  obtain ⟨A, hA⟩ := toLin'.surjective (S.subtype.comp e.toLinearMap)
  refine ⟨A, ?_, ?_⟩
  · change Injective (toLin' A)
    rw [hA]
    exact S.subtype_injective.comp e.injective
  · rw [← toLin'_apply', hA,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
lemma minj_exists_rows_unit [DecidableEq n] {A : Matrix m n K} (h : Injective A.mulVec) :
    ∃ f : n ↪ m, IsUnit (A.submatrix f id) := by
  obtain ⟨f, hf⟩ := A.exists_independent_rows ((injective_mulVec_iff_rank A).mp h).ge
  exact ⟨f, linearIndependent_rows_iff_isUnit.mp hf⟩
lemma exists_mat_pivot [DecidableEq n] (S : Submodule K (m → K))
    (h : finrank K S = Fintype.card n) :
    ∃ (A : Matrix m n K) (f : n ↪ m),
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨B, hi, rfl⟩ := exists_minj_range S h
  obtain ⟨f, u, hu⟩ := minj_exists_rows_unit hi
  refine ⟨B * (u⁻¹).val, f, minj_mul hi (minj_gl _),
    mat_range_mul_of_surjective (msurj_gl _), ?_⟩
  change B.submatrix f id * (u⁻¹).val = 1
  rw [← hu, Units.mul_inv]
omit [Fintype m] in
lemma mat_pivot_unique [DecidableEq n] {f : n → m} {A B : Matrix m n R}
    (hA : A.submatrix f id = 1) (hB : B.submatrix f id = 1)
    (h : A.mulVecLin.range ≤ B.mulVecLin.range) : A = B := by
  obtain ⟨C, rfl⟩ := mat_range_lift h
  change B.submatrix f id * C = 1 at hA
  rw [hB, Matrix.one_mul] at hA
  rw [hA, Matrix.mul_one]
lemma finrank_glSub [DecidableEq n] (g : GL n K) (S : Submodule K (n → K)) :
    finrank K (glSub g S) = finrank K S :=
  (LinearEquiv.finrank_map_eq (glLinear g) S)
def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)
lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl
section
variable {S T : Submodule R (n → R)}
lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _
lemma dotPerp_anti (h : S ≤ T) : dotPerp T ≤ dotPerp S :=
  fun _ hv => mem_dotPerp.mpr fun _ hw => mem_dotPerp.mp hv _ (h hw)
lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)
lemma le_dotPerp : S ≤ dotPerp T ↔ T ≤ dotPerp S :=
  ⟨le_dotPerp_of_le_dotPerp, le_dotPerp_of_le_dotPerp⟩
lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl
lemma dotPerp_sup (S T : Submodule R (n → R)) :
    dotPerp (S ⊔ T) = dotPerp S ⊓ dotPerp T := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, sup_le_iff, le_inf_iff]
  exact and_congr le_dotPerp le_dotPerp
lemma dotPerp_iSup {ι : Sort*} (S : ι → Submodule R (n → R)) :
    dotPerp (⨆ i, S i) = ⨅ i, dotPerp (S i) := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun _ => le_dotPerp
lemma dotPerp_bot : dotPerp (⊥ : Submodule R (n → R)) = ⊤ :=
  top_unique (le_dotPerp_of_le_dotPerp bot_le)
lemma dotPerp_top : dotPerp (⊤ : Submodule R (n → R)) = ⊥ := by
  classical
  refine bot_unique fun v hv => ?_
  change v = 0
  funext i
  simpa using mem_dotPerp.mp hv (Pi.single i 1) trivial
lemma dotPerp_map (S : Submodule R (n → R)) (A : Matrix m n R) :
    dotPerp (S.map A.mulVecLin) = (dotPerp S).comap Aᵀ.mulVecLin := by
  ext v
  rw [mem_dotPerp, Submodule.mem_comap, mem_dotPerp, mulVecLin_apply]
  simp only [transpose_mulVec_dotProduct]
  refine ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, ?_⟩
  rintro h _ ⟨w, hw, rfl⟩
  exact h w hw
lemma dotPerp_range (A : Matrix m n R) :
    dotPerp A.mulVecLin.range = Aᵀ.mulVecLin.ker := by
  rw [← Submodule.map_top, dotPerp_map, dotPerp_top, Submodule.comap_bot]
lemma dotPerp_glSub [DecidableEq n] (g : GL n R) (S : Submodule R (n → R)) :
    dotPerp (glSub g S) = glSub (glDual g) (dotPerp S) := by
  rw [glSub_eq_map, dotPerp_map, glSub_eq_comap, glDual_inv_val]
lemma MatStable.dotPerp_transpose {A : Matrix n n R} (h : MatStable A S) :
    MatStable Aᵀ (dotPerp S) := by
  rw [matStable_iff_le_comap, ← dotPerp_map]
  exact dotPerp_anti h.map_le
lemma MatStable.dotPerp_dual [DecidableEq n] {g : GL n R} (h : MatStable g.val S) :
    MatStable (glDual g).val (dotPerp S) :=
  h.inv.dotPerp_transpose
end
lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]
@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp,
    add_comm, finrank_add_finrank_dotPerp]
lemma dotPerp_injective : Injective (dotPerp (R := K) (n := n)) :=
  Function.Involutive.injective dotPerp_dotPerp
lemma dotPerp_le_iff {S T : Submodule K (n → K)} :
    dotPerp S ≤ dotPerp T ↔ T ≤ S := by rw [le_dotPerp, dotPerp_dotPerp]
lemma dotPerp_inf (S T : Submodule K (n → K)) :
    dotPerp (S ⊓ T) = dotPerp S ⊔ dotPerp T := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_sup, dotPerp_dotPerp, dotPerp_dotPerp]
lemma dotPerp_iInf {ι : Sort*} (S : ι → Submodule K (n → K)) :
    dotPerp (⨅ i, S i) = ⨆ i, dotPerp (S i) := by
  apply dotPerp_injective
  simp only [dotPerp_iSup, dotPerp_dotPerp]
lemma dotPerp_comap (S : Submodule K (m → K)) (A : Matrix m n K) :
    dotPerp (S.comap A.mulVecLin) = (dotPerp S).map Aᵀ.mulVecLin := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_map, dotPerp_dotPerp, transpose_transpose]
lemma dotPerp_ker (A : Matrix m n K) :
    dotPerp A.mulVecLin.ker = Aᵀ.mulVecLin.range := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_range, transpose_transpose]
lemma mat_ker_le_iff_exists_mul [Fintype l]
    {B : Matrix m n K} {C : Matrix l n K} :
    B.mulVecLin.ker ≤ C.mulVecLin.ker ↔ ∃ A : Matrix l m K, A * B = C := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← dotPerp_le_iff, dotPerp_ker, dotPerp_ker] at h
    obtain ⟨A, hA⟩ := mat_range_lift h
    exact ⟨Aᵀ, by simpa using congrArg transpose hA⟩
  · rintro ⟨A, rfl⟩
    exact mat_le_ker_mul ..
open Function (Exact)
lemma mat_exact_iff {A : Matrix m n R} {B : Matrix l m R} :
    Exact A.mulVec B.mulVec ↔ B.mulVecLin.ker = A.mulVecLin.range :=
  LinearMap.exact_iff (f := A.mulVecLin) (g := B.mulVecLin)
lemma mat_exact_mul {A : Matrix m n R} {B : Matrix l m R} (h : Exact A.mulVec B.mulVec) :
    B * A = 0 :=
  (mat_range_le_ker ..).mp (mat_exact_iff.mp h).ge
lemma mat_exact_transpose [Fintype l] {A : Matrix m n K} {B : Matrix l m K} :
    Exact Bᵀ.mulVec Aᵀ.mulVec ↔ Exact A.mulVec B.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← dotPerp_range, ← dotPerp_ker,
    dotPerp_injective.eq_iff, eq_comm]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Rational ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective)
open MatrixApprox
open Module (finrank)
variable {K : Type} [Field K] [Algebra K ℂ]
class TwistSMul (X : Type) [HasSigma X] [SMul ℂ X] : Prop where
  twist_smul : ∀ (σ : GalC) (c : ℂ) (x : X), twist σ (c • x) = (twist σ c) • twist σ x
export TwistSMul (twist_smul)
instance : TwistSMul ℂ where
  twist_smul := twist_mul
instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] [∀ i, SMul ℂ (X i)]
    [∀ i, TwistSMul (X i)] : TwistSMul (∀ i, X i) where
  twist_smul σ c x := funext fun i => twist_smul σ c (x i)
instance {m n X : Type} [HasSigma X] [SMul ℂ X] [TwistSMul X] :
    TwistSMul (Matrix m n X) :=
  inferInstanceAs (TwistSMul (m → n → X))
lemma IsRationalPoint.csmul {X : Type} [HasSigma X] [SMul ℂ X] [TwistSMul X]
    {c : ℂ} {x : X} (hc : IsRationalPoint K c) (hx : IsRationalPoint K x) :
    IsRationalPoint K (c • x) := by
  intro σ h
  rw [twist_smul, hc σ h, hx σ h]
section
variable {X : Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X] [TwistAdd X] [TwistSMul X]
local instance _linst_of_ringEquiv.{_su0, _su1} {R₁ : Type _su0} {R₂ : Type _su1} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (e : R₁ →+* R₂) (e.symm : R₂ →+* R₁) := RingHomInvPair.of_ringEquiv e
local instance _linst_of_ringEquiv_symm.{_su0, _su1} {R₁ : Type _su0} {R₂ : Type _su1} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (e.symm : R₂ →+* R₁) (e : R₁ →+* R₂) := RingHomInvPair.of_ringEquiv_symm e
def twistSemiLinear (σ : GalC) : X ≃ₛₗ[(σ : ℂ →+* ℂ)] X where
  __ := twistAddEquiv σ
  map_smul' := twist_smul σ
lemma twistSemiLinear_apply (σ : GalC) (x : X) :
    twistSemiLinear σ x = twist σ x := rfl
def twistSub (σ : GalC) : Submodule ℂ X ≃o Submodule ℂ X :=
  Submodule.orderIsoMapComap (twistSemiLinear σ)
variable (σ : GalC) (S : Submodule ℂ X)
lemma coe_twistSub : (twistSub σ S : Set X) = twist σ '' SetLike.coe S := rfl
lemma mem_twistSub {x : X} :
    x ∈ twistSub σ S ↔ twist σ.symm x ∈ S :=
  Submodule.mem_map_equiv (e := twistSemiLinear σ) S
lemma twist_mem_twistSub {x : X} :
    twist σ x ∈ twistSub σ S ↔ x ∈ S := by rw [mem_twistSub, twist_symm_twist]
lemma symm_twistSub : (twistSub (X := X) σ).symm = twistSub σ.symm :=
  OrderIso.ext (funext fun S => Submodule.ext fun _ => (mem_twistSub σ.symm S).symm)
lemma twistSub_trans (σ τ : GalC) (S : Submodule ℂ X) :
    twistSub (σ.trans τ) S = twistSub τ (twistSub σ S) := by
  apply SetLike.coe_injective
  rw [coe_twistSub, coe_twistSub, coe_twistSub, Set.image_image,
    funext (twist_trans σ τ : ∀ x : X, _)]
lemma twistSub_span (s : Set X) :
    twistSub σ (Submodule.span ℂ s) = Submodule.span ℂ (twist σ '' s) :=
  Submodule.map_span (twistSemiLinear σ).toLinearMap _
variable {σ S}
lemma DefinedOver.twistSub_eq (h : DefinedOver K (SetLike.coe S)) (hσ : Fixes σ K) :
    twistSub σ S = S :=
  SetLike.coe_injective ((coe_twistSub σ S).trans (h.image_twist hσ))
lemma definedOver_iff_twistSub :
    DefinedOver K (SetLike.coe S) ↔ ∀ σ, Fixes σ K → twistSub σ S = S := by
  refine ⟨fun h _ hσ => h.twistSub_eq hσ, fun h σ hσ x hx => ?_⟩
  change twist σ x ∈ S
  rw [← h σ hσ, twist_mem_twistSub]
  exact hx
lemma DefinedOver.sub_span {s : Set X} (hs : DefinedOver K s) :
    DefinedOver K (SetLike.coe (Submodule.span ℂ s)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_span, hs.image_twist hσ]
lemma IsRationalPoint.definedOver_span {x : X} (hx : IsRationalPoint K x) :
    DefinedOver K (SetLike.coe (ℂ ∙ x)) :=
  (definedOver_singleton_iff.mpr hx).sub_span
lemma definedOver_sub_top :
    DefinedOver K (SetLike.coe (⊤ : Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_top _
lemma definedOver_sub_bot :
    DefinedOver K (SetLike.coe (⊥ : Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_bot _
lemma DefinedOver.sub_sup {T : Submodule ℂ X}
    (h : DefinedOver K (SetLike.coe S)) (h' : DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊔ T)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_sup, h.twistSub_eq hσ, h'.twistSub_eq hσ]
lemma DefinedOver.sub_iSup {ι : Sort*} {U : ι → Submodule ℂ X}
    (h : ∀ i, DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨆ i, U i)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iSup]
  exact iSup_congr fun i => (h i).twistSub_eq hσ
lemma DefinedOver.sub_inf {T : Submodule ℂ X}
    (h : DefinedOver K (SetLike.coe S)) (h' : DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊓ T)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_inf, h.twistSub_eq hσ, h'.twistSub_eq hσ]
lemma DefinedOver.sub_iInf {ι : Sort*} {U : ι → Submodule ℂ X}
    (h : ∀ i, DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨅ i, U i)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iInf]
  exact iInf_congr fun i => (h i).twistSub_eq hσ
end
variable {l m n p : Type}
lemma twist_basisMap (σ : GalC) (f : n → m) :
    twist σ (basisMap ℂ f) = basisMap ℂ f :=
  basisMap_map ℂ f σ
lemma isRationalPoint_basisMap (f : n → m) :
    IsRationalPoint K (basisMap ℂ f) :=
  fun σ _ => twist_basisMap σ f
lemma twist_kronecker (σ : GalC) (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    twist σ (A ⊗ₖ B) = twist σ A ⊗ₖ twist σ B := by
  ext
  exact map_mul σ _ _
lemma twist_vecTensor (σ : GalC) (v : n → ℂ) (w : m → ℂ) :
    twist σ (vecTensor v w) = vecTensor (twist σ v) (twist σ w) :=
  funext fun _ => map_mul σ _ _
lemma twist_fromRows (σ : GalC) (A : Matrix m n ℂ) (B : Matrix l n ℂ) :
    twist σ (fromRows A B) = fromRows (twist σ A) (twist σ B) :=
  fromRows_map A B σ
lemma twist_fromCols (σ : GalC) (A : Matrix m n ℂ) (B : Matrix m p ℂ) :
    twist σ (fromCols A B) = fromCols (twist σ A) (twist σ B) :=
  fromCols_map A B σ
lemma twist_submatrix (σ : GalC) (A : Matrix m n ℂ) (f : l → m) (g : p → n) :
    twist σ (A.submatrix f g) = (twist σ A).submatrix f g := rfl
namespace IsRationalPoint
variable {A : Matrix m n ℂ}
lemma mat_mul [Fintype n] {B : Matrix n p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A * B) := by
  intro σ hσ
  rw [twist_matrix_mul, h σ hσ, h' σ hσ]
lemma mulVec [Fintype n] {B : n → ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A *ᵥ B) := by
  intro σ hσ
  rw [twist_matrix_mulVec, h σ hσ, h' σ hσ]
lemma kronecker {B : Matrix l p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A ⊗ₖ B) := by
  intro σ hσ
  rw [twist_kronecker, h σ hσ, h' σ hσ]
lemma fromRows {B : Matrix l n ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (fromRows A B) := by
  intro σ hσ
  rw [twist_fromRows, h σ hσ, h' σ hσ]
lemma fromCols {B : Matrix m p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (fromCols A B) := by
  intro σ hσ
  rw [twist_fromCols, h σ hσ, h' σ hσ]
lemma fromBlocks {B : Matrix m p ℂ} {C : Matrix l n ℂ} {D : Matrix l p ℂ}
    (hA : IsRationalPoint K A) (hB : IsRationalPoint K B)
    (hC : IsRationalPoint K C) (hD : IsRationalPoint K D) :
    IsRationalPoint K (fromBlocks A B C D) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (hA.fromCols hB).fromRows (hC.fromCols hD)
lemma transpose (h : IsRationalPoint K A) : IsRationalPoint K Aᵀ := by
  intro σ hσ
  rw [twist_matrix_transpose, h σ hσ]
lemma submatrix (h : IsRationalPoint K A) (f : l → m) (g : p → n) :
    IsRationalPoint K (A.submatrix f g) := by
  intro σ hσ
  rw [twist_submatrix, h σ hσ]
lemma col (h : IsRationalPoint K A) (j : n) : IsRationalPoint K (A.col j) :=
  isRationalPoint_pi_iff.mpr fun i => isRationalPoint_matrix_iff.mp h i j
lemma vecTensor {v : n → ℂ} {w : m → ℂ}
    (h : IsRationalPoint K v) (h' : IsRationalPoint K w) :
    IsRationalPoint K (vecTensor v w) := by
  intro σ hσ
  rw [twist_vecTensor, h σ hσ, h' σ hσ]
lemma gl_val [Fintype n] [DecidableEq n] {g : GL n ℂ} (h : IsRationalPoint K g) :
    IsRationalPoint K g.val :=
  isRationalPoint_gl_iff.mp h
lemma mat_cancel_left [Fintype n] {B : Matrix n p ℂ}
    (hA : IsRationalPoint K A) (hi : Injective A.mulVec)
    (h : IsRationalPoint K (A * B)) : IsRationalPoint K B := by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul, hA σ hσ] at h
  exact Groups.mat_cancel_left hi h
lemma mat_cancel_right [Fintype n] [Fintype m] {B : Matrix l m ℂ}
    (hA : IsRationalPoint K A) (hs : Surjective A.mulVec)
    (h : IsRationalPoint K (B * A)) : IsRationalPoint K B := by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul, hA σ hσ] at h
  exact Groups.mat_cancel_right hs h
end IsRationalPoint
variable [Fintype n]
lemma twistSub_map (σ : GalC) (A : Matrix m n ℂ) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (S.map A.mulVecLin) =
      (twistSub σ S).map (twist σ A).mulVecLin := by
  apply SetLike.coe_injective
  rw [coe_twistSub, Submodule.map_coe, Submodule.map_coe, coe_twistSub,
    Set.image_image, Set.image_image]
  exact congrArg (· '' (SetLike.coe S)) (funext (twist_matrix_mulVec σ A))
lemma twistSub_comap (σ : GalC) (A : Matrix m n ℂ) (S : Submodule ℂ (m → ℂ)) :
    twistSub σ (S.comap A.mulVecLin) =
      (twistSub σ S).comap (twist σ A).mulVecLin := by
  ext
  rw [mem_twistSub, Submodule.mem_comap, Submodule.mem_comap, mem_twistSub,
    mulVecLin_apply, mulVecLin_apply, twist_matrix_mulVec, twist_symm_twist]
lemma twistSub_range (σ : GalC) (A : Matrix m n ℂ) :
    twistSub σ A.mulVecLin.range = (twist σ A).mulVecLin.range := by
  rw [← Submodule.map_top, twistSub_map, map_top, Submodule.map_top]
lemma twistSub_ker (σ : GalC) (A : Matrix m n ℂ) :
    twistSub σ A.mulVecLin.ker = (twist σ A).mulVecLin.ker := by
  rw [← Submodule.comap_bot, twistSub_comap, map_bot, Submodule.comap_bot]
lemma twistSub_glSub [DecidableEq n] (σ : GalC) (g : GL n ℂ) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (glSub g S) = glSub (twist σ g) (twistSub σ S) :=
  twistSub_map ..
lemma twistSub_dotPerp (σ : GalC) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (dotPerp S) = dotPerp (twistSub σ S) := by
  obtain ⟨A, _, h⟩ := exists_minj_range S (Fintype.card_fin _).symm
  rw [← h, twistSub_range, dotPerp_range, dotPerp_range, twistSub_ker,
    twist_matrix_transpose]
variable {S : Submodule ℂ (n → ℂ)} {T : Submodule ℂ (m → ℂ)} {A : Matrix m n ℂ}
lemma matStable_twist_iff {B : Matrix n n ℂ} (σ : GalC) :
    MatStable (twist σ B) (twistSub σ S) ↔ MatStable B S := by
  rw [matStable_iff_map_le, matStable_iff_map_le, ← twistSub_map, OrderIso.le_iff_le]
lemma MatStable.twist {B : Matrix n n ℂ} (h : MatStable B S) (σ : GalC) :
    MatStable (twist σ B) (twistSub σ S) :=
  (matStable_twist_iff σ).mpr h
lemma DefinedOver.mat_map (h : DefinedOver K (SetLike.coe S)) (hA : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (S.map A.mulVecLin)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_map, h.twistSub_eq hσ, hA σ hσ]
lemma DefinedOver.mat_comap (h : DefinedOver K (SetLike.coe T)) (hA : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (T.comap A.mulVecLin)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_comap, h.twistSub_eq hσ, hA σ hσ]
lemma IsRationalPoint.definedOver_range (h : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.range) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_range, h σ hσ]
lemma IsRationalPoint.definedOver_ker (h : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.ker) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_ker, h σ hσ]
lemma DefinedOver.dotPerp (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (dotPerp S)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_dotPerp, h.twistSub_eq hσ]
variable [Fintype m]
lemma DefinedOver.exists_mat_pivot [DecidableEq m]
    (h : DefinedOver K (SetLike.coe S)) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (A : Matrix n m ℂ) (f : m ↪ n), IsRationalPoint K A ∧
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨A, f, hi, rfl, he⟩ := Groups.exists_mat_pivot S hd
  refine ⟨A, f, ?_, hi, rfl, he⟩
  intro σ hσ
  apply mat_pivot_unique _ he
  · rw [← twistSub_range, h.twistSub_eq hσ]
  · rw [← twist_submatrix, he, twist_one]
lemma DefinedOver.exists_minj_range
    (h : DefinedOver K (SetLike.coe S)) (hd : finrank ℂ S = Fintype.card m) :
    ∃ A : Matrix n m ℂ, IsRationalPoint K A ∧ Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  obtain ⟨A, _, hr, hi, he, _⟩ := h.exists_mat_pivot hd
  exact ⟨A, hr, hi, he⟩
lemma DefinedOver.exists_msurj_ker (h : DefinedOver K (SetLike.coe S))
    (hd : finrank ℂ (Groups.dotPerp S) = Fintype.card m) :
    ∃ A : Matrix m n ℂ, IsRationalPoint K A ∧ Surjective A.mulVec ∧ A.mulVecLin.ker = S := by
  obtain ⟨A, hr, hi, he⟩ := h.dotPerp.exists_minj_range hd
  refine ⟨Aᵀ, hr.transpose, msurj_transpose.mpr hi, ?_⟩
  rw [← dotPerp_range, he, dotPerp_dotPerp]
lemma DefinedOver.span_rat (h : DefinedOver K (SetLike.coe S)) :
    Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S := by
  obtain ⟨A, hr, _, he⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  rw [← he]
  exact le_antisymm (Submodule.span_le.mpr fun _ hv => hv.1)
    ((mat_range_le A).mpr fun j => Submodule.subset_span ⟨mat_col_mem_range A j, hr.col j⟩)
lemma definedOver_iff_span_rat :
    DefinedOver K (SetLike.coe S) ↔
      Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S := by
  refine ⟨DefinedOver.span_rat, fun h => ?_⟩
  rw [← h]
  exact (DefinedOver.of_isRationalPoint (fun _ hv => hv.2)).sub_span
lemma DefinedOver.le_of_rat (h : DefinedOver K (SetLike.coe S))
    {U : Submodule ℂ (n → ℂ)}
    (h' : ∀ v ∈ S, IsRationalPoint K v → v ∈ U) :
    S ≤ U := by
  rw [← h.span_rat, Submodule.span_le]
  exact fun _ hv => h' _ hv.1 hv.2
lemma DefinedOver.span_rat_of_range
    {X : Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X]
    {U : Submodule ℂ X} (h : DefinedOver K (SetLike.coe U))
    (f : (n → ℂ) →ₗ[ℂ] X) (hf : EquivariantOver K f) (hu : U ≤ f.range) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
  have hc : DefinedOver K (SetLike.coe (U.comap f)) := h.preimage hf
  apply (Submodule.map_comap_eq_self hu).ge.trans
  rw [Submodule.map_le_iff_le_comap]
  exact hc.le_of_rat fun _ hv hr => Submodule.subset_span ⟨hv, hr.map hf⟩
lemma DefinedOver.span_rat_matrix {U : Submodule ℂ (Matrix m n ℂ)}
    (h : DefinedOver K (SetLike.coe U)) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U := by
  let f : (m × n → ℂ) →ₗ[ℂ] Matrix m n ℂ :=
    { toFun := fun v => of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact h.span_rat_of_range f (fun _ _ _ => rfl)
    (fun M _ => ⟨fun ij => M ij.1 ij.2, rfl⟩)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Hom ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_eq_iff {f d : Matrix m n ℂ} :
    X.dR Y f = d ↔ d * X.P.val = Y.P.val * f := by
  rw [dR, gl_mul_inv_eq, eq_comm]
lemma dR_comm (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f :=
  (X.dR_eq_iff Y).mp rfl
lemma dR_comm_inv (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f :=
  msq_inv (X.dR_comm Y f)
lemma dR_add (f g : Matrix m n ℂ) :
    X.dR Y (f + g) = X.dR Y f + X.dR Y g := by
  simp only [dR, Matrix.mul_add, Matrix.add_mul]
lemma dR_smul (c : ℂ) (f : Matrix m n ℂ) :
    X.dR Y (c • f) = c • X.dR Y f := by
  simp only [dR, Matrix.mul_smul, Matrix.smul_mul]
def dREquiv : Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun := X.dR Y
  map_add' := X.dR_add Y
  map_smul' := X.dR_smul Y
  invFun := fun d => (Y.P⁻¹).val * (d * X.P.val)
  left_inv f := by simp only [dR_comm, gl_inv_mul_cancel_left]
  right_inv d := by simp only [dR_eq_iff, gl_mul_inv_cancel_left]
lemma dR_injective : Injective (X.dR Y) := (X.dREquiv Y).injective
lemma dR_surjective : Surjective (X.dR Y) := (X.dREquiv Y).surjective
@[simp]
lemma dR_zero : X.dR Y 0 = 0 := map_zero (X.dREquiv Y)
lemma dR_neg (f : Matrix m n ℂ) : X.dR Y (-f) = -X.dR Y f :=
  map_neg (X.dREquiv Y) f
lemma dR_sub (f g : Matrix m n ℂ) :
    X.dR Y (f - g) = X.dR Y f - X.dR Y g :=
  map_sub (X.dREquiv Y) f g
@[simp]
lemma dR_one : X.dR X 1 = 1 :=
  (X.dR_eq_iff X).mpr (msq_id _)
lemma dR_mul (g : Matrix l m ℂ) (f : Matrix m n ℂ) :
    X.dR Z (g * f) = Y.dR Z g * X.dR Y f :=
  (X.dR_eq_iff Z).mpr (msq_comp (Y.dR_comm Z g) (X.dR_comm Y f))
lemma minj_dR {f : Matrix m n ℂ} :
    Injective (X.dR Y f).mulVec ↔ Injective f.mulVec := by
  rw [dR, minj_mul_iff_left (mbij_gl _), minj_mul_iff_right (minj_gl _)]
lemma msurj_dR {f : Matrix m n ℂ} :
    Surjective (X.dR Y f).mulVec ↔ Surjective f.mulVec := by
  rw [dR, msurj_mul_iff_left (msurj_gl _), msurj_mul_iff_right (mbij_gl _)]
lemma mbij_dR {f : Matrix m n ℂ} :
    Bijective (X.dR Y f).mulVec ↔ Bijective f.mulVec :=
  and_congr (X.minj_dR Y) (X.msurj_dR Y)
lemma exact_dR {f : Matrix m n ℂ} {g : Matrix l m ℂ} :
    Exact (X.dR Y f).mulVec (Y.dR Z g).mulVec ↔ Exact f.mulVec g.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← msq_glSub_range (X.dR_comm Y f),
    ← msq_glSub_ker (Y.dR_comm Z g), EmbeddingLike.apply_eq_iff_eq]
lemma dR_fromRows (f : Matrix m n ℂ) (g : Matrix l n ℂ) :
    X.dR (Y.sum Z) (fromRows f g) = fromRows (X.dR Y f) (X.dR Z g) :=
  (X.dR_eq_iff _).mpr (msq_fromRows (X.dR_comm Y f) (X.dR_comm Z g))
lemma dR_fromCols (f : Matrix l n ℂ) (g : Matrix l m ℂ) :
    (X.sum Y).dR Z (fromCols f g) = fromCols (X.dR Z f) (Y.dR Z g) :=
  (dR_eq_iff _ _).mpr (msq_fromCols (X.dR_comm Z f) (Y.dR_comm Z g))
lemma dR_fromBlocks (a : Matrix l n ℂ) (b : Matrix l m ℂ)
    (c : Matrix p n ℂ) (d : Matrix p m ℂ) :
    (X.sum Y).dR (Z.sum W) (fromBlocks a b c d) =
      fromBlocks (X.dR Z a) (Y.dR Z b) (X.dR W c) (Y.dR W d) := by
  rw [← fromRows_fromCols_eq_fromBlocks, dR_fromRows, dR_fromCols, dR_fromCols,
    fromRows_fromCols_eq_fromBlocks]
lemma dR_tens (f : Matrix m n ℂ) (g : Matrix p l ℂ) :
    (X.tens Z).dR (Y.tens W) (f ⊗ₖ g) = X.dR Y f ⊗ₖ Z.dR W g :=
  (dR_eq_iff _ _).mpr (msq_tens (X.dR_comm Y f) (Z.dR_comm W g))
lemma dR_dual (f : Matrix m n ℂ) :
    Y.dual.dR X.dual fᵀ = (X.dR Y f)ᵀ :=
  (dR_eq_iff _ _).mpr (msq_dual (X.dR_comm Y f))
lemma dR_changeFrames (b d : GL n ℂ) :
    X.dR (X.changeFrames b d) b.val = d.val := by
  rw [dR_eq_iff, changeFrames_P, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma twist_dR_eq_iff (σ : GalC) (f : Matrix m n ℂ) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * twist σ f := by
  let d := X.dR Y f
  have h : twist σ d * (twist σ X.P).val = (twist σ Y.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm Y f)
  constructor
  · intro he
    change twist σ d = d at he
    rw [he] at h
    exact msq_mul (X.dR_comm_inv Y f) h
  · intro he
    apply mat_cancel_right (msurj_gl (twist σ X.P))
    refine h.trans (Eq.symm ?_)
    rw [← P_mul_jump, ← P_mul_jump, Units.val_mul, Units.val_mul]
    exact msq_mul (X.dR_comm Y f) he
variable {X Y Z W} {f : Matrix m n ℂ}
lemma twist_dR_eq_iff_of_rat (hr : IsRationalPoint ℚ f) (σ : GalC) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * f := by
  rw [twist_dR_eq_iff, hr σ (.rat σ)]
lemma IsHom.jump_comm (h : X.IsHom Y f) {σ : GalC} (hσ : Fixes σ K) :
    f * (X.jump σ).val = (Y.jump σ).val * f :=
  (twist_dR_eq_iff_of_rat h.rat σ).mp (h.rat_dR σ hσ)
lemma IsHom.gen_comm (h : X.IsHom Y f) (i : Gen K I) :
    f * (X.gen i).val = (Y.gen i).val * f := by
  cases i with
  | inl i => exact h.comm i
  | inr σ => exact h.jump_comm σ.property
lemma isHom_iff_gen :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.gen i).val = (Y.gen i).val * f :=
  ⟨fun h => ⟨h.rat, h.gen_comm⟩,
    fun ⟨hr, h⟩ => ⟨hr, fun σ hσ => (twist_dR_eq_iff_of_rat hr σ).mpr (h (.inr ⟨σ, hσ⟩)),
      fun i => h (.inl i)⟩⟩
lemma IsHom.of_gen {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.IsHom Y f := by
  rw [isHom_iff_gen]
  refine ⟨h.rat, fun i => ?_⟩
  obtain ⟨j, hX, hY⟩ := h' i
  rw [hX, hY]
  exact h.gen_comm j
lemma IsHom.of_reads {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f) {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.IsHom Y f :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm, (hY.read i).symm⟩
lemma isHom_zero (X : RSys K I n) (Y : RSys K I m) : X.IsHom Y 0 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_zero, fun _ => msq_zero ..⟩
lemma isHom_id (X : RSys K I n) : X.IsHom X 1 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_one, fun _ => msq_id _⟩
lemma isHom_id_iff {U : RSys K I n} :
    X.IsHom U 1 ↔ ∀ i, X.gen i = U.gen i := by
  simp only [isHom_iff_gen, isRationalPoint_one, true_and, Matrix.one_mul, Matrix.mul_one,
    Units.ext_iff]
lemma isHom_trivialSys_iff :
    (trivialSys K I n).IsHom (trivialSys K I m) f ↔ IsRationalPoint ℚ f := by
  simp [isHom_iff_gen]
namespace IsHom
lemma comp {g : Matrix l m ℂ} (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z (g * f) :=
  isHom_iff_gen.mpr ⟨hg.rat.mat_mul hf.rat,
    fun i => msq_comp (hg.gen_comm i) (hf.gen_comm i)⟩
lemma add {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f + g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.add hg.rat, fun i => ?_⟩
  rw [Matrix.add_mul, hf.gen_comm, hg.gen_comm, Matrix.mul_add]
lemma csmul (hf : X.IsHom Y f) {c : ℂ} (hc : IsRationalPoint ℚ c) :
    X.IsHom Y (c • f) := by
  rw [isHom_iff_gen]
  refine ⟨hc.csmul hf.rat, fun i => ?_⟩
  rw [Matrix.smul_mul, hf.gen_comm, Matrix.mul_smul]
lemma smul (hf : X.IsHom Y f) (q : ℚ) : X.IsHom Y (q • f) := by
  rw [← algebraMap_smul ℂ q f]
  exact hf.csmul (isRationalPoint_algebraMap _)
end IsHom
variable (X Y) in
def homSpace : Submodule ℚ (Matrix m n ℂ) where
  carrier := {f | X.IsHom Y f}
  zero_mem' := X.isHom_zero Y
  add_mem' := IsHom.add
  smul_mem' q _ h := IsHom.smul h q
lemma mem_homSpace : f ∈ X.homSpace Y ↔ X.IsHom Y f := .rfl
namespace IsHom
lemma neg (hf : X.IsHom Y f) : X.IsHom Y (-f) :=
  (X.homSpace Y).neg_mem hf
lemma sub {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  (X.homSpace Y).sub_mem hf hg
lemma finsetSum {ι : Type*} {s : Finset ι} {g : ι → Matrix m n ℂ}
    (h : ∀ i ∈ s, X.IsHom Y (g i)) : X.IsHom Y (∑ i ∈ s, g i) :=
  (X.homSpace Y).sum_mem h
lemma fromRows {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Z g) :
    X.IsHom (Y.sum Z) (fromRows f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromRows hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromRows (hf.gen_comm i) (hg.gen_comm i)
lemma fromCols {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom Y g) :
    (X.sum Z).IsHom Y (fromCols f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromCols hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromCols (hf.gen_comm i) (hg.gen_comm i)
lemma fromBlocks {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ}
    (ha : X.IsHom Z a) (hb : Y.IsHom Z b) (hc : X.IsHom W c) (hd : Y.IsHom W d) :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)
lemma sum {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.sum Z).IsHom (Y.sum W) (Matrix.fromBlocks f 0 0 g) :=
  hf.fromBlocks (isHom_zero ..) (isHom_zero ..) hg
lemma tens {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.tens Z).IsHom (Y.tens W) (f ⊗ₖ g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.kronecker hg.rat, fun i => ?_⟩
  rw [tens_gen, tens_gen, glTens_val, glTens_val]
  exact msq_tens (hf.gen_comm i) (hg.gen_comm i)
lemma dual (hf : X.IsHom Y f) : Y.dual.IsHom X.dual fᵀ := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.transpose, fun i => ?_⟩
  rw [dual_gen, dual_gen]
  exact msq_dual (hf.gen_comm i)
end IsHom
lemma isHom_dual_iff : Y.dual.IsHom X.dual fᵀ ↔ X.IsHom Y f :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma isHom_changeFrames_iff (b d : GL n ℂ) :
    X.IsHom (X.changeFrames b d) b.val ↔
      IsRationalPoint ℚ b ∧ IsRationalPoint K d := by
  rw [isRationalPoint_gl_iff, isRationalPoint_gl_iff, ← dR_changeFrames X b d]
  refine ⟨fun h => ⟨h.rat, h.rat_dR⟩, fun h => ⟨h.1, h.2, fun i => ?_⟩⟩
  rw [changeFrames_T, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma isHom_changeFrames {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) :
    X.IsHom (X.changeFrames b d) b.val :=
  (isHom_changeFrames_iff ..).mpr ⟨hb, hd⟩
lemma IsHom.exists_changeFrames {U : RSys K I n} {b : GL n ℂ}
    (h : X.IsHom U b.val) :
    ∃ d, IsRationalPoint K d ∧ U = X.changeFrames b d := by
  let d := U.P * b * X.P⁻¹
  refine ⟨d, isRationalPoint_gl_iff.mpr h.rat_dR, RSys.ext ?_ (funext fun i => ?_)⟩
  · rw [changeFrames_P]
    exact (show U.P * b * X.P⁻¹ * X.P * b⁻¹ = U.P by
      rw [inv_mul_cancel_right, mul_inv_cancel_right]).symm
  · rw [changeFrames_T, Units.ext_iff, Units.val_mul, Units.val_mul, h.comm,
      gl_mul_inv_cancel_right]
namespace IsHom
lemma cancel_left {g : Matrix l m ℂ} (hg : Y.IsHom Z g)
    (hi : Injective g.mulVec) (h : X.IsHom Z (g * f)) :
    X.IsHom Y f :=
  isHom_iff_gen.mpr
    ⟨hg.rat.mat_cancel_left hi h.rat,
      fun i => msq_cancel_left (hg.gen_comm i) hi (h.gen_comm i)⟩
lemma cancel_right {g : Matrix l m ℂ} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) (h : X.IsHom Z (g * f)) :
    Y.IsHom Z g :=
  isHom_iff_gen.mpr
    ⟨hf.rat.mat_cancel_right hs h.rat,
      fun i => msq_cancel_right (hf.gen_comm i) hs (h.gen_comm i)⟩
lemma exists_inverse (hf : X.IsHom Y f) (hb : Bijective f.mulVec) :
    ∃ g : Matrix n m ℂ, Y.IsHom X g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨g, h1, h2⟩ := exists_mat_inverse hb
  exact ⟨g, hf.cancel_left hb.1 (h2.symm ▸ Y.isHom_id), h1, h2⟩
lemma inv {U : RSys K I n} {b : GL n ℂ} (h : X.IsHom U b.val) :
    U.IsHom X (b⁻¹).val :=
  h.cancel_left (minj_gl _) (by rw [Units.mul_inv]; exact U.isHom_id)
lemma lift {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hg : Z.IsHom Y g) (h : g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r : Matrix n l ℂ, Z.IsHom X r ∧ f * r = g := by
  obtain ⟨r, rfl⟩ := mat_range_lift h
  exact ⟨r, hf.cancel_left hi hg, rfl⟩
lemma desc {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hs : Surjective f.mulVec)
    (hg : X.IsHom Z g) (h : f.mulVecLin.ker ≤ g.mulVecLin.ker) :
    ∃ r : Matrix l m ℂ, Y.IsHom Z r ∧ r * f = g := by
  obtain ⟨r, rfl⟩ := mat_ker_desc hs h
  exact ⟨r, hf.cancel_right hs hg, rfl⟩
end IsHom
lemma Subquotient.of_mono_epi {p : Matrix l n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hp : X.IsHom Z p) (hs : Surjective p.mulVec) :
    Z.Subquotient Y :=
  ⟨.of n, X, f, p, hf, hi, hp, hs⟩
lemma Subquotient.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Subquotient Y :=
  .of_mono_epi hf hi X.isHom_id msurj_one
lemma Subquotient.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Subquotient X :=
  .of_mono_epi X.isHom_id minj_one hf hs
lemma Subquotient.refl (X : RSys K I n) : X.Subquotient X :=
  .of_mono X.isHom_id minj_one
lemma Subquotient.generatedBy (h : X.Subquotient Y) : X.GeneratedBy Y :=
  ⟨.x, h⟩
lemma GeneratedBy.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.GeneratedBy Y :=
  (Subquotient.of_mono hf hi).generatedBy
lemma GeneratedBy.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.GeneratedBy X :=
  (Subquotient.of_epi hf hs).generatedBy
lemma GeneratedBy.refl (X : RSys K I n) : X.GeneratedBy X :=
  (Subquotient.refl X).generatedBy
variable (X Y) in
def Isomorphic : Prop :=
  ∃ f : Matrix m n ℂ, X.IsHom Y f ∧ Bijective f.mulVec
lemma IsHom.isomorphic (hf : X.IsHom Y f) (hb : Bijective f.mulVec) : X.Isomorphic Y :=
  ⟨f, hf, hb⟩
namespace Isomorphic
lemma refl (X : RSys K I n) : X.Isomorphic X := X.isHom_id.isomorphic mbij_one
lemma symm (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, h1, h2⟩ := hf.exists_inverse hb
  exact hg.isomorphic ⟨minj_of_leftInverse h2, msurj_of_rightInverse h1⟩
lemma trans (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) : X.Isomorphic Z := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hg.comp hf).isomorphic (mbij_mul hg' hf')
lemma subquotient (h : X.Isomorphic Y) : X.Subquotient Y := by
  obtain ⟨_, hf, hb⟩ := h
  exact .of_mono hf hb.1
lemma gen_eq {U : RSys K I n} (h : ∀ i, X.gen i = U.gen i) :
    X.Isomorphic U :=
  (isHom_id_iff.mpr h).isomorphic mbij_one
lemma sum (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.sum Z).Isomorphic (Y.sum W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.sum hg).isomorphic (mbij_sum hf' hg')
lemma tens (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.tens Z).Isomorphic (Y.tens W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.tens hg).isomorphic (mbij_kronecker hf' hg')
lemma dual (h : X.Isomorphic Y) : X.dual.Isomorphic Y.dual := by
  obtain ⟨_, hf, hi, hs⟩ := h.symm
  exact hf.dual.isomorphic ⟨minj_transpose.mpr hs, msurj_transpose.mpr hi⟩
lemma eval (h : X.Isomorphic Y) (e : TensorExpr) :
    (X.eval e).Isomorphic (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact Isomorphic.refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Isomorphic
lemma Subquotient.card_le (h : X.Subquotient Y) :
    Fintype.card n ≤ Fintype.card m := by
  obtain ⟨_, _, i, p, _, hi, _, hp⟩ := h
  rw [← (surjective_mulVec_iff_rank p).mp hp]
  refine p.rank_le_card_width.trans ?_
  rw [← (injective_mulVec_iff_rank i).mp hi]
  exact i.rank_le_card_height
lemma Subquotient.isomorphic (h : X.Subquotient Y)
    (hle : Fintype.card m ≤ Fintype.card n) :
    X.Isomorphic Y := by
  obtain ⟨u, V, i, p, hi, hi', hp, hp'⟩ := h
  have h1 := (Subquotient.of_mono hi hi').card_le
  have h2 := (Subquotient.of_epi hp hp').card_le
  have his : Surjective i.mulVec :=
    (surjective_mulVec_iff_rank i).mpr (((injective_mulVec_iff_rank i).mp hi').trans
      (le_antisymm h1 (hle.trans h2)))
  have hpi : Injective p.mulVec :=
    (injective_mulVec_iff_rank p).mpr (((surjective_mulVec_iff_rank p).mp hp').trans
      (le_antisymm h2 (h1.trans hle)))
  exact (hp.isomorphic ⟨hpi, hp'⟩).symm.trans (hi.isomorphic ⟨hi', his⟩)
lemma Isomorphic.card_eq (h : X.Isomorphic Y) : Fintype.card n = Fintype.card m :=
  le_antisymm h.subquotient.card_le h.symm.subquotient.card_le
lemma isomorphic_iff_subquotient : X.Isomorphic Y ↔ X.Subquotient Y ∧ Y.Subquotient X :=
  ⟨fun h => ⟨h.subquotient, h.symm.subquotient⟩,
   fun h => h.1.isomorphic h.2.card_le⟩
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Sub ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
open Module (finrank)
variable (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ))
variable (f : Matrix m n ℂ)
lemma dRSub_eq_glSub : X.dRSub S = glSub X.P S := rfl
lemma dRSub_injective : Injective X.dRSub := (glSub X.P).injective
lemma finrank_dRSub : finrank ℂ (X.dRSub S) = finrank ℂ S :=
  finrank_glSub X.P S
lemma P_mem_dRSub (v : n → ℂ) :
    X.P.val *ᵥ v ∈ X.dRSub S ↔ v ∈ S :=
  gl_mem_glSub X.P S
lemma dRSub_map :
    Y.dRSub (S.map f.mulVecLin) = (X.dRSub S).map (X.dR Y f).mulVecLin :=
  msq_glSub_map (X.dR_comm Y f) S
lemma dRSub_comap :
    X.dRSub (T.comap f.mulVecLin) = (Y.dRSub T).comap (X.dR Y f).mulVecLin :=
  msq_glSub_comap (X.dR_comm Y f) T
lemma dRSub_range : Y.dRSub f.mulVecLin.range = (X.dR Y f).mulVecLin.range :=
  msq_glSub_range (X.dR_comm Y f)
lemma dRSub_ker : X.dRSub f.mulVecLin.ker = (X.dR Y f).mulVecLin.ker :=
  msq_glSub_ker (X.dR_comm Y f)
lemma dRSub_dotPerp : X.dual.dRSub (dotPerp S) = dotPerp (X.dRSub S) :=
  (dotPerp_glSub _ _).symm
lemma twistSub_dRSub (σ : GalC) :
    twistSub σ (X.dRSub S) = X.dRSub (glSub (X.jump σ) (twistSub σ S)) := by
  rw [dRSub_eq_glSub, twistSub_glSub, ← P_mul_jump, glSub_mul, dRSub_eq_glSub]
variable {X Y Z W S T f}
lemma definedOver_dRSub_iff (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (X.dRSub S)) ↔
      ∀ σ, Fixes σ K → MatStable (X.jump σ).val S := by
  rw [definedOver_iff_twistSub]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [twistSub_dRSub, h.twistSub_eq hσ, X.dRSub_injective.eq_iff, matStable_iff_glSub]
lemma IsSub.stable_jump (hs : X.IsSub S) {σ : GalC} (hσ : Fixes σ K) :
    MatStable (X.jump σ).val S :=
  (definedOver_dRSub_iff (hs.defined.of_rat K)).mp hs.defined_dR σ hσ
lemma IsSub.stable_gen (hs : X.IsSub S) (i : Gen K I) :
    MatStable (X.gen i).val S := by
  cases i with
  | inl i => exact hs.stable i
  | inr σ => exact hs.stable_jump σ.property
lemma isSub_iff_gen :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ i, MatStable (X.gen i).val S :=
  ⟨fun h => ⟨h.defined, h.stable_gen⟩,
    fun ⟨hd, h⟩ =>
      ⟨hd, (definedOver_dRSub_iff (hd.of_rat K)).mpr (fun σ hσ => h (.inr ⟨σ, hσ⟩)),
        fun i => h (.inl i)⟩⟩
lemma IsSub.of_gen {U : RSys L J n} (h : U.IsSub S)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j) : X.IsSub S := by
  refine isSub_iff_gen.mpr ⟨h.defined, fun i => ?_⟩
  obtain ⟨j, hj⟩ := h' i
  rw [hj]
  exact h.stable_gen j
lemma IsSub.of_reads {U : RSys L J n} (h : U.IsSub S)
    {r : Gen K I → J} (hX : Reads r U X) : X.IsSub S :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm⟩
lemma isSub_top (X : RSys K I n) : X.IsSub ⊤ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_top, fun _ => matStable_top⟩
lemma isSub_bot (X : RSys K I n) : X.IsSub ⊥ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_bot, fun _ => matStable_bot⟩
namespace IsSub
lemma sup {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊔ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_sup h'.defined,
    fun j => (h.stable_gen j).sup (h'.stable_gen j)⟩
lemma iSup {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨆ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iSup fun i => (h i).defined,
    fun j => MatStable.iSup fun i => (h i).stable_gen j⟩
lemma inf {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊓ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_inf h'.defined,
    fun j => (h.stable_gen j).inf (h'.stable_gen j)⟩
lemma iInf {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨅ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iInf fun i => (h i).defined,
    fun j => MatStable.iInf fun i => (h i).stable_gen j⟩
lemma map (h : X.IsSub S) (hf : X.IsHom Y f) :
    Y.IsSub (S.map f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_map hf.rat,
    fun i => (h.stable_gen i).map (hf.gen_comm i)⟩
lemma comap (h : Y.IsSub T) (hf : X.IsHom Y f) :
    X.IsSub (T.comap f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_comap hf.rat,
    fun i => (h.stable_gen i).comap (hf.gen_comm i)⟩
lemma dual (h : X.IsSub S) : X.dual.IsSub (dotPerp S) := by
  refine isSub_iff_gen.mpr ⟨h.defined.dotPerp, fun i => ?_⟩
  rw [dual_gen]
  exact (h.stable_gen i).dotPerp_dual
end IsSub
lemma isSub_dual_iff : X.dual.IsSub (dotPerp S) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, IsSub.dual⟩
  rw [← dotPerp_dotPerp S]
  exact h.dual
lemma IsHom.range (hf : X.IsHom Y f) : Y.IsSub f.mulVecLin.range := by
  rw [← Submodule.map_top]
  exact X.isSub_top.map hf
lemma IsHom.ker (hf : X.IsHom Y f) : X.IsSub f.mulVecLin.ker := by
  rw [← Submodule.comap_bot]
  exact Y.isSub_bot.comap hf
lemma IsHom.isSub_map_iff (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    Y.IsSub (S.map f.mulVecLin) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  rw [← Submodule.comap_map_eq_of_injective (f := f.mulVecLin) hi S]
  exact h.comap hf
lemma IsHom.isSub_comap_iff (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    X.IsSub (T.comap f.mulVecLin) ↔ Y.IsSub T := by
  refine ⟨fun h => ?_, fun h => h.comap hf⟩
  rw [← Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs T]
  exact h.map hf
lemma exists_mono_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hi : Injective f.mulVec) (hi' : Injective d.mulVec)
    (hd : Y.dRSub f.mulVecLin.range = d.mulVecLin.range)
    (h : ∀ i, MatStable (Y.T i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_range (b := Y.P) hi hi' hd
  choose T hT using fun i => (h i).lift_gl hi
  let X : RSys K I n := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨X, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
lemma exists_epi_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hs : Surjective f.mulVec) (hs' : Surjective d.mulVec)
    (hd : X.dRSub f.mulVecLin.ker = d.mulVecLin.ker)
    (h : ∀ i, MatStable (X.T i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_ker (a := X.P) hs hs' hd
  choose T hT using fun i => (h i).desc_gl hs
  let Y : RSys K I m := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨Y, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
namespace IsSub
lemma exists_domain (h : Y.IsSub f.mulVecLin.range)
    (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec) :
    ∃ X : RSys K I n, X.IsHom Y f := by
  have hd : finrank ℂ (Y.dRSub f.mulVecLin.range) = Fintype.card n :=
    (Y.finrank_dRSub _).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨d, hr', hi', he⟩ := h.defined_dR.exists_minj_range hd
  obtain ⟨X, hX, _⟩ := exists_mono_dR hr hr' hi hi' he.symm h.stable
  exact ⟨X, hX⟩
lemma exists_codomain (h : X.IsSub f.mulVecLin.ker)
    (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec) :
    ∃ Y : RSys K I m, X.IsHom Y f := by
  have h' := h.dual
  rw [dotPerp_ker] at h'
  obtain ⟨Y, hY⟩ := h'.exists_domain hr.transpose (minj_transpose.mpr hs)
  exact ⟨Y.dual, hY.dual⟩
lemma exists_mono_of_card (h : X.IsSub S) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (Y : RSys K I m) (i : Matrix n m ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S := by
  obtain ⟨i, hr, hi, rfl⟩ := h.defined.exists_minj_range hd
  obtain ⟨Y, hY⟩ := h.exists_domain hr hi
  exact ⟨Y, i, hY, hi, rfl⟩
lemma exists_epi_of_card (h : X.IsSub S) (hd : finrank ℂ (dotPerp S) = Fintype.card m) :
    ∃ (Y : RSys K I m) (p : Matrix m n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S := by
  obtain ⟨p, hr, hs, rfl⟩ := h.defined.exists_msurj_ker hd
  obtain ⟨Y, hY⟩ := h.exists_codomain hr hs
  exact ⟨Y, p, hY, hs, rfl⟩
lemma exists_mono (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (i : Matrix n u ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S :=
  ⟨.of _, h.exists_mono_of_card (Fintype.card_fin _).symm⟩
lemma exists_epi (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (p : Matrix u n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S :=
  ⟨.of _, h.exists_epi_of_card (Fintype.card_fin _).symm⟩
end IsSub
lemma exists_mono_gen (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (h : ∀ i, MatStable (Y.gen i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_range, h⟩).exists_domain hr hi
lemma exists_epi_gen (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (h : ∀ i, MatStable (X.gen i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_ker, h⟩).exists_codomain hr hs
lemma IsHom.exists_kernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ Exact i.mulVec f.mulVec := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.ker.exists_mono
  exact ⟨u, V, i, hi, hi', mat_exact_iff.mpr he.symm⟩
lemma IsHom.exists_cokernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u m ℂ),
      Y.IsHom V p ∧ Surjective p.mulVec ∧ Exact f.mulVec p.mulVec := by
  obtain ⟨u, V, p, hp, hp', he⟩ := hf.range.exists_epi
  exact ⟨u, V, p, hp, hp', mat_exact_iff.mpr he⟩
lemma IsHom.exists_factor (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u n ℂ) (i : Matrix m u ℂ),
      X.IsHom V p ∧ Surjective p.mulVec ∧ V.IsHom Y i ∧ Injective i.mulVec ∧ i * p = f := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.range.exists_mono
  obtain ⟨p, hp, rfl⟩ := hi.lift hi' hf he.ge
  refine ⟨u, V, p, i, hp, ?_, hi, hi', rfl⟩
  intro v
  obtain ⟨w, hw⟩ := he.le (show i *ᵥ v ∈ i.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi' ((mulVec_mulVec ..).trans hw)⟩
variable {i : Matrix n m ℂ} {q : Matrix l m ℂ}
lemma exists_roof
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : X.IsSub i.mulVecLin.range)
    (h2 : X.IsSub (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q := by
  obtain ⟨Y, hY⟩ := h1.exists_domain hir hi
  obtain ⟨Z, hZ⟩ := ((hY.isSub_map_iff hi).mp h2).exists_codomain hqr hq
  exact ⟨Y, Z, hY, hZ⟩
lemma exists_roof_gen
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ j, MatStable (X.gen j).val i.mulVecLin.range)
    (h2 : ∀ j, MatStable (X.gen j).val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof hir hi hqr hq
    (isSub_iff_gen.mpr ⟨hir.definedOver_range, h1⟩)
    (isSub_iff_gen.mpr ⟨hqr.definedOver_ker.mat_map hir, h2⟩)
lemma exists_roof_group
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ g ∈ X.group, MatStable g.val i.mulVecLin.range)
    (h2 : ∀ g ∈ X.group, MatStable g.val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof_gen hir hi hqr hq (fun j => h1 _ (X.gen_mem_group j)) (fun j => h2 _ (X.gen_mem_group j))
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Biprod ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
section
variable (n m R : Type*) [CommRing R] [DecidableEq n] [DecidableEq m]
def matInl : Matrix (n ⊕ m) n R := fromRows 1 0
def matFst : Matrix n (n ⊕ m) R := fromCols 1 0
def matInr : Matrix (n ⊕ m) m R := fromRows 0 1
def matSnd : Matrix m (n ⊕ m) R := fromCols 0 1
variable {n m R} {l : Type*}
section
omit [DecidableEq m]
lemma transpose_matInl : (matInl n m R)ᵀ = matFst n m R := by
  rw [matInl, transpose_fromRows, transpose_one, transpose_zero]; rfl
lemma transpose_matFst : (matFst n m R)ᵀ = matInl n m R := by
  rw [← transpose_matInl, transpose_transpose]
lemma matInl_mulVec [Fintype n] (v : n → R) :
    matInl n m R *ᵥ v = Sum.elim v 0 := by
  rw [matInl, fromRows_mulVec, one_mulVec, zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matFst_mulVec (v : n ⊕ m → R) : matFst n m R *ᵥ v = v ∘ Sum.inl := by
  simp [matFst, fromCols_mulVec]
lemma matFst_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matFst n m R * fromRows A B = A := by
  simp [matFst, fromCols_mul_fromRows]
lemma cols_mul_matInl (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInl n m R = A := by
  simp [matInl, fromCols_mul_fromRows]
end
section
omit [DecidableEq n]
lemma transpose_matInr : (matInr n m R)ᵀ = matSnd n m R := by
  rw [matInr, transpose_fromRows, transpose_one, transpose_zero]; rfl
lemma transpose_matSnd : (matSnd n m R)ᵀ = matInr n m R := by
  rw [← transpose_matInr, transpose_transpose]
lemma matInr_mulVec [Fintype m] (v : m → R) :
    matInr n m R *ᵥ v = Sum.elim (0 : n → R) v := by
  rw [matInr, fromRows_mulVec, one_mulVec, zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matSnd_mulVec (v : n ⊕ m → R) : matSnd n m R *ᵥ v = v ∘ Sum.inr := by
  simp [matSnd, fromCols_mulVec]
lemma matSnd_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matSnd n m R * fromRows A B = B := by
  simp [matSnd, fromCols_mul_fromRows]
lemma cols_mul_matInr (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInr n m R = B := by
  simp [matInr, fromCols_mul_fromRows]
end
variable [Fintype n] [Fintype m]
section
omit [DecidableEq m]
lemma matFst_mul (A : Matrix (n ⊕ m) l R) : matFst n m R * A = A.toRows₁ :=
  calc
    _ = matFst n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matFst_mul_rows ..
lemma mul_matInl (A : Matrix l (n ⊕ m) R) : A * matInl n m R = A.toCols₁ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInl n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInl ..
lemma matFst_mul_matInl : matFst n m R * matInl n m R = 1 :=
  matFst_mul_rows ..
lemma minj_matInl : Injective (matInl n m R).mulVec :=
  minj_of_leftInverse matFst_mul_matInl
lemma msurj_matFst : Surjective (matFst n m R).mulVec :=
  msurj_of_rightInverse matFst_mul_matInl
end
section
omit [DecidableEq n]
lemma matSnd_mul (A : Matrix (n ⊕ m) l R) : matSnd n m R * A = A.toRows₂ :=
  calc
    _ = matSnd n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matSnd_mul_rows ..
lemma mul_matInr (A : Matrix l (n ⊕ m) R) : A * matInr n m R = A.toCols₂ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInr n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInr ..
lemma matSnd_mul_matInr : matSnd n m R * matInr n m R = 1 :=
  matSnd_mul_rows ..
lemma minj_matInr : Injective (matInr n m R).mulVec :=
  minj_of_leftInverse matSnd_mul_matInr
lemma msurj_matSnd : Surjective (matSnd n m R).mulVec :=
  msurj_of_rightInverse matSnd_mul_matInr
end
lemma matFst_mul_matInr : matFst n m R * matInr n m R = 0 :=
  matFst_mul_rows ..
lemma matSnd_mul_matInl : matSnd n m R * matInl n m R = 0 :=
  matSnd_mul_rows ..
lemma mat_rows_ext {A B : Matrix (n ⊕ m) l R}
    (h : matFst n m R * A = matFst n m R * B)
    (k : matSnd n m R * A = matSnd n m R * B) : A = B := by
  rw [matFst_mul, matFst_mul] at h
  rw [matSnd_mul, matSnd_mul] at k
  rw [← fromRows_toRows A, h, k, fromRows_toRows]
lemma mat_cols_ext {A B : Matrix l (n ⊕ m) R}
    (h : A * matInl n m R = B * matInl n m R)
    (k : A * matInr n m R = B * matInr n m R) : A = B := by
  rw [mul_matInl, mul_matInl] at h
  rw [mul_matInr, mul_matInr] at k
  rw [← fromCols_toCols A, h, k, fromCols_toCols]
lemma matInl_mul_matFst_add :
    matInl n m R * matFst n m R + matInr n m R * matSnd n m R = 1 := by
  apply mat_cols_ext <;>
    simp [Matrix.add_mul, Matrix.mul_assoc, matFst_mul_matInl, matSnd_mul_matInr,
      matFst_mul_matInr, matSnd_mul_matInl]
end
section
variable {n m l p R : Type*} [CommRing R]
variable (A : Matrix l n R) (B : Matrix p m R)
section
variable [DecidableEq n] [DecidableEq l]
lemma msq_matInl [Fintype n] [Fintype m] [Fintype l] :
    matInl l p R * A = fromBlocks A 0 0 B * matInl n m R :=
  msq_fromRows (msq_id A) (msq_zero A B)
lemma msq_matFst [Fintype n] [Fintype l] [Fintype p] :
    matFst l p R * fromBlocks A 0 0 B = A * matFst n m R :=
  msq_fromCols (msq_id A) (msq_zero B A)
end
section
variable [DecidableEq m] [DecidableEq p]
lemma msq_matInr [Fintype n] [Fintype m] [Fintype p] :
    matInr l p R * B = fromBlocks A 0 0 B * matInr n m R :=
  msq_fromRows (msq_zero B A) (msq_id B)
lemma msq_matSnd [Fintype m] [Fintype l] [Fintype p] :
    matSnd l p R * fromBlocks A 0 0 B = B * matSnd n m R :=
  msq_fromCols (msq_zero A B) (msq_id B)
end
end
variable {n m R R' : Type*} [CommRing R] [CommRing R']
lemma map_matInl [DecidableEq n] (φ : R →+* R') :
    (matInl n m R).map φ = matInl n m R' := by
  simp [matInl, fromRows_map]
lemma map_matFst [DecidableEq n] (φ : R →+* R') :
    (matFst n m R).map φ = matFst n m R' := by
  simp [matFst, fromCols_map]
lemma map_matInr [DecidableEq m] (φ : R →+* R') :
    (matInr n m R).map φ = matInr n m R' := by
  simp [matInr, fromRows_map]
lemma map_matSnd [DecidableEq m] (φ : R →+* R') :
    (matSnd n m R).map φ = matSnd n m R' := by
  simp [matSnd, fromCols_map]
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_matInl :
    X.dR (X.sum Y) (matInl n m ℂ) = matInl n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInl X.P.val Y.P.val)
lemma dR_matFst :
    (X.sum Y).dR X (matFst n m ℂ) = matFst n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matFst X.P.val Y.P.val)
lemma isHom_matInl : X.IsHom (X.sum Y) (matInl n m ℂ) :=
  IsHom.fromRows X.isHom_id (X.isHom_zero Y)
lemma isHom_matFst : (X.sum Y).IsHom X (matFst n m ℂ) :=
  IsHom.fromCols X.isHom_id (Y.isHom_zero X)
lemma subquotient_sum_left : X.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInl Y) minj_matInl
lemma generatedBy_sum_left : X.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_left Y).generatedBy
lemma dR_matInr :
    Y.dR (X.sum Y) (matInr n m ℂ) = matInr n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInr X.P.val Y.P.val)
lemma dR_matSnd :
    (X.sum Y).dR Y (matSnd n m ℂ) = matSnd n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matSnd X.P.val Y.P.val)
lemma isHom_matInr : Y.IsHom (X.sum Y) (matInr n m ℂ) :=
  IsHom.fromRows (Y.isHom_zero X) Y.isHom_id
lemma isHom_matSnd : (X.sum Y).IsHom Y (matSnd n m ℂ) :=
  IsHom.fromCols (X.isHom_zero Y) Y.isHom_id
lemma subquotient_sum_right : Y.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInr Y) minj_matInr
lemma generatedBy_sum_right : Y.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_right Y).generatedBy
variable {X Y Z W}
lemma IsHom.toRows₁ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom X f.toRows₁ := by
  rw [← matFst_mul]
  exact (X.isHom_matFst Y).comp h
lemma IsHom.toCols₁ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    X.IsHom Z f.toCols₁ := by
  rw [← mul_matInl]
  exact h.comp (X.isHom_matInl Y)
lemma IsHom.toRows₂ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom Y f.toRows₂ := by
  rw [← matSnd_mul]
  exact (X.isHom_matSnd Y).comp h
lemma IsHom.toCols₂ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    Y.IsHom Z f.toCols₂ := by
  rw [← mul_matInr]
  exact h.comp (X.isHom_matInr Y)
lemma isHom_fromRows_iff {f : Matrix n l ℂ} {g : Matrix m l ℂ} :
    Z.IsHom (X.sum Y) (fromRows f g) ↔ Z.IsHom X f ∧ Z.IsHom Y g :=
  ⟨fun h => ⟨h.toRows₁, h.toRows₂⟩, fun h => h.1.fromRows h.2⟩
lemma isHom_fromCols_iff {f : Matrix l n ℂ} {g : Matrix l m ℂ} :
    (X.sum Y).IsHom Z (fromCols f g) ↔ X.IsHom Z f ∧ Y.IsHom Z g :=
  ⟨fun h => ⟨h.toCols₁, h.toCols₂⟩, fun h => h.1.fromCols h.2⟩
lemma isHom_fromBlocks_iff {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ} :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) ↔
      X.IsHom Z a ∧ Y.IsHom Z b ∧ X.IsHom W c ∧ Y.IsHom W d := by
  rw [← fromRows_fromCols_eq_fromBlocks, isHom_fromRows_iff, isHom_fromCols_iff,
    isHom_fromCols_iff, and_assoc]
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Reindex ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section gl
variable {R n m k n' m' : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x : GL n R) (y : GL m R) (z : GL k R)
variable (e : n ≃ n') (f : m ≃ m')
@[simp] lemma glReindex_refl : glReindex (Equiv.refl _) x = x := rfl
lemma glReindex_trans (g : n' ≃ k) :
    glReindex (e.trans g) x = glReindex g (glReindex e x) := rfl
@[simp] lemma glReindex_symm_apply (e : n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _
@[simp] lemma glReindex_apply_symm (e : n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _
lemma glReindex_sumCongr :
    glReindex (Equiv.sumCongr e f) (glSum (x, y)) =
      glSum (glReindex e x, glReindex f y) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumComm :
    glReindex (Equiv.sumComm n m) (glSum (x, y)) = glSum (y, x) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumAssoc :
    glReindex (Equiv.sumAssoc n m k) (glSum (glSum (x, y), z)) =
      glSum (x, glSum (y, z)) := by
  ext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl
lemma glReindex_sumEmpty [IsEmpty m] :
    glReindex (Equiv.sumEmpty n m) (glSum (x, y)) = x := rfl
lemma glReindex_emptySum [IsEmpty n] :
    glReindex (Equiv.emptySum n m) (glSum (x, y)) = y := rfl
lemma glReindex_prodCongr :
    glReindex (Equiv.prodCongr e f) (glTens (x, y)) =
      glTens (glReindex e x, glReindex f y) := rfl
lemma glReindex_prodComm :
    glReindex (Equiv.prodComm n m) (glTens (x, y)) = glTens (y, x) := by
  ext ⟨i', i⟩ ⟨j', j⟩
  exact _root_.mul_comm (x.val i j) (y.val i' j')
lemma glReindex_prodAssoc :
    glReindex (Equiv.prodAssoc n m k) (glTens (glTens (x, y), z)) =
      glTens (x, glTens (y, z)) := by
  ext ⟨i, i', i''⟩ ⟨j, j', j''⟩
  exact _root_.mul_assoc (x.val i j) (y.val i' j') (z.val i'' j'')
lemma glReindex_prodPUnit :
    glReindex (Equiv.prodPUnit n) (glTens (x, (1 : GL PUnit R))) = x := by
  ext i j
  simp
lemma glReindex_punitProd :
    glReindex (Equiv.punitProd n) (glTens ((1 : GL PUnit R), x)) = x := by
  ext i j
  simp
lemma glReindex_sumProdDistrib :
    glReindex (Equiv.sumProdDistrib n m k) (glTens (glSum (x, y), z)) =
      glSum (glTens (x, z), glTens (y, z)) := by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_prodSumDistrib :
    glReindex (Equiv.prodSumDistrib n m k) (glTens (x, glSum (y, z))) =
      glSum (glTens (x, y), glTens (x, z)) := by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_glDual : glReindex e (glDual x) = glDual (glReindex e x) := rfl
lemma glDual_glSum : glDual (glSum (x, y)) = glSum (glDual x, glDual y) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glDual_glTens : glDual (glTens (x, y)) = glTens (glDual x, glDual y) := rfl
end gl
variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
namespace TensorExpr
def idxCongr (e : n ≃ n') (u : TensorExpr) : u.idx n ≃ u.idx n' :=
  TensorExpr.rec (motive := fun v => v.idx n ≃ v.idx n')
    e (.refl Unit) (fun _ _ i j => .sumCongr i j) (fun _ _ i j => .prodCongr i j)
      (fun _ i => i) u
lemma glReindex_eval {R : Type*} [CommRing R] (x : GL n R) (e : n ≃ n') (u : TensorExpr) :
    glReindex (u.idxCongr e) (u.eval x) = u.eval (glReindex e x) := by
  induction u with
  | x => rfl
  | one => rfl
  | plus u v ih jh =>
    rw [eval_plus, eval_plus, ← ih, ← jh]
    exact glReindex_sumCongr ..
  | tens u v ih jh =>
    rw [eval_tens, eval_tens, ← ih, ← jh]
    exact glReindex_prodCongr ..
  | dual u ih => rw [eval_dual, eval_dual, ← ih]; rfl
end TensorExpr
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')
@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl
lemma reindex_trans (g : n' ≃ k) : X.reindex (e.trans g) = (X.reindex e).reindex g := rfl
@[simp] lemma reindex_reindex_symm : (X.reindex e).reindex e.symm = X := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]
@[simp] lemma reindex_symm_reindex (e : n' ≃ n) :
    (X.reindex e.symm).reindex e = X :=
  X.reindex_reindex_symm e.symm
lemma reindex_eq_iff_eq_reindex_symm (e : n ≃ m) :
    X.reindex e = Y ↔ X = Y.reindex e.symm :=
  ⟨fun h => by rw [← h, reindex_reindex_symm], fun h => by rw [h, reindex_symm_reindex]⟩
lemma reindex_sumCongr :
    (X.sum Y).reindex (Equiv.sumCongr e f) = (X.reindex e).sum (Y.reindex f) :=
  RSys.ext (glReindex_sumCongr ..) (funext fun _ => glReindex_sumCongr ..)
lemma reindex_sumComm :
    (X.sum Y).reindex (Equiv.sumComm n m) = Y.sum X :=
  RSys.ext (glReindex_sumComm ..) (funext fun _ => glReindex_sumComm ..)
lemma reindex_sumAssoc :
    ((X.sum Y).sum Z).reindex (Equiv.sumAssoc n m k) = X.sum (Y.sum Z) :=
  RSys.ext (glReindex_sumAssoc ..) (funext fun _ => glReindex_sumAssoc ..)
lemma reindex_sumEmpty [IsEmpty m] :
    (X.sum Y).reindex (Equiv.sumEmpty n m) = X :=
  RSys.ext (glReindex_sumEmpty ..) (funext fun _ => glReindex_sumEmpty ..)
lemma reindex_emptySum [IsEmpty n] :
    (X.sum Y).reindex (Equiv.emptySum n m) = Y :=
  RSys.ext (glReindex_emptySum ..) (funext fun _ => glReindex_emptySum ..)
lemma reindex_prodCongr :
    (X.tens Y).reindex (Equiv.prodCongr e f) = (X.reindex e).tens (Y.reindex f) :=
  RSys.ext (glReindex_prodCongr ..) (funext fun _ => glReindex_prodCongr ..)
lemma reindex_prodComm :
    (X.tens Y).reindex (Equiv.prodComm n m) = Y.tens X :=
  RSys.ext (glReindex_prodComm ..) (funext fun _ => glReindex_prodComm ..)
lemma reindex_prodAssoc :
    ((X.tens Y).tens Z).reindex (Equiv.prodAssoc n m k) = X.tens (Y.tens Z) :=
  RSys.ext (glReindex_prodAssoc ..) (funext fun _ => glReindex_prodAssoc ..)
lemma reindex_prodPUnit :
    (X.tens (unit K I)).reindex (Equiv.prodPUnit n) = X :=
  RSys.ext (glReindex_prodPUnit ..) (funext fun _ => glReindex_prodPUnit ..)
lemma reindex_punitProd :
    ((unit K I).tens X).reindex (Equiv.punitProd n) = X :=
  RSys.ext (glReindex_punitProd ..) (funext fun _ => glReindex_punitProd ..)
lemma reindex_sumProdDistrib :
    ((X.sum Y).tens Z).reindex (Equiv.sumProdDistrib n m k) = (X.tens Z).sum (Y.tens Z) :=
  RSys.ext (glReindex_sumProdDistrib ..) (funext fun _ => glReindex_sumProdDistrib ..)
lemma reindex_prodSumDistrib :
    (X.tens (Y.sum Z)).reindex (Equiv.prodSumDistrib n m k) = (X.tens Y).sum (X.tens Z) :=
  RSys.ext (glReindex_prodSumDistrib ..) (funext fun _ => glReindex_prodSumDistrib ..)
lemma reindex_dual :
    X.dual.reindex e = (X.reindex e).dual := rfl
lemma reindex_eval (u : TensorExpr) :
    (X.eval u).reindex (u.idxCongr e) = (X.reindex e).eval u :=
  RSys.ext (u.glReindex_eval ..) (funext fun _ => u.glReindex_eval ..)
lemma reindex_changeFrames (b d) :
    (X.changeFrames b d).reindex e =
      (X.reindex e).changeFrames (glReindex e b) (glReindex e d) := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n' := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma dual_dual : X.dual.dual = X := rfl
@[simp] lemma dual_unit : (unit K I).dual = unit K I := by
  simp [RSys.ext_iff, funext_iff]
lemma dual_sum : (X.sum Y).dual = X.dual.sum Y.dual :=
  RSys.ext (glDual_glSum ..) (funext fun _ => glDual_glSum ..)
lemma dual_tens : (X.tens Y).dual = X.dual.tens Y.dual := rfl
@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n := by
  simp [RSys.ext_iff, funext_iff]
lemma dual_eval (u : TensorExpr) :
    (X.eval u).dual = X.dual.eval u := by
  induction u with
  | x => rfl
  | one => exact dual_unit
  | plus _ _ ih jh => rw [eval_plus, dual_sum, ih, jh, eval_plus]
  | tens _ _ ih jh => rw [eval_tens, dual_tens, ih, jh, eval_tens]
  | dual _ ih => rw [eval_dual, ih, eval_dual]
open MatrixApprox
lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e := by
  rw [dR, reindex_P, gl_mul_inv_eq, msq_glReindex]
lemma isHom_reindex : X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat := fun σ _ => basisMap_map ℂ e σ
  rat_dR := by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _ := msq_glReindex ..
lemma reindex_dR (g : Matrix m n ℂ) :
    (X.reindex e).dR (Y.reindex f) (Matrix.reindex f e g) =
      Matrix.reindex f e (X.dR Y g) := by
  simp [dR]
variable {X Y} in
lemma IsHom.reindex {g : Matrix m n ℂ} (h : X.IsHom Y g) :
    (X.reindex e).IsHom (Y.reindex f) (Matrix.reindex f e g) where
  rat σ hσ := congrArg (Matrix.reindex f e) (h.rat σ hσ)
  rat_dR := by
    rw [reindex_dR]
    exact fun σ hσ => congrArg (Matrix.reindex f e) (h.rat_dR σ hσ)
  comm i := by simp [h.comm]
lemma reindex_subquotient : (X.reindex e).Subquotient X :=
  ⟨.of n, X, _, _, X.isHom_reindex (.refl n), (mbij_basisMap _).1,
    X.isHom_reindex e, (mbij_basisMap _).2⟩
lemma subquotient_reindex : X.Subquotient (X.reindex e) := by
  simpa using (X.reindex e).reindex_subquotient e.symm
variable {p : Pred K I}
lemma Pred.TensorClosed.reindex (h : p.TensorClosed) {X : RSys K I n} (hx : p X)
    (e : n ≃ n') : p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)
lemma Pred.TensorClosed.reindex_iff (h : p.TensorClosed) :
    p (X.reindex e) ↔ p X :=
  ⟨fun hx => h.subquotient hx (X.subquotient_reindex e), fun hx => h.reindex hx e⟩
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
variable {X Y Z W}
lemma exists_roof_of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ) (q : Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin := by
  obtain ⟨u, V, i, hiV, hii, he⟩ := (hg.range.comap hf).exists_mono
  have hr : (f * i).mulVecLin.range = g.mulVecLin.range := by
    rw [mat_range_mul, he, Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs]
  obtain ⟨q, hq, heq⟩ := hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u, V, i, q, hiV, hii, hq, ?_, heq.symm, he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w, hw⟩ := hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi ((mulVec_mulVec ..).trans hw)⟩
namespace Subquotient
lemma of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    Y.Subquotient X := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq', _⟩ := exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'
lemma trans (h : X.Subquotient Y) (h' : Y.Subquotient Z) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  obtain ⟨_, _, _, _, ha, ha', hb, hb'⟩ := of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')
lemma sum (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')
lemma tens (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')
lemma dual (h : X.Subquotient Y) :
    X.dual.Subquotient Y.dual := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')
lemma eval (h : X.Subquotient Y) (e : TensorExpr) :
    (X.eval e).Subquotient (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Subquotient
lemma subquotient_dual_iff : X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u : FI) (V : RSys K I u) (f : Matrix u m ℂ) (g : Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec := by
  constructor
  · intro h
    obtain ⟨u, V, i, q, hi, hi', hq, hq'⟩ := h.dual
    exact ⟨u, V.dual, iᵀ, qᵀ, hi.dual, msurj_transpose.mpr hi', hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_, _, _, _, hf, hf', hg, hg'⟩
    exact .of_epi_mono hf hf' hg hg'
lemma isomorphic_reindex (X : RSys K I n) (e : n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)
lemma Isomorphic.subquotient_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩
lemma subquotient_reindex_iff (e : n ≃ l) (d : m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S, (Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤ := by
  constructor
  · rintro ⟨_, _, i, q, hi, hi', hq, hq'⟩
    refine ⟨_, (hi.fromRows hq).range, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ he
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul, matSnd_mul_rows, mat_range_eq_top]
      exact hq'
  · rintro ⟨S, h, h₁, h₂⟩
    obtain ⟨_, _, i, hi, hi', rfl⟩ := h.exists_mono
    rw [← mat_range_mul, mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)
namespace Subquotient
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.Subquotient V)
    (h' : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    X.Subquotient Y := by
  obtain ⟨S, hS, h₁, h₂⟩ := subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S, h' S hS, h₁, h₂⟩
lemma of_gen (h : U.Subquotient V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y := by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, by rw [sum_gen, sum_gen, hx, hy]⟩
lemma of_reads (h : U.Subquotient V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)
end Subquotient
lemma exists_homs_iff {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    (hi : Injective (fromRows i q).mulVec) :
    (∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range := by
  constructor
  · rintro ⟨_, hi, hq⟩
    exact ⟨hi.rat, hq.rat, (hi.fromRows hq).range⟩
  · rintro ⟨ri, rq, h⟩
    obtain ⟨Z, hZ⟩ := h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z, isHom_fromRows_iff.mp hZ⟩
lemma transfer_roof {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    {U : RSys L J n} {V : RSys L J m} {R : RSys L J l}
    (hi : R.IsHom V i) (hi' : Injective i.mulVec) (hq : R.IsHom U q)
    (h : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    ∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q := by
  have hm : Injective (fromRows i q).mulVec :=
    minj_of_mul (A := matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat, hq.rat, h _ (hi.fromRows hq).range⟩
lemma isHom_iff_graph {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1 : Matrix n n ℂ) f).mulVecLin.range := by
  refine ⟨fun h => (X.isHom_id.fromRows h).range, fun h => ?_⟩
  obtain ⟨_, R, i, hi, _, he⟩ := h.exists_mono
  let g := matFst n m ℂ * i
  have hg : R.IsHom X g := (X.isHom_matFst Y).comp hi
  have hs : Surjective g.mulVec := by
    dsimp only [g]
    rw [← mat_range_eq_top, mat_range_mul, he,
      ← mat_range_mul, matFst_mul_rows, mat_range_eq_top]
    exact msurj_one
  have hf : f * g = matSnd n m ℂ * i := by
    dsimp only [g]
    obtain ⟨j, rfl⟩ := mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ), ← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows, matSnd_mul_rows, Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
def Principal (X : RSys K I n) : Pred K I :=
  fun _ _ _ Y => Y.GeneratedBy X
def Pred.SinglyGenerated (p : Pred K I) : Prop :=
  ∃ (n : FI) (X : RSys K I n), p = X.Principal
theorem singlyGenerated_principal (X : RSys K I n) : Pred.SinglyGenerated X.Principal :=
  ⟨.of n, X, rfl⟩
universe u
class Goursat : Prop where
  criterion {K : IntermediateField ℚ ℂ} {I : Type u} {n m : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X : RSys K I n) (Y : RSys K I m) (a b) :
    glSum (a, b) ∈ (X.sum Y).group ↔
      ∀ ⦃r : Type⦄ [DecidableEq r] [Fintype r] ⦃Z : RSys K I r⦄,
        Z.GeneratedBy X → Z.GeneratedBy Y →
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  criterion_single {K : IntermediateField ℚ ℂ} {I : Type u} {n m r : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq r] [Fintype r]
      {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I r} :
    X.Principal ⊓ Y.Principal = Z.Principal → ∀ {a b},
      glSum (a, b) ∈ (X.sum Y).group ↔
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  singly_generated {K : IntermediateField ℚ ℂ} {I : Type u} {p q : Pred K I} :
    p.TensorClosed → q.SinglyGenerated → p ≤ q → p.SinglyGenerated
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Generated ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
namespace GeneratedBy
lemma unit : (RSys.unit K I).GeneratedBy X :=
  ⟨.one, .refl _⟩
variable {X Y Z}
lemma sum (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.sum Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.plus e f, he.sum hf⟩
lemma tens (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.tens Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.tens e f, he.tens hf⟩
lemma dual (h : X.GeneratedBy Y) :
    X.dual.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨.dual e, he.dual⟩
lemma subquotient (h : Y.GeneratedBy Z) (h' : X.Subquotient Y) :
    X.GeneratedBy Z :=
  let ⟨e, he⟩ := h
  ⟨e, h'.trans he⟩
end GeneratedBy
lemma tensorClosed_principal : X.Principal.TensorClosed where
  unit := GeneratedBy.unit X
  sum _ _ _ _ _ _ _ _ := GeneratedBy.sum
  tens _ _ _ _ _ _ _ _ := GeneratedBy.tens
  dual _ _ _ _ := GeneratedBy.dual
  subquotient _ _ _ _ _ _ _ _ := GeneratedBy.subquotient
lemma principal_apply : Y.Principal X ↔ X.GeneratedBy Y := Iff.rfl
lemma principal_self : X.Principal X := GeneratedBy.refl X
lemma eval_generatedBy (e : TensorExpr) : (X.eval e).GeneratedBy X :=
  ⟨e, .refl _⟩
lemma sum_generatedBy_iff :
    (X.sum Y).GeneratedBy Z ↔ X.GeneratedBy Z ∧ Y.GeneratedBy Z :=
  ⟨fun h => ⟨h.subquotient (X.subquotient_sum_left Y),
    h.subquotient (X.subquotient_sum_right Y)⟩,
    fun h => h.1.sum h.2⟩
variable {X Y Z W} {P Q : Pred K I}
lemma GeneratedBy.trans (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) :
    X.GeneratedBy Z :=
  Z.tensorClosed_principal.generatedBy h' h
lemma GeneratedBy.eval (h : X.GeneratedBy Y) (e : TensorExpr) :
    (X.eval e).GeneratedBy Y :=
  (X.eval_generatedBy e).trans h
lemma Pred.TensorClosed.principal_le (h : P.TensorClosed) (hX : P X) :
    X.Principal ≤ P :=
  fun _ _ _ _ hY => h.generatedBy hX hY
lemma Pred.TensorClosed.principal_le_iff (h : P.TensorClosed) :
    X.Principal ≤ P ↔ P X :=
  ⟨fun h' => h' _ _ _ X X.principal_self, h.principal_le⟩
lemma GeneratedBy.principal_le (h : X.GeneratedBy Y) :
    X.Principal ≤ Y.Principal :=
  Y.tensorClosed_principal.principal_le h
lemma principal_le_principal :
    X.Principal ≤ Y.Principal ↔ X.GeneratedBy Y :=
  Y.tensorClosed_principal.principal_le_iff
lemma principal_eq_principal :
    X.Principal = Y.Principal ↔ X.GeneratedBy Y ∧ Y.GeneratedBy X :=
  le_antisymm_iff.trans (and_congr principal_le_principal principal_le_principal)
lemma Isomorphic.generatedBy (h : X.Isomorphic Y) :
    X.GeneratedBy Y :=
  h.subquotient.generatedBy
lemma Isomorphic.principal_eq (h : X.Isomorphic Y) : X.Principal = Y.Principal :=
  principal_eq_principal.mpr ⟨h.generatedBy, h.symm.generatedBy⟩
lemma Isomorphic.generatedBy_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.GeneratedBy Z ↔ Y.GeneratedBy W := by
  simp only [← principal_le_principal, h.principal_eq, h'.principal_eq]
lemma principal_dual (X : RSys K I n) : X.dual.Principal = X.Principal :=
  principal_eq_principal.mpr
    ⟨(GeneratedBy.refl X).dual, (GeneratedBy.refl X.dual).dual⟩
lemma dual_generatedBy_iff : X.dual.GeneratedBy Y ↔ X.GeneratedBy Y :=
  ⟨fun h => h.dual, GeneratedBy.dual⟩
lemma generatedBy_dual_iff : X.GeneratedBy Y.dual ↔ X.GeneratedBy Y := by
  simp only [← principal_apply, principal_dual]
lemma principal_reindex (X : RSys K I n) (e : n ≃ m) :
    (X.reindex e).Principal = X.Principal :=
  (X.isomorphic_reindex e).symm.principal_eq
lemma GeneratedBy.reindex (h : X.GeneratedBy Y) (e : n ≃ l) :
    (X.reindex e).GeneratedBy Y :=
  h.subquotient (X.reindex_subquotient e)
namespace Pred
lemma generate_mono : Monotone (Generate (K := K) (I := I)) :=
  fun _ Q le => generate_le (le.trans (le_generate Q)) Q.tensorClosed_generate
lemma TensorClosed.generate_le_iff (h : Q.TensorClosed) :
    P.Generate ≤ Q ↔ P ≤ Q :=
  ⟨(le_generate P).trans, fun le => Pred.generate_le le h⟩
lemma TensorClosed.generate_eq (h : P.TensorClosed) : P.Generate = P :=
  le_antisymm (h.generate_le_iff.mpr le_rfl) (le_generate P)
lemma generate_generate (P : Pred K I) : P.Generate.Generate = P.Generate :=
  P.tensorClosed_generate.generate_eq
lemma generate_bot : Generate (⊥ : Pred K I) = (unit K I).Principal :=
  le_antisymm (generate_le bot_le (tensorClosed_principal _))
    ((tensorClosed_generate _).principal_le Generate.unit)
lemma apply_le (h : P ≤ Q) (hX : P X) : Q X :=
  h _ _ _ _ hX
lemma inf_iff : (P ⊓ Q) X ↔ P X ∧ Q X := Iff.rfl
lemma sup_iff : (P ⊔ Q) X ↔ P X ∨ Q X := Iff.rfl
variable {α : Sort*} (p : α → Pred K I) (X)
lemma iInf_iff : (⨅ i, p i) X ↔ ∀ i, p i X := by
  simp only [iInf_apply, iInf_Prop_eq]
lemma iSup_iff : (⨆ i, p i) X ↔ ∃ i, p i X := by
  simp only [iSup_apply, iSup_Prop_eq]
variable {X p}
lemma tensorClosed_iff_generate_le : P.TensorClosed ↔ P.Generate ≤ P :=
  ⟨fun h => h.generate_eq.le, fun h =>
    (le_antisymm h (le_generate _)) ▸ P.tensorClosed_generate⟩
lemma TensorClosed.inf (h : P.TensorClosed) (h' : Q.TensorClosed) :
    (P ⊓ Q).TensorClosed :=
  tensorClosed_iff_generate_le.mpr
    (le_inf (generate_le inf_le_left h) (generate_le inf_le_right h'))
lemma tensorClosed_iInf (h : ∀ i, (p i).TensorClosed) :
    (⨅ i, p i).TensorClosed :=
  tensorClosed_iff_generate_le.mpr (le_iInf fun i => generate_le (iInf_le p i) (h i))
lemma tensorClosed_top : TensorClosed (⊤ : Pred K I) :=
  tensorClosed_iff_generate_le.mpr le_top
lemma exists_both_of_directed (h : Directed (· ≤ ·) p)
    (hx : (⨆ i, p i) X) (hy : (⨆ i, p i) Y) :
    ∃ i, p i X ∧ p i Y := by
  obtain ⟨i, hi⟩ := (iSup_iff _ _).mp hx
  obtain ⟨j, hj⟩ := (iSup_iff _ _).mp hy
  obtain ⟨k, hik, hjk⟩ := h i j
  exact ⟨k, apply_le hik hi, apply_le hjk hj⟩
lemma tensorClosed_iSup_of_directed [Nonempty α] (h : ∀ i, (p i).TensorClosed)
    (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).TensorClosed where
  unit := (iSup_iff _ _).mpr ⟨Classical.arbitrary α, (h _).unit⟩
  sum _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).sum hx' hy')
  tens _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).tens hx' hy')
  dual _ _ _ _ hx := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).dual hx')
  subquotient _ _ _ _ _ _ _ _ hx he := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).subquotient hx' he)
lemma generate_iSup_of_directed [Nonempty α] (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).Generate = ⨆ i, (p i).Generate := by
  apply le_antisymm _ (iSup_le (fun i => generate_mono (le_iSup p i)))
  apply generate_le (iSup_mono fun i => le_generate _)
  apply tensorClosed_iSup_of_directed (fun i => tensorClosed_generate _)
  intro i j
  obtain ⟨k, hik, hjk⟩ := hd i j
  exact ⟨k, generate_mono hik, generate_mono hjk⟩
namespace TensorClosed
lemma mono (h : P.TensorClosed) (hy : P Y) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec) : P X :=
  h.subquotient hy (.of_mono hf hi)
lemma epi (h : P.TensorClosed) (hx : P X) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hs : Surjective f.mulVec) : P Y :=
  h.subquotient hx (.of_epi hf hs)
lemma iso (h : P.TensorClosed) (hx : P X) (e : X.Isomorphic Y) : P Y :=
  h.subquotient hx e.symm.subquotient
lemma iso_iff (h : P.TensorClosed) (e : X.Isomorphic Y) : P X ↔ P Y :=
  ⟨fun hx => h.iso hx e, fun hy => h.iso hy e.symm⟩
lemma dual_iff (h : P.TensorClosed) : P X.dual ↔ P X :=
  ⟨fun hx => h.dual hx, fun hx => h.dual hx⟩
lemma sum_iff (h : P.TensorClosed) : P (X.sum Y) ↔ P X ∧ P Y :=
  ⟨fun hxy => ⟨h.subquotient hxy (X.subquotient_sum_left Y),
    h.subquotient hxy (X.subquotient_sum_right Y)⟩,
    fun hxy => h.sum hxy.1 hxy.2⟩
end TensorClosed
lemma TensorClosed.of_epi (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P A → A.IsHom B f → Surjective f.mulVec → P B) :
    P.TensorClosed where
  unit := unit
  sum := sum
  tens := tens
  dual := dual
  subquotient _ _ _ _ _ _ _ _ hy h := by
    obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
    exact epi (dual (epi (dual hy) hi.dual (msurj_transpose.mpr hi'))) hq hq'
lemma TensorClosed.of_mono (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P B → A.IsHom B f → Injective f.mulVec → P A) :
    P.TensorClosed :=
  .of_epi unit sum tens dual <| by
    intro _ _ _ _ _ _ _ _ _ hx hf hs
    exact dual (mono (dual hx) hf.dual (minj_transpose.mpr hs))
end Pred
namespace GeneratedBy
variable {motive : ∀ {a : Type} [DecidableEq a] [Fintype a] (A : RSys K I a),
  A.GeneratedBy Y → Prop}
variable
    (base : motive Y (.refl _))
    (unit : motive (RSys.unit K I) (.unit _))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.sum B) (h.sum k))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.tens B) (h.tens k))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄
      (h : A.GeneratedBy Y),
      motive A h → motive A.dual h.dual)
include base unit sum tens dual
lemma induction
    (subquotient : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : B.GeneratedBy Y) (k : A.Subquotient B),
      motive B h → motive A (h.subquotient k))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  suffices aux : ∀ e : TensorExpr, motive (Y.eval e) (Y.eval_generatedBy e) by
    obtain ⟨e, he⟩ := h
    exact subquotient _ he (aux e)
  intro e
  induction e with
  | x => exact base
  | one => exact unit
  | plus _ _ ih jh => exact sum _ _ ih jh
  | tens _ _ ih jh => exact tens _ _ ih jh
  | dual _ ih => exact dual _ ih
lemma induction_epi
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : A.GeneratedBy Y) (hf : A.IsHom B f) (hs : Surjective f.mulVec),
      motive A h → motive B (h.subquotient (.of_epi hf hs)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine GeneratedBy.induction base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ h k ih
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := k
  exact epi _ hq hq' (dual _ (epi _ hi.dual (msurj_transpose.mpr hi') (dual h ih)))
lemma induction_mono
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : B.GeneratedBy Y) (hf : A.IsHom B f) (hi : Injective f.mulVec),
      motive B h → motive A (h.subquotient (.of_mono hf hi)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine induction_epi base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ _ h hf hs ih
  exact dual _ (mono _ hf.dual (minj_transpose.mpr hs) (dual h ih))
end GeneratedBy
lemma principal_sum (X : RSys K I n) (Y : RSys K I m) :
    (X.sum Y).Principal = Pred.Generate (X.Principal ⊔ Y.Principal) :=
  le_antisymm
    ((Pred.tensorClosed_generate _).principal_le (.sum
      (.of (Or.inl X.principal_self)) (.of (Or.inr Y.principal_self))))
    (Pred.generate_le
      (sup_le (X.generatedBy_sum_left Y).principal_le (X.generatedBy_sum_right Y).principal_le)
      (tensorClosed_principal _))
lemma Pred.SinglyGenerated.tensorClosed (h : P.SinglyGenerated) : P.TensorClosed := by
  obtain ⟨_, _, rfl⟩ := h
  exact tensorClosed_principal _
lemma Pred.SinglyGenerated.generate_sup (h : P.SinglyGenerated) (h' : Q.SinglyGenerated) :
    (Pred.Generate (P ⊔ Q)).SinglyGenerated := by
  obtain ⟨_, X, rfl⟩ := h
  obtain ⟨_, Y, rfl⟩ := h'
  rw [← principal_sum]
  exact singlyGenerated_principal _
namespace GeneratedBy
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.GeneratedBy V)
    (h' : ∀ e S, ((V.eval e).sum U).IsSub S → ((Y.eval e).sum X).IsSub S) :
    X.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨e, he.transfer (h' e)⟩
lemma of_gen (h : U.GeneratedBy V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.GeneratedBy Y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he.of_gen fun i => ?_⟩
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, hx, by rw [eval_gen, eval_gen, hy]⟩
lemma of_reads (h : U.GeneratedBy V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.GeneratedBy Y :=
  h.transfer fun e _ hS => hS.of_reads ((hY.eval e).sum hX)
end GeneratedBy
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Period ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section
variable (K : Type*) [CommRing K] {Ω : Type*} [CommRing Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
def matrixAlg (p : GL n Ω) : Subalgebra K Ω :=
  Algebra.adjoin K (Set.range (fun i : n × n => p i.1 i.2) ∪
    Set.range (fun i : n × n => (p⁻¹) i.1 i.2))
variable {K} {p : GL n Ω} {A : Subalgebra K Ω}
theorem matrixAlg_le_iff :
    matrixAlg K p ≤ A ↔ (∀ i j, p i j ∈ A) ∧ (∀ i j, (p⁻¹) i j ∈ A) := by
  simp [matrixAlg, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff]
variable (K) (p)
theorem matrixAlg_mem (i j : n) : p i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).1 _ _
theorem matrixAlg_inv_mem (i j : n) : (p⁻¹) i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).2 _ _
@[simp]
theorem matrixAlg_inv : matrixAlg K p⁻¹ = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff, inv_inv, and_comm]
@[simp]
theorem matrixAlg_one : matrixAlg K (1 : GL n Ω) = ⊥ := by
  apply bot_unique
  rw [matrixAlg_le_iff, inv_one, and_self]
  intro i j
  change (1 : Matrix n n Ω) i j ∈ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
variable {K p}
def overAlg (hp : matrixAlg K p ≤ A) : GL n A where
  val := of fun i j => ⟨p i j, hp (matrixAlg_mem K p i j)⟩
  inv := of fun i j => ⟨(p⁻¹) i j, hp (matrixAlg_inv_mem K p i j)⟩
  val_inv := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.mul_inv
  inv_val := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.inv_mul
@[simp]
theorem map_overAlg (hp : matrixAlg K p ≤ A) :
    GeneralLinearGroup.map A.val.toRingHom (overAlg hp) = p :=
  Units.ext rfl
theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range := by
  refine ⟨fun h => ⟨_, map_overAlg h⟩, ?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff, ← map_inv]
  exact ⟨fun i j => (q i j).2, fun i j => ((q⁻¹) i j).2⟩
theorem matrixAlg_mul_le {q : GL n Ω} (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (p * q) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
variable (K) (p)
@[simp]
theorem matrixAlg_glSum (q : GL m Ω) :
    matrixAlg K (glSum (p, q)) = matrixAlg K p ⊔ matrixAlg K q := by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j), fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j), fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩, ⟨y,rfl⟩⟩
    exact ⟨_, map_glSum _ x y⟩
@[simp]
theorem matrixAlg_glDual : matrixAlg K (glDual p) = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff]
  exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩,
    fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩⟩
variable {K p}
theorem matrixAlg_glTens_le {q : GL m Ω}
    (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (glTens (p, q)) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  exact ⟨_, map_glTens _ x y⟩
end
section
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
theorem matrixAlg_le_toSubalgebra {p : GL n Ω} {F : IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F := by
  rw [matrixAlg_le_iff_mem_range, matrixField_le_iff_mem_range]
  rfl
theorem matrixField_le_of_matrixAlg_le {p : GL n Ω} {q : GL m Ω}
    (h : matrixAlg K p ≤ matrixAlg K q) : matrixField K p ≤ matrixField K q :=
  matrixAlg_le_toSubalgebra.mp (h.trans (matrixAlg_le_toSubalgebra.mpr le_rfl))
variable (K)
theorem adjoin_matrixAlg (p : GL n Ω) :
    IntermediateField.adjoin K (matrixAlg K p : Set Ω) = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [IntermediateField.adjoin_le_iff, ← matrixAlg_le_toSubalgebra]
  rfl
@[simp]
theorem matrixField_glSum (p : GL n Ω) (q : GL m Ω) :
    matrixField K (glSum (p, q)) = matrixField K p ⊔ matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra, matrixAlg_glSum, sup_le_iff, sup_le_iff,
    matrixAlg_le_toSubalgebra, matrixAlg_le_toSubalgebra]
@[simp]
theorem matrixField_glDual (p : GL n Ω) :
    matrixField K (glDual p) = matrixField K p := by
  rw [← adjoin_matrixAlg, matrixAlg_glDual, adjoin_matrixAlg]
end
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
section morphism
variable {l m n : Type} {A : Subalgebra K ℂ}
private theorem entries_mul [Fintype m] {f : Matrix l m ℂ} {g : Matrix m n ℂ}
    (hf : ∀ i j, f i j ∈ A) (hg : ∀ i j, g i j ∈ A) :
    ∀ i j, (f * g) i j ∈ A := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hf _ _) (hg _ _)
private theorem entries_mem {f : Matrix m n ℂ}
    (h : IsRationalPoint K f) (i j) : f i j ∈ A := by
  obtain ⟨z,hz⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  rw [← hz]
  exact A.algebraMap_mem _
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ}
private theorem cmp_fwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f := by
  rw [dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
private theorem cmp_bwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f := by
  rw [dR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
private theorem cmp_vec (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.dR Y f).mulVec = glLinear Y.P ∘ f.mulVec ∘ glLinear X.P⁻¹ := by
  funext v
  simp only [Function.comp_apply, glLinear_apply, mulVec_mulVec, dR, Matrix.mul_assoc]
theorem IsHom.matrixAlg_le_of_injective (h : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : matrixAlg K X.P ≤ matrixAlg K Y.P := by
  have hg : Function.Injective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).injective.comp (hi.comp (glLinear _).injective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_leftInverse hg
    change ∀ i j, X.P.val i j ∈ _
    rw [← Matrix.one_mul X.P.val, ← eu, Matrix.mul_assoc, cmp_fwd]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_mem _ _) (entries_mem hf))
  · obtain ⟨u,hu,eu⟩ := hf.exists_leftInverse hi
    change ∀ i j, (X.P⁻¹).val i j ∈ _
    rw [← Matrix.one_mul (X.P⁻¹).val, ← eu, Matrix.mul_assoc, cmp_bwd X Y]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_inv_mem _ _) (entries_mem h.rat_dR))
theorem IsHom.matrixAlg_le_of_surjective (h : X.IsHom Y f)
    (hi : Function.Surjective f.mulVec) : matrixAlg K Y.P ≤ matrixAlg K X.P := by
  have hg : Function.Surjective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).surjective.comp (hi.comp (glLinear _).surjective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := hf.exists_rightInverse hi
    change ∀ i j, Y.P.val i j ∈ _
    rw [← Matrix.mul_one Y.P.val, ← eu, ← Matrix.mul_assoc, ← cmp_fwd X]
    exact entries_mul (entries_mul (entries_mem h.rat_dR) (matrixAlg_mem _ _)) (entries_mem hu)
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_rightInverse hg
    change ∀ i j, (Y.P⁻¹).val i j ∈ _
    rw [← Matrix.mul_one (Y.P⁻¹).val, ← eu, ← Matrix.mul_assoc, ← cmp_bwd]
    exact entries_mul (entries_mul (entries_mem hf) (matrixAlg_inv_mem _ _)) (entries_mem hu)
theorem IsHom.matrixAlg_eq (h : X.IsHom Y f) (hi : Function.Bijective f.mulVec) :
    matrixAlg K X.P = matrixAlg K Y.P :=
  le_antisymm (h.matrixAlg_le_of_injective hi.1) (h.matrixAlg_le_of_surjective hi.2)
theorem Subquotient.matrixAlg_le (h : X.Subquotient Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P := by
  obtain ⟨_,_,_,_, hi, hinj, hp, hsurj⟩ := h
  exact (hp.matrixAlg_le_of_surjective hsurj).trans (hi.matrixAlg_le_of_injective hinj)
theorem Subquotient.matrixField_le (h : X.Subquotient Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
theorem tensorClosed_matrixAlg_le (A : Subalgebra K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixAlg K X.P ≤ A) where
  unit := by change matrixAlg K 1 ≤ A; simp
  sum := by
    rintro a b _ _ _ _ X Y hx hy
    change matrixAlg K (glSum _) ≤ A
    rw [matrixAlg_glSum]
    exact sup_le hx hy
  tens := fun _ _ _ _ _ _ _ _ hx hy => matrixAlg_glTens_le hx hy
  dual := by
    intro a _ _ X hx
    change matrixAlg K (glDual _) ≤ A
    rwa [matrixAlg_glDual]
  subquotient := fun _ _ _ _ _ _ _ _ hx h => h.matrixAlg_le.trans hx
theorem GeneratedBy.matrixAlg_le (h : X.GeneratedBy Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P :=
  (tensorClosed_matrixAlg_le _).generatedBy le_rfl h
theorem GeneratedBy.matrixField_le (h : X.GeneratedBy Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
end morphism
theorem tensorClosed_matrixField_le (F : IntermediateField K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixField K X.P ≤ F) := by
  simp_rw [← matrixAlg_le_toSubalgebra]
  exact tensorClosed_matrixAlg_le _
namespace Pred
def periodRing (p : Pred K I) : Subalgebra K ℂ :=
  ⨆ (n : FI) (X : RSys K I n) (_ : p X), matrixAlg K X.P
theorem periodRing_le_iff {p : Pred K I} {A : Subalgebra K ℂ} :
    periodRing p ≤ A ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixAlg K X.P ≤ A := by
  simp only [periodRing, iSup_le_iff]
  exact ⟨fun h n _ _ X => h (.of n) X, fun h _ _ hx => h hx⟩
variable {p q : Pred K I} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}
theorem matrixAlg_le_periodRing (h : p X) :
    matrixAlg K X.P ≤ periodRing p :=
  periodRing_le_iff.mp le_rfl h
theorem mem_periodRing (h : p X) (i j) : X.P i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_mem K X.P i j)
theorem inv_mem_periodRing (h : p X) (i j) : (X.P⁻¹) i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_inv_mem K X.P i j)
theorem periodRing_mono (h : p ≤ q) : periodRing p ≤ periodRing q :=
  periodRing_le_iff.mpr fun _ _ _ _ hx => matrixAlg_le_periodRing (h _ _ _ _ hx)
@[simp]
theorem periodRing_generate (p : Pred K I) :
    periodRing (Generate p) = periodRing p := by
  refine le_antisymm ?_ (periodRing_mono (le_generate p))
  rw [periodRing_le_iff]
  have h := generate_le (p := p) (fun _ _ _ _ hx => matrixAlg_le_periodRing hx)
    (tensorClosed_matrixAlg_le (periodRing p))
  exact h
theorem periodRing_eq_adjoin
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → p X.dual) :
    periodRing p = Algebra.adjoin K {z | ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z} := by
  apply le_antisymm
  · rw [periodRing_le_iff]
    intro n _ _ X hx
    rw [matrixAlg_le_iff]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨.of n, X, hx, i, j, rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨.of n, X.dual, h hx, j, i, rfl⟩⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_,_,hx,i,j,rfl⟩
    exact mem_periodRing hx i j
def periodField (p : Pred K I) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (periodRing p : Set ℂ)
theorem periodRing_le_periodField (p : Pred K I) :
    periodRing p ≤ (periodField p).toSubalgebra :=
  IntermediateField.subset_adjoin K _
theorem periodField_le_iff {F : IntermediateField K ℂ} :
    periodField p ≤ F ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixField K X.P ≤ F := by
  rw [periodField, IntermediateField.adjoin_le_iff]
  change periodRing p ≤ F.toSubalgebra ↔ _
  simp only [periodRing_le_iff, matrixAlg_le_toSubalgebra]
theorem matrixField_le_periodField (h : p X) :
    matrixField K X.P ≤ periodField p :=
  periodField_le_iff.mp le_rfl h
theorem mem_periodField (h : p X) (i j) : X.P i j ∈ periodField p :=
  periodRing_le_periodField p (mem_periodRing h i j)
theorem periodField_mono (h : p ≤ q) : periodField p ≤ periodField q :=
  IntermediateField.adjoin.mono _ _ _ (periodRing_mono h)
@[simp]
theorem periodField_generate (p : Pred K I) :
    periodField (Generate p) = periodField p := by
  rw [periodField, periodRing_generate, periodField]
theorem TensorClosed.capture_periodField
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodField p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixField K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixField K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodField p ≤ iSup f :=
    periodField_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [IntermediateField.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
theorem TensorClosed.capture_periodRing
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodRing p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixAlg K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixAlg K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodRing p ≤ iSup f :=
    periodRing_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [Subalgebra.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
end Pred
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Systems ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Matrix Groups Drive
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
theorem connected (F : PathFrame K A α) : ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc
theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y : Sol (RingHom.id K) A) :
    ∃ α : Type, Finite α ∧ ∃ F : PathFrame K A α, F.x = x ∧ F.y = y := by
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  exact ⟨α, inferInstance, ⟨x, y, b, ω, hω⟩, rfl, rfl⟩
open scoped TensorProduct
open KaehlerDifferential
def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }
private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl
variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]
theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..
open Series
private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm
theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]
variable {B β : Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G : PathFrame K B β)
theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f : B →ₐ[K] A)
    (g : C(Sol (algebraMap K ℂ) A, Sol (algebraMap K ℂ) B))
    (hg : ∀ x b, g x b = x (f b))
    (hx : g F.xc = G.xc) (hy : g F.yc = G.yc)
    (j : ℕ) (S : Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)) := by
  have P {R : Type} [CommRing R] (φ : R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc) := by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D, hD⟩ := F.b.compGL_push (x := F.xc) (y := F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩)
    rw [hx, hy] at hD
    rw [RSys.dR, sys, sys, Vertex.sys_P, Vertex.sys_P,
      vertex_P, vertex_P, ← hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  · intro i
    let p : Nat.Primes := i.1
    letI : Fact (Nat.Prime p.val) := ⟨p.prop⟩
    let σ := (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p)
    have := congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f := g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul, Matrix.map_mul, P] at this
    exact this.symm
end PathFrame
variable {X : RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]
theorem PathGenerated.matrixField_le [IteratedComparison] (h : PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F, j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h
variable [ProGalois]
theorem PathGenerated.restrict [NumberField L] (p : PathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PathGenerated (sysRestrict h t X) := by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F, j⟩
  rw [PathFrame.sys, ← Vertex.baseChange_sys, ← PathFrame.vertex_baseChange]
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _
theorem PathGenerated.base [NumberField L] (p : PathGenerated X) (h : K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _
section
variable [Shrinking] [FreeCurve]
theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) :
    ∃ (D : Line K) (B : Cover D) (β : Type) (_ : Finite β) (_ : DecidableEq β)
      (G : PathFrame K B β), ∀ j S, (F.sys j S).Subquotient (G.sys j S) := by
  classical
  obtain ⟨P, hP⟩ := Shrinking.rational {F.x, F.y}
  have hx : IsUnit (F.x P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy : IsUnit (F.y P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have := (P.connected_iff _).mpr F.connected
  obtain ⟨β, _, G, hGx, hGy⟩ := exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L, P.B, β, inferInstance, inferInstance, G, fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx, Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy, Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w, rfl⟩ := Series.coeffEquiv.surjective v
    obtain ⟨u, rfl⟩ := G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff, Series.toMatrix_mulVec ..⟩
theorem pathGenerated_le (p : RSys.Pred qbar (↥S × ↥(GK K))) (hp : p.TensorClosed)
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, p (G.sys j S)) :
    PathGenerated ≤ p := by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F, j⟩
  obtain ⟨D, B, β, _, _, G, h⟩ := F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)
theorem PathGenerated.exists_vertex (h : PathGenerated X)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], Vertex K n → Prop)
    (h0 : ∃ (n : FI) (V : Vertex K n), W V)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V : Vertex K n} {U : Vertex K m}, W V → W U → W (V.sum U))
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, W (G.vertex j)) :
    ∃ (n : FI) (V : Vertex K n), W V ∧ X.GeneratedBy (V.sys S) := by
  let I := Σ n : FI, {V : Vertex K n // W V}
  let u (i : I) := (i.2.val.sys S).Principal
  have : Nonempty I := by obtain ⟨n, V, hV⟩ := h0; exact ⟨⟨n, V, hV⟩⟩
  have cl : (⨆ i, u i).TensorClosed := by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n, V, hV⟩ ⟨m, U, hU⟩
    use ⟨⟨_⟩, V.sum U, hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a, b⟩ := (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le, b.principal_le⟩
  have cov : PathGenerated ≤ ⨆ i, u i := by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩, G.vertex j, hcov ..⟩, RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n, V, hV⟩, e⟩ := (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n, V, hV, e⟩
theorem PathGenerated.exists_ready (h : PathGenerated X)
    (Q : Prop) [CoverReady Q] [Closure] (hK : Dense (K : Set ℂ)) :
    ∃ (n : FI) (V : Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S) := by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩, Vertex.unit K _, continuous_const, Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV, h⟩ ⟨hU, g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU, h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _, CoverReady.ready hK B G _⟩
end
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K := K) (S := S)) where
  unit := PathGenerated.potential .unit
  sum := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual := by
    rintro _ _ _ _ ⟨L, _, h, p⟩
    exact ⟨L, inferInstance, h, p.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ g
    exact ⟨L, inferInstance, h, p.subquotient (g.restrict le_rfl _)⟩
omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p : PotentialPathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X) := by
  obtain ⟨M, _, g, p⟩ := p
  exact ⟨L ⊔ M, inferInstance, le_sup_left, PathGenerated.restrict p le_sup_right t⟩
theorem PotentialPathGenerated.of_span (h : ∀ W : Submodule ℂ (ι → ℂ), W ≠ ⊤ →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
      (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X := by
  suffices hh : ∀ W : Submodule ℂ (ι → ℂ),
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
        (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y → Y.IsHom (sysBase h X) f → f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b : Submodule ℂ (ι → ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e : f.mulVecLin.range = ⊤
    · exact ⟨M, inferInstance, p, hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N, _, q, m, Z, g, hZ, hg, hg'⟩ := h _ e
    let a : M ≤ M ⊔ N := le_sup_left
    let b : N ≤ M ⊔ N := le_sup_right
    have hf' : (sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'' : (sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by simp⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Path ===
section
namespace OAI.NumberTheory.Transcendence
open Groups Matrix Curves Drive Arith Filter
variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
variable {ι : Type} [DecidableEq ι] [Fintype ι]
lemma Curves.PathGenerated.T_mul {X : RSys qbar (↥S × ↥(GK K)) ι}
    (h : PathGenerated X) (p : S) (g g' : GK K) :
    X.T (p, g*g') = X.T (p,g) * X.T (p,g') := by
  induction h with
  | of h =>
    cases h with
    | sys F j => exact map_mul ((F.vertex j).galC p) g g'
  | unit => exact (one_mul _).symm
  | sum _ _ ih ij =>
    rw [RSys.sum_T, ih, ij]
    exact map_mul glSum (_,_) (_,_)
  | tens _ _ ih ij =>
    rw [RSys.tens_T, ih, ij]
    exact map_mul glTens (_,_) (_,_)
  | dual _ ih =>
    rw [RSys.dual_T, ih]
    exact map_mul glDual _ _
  | subquotient _ e ih => exact e.T_mul ih
namespace Exponential
open Lens Displacement
open IntermediateField in
private lemma extend (K : IntermediateField ℚ ℂ) [NumberField K] (β : qbar) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ (β : ℂ) ∈ L := by
  have : FiniteDimensional ℚ ℚ⟮(β:ℂ)⟯ := adjoin.finiteDimensional β.property
  have : NumberField ℚ⟮(β:ℂ)⟯ := NumberField.of_module_finite ℚ _
  exact ⟨K ⊔ ℚ⟮(β:ℂ)⟯, inferInstance, le_sup_left,
    (show ℚ⟮(β:ℂ)⟯ ≤ _ from le_sup_right) (mem_adjoin_simple_self ℚ _)⟩
private lemma dense_extension (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  obtain ⟨L,hL,h,hi⟩ := extend K ⟨Complex.I, Complex.isIntegral_rat_I⟩
  refine ⟨L,hL,h,fun z => ?_⟩
  let C := L.toSubfield.topologicalClosure
  have hr (x : ℝ) : (x:ℂ) ∈ C := by
    refine Rat.denseRange_cast.induction_on x ?_ ?_
    · exact L.toSubfield.isClosed_topologicalClosure.preimage Complex.continuous_ofReal
    · intro q
      rw [Complex.ofReal_ratCast]
      exact L.toSubfield.le_topologicalClosure (L.algebraMap_mem q)
  change z ∈ C
  rw [← Complex.re_add_im z]
  exact C.add_mem (hr _) (C.mul_mem (hr _) (L.toSubfield.le_topologicalClosure hi))
private lemma coordination : Witness.LightCoordination := by
  intro σ β T hf ht
  obtain ⟨K,hK,h⟩ := Scale.finite_over hf ht
  obtain ⟨L,hL,ge,hb⟩ := extend K β
  refine ⟨L,σ.Sover L,hL,hb, ?_, fun t hm => σ.Sover_mono ge (h t hm),
    fun _ he => Scale.mem_Sover.mp he⟩
  exact not_countable (α := σ.Sover L)
theorem PathCharacterObstruction.assemblyStep
    [CurveTopo] [Perfect] [ProGalois] [Shrinking] [FreeCurve]
    [Closure] [CoverReadyQual]
    (ct : CancelToChar) (np : Probe.NoPacket) :
    PathCharacterObstruction := by
  intro K _ S ι _ _ X hx hs G hm hz hc hd
  refine ct _ _ hz hc hd ?_
  obtain ⟨L,hL,e,hl⟩ := dense_extension K
  have he : Extracted L S False (sysBase e X) := by
    refine pathGenerated_le _ (extracted_tensorClosed ..) ?_ _ _ _ _ (hx.base e)
    intro D B β _ _ F j
    exact extracted_sys (CoverReady.ready hl B F j) (F.continuous_gal j) _
  change Cancels G (sysBase e X).P
  refine cancels_of_extracted np coordination he ⟨K, inferInstance, ?_⟩ ?_
  · exact (eventually_cofinite.mpr hs).mono fun _ h _ => h
  · intro F _ ef
    have : (Subgroup.inclusion (GK_antitone (e.trans ef))).range.FiniteIndex := by
      rw [Subgroup.inclusion_range]
      infer_instance
    exact hm.restrict_finiteIndex hc hx.T_mul
      (Subgroup.inclusion (GK_antitone (e.trans ef)))
end Exponential
end OAI.NumberTheory.Transcendence
end


theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1.H4 := by
  intro hCT hSh hFL hP hPG hFC hCR hDC hCC hNP
  haveI := hCT; haveI := hSh; haveI := hFL; haveI := hP; haveI := hPG
  haveI := hFC; haveI := hCR; haveI := hDC
  exact OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep hCC hNP
