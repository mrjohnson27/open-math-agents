import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H2_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
-- Folded single-file step proof (<= 1,850 KiB) combining reduction + child proofs.

section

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

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Tape ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker
variable {K L X Y : Type}
public def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
public def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)
public def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
public def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
public structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K
namespace Tape
variable (t : Tape K)
public def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩
public abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl
variable [Ring K]
public def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
public def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F
public def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
public def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K
public def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)
variable [Ring K] [Ring L] (f : K →+* L)
theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]
theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _
theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]
theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]
namespace Tape
variable (t : Tape K)
theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl
theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]
theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}
lemma mean_le (h : Budget f a) : mean K f ≤ a := h.cost
lemma cost_nonneg (h : Budget f a) : 0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h : Budget f a) (hn : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) :
    Budget g a :=
  let hl := h.light.of_nonneg_of_le hn hle
  ⟨hl, hn, (mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩
lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h : Budget f a) {y : K} (hy : ∀ v : Emb K, v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a := by
  refine ⟨h.light.sub (light_log y), fun v => sub_nonneg.mpr ?_, ?_⟩
  · by_cases hz : y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub, product_formula, sub_zero]
    exact h.mean_le
lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h : Budget f a) {x : K} (hx : ∀ v : Emb K, v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MatOp ===
section
section
noncomputable section
open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset
namespace Matrix
variable {m n p q r s R S : Type*}
section Block
public def prodBlock (A : Matrix (m × p) (n × q) R) : Matrix m n (Matrix p q R) :=
  (comp ..).symm A
variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)
theorem prodBlock_injective :
    Function.Injective (prodBlock (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  (comp ..).symm.injective
theorem prodBlock_ext {A B : Matrix (m × p) (n × q) R}
    (h : ∀ i j, A.prodBlock i j = B.prodBlock i j) : A = B :=
  prodBlock_injective (Matrix.ext h)
@[simp]
theorem prodBlock_apply (k l) : A.prodBlock i j k l = A (i, k) (j, l) := rfl
theorem prodBlock_zero [Zero R] : (0 : Matrix (m × p) (n × q) R).prodBlock i j = 0 := rfl
theorem prodBlock_add [Add R] :
    (A + B).prodBlock i j = A.prodBlock i j + B.prodBlock i j := rfl
theorem prodBlock_sub [Sub R] :
    (A - B).prodBlock i j = A.prodBlock i j - B.prodBlock i j := rfl
theorem prodBlock_smul [SMul S R] (a : S) :
    (a • A).prodBlock i j = a • A.prodBlock i j := rfl
theorem prodBlock_sum {ι : Type*} [AddCommMonoid R]
    (t : Finset ι) (F : ι → Matrix (m × p) (n × q) R) (i : m) (j : n) :
    (∑ k ∈ t, F k).prodBlock i j = ∑ k ∈ t, (F k).prodBlock i j := by
  ext; simp only [prodBlock_apply, Matrix.sum_apply]
theorem prodBlock_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] (i' : m) :
    (1 : Matrix (m × p) (m × p) R).prodBlock i i' = if i = i' then 1 else 0 := by
  ext
  by_cases h : i = i' <;> simp [h, Matrix.one_apply]
theorem prodBlock_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (B : Matrix (n × q) (r × s) R) (i : m) (j : r) :
    (A * B).prodBlock i j = ∑ k, A.prodBlock i k * B.prodBlock k j := by
  ext; simp only [prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl
end Block
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}
section Basic
variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]
theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'
theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i
theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)
theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)
theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)
theorem opNorm_map_le (A : Matrix m n R) (f : R → S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _
theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
theorem opNorm_transpose_le (A : Matrix m n R) :
    ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ :=
  opNorm_le_card (norm_nonneg _) fun _ _ => A.entry_le_opNorm _ _
theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl
theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective
theorem opNorm_reindex (A : Matrix m n R) (u : m ≃ p) (v : n ≃ q) :
    ‖reindex u v A‖ = ‖A‖ :=
  A.opNorm_submatrix_equiv u.symm v.symm
theorem opNorm_comp_le (A : Matrix m n (Matrix p q R)) :
    ‖comp _ _ _ _ _ A‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm i.1)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun j _ => (A i.1 j).row_le_opNorm i.2)
theorem opNorm_le_prodBlock (A : Matrix (m × p) (n × q) R) :
    ‖A‖ ≤ ‖A.prodBlock‖ :=
  A.prodBlock.opNorm_comp_le
theorem opNorm_le_card_block {A : Matrix (m × p) (n × q) R} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A.prodBlock i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c :=
  A.opNorm_le_prodBlock.trans (opNorm_le_card hc h)
theorem opNorm_block_le (A : Matrix (m × p) (n × q) R) (i j) :
    ‖A.prodBlock i j‖ ≤ ‖A‖ :=
  A.opNorm_submatrix_le (Prod.mk i) (v := Prod.mk j) (fun _ _ => congrArg Prod.snd)
theorem opNorm_fromRows_le (A : Matrix m n R) (B : Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)
theorem opNorm_fromCols_le (A : Matrix m n R) (B : Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)
theorem opNorm_fromBlocks_le (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (D : Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))
theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]
theorem opNorm_blockDiagonal'_le [DecidableEq p] {ι κ : p → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal' A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨k, i⟩
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
    exact ((A k).row_le_opNorm i).trans (h k)
  intro k' _ hk
  simp only [blockDiagonal'_apply_ne _ _ _ hk.symm, norm_zero, sum_const_zero]
end Basic
theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _
namespace Norms.Operator
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))
end Norms.Operator
section Analytic
variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}
theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)
theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j
theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)
theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h
end Analytic
end Matrix
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A : Matrix m n R} {c : ℝ}
theorem MatSmall.of_op (h : ‖A‖ ≤ Real.exp c) : MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h
theorem MatSmall.op (h : MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ProdSwap ===
section
section
open scoped Kronecker
variable {m n k p q r R : Type*}
namespace Matrix
public def prodSwap (A : Matrix (m × p) (n × q) R) :
    Matrix (p × m) (q × n) R :=
  A.submatrix Prod.swap Prod.swap
variable (A B : Matrix (m × p) (n × q) R)
@[simp] theorem prodSwap_apply (i j) :
    A.prodSwap i j = A i.swap j.swap := rfl
@[simp] theorem prodSwap_prodSwap : A.prodSwap.prodSwap = A := rfl
theorem prodSwap_injective :
    Function.Injective (prodSwap (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  Function.LeftInverse.injective (g := prodSwap) prodSwap_prodSwap
theorem prodSwap_zero [Zero R] :
    (0 : Matrix (m × p) (n × q) R).prodSwap = 0 := rfl
theorem prodSwap_add [Add R] :
    (A + B).prodSwap = A.prodSwap + B.prodSwap := rfl
theorem prodSwap_sub [Sub R] :
    (A - B).prodSwap = A.prodSwap - B.prodSwap := rfl
theorem prodSwap_smul {S : Type*} [SMul S R] (x : S) :
    (x • A).prodSwap = x • A.prodSwap := rfl
theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]
theorem prodSwap_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (C : Matrix (n × q) (k × r) R) :
    (A * C).prodSwap = A.prodSwap * C.prodSwap :=
  (submatrix_mul_equiv A C _ (Equiv.prodComm ..) _).symm
theorem prodSwap_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    (1 : Matrix (m × p) (m × p) R).prodSwap = 1 := by
  ext
  simp [Matrix.one_apply]
theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _
variable [Semiring R]
theorem prodBlock_one_kron [DecidableEq m] (b : Matrix p q R) (i j : m) :
    ((1 : Matrix m m R) ⊗ₖ b).prodBlock i j = if i = j then b else 0 := by
  rw [prodBlock_kronecker, one_apply]
  split <;> simp
theorem prodBlock_mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    (b : Matrix q r R) (i : m) (j : n) :
    (A * ((1 : Matrix n n R) ⊗ₖ b)).prodBlock i j = A.prodBlock i j * b := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h, Matrix.mul_zero]
theorem prodBlock_one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    (b : Matrix r p R) (i : m) (j : n) :
    (((1 : Matrix m m R) ⊗ₖ b) * A).prodBlock i j = b * A.prodBlock i j := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h.symm, Matrix.zero_mul]
theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]
end Matrix
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (log)
variable [NormedField R] {A B : Matrix (m × p) (n × q) R} {a b : ℝ}
theorem Near.prodSwap [Fintype n] [Fintype q] (h : Near a b A B) :
    Near a b A.prodSwap B.prodSwap :=
  h.submatrix _ _
namespace MatSmall
theorem prodSwap (h : MatSmall a A) : MatSmall a A.prodSwap :=
  h.submatrix _ _
theorem prodSwap_iff : MatSmall a A.prodSwap ↔ MatSmall a A :=
  ⟨fun h => h.prodSwap, prodSwap⟩
theorem prodBlock (h : MatSmall a A) (i j) : MatSmall a (A.prodBlock i j) :=
  h.submatrix _ _
theorem prodBlock_iff : MatSmall a A ↔ ∀ i j, MatSmall a (A.prodBlock i j) :=
  ⟨prodBlock, fun h i j => h i.1 j.1 i.2 j.2⟩
theorem mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    {c : Matrix q r R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card q)) (A * ((1 : Matrix n n R) ⊗ₖ c)) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_mul_one_kron]
  exact (h.prodBlock i j).mul hc
theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    {c : Matrix r p R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card p)) (((1 : Matrix m m R) ⊗ₖ c) * A) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_one_kron_mul]
  exact hc.mul (h.prodBlock i j)
theorem mul_kron_one [Fintype n] [Fintype q] [DecidableEq q]
    {c : Matrix n k R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card n)) (A * (c ⊗ₖ (1 : Matrix q q R))) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact h.prodSwap.mul_one_kron hc
theorem kron_one_mul [Fintype m] [Fintype p] [DecidableEq p]
    {c : Matrix k m R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card m)) ((c ⊗ₖ (1 : Matrix p p R)) * A) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact hc.one_kron_mul h.prodSwap
end MatSmall
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Model ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Matrix MatrixApprox
open Real (log)
open scoped Kronecker
variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}
theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩
theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx
theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _
theorem allowed_mono {S' : Set (Matrix X Y ℂ)} (h : S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)
theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩
theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {S' : Set (Matrix X Y ℂ)} (hs : S ⊆ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1, h2, M, allowed_mono hs h3, h4⟩
variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}
public def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem gauge_kron (g : Matrix X Y ℂ) (D : Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
theorem gauge_allowed (hf : F ∈ allowed m n S) (hs : ∀ g ∈ S, b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S' := by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, D, rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D
theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d : ℂ)
    (F : Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F) := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk, cut, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
variable {a b}
theorem small_gauge (hf : MatSmall h F) (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])
variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
theorem HasModel.transform (hf : HasModel h p r j S d g F)
    (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs : ∀ x ∈ S, b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F) := by
  obtain ⟨h1, h2, M, h3, h4, h5, L, hl, he⟩ := hf
  refine ⟨small_gauge h1 ha hb hc, ?_, _, gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc, ?_, gauge a b L, ?_, ?_⟩
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub, ← map_sub]
    exact small_gauge he ha hb hc
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.System ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
variable {A : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace System
open Path.Homotopic.Quotient
variable (s : System A ι) {x y z : U A} {R : ℝ}
theorem mul_symm (p : πpath x y) : s.T p * s.T p.symm = 1 := by
  rw [← s.trans, symm_trans, s.refl]
theorem symm_mul (p : πpath x y) : s.T p.symm * s.T p = 1 := by
  rw [← s.trans, trans_symm, s.refl]
theorem symm (p : πpath x y) : s.T p.symm = (s.T p)⁻¹ :=
  (inv_eq_right_inv (s.mul_symm p)).symm
public def iso (p : πpath x y) : (Matrix ι ι ℂ)ˣ :=
  ⟨s.T p, s.T p.symm, s.mul_symm p, s.symm_mul p⟩
public def forward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct x (toU A w))
public def backward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)
theorem forward_mul_backward (x : U A) (w : ℂ) :
    s.forward x w * s.backward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.mul_symm (direct x (toU A w))
theorem backward_mul_forward (x : U A) (w : ℂ) :
    s.backward x w * s.forward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.symm_mul (direct x (toU A w))
@[simp] theorem forward_coe (x y : U A) : s.forward x y = s.T (direct x y) := by
  rw [forward, toU_coe]
@[simp] theorem backward_coe (x y : U A) : s.backward x y = s.T (direct y x) := by
  rw [backward, toU_coe]
theorem forward_center (x : U A) : AnalyticAt ℂ (s.forward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)
theorem backward_center (x : U A) : AnalyticAt ℂ (s.backward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)
theorem analytic_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => s.T (direct (toU A p.1) (toU A p.2))) (x,y) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      s.forward y p.2 * s.T (direct x y) * s.backward x p.1) (x,y) :=
    (((s.forward_center y).comp_of_eq analyticAt_snd rfl).op_mul analyticAt_const).op_mul
      ((s.backward_center x).comp_of_eq analyticAt_fst rfl)
  refine ha.congr ?_
  have ht : Tendsto (fun p : ℂ × ℂ => (toU A p.1, toU A p.2)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    ((tendsto_toU x).comp (continuous_fst.continuousAt (x := ((x:ℂ),(y:ℂ))))).prodMk_nhds
      ((tendsto_toU y).comp (continuous_snd.continuousAt (x := ((x:ℂ),(y:ℂ)))))
  filter_upwards [ht.eventually (eventually_direct_square h)] with p hp
  rw [forward, ← s.trans, hp, s.trans, Matrix.mul_assoc,
    show s.T (direct x (toU A p.1)) * _ = 1 from s.forward_mul_backward x p.1, Matrix.mul_one]
theorem continuous_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ContinuousAt (fun p : U A × U A => s.T (direct p.1 p.2)) (x,y) := by
  have ht : ContinuousAt (fun p : U A × U A => ((p.1 : ℂ), (p.2 : ℂ))) (x,y) :=
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousAt
  refine ((s.analytic_direct h).continuousAt.comp_of_eq ht rfl).congr ?_
  exact .of_forall fun p => by simp only [Function.comp_apply]; rw [toU_coe, toU_coe]
theorem forward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.forward y w * s.T (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward, forward, ← s.trans, hw]
theorem backward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.T (direct y x) * s.backward y w) := by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward, backward, ← s.trans, hw]
theorem analytic_forward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y := y) h).symm
theorem analytic_backward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y := y) h).symm
public def Control (R b : ℝ) : Prop :=
  ∀ ⦃x y : U A⦄, Edge R x y → ‖s.T (direct x y)‖ ≤ exp b
theorem exists_control (hR : 0 < R) : ∃ b : ℝ, 1 ≤ b ∧ s.Control R b := by
  have hc : ContinuousOn (fun p : U A × U A => s.T (direct p.1 p.2))
      {p | Edge R p.1 p.2} := by
    rintro ⟨x,y⟩ hp
    exact (s.continuous_direct (Edge.segment_subset hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_edges A hR).bddAbove_image hc.norm
  refine ⟨max C 1, le_max_right .., fun x y h => ?_⟩
  exact (hC ⟨(x,y),h,rfl⟩).trans
    ((le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
variable {s} {b : ℝ}
theorem Control.short (h : s.Control R b) {p : πpath x y} {n : ℕ}
    (hp : Short R n p) : ‖s.T p‖ ≤ exp (n * b) := by
  induction hp with
  | refl => simpa [s.refl] using opNorm_one_le
  | step _ he ih =>
    rw [s.trans, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      add_comm, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h he) ih (norm_nonneg _) (Real.exp_nonneg _))
theorem Control.weaken (h : s.Control R b) {b' : ℝ} (hb : b ≤ b') :
    s.Control R b' :=
  fun _ _ he => (h he).trans (Real.exp_le_exp.mpr hb)
theorem Control.restrict (h : s.Control R b) {S : ℝ} (hS : 0 < S) (hle : S ≤ R) :
    s.Control S b :=
  fun _ _ he => h (he.mono hS hle)
end System
variable {z : ℕ → U A} {R δ : ℝ} {t i : ℕ}
open Path.Homotopic.Quotient
theorem path_step (z : ℕ → U A) (i : ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))) := by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path, ih, ← trans_assoc]
    rfl
theorem Chain.edge (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)
theorem Chain.short (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i ≤ t) :
    Short R i (path i z) := by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)
namespace System
variable (s : System A ι)
public def along (z : ℕ → U A) (i : ℕ) (w : ℂ) : Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)
theorem along_zero : s.along z 0 = s.forward (z 0) := by
  ext w
  simp [along, path, s.refl]
theorem along_germ (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1) : ℂ)] s.along z (i+1) := by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along, along, hw, path_step, s.trans, Matrix.mul_assoc]
theorem analytic_along {w : ℂ} (h : segment ℝ (z i : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const
end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Tau ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
open MatrixApprox
theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
theorem translateMat_small {R : Type*} [NormedField R] {a : R} {h : ℝ}
    (m n : ℕ) (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a) := by
  intro i j
  rw [translateMat_apply, norm_mul, norm_pow]
  have hj := j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, add_mul, one_mul, mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)
namespace Curves.Continuation
theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl
theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl
theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]
theorem tau_small {R : Type*} [NormedField R] (m t : ℕ) (z : ℕ → R)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    MatSmall ((4 + 2*h) * len m t) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    rw [tau_zero]
    exact MatSmall.one.mono (by positivity)
  | succ t ih =>
    rw [tau_succ]
    refine ((ih (fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi))).mul
      (translateMat_small _ _ hh (hz 0 (Nat.zero_lt_succ _)))).mono ?_
    rw [Fintype.card_fin, len, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Real.log_le_self (Nat.cast_nonneg (len m t))]
end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates
open Polynomial Filter
open scoped Topology
section
variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]
theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩
end
theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim
public def Averaging (K : Type*) [NormedField K] : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 0 < ‖(n : K)‖ ∧
    ∀ (M : ℝ) (f : ℕ → K), (∀ j, ‖f j‖ ≤ M) →
      ‖∑ j ∈ Finset.range n, f j‖ ≤ M * ‖(n : K)‖
theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)
theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])
theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs
section
variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]
theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)
theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i
end
section
variable {K : Type*} [NormedField K]
theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]
end
end DiskEstimates
namespace Line
open DiskEstimates Polynomial
variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)
theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb
theorem exists_growth_bound (x : L.R) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : Sol ι L.R,
      ‖p L.t‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (p L.t) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj L.d x
  let g := f.map ι
  obtain ⟨M,hM⟩ := (g.finite_range_coeff.image norm).bddAbove
  have hc (i) : ‖g.coeff i‖ ≤ M := hM ⟨_,⟨i,rfl⟩,rfl⟩
  have hM0 := (norm_nonneg _).trans (hc 0)
  refine ⟨(g.natDegree+1 : ℝ)*M * (‖ι L.d.leadingCoeff‖⁻¹)^m,
    g.natDegree + L.d.natDegree * m, by positivity, fun R hR p hp h => ?_⟩
  have hx := congrArg p hf
  rw [_root_.map_mul, _root_.map_pow, L.sol_poly, L.sol_poly, ← eval_map (p := f)] at hx
  have hd := (L.eval_isUnit p).ne_zero
  calc
    ‖p x‖ = ‖g.eval (p L.t)‖ * (‖L.d.eval₂ ι (p L.t)‖⁻¹) ^ m := by
      rw [show g = f.map ι from rfl, ← hx, norm_mul, norm_pow, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hd))]
    _ ≤ ((g.natDegree+1 : ℝ)*(M*R^g.natDegree)) *
        (‖ι L.d.leadingCoeff‖⁻¹ * R ^ L.d.natDegree) ^ m := by
      have hr0 : 0 < R := by linarith
      exact mul_le_mul
        (norm_eval_le le_rfl zero_lt_one (by simpa) (p L.t) hR (by simpa))
        (pow_le_pow_left₀ (by positivity) (L.inv_norm_eval_d_le ι hr0 _ h) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring
end Line
open Polynomial
theorem DiskEstimates.norm_le_of_monic_root {K : Type*} [NormedField K]
    {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M) :
    ‖z‖ ≤ M + 1 := by
  let m : NNReal := ⟨M,hM⟩
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hp.ne_zero).le.trans
    (show p.cauchyBound ≤ m + 1 by
      rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
      exact add_le_add (Finset.sup_le fun _ hi => h _ (Finset.mem_range.mp hi)) le_rfl))
namespace Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
theorem exists_growth_bound (x : A) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := L.R) x
  choose c n hc h using L.exists_growth_bound ι
  obtain ⟨C,hC⟩ := (f.finite_range_coeff.image c).bddAbove
  obtain ⟨N,hN⟩ := (f.finite_range_coeff.image n).bddAbove
  have hC0 : 0 ≤ C := (hc _).trans (hC ⟨_,⟨0,rfl⟩,rfl⟩)
  refine ⟨C+1,N, by positivity, fun R hR p hp hd => ?_⟩
  let g := p.toRingHom.comp (algebraMap L.R A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  rw [add_mul,one_mul]
  have hr0 : 0 ≤ R := by linarith
  refine (DiskEstimates.norm_le_of_monic_root (M := C*R^N) (hf.map g)
    hz (by positivity) ?_).trans (add_le_add le_rfl (one_le_pow₀ hR))
  intro i _
  rw [coeff_map]
  exact (h _ R hR (A.res p) hp hd).trans (mul_le_mul (hC ⟨_,⟨i,rfl⟩,rfl⟩)
    (pow_le_pow_right₀ hR (hN ⟨_,⟨i,rfl⟩,rfl⟩)) (by positivity) hC0)
open Filter
theorem exists_growth (x : A) :
    ∃ n : ℕ, ∀ᶠ (R : ℝ) in atTop, ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ R^n := by
  obtain ⟨C,n,hC,h⟩ := A.exists_growth_bound ι x
  refine ⟨n+1, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with R hr hR p hp hd
  rw [pow_succ']
  exact (h R hR p hp hd).trans (mul_le_mul_of_nonneg_right hr (pow_nonneg (hC.trans hr) n))
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Change ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change
variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)
@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a
@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a
section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}
theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]
end
variable {R : Type} [CommRing R] {ι' : k' →+* R}
@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _
theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp
end OAI.NumberTheory.Transcendence.Curves.Cover.Change
end
end


namespace OMAFold.N74e6beecc8fd

open OAI.NumberTheory.Transcendence.Curves

def H1 : Prop := Continuation.ContinuationClaim
def H2 : Prop :=
  CurveTopo → Perfect → ProGalois → Cover.FrameSheets → Cover.WindowKit →
    Cover.HasTransferQual → Continuation.ContinuationClaim → CoverReadyQual

theorem main : H1 → H2 → OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H2_R1.H4 :=
  fun h1 h2 hCT hP hPG hFS hWK hTQ => h2 hCT hP hPG hFS hWK hTQ h1

end OMAFold.N74e6beecc8fd
end


-- === FOLDED CHILD H1 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Parameters ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
def pathLen (D Y : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ⌈D * Y^2⌉₊
structure Room (D X Y : ℝ) (t m h : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_X : 1 ≤ X
  Ylarge : 100 * D ≤ Y
  hlarge : 4 ≤ h
  cost : 4 * D * h ≤ m
  prec : 4 * X * m ≤ Y * h / 4
  degree : (t : ℝ) * ⌈D * h⌉₊ ≤ m / X
  testing : D * Y ≤ X^20
  charge : pathLen D Y t * (2 * (m / X^20)) ≤ h / 100
  length : pathLen D Y t + ⌈Y⌉₊ * pathLen D Y t ≤ ⌈X^20⌉₊
namespace Room
variable {D X Y : ℝ} {t m h : ℕ} (r : Room D X Y t m h)
section
include r
lemma one_le_Y : 1 ≤ Y := by linarith [r.one_le_D, r.Ylarge]
lemma Ypos : 0 < Y := one_pos.trans_le r.one_le_Y
lemma Dpos : 0 < D := one_pos.trans_le r.one_le_D
lemma Xpos : 0 < X := one_pos.trans_le r.one_le_X
lemma h_le_m : (h : ℝ) ≤ m :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show 1 ≤ 4 * D by linarith [r.one_le_D])).trans r.cost
lemma slope : 2 * (m / X^20) ≤ h / (D * Y) := by
  rw [le_div_iff₀' (mul_pos r.Dpos r.Ypos)]
  have hX := r.Xpos
  have hl : D * Y ≤ pathLen D Y t := calc
    _ ≤ D * Y^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ r.one_le_Y (by decide)) r.Dpos.le
    _ ≤ ⌈D * Y^2⌉₊ := Nat.le_ceil _
    _ ≤ _ := by unfold pathLen; exact_mod_cast Nat.le_add_left ..
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (r.charge.trans (div_le_self (by positivity) (by norm_num)))
end
private lemma ceil2 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)
lemma exists_room (hd : 1 ≤ D)
    (hx : 1000 * D * (t + 1) ≤ X) (hm : X^20 ≤ m) :
    ∃ Y h, Room D X Y t m h := by
  have hd' := zero_le_one.trans hd
  have hdx : 1000 * D ≤ X :=
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans hx
  have ht : (t : ℝ) + 1 ≤ X :=
    (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1000 * D by linarith only [hd])).trans hx
  have hx' : 1000 ≤ X := by linarith only [hdx, hd]
  have hx1 : 1 ≤ X := by linarith only [hx']
  have hx0 : 0 < X := one_pos.trans_le hx1
  have hxs : X ≤ m / X^2 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hx1 (by decide : 3 ≤ 20)).trans hm
  let h := ⌈m / X^2⌉₊
  have hl : m / X^2 ≤ h := Nat.le_ceil _
  have hh : 1000 ≤ (h : ℝ) := hx'.trans (hxs.trans hl)
  have maxcost : (t+1) * (4 * D * h) ≤ m / X := calc
    _ = (8 * D * (t+1)) * (h / 2) := by ring
    _ ≤ X * (m / X^2) := by
      have hh' : (h : ℝ) / 2 ≤ m / X^2 :=
        (div_le_iff₀' (by norm_num)).mpr (ceil2 (hx1.trans hxs))
      gcongr
      refine le_trans ?_ hx
      gcongr; norm_num
    _ = _ := by field_simp
  have hpow (k : ℕ) (hk : k ≠ 0) : 1000 ≤ X^k :=
    hx'.trans (le_self_pow₀ hx1 hk)
  have hdX : D ≤ X := by linarith only [hdx, hd]
  have hlen : (pathLen D (X^4) t : ℝ) ≤ X^10 := by
    rw [pathLen, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ X + (D * (X^4)^2 + 1) :=
        add_le_add ht (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ X^9 + (X * (X^4)^2 + X^9) := by
        exact add_le_add (le_self_pow₀ hx1 (by decide))
          (add_le_add (mul_le_mul_of_nonneg_right hdX (by positivity)) (one_le_pow₀ hx1))
      _ = 3 * X^9 := by ring
      _ ≤ X * X^9 := by gcongr; linarith only [hx']
      _ = X^10 := (pow_succ' ..).symm
  refine ⟨X^4, h, hd, hx1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 100 * D ≤ X by linarith only [hdx, hd]).trans
      (le_self_pow₀ hx1 (by decide))
  · exact_mod_cast (by linarith only [hh] : 4 ≤ (h : ℝ))
  · exact (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
        (maxcost.trans (div_le_self (by positivity) hx1))
  · calc
      _ ≤ (X / 4) * X * m := by gcongr; linarith only [hx']
      _ = X^4 * (m / X^2) / 4 := by field_simp
      _ ≤ _ := by gcongr
  · have : (⌈D * h⌉₊ : ℝ) ≤ 4 * D * h :=
      (ceil2 (one_le_mul_of_one_le_of_one_le hd (by linarith only [hh]))).trans
        (by rw [mul_assoc]; gcongr; norm_num)
    refine le_trans ?_ maxcost
    gcongr; exact le_add_of_nonneg_right zero_le_one
  · calc
      _ ≤ X * X^4 := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by decide)
  · calc
      _ ≤ X^10 * ((X^8 / 100) * (m / X^20)) := by
        gcongr
        linarith only [hpow 8 (by decide)]
      _ = (m / X^2) / 100 := by field_simp
      _ ≤ _ := by gcongr
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, ← one_add_mul]
    calc
      _ ≤ (1 + 2 * X^4) * X^10 := by
        gcongr
        exact ceil2 (one_le_pow₀ hx1)
      _ ≤ (X^6 * X^4) * X^10 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 3 * X^4 ≤ X^6 * X^4 := by
          gcongr; linarith only [hpow 6 (by decide)]
        linarith only [this, hpow 4 (by decide)]
      _ = X^20 := by ring
      _ ≤ _ := Nat.le_ceil _
end Room
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Poly ===
section
noncomputable section
open Set
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {M N T ι : Type*} {n m : ℕ}
namespace Poly
section
variable [AddCommGroup M] [Module ℂ M] {P Q : ℂ → M}
variable [AddCommGroup N] [Module ℂ N]
variable [AddCommGroup T] [Module ℂ T]
lemma congr (hP : Poly n P) (h : ∀ z, P z = Q z) : Poly n Q :=
  funext h ▸ hP
lemma zero : Poly n (fun _ => (0 : M)) :=
  ⟨fun _ => 0, by simp⟩
lemma add (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z + Q z) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  exact ⟨fun i => f i + g i, by simp_rw [hf, hg, smul_add, Finset.sum_add_distrib]; simp⟩
lemma map (hP : Poly n P) (f : M →ₗ[ℂ] N) :
    Poly n (fun z => f (P z)) := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨fun i => f (g i), by simp [hg]⟩
lemma neg (hP : Poly n P) : Poly n (fun z => -P z) :=
  hP.map (-LinearMap.id)
lemma sub (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z - Q z) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg
lemma const_smul (a : ℂ) (hP : Poly n P) : Poly n (fun z => a • P z) :=
  hP.map (a • LinearMap.id)
lemma smul_const {p : ℂ → ℂ} (hp : Poly n p) (x : M) :
    Poly n (fun z => p z • x) :=
  hp.map (LinearMap.id.smulRight x)
lemma sum (s : Finset ι) {P : ι → ℂ → M}
    (h : ∀ i ∈ s, Poly n (P i)) : Poly n (fun z => ∑ i ∈ s, P i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n := n) (M := M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))
lemma monomial {i : ℕ} (hi : i ≤ n) (x : M) :
    Poly n (fun z => z ^ i • x) :=
  ⟨fun j => if j = i then x else 0, by simp [smul_ite, hi]⟩
lemma const (x : M) : Poly n (fun _ => x) := by
  simpa using monomial (Nat.zero_le n) x
lemma zero_iff (P : ℂ → M) : Poly 0 P ↔ ∃ x, P = fun _ => x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, funext (by simpa using hf)⟩
  · rintro ⟨x, rfl⟩; exact const x
lemma pow_id (n : ℕ) : Poly n (fun z => z ^ n) := by
  simpa using monomial (le_refl n) (1 : ℂ)
protected lemma id : Poly 1 (fun z => z) := by simpa using pow_id 1
lemma mono (hP : Poly n P) (hn : n ≤ m) : Poly m P := by
  obtain ⟨f, hf⟩ := hP
  exact (sum _ (fun i hi =>
    monomial ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn) (f i))).congr
    (fun z => (hf z).symm)
lemma bilinear {Q : ℂ → N} (hP : Poly n P) (hQ : Poly m Q)
    (b : M →ₗ[ℂ] N →ₗ[ℂ] T) :
    Poly (n + m) (fun z => b (P z) (Q z)) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  simp only [hf, hg, map_sum, LinearMap.sum_apply]
  refine sum _ fun j hj => sum _ fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  exact (monomial (Nat.add_le_add hi hj) (b (f i) (g j))).congr (by
    intro z; simp [pow_add, mul_smul]; exact smul_comm _ _ _)
lemma smul {p : ℂ → ℂ} (hp : Poly n p) (hP : Poly m P) :
    Poly (n + m) (fun z => p z • P z) :=
  hp.bilinear hP (LinearMap.lsmul ℂ M)
end
section
variable [Ring M] [Algebra ℂ M] {P Q : ℂ → M}
lemma mul (hP : Poly n P) (hQ : Poly m Q) :
    Poly (n + m) (fun z => P z * Q z) :=
  hP.bilinear hQ (LinearMap.mul ℂ M)
lemma const_mul (a : M) (hP : Poly n P) :
    Poly n (fun z => a * P z) :=
  hP.map (LinearMap.mul ℂ M a)
lemma mul_const (hP : Poly n P) (a : M) :
    Poly n (fun z => P z * a) :=
  hP.map ((LinearMap.mul ℂ M).flip a)
lemma pow (hP : Poly n P) (k : ℕ) :
    Poly (n * k) (fun z => P z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hP
end
section
variable [AddCommGroup M] [Module ℂ M] {P : ℂ → M}
lemma comp {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly m p) :
    Poly (n * m) (fun z => P (p z)) := by
  obtain ⟨f, hf⟩ := hP
  simp only [hf]
  refine sum _ fun i hi => ((hp.pow i).smul_const (f i)).mono ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [Nat.mul_comm n]
  gcongr
lemma comp_linear {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly 1 p) :
    Poly n (fun z => P (p z)) := by
  simpa using hP.comp hp
lemma split (hP : Poly (n + 1) P) :
    ∃ Q, Poly n Q ∧ ∀ z : ℂ, z • Q z = P z - P 0 := by
  obtain ⟨f, hf⟩ := hP
  let Q (z : ℂ) := ∑ i ∈ Finset.range (n + 1), z ^ i • f (i + 1)
  have hd (z) : P z = z • Q z + f 0 := by
    rw [hf, Finset.sum_range_succ']
    simp [Q, pow_succ', Finset.smul_sum, mul_smul]
  exact ⟨Q, ⟨_, fun _ => rfl⟩, by simp [hd]⟩
lemma divide (hP : Poly n P) (a : ℂ) :
    ∃ Q, Poly (n - 1) Q ∧ ∀ z, (z - a) • Q z = P z - P a := by
  obtain ⟨Q, hQ, h⟩ := ((hP.comp_linear (Poly.id.add (const a))).mono
    (show n ≤ n - 1 + 1 by omega)).split
  exact ⟨_, hQ.comp_linear (Poly.id.sub (const a)), fun z => by simpa using h (z - a)⟩
end
open Polynomial
section
variable [Ring M] [Algebra ℂ M]
lemma eval_alg (p : M[X]) (hp : p.natDegree ≤ n) :
    Poly n (fun z => p.eval (algebraMap ℂ M z)) := by
  refine ⟨p.coeff, fun z => ?_⟩
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.commutes, map_pow]
lemma iff_eval_alg {P : ℂ → M} :
    Poly n P ↔ ∃ p : M[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval (algebraMap ℂ M z) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f i),
      natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
    · exact fun i hi =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · intro z
      rw [hf, eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial, Algebra.smul_def, Algebra.commutes, map_pow]
  · rintro ⟨p, hp, h⟩
    exact (eval_alg p hp).congr (fun z => (h z).symm)
end
lemma eval (p : ℂ[X]) (hp : p.natDegree ≤ n) : Poly n (fun z => p.eval z) :=
  eval_alg p hp
lemma iff_eval {P : ℂ → ℂ} :
    Poly n P ↔ ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval z :=
  iff_eval_alg
section
variable [AddCommGroup M] [Module ℂ M]
variable [AddCommGroup N] [Module ℂ N]
variable {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
lemma map_iff (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (P : ℂ → M) :
    Poly n (fun z => f (P z)) ↔ Poly n P := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨fun h => (h.map g).congr (fun z => DFunLike.congr_fun hg (P z)), fun h => h.map f⟩
lemma pi_iff {P : ℂ → ∀ i, F i} :
    Poly n P ↔ ∀ i, Poly n (fun z => P z i) := by
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  choose f hf using h
  refine ⟨fun k i => f i k, fun z => funext fun i => ?_⟩
  simpa using hf i z
lemma separating_iff (f : ∀ i, M →ₗ[ℂ] F i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) {P : ℂ → M} :
    Poly n P ↔ ∀ i, Poly n (fun z => f i (P z)) := by
  rw [← map_iff (LinearMap.pi f) (fun x y h => hf x y (congrFun h)), pi_iff]
  rfl
lemma basis_iff (b : Module.Basis ι ℂ M) {P : ℂ → M} :
    Poly n P ↔ ∀ i, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z, b.repr (P z) i = p.eval z := by
  rw [separating_iff b.coord (fun _ _ h => b.repr.injective (Finsupp.ext h))]
  exact forall_congr' fun _ => iff_eval
lemma matrix_iff {κ : Type*} {P : ℂ → Matrix ι κ M} :
    Poly n P ↔ ∀ i j, Poly n (fun z => P z i j) := by
  refine (separating_iff
    (fun a : ι × κ => Matrix.entryLinearMap ℂ M a.1 a.2)
    (fun _ _ h => Matrix.ext fun i j => h (i,j))).trans ?_
  exact Prod.forall
lemma entry {κ : Type*} {P : ℂ → Matrix ι κ M}
    (hp : Poly n P) (i j) : Poly n (fun z => P z i j) :=
  matrix_iff.mp hp i j
end
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P : ℂ → M}
lemma mapCLM [NormedAddCommGroup N] [NormedSpace ℂ N] (hP : Poly n P)
    (f : M →L[ℂ] N) : Poly n (fun z => f (P z)) :=
  hP.map f.toLinearMap
lemma analyticAt (hP : Poly n P) (z : ℂ) : AnalyticAt ℂ P z := by
  obtain ⟨f, hf⟩ := hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)
lemma analyticOnNhd (hP : Poly n P) (s : Set ℂ) :
    AnalyticOnNhd ℂ P s :=
  fun z _ => hP.analyticAt z
lemma differentiable (hP : Poly n P) : Differentiable ℂ P :=
  fun z => (hP.analyticAt z).differentiableAt
lemma continuous (hP : Poly n P) : Continuous P :=
  hP.differentiable.continuous
protected lemma deriv (hP : Poly n P) : Poly (n - 1) (deriv P) := by
  obtain ⟨f, hf⟩ := hP
  have h (z) : deriv P z =
      ∑ i ∈ Finset.range (n + 1), (↑i * z ^ (i - 1)) • f i := by
    rw [funext hf]
    exact (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).smul_const (f i))).deriv
  rw [funext h]
  refine sum _ fun i hi => ?_
  exact (((pow_id _).mono (Nat.sub_le_sub_right
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)).const_mul _).smul_const _
protected lemma iteratedDeriv (hP : Poly n P) (m : ℕ) :
    Poly (n - m) (iteratedDeriv m P) := by
  induction m with
  | zero => simpa
  | succ m ih => simpa only [iteratedDeriv_succ, Nat.sub_sub] using ih.deriv
lemma iteratedDeriv_eq_zero (hP : Poly n P) (hm : n < m) :
    iteratedDeriv m P = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h := hP.iteratedDeriv m
    rw [Nat.sub_eq_zero_of_le (by omega), zero_iff] at h
    obtain ⟨x, hx⟩ := h
    rw [iteratedDeriv_succ, hx]
    ext z; simp
open Metric
lemma of_growth_exterior [CompleteSpace M] (hP : Differentiable ℂ P)
    {R C : ℝ} (h : ∀ z, R ≤ ‖z‖ → ‖P z‖ ≤ C * ‖z‖ ^ n) :
    Poly n P := by
  induction n generalizing P R C with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hP.continuous.norm.continuousOn
    have hb (z) : ‖P z‖ ≤ max C B := by
      rcases le_total R ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using h z hz)
      · exact le_max_of_le_right (hB ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
    rw [zero_iff]
    exact hP.exists_eq_const_of_bounded
      ((isBounded_closedBall (x := (0 : M))).subset
        (range_subset_iff.mpr fun z => mem_closedBall_zero_iff.mpr (hb z)))
  | succ n ih =>
    let Q := dslope P 0
    have hQ : Differentiable ℂ Q :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
    have he (z) : z • Q z = P z - P 0 := by simpa using sub_smul_dslope P 0 z
    have hp : Poly n Q := by
      refine ih hQ (R := max R 1) (C := C + ‖P 0‖) ?_
      intro z hz
      obtain ⟨hz, hz'⟩ := max_le_iff.mp hz
      apply le_of_mul_le_mul_left _ (one_pos.trans_le hz')
      rw [← norm_smul, he, mul_left_comm, ← pow_succ', add_mul]
      exact (norm_sub_le ..).trans (add_le_add (h z hz)
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')))
    rw [Nat.add_comm]
    exact ((Poly.id.smul hp).add (const (P 0))).congr fun z => by rw [he, sub_add_cancel]
lemma of_growth [CompleteSpace M] (hP : Differentiable ℂ P)
    {C : ℝ} (h : ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    Poly n P :=
  let hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  of_growth_exterior hP (R := 1) (C := C * 2 ^ n) fun z hz =>
    (h z).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith)
lemma growth (hP : Poly n P) :
    ∃ C : ℝ, ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖f i‖, fun z => ?_⟩
  rw [hf, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, norm_pow, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
end
section
variable [AddCommGroup M] [Module ℂ M]
lemma iff_fin {P : ℂ → M} :
    Poly n P ↔ ∃ f : Fin (n + 1) → M, ∀ z, P z = ∑ i, z ^ i.val • f i := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun z => (hf z).trans
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i • f i) (n + 1)).symm⟩
  · rintro ⟨f, hf⟩
    rw [funext hf]
    exact sum _ fun i _ => monomial (Nat.lt_succ_iff.mp i.isLt) (f i)
private def synth (n : ℕ) (g : ι → ℂ) : (Fin (n + 1) → M) →ₗ[ℂ] (ι → M) where
  toFun f i := ∑ j, (g i) ^ j.val • f j
  map_add' f f' := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
variable (M) in
def space (n : ℕ) (g : ι → ℂ) : Submodule ℂ (ι → M) :=
  (synth n g).range
instance [FiniteDimensional ℂ M] (n : ℕ) (g : ι → ℂ) :
    FiniteDimensional ℂ (space M n g) := by
  unfold space; infer_instance
lemma mem_space {g : ι → ℂ} {q : ι → M} :
    q ∈ space M n g ↔ ∃ P, Poly n P ∧ ∀ i, P (g i) = q i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun z => ∑ j, z ^ j.val • f j, iff_fin.mpr ⟨f, fun _ => rfl⟩, fun _ => rfl⟩
  · rintro ⟨P, hp, h⟩
    obtain ⟨f, hf⟩ := iff_fin.mp hp
    exact ⟨f, funext fun i => (hf (g i)).symm.trans (h i)⟩
end
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma closed_space (n : ℕ) (g : ι → ℂ) :
    IsClosed (space M n g : Set (ι → M)) :=
  (space M n g).closed_of_finiteDimensional
lemma continuous_eval_space [TopologicalSpace ι] (n : ℕ) {g : ι → ℂ} (hg : Continuous g) :
    Continuous (fun p : space M n g × ι => p.1.val p.2) := by
  let L : (Fin (n + 1) → M) →ₗ[ℂ] space M n g := (synth n g).rangeRestrict
  obtain ⟨F, hF⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have he (q : space M n g) (i) :
      q.val i = ∑ j, g i ^ j.val • F q j :=
    congrArg (fun p : space M n g => p.val i) (DFunLike.congr_fun hF q).symm
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _ =>
    ((hg.comp continuous_snd).pow _).smul
      ((continuous_apply j).comp (F.continuous_of_finiteDimensional.comp continuous_fst)))
end
end Poly
lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p : Seminorm ℂ M)
    (s : Finset ι) (f : ι → M) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma continuous_seminorm (p : Seminorm ℂ M) : Continuous p := by
  let b := Module.finBasis ℂ M
  let g x := ∑ i, ‖b.coord i x‖ * p (b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he : g 0 = 0 := by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ _ := (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))
lemma lower_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ p x := by
  let := FiniteDimensional.proper ℂ M
  have hpos (x : M) (hx : x ∈ Metric.sphere 0 1) : 0 < p x :=
    (apply_nonneg p x).lt_of_ne' (fun h => by simp [hp x h] at hx)
  obtain ⟨c, hc, h⟩ := (isCompact_sphere _ _).exists_forall_le'
    (continuous_seminorm p).continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have h' := h ((‖x‖ : ℂ)⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx'.le] at h'
  exact (le_inv_mul_iff₀' hx').mp h'
lemma compact_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (B : ℝ) :
    IsCompact {x | p x ≤ B} := by
  let := FiniteDimensional.proper ℂ M
  obtain ⟨c, hc, h⟩ := lower_seminorm hp
  exact (isCompact_closedBall 0 (B / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun x hx =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).trans hx))
end
namespace Extends
variable {A : Finset ℂ} {K K' : Set (U A)} {B B' : ℝ}
section
variable [AddCommGroup M] [Module ℂ M]
lemma mono {p : U A → Seminorm ℂ M} (h : Extends K p n B)
    (hK : K' ⊆ K) (hn : n ≤ m) (hB : B ≤ B') :
    Extends K' p m B' where
  sep hy := h.sep (hK hy)
  poly hy x :=
    let ⟨P, hp, he, hz⟩ := h.poly (hK hy) x
    ⟨P, hp.mono hn, he, fun z hz' =>
      (hz z (hK hz')).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _))⟩
lemma of_direct_bound {p : U A → Seminorm ℂ M}
    (hsep : ∀ y ∈ K, ∀ x, p y x = 0 → x = 0)
    (h : ∀ y ∈ K, ∀ z ∈ K, ∀ x, p z x ≤ B * p y x) :
    Extends K p n B where
  sep := hsep _
  poly hy x := ⟨_, Poly.const x, rfl, fun z hz => h _ hy z hz x⟩
lemma const {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (hB : 1 ≤ B) :
    Extends K (fun _ => p) n B :=
  of_direct_bound (fun _ _ => hp) fun _ _ _ _ x =>
    le_mul_of_one_le_left (apply_nonneg p x) hB
end
variable [NormedAddCommGroup M] [NormedSpace ℂ M]
lemma norm (hB : 1 ≤ B) :
    Extends K (fun _ => normSeminorm ℂ M) n B :=
  const (fun x (hx : ‖x‖ = 0) => norm_eq_zero.mp hx) hB
lemma uniform [FiniteDimensional ℂ M] {p : U A → Seminorm ℂ M}
    (h : Extends K p n B) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ y ∈ K, ∀ x, ‖x‖ ≤ D * p y x := by
  let := isCompact_iff_compactSpace.mp hK
  let g : K → ℂ := fun y => y.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  let S := Poly.space M n g
  let T := {q : K → M | ∀ y, p y.val (q y) ≤ B}
  have hT : IsCompact T :=
    isCompact_pi_infinite fun y => compact_seminorm (h.sep y.prop) B
  have hST : IsCompact ((Subtype.val : S → K → M) ⁻¹' T) :=
    (Poly.closed_space _ _).isClosedEmbedding_subtypeVal.isCompact_preimage hT
  obtain ⟨D, hD⟩ := (hST.prod isCompact_univ).bddAbove_image
    (Poly.continuous_eval_space n hg).norm.continuousOn
  have hu (y) (hy : y ∈ K) (x : M) (hx : p y x = 1) : ‖x‖ ≤ D := by
    obtain ⟨P, hp, he, hP⟩ := h.poly hy x
    let q : S := ⟨_, Poly.mem_space.mpr ⟨P, hp, fun _ => rfl⟩⟩
    have hq : q.val ∈ T := fun z => (hP z z.prop).trans_eq (by rw [hx, mul_one])
    exact hD ⟨(q, ⟨y, hy⟩), ⟨hq, trivial⟩, congrArg (‖·‖) he⟩
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy x => ?_⟩
  rcases (apply_nonneg (p y) x).eq_or_lt with hx | hx
  · simp [h.sep hy x hx.symm]
  have h' := hu y hy ((p y x : ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne'])
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg hx.le] at h'
  exact (inv_mul_le_iff₀' hx).mp (h'.trans (le_max_left ..))
end Extends
def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d : ι → ℝ) (q : ι → M) : Prop :=
  ∃ P, Poly n P ∧ ∀ i, p i (q i - P (g i)) ≤ d i
namespace PolyApprox
section
variable [AddCommGroup M] [Module ℂ M]
variable {g : ι → ℂ} {p : ι → Seminorm ℂ M}
variable {d d' : ι → ℝ} {q q' : ι → M}
lemma mono (h : PolyApprox n g p d q) (hn : n ≤ m) (hd : d ≤ d') :
    PolyApprox m g p d' q :=
  let ⟨P, hp, hq⟩ := h
  ⟨P, hp.mono hn, fun i => (hq i).trans (hd i)⟩
lemma zero : PolyApprox n g p (fun _ => 0) (fun _ => 0) :=
  ⟨_, Poly.zero, fun _ => by simp⟩
lemma neg (h : PolyApprox n g p d q) :
    PolyApprox n g p d (fun i => -q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.neg, fun i => ?_⟩
  dsimp only
  rw [← neg_sub', map_neg_eq_map]
  exact hq i
lemma add (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i + q' i) := by
  obtain ⟨P, hp, hq⟩ := h
  obtain ⟨P', hp', hq'⟩ := h'
  refine ⟨_, hp.add hp', fun i => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (map_add_le_add ..).trans (add_le_add (hq i) (hq' i))
lemma sub (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i - q' i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma smul (c : ℂ) (h : PolyApprox n g p d q) :
    PolyApprox n g p (fun i => ‖c‖ * d i) (fun i => c • q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.const_smul c, fun i => ?_⟩
  dsimp only
  rw [← smul_sub, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
lemma sum {κ : Type*} (s : Finset κ) {d : κ → ι → ℝ} {q : κ → ι → M}
    (h : ∀ k ∈ s, PolyApprox n g p (d k) (q k)) :
    PolyApprox n g p (fun i => ∑ k ∈ s, d k i) (fun i => ∑ k ∈ s, q k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
lemma convex [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (n) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d) :
    Convex ℝ {q | PolyApprox n g p d q} := by
  intro q hq q' hq' a b ha hb hab
  have h := (smul (a : ℂ) (show PolyApprox n g p d q from hq)).add (smul (b : ℂ) hq')
  have he (r : ℝ) (x : M) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  simp only [Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb, he,
    ← add_mul, hab, one_mul] at h
  exact h
end
open scoped Pointwise in
lemma isClosed [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (n) (g : ι → ℂ) {p : ι → Seminorm ℂ M}
    (hp : ∀ i x, p i x = 0 → x = 0) (d) :
    IsClosed {q | PolyApprox n g p d q} := by
  let T := {q : ι → M | ∀ i, p i (q i) ≤ d i}
  have hT : IsCompact T := isCompact_pi_infinite fun i => compact_seminorm (hp i) _
  have he : {q | PolyApprox n g p d q} = T + (Poly.space M n g : Set (ι → M)) := by
    ext q
    constructor
    · rintro ⟨P, hP, h⟩
      let f (i) := P (g i)
      exact ⟨q - f, h, f, Poly.mem_space.mpr ⟨P, hP, fun _ => rfl⟩, sub_add_cancel ..⟩
    · rintro ⟨e, he, f, hf, rfl⟩
      obtain ⟨P, hP, h⟩ := Poly.mem_space.mp hf
      exact ⟨P, hP, fun i => by simpa [h] using he i⟩
  rw [he]
  exact (Poly.closed_space n g).add_left_of_isCompact hT
end PolyApprox
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.InHull ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}
section
variable [AddCommGroup E] [Module ℂ E]
inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x
namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}
theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1
theorem nonneg (h : InHull S s x) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | atom => exact norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le
theorem widen (h : InHull S s x) (hS : S ⊆ S') : InHull S' s x := by
  induction h with
  | zero => exact zero
  | atom hx a => exact atom (hS hx) a
  | add _ _ ih jh => exact ih.add jh
  | mono _ le ih => exact ih.mono le
theorem smul (h : InHull S s x) (a : ℂ) : InHull S (‖a‖ * s) (a • x) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact zero
  | atom hx b => rw [← norm_mul, smul_smul]; exact atom hx _
  | add _ _ ih jh => rw [mul_add, smul_add]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg _))
theorem neg (h : InHull S s x) : InHull S s (-x) := by simpa using h.smul (-1)
theorem smul_real [SMul ℝ E] [IsScalarTower ℝ ℂ E]
    (h : InHull S s x) (ht : 0 ≤ t) : InHull S (t * s) (t • x) := by
  rw [← IsScalarTower.algebraMap_smul ℂ t x]
  have := h.smul (t : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at this
  exact this
theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (s : ℝ) :
    Convex ℝ {x | InHull S s x} := by
  intro x hx y hy a b ha hb hab
  have := (smul_real hx ha).add (smul_real hy hb)
  rw [← add_mul, hab, one_mul] at this
  exact this
theorem sum {ι : Type*} {w : Finset ι} {r : ι → ℝ} {f : ι → E}
    (h : ∀ i ∈ w, InHull S (r i) (f i)) :
    InHull S (∑ i ∈ w, r i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem mem_span (h : InHull S s x) : x ∈ Submodule.span ℂ S := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | atom hx a => exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mono _ _ ih => exact ih
variable [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {T : Set F} {U : Set G}
theorem map_mul (h : InHull S s x) (f : E →ₗ[ℂ] F) (ht : 0 ≤ t)
    (hf : ∀ z ∈ S, InHull T t (f z)) :
    InHull T (s * t) (f x) := by
  induction h with
  | zero => rw [zero_mul, map_zero]; exact zero
  | atom hx a => rw [map_smul]; exact (hf _ hx).smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le ht)
theorem map (h : InHull S s x) (f : E →ₗ[ℂ] F)
    (hf : ∀ z ∈ S, f z ∈ T) : InHull T s (f x) := by
  simpa only [mul_one] using h.map_mul f zero_le_one (fun z hz => of_mem (hf z hz))
theorem map₂ {y : F} (h : InHull S s x) (k : InHull T t y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) : InHull U (s * t) (f x y) :=
  h.map_mul (f.flip y) k.nonneg (fun z hz => k.map (f z) (hf z hz))
theorem coefficients {ι : Type*} [Fintype ι] (h : InHull S s x)
    (v : ι → E) (hv : S ⊆ Set.range v) :
    ∃ c : ι → ℂ, ∑ i, ‖c i‖ ≤ s ∧ ∑ i, c i • v i = x := by
  classical
  induction h with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | atom hx a =>
    obtain ⟨i, rfl⟩ := hv hx
    exact ⟨fun j => if j = i then a else 0, by simp [apply_ite], by simp [ite_smul]⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨d, hd, hf⟩ := jh
    refine ⟨fun i => c i + d i, ?_, by simp only [add_smul, Finset.sum_add_distrib, he, hf]⟩
    exact (Finset.sum_le_sum fun i _ => norm_add_le (c i) (d i)).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hc hd)
  | mono _ le ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc.trans le, he⟩
end InHull
end
theorem InHull.norm_le [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {s t : ℝ} {x : E} (h : InHull S s x) (ht : 0 ≤ t)
    (hS : ∀ z ∈ S, ‖z‖ ≤ t) : ‖x‖ ≤ s * t := by
  induction h with
  | zero => simp
  | atom hx a =>
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hS _ hx) (norm_nonneg _)
  | add _ _ ih jh =>
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ih jh)
  | mono _ le ih => exact ih.trans (mul_le_mul_of_nonneg_right le ht)
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HullApprox ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)
namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}
theorem norm_le (hx : HullApprox S h p x) : ‖x‖ ≤ exp h := hx.1
theorem mono (hx : HullApprox S h p x) {g q : ℝ} (hg : h ≤ g) (hq : q ≤ p) :
    HullApprox S g q x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  have hg' := Real.exp_le_exp.mpr hg
  exact ⟨hn.trans hg', y, hy.mono hg', hb.trans hg',
    he.trans (Real.exp_le_exp.mpr (sub_le_sub hg hq))⟩
theorem weaken (hx : HullApprox S h p x) {g : ℝ} (hg : h ≤ g) : HullApprox S g p x :=
  hx.mono hg le_rfl
theorem widen (hx : HullApprox S h p x) {T : Set E} (hst : S ⊆ T) :
    HullApprox T h p x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨hn, y, hy.widen hst, hb, he⟩
theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩
theorem zero : HullApprox S h p 0 :=
  of_hull (.mono .zero (Real.exp_pos _).le) (by rw [norm_zero]; exact (Real.exp_pos _).le)
theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb
theorem sum_smul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {f : ι → E} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HullApprox S (g i) p (f i))
    (hc : ∑ i ∈ s, ‖c i‖ * exp (g i) ≤ exp h) :
    HullApprox S h p (∑ i ∈ s, c i • f i) := by
  choose! y hy hyb hye using fun i hi => (hf i hi).2
  have bd (z : ι → E) (b : ι → ℝ) (hz : ∀ i ∈ s, ‖z i‖ ≤ b i) :
      ‖∑ i ∈ s, c i • z i‖ ≤ ∑ i ∈ s, ‖c i‖ * b i := by
    exact norm_sum_le_of_le s fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  refine ⟨(bd _ _ fun i hi => (hf i hi).1).trans hc, ∑ i ∈ s, c i • y i,
    (InHull.sum fun i hi => (hy i hi).smul _).mono hc, (bd _ _ hyb).trans hc, ?_⟩
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (bd _ _ hye).trans ?_
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
theorem smul (hx : HullApprox S h p x) {a : ℂ} {g : ℝ} (ha : ‖a‖ ≤ exp g) :
    HullApprox S (g + h) p (a • x) := by
  have hd : ∑ _ : Unit, ‖a‖ * exp h ≤ exp (g + h) := by
    rw [Real.exp_add]
    simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos h).le
  simpa using sum_smul (fun (_ : Unit) _ => hx) hd
theorem sum {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, HullApprox S h p (f i)) :
    HullApprox S (h + log s.card) p (∑ i ∈ s, f i) := by
  have hd : ∑ _ ∈ s, ‖(1 : ℂ)‖ * exp h ≤ exp (h + log s.card) := by
    rw [Real.exp_add, mul_comm (exp h)]
    simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_pos h).le
  simpa using sum_smul hf hd
theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (h p : ℝ) :
    Convex ℝ {x | HullApprox S h p x} := by
  intro x hx y hy a b ha hb hab
  have hz : ∀ i ∈ Finset.univ, HullApprox S h p (cond i x y) := by
    rintro (_|_) <;> intro <;> assumption
  have hd : ∑ i, ‖cond i (a : ℂ) (b : ℂ)‖ * exp h ≤ exp h := by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← add_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul]
  have := sum_smul hz hd
  rw [Fintype.sum_bool] at this
  rw [← IsScalarTower.algebraMap_smul ℂ a x, ← IsScalarTower.algebraMap_smul ℂ b y]
  exact this
variable [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G]
  [NormedSpace ℂ G] {T : Set F} {U : Set G}
theorem map (hx : HullApprox S h p x) (f : E →ₗ[ℂ] F)
    (hle : ∀ z, ‖f z‖ ≤ ‖z‖) (hf : ∀ z ∈ S, f z ∈ T) :
    HullApprox T h p (f x) := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨(hle _).trans hn, _, hy.map f hf, (hle _).trans hb,
    by rw [← map_sub]; exact (hle _).trans he⟩
theorem map₂ (hx : HullApprox S h p x) {g : ℝ} {y : F}
    (hy : HullApprox T g p y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hle : ∀ z w, ‖f z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) :
    HullApprox U (h + g + 1) p (f x y) := by
  obtain ⟨hn, a, ha, ha', he⟩ := hx
  obtain ⟨hm, b, hb, hb', hd⟩ := hy
  have hle' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := h + g) zero_le_one)
  have bound {z w r t} (hz : ‖z‖ ≤ exp r) (hw : ‖w‖ ≤ exp t) :
      ‖f z w‖ ≤ exp (r + t) := by
    rw [Real.exp_add]
    exact (hle ..).trans (mul_le_mul hz hw (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨(bound hn hm).trans hle', _, (ha.map₂ hb f hf).mono
    (by rw [← Real.exp_add]; exact hle'), (bound ha' hb').trans hle', ?_⟩
  rw [← sub_add_sub_cancel (f x y) (f x b), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_add_le ..).trans ((add_le_add (bound hn hd) (bound he hb')).trans ?_)
  rw [← add_sub_assoc, sub_add_eq_add_sub, add_sub_right_comm _ 1, Real.exp_add _ 1]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp 1) (Real.exp_pos (h + g - p)).le
end HullApprox
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HullInverse ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp)
open scoped Pointwise
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {S : Set A} {x : A} {δ p : ℝ}
theorem HullApprox.inverse_one_sub [CompleteSpace A] (hx : HullApprox S (-δ) p x)
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit (1 - x) ∧ HullApprox (S ^ N) 4 p (Ring.inverse (1 - x)) := by
  have he : exp (-δ) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num)
      ((show (2 : ℝ) ≤ δ + 1 by linarith).trans (Real.add_one_le_exp _))
  obtain ⟨hx, y, hy, hn, hxy⟩ := hx
  have hu : IsUnit (1 - x) :=
    isUnit_one_sub_of_norm_lt_one ((hx.trans he).trans_lt (by norm_num))
  let a := Ring.inverse (1 - x)
  have ha : a = 1 + x * a := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul]
    exact Ring.mul_inverse_cancel _ hu
  have hna : ‖a‖ ≤ 2 := by
    have hh : ‖a‖ ≤ 1 + 1/2 * ‖a‖ :=
      (congrArg norm ha).le.trans ((norm_add_le ..).trans (add_le_add hone
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hx.trans he) (norm_nonneg _)))))
    linarith
  have aux (n : ℕ) :
      ∃ z, InHull (S ^ n) 2 z ∧ ‖z‖ ≤ 2 ∧
        ‖a - z‖ ≤ 2 * exp (-p) + 2 * exp (n * -δ) := by
    induction n with
    | zero =>
      refine ⟨0, .mono .zero (by norm_num), by simp, ?_⟩
      simpa using hna.trans (le_add_of_nonneg_left (show 0 ≤ 2 * exp (-p) by positivity))
    | succ n ih =>
      obtain ⟨z, hz, hb, herr⟩ := ih
      have hyz : InHull (S ^ (n + 1)) (exp (-δ) * 2) (y * z) := by
        rw [pow_succ']
        exact hy.map₂ hz (LinearMap.mul ℂ A) (fun _ h _ k => Set.mul_mem_mul h k)
      have m1 : 1 + exp (-δ) * 2 ≤ 2 := by linarith only [he]
      refine ⟨1 + y * z,
        ((InHull.of_mem (Set.one_mem_pow hS)).add hyz).mono m1,
        (norm_add_le ..).trans ((add_le_add hone ((norm_mul_le ..).trans
          (mul_le_mul hn hb (norm_nonneg _) (Real.exp_pos _).le))).trans m1), ?_⟩
      rw [ha, add_sub_add_left_eq_sub, ← sub_add_sub_cancel (x * a) (y * a),
        ← sub_mul, ← mul_sub]
      have herr1 : ‖(x - y) * a‖ ≤ exp (-δ - p) * 2 :=
        (norm_mul_le ..).trans (mul_le_mul hxy hna (norm_nonneg _) (Real.exp_pos _).le)
      refine (norm_add_le ..).trans ((add_le_add herr1 ((norm_mul_le ..).trans
        (mul_le_mul hn herr (norm_nonneg _) (Real.exp_pos _).le))).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-p)).le]
  obtain ⟨z, hz, hb, hez⟩ := aux N
  have big : 2 ≤ exp 4 := by linarith only [Real.add_one_le_exp 4]
  refine ⟨hu, hna.trans big, z, hz.mono big, hb.trans big, hez.trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_neg]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) (Real.exp_pos (-p)).le,
    Real.exp_le_exp.mpr (neg_le_neg hN), Real.exp_pos (-p)]
theorem HullApprox.inverse_of_scaled [CompleteSpace A] {c : ℂ} (hc : c ≠ 0)
    {g : ℝ} (hb : ‖c‖ ≤ exp g) (hx : HullApprox S (-δ) p (1 - c • x))
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit x ∧ HullApprox (S ^ N) (g + 4) p (Ring.inverse x) := by
  have hh := hx.inverse_one_sub hδ hone hS hN
  rw [sub_sub_cancel] at hh
  have hu : IsUnit x := by
    have hc' := isUnit_iff_ne_zero.mpr hc
    rw [← inv_smul_smul₀ hc x, Algebra.smul_def]
    exact (hc'.inv.map _).mul hh.1
  have he : Ring.inverse x = c • Ring.inverse (c • x) := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, mul_smul_comm, ← smul_mul_assoc,
      Ring.mul_inverse_cancel _ hh.1]
  exact ⟨hu, he.symm ▸ hh.2.smul hb⟩
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Dominance ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise
variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}
structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)
private theorem approx_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} {s : Finset ι} {f : ι → E} {c : ι → ℂ} {z : E} {a b d p : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ exp a)
    (hS : ∀ i ∈ s, f i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (hz : ‖z - ∑ i ∈ s, c i • f i‖ ≤ exp (d - p))
    (hp : 1 ≤ p) (hb : b ≤ d) (hd : b + a ≤ d - 1) :
    HullApprox S d p z := by
  have hnorm : ‖∑ i ∈ s, c i • f i‖ ≤ exp (d - 1) := by
    refine (norm_sum_le_of_le s (fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  refine ⟨?_, _, (InHull.sum fun i hi => InHull.atom (hS i hi) (c i)).mono
    (hc.trans (Real.exp_le_exp.mpr hb)), hnorm.trans (Real.exp_le_exp.mpr (by linarith)), hz⟩
  have diff := hz.trans (Real.exp_le_exp.mpr (sub_le_sub_left hp d))
  rw [← sub_add_cancel z (∑ i ∈ s, c i • f i)]
  refine (norm_add_le ..).trans ((add_le_add diff hnorm).trans ?_)
  calc
    _ ≤ exp (d - 1) * exp 1 := by
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp 1) (Real.exp_pos (d - 1)).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]
variable {P}
theorem Matches.approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S) :
    HullApprox S (4 * overhead R * h) (X * h / 4) z := by
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  apply approx_of_sum hz.bound hS (P.mass x y)
  · exact hz.error.trans (Real.exp_le_exp.mpr (by linarith))
  all_goals linarith
theorem Matches.approx_off
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    HullApprox S (-(h / 2 : ℝ)) (X * h / 4)
      (F (direct x y) - (P.w x y (direct x y))⁻¹ • z) := by
  classical
  let d := direct x y
  let w := P.w x y
  let c := (w d)⁻¹
  let s := w.support.erase d
  have hwd : exp (-overhead R * h) ≤ ‖w d‖ := P.direct_lower hx hy hxy
  have hp := (Real.exp_pos _).trans_le hwd
  have hne : w d ≠ 0 := norm_pos_iff.mp hp
  have hc : ‖c‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  refine approx_of_sum (s := s) (c := fun p => -(c * w p)) (b := -(h : ℝ))
    (fun p hp => hz.bound p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS p (Finset.mem_of_mem_erase hp)) ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [norm_neg, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (P.off_direct hx hy hxy s (Finset.notMem_erase _ _)) (norm_nonneg _)).trans ?_
    apply le_of_eq
    rw [mul_comm, mul_assoc, ← norm_mul]
    change _ * ‖w d * (w d)⁻¹‖ = _
    rw [mul_inv_cancel₀ hne, norm_one, mul_one]
  · have hd : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
    have e :
        c • (∑ p ∈ w.support, w p • F p) =
          F d + c • (∑ p ∈ s, w p • F p) := by
      rw [← Finset.add_sum_erase _ _ hd, smul_add, smul_smul]
      dsimp only [c]
      rw [inv_mul_cancel₀ hne, one_smul]
    change ‖F d - c • z - _‖ ≤ _
    simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_neg_eq_add, sub_add_eq_add_sub, ← e, ← smul_sub]
    refine (norm_smul_le ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul hc hz.error (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
theorem Matches.approx_inv
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R)
    (hone : ‖(1 : E)‖ ≤ 1) (hd : F (direct x y) = 1) :
    IsUnit z ∧ HullApprox (S ^ ⌈X⌉₊) (4 * overhead R * h) (X * h / 4)
      (Ring.inverse z) := by
  have hwd := P.direct_lower hx hy hxy
  have hne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hwd)
  have h1 : 1 ∈ S := hd ▸ hS _ (Finsupp.mem_support_iff.mpr hne)
  have hc : ‖(P.w x y (direct x y))⁻¹‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : X * h / 4 ≤ ⌈X⌉₊ * (h / 2 : ℝ) := by
    have hx : 0 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (Nat.cast_nonneg' (α := ℝ) h)
    linarith [mul_nonneg hx (Nat.cast_nonneg' (α := ℝ) h)]
  have off := hz.approx_off hR hX hh hS hx hy hxy
  rw [hd] at off
  obtain ⟨hu, hm⟩ := off.inverse_of_scaled (inv_ne_zero hne) hc (by linarith) hone h1 hn
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  exact ⟨hu, hm.weaken (by linarith)⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Localization ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open scoped Pointwise
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z w : U A} {R X Y : ℝ} {t m h : ℕ}
namespace System
variable (s : System A ι)
def atoms (R : ℝ) (n : ℕ) (x y : U A) : Set (Matrix ι ι ℂ) :=
  {g | ∃ p : πpath x y, Short R n p ∧ g = s.T p}
lemma mul_atoms {i j k : ℕ} (hk : i + j ≤ k) :
    ∀ a ∈ s.atoms R j y z, ∀ b ∈ s.atoms R i x y, a * b ∈ s.atoms R k x z := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  exact ⟨_, (hp.trans hq).mono_length hk, (s.trans ..).symm⟩
lemma atoms_pow (hx : InCore R x) (i k : ℕ) :
    s.atoms R i x x ^ k ⊆ s.atoms R (k*i) x x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact fun a ha => ⟨_, .refl hx, (show a = 1 from ha).trans (s.refl _).symm⟩
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul]
    exact Set.mul_subset_iff.mpr fun a ha b hb => s.mul_atoms le_rfl a ha b (ih hb)
lemma backward_test (x : U A) (hY : 0 ≤ Y)
    (hs : s.Control (testRadius R Y) (h / (overhead R * Y))) :
    Test R Y h (fun _ => normSeminorm ℂ _) (fun y (p : πpath x y) => s.T p.symm) where
  extn := .norm (Real.one_le_exp (by positivity))
  analytic {y} p := by
    simp only [πpath.symm_of_trans, direct_symm, s.trans]
    exact analyticAt_const.op_mul (s.backward_center y)
  growth hp := (hs.short hp.symm).trans <| Real.exp_le_exp.mpr (by
    rw [← mul_div_assoc]; exact le_add_of_nonneg_left (by positivity))
structure BackwardGauge (R X : ℝ) (t m : ℕ) (x : U A) where
  P : ℂ → Matrix ι ι ℂ
  d : ℕ
  poly : Poly d P
  degree : (t : ℝ) * d ≤ m / X
  L : ℕ
  J : ℕ
  length : L + J ≤ ⌈X^20⌉₊
  raw {y w : U A} {p : πpath y w} :
    Short R (t+1) p → ‖s.T p‖ ≤ exp m
  localize {y w : U A} {p : πpath y w} :
    Short R (t+1) p →
      HullApprox (s.atoms R L y x) m (4 * X * m) (P w * s.T p)
  invert {w : U A} :
    Edge R x w → dist x w ≤ 1 / overhead R →
      IsUnit (P w * s.forward x w) ∧
      HullApprox (s.atoms R J x x) m (4 * X * m) (P w * s.forward x w)⁻¹
lemma exists_backwardGauge [KernelClaim]
    (hg : Geometry A R)
    (hx : InCore R x)
    (hl : 1000 * overhead R * (t + 1) ≤ X)
    (hm : X^20 ≤ m)
    (hs : s.Control (exp (X^20)) (2 * (m / X^20))) :
    Nonempty (s.BackwardGauge R X t m x) := by
  obtain ⟨Y,h,r⟩ := Room.exists_room (hg.one_le.trans (overhead_ge hg.one_le)) hl hm
  obtain ⟨K⟩ := KernelClaim.packet hg r.one_le_Y r.hlarge
  have ht := hs.restrict (testRadius_pos R Y) (Real.exp_le_exp.mpr r.testing)
  obtain ⟨P,hp,_,herr⟩ :=
    K.localize hx (s.backward_test x r.Ypos.le (ht.weaken r.slope))
  let L := pathLen (overhead R) Y t
  have bound {y w : U A} {p : πpath y w} (hshort : Short R L p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    ((ht.restrict hg.pos (testRadius_ge hg.one_le r.one_le_Y)).short hshort).trans
      (Real.exp_le_exp.mpr r.charge)
  have lite {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    bound (hshort.mono_length (Nat.le_add_right ..))
  have short {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      Short R L (p.trans q.symm) :=
    hshort.trans (K.short hq).symm
  have atom {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      s.T (p.trans q.symm) ∈ s.atoms R L y x :=
    ⟨_, short hshort q hq, rfl⟩
  have packet {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      K.Matches (fun q : πpath x w => s.T (p.trans q.symm)) (P w * s.T p) := by
    refine ⟨fun q hq => bound (short hshort q hq), ?_⟩
    simp only [s.trans, ← Matrix.smul_mul, ← Matrix.sum_mul, ← Matrix.sub_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul (herr w hshort.target)
      (lite hshort) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith only [hh, mul_le_mul_of_nonneg_right r.one_le_Y hh]
  refine ⟨P, _, hp, r.degree, L, _, r.length, ?_, ?_, ?_⟩
  · exact fun hshort => (lite hshort).trans (Real.exp_le_exp.mpr
      ((div_le_self (by positivity) (by norm_num)).trans r.h_le_m))
  · exact fun hshort => ((packet hshort).approx r.one_le_D r.Ylarge r.hlarge
      (atom hshort)).mono r.cost r.prec
  · intro w hw hd
    have hshort := hw.short.mono_length (Nat.le_add_left _ t)
    obtain ⟨hu, ha⟩ := (packet hshort).approx_inv r.one_le_D r.Ylarge r.hlarge
      (atom hshort) hx hw.target hd opNorm_one_le
      (by rw [Path.Homotopic.Quotient.trans_symm, s.refl])
    rw [s.forward_coe, nonsing_inv_eq_ringInverse]
    exact ⟨hu, (ha.widen (s.atoms_pow hx L _)).mono r.cost r.prec⟩
end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TaylorShift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}
def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x
open Filter Topology
theorem tcoeff_congr {g : ℂ → E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    tcoeff f x n = tcoeff g x n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]
variable [CompleteSpace E]
theorem hasSum_tcoeff_shift (hf : DifferentiableOn ℂ f (ball x r))
    (hy : y ∈ ball x r) (i : ℕ) :
    HasSum (fun j => ((j.choose i : ℂ) * (y - x) ^ (j - i)) • tcoeff f x j)
      (tcoeff f y i) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i f) (ball x r) := by
    intro z hz
    refine AnalyticAt.differentiableAt ?_ |>.differentiableWithinAt
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hf.analyticAt (isOpen_ball.mem_nhds hz)
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (hasSum_nat_add_iff' i).mp ?_
  rw [Finset.sum_eq_zero (by
    intro j hj; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
      zero_mul, zero_smul]), sub_zero]
  refine ((Complex.hasSum_taylorSeries_on_ball hd hy).const_smul (i.factorial : ℂ)⁻¹).congr_fun ?_
  intro j
  simp only [Nat.add_sub_cancel, tcoeff, iteratedDeriv_eq_iterate, smul_smul,
    Function.iterate_add_apply]
  congr 1
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hn]
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  simp only [Nat.cast_mul]
  ring
theorem norm_tcoeff_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    {C : ℝ} (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖tcoeff f x n‖ ≤ C / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  rw [tcoeff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀]
  · rwa [← mul_div_assoc]
  exact_mod_cast n.factorial_pos
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}
structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h
theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this
private theorem shift_error (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • tcoeff f x j‖ ≤
      exp (h - 500*k*n) * 2 := by
  have hy : y ∈ ball x (exp (-k)) := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' (2*n)).mpr
    (hasSum_tcoeff_shift hf.diff.differentiableOn hy i)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [translateMat_apply]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (hneg.trans_lt (by norm_num))
  have hg' : (1 - exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine le_trans (hs.norm_le_of_bounded (hg.mul_left (exp (h - 500*k*n))) ?_)
    (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le)
  intro j
  have hi := i.isLt
  have hw : ‖y - x‖ ^ (j + 2*n - i) ≤ exp (-1000*k) ^ (j+n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [norm_smul, norm_mul, norm_pow]
  refine le_trans (mul_le_mul
    (mul_le_mul (norm_natCast_choose_le ..) hw (by positivity) (Real.exp_pos _).le)
    (hf.tcoeff _) (norm_nonneg _) (by positivity)) ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have hn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  linarith
private theorem shift_step (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) {v : Fin (2*n) → E}
    (hv : ∀ j, ‖tcoeff f x j.val - v j‖ ≤ exp (h - 100*k*(2*n : ℕ)))
    (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • v j‖ ≤
      exp (h - 100*k*n) := by
  have hmat := translateMat_small n (2*n) le_rfl
    (hd.trans (Real.exp_le_exp.mpr (show -1000*k ≤ 0 by linarith)))
  rw [add_zero, one_mul] at hmat
  let f₀ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • tcoeff f x j
  let f₁ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • v j
  have hh :
      ‖∑ j, f₀ j - ∑ j, f₁ j‖ ≤
        (2*n : ℕ) * (exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ))) := by
    have hj (j) : ‖f₀ j - f₁ j‖ ≤ exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ)) := by
      dsimp only [f₀, f₁]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hmat i j) (hv j) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Finset.sum_sub_distrib]
    simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [← sub_add_sub_cancel (tcoeff f y i) (∑ j, f₀ j)]
  refine (norm_add_le ..).trans ((add_le_add (shift_error hk hf hd i) hh).trans ?_)
  push_cast
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (h - 100*k*n - 1) + exp (h - 100*k*n - 1) := by
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
      · have hn' : (2 * n : ℝ) ≤ exp (2 * n) := by
          linarith only [Real.add_one_le_exp (2 * n)]
        refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
    _ ≤ _ := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sub_add_cancel]
structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}
theorem Trail.acc_of_input (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) {v : Fin (len m t) → E}
    (hv : ∀ j, ‖tcoeff (f 0) (z 0) j.val - v j‖ ≤ exp (h - 100*k*len m t))
    (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • v j‖ ≤
      exp (h - 100*k*m) := by
  induction t generalizing z f with
  | zero =>
    change ‖tcoeff (f 0) (z 0) i -
      ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j‖ ≤ _
    rw [show (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j) = v i by simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul]; exact (Finset.sum_ite_eq Finset.univ i (fun j : Fin m => v j)).trans (if_pos (Finset.mem_univ i))]
    simpa [len] using hv i
  | succ t ih =>
    have hF : Trail k h t (fun j => z (j+1)) (fun j => f (j+1)) :=
      ⟨fun j hj => hf.disk _ (by omega), fun j hj => hf.step _ (by omega),
        fun j hj => hf.germ _ (by omega)⟩
    let w := fun j => ∑ l, translateMat (len m t) (len m (t+1)) (z 1-z 0) j l • v l
    have hw (j) : ‖tcoeff (f 1) (z 1) j.val - w j‖ ≤ exp (h - 100*k*len m t) := by
      rw [← tcoeff_congr (hf.germ 0 (by omega))]
      exact shift_step hk (hf.disk 0 (by omega)) (hf.step 0 (by omega)) hv j
    simp only [tau_succ, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    exact ih hF hw
theorem Trail.acc (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • tcoeff (f 0) (z 0) j‖ ≤
      exp (h - 100*k*m) :=
  hf.acc_of_input hk m (fun _ => by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) _
omit [CompleteSpace E] in
theorem Trail.monomial (hf : Trail k h t z f) (hk : 1 ≤ k)
    (a : ℂ) (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (j : ℕ) :
    Trail k (j * (k+1) + h) t z (fun i w => (w-a)^j • f i w) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, hf.step,
    fun i hi => (hf.germ i hi).mono fun _ he => congrArg (_ • ·) he⟩
  · exact ((differentiable_id.sub_const a).pow j).diffContOnCl.smul (hf.disk i hi).diff
  intro w hw
  have hwa : ‖w - a‖ ≤ exp (k+1) := by
    rw [← sub_add_sub_cancel w (z i) a]
    rw [mem_sphere, dist_eq_norm] at hw
    refine (norm_add_le ..).trans ((add_le_add
      (hw.le.trans (Real.exp_le_exp.mpr (show -k ≤ k by linarith))) (ha i hi)).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [norm_smul, norm_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwa _) ((hf.disk i hi).bound w hw)
    (norm_nonneg _) (by positivity)
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Payload ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator
variable {K X X' Y Y' : Type}
def warped [Semiring K]
    [Fintype Y] [Fintype X]
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    (C : Matrix Y' Y K) (A : Matrix (Y × T) (X × U) K) (D : Matrix X X' K) :
    Matrix (Y' × T) (X' × U) K :=
  (C ⊗ₖ (1 : Matrix T T K)) * A * (D ⊗ₖ (1 : Matrix U U K))
def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)
variable {B : Base}
def intoJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  conv m m (matSeries B.a (fun z => (g (toU B.poles z)).val)) *
    (shiftMatrix m m (B.a : ℂ) ⊗ₖ 1)
def fromJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  (shiftMatrix m m (-(B.a : ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) *
    conv m m (matSeries B.a (fun z => (g (toU B.poles z))⁻¹.val))
abbrev GateMat (S M : ℕ → Type) (K : Type) (m q : ℕ) :=
  Matrix ((Fin m × S q) × M q) ((Fin m × S 0) × M 0) K
abbrev Meters (B : Base) (S : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :=
  ∀ i, B.plane → GL (S i) ℂ
variable {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
def Tape.view (t : Tape ℂ) (m q : ℕ) (H : Meters B S)
    (F : Steps S M (PowerSeries ℂ)) :
    GateMat S M ℂ m q :=
  warped (intoJet m (H q)) (t.gate m q F) (fromJet m (H 0))
open Path.Homotopic.Quotient
structure Stage (B : Base) (X : Type) [Fintype X] [DecidableEq X] where
  mon : B.Loop → GL X ℂ
  chart : {x : B.plane} → πpath B.anchor x → GL X ℂ
structure Stage.Valid [Fintype X] [DecidableEq X] (s : Stage B X) : Prop where
  trans (p : B.Loop) {x : B.plane} (q : πpath B.anchor x) :
    s.chart (p.trans q) = s.chart q * s.mon p
  analytic {x} (p : πpath B.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (s.chart (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
structure Payload (B : Base) (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] where
  stage : ∀ i, Stage B (S i)
  model : Steps S M ℂ
  station : Steps S M (PowerSeries ℂ)
namespace Payload
variable (P : Payload B S M)
def along (i : ℕ) {x : B.plane} (p : πpath B.anchor x) :=
  warped ((P.stage (i+1)).chart p).val (P.model i) ((P.stage i).chart p)⁻¹.val
structure Valid (q : ℕ) : Prop where
  stage (i) : i ≤ q → (P.stage i).Valid
  cusp (i) : i < q → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : B.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p → ∀ j k,
      HasSum (fun n => PowerSeries.coeff n (P.station i j k) * (x:ℂ)^n)
        (P.along i (Path.Homotopic.Quotient.mk p) j k)
abbrev flat : Meters B S := fun i x => ((P.stage i).chart (direct B.anchor x))⁻¹
def flatGate (t : Tape ℂ) (m q : ℕ) : GateMat S M ℂ m q :=
  t.view m q P.flat P.station
end Payload
def BothLE [Fintype X] [DecidableEq X] (r : ℝ) (g : GL X ℂ) : Prop :=
  ‖g.val‖ ≤ r ∧ ‖g⁻¹.val‖ ≤ r
def Moderate [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (d : ℕ) : Prop :=
  (∃ C : ℝ, ∀ x : B.plane, BothLE
    (C * (max 1 ‖(x:ℂ)‖)^d / ‖B.line.d.eval₂ (algebraMap ℚ ℂ) x‖)
    (g x)) ∧
  (∃ v : (x : B.plane) → πpath B.anchor x → GL X ℂ,
    (∀ x p, BothLE 1 (v x p * (g x)⁻¹)) ∧
    ∀ x (p : πpath B.anchor x) (i j),
      AnalyticAt ℂ (fun y => (v _ (p.trans (direct x (toU _ y)))).val i j) (x : ℂ))
def Around [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (R : ℝ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => (g (toU _ z)).val i j) (Metric.ball B.a (1/R))
structure Payload.Mild (P : Payload B S M) (q m d : ℕ) (R L : ℝ) (g : Meters B S) :
    Prop extends P.Valid q where
  regular : g = 1 ∨ ∀ i, i ≤ q → Moderate (g i) d ∧ Around (g i) R
  growth (i) : i ≤ q → ∀ x (p : πpath B.anchor x),
    Short L ⌈L⌉₊ p → BothLE (Real.exp (m / L)) (g i x * (P.stage i).chart p)
  size (i) : i < q → ‖P.model i‖ ≤ Real.exp (m / L)
def Cap (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, Fintype (M i)] (q : ℕ) (D : ℝ) : Prop :=
  ∀ i, i ≤ q → (Fintype.card (S i × M i) : ℝ) ≤ D
namespace Payload
variable (P : Payload B S M)
def letter (i : ℕ) (u v : B.Loop) :=
  warped ((P.stage (i+1)).mon u).val (P.model i) ((P.stage i).mon v)⁻¹.val
def word (q : ℕ) (u v : ℕ → B.Loop) :=
  msteps (V := fun i => S i × M i)
    (fun i => P.letter i (u i) (v i)) q
def ideal (m q : ℕ) (u : ℕ → B.Loop) : GateMat S M ℂ m q :=
  layout (1 ⊗ₖ P.word q u u)
end Payload
structure Alphabet (B : Base) where
  Tag : Type
  [finite : Fintype Tag]
  out : Tag → ℕ → B.Loop
  inp : Tag → ℕ → B.Loop
noncomputable instance _inst_5384_finite_1 : {B : OAI.NumberTheory.Transcendence.MumfordTate.L.Base} → (self : OAI.NumberTheory.Transcendence.MumfordTate.L.Alphabet B) → Fintype.{0} self.Tag := @_root_.OAI.NumberTheory.Transcendence.MumfordTate.L.Alphabet.finite
def Payload.expansion (P : Payload B S M) (m q : ℕ) (A : Alphabet B)
    (f : A.Tag → Matrix (Fin m) (Fin m) ℂ) :
    GateMat S M ℂ m q :=
  layout (∑ a, f a ⊗ₖ P.word q (A.out a) (A.inp a))
def Quick (N : ℝ) (p : B.Loop) : Prop :=
  Short N ⌈N⌉₊ p
namespace Payload
def via (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ) (i : ℕ) (p : B.Loop) :=
  (P'.stage i).mon p * W i * ((P.stage i).mon p)⁻¹
def defect (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ)
    (i : ℕ) (p : B.Loop) :
    Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ :=
  ((via P P' W (i+1) p).val ⊗ₖ (1 : Matrix (M (i+1)) (M (i+1)) ℂ)) * P.model i -
  P'.model i * ((via P P' W i p).val ⊗ₖ (1 : Matrix (M i) (M i) ℂ))
def Linked (P P' : Payload B S M) (q : ℕ) (D N h : ℝ) : Prop :=
  ∃ W : ∀ i, GL (S i) ℂ,
    (∀ i, i ≤ q → BothLE (Real.exp h) (W i)) ∧
    ∀ i, i < q → ∃ E : Matrix (S i × M i) (S i × M i) ℂ,
      LowRank (D / N) E ∧
      ∀ p, Quick N p → P.defect P' W i p * E = P.defect P' W i p
end Payload
structure JetGeometry (B : Base) (R : ℝ) : Prop extends Geometry B.poles R where
  clear : 10 ≤ R * (B.a:ℝ)
  denom : (B.a.den:ℝ) ≤ R
structure Tape.Special (t : Tape qbar) (a : ℚ) (H : ℝ) : Prop where
  depth_pos : 0 < t.depth
  depth_le : (t.depth:ℝ) ≤ H
  size_pos (j) : 0 < t.size j
  size_le (j) : (t.size j:ℝ) ≤ H
  size_mono : Monotone t.size
  start (i) : t.center i 0 = a
  arch (σ : qbar →+* ℂ) (i j) : ‖σ (t.center i j)‖ ≤ H
  cleared : ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ H ∧ ∀ i j, ∃ s t' : ℤ,
    (n:ℂ) * (t.center i j:ℂ) = s + t' * Complex.I
def reach (H K ρ : ℝ) : ℝ := (H * K / ρ) ^ 100
def StateFrom {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (h : ℝ)
    (A B : Matrix (Y × V) (X × U) ℂ) : Prop :=
  ∃ (C : Matrix Y Y ℂ) (D : Matrix X X ℂ),
    MatSmall h C ∧ MatSmall h D ∧ A = warped C B D
abbrev Tape.here (t : Tape qbar) : Tape ℂ := t.map (algebraMap qbar ℂ)
structure Guarantees (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B)
    (P : Payload B S M) (g : Meters B S) (m : ℕ) (D : ℝ) : Prop where
  good :
    Near (ρ * m * D) (-(R*m)) (P.flatGate t.here m q) (P.ideal m q u)
  ideal : MatSmall m (P.ideal m q u)
  terminal (σ : qbar →+* ℂ) :
    ∃ f, (∀ a, MatSmall (H*m) (f a)) ∧ MatSmall (H*m) (P.expansion m q A f) ∧
      Near (ρ * m * D) (-(K*m)) (P.flatGate (t.map σ) m q) (P.expansion m q A f)
  physical (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.view m q g P.station) ∧
    StateFrom (H*m) (t'.view m q g P.station) (P.flatGate t' m q)
  ordinary (hg : g = 1) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.gate m q P.station) ∧
    StateFrom (H*m) (t'.gate m q P.station) (P.flatGate t' m q)
  ordinary_small (hg : g = 1) (σ : qbar →+* ℂ) :
    MatSmall (H*m) ((t.map σ).gate m q P.station)
  bridge (hg : g = 1) (P' : Payload B S M)
      (h' : P'.Mild q m d R L 1)
      (h : P.Linked P' q D N (m / L))
      (σ : qbar →+* ℂ) :
    ∃ C F, MatSmall (H*m) C ∧ MatSmall (H*m) F ∧
      Near (ρ * m * D) (-(K*m)) ((t.map σ).gate m q P.station)
        (warped C ((t.map σ).gate m q P'.station) F)
structure GuaranteesAll (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B) : Prop where
  le : N ≤ L
  count : (Fintype.card A.Tag:ℝ) ≤ Real.exp N
  quick (a i) : Quick N (A.out a i) ∧ Quick N (A.inp a i)
  run {S M : ℕ → Type}
      [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
      [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
      {P : Payload B S M} {g : Meters B S} {m : ℕ} {D : ℝ} :
    L ≤ m → Cap S M q D → P.Mild q m d R L g →
    Guarantees q u t d R H K ρ N L A P g m D
structure Runs (R H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar) :
    Prop extends t.Special B.a H where
  guarantees (d : ℕ) {K ρ : ℝ} : 1 ≤ K → 0 < ρ → ρ ≤ 1 →
    ∃ L A, GuaranteesAll q u t d R H K ρ (reach H K ρ) L A
def jetCost (R : ℝ) : ℝ := Real.exp^[100] R
class JetTheorem : Prop where
  program {B : Base} {R : ℝ} (geom : JetGeometry B R)
      (q : ℕ) (u : ℕ → B.Loop) (hq : q ≤ R) (hu : ∀ i, i < q → Quick R (u i)) :
    ∃ t, Runs R (jetCost R) q u t
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker Polynomial PowerSeries
variable {K I J S T : Type}
section Pack
variable [CommSemiring K]
def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)
theorem pack_apply (n : ℕ) (A : Matrix I J K⟦X⟧) (i j) :
    pack n A i j = PowerSeries.coeff i.1 (A i.2 j) := rfl
def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom
def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)
theorem packPoly_apply (n : ℕ) (A : Matrix I J K[X]) (i j) :
    packPoly n A i j = (A i.2 j).coeff i.1 :=
  Polynomial.coeff_coe ..
@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl
theorem asSeries_mul [Fintype S] (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    asSeries (A * B) = asSeries A * asSeries B :=
  Matrix.map_mul (f := Polynomial.coeToPowerSeries.ringHom) ..
variable {n : ℕ}
def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)
theorem coeff_unpack (M : Matrix (Fin n × I) J K) (i j) (k : ℕ) :
    (unpack M i j).coeff k = if h : k < n then M (⟨k,h⟩, i) j else 0 := by
  simp only [unpack, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split
  · next h =>
      have (x : Fin n) : x.val = k ↔ x = ⟨k,h⟩ := by rw [Fin.ext_iff]
      simp [this]
  · exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)
theorem degree_unpack (M : Matrix (Fin n × I) J K) (i j) :
    (unpack M i j).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeff_unpack, dif_neg (not_lt.mpr hk)]
@[simp] theorem packPoly_unpack (M : Matrix (Fin n × I) J K) :
    packPoly n (unpack M) = M := by
  ext ⟨k,i⟩ j
  simp [packPoly_apply, coeff_unpack]
theorem unpack_packPoly (A : Matrix I J K[X]) (h : ∀ i j, (A i j).degree < n) :
    unpack (packPoly n A) = A := by
  ext i j k
  rw [coeff_unpack]
  split
  · exact packPoly_apply ..
  · exact ((Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k (by omega)).symm
end Pack
section Conv
open PowerSeries
variable [CommSemiring K] {n m l : ℕ}
theorem coeff_mul_range (d n : ℕ) (a b : K⟦X⟧)
    (h : ∀ k, n ≤ k → k ≤ d → coeff k b = 0) :
    (∑ k : Fin n, (if k.val ≤ d then coeff (d-k) a else 0) * coeff k b)
      = coeff d (a*b) := by
  rw [mul_comm a, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr_of_eq_on_inter <;>
    simp only [Finset.mem_range] <;> intro k hk hk'
  · simp [hk, show ¬k ≤ d by omega]
  · rw [h k (by omega) (by omega), zero_mul]
  · simp only [hk, ↓reduceDIte, show k ≤ d by omega, ↓reduceIte, mul_comm]
theorem conv_mul_pack_of_vanish [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧)
    (h : ∀ i j k, n ≤ k → k < m → coeff k (B i j) = 0) :
    conv m n A * pack n B = pack m (A*B) := by
  ext ⟨d,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, pack_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ =>
    coeff_mul_range d n (A i s) (B s j) (fun k hk hkd => h s j k hk (by omega))
theorem conv_mul_pack [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * pack n B = pack m (A*B) :=
  conv_mul_pack_of_vanish A B (by intros; omega)
theorem conv_mul_packPoly [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K[X]) (h : ∀ i j, (B i j).degree < n) :
    conv m n A * packPoly n B = pack m (A * asSeries B) :=
  conv_mul_pack_of_vanish A (asSeries B) fun i j k hk _ => by
    simpa using (Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k hk
theorem conv_mul [Fintype S] (A : Matrix I S K⟦X⟧) (M : Matrix (Fin n × S) J K) :
    conv m n A * M = pack m (A * asSeries (unpack M)) := by
  simpa using conv_mul_packPoly (m := m) A (unpack M) (degree_unpack M)
theorem conv_eq_pack (A : Matrix I J K⟦X⟧) :
    conv m n A = pack m (Matrix.of fun i j => A i j.2 * X^j.1.val) := by
  ext ⟨d,i⟩ ⟨e,j⟩
  simp [conv, pack_apply, coeff_mul_X_pow']
theorem conv_mul_conv [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * conv n l B = conv m l (A*B) := by
  rw [conv_eq_pack B, conv_eq_pack (A*B), conv_mul_pack hm]
  congr 1
  ext i j : 1
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
theorem conv_map_C (A : Matrix I J K) :
    conv n n (A.map C) = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · simp [h, conv]
  · simp only [conv, Matrix.of_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, ↓reduceIte, zero_mul]
    split
    · rw [coeff_C, if_neg (by omega)]
    · rfl
@[simp] theorem conv_one [DecidableEq I] :
    conv n n (1 : Matrix I I K⟦X⟧) = 1 := by
  simpa using conv_map_C (n := n) (1 : Matrix I I K)
theorem conv_add (A B : Matrix I J K⟦X⟧) :
    conv m n (A + B) = conv m n A + conv m n B := by
  ext; simp only [conv, Matrix.of_apply, Matrix.add_apply, map_add]
  split <;> simp
@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]
theorem conv_smul (a : K) (A : Matrix I J K⟦X⟧) :
    conv m n (a • A) = a • conv m n A := by
  ext
  simp only [conv, Matrix.of_apply, Matrix.smul_apply, map_smul]
  split <;> simp
def convLinear (m n : ℕ) :
    Matrix I J K⟦X⟧ →ₗ[K] Matrix (Fin m × I) (Fin n × J) K where
  toFun := conv m n
  map_add' := conv_add
  map_smul' := conv_smul
theorem conv_sum {α : Type*} (s : Finset α) (A : α → Matrix I J K⟦X⟧) :
    conv m n (∑ i ∈ s, A i) = ∑ i ∈ s, conv m n (A i) :=
  map_sum (convLinear m n) ..
def probe (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix I (Fin n × J) K :=
  Matrix.of fun i j => coeff j.1.rev (A i j.2)
theorem probe_apply (A : Matrix I J K⟦X⟧) (i j) :
    probe n A i j = coeff j.1.rev (A i j.2) := rfl
theorem probe_transpose (A : Matrix I J K⟦X⟧) :
    (probe n A).transpose =
      (pack n A.transpose).submatrix (Fin.revPerm.prodCongr (Equiv.refl J)) id := rfl
theorem probe_eq_submatrix (hn : 0 < n) (A : Matrix I J K⟦X⟧) :
    probe n A = (conv n n A).submatrix (fun i => (⟨n-1, by omega⟩, i)) id := by
  ext i ⟨j,k⟩
  simp only [probe_apply, conv, Fin.val_rev, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    show j.val ≤ n-1 by omega, ↓reduceIte]
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]
theorem probe_mul_pack [Fintype S] (hn : 0 < n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) (i j) :
    (probe n A * pack n B) i j = coeff (n-1) ((A*B) i j) := by
  rw [probe_eq_submatrix hn]
  exact Matrix.ext_iff.mpr (conv_mul_pack (le_refl n) A B) (⟨n-1, by omega⟩,i) j
theorem probe_mul_conv [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    probe n A * conv n n B = probe n (A*B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j.1)
  rw [probe_eq_submatrix hn, probe_eq_submatrix hn, ← conv_mul_conv (le_refl n)]
  rfl
end Conv
section Shift
open Polynomial
variable [CommSemiring K] {n m : ℕ}
def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)
@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl
@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp
theorem move_move (x y : K) (A : Matrix I J K[X]) :
    move x (move y A) = move (x + y) A := by
  ext; simp [taylor_taylor]
theorem move_mul [Fintype S] (x : K) (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    move x (A * B) = move x A * move x B :=
  Matrix.map_mul (f := taylorAlgHom x) ..
theorem shiftMatrix_mulVec_monomials (m : ℕ) (x : K) (a : Fin n → K) (i : Fin m) :
    (shiftMatrix m n x).mulVec a i =
      (taylor x (∑ j : Fin n, monomial j (a j))).coeff i := by
  rw [Matrix.mulVec, dotProduct, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, shiftMatrix, Matrix.of_apply]
  ac_rfl
theorem shiftMatrix_mulVec (m : ℕ) (x : K) (p : K[X]) (h : p.degree < n)
    (i : Fin m) :
    (shiftMatrix m n x).mulVec (fun j => p.coeff j) i = (taylor x p).coeff i := by
  rw [shiftMatrix_mulVec_monomials]
  suffices (∑ j : Fin n, monomial j (p.coeff j)) = p by rw [this]
  simpa [unpack, packPoly_apply] using Matrix.ext_iff.mpr
    (unpack_packPoly (Matrix.of (fun _ _ => p)) (fun _ _ => h)) () ()
theorem shiftMatrix_mul_shiftMatrix {l : ℕ} (m : ℕ) (hn : l ≤ n) (x y : K) :
    shiftMatrix m n x * shiftMatrix n l y = shiftMatrix m l (x+y) := by
  ext i j
  rw [Matrix.mul_apply]
  have hm (x : K) {n : ℕ} (i : Fin n) :
      shiftMatrix n l x i j = (taylor x (X^j.val)).coeff i := by
    simp [shiftMatrix, coeff_X_add_C_pow, mul_comm]
  simp_rw [hm]
  rw [← taylor_taylor]
  refine shiftMatrix_mulVec m x (taylor y (X^j.val)) ?_ i
  rw [degree_taylor]
  exact lt_of_le_of_lt (degree_X_pow_le _) (Nat.cast_lt.mpr (by omega))
theorem shiftMatrix_zero_apply (i : Fin m) (j : Fin n) :
    shiftMatrix m n (0:K) i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shiftMatrix, h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [shiftMatrix, h]
  · simp [shiftMatrix, h.ne', Nat.choose_eq_zero_of_lt h]
@[simp] theorem shiftMatrix_zero : shiftMatrix n n (0:K) = 1 := by
  ext
  simp [shiftMatrix_zero_apply, Matrix.one_apply, Fin.ext_iff]
variable [Fintype I] [DecidableEq I]
theorem shiftMatrix_mul_packPoly (m : ℕ) (x : K) (A : Matrix I J K[X])
    (h : ∀ i j, (A i j).degree < n) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * packPoly n A = packPoly m (move x A) := by
  ext ⟨k,i⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, packPoly_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact shiftMatrix_mulVec m x (A i j) (h i j) k
theorem shiftMatrix_mul (m : ℕ) (x : K) (M : Matrix (Fin n × I) J K) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * M = packPoly m (move x (unpack M)) := by
  simpa using shiftMatrix_mul_packPoly m x _ (degree_unpack M)
end Shift
section Trim
variable [CommRing K] (m n : ℕ)
@[simp] theorem shiftMatrix_mul_neg (x : K) :
    shiftMatrix m m x * shiftMatrix m m (-x) = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel, shiftMatrix_zero]
@[simp] theorem shiftMatrix_neg_mul (x : K) :
    shiftMatrix m m (-x) * shiftMatrix m m x = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, neg_add_cancel, shiftMatrix_zero]
theorem shiftMatrix_mul_trim (x : K) :
    shiftMatrix m m x * trim m n x = shiftMatrix m n x := by
  rw [trim, ← Matrix.mul_assoc, shiftMatrix_mul_neg, Matrix.one_mul]
theorem trim_of_le (h : n ≤ m) (x : K) : trim m n x = shiftMatrix m n 0 := by
  rw [trim, shiftMatrix_mul_shiftMatrix _ h, neg_add_cancel]
@[simp] theorem trim_self (x : K) : trim m m x = 1 := by
  rw [trim_of_le _ _ le_rfl, shiftMatrix_zero]
end Trim
section Layout
variable {X Y P Q U : Type}
theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl
@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _
theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm
theorem layout_tensor [Semigroup K] (A : Matrix I J K)
    (B : Matrix X Y K) (C : Matrix P Q K) :
    layout (A ⊗ₖ (B ⊗ₖ C)) = (A ⊗ₖ B) ⊗ₖ C :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm
theorem layout_tensor_one [Semiring K] [DecidableEq X] [DecidableEq P] (A : Matrix I J K) :
    layout (A ⊗ₖ (1 : Matrix (X × P) (X × P) K)) = (A ⊗ₖ 1) ⊗ₖ 1 := by
  rw [← layout_tensor, Matrix.one_kronecker_one]
theorem layout_conv_tensor [CommSemiring K] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) (B : Matrix P Q K) :
    layout (conv m n (A ⊗ₖ (B.map PowerSeries.C))) = conv m n A ⊗ₖ B := by
  ext
  simp only [layout_apply, conv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  split <;> simp
theorem layout_conv_tensor_one [CommSemiring K] [DecidableEq P] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) :
    layout (conv m n (A ⊗ₖ (1 : Matrix P P K⟦X⟧))) = conv m n A ⊗ₖ 1 := by
  simpa using layout_conv_tensor m n A (1 : Matrix P P K)
theorem layout_sandwich [Ring K]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (t : Tape K) (m i : ℕ) (F : Matrix (X × P) (Y × Q) K⟦X⟧) :
    layout (t.sandwich m i F) =
      ((t.shifts m i t.depth ⊗ₖ (1 : Matrix X X K)) ⊗ₖ (1 : Matrix P P K)) * layout (conv (t.len m t.depth) m F) := by
  rw [Tape.sandwich, layout_mul, layout_tensor_one]
end Layout
namespace Tape
variable [Ring K] (t : Tape K) (m : ℕ)
variable {V M : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
theorem exec_zero (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m 0 F = 1 := rfl
theorem exec_succ (s : ℕ) (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m (s+1) F = t.sandwich m s (F s) * t.exec m s F := by
  rw [exec, exec, msteps]
theorem gate_zero (F : Steps V M K⟦X⟧) : t.gate m 0 F = 1 := by
  rw [gate, exec_zero, layout_one]
theorem gate_succ (s : ℕ) (F : Steps V M K⟦X⟧) :
    t.gate m (s+1) F = layout (t.sandwich m s (F s)) * t.gate m s F := by
  rw [gate, gate, exec_succ, layout_mul]
end Tape
section Memory
variable {P Q : Type}
def band (A : Matrix (I × P) (J × Q) K) (p : P) (q : Q) : Matrix I J K :=
  Matrix.of fun i j => A (i,p) (j,q)
theorem band_tensor_left [Semiring K] [Fintype S] [Fintype P] [DecidableEq P]
    (A : Matrix I S K) (B : Matrix (S × P) (J × Q) K) (p q) :
    band ((A ⊗ₖ (1 : Matrix P P K)) * B) p q = A * band B p q := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem band_tensor_right [Semiring K] [Fintype S] [Fintype Q] [DecidableEq Q]
    (A : Matrix (I × P) (S × Q) K) (B : Matrix S J K) (p q) :
    band (A * (B ⊗ₖ (1 : Matrix Q Q K))) p q = band A p q * B := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem band_layout_conv [Semiring K]
    (A : Matrix (I × P) (J × Q) K⟦X⟧) (m n : ℕ) (p q) :
    band (layout (conv m n A)) p q = conv m n (band A p q) := rfl
end Memory
section Map
variable [CommSemiring K] {L : Type} [CommSemiring L] (f : K →+* L)
theorem map_pack (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (pack n A).map f = pack n (A.map (PowerSeries.map f)) := by
  ext; simp [pack_apply]
theorem map_packPoly (n : ℕ) (A : Matrix I J K[X]) :
    (packPoly n A).map f = packPoly n (A.map (Polynomial.map f)) := by
  ext; simp [packPoly_apply]
theorem map_probe (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (probe n A).map f = probe n (A.map (PowerSeries.map f)) := by
  ext; simp [probe_apply]
theorem map_asSeries (A : Matrix I J K[X]) :
    (asSeries A).map (PowerSeries.map f) = asSeries (A.map (Polynomial.map f)) := by
  ext; simp
theorem map_move (A : Matrix I J K[X]) (x : K) :
    (move x A).map (Polynomial.map f) = move (f x) (A.map (Polynomial.map f)) := by
  ext i j : 1
  simp [Polynomial.taylor_apply, Polynomial.map_comp]
end Map
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker
variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}
open Classical in
def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1
theorem fee_free (K : Type) [NormedField K] [IsUltrametricDist K] : fee K = 0 :=
  if_pos ‹_›
theorem fee_nonneg : 0 ≤ fee K := by unfold fee; split <;> norm_num
theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num
open Classical in
def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b
namespace Paid
theorem ultra [h : IsUltrametricDist K] : Paid a A ↔ MatSmall a A := by
  rw [Paid, if_pos h]
theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, if_neg h]
theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)
theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h
theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h
theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h
theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)
theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)
theorem neg (h : Paid a A) : Paid a (-A) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.neg
  · rwa [norm_neg]
private theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)
theorem sub (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))
theorem submatrix (h : Paid a A) (u : X → U) {v : Y → V} (hv : Function.Injective v) :
    Paid a (A.submatrix u v) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.submatrix _ _
  · exact (opNorm_submatrix_le A u hv).trans h
theorem layout {U' : Type} [Fintype U']
    {A : Matrix (U' × U × V) (W × X × Y) K} (h : Paid a A) :
    Paid a (layout A) :=
  h.submatrix _ (Equiv.prodAssoc ..).injective
private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)
theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)
theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)
theorem steps {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    {A : ∀ i, Matrix (X (i + 1)) (X i) K} {n : ℕ}
    (h : ∀ i < n, Paid a (A i)) :
    Paid (a * n) (msteps A n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, L.msteps]
    exact one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ a, L.msteps]
    exact (h n (by omega)).mul (ih (fun i hi => h i (by omega)))
theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero
private theorem norm_choose (n k : ℕ) : ‖(n.choose k : K)‖ ≤ exp (n * fee K) := by
  unfold fee
  split
  · rw [mul_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one ..
  rw [Real.exp_nat_mul]
  have h := Nat.norm_cast_le (α := K) (n.choose k)
  rw [norm_one, mul_one] at h
  exact h.trans <|
    (show (n.choose k : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow ..).trans <|
      pow_le_pow_left₀ (by norm_num) two_le_exp n
theorem shiftMatrix (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid (q * (2 * fee K + a)) (shiftMatrix p q x) := by
  rw [show (q : ℝ) * (2 * fee K + a) =
      q * fee K + q * a + Fintype.card (Fin q) * fee K by rw [Fintype.card_fin]; ring]
  refine entries (fun i j => norm_mul_le_exp ?_ ?_)
  · exact (norm_choose ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) fee_nonneg))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha))
theorem trim (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid ((p + (q : ℝ)) * (2 * fee K + a)) (trim p q x) := by
  rw [add_mul]
  exact (shiftMatrix p p ha (x := -x) (by rwa [norm_neg])).mul (shiftMatrix p q ha hx)
end Paid
namespace Tape
variable {H : ℝ}
theorem shifts_paid (t : Tape K) (m i j : ℕ)
    (h : ∀ k < j, Paid a
      (trim (t.len m k) (t.len m (k + 1)) (t.center i k))) :
    Paid (j * a) (t.shifts m i j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Paid.one
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shifts]
    exact (ih (fun k hk => h k (by omega))).mul (h _ (by omega))
theorem sandwich_paid [DecidableEq Y] (t : Tape K) (m i : ℕ)
    (F : Matrix Y X (PowerSeries K))
    (h : Paid a (t.shifts m i t.depth))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (a + (b + m * fee K)) (t.sandwich m i F) :=
  (h.kron_one Y).mul (Paid.conv _ _ k)
structure Budget (t : Tape K) (q : ℕ) (H a : ℝ) : Prop where
  min : 1 ≤ H
  depth_le : t.depth ≤ H
  size_le : ∀ j < t.depth, t.size j ≤ H
  nonneg : 0 ≤ a
  centers : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ exp a
namespace Budget
variable {t : Tape K} {q : ℕ} (h : t.Budget q H a)
include h
theorem len (m : ℕ) {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ H * m := by
  cases j with
  | zero => simpa using mul_le_mul_of_nonneg_right h.min (Nat.cast_nonneg m)
  | succ j =>
    rw [len_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.size_le j hj) (Nat.cast_nonneg _)
theorem trim (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j < t.depth) :
    Paid (2 * (H * m) * (2 * fee K + a))
      (trim (t.len m j) (t.len m (j + 1)) (t.center i j)) := by
  refine (Paid.trim _ _ h.nonneg (h.centers i hi j hj)).mono ?_
  rw [two_mul (H * _)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (h.len _ hj.le) (h.len _ hj))
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)
theorem shifts (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j ≤ t.depth) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a))
      (t.shifts m i j) := by
  refine (t.shifts_paid m i j (fun k hk => h.trim m hi (hk.trans_le hj))).mono ?_
  rw [show 2 * H ^ 2 * m * (2 * fee K + a) =
      H * (2 * (H * m) * (2 * fee K + a)) by ring]
  apply mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.depth_le)
  have hH := zero_le_one.trans h.min
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)
theorem sandwich [DecidableEq Y] (m : ℕ) {i : ℕ} (hi : i < q)
    (F : Matrix Y X (PowerSeries K))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) (t.sandwich m i F) :=
  t.sandwich_paid _ _ F (h.shifts m hi le_rfl) k
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)]
theorem gate (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ j < t.len m t.depth, Paid b ((F i).map (PowerSeries.coeff j))) :
    Paid ((2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) * q)
      (t.gate m q F) :=
  Paid.layout (A := t.exec m q (V := fun i => S i × M i) F)
    (Paid.steps (X := fun i => Fin m × S i × M i)
      (fun i hi => h.sandwich m hi (F i) (k i hi)))
theorem finite_gate [IsUltrametricDist K]
    (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ a b' j, ‖PowerSeries.coeff j (F i a b')‖ ≤ exp b) :
    MatSmall ((2 * H ^ 2 * m * a + b) * q) (t.gate m q F) := by
  simpa [fee_free] using
    (h.gate m F (b := b)
      (fun i hi j _ => Paid.ultra.mpr (fun a b => k i hi a b j))).small
end Budget
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric
section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}
theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl
theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz
theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..
@[simp] theorem matSeries_zero (x : ℂ) : matSeries x (fun _ => (0 : Matrix I J ℂ)) = 0 := by
  rw [matSeries_const]; simp
@[simp] theorem matSeries_one [DecidableEq I] (x : ℂ) :
    matSeries x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [matSeries_const]; simp
theorem matSeries_kronecker_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    matSeries x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ)) = matSeries x f ⊗ₖ 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j.2 <;>
    simp [matSeries_apply, Matrix.one_apply, h]
@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..
theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..
theorem matSeries_poly_zero (A : Matrix I J ℂ[X]) :
    matSeries 0 (fun z => A.map (Polynomial.eval z)) = asSeries A := by
  rw [matSeries_poly, move_zero]
variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]
theorem analyticAt_op_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    AnalyticAt ℂ (fun z => A.map (Polynomial.eval z)) x :=
  analyticAt_op_iff.mpr fun i j => AnalyticOnNhd.eval_polynomial (A i j) _ trivial
theorem matSeries_add (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z + f' z) = matSeries x f + matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_add (h.op_apply i j) (h'.op_apply i j)
theorem matSeries_sub (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z - f' z) = matSeries x f - matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_sub (h.op_apply i j) (h'.op_apply i j)
theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)
theorem _root_.AnalyticAt.op_kron {k : ℂ → Matrix S T ℂ}
    (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ k x) :
    AnalyticAt ℂ (fun z => f z ⊗ₖ k z) x :=
  analyticAt_op_iff.mpr fun i j => (h.op_apply i.1 j.1).mul (h'.op_apply i.2 j.2)
theorem _root_.Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)
theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring
theorem hasSum_matSeries (hf : DifferentiableOn ℂ f (ball x r)) {z} (hz : z ∈ ball x r) :
    HasSum (fun n => (z-x)^n • (matSeries x f).map (PowerSeries.coeff n)) (f z) := by
  have ha := hf.analyticAt (ball_mem_nhds x (pos_of_mem_ball hz))
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  rw [matSeries_coeff ha, tcoeff, smul_comm]
theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n
open Real
theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)
theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)
abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)
variable (m : ℕ)
section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]
theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]
@[simp] theorem germJet_one [DecidableEq I] (x : ℂ) :
    germJet m x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [germJet_const, one_kronecker_one]
omit [Fintype S] in
theorem layout_germJet_kron_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    layout (germJet m x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ))) =
      germJet m x f ⊗ₖ 1 := by rw [germJet, matSeries_kronecker_one, layout_conv_tensor_one]
end
theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]
variable [DecidableEq I]
theorem _root_.AnalyticAt.op_unit_inv {u : ℂ → GL I ℂ}
    (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    AnalyticAt ℂ (fun z => (u z)⁻¹.val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact h.op_inv (u x).isUnit
theorem germJet_mul_inv {u : ℂ → GL I ℂ} (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    germJet m x (fun z => (u z).val) * germJet m x (fun z => (u z)⁻¹.val) = 1 := by
  rw [← germJet_mul m h h.op_unit_inv]
  simp only [Units.mul_inv, germJet_one]
variable {B : Base} {u v : B.plane → GL I ℂ}
abbrev localMat (u : B.plane → GL I ℂ) (z : ℂ) :=
  (u (toU B.poles z)).val
theorem intoJet_mul_fromJet_aux (u v : B.plane → GL I ℂ) :
    intoJet m u * fromJet m v =
      germJet m B.a (localMat u) * germJet m B.a (localMat v⁻¹) := by
  rw [intoJet, fromJet, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← mul_kronecker_mul, shiftMatrix_mul_neg, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  rfl
theorem intoJet_mul_fromJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    intoJet m u * fromJet m u = 1 :=
  (intoJet_mul_fromJet_aux m u u).trans (germJet_mul_inv m
    (u := fun z => u (toU _ z)) h)
theorem fromJet_mul_intoJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    fromJet m u * intoJet m u = 1 :=
  _root_.mul_eq_one_comm.mp (intoJet_mul_fromJet_self m h)
theorem _root_.AnalyticAt.localMat_inv (h : AnalyticAt ℂ (localMat u) x) :
    AnalyticAt ℂ (localMat u⁻¹) x :=
  AnalyticAt.op_unit_inv (u := fun z => u (toU _ z)) h
theorem intoJet_mul_fromJet (h : AnalyticAt ℂ (localMat u) B.a)
    (k : AnalyticAt ℂ (localMat v) B.a) :
    intoJet m u * fromJet m v = germJet m B.a (localMat (u * v⁻¹)) :=
  (intoJet_mul_fromJet_aux m u v).trans (germJet_mul m h k.localMat_inv).symm
theorem intoJet_one :
    intoJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (B.a:ℂ) ⊗ₖ 1 := by
  unfold intoJet
  change germJet m B.a (fun _ => 1) * _ = _
  rw [germJet_one, Matrix.one_mul]
theorem fromJet_one :
    fromJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (-(B.a:ℂ)) ⊗ₖ 1 := by
  unfold fromJet
  change _ * germJet m B.a (fun _ => 1) = _
  rw [germJet_one, Matrix.mul_one]
end
variable {K X X' X'' Y Y' Y'' U V : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]
theorem warped_id [Semiring K] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Y × V) (X × U) K) :
    warped 1 A 1 = A := by
  rw [warped, one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
theorem warped_warped [CommSemiring K] (D : Matrix Y'' Y' K) (C : Matrix Y' Y K)
    (A : Matrix (Y × V) (X × U) K) (E : Matrix X X' K) (F : Matrix X' X'' K) :
    warped D (warped C A E) F = warped (D * C) A (E * F) := by
  unfold warped
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
theorem Paid.warped [NormedField K] {a b c : ℝ} {C : Matrix Y' Y K}
    {A : Matrix (Y × V) (X × U) K} {E : Matrix X X' K}
    (ha : Paid a C) (hb : Paid b A) (hc : Paid c E) :
    Paid (a + b + c) (warped C A E) :=
  ((ha.kron_one V).mul hb).mul (hc.kron_one U)
theorem warped_mul [CommSemiring K] {Z W : Type} [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (C : Matrix Y'' Y K) (A : Matrix (Y × V) (X × U) K)
    {E : Matrix X X' K} {F : Matrix X' X K} (h : E * F = 1)
    (B : Matrix (X × U) (Z × W) K) (G : Matrix Z X'' K) :
    warped C A E * warped F B G = warped C (A * B) G := by
  unfold warped
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ _), ← Matrix.mul_assoc (E ⊗ₖ _),
    ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
variable {B : Base} {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
namespace Tape
variable (t : Tape ℂ) (m q : ℕ) (H : Meters B S) (F : Steps S M (PowerSeries ℂ))
theorem gate_eq_warped_view
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.gate m q F =
      warped (fromJet m (H q)) (t.view m q H F) (intoJet m (H 0)) := by
  rw [view, warped_warped, fromJet_mul_intoJet_self m h, fromJet_mul_intoJet_self m k,
    warped_id]
theorem view_eq_warped (H' : Meters B S)
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a)
    (h' : AnalyticAt ℂ (localMat (H' 0)) B.a)
    (k' : AnalyticAt ℂ (localMat (H' q)) B.a) :
    t.view m q H F =
      warped (germJet m B.a (localMat (H q * (H' q)⁻¹))) (t.view m q H' F)
        (germJet m B.a (localMat (H' 0 * (H 0)⁻¹))) := by
  rw [view, gate_eq_warped_view t m q H' F h' k', warped_warped,
    intoJet_mul_fromJet m k k', intoJet_mul_fromJet m h' h]
theorem view_zero (h : AnalyticAt ℂ (localMat (H 0)) B.a) : t.view m 0 H F = 1 := by
  rw [view, warped, gate_zero, Matrix.mul_one, ← mul_kronecker_mul,
    intoJet_mul_fromJet_self m h, Matrix.one_mul, one_kronecker_one]
theorem view_succ (h : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.view m (q+1) H F =
      warped (intoJet m (H (q+1))) (layout (t.sandwich m q (F q))) (fromJet m (H q))
        * t.view m q H F := by
  rw [view, gate_succ, view, warped_mul _ _ (fromJet_mul_intoJet_self m h)]
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.BlockHull ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
open Matrix
open scoped Matrix.Norms.Operator Kronecker
variable {m n k X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
def BlockHull (S : Set (Matrix X Y ℂ)) (h p : ℝ)
    (A : Matrix (m × X) (n × Y) ℂ) : Prop :=
  ∀ i j, HullApprox S h p (A.prodBlock i j)
namespace BlockHull
variable {S : Set (Matrix X Y ℂ)} {A : Matrix (m × X) (n × Y) ℂ}
  {h p : ℝ}
theorem mono (ha : BlockHull S h p A) {g q : ℝ}
    (hg : h ≤ g) (hq : q ≤ p) : BlockHull S g q A :=
  fun i j => (ha i j).mono hg hq
theorem weaken (ha : BlockHull S h p A) {g : ℝ}
    (hg : h ≤ g) : BlockHull S g p A :=
  ha.mono hg le_rfl
theorem widen (ha : BlockHull S h p A) {S' : Set (Matrix X Y ℂ)}
    (hle : S ⊆ S') : BlockHull S' h p A :=
  fun i j => (ha i j).widen hle
theorem zero : BlockHull S h p (0 : Matrix (m × X) (n × Y) ℂ) :=
  fun _ _ => HullApprox.zero
theorem kron_of_small {a : Matrix m n ℂ} {b : Matrix X Y ℂ} {g : ℝ}
    (ha : MatrixApprox.MatSmall h a)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) := by
  intro i j
  rw [prodBlock_kronecker]
  exact hb.smul (ha i j)
theorem kron [Fintype m] [Fintype n] {a : Matrix m n ℂ}
    {b : Matrix X Y ℂ} {g : ℝ}
    (ha : ‖a‖ ≤ exp h)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) :=
  kron_of_small (.of_op ha) hb
theorem one [DecidableEq m] [DecidableEq X] {S : Set (Matrix X X ℂ)}
    (hS : 1 ∈ S) : BlockHull S 0 p (1 : Matrix (m × X) (m × X) ℂ) := by
  intro i j
  rw [prodBlock_one]
  split
  · exact .of_mem hS le_rfl (by rw [Real.exp_zero]; exact opNorm_one_le)
  · exact .zero
variable [Fintype n]
theorem mul (ha : BlockHull S h p A) {T : Set (Matrix Y Z ℂ)}
    {U : Set (Matrix X Z ℂ)} {B : Matrix (n × Y) (k × Z) ℂ} {g : ℝ}
    (hb : BlockHull T g p B)
    (hle : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) :
    BlockHull U (h + g + 1 + log (Fintype.card n)) p (A * B) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  exact (ha i t).map₂ (hb t j) (mulLinearMap ℂ) linfty_opNorm_mul hle
theorem right [DecidableEq Y] (ha : BlockHull S h p A)
    {b : Matrix n k ℂ} {g : ℝ} (hb : MatrixApprox.MatSmall g b) :
    BlockHull S (g + h + log (Fintype.card n)) p (A * (b ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  rw [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  exact (ha i t).smul (hb t j)
omit [Fintype n] in
theorem left [DecidableEq X] [Fintype m] [Fintype k]
    (ha : BlockHull S h p A)
    {b : Matrix k m ℂ} {g : ℝ} (hb : ‖b‖ ≤ exp g) :
    BlockHull S (g + h) p ((b ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
  intro i j
  rw [prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul]
  refine HullApprox.sum_smul (fun t _ => ha t j) ?_
  rw [Real.exp_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((b.row_le_opNorm i).trans hb) (Real.exp_nonneg _)
variable [Fintype m]
private theorem bound
    (hb : ∀ i j, ‖A.prodBlock i j‖ ≤ exp h) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) := by
  rw [Real.exp_add, mul_comm]
  exact (opNorm_le_card_block (Real.exp_nonneg _) hb).trans
    (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (Real.exp_nonneg _))
theorem norm_le (ha : BlockHull S h p A) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) :=
  bound fun i j => (ha i j).1
theorem approx (ha : BlockHull S h p A) :
    ∃ B : Matrix (m × X) (n × Y) ℂ,
      (∀ i j, InHull S (exp h) (B.prodBlock i j)) ∧
      ‖B‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - B‖ ≤ exp (h + log (Fintype.card n) - p) := by
  choose b hb hn he using fun i j => (ha i j).2
  refine ⟨comp m n X Y ℂ (Matrix.of b), hb, bound hn, ?_⟩
  rw [add_sub_right_comm]
  exact bound he
theorem extract {ι : Type*} [Fintype ι]
    (ha : BlockHull S h p A) (v : ι → Matrix X Y ℂ)
    (hv : S ⊆ Set.range v) :
    ∃ c : ι → Matrix m n ℂ,
      (∀ a, MatrixApprox.MatSmall h (c a)) ∧
      ‖∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - ∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n) - p) := by
  obtain ⟨B, hb, hB⟩ := ha.approx
  choose d hd he using fun i j => (hb i j).coefficients v hv
  let c (a) := Matrix.of (fun i j => d i j a)
  have eqn : ∑ a, c a ⊗ₖ v a = B := by
    refine prodBlock_ext fun i j => ?_
    simp only [prodBlock_sum, prodBlock_kronecker]
    exact he i j
  exact ⟨c, fun a i j => (Finset.single_le_sum
    (fun k _ => norm_nonneg (d i j k)) (Finset.mem_univ a)).trans (hd i j), eqn.symm ▸ hB⟩
end BlockHull
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HullCauchy ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp)
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {z : ℂ} {f : ℂ → E}
theorem circleAverage_mem_closure [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere z r)) (hm : ∀ w ∈ sphere z r, f w ∈ s) :
    Real.circleAverage f z r ∈ closure s := by
  rw [Real.circleAverage_eq_intervalAverage]
  apply hs.set_average_mem_closure
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact .of_forall fun θ => hm _ (circleMap_mem_sphere _ hr θ)
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hf.circleIntegrable hr).1
variable [NormedSpace ℂ E]
  {S : Set E} {h p : ℝ}
theorem HullApprox.of_mem_closure {x : E}
    (hx : x ∈ closure {z | HullApprox S h p z}) {h' : ℝ} (hh : h < h') :
    HullApprox S h' p x := by
  have hb := Real.exp_lt_exp.mpr hh
  have he := Real.exp_lt_exp.mpr (sub_lt_sub_right hh p)
  obtain ⟨z, ⟨hz, y, hy, hy', herr⟩, hdist⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min (sub_pos.mpr hb) (sub_pos.mpr he))
  rw [dist_eq_norm, lt_min_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hdist
  exact ⟨by
    rw [← sub_add_cancel x z]
    exact (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hdist.1.le),
    y, hy.mono hb.le, hy'.trans hb.le, by
      rw [← sub_add_sub_cancel x z y]
      exact (norm_add_le ..).trans ((add_le_add le_rfl herr).trans hdist.2.le)⟩
variable [CompleteSpace E]
theorem iteratedDeriv_coeff_eq_circleAverage (hr : 0 < r) (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball z r)) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z =
      Real.circleAverage (fun w => ((w-z)^n)⁻¹ • f w) z r := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, pow_succ, mul_inv_rev] at hh
  simp only [smul_smul]
  rw [hh, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
theorem hullApprox_iteratedDeriv (n : ℕ) {k : ℝ} (hr : exp (-k) ≤ r)
    (hf : DiffContOnCl ℂ f (ball z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) :
    HullApprox S (n * k + h + 1) p ((n.factorial : ℂ)⁻¹ • iteratedDeriv n f z) := by
  have hr' := (Real.exp_pos _).trans_le hr
  have hw {w} (h : w ∈ sphere z r) : ‖w - z‖ = r := by
    rw [← dist_eq_norm]; exact h
  rw [iteratedDeriv_coeff_eq_circleAverage hr' _ hf]
  refine HullApprox.of_mem_closure ?_ (lt_add_of_pos_right _ zero_lt_one)
  refine circleAverage_mem_closure (HullApprox.convex S _ _) hr'.le ?_ ?_
  · exact ContinuousOn.smul
      (((continuousOn_id.sub continuousOn_const).pow n).inv₀ fun _ h =>
        pow_ne_zero _ (norm_pos_iff.mp (hr'.trans_eq (hw h).symm)))
      (hf.continuousOn_ball.mono sphere_subset_closedBall)
  · intro w hm
    refine (hb w hm).smul ?_
    rw [norm_inv, norm_pow, hw hm, ← inv_pow, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) ?_ n
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hr
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Matrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L
variable {Y X : Type} {n m : ℕ} {k h p : ℝ} {z : ℂ}
variable [Fintype X] [Fintype Y]
theorem translateMat_taylor (a z : ℂ) (i : Fin n) (j : Fin m) :
    translateMat n m (z-a) i j =
      PowerSeries.coeff i.val (taylorSeries z (fun w => (w-a)^j.val)) := by
  have hid : AnalyticAt ℂ (fun w => w) z := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ => a) z := analyticAt_const
  rw [taylorSeries_fun_pow (hid.fun_sub hc), taylorSeries_fun_sub hid hc,
    taylorSeries_const, translateMat, of_apply, Polynomial.taylor_pow,
    Polynomial.taylor_X, ← Polynomial.coeff_coe]
  simp [add_sub_assoc]
variable {f : ℂ → Matrix Y X ℂ} {S : Set (Matrix Y X ℂ)}
theorem blockHull_conv {r : ℝ}
    (hk : 0 ≤ k) (hr : exp (-k) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) (m n : ℕ) :
    BlockHull S (m * k + h + 1) p (conv m n (matSeries z f)) := by
  have ha := hf z (mem_closedBall_self ((Real.exp_nonneg _).trans hr))
  intro i j
  by_cases hl : j.val ≤ i.val
  · have eqn : (conv m n (matSeries z f)).prodBlock i j =
        (matSeries z f).map (PowerSeries.coeff (i.val - j.val)) := by
      ext; simp [conv, hl]
    rw [eqn, matSeries_coeff ha, tcoeff]
    exact (hullApprox_iteratedDeriv _ hr
      (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb).weaken
        (by gcongr; omega)
  · have eqn : (conv m n (matSeries z f)).prodBlock i j = 0 := by
      ext; simp [conv, hl]
    rw [eqn]
    exact .zero
variable [DecidableEq X]
theorem germJet_translate_block (hf : AnalyticAt ℂ f z) (a : ℂ)
    (i : Fin n) (j : Fin m) :
    (germJet n z f *
        (translateMat n m (z-a) ⊗ₖ (1 : Matrix X X ℂ))).prodBlock i j =
      tcoeff (fun w => (w-a)^j.val • f w) z i := by
  have hu : AnalyticAt ℂ (fun w => (w-a)^j.val) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_pow _
  rw [← matSeries_coeff (hu.fun_smul hf), prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  ext l x
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodBlock_apply, germJet, conv,
    of_apply, translateMat_taylor, smul_eq_mul, map_apply, matSeries_apply]
  rw [taylorSeries_fun_mul hu (hf.op_apply l x), mul_comm,
    ← coeff_mul_range i n _ _ (by intros; omega)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem OnDisk.analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : OnDisk k h z f) : AnalyticAt ℂ f z :=
  hf.diff.differentiableOn.analyticAt (ball_mem_nhds _ (Real.exp_pos _))
variable [DecidableEq Y] {t : ℕ}
theorem Trail.matrix {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix Y X ℂ}
    (hf : Trail k h t z f) (hk : 1 ≤ k) (a : ℂ)
    (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (m : ℕ) :
    Paid (h - 90*k*m)
      ((tau m t z ⊗ₖ (1 : Matrix Y Y ℂ)) * germJet (len m t) (z 0) (f 0) *
          (translateMat (len m t) m (z 0 - a) ⊗ₖ (1 : Matrix X X ℂ)) -
        germJet m (z t) (f t) * (translateMat m m (z t - a) ⊗ₖ (1 : Matrix X X ℂ))) := by
  have hk0 := zero_le_one.trans hk
  rw [Matrix.mul_assoc]
  refine (Paid.blocks (a := h - 91*k*m) ?_).mono ?_
  · intro i j
    rw [prodBlock_sub, prodBlock_mul]
    simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul,
      germJet_translate_block (hf.disk 0 (Nat.zero_le _)).analytic,
      germJet_translate_block (hf.disk _ le_rfl).analytic]
    refine Paid.of_op ?_
    rw [norm_sub_rev]
    refine ((hf.monomial hk a ha j).acc hk m i).trans ?_
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [Real.exp_le_exp]
    nlinarith
  · rw [Fintype.card_fin]
    nlinarith [fee_le (K := ℂ)]
theorem paid_tau {K : Type} [NormedField K] (m t : ℕ) (z : ℕ → K)
    (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    Paid ((5 + 2*h) * len m t) (tau m t z) := by
  refine (Paid.entries (tau_small m t z hh hz)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]
theorem paid_translate {K : Type} [NormedField K] (m n : ℕ)
    {a : K} (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    Paid ((2 + h) * n) (translateMat m n a) := by
  refine (Paid.entries (translateMat_small m n hh ha)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeRank ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix
open scoped Kronecker Polynomial PowerSeries
namespace MatrixApprox.LowRank
variable {K S T U X Y Z : Type*} [Field K] {a b : ℝ}
section
variable [Fintype T] {A B C : Matrix S T K}
theorem sub_symm (h : LowRank a (A - B)) : LowRank a (B - A) := by
  simpa using h.neg
theorem sub_trans (h : LowRank a (A - B)) (k : LowRank b (B - C)) :
    LowRank (a + b) (A - C) := by simpa only [sub_add_sub_cancel] using h.add k
theorem sub_right [Fintype U] (h : LowRank a (A - B)) (C : Matrix T U K) :
    LowRank a (A * C - B * C) := by rw [← Matrix.sub_mul]; exact h.mul_right C
theorem sub_left [Fintype S] (h : LowRank a (A - B)) (C : Matrix X S K) :
    LowRank a (C * A - C * B) := by rw [← Matrix.mul_sub]; exact h.mul_left C
end
theorem squares [Fintype T] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {A : Matrix S T K} {B : Matrix T U K}
    {A' : Matrix X Y K} {B' : Matrix Y Z K}
    {P : Matrix S X K} {Q : Matrix T Y K} {R : Matrix U Z K}
    (h : LowRank a (A * Q - P * A')) (k : LowRank b (B * R - Q * B')) :
    LowRank (a + b) ((A * B) * R - P * (A' * B')) := by
  rw [add_comm a, Matrix.mul_assoc]
  refine (k.sub_left A).sub_trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h.sub_right B'
variable [Fintype T] {n d : ℕ}
theorem high_cols {A : Matrix S (Fin n × T) K}
    (h : ∀ i j, j.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A := by
  let P := fun j : Fin n × T => ¬(j.1.val + d < n)
  refine (of_cols P (fun i j hj => h i j (not_not.mp hj))).mono ?_
  let f : {j // P j} → Fin d × T := fun j => (⟨j.val.1.rev.val, by
    have := j.property
    dsimp only [P] at this
    rw [Fin.val_rev]
    omega⟩, j.val.2)
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Prod.ext
    (Fin.rev_injective (Fin.ext (congrArg (fun x => x.1.val) e))) (by have := congrArg Prod.snd e; exact this))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this
theorem high_rows [Fintype S] {A : Matrix (Fin n × T) S K}
    (h : ∀ i j, i.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A :=
  (high_cols (A := Aᵀ) (fun i j => h j i)).transpose
end MatrixApprox.LowRank
namespace MumfordTate.L
open MatrixApprox
theorem translateMat_eq_shiftMatrix {K : Type} [CommSemiring K] (m n : ℕ) (x : K) :
    translateMat m n x = shiftMatrix m n x :=
  Matrix.ext fun _ _ => translateMat_apply ..
variable {K I J S T : Type} [Field K] [Fintype J] {d : ℕ}
open Polynomial in
theorem lowRank_testPoly {n : ℕ} (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) {M N : Matrix S (Fin n × J) K}
    (h : ∀ U : Matrix J Unit K[X], (∀ i j, (U i j).degree < n) →
      (∀ i j, ((A * U) i j).degree < n) →
      M * packPoly n U = N * packPoly n U) :
    LowRank (d * Fintype.card J) (M - N) := by
  classical
  refine LowRank.high_cols fun i j hj => ?_
  let U : Matrix J Unit K[X] := of fun k _ => if k = j.2 then X^j.1.val else 0
  have col (L : Matrix S (Fin n × J) K) : (L * packPoly n U) i () = L i j := by
    have hw (k : Fin n × J) : packPoly n U k () = if k = j then 1 else 0 := by
      by_cases e : k.2 = j.2 <;>
        simp [packPoly_apply, U, e, Prod.ext_iff, coeff_X_pow, Fin.ext_iff]
    simp [Matrix.mul_apply, hw]
  rw [Matrix.sub_apply, ← col M, ← col N, sub_eq_zero, h U]
  · intro k t
    simp only [U, of_apply]
    split
    · rw [degree_X_pow]; exact Nat.cast_lt.mpr j.1.isLt
    · simp
  intro k t
  simp only [Matrix.mul_apply, U, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_X_pow, add_comm]
  exact (Nat.add_le_add_left (ha k _) _).trans_lt hj
variable [Fintype I]
theorem lowRank_conv_poly (m n : ℕ) (B : Matrix S I K⟦X⟧) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      (conv m n B * conv n n (asSeries A) - conv m n (B * asSeries A)) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, conv_mul_packPoly _ _ hu, conv_mul_packPoly _ _ hu,
    Matrix.mul_assoc, ← asSeries_mul]
  exact conv_mul_packPoly B _ hau
variable [DecidableEq I] [DecidableEq J]
theorem lowRank_shift_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries A) -
        conv m m (asSeries (move x A)) * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K))) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_packPoly _ _ hu, ← asSeries_mul,
    ← packPoly, shiftMatrix_mul_packPoly _ _ _ hau, shiftMatrix_mul_packPoly _ _ _ hu,
    move_mul, packPoly, packPoly, asSeries_mul, conv_mul_pack le_rfl]
theorem lowRank_shift_poly' (m n : ℕ) (x y : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries (move x A)) -
        conv m m (asSeries (move y A)) * (shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix J J K))) := by
  simpa only [move_move, sub_add_cancel] using lowRank_shift_poly (d := d) m n (y - x)
    (move x A) (fun i j => by rw [move_apply, Polynomial.natDegree_taylor]; exact ha i j)
open Curves.Continuation
private theorem lowRank_zeroSteps (m : ℕ) (C : Matrix (Fin m × I) (Fin m × J) K) :
    LowRank 0 (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix I I K)) * C -
      C * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix J J K))) := by
  simp [LowRank.zero]
theorem kronMulOne {R α β γ δ : Type*} [CommSemiring R] [Fintype β]
    [Fintype δ] [DecidableEq δ]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (A * B) ⊗ₖ (1 : Matrix δ δ R) =
      (A ⊗ₖ (1 : Matrix δ δ R)) * (B ⊗ₖ (1 : Matrix δ δ R)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
theorem lowRank_tau_poly (m t : ℕ) (z : ℕ → K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (t * d * (Fintype.card J : ℝ))
      ((tau m t z ⊗ₖ (1 : Matrix I I K)) * conv (len m t) (len m t) (asSeries (move (z 0) A)) -
        conv m m (asSeries (move (z t) A)) * (tau m t z ⊗ₖ (1 : Matrix J J K))) := by
  induction t generalizing z with
  | zero =>
    rw [tau, Nat.cast_zero, zero_mul, zero_mul]
    exact lowRank_zeroSteps m _
  | succ t ih =>
    rw [tau, translateMat_eq_shiftMatrix, kronMulOne, kronMulOne, Nat.cast_succ, add_mul,
      one_mul, add_mul]
    exact (ih (fun i => z (i+1))).squares (lowRank_shift_poly' _ _ _ _ _ ha)
theorem lowRank_trim_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      ((trim m n x ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries A) -
        conv m m (asSeries A) * (trim m n x ⊗ₖ (1 : Matrix J J K))) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  rw [trim, kronMulOne, kronMulOne, two_mul]
  exact h.squares (lowRank_shift_poly m n x A ha)
namespace Tape
variable (t : Tape K) (m i : ℕ)
theorem lowRank_shifts_poly (j : ℕ) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (j * (2 * (d * (Fintype.card J : ℝ))))
      ((t.shifts m i j ⊗ₖ (1 : Matrix I I K)) * conv (t.len m j) (t.len m j) (asSeries A) -
        conv m m (asSeries A) * (t.shifts m i j ⊗ₖ (1 : Matrix J J K))) := by
  induction j with
  | zero =>
    rw [shifts, Nat.cast_zero, zero_mul]
    exact lowRank_zeroSteps m _
  | succ j ih =>
    rw [shifts, kronMulOne, kronMulOne, Nat.cast_succ, add_mul, one_mul]
    exact ih.squares (lowRank_trim_poly _ _ _ _ ha)
variable [Fintype S]
theorem lowRank_sandwich_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank (t.depth * (2 * (d * (Fintype.card J : ℝ))))
      (conv m m (asSeries A) * t.sandwich m i F - t.sandwich m i (asSeries A * F)) := by
  unfold sandwich
  rw [← conv_mul_conv le_rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (t.lowRank_shifts_poly m i _ A ha).sub_symm.sub_right _
omit [DecidableEq I] [DecidableEq J] in
theorem lowRank_sandwich_right [DecidableEq S] (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * (Fintype.card J : ℝ))
      (t.sandwich m i F * conv m m (asSeries A) - t.sandwich m i (F * asSeries A)) := by
  unfold sandwich
  rw [Matrix.mul_assoc]
  exact (lowRank_conv_poly _ _ F A ha).sub_left _
def sandwichAt (x : K) (F : Matrix I J K⟦X⟧) : Matrix (Fin m × I) (Fin m × J) K :=
  (shiftMatrix m m x ⊗ₖ (1 : Matrix I I K)) * t.sandwich m i F * (shiftMatrix m m (-x) ⊗ₖ (1 : Matrix J J K))
variable [DecidableEq S] (x : K)
theorem lowRank_sandwichAt_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank ((1 + t.depth * 2) * (d * (Fintype.card J : ℝ)))
      (conv m m (asSeries (move x A)) * t.sandwichAt m i x F -
        t.sandwichAt m i x (asSeries A * F)) := by
  unfold sandwichAt
  rw [add_mul, one_mul, mul_assoc (t.depth : ℝ), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply LowRank.sub_right
  refine ((lowRank_shift_poly m m x A ha).sub_symm.sub_right _).sub_trans ?_
  rw [Matrix.mul_assoc]
  exact (t.lowRank_sandwich_left m i A ha F).sub_left _
theorem lowRank_sandwichAt_right (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      (t.sandwichAt m i x F * conv m m (asSeries (move x A)) -
        t.sandwichAt m i x (F * asSeries A)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  simp only [sandwichAt, Matrix.mul_assoc]
  rw [two_mul]
  apply LowRank.sub_left
  refine (h.sub_left _).sub_trans ?_
  rw [← Matrix.mul_assoc]
  exact (t.lowRank_sandwich_right m i F A ha).sub_right _
theorem shifts_eq_tau (j : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ j, t.len m k = Curves.Continuation.len m k)
    (hz : ∀ k < j, t.center i k = z (j - k)) :
    shiftMatrix m m (z j) * t.shifts m i j =
      tau m j z * shiftMatrix (Curves.Continuation.len m j) (t.len m j) (z 0) := by
  induction j generalizing z with
  | zero =>
    rw [shifts, tau]
    change shiftMatrix m m (z 0) * (1 : Matrix (Fin m) (Fin m) K) =
      (1 : Matrix (Fin m) (Fin m) K) * shiftMatrix m m (z 0)
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    have e := ih (fun k => z (k+1)) (fun k hk => hlen k (by omega))
      (fun k hk => by rw [hz k (by omega), show j+1-k = j-k+1 by omega])
    rw [shifts, ← Matrix.mul_assoc, e, tau, translateMat_eq_shiftMatrix, hz j (by omega),
      Nat.add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_assoc,
      shiftMatrix_mul_shiftMatrix _ (hlen (j+1) le_rfl).le, sub_add_cancel,
      hlen j (by omega), shiftMatrix_mul_trim]
end Tape
theorem conv_const_shift_zero {R I J : Type} [CommSemiring R] (m n : ℕ)
    (A : Matrix I J R) :
    conv m n (A.map PowerSeries.C) = shiftMatrix m n (0 : R) ⊗ₖ A := by
  ext i j
  simp only [conv, of_apply, map_apply, kroneckerMap_apply, PowerSeries.coeff_C,
    shiftMatrix_zero_apply]
  split_ifs <;> first | omega | simp
theorem conv_one_shift_zero {R I : Type} [CommSemiring R] [DecidableEq I] (m n : ℕ) :
    conv m n (1 : Matrix I I R⟦X⟧) = shiftMatrix m n (0 : R) ⊗ₖ (1 : Matrix I I R) := by
  simpa using conv_const_shift_zero m n (1 : Matrix I I R)
omit [Fintype I] [DecidableEq I] in
theorem conv_mul_shiftMatrix (m n : ℕ) (x : K) (F : Matrix I J K⟦X⟧) :
    conv m m F * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K)) =
      conv m n F * (shiftMatrix n n x ⊗ₖ (1 : Matrix J J K)) := by
  have hs : shiftMatrix m n x = shiftMatrix m n (0 : K) * shiftMatrix n n x := by
    rw [shiftMatrix_mul_shiftMatrix _ le_rfl, zero_add]
  rw [hs, kronMulOne, ← conv_one_shift_zero, ← Matrix.mul_assoc, conv_mul_conv le_rfl,
    Matrix.mul_one]
open Curves in
theorem Tape.sandwichAt_eq_tau (t : Tape K) (m i : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ t.depth, t.len m k = Continuation.len m k)
    (hz : ∀ k < t.depth, t.center i k = z (t.depth - k))
    (h0 : z 0 = 0) (F : Matrix I J K⟦X⟧) :
    t.sandwichAt m i (z t.depth) F =
      (tau m t.depth z ⊗ₖ (1 : Matrix I I K)) * conv (Continuation.len m t.depth) (Continuation.len m t.depth) F *
        (shiftMatrix (Continuation.len m t.depth) m (-z t.depth) ⊗ₖ (1 : Matrix J J K)) := by
  rw [sandwichAt, sandwich, ← Matrix.mul_assoc, ← kronMulOne,
    t.shifts_eq_tau m i _ z hlen hz, h0, hlen _ le_rfl, shiftMatrix_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_shiftMatrix (Continuation.len m t.depth) m]
end MumfordTate.L
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Passage ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L MatrixApprox
open Real (log)
variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}
def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))
lemma mem_disk (z : ℂ) : z ∈ disk k z := mem_closedBall_self (Real.exp_nonneg _)
lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)
def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)
structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k
structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g
variable {S S' : Set (Matrix ι ι ℂ)}
namespace DiskHull
variable {z : ℂ} {f : ℂ → Matrix ι ι ℂ} (hf : DiskHull k m p S z f)
include hf
lemma analytic : AnalyticAt ℂ f z := (hf z (mem_disk _)).1
lemma analyticOnNhd : AnalyticOnNhd ℂ f (closedBall z (exp (-k))) :=
  fun w hw => (hf w hw).1
lemma onDisk : OnDisk k m z f where
  diff := hf.analyticOnNhd.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  bound w hw := (hf w (sphere_subset_closedBall hw)).2.norm_le
lemma paid (hk : 0 ≤ k) (n : ℕ) :
    Paid (m + n*k + n) (germJet n z f) :=
  paid_conv_matSeries n n hk le_rfl hf.analyticOnNhd hf.onDisk.bound
lemma hull (hk : 0 ≤ k) (n : ℕ) :
    BlockHull S (n*k + m + 1) p (germJet n z f) :=
  blockHull_conv hk le_rfl hf.analyticOnNhd (fun w hw =>
    (hf w (sphere_subset_closedBall hw)).2) n n
end DiskHull
variable {z : ℕ → ℂ}
lemma Journey.nonneg (j : Journey k t z) : 0 ≤ k := zero_le_one.trans j.large
lemma Journey.toll (j : Journey k t z) (m : ℕ) :
    Paid (5 * len m t) (tau m t z) := by
  simpa only [mul_zero, add_zero] using paid_tau m t z le_rfl
    (fun i hi => (j.step i hi).trans (Real.exp_le_exp.mpr (by linarith only [j.large])))
namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)
lemma trail (j : Journey k t z) : Trail k m t z a.f where
  disk i hi := (a.disk_f i hi).onDisk
  step := j.step
  germ := a.germ
lemma finish :
    germJet m (z t) a.g * germJet m (z t) (a.f t) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T := by
  rw [← germJet_mul m a.disk_g.analytic (a.disk_f t le_rfl).analytic,
    germJet_congr m (f' := fun _ => T) a.last, germJet_const]
variable [DecidableEq ι]
def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)
lemma low (j : Journey k t z) :
    Paid (-80*k*m)
      (a.eval * (translateMat (len m t) m (z 0 - z t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have h := (a.trail j).matrix j.large (z t) j.size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid j.nonneg m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  exact h'.mono (by nlinarith [j.large])
lemma hull (j : Journey k t z) (hm : 1 ≤ (m : ℝ)) :
    BlockHull S (16*k*len m t) p a.eval := by
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull j.nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull j.nonneg _).left (j.toll m).op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [j.large, Real.log_le_self (Nat.cast_nonneg m)]
lemma lowRank {p' : ℝ} (b : Passage k t m p' z S' T)
    {P : ℂ → Matrix ι ι ℂ} {d : ℕ} (hp : Poly d P)
    (hf : b.f 0 =ᶠ[𝓝 (z 0)] fun w => P w * a.f 0 w)
    (hg : a.g =ᶠ[𝓝 (z t)] fun w => b.g w * P w) :
    LowRank (t * (d : ℝ) * Fintype.card ι) (a.eval - b.eval) := by
  have commute :
      LowRank (t * (d : ℝ) * Fintype.card ι)
        ((tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) * germJet (len m t) (z 0) P -
          germJet m (z t) P * (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    choose c hc heq using fun i j => Poly.iff_eval.mp (hp.entry i j)
    have he : P = fun w => (Matrix.of c).map (Polynomial.eval w) :=
      funext fun w => Matrix.ext fun i j => heq i j w
    rw [he, germJet, germJet, matSeries_poly, matSeries_poly]
    exact lowRank_tau_poly m t z (Matrix.of c) hc
  rw [eval, eval, germJet_congr m hg, germJet_congr _ hf,
    germJet_mul m b.disk_g.analytic (hp.analyticAt _),
    germJet_mul _ (hp.analyticAt _) (a.disk_f 0 (Nat.zero_le _)).analytic]
  simpa only [Matrix.mul_assoc] using
    (commute.sub_symm.sub_left (germJet m (z t) b.g)).sub_right
      (germJet (len m t) (z 0) (a.f 0))
end Passage
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Course ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}
structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z
namespace Course
variable (c : Course R k t z) {i : ℕ}
include c
lemma pos : 0 < R := one_pos.trans_le c.radius
lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])
lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]
lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])
lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)
lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))
lemma journey : Journey k t (fun i => (z i : ℂ)) where
  large := c.large'
  step i hi := by
    rw [← dist_eq_norm, dist_comm]
    exact c.chain.dist_le hi
  size i hi :=
    (norm_sub_le ..).trans ((add_le_add (c.chain.inCore hi).norm_le
      (c.chain.inCore le_rfl).norm_le).trans
        (by linarith [Real.add_one_le_exp k, c.large, c.four, c.pos]))
lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩
variable {s : System A ι}
lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩
def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))
lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]
def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩
lemma rank (g : s.BackwardGauge (4 * R) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw g).eval - (c.localized g).eval) := by
  refine ((c.raw g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)
end Course
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox MumfordTate.L
open Real (log)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m t n : ℕ}
theorem cut_small {d : ℂ} {F : Matrix (Fin m × ι) (Fin n × ι) ℂ}
    {T : Matrix ι ι ℂ} {j : ℝ}
    (h : Paid j (F * (translateMat n m d ⊗ₖ (1 : Matrix ι ι ℂ)) -
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T)) :
    MatSmall j (cut d F.prodSwap - T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [← MatSmall.prodSwap_iff, cut, prodSwap_sub, prodSwap_mul,
    prodSwap_prodSwap, prodSwap_kron, prodSwap_kron]
  exact h.small
variable {R k X : ℝ}
theorem Passage.model {z : ℕ → ℂ} {S S' : Set (Matrix ι ι ℂ)}
    {T : Matrix ι ι ℂ} {r : ℝ}
    (a : Passage k t m (4*X*m) z S' T)
    (b : Passage k t m (4*X*m) z S T)
    (j : Journey k t z) (hm : 1 ≤ (m : ℝ))
    (hx : 1000*k*len m t ≤ X*m)
    (hr : LowRank r (a.eval - b.eval)) :
    HasModel (20*k*len m t) (-2*X*m) r (-40*k*m) S (z 0 - z t) T a.eval.prodSwap := by
  have h1 : (m : ℝ) ≤ k*m := le_mul_of_one_le_left (by positivity) j.large
  have h2 : k*m ≤ k*len m t := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_len ..)) j.nonneg
  have bound :
      16*k*len m t + log (Fintype.card (Fin (len m t))) ≤ 20*k*len m t := by
    rw [Fintype.card_fin]
    nlinarith only [j.large, Real.log_le_self (Nat.cast_nonneg (len m t))]
  obtain ⟨M, hb, hn, he⟩ := (b.hull j hm).approx
  have err : Paid (-2*X*m) (M - b.eval) := by
    rw [norm_sub_rev] at he
    exact (Paid.of_op he).mono (by linarith only [bound, hx, h2, h1, hm])
  have hr' : LowRank r (b.eval - a.eval) := neg_sub a.eval b.eval ▸ hr.neg
  refine ⟨((MatSmall.of_op (a.hull j hm).norm_le).mono bound).prodSwap,
    (cut_small (a.low j)).mono (by linarith only [h1, hm]),
    M.prodSwap, mem_allowed_iff.mpr (fun i l => (hb i l).mem_span),
    ((MatSmall.of_op hn).mono bound).prodSwap, ?_,
    (Near.of_corrected err.small hr').symm.prodSwap⟩
  have test := paid_translate (len m t) m j.nonneg (j.size _ (Nat.zero_le _))
  have htest : -2*X*m + (2+k)*m ≤ -80*k*m := by linarith only [hx, h2, h1, hm]
  have acc := ((err.mul (test.kron_one ι)).mono htest).add (b.low j)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at acc
  exact (cut_small acc).mono (by linarith only [h1, hm, fee_le (K := ℂ)])
theorem prodSwap_conv {K I J : Type} [Semiring K] (m : ℕ) (F : Matrix I J (PowerSeries K)) :
    (conv m m F).prodSwap = jetMat m F :=
  Matrix.ext fun i j => (jetMat_apply m F i j).symm
variable {A : Finset ℂ} {s : System A ι} {z : ℕ → U A}
theorem Course.raw_eval (c : Course R k t z)
    (g : s.BackwardGauge (4 * R) X t m (z t)) :
    (c.raw g).eval.prodSwap = s.full m t z := by
  simp only [Passage.eval, raw, s.along_zero, germJet, prodSwap_mul, prodSwap_kron, prodSwap_conv]
  rfl
end
theorem ContinuationClaim.assemblyStep [KernelClaim] : ContinuationClaim := by
  intro R k0 hR hk0
  let k := max k0 (overhead (4 * R))
  have hk : 1 ≤ k := hk0.trans (le_max_left ..)
  refine ⟨exp (-1000*k), Real.exp_pos _, fun t => ?_⟩
  have ht : 1 ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
  refine ⟨20*k*2^t + 4, by nlinarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * overhead (4 * R) * (t + 1)),
    eventually_ge_atTop (1000*k*2^t), eventually_ge_atTop (4 : ℝ)]
      with X hlarge hprec hx
  intro m hm A hg ι ι' ι'' _ _ _ _ s z hz a b hd hs ha hb
  have huge : 1 ≤ X^20 := one_le_pow₀ (by linarith only [hx])
  have control : s.Control (exp (X^20)) (2 * (m / X^20)) := by
    intro x y h
    rw [two_mul, Real.exp_add]
    exact (hs h).op.trans (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))
  have hle : R ≤ 4 * R := by linarith only [hR]
  obtain ⟨g⟩ := s.exists_backwardGauge (hg.mono hle)
    ((hz.inCore le_rfl).mono hg.pos hle) hlarge hm control
  have c : Course R k t z := ⟨hg.one_le, le_max_right .., hz⟩
  have hl : (len m t : ℝ) = 2^t * m := by rw [len_eq]; push_cast; rfl
  have modeled := (c.raw g).model (c.localized g) c.journey (huge.trans hm)
    (by rw [hl, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hprec (by positivity))
    (c.rank g)
  rw [c.raw_eval] at modeled
  have overhead_le :
      m / X^20 + m / X^20 + log (Fintype.card ι) + log (Fintype.card ι) ≤ 4 * m := by
    have hf : m / X^20 ≤ m := div_le_self (by positivity) huge
    have hlog : log (Fintype.card ι) ≤ m := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h|h
      · rw [← h, Real.log_zero]; exact Nat.cast_nonneg _
      exact ((Real.log_le_iff_le_exp h).mpr hd).trans hf
    linarith only [hf, hlog]
  refine (modeled.transform ha hb overhead_le ?_).mono ?_ ?_ le_rfl ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rw [hl, add_mul, ← mul_assoc]
  · linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)]
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hk, show k0 ≤ k from le_max_left ..]
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Carrier ===
section
noncomputable section
open Set Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}
section
namespace GridPoint
variable {D H : ℕ}
lemma exists_near (z : ℂ) (hD : 0 < D) (hH : ‖z‖ * D + 1 ≤ (H : ℝ)) :
    ∃ w, GridPoint D H w ∧ dist z w ≤ 1 / D := by
  let t := z * D
  have ht : ‖t‖ + 1 ≤ (H : ℝ) := by simpa [t] using hH
  have hr (a : ℝ) (ha : |a| ≤ ‖t‖) : |round a| ≤ (H : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (round a : ℝ) a
    rw [abs_sub_comm (round a : ℝ)] at h
    have : |(round a : ℝ)| ≤ (H : ℝ) := by linarith [abs_sub_round a]
    exact_mod_cast this
  let w : ℂ := ↑(round t.re) + ↑(round t.im) * Complex.I
  refine ⟨w / D, ⟨_, _, hr _ (Complex.abs_re_le_norm t),
    hr _ (Complex.abs_im_le_norm t), rfl⟩, ?_⟩
  have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : z - w / D = (t - w) / D := by rw [sub_div, mul_div_cancel_right₀ z hne]
  rw [dist_eq_norm, he, norm_div, Complex.norm_natCast]
  gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (abs_sub_round t.re) (abs_sub_round t.im)
  rw [add_halves] at h
  simpa [w] using h
def points (D H : ℕ) : Finset ℂ :=
  let s := Finset.Icc (-(H : ℤ)) (H : ℤ)
  (s ×ˢ s).image fun p => (↑p.1 + ↑p.2 * Complex.I) / ↑D
@[simp] lemma mem_points (z : ℂ) : z ∈ points D H ↔ GridPoint D H z := by
  simp only [points, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_Icc, ← abs_le, GridPoint, and_assoc]
  simp_rw [eq_comm (b := z)]
lemma card_points (D H : ℕ) :
    (points D H).card ≤ (2 * H + 1) ^ 2 := by
  have h : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    have h := Int.card_Icc_of_le (-(H : ℤ)) (H : ℤ) (by omega)
    omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, h, pow_two]
end GridPoint
variable {V : U A → Prop} {E : U A → U A → Prop}
lemma Link.subdivide (hn : 0 < n) (hd : segment ℝ (x : ℂ) y ⊆ U A)
    (hv : ∀ u : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y → V u)
    (he : ∀ u v : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y →
      (v : ℂ) ∈ segment ℝ (x : ℂ) y → dist u v ≤ dist x y / n → E u v) :
    Link V E n (direct x y) := by
  let γ := segPathRep x y hd
  have hγ (a) : (γ a : ℂ) ∈ segment ℝ (x : ℂ) y := segPathRep_mem ..
  have h : Link V E n (direct x (γ 1)) := by
    refine iterate_unit (fun k t => Link V E k (direct x (γ t))) hn ?_ ?_
    · rw [γ.source, direct_refl]
      exact Link.refl
    · intro k _ a b _ hab hk
      have h : dist (γ a) (γ b) ≤ dist x y / n := by
        rw [Subtype.dist_eq, segPathRep_apply, segPathRep_apply, Path.segment_apply,
          Path.segment_apply, dist_lineMap_lineMap]
        change dist a b * dist x y ≤ dist x y / n
        exact (mul_le_mul_of_nonneg_right hab dist_nonneg).trans_eq (by ring)
      rw [← direct_trans (convex_segment ..) hd (left_mem_segment ..) (hγ a) (hγ b)]
      exact hk.step (fun _ => hv _ (hγ a)) (he _ _ (hγ a) (hγ b) h)
  rwa [γ.target] at h
lemma Link.snap (hp : Link V E n p) (hx : V x) (hy : V y)
    {W : U A → Prop} {F : U A → U A → Prop} (f : U A → U A)
    (hv : ∀ x, V x → W (f x))
    (he : ∀ x y, E x y →
      F (f x) (f y) ∧ (direct x y).trans (direct y (f y)) =
        (direct x (f x)).trans (direct (f x) (f y)))
    (hx' : F x (f x)) (hy' : F (f y) y) :
    Link W F (n + 2) p := by
  have h : Link W F (n + 1) (p.trans (direct y (f y))) := by
    clear hy hy'
    induction hp with
    | refl => rw [refl_trans]; exact .one hx'
    | @step n y z p hp hy e ih =>
      obtain ⟨h, heq⟩ := he _ _ e
      have hy : V y := by
        cases hp with
        | refl => exact hx
        | step => exact hy (Nat.zero_lt_succ _)
      rw [trans_assoc, heq, ← trans_assoc]
      exact ih.step (fun _ => hv _ hy) h
  have h' := h.step (fun _ => hv _ hy) hy'
  rwa [trans_assoc, ← direct_symm y (f y), trans_symm, trans_refl] at h'
variable {ε : ℝ}
private def narrow (A : Finset ℂ) (R ε : ℝ) (x y : U A) : Prop :=
  InCore (2 * R) x ∧ InCore (2 * R) y ∧ dist x y ≤ ε / 50
private lemma Short.narrowLink (hp : Short R n p) (hR : 0 < R) (hε : 0 < ε) :
    Link (InCore (2 * R)) (narrow A R ε) (n * ⌈100 * R / ε⌉₊) p := by
  let m := ⌈100 * R / ε⌉₊
  have hm : 0 < m := by unfold m; positivity
  have hm' : 100 * R ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  induction hp with
  | refl => rw [zero_mul]; exact .refl
  | @step n y z _ _ e ih =>
    rw [Nat.succ_mul]
    have hd : dist y z ≤ 2 * R := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith [e.source.norm_le, e.target.norm_le])
    have hd' : dist y z / m ≤ ε / 50 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      linarith
    refine ih.trans (Link.subdivide hm e.segment_subset (fun _ => e.segment_core) ?_)
      (e.segment_core (left_mem_segment ..))
    exact fun _ _ hu hv huv => ⟨e.segment_core hu, e.segment_core hv, huv.trans hd'⟩
lemma Short.refine_net (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R)
    (h : ∀ x : U A, InCore (2 * R) x → ∃ y, V y ∧ dist x y ≤ ε / 100) :
    Link V (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  choose! f hf hfd using h
  have hr : 0 < R := by linarith
  have he (u) (hu : InCore (2 * R) u) : Edge (4 * R) u (f u) := by
    rw [show 4 * R = 2 * (2 * R) by ring]
    apply Edge.of_close hu (by linarith)
    rw [mul_comm 2 R, ← div_div]
    linarith [hfd u hu]
  have hx := hp.source.mono hr (show R ≤ 2 * R by linarith)
  have hy := hp.target.mono hr (show R ≤ 2 * R by linarith)
  refine (hp.narrowLink hr hε).snap hx hy f hf ?_ ⟨he _ hx, by linarith [hfd x hx]⟩
    ⟨(he _ hy).symm, by rw [dist_comm]; linarith [hfd y hy]⟩
  rintro u v ⟨hu, hv, hd⟩
  have hd' : dist (f u) (f v) ≤ ε / 25 := by
    linarith [dist_triangle (f u) u (f v), dist_triangle u v (f v),
      hfd u hu, hfd v hv, dist_comm u (f u)]
  have e : Edge (2 * R) u v := .of_dist hu hv (by
    rw [mul_comm 2 R, ← div_div]; linarith)
  have e' : Edge (4 * R) (f u) (f v) :=
    .of_dist (he _ hu).target (he _ hv).target (by
      rw [mul_comm 4 R, ← div_div]; linarith)
  exact ⟨⟨e', by linarith⟩,
    (e.direct_trans (he _ hv)).trans ((he _ hu).direct_trans e').symm⟩
lemma Short.refine (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R) :
    Link (fun x => GridPoint ⌈100 / ε⌉₊ ⌈500 * R / ε⌉₊ x)
      (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  refine hp.refine_net hR hε hεR ?_
  intro z hz
  let D := ⌈100 / ε⌉₊
  have hD : 0 < D := by unfold D; positivity
  have hε' : ε ≤ 1 := hεR.trans (one_div_le_one_div_of_le one_pos hR |>.trans (by norm_num))
  have hlo : 100 ≤ ε * D := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  have hhi : (D : ℝ) ≤ 200 / ε := calc
    _ ≤ 100 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
  have hz' : ‖(z : ℂ)‖ * D + 1 ≤ 500 * R / ε := calc
    _ ≤ 2 * R * (200 / ε) + 1 := by gcongr; exact hz.norm_le
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
      linarith
  obtain ⟨w, hw, hd⟩ := GridPoint.exists_near z hD (hz'.trans (Nat.le_ceil _))
  have hd' : dist (z : ℂ) w ≤ ε / 100 :=
    hd.trans ((div_le_iff₀ (Nat.cast_pos.mpr hD)).mpr (by linarith))
  have hw' : w ∈ U A := by
    apply hz.ball_subset
    rw [Metric.mem_ball', mul_comm 2 R, ← div_div]
    linarith
  exact ⟨⟨w, hw'⟩, hw, hd'⟩
end
namespace CarrierProof
open AffineMap
private def rad (s : ℝ) (a z : ℂ) : ℂ :=
  lineMap a z (s / dist z a)
variable {s : ℝ} {a u v : ℂ}
private lemma rad_dist (hs : 0 ≤ s) (hu : 0 < dist u a) :
    dist (rad s a u) a = s := by
  rw [rad, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    dist_comm a, div_mul_cancel₀ _ hu.ne']
private lemma abs_mul_of_nonneg_right (b : ℝ) (hs : 0 ≤ s) :
    |b * s| = |b| * s := by rw [abs_mul, abs_of_nonneg hs]
private lemma rad_move (s) (hu : 0 < dist u a) :
    dist u (rad s a u) = |dist u a - s| := by
  rw [rad, dist_right_lineMap, Real.norm_eq_abs, dist_comm a,
    ← abs_mul_of_nonneg_right _ hu.le, sub_mul, one_mul, div_mul_cancel₀ _ hu.ne']
private lemma rad_pair (hs : 0 ≤ s) (hu : 0 < dist u a)
    (h : dist u v ≤ dist u a / 20) :
    dist (rad s a u) (rad s a v) ≤ s / 10 := by
  have hv : 0 < dist v a := by linarith [dist_triangle u v a]
  let t := s / dist u a
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * dist u a = s := div_mul_cancel₀ _ hu.ne'
  have huv : t * dist u v ≤ s / 20 := by
    simpa only [← mul_div_assoc, ht'] using mul_le_mul_of_nonneg_left h ht
  have h₁ : dist (lineMap a u t) (lineMap a v t) = t * dist u v := by
    rw [lineMap_apply_module, lineMap_apply_module, dist_add_left,
      dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]
  have h₂ : dist (lineMap a v t) (rad s a v) = t * |dist v a - dist u a| := by
    rw [rad, dist_lineMap_lineMap, Real.dist_eq, dist_comm a,
      ← abs_mul_of_nonneg_right _ hv.le, sub_mul, div_mul_cancel₀ _ hv.ne',
      ← ht', ← mul_sub, abs_mul, abs_of_nonneg ht]
  refine (dist_triangle _ (lineMap a v t) _).trans ?_
  rw [show rad s a u = lineMap a u t from rfl, h₁, h₂, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_dist_sub_le u v a) ht]
private lemma tr (u v w : ℂ) : dist u w ≤ dist u v + dist v w := dist_triangle u v w
private lemma tl (u v w : ℂ) : dist u w ≤ dist v u + dist v w := dist_triangle_left u w v
private lemma tt (u v w : ℂ) : dist u w ≤ dist u v + dist w v := dist_triangle_right u w v
private lemma gap (u v : ℂ) : ‖u‖ ≤ dist u v + ‖v‖ := by simpa using tr u v 0
private lemma gap' (u v : ℂ) : ‖v‖ ≤ dist u v + ‖u‖ := by rw [dist_comm]; exact gap v u
private structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ ((R) * 19 / 20)
  dist_ge (a : ℂ) : a ∈ A → (1 / (R) * 21 / 20) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) →
    u = rad (1 / (R) * 21 / 20) a x
  far : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ → u = rad ((R) * 19 / 20) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10
private lemma exists_clip (g : Geometry A R) (x : U A) :
    ∃ u, Clip R x u := by
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  by_cases hf : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖
  · have h0 : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
    let u := rad ((R) * 19 / 20) 0 x
    have hu : ‖u‖ = ((R) * 19 / 20) := by rw [← dist_zero_right]; exact rad_dist (by linarith) h0
    refine ⟨u, hu.le, ?_, ?_, fun _ => rfl, ?_⟩
    · intro a ha
      linarith [gap u a, g.norm_le ha]
    · intro a ha hd
      exfalso
      linarith [gap x a, g.norm_le ha]
    · intro hx a ha
      unfold u
      rw [rad_move _ h0, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hf)]
      linarith [gap x a, g.norm_le ha, hx.norm_le]
  by_cases h : ∃ a ∈ A, dist (x : ℂ) a ≤ (1 / (R) * 21 / 20)
  · obtain ⟨a, ha, hd⟩ := h
    have hp := dist_pos_puncture x ha
    let u := rad (1 / (R) * 21 / 20) a x
    have hu : dist u a = (1 / (R) * 21 / 20) := rad_dist (by linarith) hp
    have hu' : ‖u‖ ≤ ((R) * 19 / 20) := by linarith [gap u a, g.norm_le ha]
    have hs (b) (hb : b ∈ A) (hne : a ≠ b) : 4 * (1 / R) ≤ dist a b := by
      rw [← mul_div_assoc, mul_one]
      exact g.sep ha hb hne
    refine ⟨u, hu', ?_, ?_, fun h => (hf h).elim, ?_⟩
    · intro b hb
      by_cases h : a = b
      · subst b; exact hu.ge
      · linarith [hs b hb h, tl a u b]
    · intro b hb hd'
      have he : a = b := by
        by_contra h
        linarith [hs b hb h, tl a x b]
      rw [← he]
    · intro hx b hb
      unfold u
      rw [rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith [hx.le_dist ha, hx.le_dist hb]
  · push Not at h
    refine ⟨x, le_of_not_ge hf, fun a ha => (h a ha).le, ?_, fun h => (hf h).elim, ?_⟩
    · exact fun a ha hd => ((h a ha).not_ge hd).elim
    · intro hx a ha; rw [dist_self]; positivity
private structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt
private lemma exists_mark (g : Geometry A R) (x : U A) :
    Nonempty (Mark R x) := by
  obtain ⟨c, hc⟩ := exists_clip g x
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  have h2 : 100 ≤ R ^ 2 := hr.trans (le_self_pow₀ g.one_le (by decide))
  have h3 : (⌈R ^ 3⌉₊ : ℝ) ≤ 2 * (R ^ 3) :=
    (Nat.ceil_lt_add_one (pow_nonneg g.pos.le 3)).le.trans
      (by linarith [one_le_pow₀ (n := 3) g.one_le])
  have h4 : 1 ≤ R ^ 4 := one_le_pow₀ g.one_le
  have hb : ‖c‖ * (⌈R ^ 3⌉₊ : ℝ) + 1 ≤ R ^ 5 := calc
    _ ≤ R * (2 * (R ^ 3)) + 1 := by gcongr; linarith [hc.norm]
    _ ≤ R ^ 4 * 3 := by linarith
    _ ≤ _ := by rw [pow_succ _ 4]; gcongr; linarith
  have hr' := g.pos
  obtain ⟨z, hz, hd⟩ := GridPoint.exists_near c (by positivity) (hb.trans (Nat.le_ceil _))
  have hd' : dist c z ≤ 1 / R / 100 := by
    rw [div_div]
    have h : R * 100 ≤ R ^ 3 := by rw [pow_succ, mul_comm _ R]; gcongr
    exact hd.trans (one_div_le_one_div_of_le (by positivity) (h.trans (Nat.le_ceil _)))
  have hn : ‖z‖ ≤ R := by
    linarith only [hr, hi', gap' c z, hc.norm, hd']
  have hs (a) (ha : a ∈ A) : 1 / R ≤ dist z a := by
    linarith only [tr c z a, hc.dist_ge a ha, hd', hi]
  exact ⟨⟨⟨z, mem_U_of_separated hr' hs⟩, hz, c, hc, hd', hn, fun {_} => hs _⟩⟩
private lemma edge_of_left (hx : InCore R x) (hy : InCore R y)
    (h : ∀ a ∈ A, dist (x : ℂ) y ≤ dist (x : ℂ) a / 3) :
    Edge R x y := by
  refine ⟨hx, hy, ?_, ?_⟩
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, dist_pos_puncture x ha]
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, tr x y a]
private lemma Mark.close (M : Mark R x) (hx : InCore R x) (ha : a ∈ A) :
    dist (x : ℂ) M.pt ≤ dist (x : ℂ) a / 9 := by
  linarith [tr x M.c M.pt, M.clip.close hx a ha, M.snap, hx.le_dist ha, dist_pos_puncture x ha]
private lemma Mark.edge (M : Mark R x) (hx : InCore R x) :
    Edge R x M.pt :=
  edge_of_left hx M.core fun _ ha => by linarith [M.close hx ha, dist_pos_puncture x ha]
private structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32
private lemma Tiny.symm (h : Tiny x y) : Tiny y x :=
  ⟨fun ha => (dist_comm ..).trans_le (h.right ha),
    fun ha => (dist_comm ..).trans_le (h.left ha)⟩
private structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s
private lemma Square.symm {M : Mark R x} {N : Mark R y} (h : Square M N) :
    Square N M := by
  obtain ⟨s, hs, hU, hx, hy, hM, hN⟩ := h.hull
  exact ⟨h.edge.symm, s, hs, hU, hy, hx, hN, hM⟩
private lemma Tiny.mem (h : Tiny x y) : (y : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => by linarith [h.left ha, dist_pos_puncture x ha]
private lemma square_core (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (hx : InCore R x) (hy : InCore R y) : Square M N := by
  have hN (a) (ha : a ∈ A) : dist (x : ℂ) N.pt ≤ dist (x : ℂ) a / 6 := by
    linarith [tr x y N.pt, h.left ha, N.close hy ha, tl y x a, dist_pos_puncture x ha]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, (M.edge hx).mem_bubble, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith [tl M.pt x N.pt, M.close hx ha, hN a ha, tr x M.pt a, dist_pos_puncture x ha]
  · intro a ha; linarith [hN a ha, dist_pos_puncture x ha]
private lemma square_hole (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (ha : a ∈ A) (hx : dist (x : ℂ) a < 1 / R) : Square M N := by
  have hp := dist_pos_puncture x ha
  have hx' : dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith
  have hy' : dist (y : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith [h.left ha, tl y x a]
  have hd : dist M.c N.c ≤ (1 / (R) * 21 / 20) / 10 := by
    rw [M.clip.hole a ha hx', N.clip.hole a ha hy']
    exact rad_pair (by linarith) hp (by linarith [h.left ha])
  have hxmov : dist (x : ℂ) M.c = (1 / (R) * 21 / 20) - dist (x : ℂ) a := by
    rw [M.clip.hole a ha hx', rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  have hp' := hp.trans hx
  have hN : dist M.c N.pt ≤ (1 / R) / 8 := by
    linarith only [hp', hd, N.snap, tr M.c N.c N.pt]
  have e : Edge R M.pt N.pt := .of_dist M.core N.core (by
    rw [Subtype.dist_eq]
    linarith only [hp', tl M.pt M.c N.pt, M.snap, hN])
  refine ⟨e, _, convex_ball M.c (1 / (R) * 21 / 20), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz h => (M.clip.dist_ge z h).not_gt (Metric.mem_ball'.mp hz)
  · rw [Metric.mem_ball, hxmov]; linarith only [hp]
  · rw [Metric.mem_ball]
    linarith only [tl y x M.c, hxmov, hp, h.left ha]
  · rw [Metric.mem_ball']; linarith only [M.snap, hp']
  · rw [Metric.mem_ball']; linarith only [hN, hp']
private lemma square_far (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (g : Geometry A R) (hne : A.Nonempty) (hx : R < ‖(x : ℂ)‖) :
    Square M N := by
  have hr := g.large
  have hs : (1 / R) / 100 ≤ R / 100 := by
    linarith [one_div_le_one_div_of_le one_pos g.one_le]
  have hp : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
  have hxy : dist (x : ℂ) y ≤ ‖(x : ℂ)‖ / 20 := by
    obtain ⟨a, ha⟩ := hne
    have ht := tt x 0 a
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [h.left ha, g.norm_le ha]
  have hx' : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ := by linarith
  have hy' : ((R) * 19 / 20) ≤ ‖(y : ℂ)‖ := by linarith [gap x y]
  have hd : dist M.c N.c ≤ ((R) * 19 / 20) / 10 := by
    rw [M.clip.far hx', N.clip.far hy']
    exact rad_pair (by linarith) hp (by rwa [dist_zero_right])
  have hxmov : dist (x : ℂ) M.c = ‖(x : ℂ)‖ - ((R) * 19 / 20) := by
    rw [M.clip.far hx', rad_move _ hp, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hx')]
  have he : dist (M.pt : ℂ) N.pt ≤ R / 8 := by
    linarith only [tl M.pt M.c N.pt, tr M.c N.c N.pt, M.snap, N.snap, hr, hs, hd]
  have hM (a) (ha : a ∈ A) : dist (x : ℂ) M.pt ≤ dist (x : ℂ) a - R / 2 := by
    linarith only [tr x M.c M.pt, M.snap, hxmov, gap x a, g.norm_le ha, hr, hs]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, mem_bubble.mpr ?_, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith only [he, tr x M.pt a, hM a ha, hr]
  · intro a ha; linarith only [hM a ha, hr]
  · intro a ha; linarith only [tr x M.pt N.pt, hM a ha, he, hr]
private lemma square (g : Geometry A R) (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
    Square M N := by
  by_cases hne : A.Nonempty
  · have half {x y : U A} (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
        InCore R x ∨ Square M N := by
      by_cases hf : R < ‖(x : ℂ)‖
      · exact .inr (square_far M N h g hne hf)
      by_cases hh : ∃ a ∈ A, dist (x : ℂ) a < 1 / R
      · obtain ⟨_, ha, hx⟩ := hh
        exact .inr (square_hole M N h ha hx)
      exact .inl ⟨not_lt.mp hf, fun ha => not_lt.mp fun hx => hh ⟨_, ha, hx⟩⟩
    exact (half M N h).elim (fun hx =>
      (half N M h.symm).elim (square_core M N h hx) Square.symm) id
  · exact ⟨edge_of_left M.core N.core (fun a ha => (hne ⟨a, ha⟩).elim),
      univ, convex_univ, fun z _ hz => hne ⟨z, hz⟩, trivial, trivial, trivial, trivial⟩
private lemma Square.eq_direct {M : Mark R x} {N : Mark R y} (h : Square M N) :
    (direct M.pt x).trans ((direct x y).trans (direct y N.pt)) = direct M.pt N.pt := by
  obtain ⟨_, hs, hU, hx, hy, hM, hN⟩ := h.hull
  rw [direct_trans hs hU hx hy hN, direct_trans hs hU hM hx hN]
private lemma tiny_link (e : Edge R x y) :
    Link (fun _ => True) Tiny 32 (direct x y) := by
  have hmargin (u : U A) (hu : (u : ℂ) ∈ segment ℝ (x : ℂ) y)
      (a) (ha : a ∈ A) : dist x y ≤ dist (u : ℂ) a := by
    have hd : dist (x : ℂ) u ≤ dist x y :=
      Metric.mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall'.mpr le_rfl) hu)
    linarith [e.left ha, tr x u a]
  refine Link.subdivide (by decide) e.segment_subset (by simp) ?_
  intro u v hu hv hd
  norm_num at hd
  exact ⟨fun ha => hd.trans (by gcongr; exact hmargin u hu _ ha),
    fun ha => hd.trans (by gcongr; exact hmargin v hv _ ha)⟩
private lemma stable {X : Type*} (s : Finset X) (P : ℕ → X → Prop)
    (hstep : ∀ n, ∀ x ∈ s, P n x → P (n + 1) x) :
    ∃ n ≤ s.card, ∀ x ∈ s, P (n + 1) x → P n x := by
  classical
  by_contra! h
  have hlo (n : ℕ) (hn : n ≤ s.card + 1) : n ≤ (s.filter (P n)).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨x, hx, hx', hx''⟩ := h n (by omega)
      refine Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨?_, ?_⟩)
      · intro y hy
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy, hstep n y hy hy'⟩
      · exact fun hh => hx'' (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hx, hx'⟩))).2
  exact Nat.not_succ_le_self _ ((hlo _ le_rfl).trans (Finset.card_filter_le ..))
private lemma tiny_induction (P : U A → Prop) (hx : P x)
    (hstep : ∀ x y, Tiny x y → P x → P y) :
    ∀ y, P y := by
  have hlink {x y : U A} {n : ℕ} {p : πpath x y}
      (h : Link (fun _ => True) Tiny n p) (h₀ : P x) : P y := by
    induction h with
    | refl => exact h₀
    | step _ _ h ih => exact hstep _ _ h ih
  have hshort {y : U A} {p : πpath x y} {R : ℝ} {n : ℕ} (h : Short R n p) : P y := by
    induction h with
    | refl => exact hx
    | step _ e ih => exact hlink (tiny_link e) ih
  intro y
  obtain ⟨_, _, _, h⟩ := exists_short (direct x y)
  exact hshort h
variable {b : U A}
private lemma marker_nodes (g : Geometry A R) (M : ∀ x : U A, Mark R x) :
    ∃ s : Finset (U A), (s.card : ℝ) ≤ R ^ 12 ∧
      ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y := by
  classical
  let t := GridPoint.points ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊
  let s := (t.image (toU A)).filter fun y => ∃ x, (M x).pt = y
  refine ⟨s, ?_, ?_⟩
  · have h : s.card ≤ (2 * ⌈R ^ 5⌉₊ + 1) ^ 2 :=
      (Finset.card_filter_le ..).trans
        (Finset.card_image_le.trans (GridPoint.card_points ..))
    have h' : 2 * (⌈R ^ 5⌉₊ : ℝ) + 1 ≤ R ^ 6 := calc
      _ ≤ R ^ 5 * 5 := by
        linarith [Nat.ceil_lt_add_one (pow_nonneg g.pos.le 5),
          one_le_pow₀ (n := 5) g.one_le]
      _ ≤ _ := by
        rw [pow_succ _ 5]
        exact mul_le_mul_of_nonneg_left (by linarith [g.large]) (pow_nonneg g.pos.le _)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    push_cast
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (pow_mul R 6 2).symm
  · intro y
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨_, (GridPoint.mem_points _).mpr (M x).grid, toU_coe _⟩
private lemma stems (g : Geometry A R) (hb : InCore R b) (M : ∀ x : U A, Mark R x)
    (s : Finset (U A)) (hs : ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y) :
    ∃ n ≤ s.card + 1, ∃ j : ∀ y, πpath b y,
      j (M b).pt = direct b (M b).pt ∧ ∀ y ∈ s, Link (Vertex R b) (Edge R) n (j y) := by
  classical
  let P (n : ℕ) (y : U A) :=
    ∃ p : πpath b y, Link (Vertex R b) (Edge R) (n + 1) p
  have hstep : ∀ n, ∀ y ∈ s, P n y → P (n + 1) y := by
    intro n y hy
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    rintro ⟨_, hp⟩
    exact ⟨_, hp.step (fun _ => .inr (M x).grid) (.refl (M x).core)⟩
  obtain ⟨n, hn, hstab⟩ := stable s P hstep
  have hbase : Link (Vertex R b) (Edge R) (n + 1) (direct b (M b).pt) :=
    (Link.one ((M b).edge hb)).mono_length (Nat.succ_pos n) (.inr (M b).grid) (.refl (M b).core)
  have hreach : ∀ x, P n (M x).pt := by
    refine tiny_induction _ (x := b) ⟨_, hbase⟩ ?_
    rintro x y h ⟨_, hp⟩
    exact hstab _ ((hs _).mpr ⟨y, rfl⟩)
      ⟨_, hp.step (fun _ => .inr (M x).grid) (square g (M x) (M y) h).edge⟩
  have hj (y : U A) : ∃ p : πpath b y, (y = (M b).pt → p = direct b y) ∧
      (y ∈ s → Link (Vertex R b) (Edge R) (n + 1) p) := by
    by_cases he : y = (M b).pt
    · subst y; exact ⟨_, fun _ => rfl, fun _ => hbase⟩
    by_cases hy : y ∈ s
    · obtain ⟨x, rfl⟩ := (hs y).mp hy
      obtain ⟨p, hp⟩ := hreach x
      exact ⟨p, fun h => (he h).elim, fun _ => hp⟩
    exact ⟨direct b y, fun _ => rfl, fun h => (hy h).elim⟩
  choose j h₁ h₂ using hj
  exact ⟨n + 1, by omega, j, h₁ _ rfl, h₂⟩
private lemma reverse {x y : U A} {p : πpath x y}
    (h : Link (Vertex R b) (Edge R) n p) :
    Link (Vertex R b) (Edge R) n p.symm :=
  h.symm (fun _ _ => Edge.symm)
private lemma pad {x : U A} {p : πpath b x}
    (h : Link (Vertex R b) (Edge R) n p) (hb : InCore R b) (hn : n ≤ m) :
    Link (Vertex R b) (Edge R) m p := by
  rw [← πpath.symm_symm p]
  exact reverse ((reverse h).mono_length hn (.inl rfl) (.refl hb))
private lemma of_alphabet (g : Geometry A R) (hb : InCore R b)
    (L : Finset (πpath b b)) (k : ∀ x, πpath b x)
    (hcard : (L.card : ℝ) ≤ R ^ 24) (hsymm : ∀ p ∈ L, p.symm ∈ L)
    (hgrid : ∀ p ∈ L, Link (Vertex R b) (Edge R) n p) (hn : 32 * n ≤ ⌈R ^ 30⌉₊)
    (hk : k b = .refl b)
    (hkgrid : ∀ x, InCore R x → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (k x))
    (ht : ∀ x y, Tiny x y → rebase k (direct x y) ∈ L) :
    Nonempty (Carrier R b) := by
  obtain ⟨t, ht'⟩ : ∃ t : ℕ, t = 32 := ⟨_, rfl⟩
  rw [← ht'] at hn
  refine ⟨{
    geometry := g
    base := hb
    letters := words L t
    card_letters := ?_
    letter_grid := ?_
    symm_mem := words_symm (n := t) (L := L) hsymm
    spoke := k
    spoke_grid := hkgrid _
    spoke_base := hk
    edge := fun e =>
      (show Link (fun _ => True) Tiny t (direct _ _) from ht'.symm ▸ tiny_link e).rebase_words k ht
  }⟩
  · calc
      _ ≤ (L.card : ℝ) ^ t := by exact_mod_cast card_words L t
      _ ≤ (R ^ 24) ^ t := pow_le_pow_left₀ (by positivity) hcard t
      _ ≤ _ := by rw [← pow_mul, ht']; exact pow_le_pow_right₀ g.one_le (by decide)
  · intro p hp
    refine pad ?_ hb hn
    refine words_induction (P := fun m => Link (Vertex R b) (Edge R) (m * n)) ?_ ?_ hp
    · rw [zero_mul]; exact Link.refl
    · intro m p hp q hq
      rw [Nat.succ_mul]
      exact hp.trans (hgrid q hq) (.inl rfl)
private lemma exists_carrier (g : Geometry A R) (hb : InCore R b) :
    Nonempty (Carrier R b) := by
  classical
  let M (x) := (exists_mark g x).some
  obtain ⟨s, hcard, hs⟩ := marker_nodes g M
  have hM (x) : (M x).pt ∈ s := (hs _).mpr ⟨x, rfl⟩
  have hv (y) (hy : y ∈ s) : Vertex R b y := by
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    exact .inr (M x).grid
  obtain ⟨n, hn, j, hj₀, hj⟩ := stems g hb M s hs
  have hlen : 32 * (n + 1 + n) ≤ ⌈R ^ 30⌉₊ := by
    have h₁ : (n : ℝ) ≤ s.card + 1 := by exact_mod_cast hn
    have h₂ : 160 ≤ R ^ 18 := calc
      _ ≤ (100 : ℝ) ^ 2 := by norm_num
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) g.large _
      _ ≤ _ := pow_le_pow_right₀ g.one_le (by decide)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ R ^ 12 * 160 := by linarith [one_le_pow₀ (n := 12) g.one_le]
      _ ≤ R ^ (12 + 18) := by rw [pow_add]; gcongr
      _ ≤ _ := Nat.le_ceil _
  let pairs := (s ×ˢ s).filter (fun p => Edge R p.1 p.2)
  let L := pairs.image (fun p => rebase j (direct p.1 p.2))
  have hL (p) :
      p ∈ L ↔ ∃ x y, (x ∈ s ∧ y ∈ s) ∧ Edge R x y ∧ rebase j (direct x y) = p := by
    simp [L, pairs, and_assoc]
  let k (x) := (j (M x).pt).trans (direct (M x).pt x)
  refine of_alphabet g hb L k ?_ ?_ ?_ hlen ?_ ?_ ?_
  · have h : L.card ≤ s.card * s.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (Finset.card_product ..))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul, show 24 = 12 + 12 from rfl, pow_add]
    gcongr
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    refine (hL _).mpr ⟨y, x, ⟨hy, hx⟩, e.symm, ?_⟩
    rw [← rebase_symm, direct_symm]
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    rw [rebase, ← trans_assoc]
    exact ((hj x hx).step (fun _ => hv x hx) e).trans (reverse (hj y hy)) (hv y hy)
  · dsimp [k]
    rw [hj₀, ← direct_symm b _, trans_symm]
  · intro x hx
    exact pad
      ((hj _ (hM x)).step (fun _ => hv _ (hM x)) ((M x).edge hx).symm)
      hb (by omega)
  · intro x y h
    have hsq := square g (M x) (M y) h
    refine (hL _).mpr ⟨_, _, ⟨hM x, hM y⟩, hsq.edge, ?_⟩
    rw [← hsq.eq_direct]
    simp [rebase, k, direct_symm]
end CarrierProof
theorem CarrierClaim.assemblyStep : CarrierClaim :=
  ⟨CarrierProof.exists_carrier⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Schottky ===
section
open Filter Metric Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
theorem exists_log (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, Complex.exp (g z) = f z) ∧ g c = Complex.log (f c) := by
  have hc := mem_ball_self (x := c) hr
  have hsc : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨_, hc⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball c r))
  obtain ⟨h, hh, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (by rintro ⟨x, hx, h0⟩; exact hn x hx h0)
  have hd : DifferentiableOn ℂ h (ball c r) := by
    intro z hz
    have hU := isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hh.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (he.eventuallyEq_of_mem hU)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => h z + (Complex.log (f c) - h c), hd.add_const _, ?_, by ring⟩
  intro z hz
  simp only [EqOn, Function.comp_apply] at he
  rw [Complex.exp_add, he hz, Complex.exp_sub, he hc, Complex.exp_log (hn c hc),
    div_self (hn c hc), mul_one]
private theorem exists_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r, g z ^ 2 = f z := by
  obtain ⟨h, hd, he, -⟩ := exists_log hr hf hn
  refine ⟨fun z => Complex.exp (h z / 2), (hd.div_const _).cexp, fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, he z hz]
theorem exists_based_sqrt (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0)
    {x a : ℂ} (hx : x ∈ ball c r) (ha : a ^ 2 = f x) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, g z ^ 2 = f z) ∧ g x = a := by
  obtain ⟨g, hd, he⟩ := exists_sqrt (pos_of_mem_ball hx) hf hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hx).trans ha.symm) with h | h
  · exact ⟨g, hd, he, h⟩
  · exact ⟨fun z => -g z, hd.neg, fun z hz => by rw [neg_sq, he z hz], neg_eq_iff_eq_neg.mpr h⟩
private theorem local_bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    {x : ℂ} {M s : ℝ} (hs : 0 < s) (hsub : closedBall x s ⊆ ball c r)
    (hx : ‖deriv f x‖ = M)
    (hM : ∀ z ∈ closedBall x s, ‖deriv f z‖ ≤ 2 * M) :
    ball (f x) (M * s / 10) ⊆ f '' ball c r := by
  intro a ha
  rw [mem_ball, dist_comm, dist_eq_norm] at ha
  have mp : 0 < M * s := by linarith [norm_nonneg (f x - a)]
  by_contra ha'
  obtain ⟨g, gd, ge⟩ := exists_sqrt hr (hf.sub_const a)
    (fun z hz => sub_ne_zero.mpr (fun e => ha' ⟨_, hz, e⟩))
  have hxc := mem_closedBall_self (x := x) hs.le
  have hU := isOpen_ball.mem_nhds (hsub hxc)
  have de : 2 * g x * deriv g x = deriv f x := by
    have hfg : (fun z => f z - a) =ᶠ[𝓝 x] g ^ 2 :=
      eventually_of_mem hU fun z hz => (ge z hz).symm
    simpa using (((gd.differentiableAt hU).hasDerivAt.pow 2).congr_of_eventuallyEq hfg).unique
      ((hf.differentiableAt hU).hasDerivAt.sub_const a)
  have hbound : ‖deriv g x‖ * s ≤ √((21 / 10) * (M * s)) := by
    rw [← le_div_iff₀ hs]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (gd.diffContOnCl_ball hsub) fun z hz => Real.le_sqrt_of_sq_le ?_
    have hz' := sphere_subset_closedBall hz
    rw [← norm_pow, ge z (hsub hz')]
    have var := (convex_closedBall x s).norm_image_sub_le_of_norm_deriv_le
      (fun z' hz' => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz'))) hM hxc hz'
    rw [← dist_eq_norm_sub z x, mem_sphere.mp hz] at var
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f x) a]
  have bad : (M * s)^2 ≤ 4 * (M * s / 10) * (21/10 * (M * s)) := calc
    _ = 4 * ‖g x‖ ^ 2 * (‖deriv g x‖ * s)^2 := by
        rw [← hx, ← de, norm_mul, norm_mul, Complex.norm_ofNat]
        ring
    _ ≤ _ := by
        have hxg : ‖g x‖ ^ 2 ≤ M * s / 10 := by
          rw [← norm_pow, ge x (hsub hxc)]
          exact ha.le
        gcongr
        exact (Real.le_sqrt (by positivity) (by positivity)).mp hbound
  linarith [sq_pos_of_pos mp]
theorem bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ a : ℂ, ball a (‖deriv f c‖ * r / 40) ⊆ f '' ball c r := by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have hsub := closedBall_subset_ball (x := c) (half_lt_self hr)
  have hc := mem_closedBall_self (x := c) (half_pos hr).le
  have co : ContinuousOn (fun z => ‖deriv f z‖ * (r/2 - dist z c)) (closedBall c (r/2)) :=
    (((hf.deriv isOpen_ball).continuousOn.mono hsub).norm).mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨x, _, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hc⟩ co
  have base : ‖deriv f c‖ * (r/2) ≤ ‖deriv f x‖ * (r/2 - dist x c) := by
    simpa using hmax hc
  let s := (r/2 - dist x c) / 2
  have hs : 0 < s := half_pos (pos_of_mul_pos_right ((mul_pos h (half_pos hr)).trans_le base)
    (norm_nonneg _))
  have hds : ∀ z ∈ closedBall x s, s ≤ r/2 - dist z c := by
    intro z hz
    rw [mem_closedBall] at hz
    unfold s at *
    linarith [dist_triangle z x c]
  have hss : closedBall x s ⊆ closedBall c (r/2) :=
    fun z hz => mem_closedBall.mpr (by linarith [hds z hz])
  refine ⟨f x, (ball_subset_ball ?_).trans (local_bloch hr hf hs (hss.trans hsub) rfl ?_)⟩
  · dsimp [s]; linarith
  · intro z hz
    refine le_of_mul_le_mul_right ?_ hs
    calc
      ‖deriv f z‖ * s ≤ ‖deriv f z‖ * (r/2 - dist z c) := by gcongr; exact hds z hz
      _ ≤ ‖deriv f x‖ * (r/2 - dist x c) := hmax (hss hz)
      _ = _ := by dsimp [s]; ring
private theorem real_cosh_net (x : ℝ) :
    ∃ y : ℝ, ∃ m : ℤ, |y - x| ≤ 4 ∧ Real.cosh y = m := by
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨y, m, hy, he⟩ := this (-x) (by linarith)
    exact ⟨-y, m, by rwa [show -y - x = -(y - -x) by ring, abs_neg], by rwa [Real.cosh_neg]⟩
  have hgap : Real.cosh x + 1 ≤ Real.cosh (x + 4) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos x).le,
      Real.exp_pos (-(x+4)), Real.add_one_le_exp x,
      Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  obtain ⟨y, ⟨h₁, h₂⟩, he⟩ := intermediate_value_Icc (show x ≤ x + 4 by linarith)
    Real.continuous_cosh.continuousOn ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans hgap⟩
  exact ⟨y, _, abs_le.mpr ⟨by linarith, by linarith⟩, he⟩
private theorem cosh_net (z : ℂ) :
    ∃ w : ℂ, ∃ m : ℤ, dist w z ≤ 12 ∧ Complex.cosh w = m := by
  obtain ⟨y, m, hy, he⟩ := real_cosh_net z.re
  obtain ⟨n, ⟨hl, hr⟩⟩ := (existsUnique_add_zsmul_mem_Ico
    (by positivity : (0:ℝ) < 2 * Real.pi) 0 z.im).exists
  refine ⟨↑y + n • ((2 * Real.pi * Complex.I)), m, ?_, ?_⟩
  · rw [dist_eq_norm]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [show (12:ℝ) = 4 + 8 by norm_num]
    apply add_le_add
    · simpa
    · simp [zsmul_eq_mul] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith, by linarith [Real.pi_le_four]⟩
  · rw [Complex.cosh_periodic.zsmul n _, ← Complex.ofReal_cosh, he]
    push_cast
    rfl
private theorem hexp (w : ℂ) :
    ‖Complex.exp w‖ ≤ 2 * ‖Complex.cosh w‖ + 1 := by
  rcases le_total ‖Complex.exp w‖ 1 with h | h
  · exact h.trans (by linarith [norm_nonneg (Complex.cosh w)])
  calc
    ‖Complex.exp w‖ = ‖2 * Complex.cosh w - Complex.exp (-w)‖ := by
      congr 1; unfold Complex.cosh; ring
    _ ≤ _ := (norm_sub_le ..).trans (by
      rw [norm_mul, Complex.norm_ofNat, Complex.exp_neg, norm_inv]
      exact add_le_add le_rfl (inv_le_one_of_one_le₀ h))
private theorem hcosh (w v : ℂ) :
    ‖Complex.cosh v‖ ≤ Real.exp ‖v - w‖ * (2 * ‖Complex.cosh w‖ + 1) := by
  have aux (a b : ℂ) : ‖Complex.exp a‖ ≤ Real.exp ‖a - b‖ * (2 * ‖Complex.cosh b‖ + 1) := by
    calc
      ‖Complex.exp a‖ = Real.exp (a - b).re * ‖Complex.exp b‖ := by
        rw [← Complex.norm_exp, ← norm_mul, ← Complex.exp_add, sub_add_cancel]
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (hexp _)
        (norm_nonneg _) (Real.exp_pos _).le
  have h := aux (-v) (-w)
  rw [← neg_sub', norm_neg, Complex.cosh_neg] at h
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp v) (Complex.exp (-v)), aux v w]
private theorem exists_acosh (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧
      ∀ z ∈ ball c r, Complex.cosh (h z) = f z := by
  have harg : ∀ z ∈ ball c r, f z ^ 2 - 1 ≠ 0 := by
    intro z hz
    rw [← one_pow (n := 2), sq_sub_sq]
    exact mul_ne_zero
      (mt eq_neg_of_add_eq_zero_left (by simpa using hn z hz (-1)))
      (sub_ne_zero.mpr (by simpa using hn z hz 1))
  obtain ⟨w, wd, we⟩ := exists_sqrt hr ((hf.pow 2).sub_const 1) harg
  have hid (z) (hz : z ∈ ball c r) : (f z + w z) * (f z - w z) = 1 := by
    rw [← sq_sub_sq, we z hz]
    change _ - (f z ^ 2 - 1) = _
    ring
  obtain ⟨h, hd, he, -⟩ := exists_log hr (hf.add wd)
    (fun z hz => left_ne_zero_of_mul_eq_one (hid z hz))
  refine ⟨h, hd, fun z hz => ?_⟩
  rw [Complex.cosh, Complex.exp_neg, he z hz]
  change (_ + (f z + w z)⁻¹) / _ = _
  rw [inv_eq_of_mul_eq_one_right (hid z hz)]
  simp
private theorem omit_int_bound {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    ‖f z‖ ≤ Real.exp (480 / (r - s) * s) * (2 * ‖f c‖ + 1) := by
  obtain ⟨h, hd, he⟩ := exists_acosh (hs.trans_lt hsr) hf hn
  have hs' : 0 < r - s := sub_pos.mpr hsr
  have sub := closedBall_subset_ball (x := c) hsr
  have hd' : ∀ x ∈ closedBall c s, ‖deriv h x‖ ≤ 480 / (r - s) := by
    intro x hx
    have sub' : ball x (r - s) ⊆ ball c r :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hx])
    rw [le_div_iff₀ hs']
    by_contra! bad
    obtain ⟨a, ha⟩ := bloch hs' (hd.mono sub')
    obtain ⟨w, m, hw, hew⟩ := cosh_net a
    obtain ⟨y, hy, rfl⟩ := ha (mem_ball.mpr (hw.trans_lt (by linarith)))
    exact hn y (sub' hy) m ((he y (sub' hy)).symm.trans hew)
  have hc := mem_closedBall_self (x := c) hs
  have var := (convex_closedBall c s).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds (sub hx))) hd' hc hz
  rw [← he c (sub hc), ← he z (sub hz)]
  refine (hcosh (h c) (h z)).trans ?_
  gcongr
  refine var.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [← dist_eq_norm]
theorem schottky {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (h0 : ∀ z ∈ ball c r, f z ≠ 0)
    (h1 : ∀ z ∈ ball c r, f z ≠ 1)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    |Real.log ‖f z‖| ≤ Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log (f c)‖ + 8) := by
  have ht : ((2 * Real.pi * Complex.I)) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero) Complex.I_ne_zero
  obtain ⟨g, gd, ge, gc⟩ := exists_log (hs.trans_lt hsr) hf h0
  have hn : ∀ x ∈ ball c r, ∀ m : ℤ, g x / ((2 * Real.pi * Complex.I)) ≠ m := by
    intro x hx m e
    apply h1 x hx
    rw [← ge x hx, (div_eq_iff ht).mp e, Complex.exp_int_mul_two_pi_mul_I]
  rw [← ge z (closedBall_subset_ball hsr hz), Complex.norm_exp, Real.log_exp, ← gc]
  refine (Complex.abs_re_le_norm _).trans ?_
  have bd := omit_int_bound hs hsr (gd.div_const ((2 * Real.pi * Complex.I))) hn hz
  change ‖g z / ((2 * Real.pi * Complex.I))‖ ≤ _ * (2 * ‖g c / ((2 * Real.pi * Complex.I))‖ + 1) at bd
  rw [norm_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr ht), mul_assoc,
    add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht)] at bd
  refine bd.trans ?_
  gcongr
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.pi_le_four]
private theorem schottky' {s : ℝ} {a b : ℂ} {B : ℝ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (ha : ∀ z ∈ ball c r, f z ≠ a)
    (hb : ∀ z ∈ ball c r, f z ≠ b)
    (hB : Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((f c - a) / (b - a))‖ + 8) ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    Real.exp (-B) * ‖b - a‖ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ Real.exp B * ‖b - a‖ + ‖a‖ := by
  have hba := sub_ne_zero.mpr hab.symm
  have h0 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 0 :=
    fun x hx => div_ne_zero (sub_ne_zero.mpr (ha x hx)) hba
  have h1 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 1 := by
    intro x hx
    simpa [div_eq_one_iff_eq hba] using hb x hx
  obtain ⟨l, u⟩ := abs_le.mp ((schottky hs hsr
    ((hf.sub_const _).div_const _) h0 h1 hz).trans hB)
  have hp := norm_pos_iff.mpr (h0 z (closedBall_subset_ball hsr hz))
  have hpl := (Real.le_log_iff_exp_le hp).mp l
  have hpu := (Real.log_le_iff_le_exp hp).mp u
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hba)] at hpl
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hba)] at hpu
  exact ⟨hpl, (norm_le_norm_sub_add (f z) a).trans (by gcongr)⟩
theorem schottky_uniform {s : ℝ} {a b : ℂ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r) (c w : ℂ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball c r) → f c = w →
      (∀ z ∈ ball c r, f z ≠ a) →
      (∀ z ∈ ball c r, f z ≠ b) →
      ∀ z ∈ closedBall c s, δ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ C := by
  let B := Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((w - a) / (b - a))‖ + 8)
  refine ⟨Real.exp (-B) * ‖b - a‖, mul_pos (Real.exp_pos _)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)), Real.exp B * ‖b - a‖ + ‖a‖,
    fun f hf he ha hb z hz => schottky' hab hs hsr hf ha hb ?_ hz⟩
  rw [he]
private theorem log_bound {z : ℂ} (l : 1/4 ≤ ‖z‖) (u : ‖z‖ ≤ 1) :
    ‖Complex.log z‖ ≤ 7 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) u)]
  have hl : -3 ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    exact (show (Real.exp 3)⁻¹ ≤ 1/4 by
      rw [← one_div]
      gcongr; linarith [Real.add_one_le_exp 3]).trans l
  linarith [(Complex.abs_arg_le_pi z).trans Real.pi_le_four]
theorem schottky_small {R : ℝ} (hR : 100 ≤ R)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : ‖f 0‖ ≤ R)
    (ha : ∀ z ∈ ball 0 1, f z ≠ -(2 * R : ℂ))
    (hb : ∀ z ∈ ball 0 1, f z ≠ 2 * R)
    {z : ℂ} (hz : ‖z‖ ≤ 1/1000) :
    ‖f z‖ ≤ R^20 := by
  let a := -(2 * R : ℂ)
  let b := (2 * R : ℂ)
  have hp : 0 < R := by linarith
  have ha' : ‖a‖ = 2 * R := by simp [a, abs_of_pos hp]
  have hb' : ‖b - a‖ = 4 * R := by
    rw [show b - a = 4 * R by unfold a b; ring]
    simp [abs_of_pos hp]
  have hab := sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖b - a‖ by rw [hb']; positivity))
  have hlog : ‖Complex.log ((f 0 - a) / (b - a))‖ ≤ 7 := by
    apply log_bound
    · rw [norm_div, hb', le_div_iff₀ (by positivity), norm_sub_rev]
      linarith [norm_le_norm_sub_add a (f 0)]
    · rw [norm_div, hb', div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (f 0) a]
  have half : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have B : Real.exp (480 / (1 - 1/1000) * (1/1000)) *
      (2 * ‖Complex.log ((f 0 - a) / (b - a))‖ + 8) ≤ 44 := by
    rw [show (44:ℝ) = 2 * (2 * 7 + 8) by norm_num]
    gcongr
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) half
  have be : Real.exp 44 ≤ R^15 := calc
    _ = Real.exp (1/2) ^ 88 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 88 := by gcongr
    _ ≤ 100 ^ 15 := by norm_num
    _ ≤ _ := by gcongr
  refine (schottky' hab.symm (by norm_num) (by norm_num) hf ha hb B (by simpa using hz)).2.trans ?_
  rw [ha', hb']
  have hr1 : 1 ≤ R := by linarith
  calc
    _ ≤ R^15 * (4 * R) + R^15 * (2 * R) := add_le_add
      (by gcongr)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1))
    _ = R^16 * 6 := by ring
    _ ≤ R^16 * R^4 := by
      gcongr
      exact le_trans (by linarith) (le_self_pow₀ hr1 (by decide))
    _ = _ := by ring
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {L : Filter ι} {F : ι → ℂ → E} {g : ℂ → E}
theorem locallyUniform_of_bounded [L.NeBot] {C : ℝ} (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let k := (C + C) / s
  have lip : ∀ᶠ i in L, ∀ y ∈ ball x s, dist (F i y) (F i x) ≤ k * dist y x := by
    filter_upwards [hF] with i hi y hy
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hi.1.mono hsub)
      (fun z hz => mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
        (add_le_add (hi.2 z (hsub hz)) (hi.2 x hx)))) hy
  refine ⟨ball x s ∩ {y | k * dist y x < ε/3}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · refine inter_mem (ball_mem_nhds _ hs)
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    simpa using hε
  · filter_upwards [lip, Metric.tendsto_nhds.mp (hpt x hx) (ε/3) (by positivity)]
      with i hi hix y hy
    refine (dist_triangle4 _ (g x) (F i x) _).trans_lt ?_
    have hgy : dist (g y) (g x) ≤ k * dist y x :=
      le_of_tendsto ((hpt y (hsub hy.1)).dist (hpt x hx)) (lip.mono fun _ h => h y hy.1)
    rw [dist_comm (g x), dist_comm (F i x) (F i y)]
    linarith [hi y hy.1, (show k * dist y x < ε/3 from hy.2)]
theorem holomorphic_of_bounded [L.NeBot] [CompleteSpace E] {C : ℝ}
    (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    DifferentiableOn ℂ g U :=
  (locallyUniform_of_bounded hU hF hpt).differentiableOn (hF.mono fun _ h => h.1) hU
theorem normal_limit [ProperSpace E] (p : Ultrafilter ι)
    (hF : ∀ x ∈ U, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ C : ℝ, ∀ᶠ i in (p : Filter ι), DifferentiableOn ℂ (F i) V ∧ ∀ y ∈ V, ‖F i y‖ ≤ C) :
    ∃ g : ℂ → E, DifferentiableOn ℂ g U ∧
      ∀ x ∈ U, ∀ a : ι → ℂ, Tendsto a p (𝓝 x) → Tendsto (fun i => F i (a i)) p (𝓝 (g x)) := by
  have hpt : ∀ x : ℂ, ∃ y : E, x ∈ U → Tendsto (fun i => F i x) p (𝓝 y) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨_, -, -, hxV, C, hb⟩ := hF x hx
      have he : ∀ᶠ i in (p : Filter ι), F i x ∈ closedBall 0 C :=
        hb.mono fun i h => mem_closedBall_zero_iff.mpr (h.2 x hxV)
      obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds
        (p.map fun i => F i x) (le_principal_iff.mpr he)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose g hg using hpt
  have gd : DifferentiableOn ℂ g U := by
    intro x hx
    obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
    exact ((holomorphic_of_bounded ho hb (fun y hy => hg y (sub hy))).differentiableAt
      (ho.mem_nhds hxV)).differentiableWithinAt
  refine ⟨g, gd, fun x hx a ha => ?_⟩
  obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
  exact (locallyUniform_of_bounded ho hb (fun y hy => hg y (sub hy))).tendsto_comp
    ((gd.continuousOn x hx).mono sub) hxV (by rwa [ho.nhdsWithin_eq hxV])
end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Uniformization ===
section
open Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
def D : Set ℂ := ball 0 1
theorem open_D : IsOpen D := isOpen_ball
theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos
theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff
structure Branch (f : ℂ → ℂ) (V B : Set ℂ) (s : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ s B
  maps : MapsTo s B V
  rightInv : ∀ ⦃y : ℂ⦄, y ∈ B → f (s y) = y
structure Cover (U : Set ℂ) (x : ℂ) (V : Set ℂ) (f : ℂ → ℂ) : Prop where
  open_target : IsOpen U
  open_source : IsOpen V
  sub : V ⊆ D
  zero : 0 ∈ V
  base : f 0 = x
  diff : DifferentiableOn ℂ f V
  maps : MapsTo f V U
  branch {c : ℂ} {r : ℝ} : ball c r ⊆ U →
    ∀ ⦃z : ℂ⦄, z ∈ V → f z ∈ ball c r →
    ∃ s : ℂ → ℂ, Branch f V (ball c r) s ∧ s (f z) = z
variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}
private def T (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)
private theorem T_zero (a : ℂ) : T a 0 = a := by simp [T]
private theorem T_self (a : ℂ) : T a a = 0 := by simp [T]
private theorem gap_pos (hz : z ∈ D) : 0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hz) (by decide))
private theorem T_den_lt (ha : a ∈ D) (hz : z ∈ D) : ‖a - z‖ < ‖1 - conj a * z‖ := by
  have h : ‖1 - conj a * z‖^2 - ‖a - z‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
      Complex.normSq_conj, starRingEnd_self_apply, one_mul]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp (h.symm ▸ mul_pos
    (gap_pos ha) (gap_pos hz)))
private theorem T_den (ha : a ∈ D) (hz : z ∈ D) : 1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (T_den_lt ha hz))
private theorem T_maps (ha : a ∈ D) : MapsTo (T a) D D := by
  intro z hz
  rw [mem_D, T, norm_div, div_lt_one (norm_pos_iff.mpr (T_den ha hz))]
  exact T_den_lt ha hz
private theorem T_twice (ha : a ∈ D) (hz : z ∈ D) : T a (T a z) = z := by
  rw [T, div_eq_iff (T_den ha (T_maps ha hz))]
  have h : a - z = T a z * (1 - conj a * z) := (div_eq_iff (T_den ha hz)).mp rfl
  linear_combination h
private theorem T_deriv (ha : a ∈ D) (hz : z ∈ D) :
    HasDerivAt (T a) ((-(1 - ‖a‖ ^ 2) : ℝ) / (1 - conj a * z)^2) z := by
  convert! ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (T_den ha hz) using 1
  rw [Complex.sq_norm, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.mul_conj]
  ring
private theorem T_diff (ha : a ∈ D) : DifferentiableOn ℂ (T a) D :=
  fun _ hz => (T_deriv ha hz).differentiableAt.differentiableWithinAt
private theorem T_deriv_zero (ha : a ∈ D) :
    ‖deriv (T a) 0‖ = 1 - ‖a‖^2 := by
  rw [(T_deriv ha zero_D).deriv, mul_zero, sub_zero, one_pow, div_one,
    Complex.norm_real, norm_neg, Real.norm_of_nonneg (gap_pos ha).le]
private theorem T_deriv_self (ha : a ∈ D) :
    ‖deriv (T a) a‖ = (1 - ‖a‖^2)⁻¹ := by
  have e : 1 - conj a * a = (↑(1 - ‖a‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_one]
  rw [(T_deriv ha ha).deriv, norm_div, norm_pow, e, Complex.norm_real,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (gap_pos ha).le]
  field_simp [(gap_pos ha).ne']
theorem schwarz_pick {s : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (sd : DifferentiableOn ℂ s (ball z r)) (sm : MapsTo s (ball z r) D) :
    ‖deriv s z‖ * r ≤ 1 - ‖s z‖^2 := by
  have hz := mem_ball_self (x := z) hr
  have ha := sm hz
  have cd := (T_diff ha).comp sd sm
  have cm : MapsTo (T (s z) ∘ s) (ball z r) (closedBall ((T (s z) ∘ s) z) 1) := by
    rw [Function.comp_apply, T_self]
    exact ((T_maps ha).comp sm).mono_right ball_subset_closedBall
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball cd cm hr
  rw [deriv_comp z (T_deriv ha ha).differentiableAt (sd.differentiableAt (ball_mem_nhds _ hr)),
    norm_mul, T_deriv_self ha, le_div_iff₀ hr, mul_assoc, inv_mul_le_iff₀ (gap_pos ha), mul_one] at h
  exact h
theorem Cover.diffAt (h : Cover U x V f) (hz : z ∈ V) :
    DifferentiableAt ℂ f z :=
  h.diff.differentiableAt (h.open_source.mem_nhds hz)
theorem Cover.deriv_branch (h : Cover U x V f) {B : Set ℂ} (hB : IsOpen B)
    {s : ℂ → ℂ} (hs : Branch f V B s) {y : ℂ} (hy : y ∈ B) :
    deriv f (s y) * deriv s y = 1 := by
  have e : f ∘ s =ᶠ[𝓝 y] id := eventually_of_mem (hB.mem_nhds hy) fun _ h' => hs.rightInv h'
  rw [← deriv_comp y (h.diffAt (hs.maps hy)) (hs.diff.differentiableAt (hB.mem_nhds hy)),
    e.deriv_eq, deriv_id]
theorem Cover.lower_deriv_gap (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ * (1 - ‖z‖^2) := by
  have hy := mem_ball_self (x := f z) hr
  obtain ⟨s, hs, e⟩ := h.branch sub hz hy
  have d := h.deriv_branch isOpen_ball hs hy
  have b := schwarz_pick hr hs.diff (hs.maps.mono_right h.sub)
  rw [e] at b d
  calc
    r = ‖deriv f z‖ * (‖deriv s (f z)‖ * r) := by
        rw [← mul_assoc, ← norm_mul, d, norm_one, one_mul]
    _ ≤ _ := by gcongr
theorem Cover.lower_deriv (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ :=
  (h.lower_deriv_gap hz hr sub).trans (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (sq_nonneg _)))
theorem Cover.deriv_ne_zero (h : Cover U x V f) (hz : z ∈ V) : deriv f z ≠ 0 := by
  obtain ⟨_, hr, sub⟩ := Metric.isOpen_iff.mp h.open_target (f z) (h.maps hz)
  exact norm_pos_iff.mp (hr.trans_le (h.lower_deriv hz hr sub))
variable {b : ℂ}
private theorem sq_mem_D : z^2 ∈ D ↔ z ∈ D := by
  rw [mem_D, mem_D, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide)]
private def ψ (b : ℂ) : ℂ → ℂ := T (b^2) ∘ (T b ^ 2)
private theorem ψ_zero (b : ℂ) : ψ b 0 = 0 := by
  simp [ψ, T_zero, T_self]
private theorem ψ_diff (hb : b ∈ D) : DifferentiableOn ℂ (ψ b) D :=
  (T_diff (sq_mem_D.mpr hb)).comp ((T_diff hb).pow _) fun _ hz =>
    sq_mem_D.mpr (T_maps hb hz)
private theorem ψ_deriv (hb : b ∈ D) :
    ‖deriv (ψ b) 0‖ = 2 * ‖b‖ / (1 + ‖b‖^2) := by
  have ha := sq_mem_D.mpr hb
  have d := ((T_diff hb).differentiableAt (open_D.mem_nhds zero_D)).hasDerivAt.pow 2
  have e : (T b ^ 2) 0 = b^2 := by simp [T_zero]
  rw [ψ, deriv_comp _ ((T_diff ha).differentiableAt (open_D.mem_nhds (e.symm ▸ ha))) d.differentiableAt,
    d.deriv, e, T_zero, norm_mul, T_deriv_self ha, norm_pow, norm_mul, T_deriv_zero hb]
  norm_num
  rw [show 1 - (‖b‖^2)^2 = (1 - ‖b‖^2) * (1 + ‖b‖^2) by ring]
  field_simp [(gap_pos hb).ne']
private theorem ψ_lift (hb : b ∈ D) {c : ℂ} {r : ℝ} {s : ℂ → ℂ}
    (sd : DifferentiableOn ℂ s (ball c r))
    (sm : MapsTo s (ball c r) D) (sn : ∀ y ∈ ball c r, s y ≠ b^2)
    {y : ℂ} (hy : y ∈ ball c r) (hz : z ∈ D) (sy : s y = ψ b z) :
    ∃ t : ℂ → ℂ, DifferentiableOn ℂ t (ball c r) ∧ MapsTo t (ball c r) D ∧
      (∀ w ∈ ball c r, ψ b (t w) = s w) ∧ t y = z := by
  have ha := sq_mem_D.mpr hb
  have ne : ∀ w ∈ ball c r, T (b^2) (s w) ≠ 0 :=
    fun w hw => div_ne_zero (sub_ne_zero.mpr (sn w hw).symm) (T_den ha (sm hw))
  have base : T b z ^ 2 = T (b^2) (s y) := by
    rw [sy]
    exact (T_twice ha (sq_mem_D.mpr (T_maps hb hz))).symm
  obtain ⟨q, qd, qe, qy⟩ := exists_based_sqrt ((T_diff ha).comp sd sm) ne hy base
  have qm : MapsTo q (ball c r) D := by
    intro w hw
    rw [← sq_mem_D, qe w hw]
    exact T_maps ha (sm hw)
  refine ⟨T b ∘ q, (T_diff hb).comp qd qm, (T_maps hb).comp qm, fun w hw => ?_, ?_⟩
  · change T _ ((T b (T b (q w)))^2) = s w
    rw [T_twice hb (qm hw), qe w hw]
    exact T_twice ha (sm hw)
  · rw [Function.comp_apply, qy, T_twice hb hz]
private theorem ψ_cover (h : Cover U x V f) (hb : b ∈ D) (hn : b^2 ∉ V) :
    Cover U x (D ∩ ψ b ⁻¹' V) (f ∘ ψ b) where
  open_target := h.open_target
  open_source := (ψ_diff hb).continuousOn.isOpen_inter_preimage open_D h.open_source
  sub := inter_subset_left
  zero := ⟨zero_D, by rw [mem_preimage, ψ_zero]; exact h.zero⟩
  base := by rw [Function.comp_apply, ψ_zero, h.base]
  diff := h.diff.comp ((ψ_diff hb).mono inter_subset_left) (fun _ hz => hz.2)
  maps _ hz := h.maps hz.2
  branch sub z hz hy := by
    obtain ⟨s, hs, e⟩ := h.branch sub hz.2 hy
    obtain ⟨t, td, tm, te, ty⟩ := ψ_lift hb hs.diff (hs.maps.mono_right h.sub)
      (fun _ hw => ne_of_mem_of_not_mem (hs.maps hw) hn) hy hz.1 e
    refine ⟨t, ⟨td, fun w hw => ⟨tm hw, ?_⟩, fun w hw => ?_⟩, ty⟩
    · rw [mem_preimage, te w hw]; exact hs.maps hw
    · rw [Function.comp_apply, te w hw]; exact hs.rightInv hw
private theorem initial_cover (ho : IsOpen U) (hx : x ∈ U) {R : ℝ} (hR : 0 < R)
    (hbound : U ⊆ ball x R) :
    ∃ V f, Cover U x V f := by
  let F (z : ℂ) := z * R + x
  have Fd : Differentiable ℂ F := by unfold F; fun_prop
  let G (w : ℂ) := (w - x) / R
  have Gd : Differentiable ℂ G := by unfold G; fun_prop
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have F0 : F 0 = x := by simp [F]
  have FG (w : ℂ) : F (G w) = w := by simp [F, G, hr]
  have GF (z : ℂ) : G (F z) = z := by simp [F, G, hr]
  have Gm : MapsTo G U D := by
    intro w hw
    unfold G
    rw [mem_D, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR,
      ← dist_eq_norm]
    exact hbound hw
  refine ⟨F ⁻¹' U, F, ⟨ho, ho.preimage Fd.continuous, ?_, ?_, F0, Fd.differentiableOn,
    mapsTo_preimage .., ?_⟩⟩
  · exact fun z hz => GF z ▸ Gm (show F z ∈ U from hz)
  · rwa [mem_preimage, F0]
  · intro c r sub z _ _
    refine ⟨G, ⟨Gd.differentiableOn, fun w hw => ?_, fun _ _ => FG _⟩, GF z⟩
    rw [mem_preimage, FG]; exact sub hw
private theorem approximate_cover (ho : IsOpen U) (hx : x ∈ U)
    {R : ℝ} (hR : 0 < R) (hbound : U ⊆ ball x R)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ V f, Cover U x V f ∧ ball 0 s ⊆ V := by
  let S := {d : ℝ | ∃ V f, Cover U x V f ∧ ‖deriv f 0‖ = d}
  have hne : S.Nonempty := by
    obtain ⟨_, _, h⟩ := initial_cover ho hx hR hbound
    exact ⟨_, _, _, h, rfl⟩
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho x hx
  have hlr : ∀ d ∈ S, r ≤ d := by
    rintro _ ⟨_, _, h, rfl⟩
    exact h.lower_deriv h.zero hr (by rwa [h.base])
  have hpos : 0 < sInf S := hr.trans_le (le_csInf hne hlr)
  have hbb : BddBelow S := ⟨r, fun {d} => hlr d⟩
  let q := 2 * √s / (1 + √s ^ 2)
  have hs1 : √s < 1 := by simpa using Real.sqrt_lt_sqrt hs.le hs'
  have qp : 0 < q := by unfold q; positivity
  have ql : q < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [sq_pos_of_pos (sub_pos.mpr hs1)])
  obtain ⟨_, ⟨V, F, h, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hne
    ((lt_div_iff₀ qp).mpr (mul_lt_of_lt_one_right hpos ql))
  refine ⟨V, F, h, fun w hw => ?_⟩
  by_contra hn
  have hn0 : w ≠ 0 := ne_of_mem_of_not_mem h.zero hn |>.symm
  obtain ⟨b, rfl⟩ : ∃ b : ℂ, b^2 = w :=
    ⟨Complex.exp (Complex.log w / 2),
      by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hn0]⟩
  rw [mem_ball_zero_iff, norm_pow] at hw
  have hbs : ‖b‖ ≤ √s := Real.le_sqrt_of_sq_le hw.le
  have hb := mem_D.mpr (hbs.trans_lt hs1)
  apply not_lt_of_ge (csInf_le hbb ⟨_, _, ψ_cover h hb hn, rfl⟩)
  rw [deriv_comp _ (h.diffAt (by rw [ψ_zero]; exact h.zero))
    ((ψ_diff hb).differentiableAt (open_D.mem_nhds zero_D)),
    norm_mul, ψ_zero, ψ_deriv hb]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    ((lt_div_iff₀ qp).mp hsmall)
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖b‖ * √s ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hs1.le).trans (mem_D.mp hb).le
  linarith [mul_nonneg (sub_nonneg.mpr hbs) (sub_nonneg.mpr this)]
private structure Approx (U : Set ℂ) (x : ℂ) (p : Ultrafilter ℕ) (W S : ℕ → Set ℂ)
    (F : ℕ → ℂ → ℂ) : Prop where
  cov (n : ℕ) : Cover (W n) x (S n) (F n)
  sub (n : ℕ) : W n ⊆ U
  source {r : ℝ} : r < 1 → ∀ᶠ n in (p : Filter ℕ), ball 0 r ⊆ S n
  target {c : ℂ} {r : ℝ} : ball c r ⊆ U → ∀ᶠ n in (p : Filter ℕ), ball c r ⊆ W n
private theorem exists_approx (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p W S F, Approx U x p W S F := by
  obtain ⟨s, -, hs, ht⟩ := exists_seq_strictMono_tendsto' (by exact one_pos : (0:ℝ) < 1)
  let W (n : ℕ) := U ∩ ball x (n + 1)
  have step (n : ℕ) : ∃ V f, Cover (W n) x V f ∧ ball 0 (s n) ⊆ V :=
    approximate_cover (ho.inter isOpen_ball) ⟨hx, mem_ball_self (by positivity)⟩
      (by positivity) inter_subset_right (hs n).1 (hs n).2
  choose S F h using step
  refine ⟨Ultrafilter.of atTop, W, S, F, ⟨fun n => (h n).1, fun _ => inter_subset_left,
    ?_, ?_⟩⟩
  · intro r hr
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [ht.eventually (le_mem_nhds hr)] with n hn
    exact (ball_subset_ball hn).trans (h n).2
  · intro c r sub
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + dist c x)] with n hn
    exact subset_inter sub (ball_subset_ball' (by linarith))
variable {p : Ultrafilter ℕ} {W S : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}
private theorem Approx.bounds (h : Approx U x p W S F) (ha : a ∉ U) (hb : b ∉ U)
    (hab : a ≠ b) (hz : z ∈ D) :
    ∃ V ⊆ D, IsOpen V ∧ z ∈ V ∧ ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (F n) V ∧ ∀ y ∈ V, δ ≤ ‖F n y - a‖ ∧ ‖F n y‖ ≤ C := by
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_D.mp hz)
  obtain ⟨r, hsr, hr⟩ := exists_between hs'
  obtain ⟨δ, hδ, C, hc⟩ := schottky_uniform hab ((norm_nonneg _).trans hs.le) hsr 0 x
  refine ⟨ball 0 s, ball_subset_ball hs'.le, isOpen_ball, mem_ball_zero_iff.mpr hs, δ, hδ, C, ?_⟩
  filter_upwards [h.source hr] with n hn
  have fd := (h.cov n).diff.mono hn
  have fm := (h.cov n).maps.mono hn (h.sub n)
  exact ⟨fd.mono (ball_subset_ball hsr.le), fun y hy => hc fd (h.cov n).base
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) ha)
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) hb) y (ball_subset_closedBall hy)⟩
private theorem Approx.limit_branch (h : Approx U x p W S F)
    (lim : ∀ w ∈ D, ∀ a : ℕ → ℂ, Tendsto a p (𝓝 w) →
      Tendsto (fun n => F n (a n)) p (𝓝 (f w)))
    {c : ℂ} {r : ℝ} (sub : ball c r ⊆ U) (hz : z ∈ D) (hy : f z ∈ ball c r) :
    ∃ s : ℂ → ℂ, Branch f D (ball c r) s ∧ s (f z) = z := by
  have lz := lim z hz _ tendsto_const_nhds
  have aux : ∀ᶠ n in (p : Filter ℕ),
      ∃ s, Branch (F n) (S n) (ball c r) s ∧ s (F n z) = z := by
    obtain ⟨_, hz', hr⟩ := exists_between (mem_D.mp hz)
    filter_upwards [h.source hr, h.target sub, lz.eventually (isOpen_ball.mem_nhds hy)]
      with n hs hw hzn
    exact (h.cov n).branch hw (hs (mem_ball_zero_iff.mpr hz')) hzn
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ → ℂ, ∀ᶠ n in (p : Filter ℕ),
      Branch (F n) (S n) (ball c r) (t n) ∧ t n (F n z) = z := by
    obtain ⟨v, hv, haux⟩ := eventually_iff_exists_mem.mp aux
    choose! t ht using haux
    exact ⟨t, eventually_of_mem hv ht⟩
  have hbounded : ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (t n) (ball c r) ∧ ∀ w ∈ ball c r, ‖t n w‖ ≤ 1 :=
    ht.mono fun n hn => ⟨hn.1.diff, fun _ hw => (mem_D.mp ((h.cov n).sub (hn.1.maps hw))).le⟩
  obtain ⟨s, sd, sl⟩ := normal_limit p (fun _ hw =>
    ⟨_, subset_rfl, isOpen_ball, hw, _, hbounded⟩)
  have sy : s (f z) = z :=
    tendsto_nhds_unique_of_eventuallyEq (sl _ hy _ lz) tendsto_const_nhds (ht.mono fun _ hn => hn.2)
  have sb (w) (hw : w ∈ ball c r) : ‖s w‖ ≤ 1 :=
    le_of_tendsto (sl w hw _ tendsto_const_nhds).norm
      (hbounded.mono fun _ hn => hn.2 w hw)
  have sm : MapsTo s (ball c r) D := by
    intro w hw
    rw [mem_D]
    by_contra! bad
    have ee : s (f z) = s w := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball c r).isPreconnected isOpen_ball sd hw
      (fun {v} hv => (sb v hv).trans bad) hy
    rw [← ee, sy] at bad
    exact bad.not_gt (mem_D.mp hz)
  refine ⟨s, ⟨sd, sm, fun w hw => ?_⟩, sy⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (lim _ (sm hw) _ (sl w hw _ tendsto_const_nhds)) tendsto_const_nhds
    (ht.mono fun _ hn => hn.1.rightInv hw)
theorem exists_cover (ho : IsOpen U) (hx : x ∈ U)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) :
    ∃ f : ℂ → ℂ, Cover U x D f := by
  obtain ⟨p, W, S, F, h⟩ := exists_approx ho hx
  obtain ⟨f, fd, lim⟩ := normal_limit (U := D) (F := F) p (by
    intro z hz
    obtain ⟨_, sub, hv, hz', _, -, _, hbd⟩ := h.bounds ha hb hab hz
    exact ⟨_, sub, hv, hz', _, hbd.mono fun _ hn =>
      ⟨hn.1, fun y hy => (hn.2 y hy).2⟩⟩)
  have base := tendsto_nhds_unique_of_eventuallyEq (lim 0 zero_D _ tendsto_const_nhds)
    tendsto_const_nhds (Eventually.of_forall fun n => (h.cov n).base)
  refine ⟨f, ⟨ho, open_D, subset_rfl, zero_D, base, fd, ?_, fun sub _ => h.limit_branch lim sub⟩⟩
  intro z hz
  by_contra bad
  obtain ⟨d, hd, hne⟩ : ∃ d ∉ U, f z ≠ d := by
    by_cases e : f z = a
    · exact ⟨b, hb, e.symm ▸ hab⟩
    · exact ⟨a, ha, e⟩
  obtain ⟨_, -, -, hz', δ, hδ, _, hbd⟩ := h.bounds bad hd hne hz
  have contra : δ ≤ ‖f z - f z‖ :=
    ge_of_tendsto ((lim z hz _ tendsto_const_nhds).sub_const _).norm
      (hbd.mono fun _ hn => (hn.2 z hz').1)
  simpa using hδ.trans_le contra
variable {c y : ℂ} {r : ℝ} {s t : ℂ → ℂ}
theorem Cover.lift_unique (h : Cover U x V f)
    (sd : DifferentiableOn ℂ s (ball c r)) (td : DifferentiableOn ℂ t (ball c r))
    (e : EqOn (f ∘ s) (f ∘ t) (ball c r))
    (hy : y ∈ ball c r) (sy : s y ∈ V) (eq : s y = t y) :
    EqOn s t (ball c r) := by
  refine (sd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (td.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy ?_
  have li := (h.diff.analyticOnNhd h.open_source _ sy).hasStrictDerivAt.eventually_left_inverse
    (h.deriv_ne_zero sy)
  have nh := isOpen_ball.mem_nhds hy
  have ts : Tendsto t (𝓝 y) (𝓝 (s y)) := eq.symm ▸ td.continuousOn.continuousAt nh
  filter_upwards [nh, (sd.continuousOn.continuousAt nh).eventually li, ts.eventually li]
    with w hw hws hwt
  exact hws.symm.trans ((congrArg _ (e hw)).trans hwt)
private theorem Cover.branch_unique (h : Cover U x V f)
    (hs : Branch f V (ball c r) s) (ht : Branch f V (ball c r) t)
    (hy : y ∈ ball c r) (eq : s y = t y) :
    EqOn s t (ball c r) :=
  h.lift_unique hs.diff ht.diff
    (fun _ hw => (hs.rightInv hw).trans (ht.rightInv hw).symm) hy (hs.maps hy) eq
structure Fiber (f : ℂ → ℂ) (y : ℂ) where
  z : ℂ
  mem : z ∈ D
  overS : f z = y
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber.ext {f : ℂ → ℂ} {y : ℂ} {x y_1 : OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber f y} : Eq.{1} x.z y_1.z → Eq.{1} x y_1 := by cases x; cases y_1; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber.ext_iff {f : ℂ → ℂ} {y : ℂ} {x y_1 : OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber f y} : Eq.{1} x y_1 ↔ Eq.{1} x.z y_1.z := by cases x; cases y_1; simp
theorem Cover.branch_at (h : Cover U x D f)
    (sub : ball c r ⊆ U) (hy : y ∈ ball c r) (i : Fiber f y) :
    ∃ s, Branch f D (ball c r) s ∧ s y = i.z := by
  simpa only [i.overS] using h.branch sub i.mem (by rwa [i.overS])
theorem Cover.branches (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) :
    ∃ s : Fiber f c → ℂ → ℂ,
      (∀ i, Branch f D (ball c r) (s i)) ∧ (∀ i, s i c = i.z) ∧
      ∀ y ∈ ball c r, ∃ e : Fiber f c ≃ Fiber f y, ∀ i, (e i).z = s i y := by
  have hc := mem_ball_self (x := c) hr
  choose s hs base using h.branch_at sub hc
  refine ⟨s, hs, base, fun w hw => ?_⟩
  let g (i : Fiber f c) : Fiber f w := ⟨s i w, (hs i).maps hw, (hs i).rightInv hw⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eqij
      apply Fiber.ext
      rw [← base, ← base]
      exact h.branch_unique (hs i) (hs j) hw (congrArg Fiber.z eqij) hc
    · intro j
      obtain ⟨t, ht, tj⟩ := h.branch_at sub hw j
      let i : Fiber f c := ⟨t c, ht.maps hc, ht.rightInv hc⟩
      exact ⟨i, Fiber.ext ((h.branch_unique (hs i) ht hc (base i) hw).trans tj)⟩
  exact ⟨.ofBijective g bij, fun _ => rfl⟩
open MeasureTheory
private theorem pack {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (sub : ∀ i, ball (p i) (ρ i) ⊆ D)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (p i) (ρ i)) (ball (p j) (ρ j)))
    (S : Finset ι) :
    ∑ i ∈ S, ρ i ^ 2 ≤ 1 := by
  have hp : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [← mul_le_mul_iff_left₀ hp, one_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ S, volume.real (ball (p i) (ρ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [measureReal_def]
        rw [Measure.addHaar_ball _ _ (hρ i), Complex.finrank_real_complex,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
    _ = volume.real (⋃ i ∈ S, ball (p i) (ρ i)) :=
        (measureReal_biUnion_finset (fun i _ j _ => disj i j)
          (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ _ := measureReal_mono (iUnion₂_subset fun i _ => sub i) measure_ball_lt_top.ne
theorem Cover.packing (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) (S : Finset (Fiber f c)) :
    ∑ i ∈ S, (r / ‖deriv f i.z‖ / 40)^2 ≤ 1 := by
  obtain ⟨g, hg, base, -⟩ := h.branches hr sub
  have hc := mem_ball_self (x := c) hr
  have aux (i : Fiber f c) : ∃ a, ball a (r / ‖deriv f i.z‖ / 40) ⊆ g i '' ball c r := by
    have de := h.deriv_branch isOpen_ball (hg i) hc
    rw [base] at de
    rw [div_eq_inv_mul r, ← norm_inv, inv_eq_of_mul_eq_one_right de]
    exact bloch hr (hg i).diff
  choose p hp using aux
  refine pack p _ (fun i => by positivity)
    (fun i => (hp i).trans (hg i).maps.image_subset) ?_ S
  intro i j hij
  refine disjoint_left.mpr fun w hwi hwj => hij ?_
  obtain ⟨u, hu, rfl⟩ := hp i hwi
  obtain ⟨v, hv, eq⟩ := hp j hwj
  have : v = u := ((hg j).rightInv hv).symm.trans ((congrArg f eq).trans ((hg i).rightInv hu))
  subst v
  apply Fiber.ext
  rw [← base, ← base]
  exact h.branch_unique (hg i) (hg j) hu eq.symm hc
end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Weight ===
section
open Filter Metric Set
open scoped Topology
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
open Disc
variable {A : Finset ℂ} {R : ℝ}
def holes (A : Finset ℂ) (R : ℝ) : Finset ℂ :=
  insert (-(2 * R : ℂ)) (insert (2 * R : ℂ) A)
lemma holes_left (A : Finset ℂ) (R : ℝ) : -(2 * R : ℂ) ∈ holes A R := by
  simp [holes]
lemma holes_right (A : Finset ℂ) (R : ℝ) : (2 * R : ℂ) ∈ holes A R := by
  simp [holes]
lemma holes_sub (A : Finset ℂ) (R : ℝ) : A ⊆ holes A R := by
  intro a ha; simp [holes, ha]
lemma holes_card (A : Finset ℂ) (R : ℝ) :
    (holes A R).card ≤ A.card + 2 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)
private lemma holes_cases (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    (a ∈ A) ∨ (‖a‖ = 2 * R ∧ (a = -(2 * R : ℂ) ∨ a = 2 * R)) := by
  simp only [holes, Finset.mem_insert] at ha
  rcases ha with rfl | rfl | ha
  · simp [abs_of_pos hg.pos]
  · simp [abs_of_pos hg.pos]
  · exact .inl ha
lemma holes_norm (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    ‖a‖ ≤ 2 * R := by
  rcases holes_cases hg ha with ha' | ha'
  · exact (hg.norm_le ha').trans (by linarith [hg.pos])
  · exact ha'.1.le
private lemma holes_gap (hg : Geometry A R) {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ = 2 * R) :
    4 / R ≤ dist a b := by
  calc
    _ ≤ 1 := (div_le_one hg.pos).mpr (by linarith [hg.large])
    _ ≤ dist a b := by
      linarith [dist_triangle 0 a b, dist_zero_left a, dist_zero_left b, hg.large]
lemma holes_sep (hg : Geometry A R) {a b : ℂ}
    (ha : a ∈ holes A R) (hb : b ∈ holes A R) (hne : a ≠ b) :
    4 / R ≤ dist a b := by
  rcases holes_cases hg ha with ha' | ha' <;> rcases holes_cases hg hb with hb' | hb'
  · exact hg.sep ha' hb' hne
  · exact holes_gap hg (by linarith [hg.norm_le ha', hg.pos]) hb'.1
  · rw [dist_comm]; exact holes_gap hg (by linarith [hg.norm_le hb', hg.pos]) ha'.1
  · have he : b = -a := by
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl <;> first | contradiction | simp
    rw [he, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, ha'.1]
    exact (div_le_one hg.pos |>.mpr (by linarith [hg.large])).trans (by linarith [hg.large])
lemma core_sep (hg : Geometry A R) {x : U A} (hx : InCore R x)
    {a : ℂ} (ha : a ∈ holes A R) :
    1 / R ≤ dist (x : ℂ) a := by
  rcases holes_cases hg ha with ha' | ha'
  · exact hx.le_dist ha'
  · exact (div_le_div_of_nonneg_right (by norm_num) hg.pos.le).trans
      (holes_gap hg hx.norm_le ha'.1)
structure Region (A : Finset ℂ) (R : ℝ) (Ω : Set ℂ) : Prop where
  geo : Geometry A R
  open_target : IsOpen Ω
  sub : Ω ⊆ U (holes A R)
  margin {y : U A} : InCore R y → ball (y : ℂ) (1 / R^2) ⊆ Ω
variable {Ω : Set ℂ}
lemma full_region (hg : Geometry A R) : Region A R (U (holes A R)) where
  geo := hg
  open_target := isOpen_U _
  sub := subset_rfl
  margin hy a ha ha' := by
    rw [mem_ball, dist_comm] at ha
    exact ha.not_ge ((one_div_le_one_div_of_le hg.pos (le_self_pow₀ hg.one_le (by decide))).trans
      (core_sep hg hy ha'))
lemma Region.core_mem (h : Region A R Ω) {y : U A} (hy : InCore R y) :
    (y : ℂ) ∈ Ω :=
  h.margin hy (mem_ball_self (one_div_pos.mpr (pow_pos h.geo.pos _)))
lemma Region.subU (h : Region A R Ω) : Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)
structure Model (Ω : Set ℂ) (R : ℝ) (h : ℕ) (x : U A) where
  region : Region A R Ω
  four : 4 ≤ h
  core_x : InCore R x
  f : ℂ → ℂ
  cov : Disc.Cover Ω x D f
variable {x : U A} {h : ℕ}
lemma exists_model (hregion : Region A R Ω) (hh : 4 ≤ h) (hx : InCore R x) :
    Nonempty (Model Ω R h x) := by
  have hne : -(2 * R : ℂ) ≠ 2 * R := by
    exact_mod_cast show -(2 * R) ≠ 2 * R by linarith [hregion.geo.pos]
  obtain ⟨f, hf⟩ := exists_cover hregion.open_target (hregion.core_mem hx)
    (fun ha => hregion.sub ha (holes_left _ _)) (fun hb => hregion.sub hb (holes_right _ _)) hne
  exact ⟨⟨hregion, hh, hx, f, hf⟩⟩
def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖)
lemma exp_depth {z : ℂ} (hz : z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖ := by
  rw [depth, neg_neg, Real.exp_log (sub_pos.mpr (mem_D.mp hz))]
lemma depth_nonneg {z : ℂ} (hz : z ∈ D) : 0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (mem_D.mp hz).le)
    (sub_le_self _ (norm_nonneg _)))
@[simp] public lemma depth_zero : depth 0 = 0 := by simp [depth]
def ratio (A : Finset ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ∏ a ∈ holes A R, ((y - a) / (x - a))
private lemma ratio_self {u : ℂ} (hu : u ∈ U (holes A R)) :
    ratio A R u u = 1 :=
  Finset.prod_eq_one fun _ ha =>
    div_self (sub_ne_zero.mpr (fun e => hu (e.symm ▸ ha)))
private lemma ratio_mul {u v : ℂ} (hu : u ∈ U (holes A R)) (hv : v ∈ U (holes A R)) :
    ratio A R u v * ratio A R v u = 1 := by
  rw [ratio, ratio, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (fun e : u = a => hu (e.symm ▸ ha))) |>.trans
    (div_self (sub_ne_zero.mpr (fun e => hv (e.symm ▸ ha))))
def Decay (A : Finset ℂ) (R : ℝ) (y : ℂ) (δ : ℝ) : Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R, δ = dist y a
lemma Decay.nonneg {y : ℂ} {δ : ℝ} (hd : Decay A R y δ) : 0 ≤ δ := by
  rcases hd with rfl | ⟨_, -, rfl⟩
  · exact zero_le_one
  · exact dist_nonneg
variable {y : ℂ} {Z δ : ℝ}
private lemma ratio_bound (hg : Geometry A R) (hx : InCore R x)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    ‖ratio A R x y‖ ≤ Z ^ (3 * (A.card + 2)) * δ := by
  have Z1 := hg.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  have fac (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z * dist y a := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ dist y a / (1/R) :=
        div_le_div_of_nonneg_left dist_nonneg (one_div_pos.mpr hg.pos) (core_sep hg hx ha)
      _ ≤ _ := by rw [one_div, div_inv_eq_mul, mul_comm]; gcongr
  have fac' (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]
    refine (fac a ha).trans (mul_le_mul_of_nonneg_left ?_ Zp.le)
    calc
      dist y a ≤ 3 * Z := by linarith [dist_le_norm_add_norm y a, holes_norm hg ha]
      _ ≤ Z^2 := by rw [sq]; gcongr; linarith [hg.large]
  obtain ⟨a, ha, he⟩ : ∃ a ∈ holes A R, ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 * δ := by
    rcases hd with rfl | ⟨a, ha, rfl⟩
    · exact ⟨_, holes_left A R, by rw [mul_one]; exact fac' _ (holes_left ..)⟩
    · exact ⟨a, ha, (fac a ha).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ Z1 (by decide)) dist_nonneg)⟩
  rw [ratio, norm_prod, ← Finset.prod_erase_mul _ _ ha]
  calc
    _ ≤ (∏ _b ∈ (holes A R).erase a, Z^3) * (Z^3 * δ) := by
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ hb => fac' _ (Finset.mem_of_mem_erase hb))) he (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ => Z^3) ha, Finset.prod_const, ← pow_mul]
      have := hd.nonneg
      gcongr; exact holes_card ..
lemma ratio_lower (hg : Geometry A R) (hx : InCore R x)
    {w : U A} (hw : InCore R w) :
    1 ≤ ‖ratio A R x w‖ * R ^ (3 * (A.card + 2)) := by
  have hu := (full_region hg).core_mem hx
  have hv := (full_region hg).core_mem hw
  calc
    _ = ‖ratio A R x w‖ * ‖ratio A R w x‖ := by rw [← norm_mul, ratio_mul hu hv, norm_one]
    _ ≤ _ := by
      gcongr
      simpa using ratio_bound hg hw le_rfl hx.norm_le (.inl rfl)
namespace Model
variable (m : Model Ω R h x)
def weight (z : ℂ) : ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h
lemma weight_zero : m.weight 0 = 1 := by
  rw [weight, m.cov.base, ratio_self (m.region.sub (m.region.core_mem m.core_x)), one_pow,
    dslope_same, one_mul, div_self (m.cov.deriv_ne_zero zero_D), one_pow]
lemma weight_diag {z : ℂ} (hz : z ≠ 0) (he : m.f z = x) : m.weight z = 0 := by
  rw [weight, dslope_of_ne _ hz, slope_def_field, he, m.cov.base, sub_self, zero_div,
    mul_zero, zero_div, zero_pow (by have := m.four; omega)]
lemma weight_diff : DifferentiableOn ℂ m.weight D := by
  have ratio_d : DifferentiableOn ℂ (fun z => ratio A R x (m.f z)) D := by
    unfold ratio
    exact DifferentiableOn.fun_finsetProd (fun a _ => (m.cov.diff.sub_const _).div_const _)
  exact (((ratio_d.pow _).mul
    ((Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).mpr m.cov.diff)).div
    (m.cov.diff.deriv open_D) (fun _ => m.cov.deriv_ne_zero)).pow _
variable {z : ℂ}
lemma local_dslope {w : ℂ} (hw : ‖w‖ ≤ 1/2000) (hz : z ∈ ball w (1/2000)) :
    ‖dslope m.f w z‖ ≤ R^22 := by
  have hg := m.region.geo
  have sub : ball w (1/2000) ⊆ ball 0 (1/1000) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have bound (v : ℂ) (hv : v ∈ ball w (1/2000)) : ‖m.f v‖ ≤ R^20 := by
    refine schottky_small hg.large m.cov.diff (by rw [m.cov.base]; exact m.core_x.norm_le)
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_left A R))
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_right A R))
      (mem_ball_zero_iff.mp (sub hv)).le
  have map : MapsTo m.f (ball w (1/2000)) (closedBall (m.f w) (2 * R^20)) :=
    fun v hv => (dist_le_norm_add_norm _ _).trans
      (by linarith [bound v hv, bound w (mem_ball_self (by norm_num))])
  refine (Complex.norm_dslope_le_div_of_mapsTo_ball
    (m.cov.diff.mono (sub.trans (ball_subset_ball (by norm_num)))) map hz).trans ?_
  have hs : (4000 : ℝ) ≤ R^2 := (show (4000:ℝ) ≤ 100^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hg.large _)
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hg.pos.le 20)]
lemma dslope_bound (hZ : R ≤ Z) (hz : ‖m.f z‖ ≤ Z) :
    ‖dslope m.f 0 z‖ ≤ Z ^ 22 := by
  have g := m.region.geo
  rcases lt_or_ge ‖z‖ (1/2000) with h | h
  · exact (m.local_dslope (by norm_num) (mem_ball_zero_iff.mpr h)).trans
      (pow_le_pow_left₀ g.pos.le hZ _)
  · rw [dslope_of_ne _ (norm_pos_iff.mp (by linarith)), slope_def_field, norm_div, sub_zero,
      m.cov.base]
    have Zl := g.large.trans hZ
    calc
      _ ≤ (Z + Z) / (1/2000) := by
          gcongr
          exact (norm_sub_le ..).trans (add_le_add hz (m.core_x.norm_le.trans hZ))
      _ = Z * 4000 := by ring
      _ ≤ Z * Z^21 := mul_le_mul_of_nonneg_left (calc
          (4000:ℝ) ≤ 100^2 := by norm_num
          _ ≤ Z^2 := by gcongr
          _ ≤ Z^21 := by gcongr <;> linarith) (by linarith)
      _ = _ := by ring
def mass (z : ℂ) : ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)
lemma mass_nonneg (z : ℂ) : 0 ≤ m.mass z := by
  unfold mass; positivity
lemma norm_weight_le (hz : z ∈ D) : ‖m.weight z‖ ≤ m.mass z :=
  le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by have := depth_nonneg hz; positivity))
variable {ρ : ℝ}
private lemma decay_factor (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω) (i : Fiber m.f y) :
    (ρ / ‖deriv m.f i.z‖ / 40 * Real.exp (depth i.z / 2)) ^ h ≤
      (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
  set b := ρ / ‖deriv m.f i.z‖ / 40
  have bp : 0 ≤ b := by unfold b; positivity
  have bd : b ≤ Real.exp (-depth i.z) := by
    have hy := m.cov.lower_deriv_gap i.mem hp (by rwa [i.overS])
    have dd := (div_le_iff₀' (norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem))).mpr hy
    rw [exp_depth i.mem]
    unfold b
    linarith [sq_nonneg (1 - ‖i.z‖), mem_D.mp i.mem]
  have ble (u : ℝ) (hu : u ≤ depth i.z) : b * Real.exp u ≤ 1 := by
    calc
      _ ≤ Real.exp (-depth i.z) * Real.exp (depth i.z) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (b * Real.exp (depth i.z / 2)) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (ble _ (by linarith [depth_nonneg i.mem])) m.four
    _ = (b * (b * Real.exp (depth i.z))) ^ 2 := by
      have eq : Real.exp (depth i.z / 2) ^ 2 = Real.exp (depth i.z) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [← eq]; ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right bp (ble _ le_rfl)
lemma sum_mass_of_dslope (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M)
    {S : Finset (Fiber m.f y)} (hs : ∀ i ∈ S, ‖dslope m.f 0 i.z‖ ≤ M) :
    ∑ i ∈ S, m.mass i.z ≤ (‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)) ^ h := by
  let C := ‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)
  have Cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ S, C ^ h * (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.decay_factor hp sub i) (pow_nonneg Cp h))
      rw [mass, weight, norm_pow, norm_div, norm_mul, norm_pow, i.overS,
        show depth i.z * h / 2 = h * (depth i.z / 2) by ring, Real.exp_nat_mul,
        ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ ‖ratio A R x y‖ ^ 20 * M / ‖deriv m.f i.z‖ * Real.exp (depth i.z / 2) := by
          gcongr; exact hs i hi
        _ = _ := by unfold C; field_simp
    _ ≤ C ^ h := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg Cp h) (m.cov.packing hp sub S)
private lemma sum_mass (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ)
    (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤
      (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h := by
  have g := m.region.geo
  have Z1 := g.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  refine le_trans (m.sum_mass_of_dslope hp sub (by positivity)
    (fun i _ => m.dslope_bound hZ (by rwa [i.overS]))) ?_
  have dp := hd.nonneg
  gcongr
  calc
    _ ≤ (Z ^ (3 * (A.card + 2)) * δ) ^ 20 * (Z ^ 22 * Z / ρ) := by
      gcongr
      · exact ratio_bound g m.core_x hZ hy hd
      · linarith [g.large]
    _ = Z ^ (3 * (A.card + 2) * 20 + 23) * δ ^ 20 / ρ := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by gcongr; omega
def total (y : ℂ) : ℝ :=
  ∑' i : Fiber m.f y, m.mass i.z
lemma total_nonneg (y : ℂ) : 0 ≤ m.total y :=
  tsum_nonneg (fun _ => m.mass_nonneg _)
lemma fiber_empty (hy : y ∉ Ω) : IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.overS ▸ m.cov.maps i.mem)⟩
lemma total_out (hy : y ∉ Ω) : m.total y = 0 := by
  have := m.fiber_empty hy
  simp [total]
lemma summable_mass (y : ℂ) : Summable (fun i : Fiber m.f y => m.mass i.z) := by
  by_cases hy : y ∈ Ω
  · obtain ⟨_, hp, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
    exact summable_of_sum_le (fun _ => m.mass_nonneg _)
      (m.sum_mass hp sub (le_max_left ..) (le_max_right ..) (.inl rfl))
  · have := m.fiber_empty hy
    let : Fintype (Fiber m.f y) := Fintype.ofIsEmpty
    exact (hasSum_fintype _).summable
lemma sum_mass_le_total (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤ m.total y :=
  (m.summable_mass y).sum_le_tsum _ (fun _ _ => m.mass_nonneg _)
lemma total_bound (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h :=
  (m.summable_mass y).tsum_le_of_sum_le (m.sum_mass hp sub hZ hy hd)
lemma locally_bounded_total (hy : y ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 y, m.total w ≤ C := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  let Z := max R (‖y‖ + r)
  refine ⟨(Z ^ (100 * (A.card + 2)) * 1 ^ 20 / (r/2)) ^ h, ?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hr)] with w hw
  rw [mem_ball] at hw
  exact m.total_bound (half_pos hr) ((ball_subset_ball' (by linarith)).trans sub)
    (le_max_left ..)
    (le_trans (by rw [dist_eq_norm] at hw; linarith [norm_le_norm_sub_add w y]) (le_max_right ..))
    (.inl rfl)
lemma total_core {w : U A} (hw : InCore R w) :
    m.total w ≤ (R ^ (110 * (A.card + 2))) ^ h := by
  have R1 := m.region.geo.one_le
  have Rp := one_pos.trans_le R1
  refine (m.total_bound (by positivity) (m.region.margin hw) le_rfl hw.norm_le (.inl rfl)).trans ?_
  rw [one_pow, mul_one, one_div, div_inv_eq_mul, ← pow_add]
  gcongr; omega
lemma total_full (full : U (holes A R) ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ Z ^ (100 * (A.card + 2) * h) * δ ^ 2 := by
  have Zp := m.region.geo.pos.trans_le hZ
  by_cases hy' : y ∈ Ω
  case neg => rw [m.total_out hy']; positivity
  obtain ⟨a, ha, hmin⟩ := (holes A R).exists_min_image (dist y) ⟨_, holes_left A R⟩
  let d := min 1 (dist y a)
  have dp : 0 < d := lt_min one_pos (dist_pos.mpr (fun he => m.region.sub hy' (he.symm ▸ ha)))
  have d1 : d ≤ 1 := min_le_left ..
  have sd (b) (hb : b ∈ holes A R) : d ≤ dist y b :=
    (min_le_right ..).trans (hmin b hb)
  have sub : ball y d ⊆ Ω := by
    intro z hz
    rw [mem_ball, dist_comm] at hz
    exact full (fun he => hz.not_ge (sd z he))
  have ddec : Decay A R y d := by
    rcases min_choice 1 (dist y a) with e | e
    · exact .inl e
    · exact .inr ⟨a, ha, e⟩
  have dd : d ≤ δ := by
    rcases hd with rfl | ⟨_, hb, rfl⟩
    · exact d1
    · exact sd _ hb
  refine (m.total_bound dp sub hZ hy ddec).trans ?_
  rw [mul_div_assoc, show d^20 / d = d^19 by field_simp, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one dp.le d1 (show 2 ≤ 19 * h by have := m.four; omega)).trans
      (pow_le_pow_left₀ dp.le dd _)) (by positivity)
private lemma dist_dslope (z : ℂ) :
    dist (m.f z) x = ‖z‖ * ‖dslope m.f 0 z‖ := by
  rw [dist_eq_norm, ← m.cov.base, ← sub_smul_dslope, norm_smul, sub_zero]
private lemma small_two (g : Geometry A R) : 1 / R^2 < 1/2000 :=
  one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (show (2000:ℝ) < 100^2 by norm_num)
      (pow_le_pow_left₀ (by norm_num) g.large _))
variable {s : ℂ → ℂ}
private lemma small_branch (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hz : ‖z‖ < 1 / R^24) :
    s (m.f z) = z := by
  have g := m.region.geo
  have Rp := g.pos
  have lt : 1 / R^24 < 1/2000 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one_le (by decide))) (small_two g)
  have sub : ball 0 (1 / R^24) ⊆ D := ball_subset_ball (by linarith)
  have map : MapsTo m.f (ball 0 (1 / R^24)) (ball (x : ℂ) (1 / R^2)) := by
    intro w hw
    rw [mem_ball, m.dist_dslope]
    have le := m.local_dslope (by norm_num : ‖(0 : ℂ)‖ ≤ _) (ball_subset_ball lt.le hw)
    calc
      _ ≤ ‖w‖ * R^22 := by gcongr
      _ < 1 / R^24 * R^22 := by gcongr; exact mem_ball_zero_iff.mp hw
      _ = _ := by field_simp
  exact (m.cov.lift_unique differentiableOn_id (hs.diff.comp (m.cov.diff.mono sub) map)
    (fun _ hw => (hs.rightInv (map hw)).symm) (mem_ball_self (by positivity)) zero_D
    (by rw [Function.comp_apply, m.cov.base, sx]; rfl) (mem_ball_zero_iff.mpr hz)).symm
private lemma off_dslope (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R)
    (i : Fiber m.f y) (hne : i.z ≠ s y) :
    ‖dslope m.f 0 i.z‖ ≤ 1 / R^176 := by
  have lo : 1 / R^24 ≤ ‖i.z‖ := by
    by_contra! bad
    exact hne ((m.small_branch hs sx bad).symm.trans (congrArg _ i.overS))
  have Rp := m.region.geo.pos
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 1 / R^24)]
  calc
    _ ≤ ‖i.z‖ * ‖dslope m.f 0 i.z‖ := by gcongr
    _ ≤ 1 / overhead R := by rw [← m.dist_dslope, i.overS]; exact hy
    _ = _ := by rw [one_div_mul_one_div, ← pow_add]; rfl
private lemma direct_lower (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R) (hy' : y ∈ ball (x : ℂ) (1 / R^2)) :
    depth (s y) ≤ 1 ∧
      (‖ratio A R x y‖ ^ 20 / R^24) ^ h ≤ ‖m.weight (s y)‖ := by
  have g := m.region.geo
  have Rp := g.pos
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs.diff
    (R₂ := 1) (by rw [sx]; exact hs.maps.mono_right ball_subset_closedBall) hy'
  rw [sx, dist_zero_right, one_div_one_div] at d
  have ly : ‖s y‖ ≤ 1/2000 := by
    refine d.trans (le_trans ?_ (small_two g).le)
    calc
      _ ≤ R^2 * (1 / overhead R) := by gcongr
      _ ≤ R^2 * (1 / R^4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ g.one_le (by decide))) (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [← neg_le_neg_iff, ← Real.exp_le_exp, exp_depth (hs.maps hy'), Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr (Real.add_one_le_exp 1)).trans
      (by linarith)
  have hi : ‖deriv m.f (s y)‖ ≤ R^22 := by
    rw [← dslope_same]
    exact m.local_dslope ly (mem_ball_self (by norm_num))
  have lo : 1 / R^2 ≤ ‖dslope m.f 0 (s y)‖ := by
    by_cases e : s y = 0
    · rw [e, dslope_same]
      exact m.cov.lower_deriv zero_D (by positivity)
        (by rw [m.cov.base]; exact m.region.margin m.core_x)
    rw [div_le_iff₀' (by positivity)]
    have ds := m.dist_dslope (s y)
    rw [hs.rightInv hy'] at ds
    rw [ds] at d
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr e)
  rw [weight, norm_pow, norm_div, norm_mul, norm_pow, hs.rightInv hy']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have dp := norm_pos_iff.mpr (m.cov.deriv_ne_zero (hs.maps hy'))
  calc
    _ = ‖ratio A R x y‖ ^ 20 * (1 / R^2) / R^22 := by field_simp
    _ ≤ _ := by gcongr
theorem dominant {w : U A} (hw : InCore R w) (hy : dist x w ≤ 1 / overhead R) :
    (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) ∧
    ∃ (s : ℂ → ℂ) (i : Fiber m.f w),
      Branch m.f D (ball (x : ℂ) (1 / R^2)) s ∧ s x = 0 ∧ s w = i.z ∧ depth i.z ≤ 1 ∧
      1 ≤ ‖m.weight i.z‖ * (R ^ (110 * (A.card + 2))) ^ h ∧
      ∀ S : Finset (Fiber m.f w), i ∉ S →
        ∑ j ∈ S, ‖m.weight j.z‖ ≤ (1/10 : ℝ) ^ h * ‖m.weight i.z‖ := by
  have g := m.region.geo
  have Rp := g.pos
  rw [dist_comm] at hy
  have hy' : (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) :=
    hy.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith [g.large]) (by decide)))
  obtain ⟨s, hs, sx⟩ := m.cov.branch_at (m.region.margin m.core_x)
    (mem_ball_self (by positivity)) ⟨0, zero_D, m.cov.base⟩
  let i : Fiber m.f w := ⟨s w, hs.maps hy', hs.rightInv hy'⟩
  obtain ⟨l, lo⟩ := m.direct_lower hs sx hy hy'
  refine ⟨hy', s, i, hs, sx, rfl, l, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← mul_pow]
    apply one_le_pow₀
    calc
      1 ≤ (‖ratio A R x w‖ * R ^ (3 * (A.card + 2))) ^ 20 :=
        one_le_pow₀ (ratio_lower g m.core_x hw)
      _ = ‖ratio A R x w‖ ^ 20 / R^24 * R ^ (24 + 3 * (A.card + 2) * 20) := by
        rw [mul_pow, pow_add, pow_mul R (3 * (A.card + 2)), ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one_le (by omega)) (by positivity)
  · intro S hS
    have ds (j) (hj : j ∈ S) := m.off_dslope hs sx hy j
      (fun e => hS ((Fiber.ext e : j = i) ▸ hj))
    refine le_trans (Finset.sum_le_sum fun j _ => m.norm_weight_le j.mem) ?_
    refine (m.sum_mass_of_dslope (by positivity) (m.region.margin hw) (by positivity) ds).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← mul_pow, mul_comm (1 / 10 : ℝ), div_eq_mul_one_div (‖ratio A R x w‖ ^ 20),
      mul_assoc]
    refine pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    field_simp
    exact le_trans (by norm_num : (40:ℝ)*10 ≤ 100^2)
      ((pow_le_pow_left₀ (by norm_num) g.large _).trans (pow_le_pow_right₀ g.one_le (by decide)))
private lemma finite_cut (y : ℂ) (T : ℝ) :
    {i : Fiber m.f y | depth i.z ≤ T}.Finite := by
  by_cases hy : y ∈ Ω
  case neg =>
    have := m.fiber_empty hy
    exact toFinite _
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  have sub' : closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ := summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev : ∀ᶠ i : Fiber m.f y in cofinite, ¬ depth i.z ≤ T := by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b := hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem, Real.exp_le_exp.mpr (neg_le_neg he)]))
    have := norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he
def cut (y : ℂ) (T : ℝ) : Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset
lemma mem_cut {T : ℝ} {i : Fiber m.f y} :
    i ∈ m.cut y T ↔ depth i.z ≤ T := by simp [cut]
end Model
end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.ModerateSpec ===
section
noncomputable section
open Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)
section
variable {A : Finset ℂ} {x : U A} {M : Type*}
def Hol [NormedAddCommGroup M] [NormedSpace ℂ M] (q : ∀ y, πpath x y → M) : Prop :=
  ∀ {y} (p : πpath x y),
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)
end
class ModerateClaim : Prop where
  extend {A : Finset ℂ} {R : ℝ}
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {q : ∀ y, πpath x y → M} {d : ℕ} :
    Geometry A R → InCore R x → Hol q →
    (∃ C : ℝ, ∀ y p, ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) →
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * B
variable {A : Finset ℂ} {x : U A}
lemma Hol.smul {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) :
    Hol (x := x) (fun y p => D y • q y p) := by
  intro y p
  refine AnalyticAt.smul ?_ (hq p)
  exact (hD y).congr ((eventually_coe_toU y).mono fun z hz => congrArg D hz.symm)
variable [ModerateClaim] {R : ℝ}
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma ModerateClaim.with_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) (hxD : D x ≠ 0)
    (hg : Geometry A R) (hx : InCore R x)
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {d : ℕ} (hgr : ∃ C : ℝ, ∀ (y : U A) p, ‖D y‖ * ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * (‖D y‖ / ‖D x‖) * B := by
  let f (y : U A) (p : πpath x y) := (D y / D x) • q y p
  have hf : Hol f := hq.smul (D := fun z => D z / D x) fun y =>
    (hD y).div analyticAt_const hxD
  have hfgr : ∃ C : ℝ, ∀ y p, ‖f y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d := by
    obtain ⟨C, hC⟩ := hgr
    refine ⟨C / ‖D x‖, fun y p => ?_⟩
    dsimp only [f]
    rw [norm_smul, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC y p) (norm_nonneg _)
  obtain ⟨P, hpoly, hPx, hP⟩ := ModerateClaim.extend hg hx hf hfgr
  refine ⟨P, hpoly, ?_, ?_⟩
  · simpa [f, hxD] using hPx
  · intro y hy N B hB
    rw [mul_assoc]
    apply hP y hy N
    intro p
    dsimp only [f]
    rw [map_smul_eq_mul, norm_div]
    exact mul_le_mul_of_nonneg_left (hB p) (by positivity)
omit [ModerateClaim] in
lemma exists_bound_moderate_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, ContinuousAt D (y : ℂ))
    (hne : ∀ y : U A, D y ≠ 0)
    (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : U A, InCore R x → InCore R y →
      R ^ extra A * (‖D y‖ / ‖D x‖) ≤ L := by
  have hd : Continuous (fun y : U A => D y) := continuous_iff_continuousAt.mpr fun y =>
    (hD y).comp continuous_subtype_val.continuousAt
  have hc : Continuous (fun p : U A × U A => R ^ extra A * (‖D p.2‖ / ‖D p.1‖)) :=
    continuous_const.mul ((hd.comp continuous_snd).norm.div (hd.comp continuous_fst).norm
      (fun _ => norm_ne_zero_iff.mpr (hne _)))
  obtain ⟨L, hL⟩ := ((isCompact_core A hR).prod (isCompact_core A hR)).bddAbove_image hc.continuousOn
  exact ⟨max L 1, lt_max_of_lt_right one_pos, fun x y hx hy =>
    (hL ⟨(x,y), ⟨hx,hy⟩, rfl⟩).trans (le_max_left ..)⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Trace ===
section
noncomputable section
open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model
open Disc
variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)
private abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩
private def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _
variable {y w v : U A}
private lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.overS.symm
private lemma convex_D : Convex ℝ D := convex_ball ..
private def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)
def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩
def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i
private lemma link_eq (i : Fiber m.f y) (j : Fiber m.f w) (p : Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)) := by
  rw [link, mk_cast, mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))
private lemma link_trans (i : Fiber m.f y) (j : Fiber m.f w) (k : Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k := by
  rw [link, link, link, ← πpath.cast_trans, ← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]
lemma path_origin : m.path m.origin = refl x := by
  have e := m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)
lemma path_trans {B : Set ℂ} (hc : Convex ℝ B) (sub : B ⊆ Ω)
    (hy : (y : ℂ) ∈ B) (hw : (w : ℂ) ∈ B)
    {s : ℂ → ℂ} (hs : Branch m.f D B s)
    {i : Fiber m.f y} {j : Fiber m.f w} (hi : s y = i.z) (hj : s w = j.z) :
    (m.path i).trans (direct y w) = m.path j := by
  suffices e : m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z : B) : D := ⟨s z, hs.maps z.2⟩
  have cs : Continuous S := hs.diff.continuousOn.domRestrict.subtype_mk _
  let p := segPathRep (s := B) ⟨y, hy⟩ ⟨w, hw⟩ (hc.segment_subset hy hw)
  let q : Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2
lemma short_of_lift (i : Fiber m.f y)
    {g : unitInterval → ℂ} (g0 : g 0 = 0) (g1 : g 1 = i.z)
    (cg : Continuous g) (hg : ∀ t, g t ∈ D)
    {n : ℕ} (hn : 0 < n) {S : ℝ}
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) →
      ∀ a b : U A, m.f (g s) = a → m.f (g t) = b → Edge S a b) :
    Short S n (m.path i) := by
  let p : Path (m.pt m.origin) (m.pt i) :=
    { toFun := fun t => ⟨g t, hg t⟩
      continuous_toFun := cg.subtype_mk _
      source' := Subtype.ext g0
      target' := Subtype.ext g1 }
  rw [path, m.link_eq _ _ p]
  exact short_of_motion hn fun s t d => h s t d _ _ rfl rfl
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)
def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i
lemma term_origin (q : πpath x x → M) :
    m.term q m.origin = q (refl x) := by
  rw [term, path_origin]
  simp [origin, m.weight_zero]
lemma term_off_origin (q : πpath x x → M) (i : Fiber m.f x) (hi : i ≠ m.origin) :
    m.term q i = 0 := by
  rw [term, m.weight_diag (fun e => hi (Fiber.ext e)) i.overS, zero_smul]
lemma fiberSum_diag (q : πpath x x → M) :
    m.fiberSum q = q (refl x) := by
  rw [fiberSum, tsum_eq_single _ (m.term_off_origin q), m.term_origin]
variable {q : πpath x y → M} {C : ℝ}
private lemma seminorm_sum {N : Seminorm ℂ M} (hC : 0 ≤ C) (s : Finset (Fiber m.f y))
    (hq : ∀ i ∈ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term, map_smul_eq_mul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)
lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (hq : ∀ i, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C := by
  by_cases h : Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum, tsum_eq_zero_of_not_summable h, map_zero]
  exact mul_nonneg (m.total_nonneg y) hC
lemma tail [FiniteDimensional ℂ M]
    (hsum : Summable (m.term q)) (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (s : Finset (Fiber m.f y))
    (hq : ∀ i ∉ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q - ∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  classical
  refine le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp
    (hsum.hasSum.sub_const _)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Function.comp_apply, ← Finset.sum_sdiff_eq_sub ht]
  exact m.seminorm_sum hC _ fun i hi => hq i (Finset.mem_sdiff.mp hi).2
def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C
omit [NormedSpace ℂ M] in
lemma growth_of_bounded (hC : 0 ≤ C) (hq : ∀ p, ‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have := depth_nonneg i.mem; positivity)))
lemma summable_term [CompleteSpace M] (hq : m.Growth q C) :
    Summable (m.term q) := by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term, norm_smul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
lemma norm_fiberSum [FiniteDimensional ℂ M] (hC : 0 ≤ C) (hq : m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq
open Classical in
def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0
variable {u : ∀ y, πpath x y → M}
lemma push_at (u : ∀ y, πpath x y → M) (v : U A) :
    m.push u v = m.fiberSum (u v) :=
  dif_pos v.prop
lemma push_diag (u : ∀ y, πpath x y → M) :
    m.push u x = u x (refl x) := by
  rw [push_at, fiberSum_diag]
lemma norm_push [FiniteDimensional ℂ M] {z : ℂ}
    (hC : 0 ≤ C) (hq : ∀ hz : z ∈ U A, m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C := by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC
def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)
variable {V : Set ℂ}
private lemma continuesOn {B : Set ℂ} (hu : Continues u V)
    (hc : Convex ℝ B) (sub : B ⊆ U A) (sub' : B ⊆ V)
    (hy : (y : ℂ) ∈ B) (p : πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B := by
  intro z hz
  let w : U A := ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg : segment ℝ (y : ℂ) w ⊆ U A := (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc, hb]
theorem push_diff [CompleteSpace M] {z : ℂ} (hz : z ∈ Ω)
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z := by
  obtain ⟨B, hB⟩ := m.locally_bounded_total hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub : ball z r ⊆ Ω := fun _ hb => (hball hb).1.1
  have subU := sub.trans m.region.subU
  let y : U A := ⟨z,m.region.subU hz⟩
  have hy : (y : ℂ) ∈ ball z r := mem_ball_self hr
  obtain ⟨s, hs, hsi, equiv⟩ := m.cov.branches hr sub
  let g (i : Fiber m.f y) (b : ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i) : DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S : Finset (Fiber m.f y)) (b : ℂ) := ∑ i ∈ S, g i b
  have pt (b : ℂ) (hb : b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S, ‖F S b‖ ≤ B * C := by
    let w : U A := ⟨b,subU hb⟩
    have gr : m.Growth (u w) C := (hball hb).2.2 _
    obtain ⟨e, he⟩ : ∃ e : Fiber m.f y ≃ Fiber m.f w, ∀ i, (e i).z = s i w := equiv w hb
    have eq (i : Fiber m.f y) : g i b = m.term (u w) (e i) := by
      change g i w = _
      rw [term, he, ← m.path_trans (convex_ball ..) sub hy
        (show (w : ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq, push_at]
      exact e.hasSum_iff.mpr (m.summable_term gr).hasSum
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding, m.term (u w) j‖ := by simp [F, eq]
        _ ≤ m.total w * C := m.seminorm_sum (N := normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C := B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i), fun b hb => (pt b hb).2 S⟩
variable (M₀ : Model (U (holes A R)) R 4 x)
private lemma moderate_mass {z : ℂ} {δ : ℝ} (hd : Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2 := by
  have g := M₀.region.geo
  rw [← mul_pow]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  have hZ : R ≤ R * (1 + ‖z‖) := le_mul_of_one_le_right g.pos.le hz
  have hZ' : ‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by unfold extra; omega)) (sq_nonneg _)
variable [FiniteDimensional ℂ M]
private lemma moderate_diff {z : ℂ}
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z := by
  by_cases hz : z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz : M₀.push u z = 0 := by
    have h := M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz), zero_mul, norm_le_zero_iff] at h
    exact h
  let g (b : ℂ) := R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg : Continuous g := by unfold g; fun_prop
  have gz : g z = 0 := by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module, vz, sub_zero, norm_smul, norm_inv, ← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)
private lemma moderate_poly {d : ℕ} (hu : Hol u) (hC : 0 ≤ C)
    (hg : ∀ y p, ‖u y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    Poly (d + extra A) (M₀.push u) := by
  have diff : Differentiable ℂ (M₀.push u) := by
    intro z
    refine M₀.moderate_diff univ_mem (fun _ _ => hu)
      (by positivity : 0 ≤ C * (1 + (‖z‖ + 1)) ^ d) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < ‖z‖ + 1 by simp))] with b hb hb'
    exact M₀.growth_of_bounded (by positivity) fun p => (hg _ p).trans (by gcongr)
  refine Poly.of_growth diff (C := R ^ extra A * C) (fun z => ?_)
  have ub := M₀.moderate_mass (z := z) (.inl rfl)
  refine le_trans (M₀.norm_push (by positivity : 0 ≤ C * (1 + ‖z‖) ^ d)
    (fun _ => M₀.growth_of_bounded (by positivity) (hg _))) ?_
  refine (mul_le_mul_of_nonneg_right ub (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
open Poincare
theorem ModerateClaim.assemblyStep : ModerateClaim := by
  constructor
  intro A R M _ _ _ x q d hg hx hq hgr
  obtain ⟨C, hC⟩ := hgr
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  refine ⟨m.push q, ?_, m.push_diag q, ?_⟩
  · exact m.moderate_poly hq (le_max_right C 0) (fun y p =>
      (hC y p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · intro y hy N B hB
    have hB0 : 0 ≤ B := (apply_nonneg N _).trans (hB (direct x y))
    rw [m.push_at]
    refine (m.seminorm_fiberSum N hB0 (fun i => (hB _).trans
      (le_mul_of_one_le_left hB0 (Real.one_le_exp (by have := depth_nonneg i.mem; positivity))))).trans ?_
    refine mul_le_mul_of_nonneg_right ((m.total_core hy).trans ?_) hB0
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg.one_le (by unfold extra; omega)
theorem SeparatorClaim.assemblyStep.{u} : SeparatorClaim.{u} := by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R, hg, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  let q (y) (i : S y) (p : πpath x y) : ℂ := if i = T p s then 1 else 0
  have growth (y i) : m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by unfold q; split <;> simp
  refine ⟨fun y i => m.fiberSum (q y i), ?_, ?_, ?_, ?_⟩
  · simp [m.fiberSum_diag, q, hrefl]
  · intro i hi
    simp [m.fiberSum_diag, q, hrefl, hi]
  · intro y i
    let u (w) := q w (T (direct y w) i)
    have hu : Model.Continues u (bubble y) := by
      intro w hw p
      refine (analyticAt_const (v := u w p)).congr ?_
      have seg := ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans
        (bubble_subset y)
      filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
      unfold u q
      rw [← hb, htrans, htrans]
      simp
    have diff : DifferentiableOn ℂ (m.push u) (bubble y) := fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    refine (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr ?_
    filter_upwards [eventually_coe_toU y] with b hb
    exact (congrArg (m.push u) hb.symm).trans (m.push_at u _)
  · refine ⟨extra A, R ^ extra A, pow_pos hg.pos _, fun y i => ?_⟩
    refine (m.norm_fiberSum zero_le_one (growth y i)).trans ?_
    simpa using m.moderate_mass (z := y) (.inl rfl)
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Cauchy ===
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
section
variable [NormedSpace ℝ E] [CompleteSpace E]
theorem average_closure {ι : Type*} {s : Set (ι → E)} (hs : Convex ℝ s)
    {f : ι → ℂ → E} (hr : 0 ≤ r)
    (hf : ∀ i, ContinuousOn (f i) (sphere c r))
    (hm : ∀ b ∈ sphere c r, (fun i => f i b) ∈ s) :
    (fun i => Real.circleAverage (f i) c r) ∈ closure s := by
  refine mem_closure_iff.mpr fun V ho hV => ?_
  obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp ho _ hV
  let R : (ι → E) →ₗ[ℝ] (I → E) :=
    { toFun := fun a i => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (b : ℂ) := R (fun i => f i b)
  have cg : ContinuousOn g (sphere c r) := continuousOn_pi.mpr fun i => hf i
  have avg := circleAverage_mem_closure (hs.linear_image R) hr cg
    (fun b hb => ⟨_, hm b hb, rfl⟩)
  have op : IsOpen (univ.pi (fun i : I => u i)) :=
    isOpen_set_pi finite_univ (fun i _ => (hu i i.2).1)
  have mem : Real.circleAverage g c r ∈ univ.pi (fun i : I => u i) := by
    intro i _
    change ContinuousLinearMap.proj (R := ℝ) i (Real.circleAverage g c r) ∈ _
    rw [← ContinuousLinearMap.circleAverage_comp_comm _ (cg.circleIntegrable hr)]
    exact (hu i i.2).2
  obtain ⟨_, ha, a, ha', rfl⟩ := mem_closure_iff.mp avg _ op mem
  exact ⟨a, sub (fun i hi => ha ⟨i,hi⟩ trivial), ha'⟩
end
variable [NormedSpace ℂ E] {V : Set ℂ}
theorem average_diff [CompleteSpace E]
    (ho : IsOpen V) (hr : 0 ≤ r) {f : ℂ → ℂ → E}
    (hf : ∀ z ∈ V, ContinuousOn (f z) (sphere c r))
    (hd : ∀ b ∈ sphere c r, DifferentiableOn ℂ (fun z => f z b) V)
    {M : ℝ} (hM : ∀ z ∈ V, ∀ b ∈ sphere c r, ‖f z b‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Real.circleAverage (f z) c r) V := by
  classical
  let g (z : ℂ) := if z ∈ V then f z else fun _ => 0
  have cg (z) : ContinuousOn (g z) (sphere c r) := by
    unfold g; split
    · exact hf z ‹_›
    · exact continuousOn_const
  let G (z : ℂ) := Real.circleAverage (g z) c r
  let s := {u : ℂ → E | DifferentiableOn ℂ u V ∧ ∀ z ∈ V, ‖u z‖ ≤ M}
  have hs : Convex ℝ s := by
    rintro u ⟨du,bu⟩ v ⟨dv,bv⟩ a b ha hb hab
    refine ⟨(du.const_smul a).add (dv.const_smul b), fun z hz => ?_⟩
    exact mem_closedBall_zero_iff.mp (convex_closedBall (0:E) M
      (mem_closedBall_zero_iff.mpr (bu z hz))
      (mem_closedBall_zero_iff.mpr (bv z hz)) ha hb hab)
  have : (𝓝[s] G).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (average_closure hs hr cg (fun b hb => ?_))
    exact ⟨(hd b hb).congr (fun z hz => by simp [g,hz]),
      fun z hz => by simpa [g,hz] using hM z hz b hb⟩
  have diff : DifferentiableOn ℂ G V :=
    Disc.holomorphic_of_bounded ho (L := 𝓝[s] G) (F := id) (C := M) self_mem_nhdsWithin
      (fun z _ => (continuous_apply z).continuousWithinAt)
  exact diff.congr fun z hz => by simp [G,g,hz]
structure Loop where
  c : ℂ
  r : ℝ
  pos : 0 < r
namespace Loop
variable (L : Loop)
def rim : Set ℂ := sphere L.c L.r
def ind (z : ℂ) : ℂ := if dist z L.c < L.r then 1 else 0
def cauchy (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => ((b - L.c) / (b - z)) • f b) L.c L.r
private def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r
variable {f : ℂ → E} {z : ℂ}
private lemma ne (hz : z ∉ L.rim) {b} (hb : b ∈ L.rim) : b ≠ z :=
  fun e => hz (e ▸ hb)
private lemma kernel_cont (hz : z ∉ L.rim) :
    ContinuousOn (fun b => (b - L.c) / (b - z)) L.rim :=
  (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const)
    (fun _ hb => sub_ne_zero.mpr (L.ne hz hb))
private lemma ind_local (hz : z ∉ L.rim) :
    ∀ᶠ w in 𝓝 z, w ∉ L.rim ∧ L.ind w = L.ind z := by
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr h)] with w hw
    exact ⟨(mem_ball.mp hw).ne, by simp [ind, h, mem_ball.mp hw]⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist
      (continuous_const (y := L.c)))).eventually_mem h] with w hw
    change L.r < dist w L.c at hw
    exact ⟨hw.ne', by simp [ind, h.not_gt, hw.not_gt]⟩
variable [CompleteSpace E]
private lemma avg_kernel (hz : z ∉ L.rim) (a : E) :
    Real.circleAverage (fun b => ((b - L.c) / (b - z)) • a) L.c L.r =
      L.ind z • a := by
  unfold ind
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · rw [if_pos h, one_smul]
    exact DiffContOnCl.circleAverage_smul_div (f := fun _ => a)
      ⟨differentiableOn_const _, continuousOn_const⟩ (by rwa [abs_of_pos L.pos])
  · rw [if_neg h.not_gt, zero_smul]
    rw [DiffContOnCl.circleAverage]
    · simp
    rw [abs_of_pos L.pos]
    apply DifferentiableOn.diffContOnCl
    refine ((differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
      (fun b hb => sub_ne_zero.mpr (fun e => ?_))).smul (differentiableOn_const _)
    subst b
    exact h.not_ge (closure_ball_subset_closedBall hb)
private lemma regular_eq (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    L.regular f z = L.cauchy f z - L.ind z • f z := by
  have kc := L.kernel_cont hz
  rw [regular, cauchy, ← L.avg_kernel hz,
    ← Real.circleAverage_fun_sub]
  swap
  · exact (kc.smul hf).circleIntegrable L.pos.le
  swap
  · exact (kc.smul continuousOn_const).circleIntegrable L.pos.le
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos L.pos]
  intro b hb
  dsimp only
  rw [dslope_of_ne _ (L.ne hz hb), slope_def_module, smul_smul, ← smul_sub, div_eq_mul_inv]
private lemma cauchy_diff (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    DifferentiableAt ℂ (L.cauchy f) z := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (isClosed_sphere.isOpen_compl.mem_nhds hz)
  have cont : ContinuousOn (fun p : ℂ × ℂ => ((p.2 - L.c) / (p.2 - p.1)) • f p.2)
      (closedBall z r ×ˢ L.rim) := by
    exact ((continuousOn_snd.sub continuousOn_const).div
      (continuousOn_snd.sub continuousOn_fst)
      (fun _ hp => sub_ne_zero.mpr (L.ne (sub hp.1) hp.2))).smul
      (hf.comp continuousOn_snd fun _ hp => hp.2)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ..).prod
    (isCompact_sphere ..)).exists_bound_of_continuousOn cont
  unfold cauchy
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le
    (fun w hw => (L.kernel_cont (sub (ball_subset_closedBall hw))).smul hf) ?_
    (fun _ hw _ hb => hM (_,_) ⟨ball_subset_closedBall hw, hb⟩)
  intro b hb
  exact ((differentiableOn_const _).div (differentiableOn_id.const_sub _)
    (fun _ hw => sub_ne_zero.mpr (L.ne (sub (ball_subset_closedBall hw)) hb))).smul
    (differentiableOn_const _)
private lemma regular_diff (ho : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (sub : L.rim ⊆ V) (hz : z ∈ V) :
    DifferentiableAt ℂ (L.regular f) z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let K := closedBall z r ∪ L.rim
  have hc : IsCompact K := (isCompact_closedBall ..).union (isCompact_sphere ..)
  have hK : K ⊆ V := union_subset hball sub
  have inc : ball z r ⊆ K := subset_union_of_subset_left ball_subset_closedBall _
  have ll : LocallyLipschitzOn K f := by
    intro w hw
    obtain ⟨C,s,hs,h⟩ :=
      (hf.analyticAt (ho.mem_nhds (hK hw))).contDiffAt.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨C,hC⟩ := ll.exists_lipschitzOnWith_of_compact hc
  have d (w) (hw : w ∈ V) : DifferentiableOn ℂ (dslope f w) V :=
    (Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr hf
  unfold regular
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le (fun w hw =>
    (continuousOn_id.sub continuousOn_const).smul
      ((d w (hK (inc hw))).continuousOn.mono sub)) ?_ (M := L.r * C) ?_
  · intro b hb
    apply DifferentiableOn.const_smul
    refine ((d b (sub hb)).mono (inc.trans hK)).congr ?_
    intro w _
    rcases eq_or_ne b w with rfl | hne
    · rfl
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  · intro w hw b hb
    rw [norm_smul, ← dist_eq_norm, mem_sphere.mp hb]
    apply mul_le_mul_of_nonneg_left _ L.pos.le
    rcases eq_or_ne b w with rfl | hne
    · rw [dslope_same]
      exact norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_ball.mem_nhds hw) inc) hC
    · rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv,
        ← dist_eq_norm, inv_mul_le_iff₀ (dist_pos.mpr hne), ← dist_eq_norm, mul_comm]
      exact hC.dist_le_mul b (.inr hb) w (inc hw)
private lemma tendsto_regular (hf : ContinuousOn f L.rim) :
    Tendsto (L.regular f) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hf
  have lim := tendsto_dist_right_cocompact_atTop L.c
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (a := L.r * M)
      (tendsto_atTop_add_const_right _ (-L.r) lim))
  filter_upwards [lim.eventually (eventually_gt_atTop L.r)] with z hz
  have hn : z ∉ L.rim := hz.ne'
  rw [L.regular_eq hf hn, ind, if_neg hz.not_gt, zero_smul, sub_zero, cauchy,
    ← mem_closedBall_zero_iff, ← isClosed_closedBall.closure_eq]
  refine circleAverage_mem_closure (convex_closedBall ..) L.pos.le
    ((L.kernel_cont hn).smul hf) ?_
  intro b hb
  rw [mem_closedBall_zero_iff, norm_smul, norm_div, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere.mp hb, div_mul_eq_mul_div]
  have den : dist z L.c + -L.r ≤ dist b z := by
    rw [dist_comm b]
    linarith [dist_triangle z b L.c, mem_sphere.mp hb]
  exact div_le_div₀ (mul_nonneg L.pos.le ((norm_nonneg _).trans (hM _ hb)))
    (mul_le_mul_of_nonneg_left (hM _ hb) L.pos.le) (sub_pos.mpr hz) den
end Loop
variable {ι : Type*} [Fintype ι]
theorem formula [CompleteSpace E] {f : ℂ → E} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V)
    (L : ι → Loop) (a : ι → ℂ) (sub : ∀ i, (L i).rim ⊆ V)
    (cycle : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0)
    {w : ℂ} (hw : ∀ i, w ∉ (L i).rim) :
    (∑ i, a i • (L i).cauchy f w) = (∑ i, a i * (L i).ind w) • f w := by
  have cont (i) := hf.continuousOn.mono (sub i)
  let G (z) := ∑ i, a i • (L i).regular f z
  have eq (z) (hz : ∀ i, z ∉ (L i).rim) :
      G z = (∑ i, a i • (L i).cauchy f z) - (∑ i, a i * (L i).ind z) • f z := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(L i).regular_eq (cont i) (hz i), smul_sub, smul_smul]
  have lim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ => ((L i).tendsto_regular (cont i)).const_smul (a i))
  have diff : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ V
    · exact DifferentiableAt.fun_sum fun i _ =>
        ((L i).regular_diff ho hf (sub i) hz).const_smul _
    · have hn (i) : z ∉ (L i).rim := fun hb => hz (sub i hb)
      have d : DifferentiableAt ℂ (fun b => ∑ i, a i • (L i).cauchy f b) z :=
        DifferentiableAt.fun_sum fun i _ => ((L i).cauchy_diff (cont i) (hn i)).const_smul _
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.mpr (fun i => (L i).ind_local (hn i))] with b hb
      rw [eq b (fun i => (hb i).1)]
      simp only [fun i => (hb i).2, cycle z hz, zero_smul, sub_zero]
  exact sub_eq_zero.mp ((eq w hw).symm.trans (diff.apply_eq_of_tendsto_cocompact w lim))
variable {κ : Type*} {g : κ → ℂ} {p : κ → Seminorm ℂ E} {d : κ → ℝ} {n : ℕ}
def TestContour (n : ℕ) (g : κ → ℂ) (p : κ → Seminorm ℂ E)
    (d : κ → ℝ) (f : ℂ → E) (L : Loop) : Prop :=
  ∀ b ∈ L.rim, ∃ Q, Poly n Q ∧ Q b = f b ∧
    ∀ y, L.r / dist b (g y) * p y (Q (g y)) ≤ d y
variable [FiniteDimensional ℂ E] {f : ℂ → E}
private lemma loop_approx (L : Loop) (hf : ContinuousOn f L.rim)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, g y ∉ L.rim)
    (extn : TestContour n g p d f L) :
    PolyApprox (n-1) g p d (fun y => L.cauchy f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  change _ ∈ {q | PolyApprox (n-1) g p d q}
  rw [← (PolyApprox.isClosed _ g hp d).closure_eq]
  unfold Loop.cauchy
  refine average_closure (PolyApprox.convex ..) L.pos.le
    (fun y => (L.kernel_cont (hg y)).smul hf) ?_
  intro b hb
  obtain ⟨Q, hQ, hQb, hcost⟩ := extn b hb
  obtain ⟨P, hP, hdiv⟩ := hQ.divide b
  refine ⟨_, hP.const_smul (b - L.c), fun y => ?_⟩
  have ne : b - g y ≠ 0 := sub_ne_zero.mpr (L.ne (hg y) hb)
  have eq :
      ((b - L.c) / (b - g y)) • f b - (b - L.c) • P (g y) =
        ((b - L.c) / (b - g y)) • Q (g y) := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← smul_sub, ← hQb,
      ← neg_sub (Q (g y)) (Q b), ← hdiv, ← neg_smul, neg_sub, smul_smul, div_mul_cancel₀ _ ne]
  rw [eq, map_smul_eq_mul, norm_div, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hb]
  exact hcost y
structure Cycle (V : Set ℂ) (L : ι → Loop) (a : ι → ℂ) : Prop where
  op : IsOpen V
  sub : ∀ i, (L i).rim ⊆ V
  norm : ∀ i, ‖a i‖ = 1
  vanishing : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0
structure Inside (L : ι → Loop) (a : ι → ℂ) (z : ℂ) : Prop where
  off : ∀ i, z ∉ (L i).rim
  ind : ∑ i, a i * (L i).ind z = 1
variable {L : ι → Loop} {a : ι → ℂ}
theorem Cycle.approx (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, Inside L a (g y))
    (extn : ∀ i, TestContour n g p d f (L i)) :
    PolyApprox (n-1) g p (fun y => Fintype.card ι * d y) (fun y => f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  have eq (y) : ∑ i, a i • (L i).cauchy f (g y) = f (g y) := by
    rw [formula hc.op hf L a hc.sub hc.vanishing (hg y).off, (hg y).ind, one_smul]
  have approx (i) := (loop_approx (L i) (hf.continuousOn.mono (hc.sub i)) hp
    (fun y => (hg y).off i) (extn i)).smul (a i)
  simpa [eq, hc.norm] using PolyApprox.sum Finset.univ (fun i _ => approx i)
variable {A : Finset ℂ} {J K : Set (U A)} {N : U A → Seminorm ℂ E} {x : U A}
theorem Cycle.interpolate (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    {m : ℕ} (hm : 0 < m) {B e : ℝ} (he : 0 ≤ e)
    (extn : Extends J N n B)
    (sub : K ⊆ J) (hx : x ∈ K)
    (subJ : V ⊆ (fun z : U A => (z : ℂ)) '' J)
    (enclosed : ∀ y ∈ K, Inside L a y)
    (cost : ∀ i (b : U A), (b : ℂ) ∈ (L i).rim → ∀ y ∈ K,
      (L i).r / dist b y * ((dist y x / dist b x) ^ m * (B * N b (f b))) ≤ e) :
    ∃ P, Poly (m + n - 1) P ∧ P x = f x ∧
      ∀ y ∈ K, N y (f y - P y) ≤ Fintype.card ι * e := by
  classical
  let d (y : K) := if y.val = x then 0 else e
  let g (y : K) := (y.val : ℂ)
  have test (i) : TestContour (m + n) g (fun y => N y) d f (L i) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := subJ (hc.sub i hz)
    obtain ⟨Q,hQ,hQb,hQcost⟩ := extn.poly hb (f b)
    have pow : Poly m (fun z : ℂ => ((z - x) / ((b : ℂ) - x)) ^ m) :=
      (Poly.pow_id m).comp_linear
        ((Poly.id.sub (Poly.const _)).mul_const _)
    refine ⟨_, pow.smul hQ, ?_, ?_⟩
    · have ne := (L i).ne ((enclosed x hx).off i) hz
      rw [hQb, div_self (sub_ne_zero.mpr ne), one_pow, one_smul]
    · rintro ⟨y,hy⟩
      rw [map_smul_eq_mul, norm_pow, norm_div, ← dist_eq_norm, ← dist_eq_norm]
      dsimp only [d,g]
      split
      · subst y; simp [hm.ne']
      refine le_trans ?_ (cost i b hz y hy)
      simp only [Subtype.dist_eq]
      gcongr
      · exact div_nonneg (L i).pos.le dist_nonneg
      · exact hQcost y (sub hy)
  obtain ⟨P, hP, hcost⟩ := hc.approx (g := g) (p := fun y => N y) hf (fun y => extn.sep (sub y.prop))
    (fun y => enclosed y y.prop) test
  refine ⟨P,hP,?_,?_⟩
  · refine (sub_eq_zero.mp (extn.sep (sub hx) _ (le_antisymm ?_ (apply_nonneg ..)))).symm
    simpa [d,g] using hcost ⟨x,hx⟩
  · intro y hy
    exact (hcost ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_left (by unfold d; split <;> simp [he]) (by positivity))
end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Trim ===
section
noncomputable section
open Set Metric
open Real (exp)
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
open CircleCycle Poincare
structure Plan (A : Finset ℂ) (R X : ℝ) (h : ℕ) (B T : ℝ) : Prop where
  geo : Geometry A R
  X1 : 1 ≤ X
  four : 4 ≤ h
  Bdef : B = R ^ 6
  Tdef : T = B ^ 3 * X
variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}
namespace Plan
variable (P : Plan A R X h B T)
include P
lemma Xp : 0 < X := one_pos.trans_le P.X1
lemma h1 : (1:ℝ) ≤ h := by exact_mod_cast show 1 ≤ h from (by have := P.four; omega)
lemma hp : (0:ℝ) < h := one_pos.trans_le P.h1
lemma B_big : 100000 * R ^ 2 ≤ B := by
  rw [P.Bdef, show R ^ 6 = R ^ 4 * R ^ 2 by ring]
  gcongr
  exact le_trans (by norm_num : (100000:ℝ) ≤ 100 ^ 4)
    (pow_le_pow_left₀ (by norm_num) P.geo.large 4)
lemma B_lin : 100000 * R ≤ B :=
  le_trans (by gcongr; exact le_self_pow₀ P.geo.one_le (by decide)) P.B_big
lemma B_large : 100000 ≤ B := by linarith [P.B_lin, P.geo.one_le]
lemma B1 : 1 ≤ B := by linarith [P.B_large]
lemma Bp : 0 < B := one_pos.trans_le P.B1
lemma T_sq : 100 * B ^ 2 ≤ T := calc
  _ ≤ B * B ^ 2 := by gcongr; linarith [P.B_large]
  _ ≤ T := by
    rw [P.Tdef, ← pow_succ']
    exact le_mul_of_one_le_right (by have := P.Bp; positivity) P.X1
lemma T_lin : 100 * B ≤ T :=
  le_trans (by gcongr; exact le_self_pow₀ P.B1 (by decide)) P.T_sq
lemma T_X : 100 * X ≤ T := by
  rw [P.Tdef]
  have := P.Xp
  gcongr
  exact le_trans (by linarith [P.B_large]) (le_self_pow₀ P.B1 (by decide))
lemma T1 : 1 ≤ T := by linarith [P.T_X, P.X1]
lemma Tp : 0 < T := one_pos.trans_le P.T1
lemma budget (k : ℕ) (hk : k ≤ 30) : B ^ k ≤ overhead R := by
  rw [P.Bdef, ← pow_mul]
  exact pow_le_pow_right₀ P.geo.one_le (by omega)
lemma budget_lin : 2 * B ≤ overhead R :=
  le_trans (by
    rw [sq]
    have := P.Bp
    gcongr; linarith [P.B_large]) (P.budget 2 (by decide))
lemma budget_T : 2 * T ≤ overhead R * X := by
  rw [P.Tdef, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (P.budget 4 (by decide))) P.Xp.le
  rw [pow_succ' B 3]
  have := P.Bp
  gcongr; linarith [P.B_large]
private lemma outer_large : 100 * R ≤ exp T := by
  linarith [Real.add_one_le_exp T, P.T_lin, P.B_lin, P.geo.one_le]
private lemma inner_small : exp (-T) ≤ (1 / R) / 100 := by
  rw [Real.exp_neg, div_div, mul_comm, ← one_div]
  have := P.geo.pos
  exact one_div_le_one_div_of_le (by positivity) P.outer_large
private lemma inner_one : exp (-T) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.Tp.le)
end Plan
def domain (A : Finset ℂ) (R T : ℝ) : Set ℂ :=
  {z | ‖z‖ < 2 * exp T ∧ ∀ a ∈ holes A R, exp (-T) / 2 < dist z a}
namespace Plan
variable (P : Plan A R X h B T) {z : ℂ}
include P
lemma region : Region A R (domain A R T) where
  geo := P.geo
  open_target := by
    unfold domain
    rw [ofPred_and, ofPred_forall]
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  sub z hz ha := (hz.2 z ha).not_ge (by rw [dist_self]; positivity)
  margin := by
    intro y hy z hz
    have hz' : dist (y : ℂ) z < (1/R)/2 := by
      rw [dist_comm]
      refine (mem_ball.mp hz).trans_le ?_
      rw [div_div, sq]
      have := P.geo.pos
      gcongr; linarith [P.geo.large]
    constructor
    · have h := (div_le_one P.geo.pos).mpr P.geo.one_le
      rw [dist_comm, dist_eq_norm] at hz'
      linarith [norm_le_norm_sub_add z (y : ℂ), hy.norm_le, P.outer_large, P.geo.one_le]
    · intro a ha
      linarith [P.inner_small, Real.exp_pos (-T), dist_triangle (y : ℂ) z a, core_sep P.geo hy ha]
private lemma margin (hn : ‖z‖ ≤ exp T)
    (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  intro w hw
  rw [mem_ball] at hw
  constructor
  · rw [dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w z, P.inner_one, Real.add_one_le_exp T, P.Tp]
  · intro a ha
    rw [dist_comm] at hw
    linarith [dist_triangle z w a, hd a ha]
private lemma exp_two : 4 * exp T ≤ exp (2 * T) := by
  rw [two_mul, Real.exp_add]
  gcongr
  linarith [P.outer_large, P.geo.one_le]
lemma domain_dist (hz : z ∈ domain A R T) {a : ℂ} (ha : a ∈ A) :
    exp (-(2*T)) ≤ dist z a ∧ dist z a ≤ exp (2*T) := by
  constructor
  · refine le_trans ?_ (hz.2 a (holes_sub _ _ ha)).le
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr
    linarith [P.exp_two, Real.exp_pos T]
  · exact (dist_le_norm_add_norm ..).trans (by
      linarith [hz.1, P.outer_large, P.exp_two, P.geo.norm_le ha, P.geo.one_le])
lemma test_in {y : U A} (hy : (y : ℂ) ∈ domain A R T) :
    InCore (testRadius R X) y where
  norm_le := le_trans (by linarith [P.exp_two, hy.1, Real.exp_pos T])
    (Real.exp_le_exp.mpr P.budget_T)
  le_dist ha := by
    rw [testRadius, one_div, ← Real.exp_neg]
    exact (Real.exp_le_exp.mpr (neg_le_neg P.budget_T)).trans (P.domain_dist hy ha).1
lemma core_sub :
    core A R ⊆ core A (testRadius R X) :=
  core_mono P.geo.pos (testRadius_ge P.geo.one_le P.X1)
end Plan
private abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)
private def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩
private def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1
namespace Plan
variable (P : Plan A R X h B T) {z : ℂ} {a : ℂ}
include P
private lemma near_hole_norm (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ ≤ 3 * R := by
  rw [dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z a, P.inner_one, holes_norm P.geo ha, P.geo.one_le]
private lemma near_hole_inside (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ < exp T := by
  linarith [P.near_hole_norm ha hz, P.outer_large, P.geo.one_le]
private lemma near_hole_unique (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T))
    {b : ℂ} (hb : b ∈ holes A R) (hne : b ≠ a) : exp (-T) < dist z b := by
  have sep := holes_sep P.geo hb ha hne
  rw [show (4:ℝ)/R = 4 * (1/R) by ring] at sep
  linarith [P.inner_small, dist_triangle b z a, dist_comm b z, Real.exp_pos (-T)]
private lemma curve_margin (i : Circles A R) (hz : z ∈ (curve T i).rim) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  cases i with
  | none =>
    have eq : ‖z‖ = exp T := mem_sphere_zero_iff_norm.mp hz
    exact P.margin eq.le (fun a ha => le_of_not_gt
      (fun bad => (P.near_hole_inside ha bad.le).ne eq))
  | some a =>
    have eq : dist z a = exp (-T) := hz
    refine P.margin (P.near_hole_inside a.prop eq.le).le (fun b hb => ?_)
    rcases eq_or_ne b a.val with rfl | hne
    · exact eq.ge
    exact (P.near_hole_unique a.prop eq.le hb hne).le
omit P in
private lemma index_far (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ∑ i : Circles A R, sign i * (curve T i).ind z = if ‖z‖ < exp T then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_zero]
  · simp [curve, sign, Loop.ind]
  · intro a _
    simp [curve, Loop.ind, (hd a a.prop).not_gt]
private lemma cycle : Cycle (domain A R T) (curve T : Circles A R → _) sign where
  op := P.region.open_target
  sub i _ hz := P.curve_margin i hz (mem_ball_self (by positivity))
  norm i := by cases i <;> simp [sign]
  vanishing z hz := by
    by_cases hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a
    · rw [index_far hd, if_neg]
      intro bad
      exact hz (P.margin bad.le hd (mem_ball_self (by positivity)))
    push Not at hd
    obtain ⟨a, ha, bad⟩ := hd
    rw [Fintype.sum_option, Finset.sum_eq_single_of_mem (⟨a,ha⟩ : holes A R) (Finset.mem_univ _)]
    · simp [curve, sign, Loop.ind, bad, P.near_hole_inside ha bad.le]
    · intro b _ hne
      have hb := P.near_hole_unique ha bad.le b.prop (fun e => hne (Subtype.ext e))
      simp [curve, Loop.ind, hb.not_gt]
private lemma inside (y : U A) (hy : InCore R y) :
    Inside (curve T : Circles A R → _) sign y := by
  have lt : ‖(y : ℂ)‖ < exp T := by linarith [hy.norm_le, P.outer_large, P.geo.one_le]
  have hd (a) (ha : a ∈ holes A R) : exp (-T) < dist (y : ℂ) a := by
    linarith [P.inner_small, core_sep P.geo hy ha, Real.exp_pos (-T)]
  constructor
  · rintro (_|a) hbad
    · exact lt.ne (mem_sphere_zero_iff_norm.mp hbad)
    · exact (hd a a.prop).ne' hbad
  · rw [index_far (fun a ha => (hd a ha).le), if_pos lt]
private lemma circles_card : (Fintype.card (Circles A R) : ℝ) ≤ exp (T * h) := by
  rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_mul_of_one_le_right P.Tp.le P.h1))
  have : ((holes A R).card : ℝ) ≤ A.card + 2 := by exact_mod_cast holes_card A R
  linarith [P.outer_large, P.geo.card_le, P.geo.one_le]
lemma core_cost :
    (R ^ (110 * (A.card + 2))) ^ h ≤ exp (B * h) := by
  have Rp := P.geo.pos
  rw [mul_comm B, Real.exp_nat_mul]
  gcongr
  calc
    _ ≤ exp R ^ (110 * (A.card + 2)) := by gcongr; linarith [Real.add_one_le_exp R]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have : (A.card : ℝ) + 2 ≤ 2 * R := by linarith [P.geo.card_le, P.geo.large]
      linarith [mul_le_mul_of_nonneg_right this Rp.le, P.B_big, sq_nonneg R]
variable {x : U A} (D : Model (domain A R T) R h x)
lemma core_total {y : U A} (hy : InCore R y) : D.total y ≤ exp (B * h) :=
  (D.total_core hy).trans P.core_cost
private lemma curve_total (i : Circles A R) (hz : z ∈ (curve T i).rim)
    {u d C : ℝ} (hu : 0 ≤ u) (hR : R ≤ exp u) (hzu : ‖z‖ ≤ exp u)
    (hd : Decay A R z (exp d))
    (hc : 200 * R * u + 20 * d + 2 * T ≤ C) :
    D.total z ≤ exp (C * h) := by
  have r : exp (-(2*T)) ≤ exp (-T) / 2 := by
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr; linarith [P.exp_two, Real.exp_pos T]
  refine (D.total_bound (Real.exp_pos _)
    ((ball_subset_ball r).trans (P.curve_margin i hz)) hR hzu hd).trans ?_
  rw [mul_comm C, Real.exp_nat_mul, ← Real.exp_nat_mul u, ← Real.exp_nat_mul d,
    ← Real.exp_add, ← Real.exp_sub, sub_neg_eq_add]
  push_cast
  gcongr
  refine le_trans ?_ hc
  gcongr ?_ * _ + _ + _
  linarith [P.geo.card_le, P.geo.large]
private lemma outer_total
    (hz : z ∈ (curve T (none : Circles A R)).rim) :
    D.total z ≤ exp (B / 10 * T * h) := by
  refine P.curve_total D _ hz P.Tp.le (by linarith [P.outer_large, P.geo.pos])
    (mem_sphere_zero_iff_norm.mp hz).le (.inl Real.exp_zero) ?_
  have : 200 * R + 2 ≤ B / 10 := by linarith [P.B_lin, P.geo.one_le]
  linarith [mul_le_mul_of_nonneg_right this P.Tp.le]
private lemma inner_total (a : holes A R) (hz : z ∈ (curve T (some a)).rim) :
    D.total z ≤ exp (-16 * T * h) := by
  have dz : dist z a = exp (-T) := hz
  have hR : 3 * R ≤ exp (3 * R) := by linarith [Real.add_one_le_exp (3*R)]
  refine P.curve_total D _ hz (by linarith [P.geo.pos]) (by linarith [P.geo.pos])
    ((P.near_hole_norm a.prop dz.le).trans hR) (.inr ⟨a,a.prop,dz.symm⟩) ?_
  linarith [P.T_lin, P.B_big, sq_nonneg R]
variable {b y : U A}
private lemma outer_sep (hb : (b : ℂ) ∈ (curve T (none : Circles A R)).rim)
    (hy : InCore R y) :
    exp T / 2 ≤ dist b y := by
  have hn : ‖(b : ℂ)‖ = exp T := mem_sphere_zero_iff_norm.mp hb
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith [norm_le_norm_sub_add (b : ℂ) y, hy.norm_le, P.outer_large, P.geo.pos]
private lemma inner_sep (a : holes A R) (hb : (b : ℂ) ∈ (curve T (some a)).rim)
    (hy : InCore R y) :
    (1 / R) / 2 ≤ dist b y := by
  have hd : dist (b : ℂ) a = exp (-T) := hb
  rw [dist_comm, Subtype.dist_eq]
  linarith [dist_triangle (y : ℂ) b a, core_sep P.geo hy a.prop,
    P.inner_small, Real.exp_pos (-T)]
private lemma radius_cost (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (curve T i).r / dist b y ≤ exp (T * h) := by
  have lo : (curve T i).r / 2 ≤ dist b y := by
    cases i with
    | none => exact P.outer_sep hb hy
    | some a =>
      change exp (-T)/2 ≤ _
      linarith [P.inner_sep a hb hy, P.inner_small, Real.exp_pos (-T)]
  refine le_trans (b := 2) ?_ ?_
  · rw [div_le_iff₀ (lt_of_lt_of_le (half_pos (curve T i).pos) lo)]; linarith
  · linarith [one_le_mul_of_one_le_of_one_le P.T1 P.h1, Real.add_one_le_exp (T * h)]
private lemma ratio_cost {m : ℕ}
    (ml : B * h ≤ m) (mu : (m:ℝ) ≤ 2 * B * h)
    (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (dist y x / dist b x) ^ m * D.total b ≤ exp (-8 * T * h) := by
  have dy : dist y x ≤ 2 * R := by
    rw [Subtype.dist_eq, two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add hy.norm_le D.core_x.norm_le)
  cases i with
  | none =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp (-(T/2)) := calc
      _ ≤ (2 * R) / (exp T / 2) := by gcongr; exact P.outer_sep hb D.core_x
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), ← mul_div_assoc, ← Real.exp_add]
        linarith [Real.add_one_le_exp (-(T/2) + T), P.T_lin, P.B_lin, P.geo.pos]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.outer_total D hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have b20 : 20 ≤ B := by linarith [P.B_large]
    linarith [mul_le_mul_of_nonneg_right ml P.Tp.le,
      mul_le_mul_of_nonneg_right b20 (mul_nonneg P.Tp.le P.hp.le)]
  | some a =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp B := calc
      _ ≤ (2 * R) / ((1/R) / 2) := by gcongr; exact P.inner_sep a hb D.core_x
      _ = 4 * R ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp B, P.B_big, sq_nonneg R]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.inner_total D a hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right mu P.Bp.le,
      mul_le_mul_of_nonneg_right P.T_sq P.hp.le, mul_nonneg P.Tp.le P.hp.le]
theorem polynomialize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : U A → Seminorm ℂ E}
    (extn : Extends (core A (testRadius R X)) N h (exp (X * h)))
    {F : ℂ → E} (hf : DifferentiableOn ℂ F (domain A R T))
    (bound : ∀ y, N y (F y) ≤ D.total y * exp (2 * X * h)) :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = F x ∧
      ∀ y, InCore R y → N y (F y - Q y) ≤ exp (-3 * T * h) := by
  let m := ⌈B * h⌉₊
  have ml : B * h ≤ m := Nat.le_ceil _
  have one := one_le_mul_of_one_le_of_one_le P.B1 P.h1
  have mu : (m:ℝ) ≤ B * h + 1 := Nat.ceil_lt_add_one (zero_le_one.trans one) |>.le
  have mp : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le one_pos (one.trans ml))
  obtain ⟨Q,hQ,hQx,error⟩ := P.cycle.interpolate hf mp (Real.exp_pos (-4 * T * h)).le
    extn P.core_sub D.core_x
    (fun z hz => ⟨⟨z,P.region.subU hz⟩, P.test_in hz, rfl⟩) P.inside (by
      intro i b hb y hy
      let q := (dist y x / dist b x) ^ m
      have qp : 0 ≤ q := by unfold q; positivity
      have rc := P.radius_cost i hb hy
      have pos := apply_nonneg (N b) (F b)
      calc
        _ ≤ exp (T * h) * (q * (exp (X*h) * (D.total b * exp (2 * X * h)))) := by
          gcongr
          exact bound b
        _ = exp (T * h) * exp (X*h) * exp (2 * X * h) * (q * D.total b) := by ring
        _ ≤ exp (T * h) * exp (X*h) * exp (2 * X * h) * exp (-8 * T * h) := by
          gcongr; exact P.ratio_cost D ml (by linarith) i hb hy
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have : X ≤ T := by linarith [P.T_X, P.Xp]
          linarith [mul_le_mul_of_nonneg_right this P.hp.le])
  · refine ⟨Q, hQ.mono ?_, hQx, fun y hy => (error y hy).trans ?_⟩
    · refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le,
        le_mul_of_one_le_left P.hp.le P.B1]
    · refine (mul_le_mul_of_nonneg_right P.circles_card (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]; exact le_of_eq (by ring)
end Plan
end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Packet ===
section
noncomputable section
open Set Metric Filter
open Real (exp)
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
namespace Trim
open Disc Poincare
variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}
private lemma motion_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hT : 1 ≤ T)
    (bound : ∀ z ∈ D, exp (-(2*T)) ≤ ‖f z‖ ∧ ‖f z‖ ≤ exp (2*T))
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) :
    dist (f z) (f w) ≤ ‖f z‖ / 2 := by
  have fn (u) (hu : u ∈ D) : f u ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (bound u hu).1)
  obtain ⟨g, gd, ge, -⟩ := exists_log one_pos hf fn
  let r := 1 - ‖z‖
  have rp : 0 < r := sub_pos.mpr (mem_D.mp hz)
  rw [dist_comm, dist_eq_norm] at near
  have near' : 100 * ‖w - z‖ ≤ r := by
    refine le_trans ?_ near
    gcongr; linarith
  have map : MapsTo (fun v => v + z) (ball 0 r) D := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    exact mem_D.mpr ((norm_add_le v z).trans_lt (lt_sub_iff_add_lt.mp hv))
  have diff : DifferentiableOn ℂ (fun v => g (v + z) - g z) (ball 0 r) :=
    (gd.comp (differentiableOn_id.add_const _) map).sub_const _
  have re (u) (hu : u ∈ D) : -(2*T) ≤ (g u).re ∧ (g u).re ≤ 2*T := by
    simpa [← ge u hu, Complex.norm_exp, Real.exp_le_exp] using bound u hu
  have re' (v) (hv : v ∈ ball 0 r) : (g (v + z) - g z).re ≤ 4*T := by
    rw [Complex.sub_re]
    linarith [(re _ (map hv)).2, (re _ hz).1]
  have lt : ‖w - z‖ < r := by linarith
  have h := Complex.borelCaratheodory_zero (by linarith : 0 < 4*T) diff re' rp
    (mem_ball_zero_iff.mpr lt) (by simp)
  rw [sub_add_cancel] at h
  have le : ‖g w - g z‖ ≤ 1/4 := by
    refine h.trans ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
    change 100 * T * _ ≤ r at near
    linarith
  have expLe := Complex.norm_exp_sub_one_le (x := g w - g z) (by linarith)
  rw [Complex.exp_sub, ge w hw, ge z hz, div_sub_one (fn z hz), norm_div] at expLe
  rw [dist_comm, dist_eq_norm, div_eq_mul_one_div ‖f z‖, ← div_le_iff₀' (norm_pos_iff.mpr (fn z hz))]
  linarith
private lemma radial (hT : 1 ≤ T) {z : ℂ} (hz : z ∈ D) :
    ∃ g : unitInterval → ℂ, g 0 = 0 ∧ g 1 = z ∧ Continuous g ∧
      (∀ t, g t ∈ D) ∧
      ∀ s t : unitInterval, 200 * T * (depth z * dist s t) ≤ 1 →
        100 * T * dist (g s) (g t) ≤ 1 - ‖g s‖ := by
  obtain ⟨u,un,uz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z‖ • u = z := by
    by_cases e : z = 0
    · exact ⟨1, norm_one, by simp [e]⟩
    have h := norm_pos_iff.mpr e
    refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ h.ne' z⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_cancel₀ h.ne']
  have dn := depth_nonneg hz
  let e (t : unitInterval) := exp (-(depth z * t))
  let g (t) := (1 - e t) • u
  have ng (t) : ‖g t‖ = 1 - e t := by
    have : e t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg dn (unitInterval.nonneg t)))
    rw [norm_smul, un, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr this)]
  refine ⟨g, by simp [g,e], by
      change (1 - exp (-(depth z * 1))) • u = z
      rw [mul_one, exp_depth hz, sub_sub_cancel, uz], by unfold g e; fun_prop,
    fun t => mem_D.mpr (by rw [ng]; exact sub_lt_self _ (Real.exp_pos _)), ?_⟩
  intro s t h
  let d := depth z * ((s:ℝ) - t)
  have ed : |d| = depth z * dist s t := by
    unfold d
    rw [abs_mul, abs_of_nonneg dn]
    rfl
  rw [← ed] at h
  have h1 : |d| ≤ 1 := le_trans
    (le_mul_of_one_le_left (abs_nonneg d) (by linarith : 1 ≤ 200 * T)) h
  have et : e t = exp d * e s := by unfold e d; rw [← Real.exp_add]; congr 1; ring
  rw [ng, sub_sub_cancel, dist_eq_norm]
  unfold g
  rw [← sub_smul, sub_sub_sub_cancel_left, et, ← sub_one_mul, norm_smul, un, mul_one,
    norm_mul, Real.norm_of_nonneg (show 0 ≤ e s from Real.exp_nonneg _), ← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h1) (by linarith))
    (by linarith)
namespace Plan
variable (P : Plan A R X h B T) {x y : U A} (m : Model (domain A R T) R h x)
include P
private lemma motion {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) {a} (ha : a ∈ A) :
    dist (m.f z) (m.f w) ≤ dist (m.f z) a / 2 := by
  rw [← dist_sub_right _ _ a, dist_eq_norm (m.f z) a]
  exact motion_bound (m.cov.diff.sub_const a) P.T1
    (fun _ hu => by simpa only [dist_eq_norm] using P.domain_dist (m.cov.maps hu) ha) hz hw near
private lemma length (i : Fiber m.f y) :
    ∃ n, Short (testRadius R X) n (m.path i) ∧
      (n : ℝ) + 2 ≤ B * T * (1 + depth i.z) := by
  have tp := P.Tp
  have dn := depth_nonneg i.mem
  let s := T * (1 + depth i.z)
  have s1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le P.T1 (by linarith)
  let n := ⌈200 * s⌉₊
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  obtain ⟨g,g0,g1,gc,gd,near⟩ := radial P.T1 i.mem
  refine ⟨n,m.short_of_lift i g0 g1 gc gd (Nat.cast_pos.mp np) ?_, ?_⟩
  · intro u v huv a b ha hb
    have h : 200 * T * (depth i.z * dist u v) ≤ 1 := by
      rw [← mul_assoc]
      calc
        _ ≤ (n : ℝ) * (1 / n) := by
          gcongr
          exact le_trans (by unfold s; linarith) (Nat.le_ceil _)
        _ = _ := by field_simp
    refine ⟨P.test_in (ha ▸ m.cov.maps (gd u)), P.test_in (hb ▸ m.cov.maps (gd v)), ?_, ?_⟩
    · rw [Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd u) (gd v) (near u v h)
    · rw [dist_comm a, Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd v) (gd u) (near v u (by rwa [dist_comm]))
  · have h : (n:ℝ) < 200 * s + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [mul_assoc]
    change _ ≤ B * s
    linarith [mul_le_mul_of_nonneg_right P.B_large (zero_le_one.trans s1)]
private lemma short [CarrierClaim] (i : Fiber m.f y) (hy : InCore R y)
    (hi : depth i.z ≤ 40 * T) :
    Short R ⌈overhead R * X ^ 2⌉₊ (m.path i) := by
  have bp := P.Bp
  have tp := P.Tp
  have cut : 1 + depth i.z ≤ B * T := by
    linarith [P.T1, mul_le_mul_of_nonneg_right P.B_large tp.le]
  have ceil : (⌈R ^ 30⌉₊ : ℝ) ≤ B ^ 6 := by
    rw [show R ^ 30 = B ^ 5 by rw [P.Bdef, ← pow_mul]]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [pow_succ' B 5]
    linarith [mul_le_mul_of_nonneg_right P.B_large (pow_nonneg bp.le 5),
      one_le_pow₀ (n := 5) P.B1]
  obtain ⟨n,hs,hn⟩ := P.length m i
  refine (hs.shrink P.geo m.core_x hy).mono_length
    (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _)))
  push_cast
  calc
    _ ≤ B * T * (B * T) * B^6 := by
      gcongr
      exact hn.trans (by gcongr)
    _ = B ^ 14 * X ^ 2 := by rw [P.Tdef]; ring
    _ ≤ _ := by gcongr; exact P.budget _ (by decide)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ∀ y, πpath x y → E} {N : U A → Seminorm ℂ E}
    (test : Test R X h N q)
include test
private lemma cost (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 4 + 2 * X * h) := by
  obtain ⟨n,hs,hn⟩ := P.length m i
  have b : 4 * (B * T) ≤ overhead R * X := calc
    _ ≤ B * (B * T) := by
      have := P.Bp; have := P.Tp
      gcongr; linarith [P.B_large]
    _ = B ^ 5 * X := by rw [P.Tdef]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.budget _ (by decide)) P.Xp.le
  have d1 : 0 ≤ 1 + depth i.z := by have := depth_nonneg i.mem; positivity
  have le : (n : ℝ) ≤ (1 + depth i.z) / 4 * (overhead R * X) := by
    linarith [mul_le_mul_of_nonneg_right b d1]
  have fee : (n : ℝ) * h / (overhead R * X) ≤ (1 + depth i.z) / 4 * h := by
    rw [div_le_iff₀ (mul_pos (overhead_pos P.geo.pos) P.Xp), mul_right_comm _ (h : ℝ)]
    gcongr
  refine (test.growth hs).trans (Real.exp_le_exp.mpr ?_)
  linarith [le_mul_of_one_le_left P.hp.le P.X1]
private lemma cost' (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (2 * X * h) := by
  rw [← Real.exp_add]
  exact (P.cost m test i).trans (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg (depth_nonneg i.mem) P.hp.le]))
variable [FiniteDimensional ℂ E]
private lemma growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, m.Growth (q y) C := by
  obtain ⟨D,hD,u⟩ := test.extn.uniform (isCompact_core A (testRadius_pos ..))
  refine ⟨D * exp (2 * X * h), by positivity, fun y i => ?_⟩
  rw [mul_left_comm _ D]
  exact (u y (P.test_in (i.overS ▸ m.cov.maps i.mem)) _).trans
    (mul_le_mul_of_nonneg_left (P.cost' m test i) hD.le)
private lemma push_diff :
    DifferentiableOn ℂ (m.push q) (domain A R T) := by
  obtain ⟨C,hC,u⟩ := P.growth m test
  exact fun _ hz =>
    (m.push_diff hz univ_mem (fun _ _ => test.analytic) hC
      (.of_forall fun _ _ => u _)).differentiableWithinAt
private lemma push_bound (y : U A) :
    N y (m.push q y) ≤ m.total y * exp (2 * X * h) := by
  rw [m.push_at]
  exact m.seminorm_fiberSum (N y) (by positivity) (P.cost' m test)
private lemma tail (hy : InCore R y) :
    N y (m.push q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-3 * T * h) := by
  obtain ⟨C,-,u⟩ := P.growth m test
  have sum := m.summable_term (u y)
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  have tb : B ≤ T := by linarith [P.T_lin, P.Bp]
  have small (i) (hi : i ∉ m.cut y (40*T)) :
      N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (-4 * T * h) := by
    have dep := le_of_not_ge (mt (m.mem_cut).mpr hi)
    rw [← Real.exp_add]
    exact (P.cost m test i).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right dep P.hp.le,
        mul_le_mul_of_nonneg_right tx P.hp.le, mul_nonneg P.Tp.le P.hp.le]))
  rw [m.push_at]
  refine (m.tail sum (N y) (by positivity) _ small).trans ?_
  refine (mul_le_mul_of_nonneg_right (P.core_total m hy) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right tb P.hp.le]
private lemma localize :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (Q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-X * h) := by
  obtain ⟨Q,hQ,hQx,herr⟩ := P.polynomialize m test.extn
    (P.push_diff m test) (P.push_bound m test)
  refine ⟨Q,hQ,hQx.trans (m.push_diag q), fun y hy => ?_⟩
  rw [← sub_add_sub_cancel (Q y) (m.push q y)]
  refine (map_add_le_add ..).trans ?_
  rw [← neg_sub (m.push q y) (Q y), map_neg_eq_map]
  refine (add_le_add (herr y hy) (P.tail m test hy)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  linarith [mul_le_mul_of_nonneg_right tx P.hp.le, one_le_mul_of_one_le_of_one_le P.T1 P.h1]
end
end Plan
variable {x y : U A} (m : Model (domain A R T) R h x)
private def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)
private lemma group_norm (s : Finset (Fiber m.f y)) (u : Finset (πpath x y)) :
    ∑ p ∈ u, ‖groupWeights m s p‖ ≤ ∑ i ∈ s, ‖m.weight i.z‖ := by
  classical
  unfold groupWeights
  simp only [Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum (fun p _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Finsupp.single_apply, apply_ite (‖·‖), norm_zero, Finset.sum_ite_eq]
  split <;> simp
private def raw (y : U A) := groupWeights m (m.cut y (40*T))
private lemma raw_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : πpath x y → E) :
    ∑ p ∈ (raw m y).support, raw m y p • q p =
      ∑ i ∈ m.cut y (40*T), m.term q i := by
  change Finsupp.linearCombination ℂ q (raw m y) = _
  rw [raw, groupWeights, map_sum]
  simp [Model.term]
namespace Plan
variable (P : Plan A R X h B T)
include P
private lemma raw_short [CarrierClaim] (hy : InCore R y)
    {p} (hp : p ∈ (raw m y).support) :
    Short R ⌈overhead R * X ^ 2⌉₊ p := by
  classical
  rw [Finsupp.mem_support_iff, raw, groupWeights, Finsupp.finsetSum_apply] at hp
  obtain ⟨i,hi,hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.single_apply] at hpi
  split at hpi
  · subst p
    exact P.short m i hy (m.mem_cut.mp hi)
  · exact absurd rfl hpi
private lemma raw_mass (hy : InCore R y) (s : Finset (πpath x y)) :
    ∑ p ∈ s, ‖raw m y p‖ ≤ exp (overhead R * h) := by
  refine (group_norm m _ _).trans ((Finset.sum_le_sum
    (fun i _ => m.norm_weight_le i.mem)).trans ((m.sum_mass_le_total _).trans
    ((P.core_total m hy).trans ?_)))
  gcongr; linarith [P.budget_lin, P.B1]
private lemma raw_diag : raw m x = Finsupp.single (.refl x) 1 := by
  rw [raw, groupWeights,
    Finset.sum_eq_single_of_mem m.origin (m.mem_cut.mpr (by simp [Model.origin, P.Tp.le]))]
  · rw [m.path_origin]
    simp [Model.origin, m.weight_zero]
  · intro i _ hi
    rw [m.weight_diag (fun e => hi (Fiber.ext e)) i.overS]
    simp
private lemma tiny : (1 / 10 : ℝ)^h * 2 ≤ exp (-(h : ℝ)) := by
  have small : (2:ℝ) * (1 / 10) ≤ exp (-1) := by
    have h := Real.add_one_le_exp (-1/2)
    rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (Real.exp_nonneg _))
  rw [show -(h : ℝ) = h * (-1 : ℝ) by ring, Real.exp_nat_mul, mul_comm]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) small h)
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (by have := P.four; omega)
private lemma raw_near (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    exp (-overhead R * h) ≤ ‖raw m y (direct x y)‖ ∧
      ∀ u : Finset (πpath x y), direct x y ∉ u →
        ∑ p ∈ u, ‖raw m y p‖ ≤ exp (-(h : ℝ)) * ‖raw m y (direct x y)‖ := by
  classical
  obtain ⟨yball,s,i,hs,sx,sy,di,lo,off⟩ := m.dominant hy hxy
  have dir : m.path i = direct x y := by
    have := P.geo.pos
    have eq := m.path_trans (convex_ball ..) (m.region.margin m.core_x)
      (mem_ball_self (by positivity)) yball hs (i := m.origin) sx sy
    rwa [m.path_origin, Path.Homotopic.Quotient.refl_trans, eq_comm] at eq
  let a := m.weight i.z
  let S := (m.cut y (40*T)).erase i
  let w := groupWeights m S
  have eq : raw m y = Finsupp.single (direct x y) a + w := by
    have mem := m.mem_cut.mpr (di.trans (by linarith [P.T1] : (1:ℝ) ≤ 40*T))
    rw [raw, groupWeights, ← Finset.add_sum_erase _ _ mem, dir]
    rfl
  have cost (u : Finset (πpath x y)) :
      ∑ p ∈ u, ‖w p‖ ≤ (1 / 10 : ℝ)^h * ‖a‖ :=
    (group_norm m S u).trans (off S (Finset.notMem_erase _ _))
  have hdir : ‖a‖ ≤ 2 * ‖raw m y (direct x y)‖ := by
    have at_dir := cost {direct x y}
    rw [Finset.sum_singleton] at at_dir
    have small : (1 / 10 : ℝ)^h * 2 ≤ 1 :=
      P.tiny.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.hp.le))
    have n := norm_sub_le (raw m y (direct x y)) (w (direct x y))
    have val : raw m y (direct x y) - w (direct x y) = a := by simp [eq]
    rw [val] at n
    linarith [mul_le_mul_of_nonneg_right small (norm_nonneg a)]
  constructor
  · rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ ‖a‖ * (R ^ (110 * (A.card + 2))) ^ h := lo
      _ ≤ (2 * ‖raw m y (direct x y)‖) * exp (B*h) :=
        mul_le_mul_of_nonneg hdir P.core_cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        gcongr
        have : 2 ≤ exp (B*h) := by
          linarith [Real.add_one_le_exp (B*h), one_le_mul_of_one_le_of_one_le P.B1 P.h1]
        refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le]
  · intro u hu
    calc
      _ = ∑ p ∈ u, ‖w p‖ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ne : direct x y ≠ p := by rintro rfl; exact hu hp
        simp [eq, ne]
      _ ≤ (1 / 10 : ℝ)^h * (2 * ‖raw m y (direct x y)‖) :=
        (cost u).trans (mul_le_mul_of_nonneg_left hdir (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right P.tiny (norm_nonneg _)
private theorem packet [CarrierClaim] : Nonempty (Packet A R X h) := by
  classical
  let m (x : U A) (hx : InCore R x) :=
    Classical.choice (exists_model P.region P.four hx)
  let w (x y : U A) :=
    if h : InCore R x ∧ InCore R y then raw (m x h.1) y else 0
  have val (x y : U A) (hx : InCore R x) (hy : InCore R y) :
      w x y = raw (m x hx) y := dif_pos ⟨hx,hy⟩
  exact ⟨{
    w := w
    short := by
      intro x y p hp
      unfold w at hp
      split at hp
      · rename_i hxy
        exact P.raw_short (m x hxy.1) hxy.2 hp
      · simp at hp
    diag := fun {x} hx => (val x x hx hx).trans (P.raw_diag (m x hx))
    mass := by
      intro x y
      unfold w
      split
      · rename_i hxy
        exact P.raw_mass (m x hxy.1) hxy.2 _
      · simpa using Real.exp_nonneg (overhead R * h)
    direct_lower := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).1
    off_direct := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).2
    localize := by
      intro E _ _ _ x N q hx test
      obtain ⟨Q,hQ,hQx,error⟩ := P.localize (m x hx) test
      refine ⟨Q,hQ,hQx,fun y hy => ?_⟩
      rw [val x y hx hy, raw_eval]
      exact error y hy
  }⟩
end Plan
end Trim
theorem KernelClaim.assemblyStep [CarrierClaim] : KernelClaim := by
  constructor
  intro A R X h hg hX hh
  exact Trim.Plan.packet ⟨hg,hX,hh,rfl,rfl⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end


section
open OAI.NumberTheory.Transcendence.Curves
theorem OMAFold.N74e6beecc8fd.sol_H1 : OMAFold.N74e6beecc8fd.H1 := by
  haveI := Kernel.CarrierClaim.assemblyStep
  haveI := Kernel.KernelClaim.assemblyStep
  exact Continuation.ContinuationClaim.assemblyStep
end
end


-- === FOLDED CHILD H2 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Often ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
namespace Often
scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance : BorelSpace GQ := ⟨rfl⟩
end Often
open scoped Often
abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g
namespace Often
variable {δ δ' : ℝ} {P P' : GQ → Prop}
lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩
lemma of_forall (h : ∀ g, P g) : Often 1 P :=
  ⟨Set.univ, isClopen_univ, by simp, fun g _ => h g⟩
lemma exists_of_pos (h : Often δ P) (hδ : 0 < δ) : ∃ g, P g := by
  obtain ⟨s, -, hle, h⟩ := h
  rcases Set.eq_empty_or_nonempty s with h0|⟨g,hg⟩
  · simpa [h0] using hδ.trans_le hle
  · exact ⟨g, h g hg⟩
lemma comp_mul_left (h : Often δ P) (g : GQ) : Often δ (fun x => P (g*x)) := by
  obtain ⟨s, hs, hδ, h⟩ := h
  refine ⟨(g * ·) ⁻¹' s, hs.preimage (continuous_const.mul continuous_id'), ?_, fun _ hy => h _ hy⟩
  rwa [Measure.real_def, measure_preimage_mul]
lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    infer_instance
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)
lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩
lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)
end Often
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
theorem _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.ext.{_su0} {σ : Type _su0} {d : ℕ} {x y : OAI.NumberTheory.Transcendence.PolyAction.Mon.{_su0} σ d} : Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.PolyAction.Mon.val.{_su0} x) (OAI.NumberTheory.Transcendence.PolyAction.Mon.val.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
variable {σ τ : Type*} {d : ℕ}
namespace Mon
instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
instance : Inhabited (Mon σ d) := ⟨0⟩
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R : Type*} [CommSemiring R]
def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} {d : ℕ}
private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]
variable {R S : Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]
lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]
lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]
lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]
lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}
section
variable [CommMonoid R] [CommMonoid S]
def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]
lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]
lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]
lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_sum, coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum, coeff_monomial, hne, hz]
section subMat
variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)
lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]
lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]
def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp
lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]
lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]
lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]
@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]
@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C]
@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le
section affMat
variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)
lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]
lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]
lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]
lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h
variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open Matrix PolyAction
variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)
def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl
lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAI.NumberTheory.Transcendence.AGL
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

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Chain ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_mat.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] (e : Equiv.{_su2 + 1, _su1 + 1} n m), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm.{_su0, _su1, _su2} K e)) (OAI.NumberTheory.Transcendence.MatrixApprox.basisMap.{_su1, _su2, _su0} K ⇑e) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_inv.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] (e : Equiv.{_su2 + 1, _su1 + 1} n m), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm.{_su0, _su1, _su2} K e)) (OAI.NumberTheory.Transcendence.MatrixApprox.basisMap.{_su2, _su1, _su0} K ⇑(Equiv.symm.{_su2 + 1, _su1 + 1} e)) := by intros; rfl
variable (K m) in
def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {L : Type _su1} {m : Type _su2} {n : Type _su3} [inst : Fintype.{_su2} m] [inst_1 : Fintype.{_su3} n] [inst_2 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} m n K) [inst_3 : Semiring.{_su1} L] {F : Type _su4} [inst_4 : FunLike.{_su4 + 1, _su0 + 1, _su1 + 1} F K L] [inst_5 : RingHomClass.{_su4, _su0, _su1} F K L] (σ : F), Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map.{_su0, _su1, _su2, _su3, _su4} G σ)) (Matrix.map.{_su0, _su1, _su2, _su3} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} G) ⇑σ) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {L : Type _su1} {m : Type _su2} {n : Type _su3} [inst : Fintype.{_su2} m] [inst_1 : Fintype.{_su3} n] [inst_2 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} m n K) [inst_3 : Semiring.{_su1} L] {F : Type _su4} [inst_4 : FunLike.{_su4 + 1, _su0 + 1, _su1 + 1} F K L] [inst_5 : RingHomClass.{_su4, _su0, _su1} F K L] (σ : F), Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map.{_su0, _su1, _su2, _su3, _su4} G σ)) (Matrix.map.{_su0, _su1, _su3, _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} G) ⇑σ) := by intros; rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (H : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su3, _su4, _su0} p q K), Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su3, max _su2 _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker.{_su0, _su1, _su2, _su3, _su4} G H)) (Matrix.kroneckerMap.{_su0, _su0, _su0, _su1, _su2, _su3, _su4} (fun x1 x2 => HMul.hMul.{_su0, _su0, _su0} x1 x2) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su3, _su4, _su0} H)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (H : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su3, _su4, _su0} p q K), Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su3, max _su2 _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker.{_su0, _su1, _su2, _su3, _su4} G H)) (Matrix.kroneckerMap.{_su0, _su0, _su0, _su2, _su1, _su4, _su3} (fun x1 x2 => HMul.hMul.{_su0, _su0, _su0} x1 x2) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su3, _su4, _su0} H)) := by intros; rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose_mat.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose.{_su0, _su1, _su2} G)) (Matrix.transpose.{_su0, _su1, _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose_inv.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose.{_su0, _su1, _su2} G)) (Matrix.transpose.{_su0, _su2, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G)) := by intros; rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits_mat.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Semiring.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (U : Units.{max _su0 _su1} (Matrix.{_su1, _su1, _su0} m m K)), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits.{_su0, _su1} U)) ↑U := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits_inv.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Semiring.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (U : Units.{max _su0 _su1} (Matrix.{_su1, _su1, _su0} m m K)), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits.{_su0, _su1} U)) ↑(Inv.inv.{max _su0 _su1} U) := by intros; rfl
def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {ι : Type _su3} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] [inst_3 : DecidableEq.{_su3 + 1} ι] [inst_4 : Fintype.{_su3} ι] (G : ι → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su3, max _su2 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal.{_su2, _su1, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {ι : Type _su3} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] [inst_3 : DecidableEq.{_su3 + 1} ι] [inst_4 : Fintype.{_su3} ι] (G : ι → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su3, max _su2 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal.{_su1, _su2, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} (G i)) := by intros; rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Semiring.{_su0} K] [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : Fintype.{_su1} ι] {μ : ι → Type _su2} {ν : ι → Type _su3} [inst_3 : (i : ι) → Fintype.{_su2} (μ i)] [inst_4 : (i : ι) → Fintype.{_su3} (ν i)] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (μ i) (ν i) K), Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su2 _su1, max _su3 _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal'.{_su1, _su2, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Semiring.{_su0} K] [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : Fintype.{_su1} ι] {μ : ι → Type _su2} {ν : ι → Type _su3} [inst_3 : (i : ι) → Fintype.{_su2} (μ i)] [inst_4 : (i : ι) → Fintype.{_su3} (ν i)] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (μ i) (ν i) K), Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su2 _su1, max _su3 _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal'.{_su1, _su3, _su2, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} (G i)) := by intros; rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal_inv.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Field.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (f : m → K) (hf : ∀ (i : m), Ne.{_su0 + 1} (f i) 0), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal.{_su0, _su1} f hf)) (Matrix.diagonal.{_su0, _su1} fun i => Inv.inv.{_su0} (f i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal_mat.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Field.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (f : m → K) (hf : ∀ (i : m), Ne.{_su0 + 1} (f i) 0), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal.{_su0, _su1} f hf)) (Matrix.diagonal.{_su0, _su1} f) := by intros; rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (e : Equiv.{_su1 + 1, _su3 + 1} m p) (f : Equiv.{_su2 + 1, _su4 + 1} n q), Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su3, _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex.{_su0, _su1, _su2, _su3, _su4} G e f)) ((Matrix.reindex.{_su0, _su3, _su1, _su2, _su4} e f) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (e : Equiv.{_su1 + 1, _su3 + 1} m p) (f : Equiv.{_su2 + 1, _su4 + 1} n q), Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su3, _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex.{_su0, _su1, _su2, _su3, _su4} G e f)) ((Matrix.reindex.{_su0, _su4, _su2, _su1, _su3} f e) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G)) := by intros; rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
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

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Height ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker
variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
def MatHeight (a : ℝ) (A : X → Matrix m n K) : Prop :=
  ∃ f : Emb K → ℝ, Budget f a ∧ ∀ v x i j, v.abv (A x i j) ≤ exp (f v)
def SmallHeight (a : ℝ) (A : Matrix m n K) : Prop :=
  MatHeight a (fun _ : Unit => A)
variable {a b : ℝ}
theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)
theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)
theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A : X → Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a := by
  refine ⟨MatHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z : X × m × n => A z.1 z.2.1 z.2.2)) (x, i, j)
theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)
namespace MatHeight
variable {A B : X → Matrix m n K}
theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩
theorem nonneg (h : MatHeight a A) : 0 ≤ a :=
  let ⟨_, hf, _⟩ := h
  hf.cost_nonneg
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l
theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)
theorem eval (h : MatHeight a A) (x : X) : SmallHeight a (A x) :=
  h.precomp (fun _ => x)
theorem transpose (h : MatHeight a A) : MatHeight a (fun x => (A x)ᵀ) :=
  h.restrict (fun x i j _ => ⟨x, j, i, rfl⟩)
theorem submatrix (h : MatHeight a A) (f : p → m) (g : q → n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x, f i, g j, rfl⟩)
theorem reindex (h : MatHeight a A) (f : m ≃ p) (g : n ≃ q) :
    MatHeight a (fun x => reindex f g (A x)) := h.submatrix _ _
theorem zero : MatHeight 0 (fun _ : X => (0 : Matrix m n K)) :=
  ⟨_, Budget.zero, by simp⟩
theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem neg (h : MatHeight a A) : MatHeight a (fun x => -A x) := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf, fun v x i j => by simpa using h v x i j⟩
theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))
theorem add (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x + B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_nonneg (by norm_num))).add (hf.add hg),
    fun v x i j => v.abv_add_le ?_ ?_⟩
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
theorem sub (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x - B x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩
section
variable {X' m' n' : ι → Type*} {s : Finset ι}
  {F : ∀ k, X' k → Matrix (m' k) (n' k) K}
  {b : ι → ℝ}
theorem pool (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    ∃ f : Emb K → ℝ, Budget f (∑ k ∈ s, b k) ∧
      ∀ v k, k ∈ s → ∀ x i j, v.abv (F k x i j) ≤ exp (f v) := by
  choose! f hf h using h
  refine ⟨_, Budget.sum hf, fun v k hk x i j =>
    (h k hk v x i j).trans (Real.exp_le_exp.mpr ?_)⟩
  exact Finset.single_le_sum (f := fun l => f l v) (fun l hl => (hf l hl).nonneg v) hk
theorem collect [Fintype ι] (h : ∀ k, MatHeight (b k) (F k))
    (h' : ∀ x i j, A x i j ≠ 0 → ∃ k y l r, A x i j = F k y l r) :
    MatHeight (∑ k, b k) A := by
  obtain ⟨_, hf, h⟩ := pool (s := Finset.univ) (fun k _ => h k)
  refine ⟨_, hf, fun v x i j => ?_⟩
  by_cases hz : A x i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨k, y, l, r, he⟩ := h' x i j hz
  rw [he]
  exact h v k (Finset.mem_univ _) y l r
theorem finset_sum {F : ι → X → Matrix m n K}
    (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    MatHeight ((∑ k ∈ s, b k) + log s.card) (fun x => ∑ k ∈ s, F k x) := by
  obtain ⟨_, hf, h⟩ := pool h
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add hf, fun v x i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact v.abv_sum_le (fun k hk => h v k hk x i j)
variable [Fintype ι]
theorem blockDiagonal [DecidableEq ι] {F : ι → X → Matrix m n K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal (fun k => F k x)) := by
  apply collect h
  simp only [blockDiagonal_apply]
  intro x i j
  split_ifs
  · exact fun _ => ⟨i.2, x, i.1, j.1, rfl⟩
  · simp
theorem blockDiagonal' [DecidableEq ι] {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal' (fun k => F k x)) := by
  apply collect h
  rintro x ⟨k, i⟩ ⟨l, j⟩
  by_cases he : k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact fun _ => ⟨k, x, i, j, rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    simp
theorem piKronecker {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => piKronecker (fun k => F k x)) := by
  choose f hf h using h
  exact ⟨_, Budget.sum (fun k _ => hf k), fun v x i j =>
    v.abv_prod_le (fun k _ => h k v x (i k) (j k))⟩
end
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → X → Matrix m m K} (h : ∀ i ∈ l, MatHeight a (F i)) :
    MatHeight (l.length * (a + log (Fintype.card m)))
      (fun x => (l.map (fun i => F i x)).prod) := by
  induction l with
  | nil => simp [MatHeight.one]
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
end MatHeight
namespace SmallHeight
variable {A B : Matrix m n K}
theorem const (h : SmallHeight a A) : MatHeight a (fun _ : X => A) :=
  MatHeight.precomp h (fun _ => ())
theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab
theorem nonneg (h : SmallHeight a A) : 0 ≤ a := MatHeight.nonneg h
theorem restrict {B : Matrix p q K} (h : SmallHeight a A)
    (h' : ∀ i j, B i j ≠ 0 → ∃ k l, B i j = A k l) : SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(), h' i j hz⟩)
theorem transpose (h : SmallHeight a A) : SmallHeight a Aᵀ :=
  MatHeight.transpose h
theorem submatrix (h : SmallHeight a A) (f : p → m) (g : q → n) :
    SmallHeight a (A.submatrix f g) := MatHeight.submatrix h f g
theorem reindex (h : SmallHeight a A) (f : m ≃ p) (g : n ≃ q) :
    SmallHeight a (reindex f g A) := h.submatrix _ _
theorem zero : SmallHeight 0 (0 : Matrix m n K) := MatHeight.zero
theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one
theorem neg (h : SmallHeight a A) : SmallHeight a (-A) := MatHeight.neg h
theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'
theorem add (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A + B) := MatHeight.add h h'
theorem sub (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A - B) := MatHeight.sub h h'
theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'
theorem finset_sum {s : Finset ι} {F : ι → Matrix m n K} {b : ι → ℝ}
    (h : ∀ k ∈ s, SmallHeight (b k) (F k)) :
    SmallHeight ((∑ k ∈ s, b k) + log s.card) (∑ k ∈ s, F k) :=
  MatHeight.finset_sum h
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → Matrix m m K} (h : ∀ i ∈ l, SmallHeight a (F i)) :
    SmallHeight (l.length * (a + log (Fintype.card m))) (l.map F).prod :=
  MatHeight.list_prod h
variable [Fintype ι] {b : ι → ℝ} {m' n' : ι → Type*}
theorem blockDiagonal [DecidableEq ι] {F : ι → Matrix m n K}
    (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal F) :=
  MatHeight.blockDiagonal h
variable {F : ∀ k, Matrix (m' k) (n' k) K}
theorem blockDiagonal' [DecidableEq ι] (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal' F) :=
  MatHeight.blockDiagonal' h
theorem piKronecker (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (piKronecker F) :=
  MatHeight.piKronecker h
end SmallHeight
variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {M : ℕ → Type} [∀ i, Fintype (M i)] [DecidableEq (M 0)] {c : ℕ → ℝ} {k : ℕ}
theorem MatHeight.msteps {A : ∀ i, X → Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, MatHeight (c i) (A i)) :
    MatHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i))))
      (fun x => msteps (fun i => A i x) k) := by
  induction k with
  | zero => simp [msteps_zero, MatHeight.one]
  | succ k ih =>
    simp only [msteps_succ, Finset.sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (c k), add_assoc]
theorem SmallHeight.msteps {A : ∀ i, Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, SmallHeight (c i) (A i)) :
    SmallHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i)))) (msteps A k) :=
  MatHeight.msteps h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Fintype.{_su1} ι] {m : ι → Type _su2} {n : ι → Type _su3} [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : (i : ι) → Fintype.{_su2} (m i)] [inst_3 : (i : ι) → Fintype.{_su3} (n i)] [inst_4 : CommSemiring.{_su0} K] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (m i) (n i) K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su2, max _su1 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker.{_su0, _su1, _su2, _su3} G)) (OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker.{_su0, _su1, _su2, _su3} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Fintype.{_su1} ι] {m : ι → Type _su2} {n : ι → Type _su3} [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : (i : ι) → Fintype.{_su2} (m i)] [inst_3 : (i : ι) → Fintype.{_su3} (n i)] [inst_4 : CommSemiring.{_su0} K] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (m i) (n i) K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su2, max _su1 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker.{_su0, _su1, _su2, _su3} G)) (OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker.{_su0, _su1, _su3, _su2} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} (G i)) := by intros; rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.RankErr ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
open scoped Kronecker
variable {m n p q K ι : Type*} [Fintype n]
def RankErr [Field K] (e : ℝ) (A B : Matrix m n K) : Prop :=
  LowRank (e * card n) (A - B)
namespace RankErr
section
variable [Field K] {e f : ℝ} {A B B' : Matrix m n K}
theorem low (h : RankErr e A B) : LowRank (e * card n) (A - B) := h
theorem mono (h : RankErr e A B) (hle : e ≤ f) : RankErr f A B :=
  h.low.mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
theorem trans (h : RankErr e A B) (h' : RankErr f B B') : RankErr (e + f) A B' := by
  rw [RankErr, add_mul]
  simpa only [sub_add_sub_cancel] using h.low.add h'.low
theorem symm (h : RankErr e A B) : RankErr e B A := by
  rw [RankErr, ← neg_sub]
  exact h.low.neg
theorem refl (A : Matrix m n K) : RankErr 0 A A := by
  rw [RankErr, sub_self, zero_mul]
  exact LowRank.zero
theorem one (A B : Matrix m n K) : RankErr 1 A B := by
  rw [RankErr, one_mul]
  exact LowRank.width _
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = B i j)
    (hle : card {j // P j} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_cols P fun i j hj => sub_eq_zero.mpr (h i j hj)).mono hle
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = B i j)
    (hle : card {i // P i} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_rows P fun i j hi => sub_eq_zero.mpr (h i j hi)).mono hle
theorem mul_left [Fintype m] (h : RankErr e A B) (C : Matrix p m K) :
    RankErr e (C * A) (C * B) := by
  rw [RankErr, ← Matrix.mul_sub]
  exact h.low.mul_left C
theorem mul_right_of_card [Fintype p] (h : RankErr e A B) (C : Matrix n p K)
    (hc : card p = card n) :
    RankErr e (A * C) (B * C) := by
  rw [RankErr, ← Matrix.sub_mul, hc]
  exact h.low.mul_right C
theorem mul_right (h : RankErr e A B) (C : Matrix n n K) :
    RankErr e (A * C) (B * C) := h.mul_right_of_card C rfl
theorem mul (h : RankErr e A B) {C D : Matrix n n K} (h' : RankErr f C D) :
    RankErr (e + f) (A * C) (B * D) :=
  (h.mul_right C).trans (h'.mul_left B)
theorem smul (h : RankErr e A B) (c : K) : RankErr e (c • A) (c • B) := by
  rw [RankErr, ← smul_sub]
  exact h.low.smul c
theorem list_prod [DecidableEq n] {l : List ι} {r : ι → ℝ} {A B : ι → Matrix n n K}
    (h : ∀ i ∈ l, RankErr (r i) (A i) (B i)) :
    RankErr (l.map r).sum (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => exact RankErr.refl 1
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
theorem reindex [Fintype q] (h : RankErr e A B) (u : m ≃ p) (v : n ≃ q) :
    RankErr e (Matrix.reindex u v A) (Matrix.reindex u v B) := by
  rw [RankErr, ← card_congr v]
  exact h.low.reindex u v
theorem change [Fintype m] [Fintype p] [Fintype q] (h : RankErr e A B)
    (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) := by
  rw [RankErr, H.card, ← Coord.change_sub]
  exact h.low.change _ _
theorem change_iff [Fintype m] [Fintype p] [Fintype q] (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) ↔ RankErr e A B :=
  ⟨fun h => by simpa using h.change G.symm H.symm, fun h => h.change G H⟩
section
variable [Fintype m] [Fintype p] [Fintype q] {C D : Matrix p q K}
theorem kronecker (h : RankErr e A B) (h' : RankErr f C D) :
    RankErr (e + f) (A ⊗ₖ C) (B ⊗ₖ D) := by
  rw [RankErr, card_prod, Nat.cast_mul,
    show (e+f) * ((card n : ℝ) * card q) =
      e * card n * card q + card n * (f * card q) from by ring]
  exact h.low.kronecker_sub_kronecker h'.low
theorem kronecker_left (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (C ⊗ₖ A) (C ⊗ₖ B) := by simpa using (refl C).kronecker h
theorem kronecker_right (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (A ⊗ₖ C) (B ⊗ₖ C) := by simpa using h.kronecker (refl C)
end
theorem piKronecker [Fintype ι] [DecidableEq ι] {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {A B : ∀ i, Matrix (μ i) (ν i) K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) :
    RankErr (∑ i, r i) (piKronecker A) (piKronecker B) :=
  piKronecker_lowRank_rel h
theorem blockDiagonal_avg [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * card ι) :
    RankErr e (blockDiagonal A) (blockDiagonal B) := by
  rw [RankErr, card_prod, Nat.cast_mul, ← Matrix.blockDiagonal_sub]
  apply (LowRank.blockDiagonal (fun i => (h i).low)).mono
  rw [← Finset.sum_mul, mul_comm (card n : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
theorem blockDiagonal [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (blockDiagonal A) (blockDiagonal B) :=
  blockDiagonal_avg h (by simp [mul_comm])
end
theorem near [NormedField K] {e : ℝ} {A B : Matrix m n K} (h : RankErr e A B) (a : ℝ) :
    Near (e * card n) a A B :=
  h.low.near a
end RankErr
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Route ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
variable {m n p q ι κ τ R S : Type*}
def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)
@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl
theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y
theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]
section Def
variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)
def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0
theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl
theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl
theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl
theorem blockAt_blockDiagonal (B : κ → Matrix m n R) (j i) :
    blockAt (blockDiagonal B) j i = if j = i then B i else 0 := by
  rw [← route_id]
  exact blockAt_route ..
theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one
theorem map_route [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S] (φ : F) :
    (route f A).map φ = route f (fun i => (A i).map φ) := by
  ext
  simp [route_apply, apply_ite ⇑φ]
end Def
section Mul
variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f : ι → κ) (A : ι → Matrix m n R)
theorem blockAt_mul_route (B : Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i := by
  rw [blockAt_mul, Finset.sum_eq_single (f i)]
  · rw [blockAt_route, if_pos rfl]
  · intro j _ hj
    rw [blockAt_route, if_neg hj, Matrix.mul_zero]
  · simp
theorem route_mul [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i) := by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route, blockAt_route, blockAt_route, Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _
theorem blockAt_mul_blockDiagonal (B : Matrix (p × τ) (m × κ) R) (A : κ → Matrix m n R) (l j) :
    blockAt (B * blockDiagonal A) l j = blockAt B l j * A j := by
  rw [← route_id]
  exact blockAt_mul_route ..
theorem blockAt_blockDiagonal_mul (A : κ → Matrix p m R) (B : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt (blockDiagonal A * B) j i = A j * blockAt B j i := by
  rw [blockAt_mul, Finset.sum_eq_single j]
  · rw [blockAt_blockDiagonal, if_pos rfl]
  · intro k _ hk
    rw [blockAt_blockDiagonal, if_neg (Ne.symm hk), Matrix.zero_mul]
  · simp
theorem blockDiagonal_mul_route (B : κ → Matrix p m R) :
    blockDiagonal B * route f A = route f (fun i => B (f i) * A i) := by
  rw [← route_id, route_mul, Function.id_comp]
theorem route_mul_blockDiagonal [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R)
    (A : κ → Matrix m n R) :
    route g B * blockDiagonal A = route g (fun j => B j * A j) := by
  rw [← route_id, route_mul, Function.comp_id]
  rfl
end Mul
section BlockCoord
variable [Semiring R] [DecidableEq κ] [DecidableEq ι]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype κ] [Fintype ι]
  (G : κ → Coord p m R) (H : ι → Coord q n R)
theorem blockAt_blockDiagonal_change (A : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt ((Coord.blockDiagonal G).change (Coord.blockDiagonal H) A) j i =
      (G j).change (H i) (blockAt A j i) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv]
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul]
  rfl
theorem blockDiagonal_change_route (f : ι → κ) (A : ι → Matrix m n R) :
    (Coord.blockDiagonal G).change (Coord.blockDiagonal H) (route f A) =
      route f (fun i => (G (f i)).change (H i) (A i)) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv,
    blockDiagonal_mul_route, route_mul_blockDiagonal]
  rfl
theorem blockDiagonal_symm :
    (Coord.blockDiagonal G).symm = Coord.blockDiagonal (fun j => (G j).symm) := rfl
end BlockCoord
section Error
variable [Field R] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq κ]
    {A B : ι → Matrix m n R} {e : ℝ}
theorem RankErr.route_avg (f : ι → κ) {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * Fintype.card ι) :
    RankErr e (route f A) (route f B) := by
  classical
  have hm := (RankErr.blockDiagonal_avg h hle).mul_left
    (route f (fun _ => (1 : Matrix m m R)))
  simpa only [route_mul_blockDiagonal, Matrix.one_mul] using hm
theorem RankErr.route (f : ι → κ) (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (route f A) (route f B) :=
  RankErr.route_avg f h (by simp [mul_comm])
theorem route_good (f : ι → κ) {d : ℝ}
    (good : ι → Prop) [DecidablePred good]
    (hle : Fintype.card {i // ¬ good i} ≤ d * (Fintype.card ι : ℝ))
    (he : 0 ≤ e) (h : ∀ i, good i → RankErr e (A i) (B i)) :
    RankErr (d + e) (route f A) (route f B) := by
  refine RankErr.route_avg f (r := fun i => (if ¬ good i then (1 : ℝ) else 0) + e) ?_ ?_
  · intro i
    by_cases hi : good i
    · simpa [hi] using h i hi
    · rw [if_pos hi]
      exact (RankErr.one _ _).mono (le_add_of_nonneg_right he)
  · rw [Finset.sum_add_distrib, ← Finset.sum_filter, add_mul]
    apply add_le_add _ (by simp [mul_comm])
    simpa [Fintype.card_subtype] using hle
end Error
theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox
structure Config where
  s : ℕ
  k : ℕ
  n : ℕ
  ℓ : ℝ
namespace Config
variable (c : Config)
structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ
def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k
def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ
def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H
def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))
def mass : ℝ := exp (- ((c.s:ℝ)^2))
def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)
def frameBound : ℝ := (c.s:ℝ)^200
def tiny : ℝ := exp (- ((c.s:ℝ)^250))
def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)
end Config
abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)
abbrev Sample (B : Type) [Fintype B] (c : Config) :=
  B → Fin (c.D B)
structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  H : ℝ
structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar
variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}
def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)
def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)
def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1
abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom
def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom
def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)
abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)
def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)
def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n
def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0
def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹
def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)
def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0
def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)
def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))
def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x
def Samples.Good (z : Samples B c) (P : GL B ℂ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : Matrix B B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.s) ∧
    MatSmall c.ℓ M ∧
    (∀ s i, (M *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-c.ℓ) ≤ ‖grid i j - grid i j'‖)
def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2
def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)
def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r
def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)
def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)
def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values
def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)
section
variable {K : Type} [NormedField K]
open scoped Kronecker
def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))
def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)
def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H
end
end OAI.NumberTheory.Transcendence.Mobile
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Machine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
def routed {R S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Lcm ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)
def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))
namespace denom
variable {m k n l : ℕ}
theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _
@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'
@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]
theorem succ (m k : ℕ) : denom m (k+1) = denom m k * lcmUpto (m / (k+1)) :=
  prod_range_succ _ _
theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]
theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]
theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr
theorem mul_dvd_add (m k n l : ℕ) :
    denom m k * denom n l ∣ denom (m+n) (k+l) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (ne_zero _ _) (ne_zero _ _))
    (ne_zero _ _)).mp fun p hp => ?_
  rw [Nat.factorization_mul (ne_zero _ _) (ne_zero _ _), Finsupp.add_apply,
    factorization _ (Nat.le_add_right m n) hp, factorization _ (Nat.le_add_left n m) hp,
    factorization _ le_rfl hp, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have : m / p^(b+1) + n / p^(b+1) ≤ (m + n) / p^(b+1) := Nat.div_add_div_le_add_div
  omega
theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)
theorem prod_dvd {ι : Type*} {s : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ s, 0 < f i)
    (hm : ∑ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  classical
  refine dvd_trans ?_ (dvd_mono hm hk)
  clear hm hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, add_comm #s]
    exact (mul_dvd_mul (dvd_self h.1) (ih h.2)).trans (mul_dvd_add _ _ _ _)
theorem prod_dvd_of_injOn {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hinj : Set.InjOn f s)
    (h : ∀ i ∈ s, 0 < f i) (hm : ∀ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  have hz := fun i hi => (h i hi).ne'
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hz) (ne_zero _ _)).mp
    fun p hp => ?_
  rw [Nat.factorization_prod hz, Finsupp.finsetSum_apply, factorization _ le_rfl hp,
    layerSum (fun i hi => (Nat.factorization_lt p (hz i hi)).le.trans (hm i hi))]
  refine sum_le_sum fun b _ => le_min ((card_filter_le _ _).trans hk) ?_
  refine le_trans (b := #(Icc 1 (m/p^(b+1)))) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => f i / p^(b+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    replace hd := (hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h i hi) hd) (pow_pos hp.pos _),
      Nat.div_le_div_right (hm i hi)⟩
  · intro i hi j hj eq
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    apply hinj hi hj
    simpa only [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd),
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz j hj)).mpr he)] using
      congrArg (· * p^(b+1)) eq
end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Algebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
variable {R K : Type}
lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl
lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl
section Blocks
variable {I J L S U V W : Type}
def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)
lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl
lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u
section
variable [Semiring R]
lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl
lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]
lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]
variable [DecidableEq S]
lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl
variable [Fintype S] [Fintype V]
lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]
lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]
lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl
end
end Blocks
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Algebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Groups
open scoped MvPolynomialNorm
namespace AGL
variable {ι J : Type*} {d : J → Type*}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (e : (Σ j, d j) ≃ ι)
def vecBlock : (∀ j, d j → R) →+ (ι → R) where
  toFun x i := x (e.symm i).1 (e.symm i).2
  map_zero' := rfl
  map_add' _ _ := rfl
omit [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
    [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
lemma vecBlock_apply (x : ∀ j, d j → R) (j : J) (i : d j) :
    vecBlock e x (e ⟨j,i⟩) = x j i :=
  congrArg (fun p : Σ j, d j => x p.1 p.2) (e.symm_apply_apply _)
lemma block_mulVec (g : ∀ j, GL (d j) R) (x : ∀ j, d j → R) :
    (glReindex e (glBlock g)).val *ᵥ vecBlock e x =
      vecBlock e (fun j => (g j).val *ᵥ x j) := by
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [vecBlock_apply, glReindex_val, glBlock_val, reindex_apply, submatrix_mulVec_equiv,
    Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
    mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j _]
  · simp [vecBlock_apply, mulVec, dotProduct]
  · intro k hk
    simp [blockDiagonal'_apply_ne _ _ _ hk.symm]
def block : (∀ j, AGL (d j) R) →* AGL ι R where
  toFun g := ⟨glReindex e (glBlock fun j => (g j).lin), vecBlock e fun j => (g j).offset⟩
  map_one' := by
    apply AGL.ext
    · change glReindex e (glBlock 1) = 1
      rw [map_one, map_one]
    · rfl
  map_mul' g h := by
    apply AGL.ext
    · exact map_mul ((glReindex e).toMonoidHom.comp glBlock)
        (fun j => (g j).lin) (fun j => (h j).lin)
    · simp only [offset_mul, act, block_mulVec]
      rfl
lemma block_linear (g : ∀ j, GL (d j) R) :
    block e (fun j => linear (g j)) = linear (glReindex e (glBlock g)) := rfl
lemma block_shift (x : ∀ j, d j → R) :
    block e (fun j => shift (x j)) = shift (vecBlock e x) :=
  AGL.ext (map_one ((glReindex e).toMonoidHom.comp glBlock)) rfl
lemma shift_eq_block (x : ι → R) :
    shift x = block e (fun j => shift (fun i => x (e ⟨j,i⟩))) := by
  rw [block_shift]
  exact congrArg shift (funext fun i => congrArg x (e.apply_symm_apply i).symm)
lemma map_block (f : R →+* S) (g : ∀ j, AGL (d j) R) :
    map f (block e g) = block e (fun j => map f (g j)) := by
  apply AGL.ext
  · change GeneralLinearGroup.map f (glReindex e (glBlock fun j => (g j).lin)) = _
    rw [map_glReindex, map_glBlock]
    rfl
  · rfl
lemma coord_block (z : Coord ι) :
    (∀ g : ∀ j, AGL (d j) R, (block e g).coord z = 0) ∨
    ∃ j z', ∀ g : ∀ j, AGL (d j) R, (block e g).coord z = (g j).coord z' := by
  cases z with
  | lin i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · exact .inr ⟨j, .lin i i', by simp [block]⟩
    · exact .inl (by simp [block, blockDiagonal'_apply_ne _ _ _ h])
  | linInv i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · refine .inr ⟨j, .linInv i i', fun g => ?_⟩
      rw [coord, ← lin_inv, ← map_inv]
      simp [block]
    · refine .inl fun g => ?_
      rw [coord, ← lin_inv, ← map_inv]
      simp [block, blockDiagonal'_apply_ne _ _ _ h]
  | offset i =>
    exact .inr ⟨_, .offset (e.symm i).2, fun _ => rfl⟩
  | offsetInv i =>
    refine .inr ⟨_, .offsetInv (e.symm i).2, fun g => ?_⟩
    rw [coord, ← map_inv]
    rfl
def onBlock (j : J) : AGL (d j) R →* AGL ι R :=
  (block e).comp (MonoidHom.mulSingle (fun i => AGL (d i) R) j)
lemma onBlock_eq (j : J) (g : AGL (d j) R) :
    onBlock e j g = block e (Pi.mulSingle j g) := rfl
lemma coord_one (z : Coord ι) :
    (1 : AGL ι R).coord z = 0 ∨ (1 : AGL ι R).coord z = 1 := by
  cases z <;> simp [one_apply] <;> tauto
lemma coord_onBlock (j : J) (z : Coord ι) :
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 0) ∨
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 1) ∨
    ∃ z', ∀ g : AGL (d j) R, (onBlock e j g).coord z = g.coord z' := by
  simp only [onBlock_eq]
  obtain h | ⟨i, z', h⟩ := coord_block (R := R) e z
  · exact .inl fun _ => h _
  · simp only [h]
    rcases eq_or_ne i j with rfl|hne
    · exact .inr (.inr ⟨z', by simp⟩)
    · simpa [hne] using (coord_one (R := R) z').imp_right Or.inl
end AGL
namespace Drive
section
variable {α β σ τ : Type*} {d : ℕ}
open MvPolynomial
def Representable (coord : α → σ → ℂ) (d : ℕ) (f : α → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℤ, p.totalDegree ≤ d ∧ ‖p‖ ≤ Real.exp d ∧
    ∀ x, aeval (coord x) p = f x
variable {coord : α → σ → ℂ} {coord' : β → τ → ℂ} {f : α → ℂ}
lemma Representable.restrict (hf : Representable coord d f) (g : β → α)
    (hg : ∀ i, (∀ y, coord (g y) i = 0) ∨ (∀ y, coord (g y) i = 1) ∨
      ∃ j, ∀ y, coord (g y) i = coord' y j) :
    Representable coord' d (f ∘ g) := by
  have H (i) : ∃ p : MvPolynomial τ ℤ, p.totalDegree ≤ 1 ∧ ‖p‖ ≤ 1 ∧
      ∀ y, aeval (coord' y) p = coord (g y) i := by
    rcases hg i with h|h|⟨j,h⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨X j, by simp [h]⟩
  choose p hd hn hp using H
  obtain ⟨q,dq,nq,hq⟩ := hf
  exact ⟨bind₁ p q, le_trans (by simpa using totalDegree_bind₁_le hd q) dq,
    (norm_bind₁_le hn q).trans nq, fun y => by simp [aeval_bind₁, hp, hq]⟩
lemma Representable.bound (hf : Representable coord d f) {x : α} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖coord x i‖ ≤ Real.exp b) :
    ‖f x‖ ≤ Real.exp (d * (1 + b)) := by
  obtain ⟨p,hd,hn,hp⟩ := hf
  have hb' := Real.one_le_exp hb
  have hi (z : ℤ) : ‖algebraMap ℤ ℂ z‖ ≤ ‖z‖ := by simp [Int.norm_eq_abs]
  rw [← hp, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  exact (norm_eval₂Hom_le_pow hi hb' hx p).trans (mul_le_mul hn
    (pow_le_pow_right₀ hb' hd) (by positivity) (by positivity))
lemma Representable.integral (hf : Representable coord d f) {x : α} (z : σ → ℤ)
    (hx : ∀ i, (z i : ℂ) = coord x i) :
    ∃ w : ℤ, (w:ℂ) = f x := by
  obtain ⟨p,_,_,hp⟩ := hf
  refine ⟨aeval z p, ?_⟩
  rw [← hp]
  change (algebraMap ℤ ℂ) ((aeval z) p) = _
  rw [map_aeval, show (fun i => algebraMap ℤ ℂ (z i)) = coord x from funext hx]
  rfl
end
variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)
section
variable {ρ : AGL ι ℂ →* Matrix W W ℂ} {D : ℕ}
lemma smallRep_iff :
    SmallRep D ρ ↔
      (Fintype.card W : ℝ) ≤ Real.exp D ∧
      ∀ i j, Representable AGL.coord D (fun g => ρ g i j) := by
  simp only [Representable, MvPolynomial.norm_eq_sum]
  exact ⟨fun h => ⟨h.card, h.polynomial⟩, fun ⟨h,h'⟩ => ⟨h,h'⟩⟩
lemma SmallRep.onBlock (h : SmallRep D ρ) (j : J) :
    SmallRep D (ρ.comp (AGL.onBlock e j)) :=
  smallRep_iff.mpr ⟨h.card, fun i k =>
    ((smallRep_iff.mp h).2 i k).restrict _ (AGL.coord_onBlock e j)⟩
lemma SmallRep.bound (h : SmallRep D ρ) {g : AGL ι ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hg : ∀ z, ‖g.coord z‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ g) := fun i j =>
  ((smallRep_iff.mp h).2 i j).bound hb hg
lemma SmallRep.bound_shift (h : SmallRep D ρ) {x : ι → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ (AGL.shift x)) := by
  apply h.bound hb
  intro z
  cases z with
  | offset i => exact hx i
  | offsetInv i => simpa [AGL.offset_inv] using hx i
  | lin i j | linInv i j =>
    by_cases h : i = j
    · simpa [h] using Real.one_le_exp hb
    · simpa [one_apply, h] using Real.exp_nonneg b
lemma SmallRep.integral (h : SmallRep D ρ) (g : AGL ι ℤ) :
    ∃ M : Matrix W W ℤ,
      M.map (Int.castRingHom ℂ) = ρ (AGL.map (Int.castRingHom _) g) := by
  have H (i j) : ∃ z : ℤ, (z:ℂ) = ρ (AGL.map (Int.castRingHom _) g) i j :=
    ((smallRep_iff.mp h).2 i j).integral g.coord
      (fun z => (congrFun (AGL.coord_map (Int.castRingHom ℂ) g) z).symm)
  choose M hM using H
  exact ⟨Matrix.of M, Matrix.ext hM⟩
end
lemma Vertex.bound_shift (V : Vertex K ι) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {W : Type} [DecidableEq W] [Fintype W] {ρ : AGL ι ℂ →* Matrix W W ℂ}
        {D A : ℕ}, SmallRep D ρ → ∀ a : Cube ι A,
          MatrixApprox.MatSmall (D * (1 + c * A)) (ρ (V.dR (AGL.shift a.1))) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖V.P.val i j‖)).bddAbove
  have c0 : 0 ≤ max 1 c := zero_le_one.trans (le_max_left ..)
  refine ⟨_, le_max_left 1 c, ?_⟩
  intro W _ _ ρ D A h a
  rw [Vertex.dR_shift]
  apply h.bound_shift (by positivity)
  intro i
  rw [mulVec, dotProduct]
  calc
    _ ≤ ∑ j, ‖V.P.val i j‖ * A := (norm_sum_le ..).trans
      (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.2 j)) (norm_nonneg _))
    _ ≤ max 1 c * A := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hc (Set.mem_range_self i)).trans
        (le_max_right ..)) (by positivity)
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
namespace Vertex
def block (V : ∀ j, Vertex K (d j)) : Vertex K ι :=
  (sigma V).reindex e
variable (V : ∀ j, Vertex K (d j))
lemma block_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (block e V).galMod n σ = glReindex e (glBlock fun j => (V j).galMod n σ) := by
  simp [block]
lemma block_dR (g : ∀ j, AGL (d j) ℤ) :
    (block e V).dR (AGL.block e g) =
      AGL.block e (fun j => (V j).dR (g j)) := by
  let p := fun j => AGL.linear (V j).P
  have hp : AGL.linear (block e V).P = AGL.block e p :=
    (AGL.block_linear e _).symm
  change AGL.linear _ * AGL.map _ _ * (AGL.linear _)⁻¹ = _
  rw [hp, AGL.map_block, ← map_inv, ← map_mul, ← map_mul]
  rfl
lemma onBlock_dR (j : J) (g : AGL (d j) ℤ) :
    (block e V).dR (AGL.onBlock e j g) = AGL.onBlock e j ((V j).dR g) := by
  rw [AGL.onBlock_eq, block_dR, AGL.onBlock_eq]
  congr 1
  funext k
  rcases eq_or_ne k j with rfl|h
  · simp
  · simp [h]
end Vertex
omit [DecidableEq ι] [Fintype ι] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
section
variable {A : ℕ}
def Cube.project (a : Cube ι A) (j : J) : Cube (d j) A :=
  ⟨fun i => a.1 (e ⟨j,i⟩), fun _ => a.2 _⟩
def Cube.part (a : Cube ι A) (j : J) : ι → ℤ :=
  AGL.vecBlock e (Pi.single j (a.project e j).1)
lemma Cube.sum_part (a : Cube ι A) :
    ∑ j, a.part e j = a.1 := by
  unfold part
  rw [← map_sum, Finset.univ_sum_single (fun j => (a.project e j).1)]
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [AGL.vecBlock_apply]
  rfl
end
lemma Cube.shift_part {A : ℕ} (a : Cube ι A) (j : J) :
    AGL.shift (a.part e j) = AGL.onBlock e j (AGL.shift (a.project e j).1) := by
  rw [part, AGL.onBlock_eq, ← AGL.block_shift]
  congr 1
  funext i
  rcases eq_or_ne i j with rfl|h
  · simp
  · simp [h]
lemma closure_of_block
    (h : ∀ {Q : Prop} {K : IntermediateField ℚ ℂ}
      {ι J : Type} {d : J → Type} [DecidableEq ι] [Fintype ι]
      [DecidableEq J] [Fintype J] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
      (e : (Σ j, d j) ≃ ι) (V : ∀ j, Vertex K (d j)),
        (∀ j, (V j).Ready Q) → (Vertex.block e V).Ready Q) : Closure := by
  constructor
  · intro Q K ι _ _ _ V
    let f : (Σ _ : Empty, ι) ≃ ι := Equiv.equivOfIsEmpty _ _
    rw [Subsingleton.elim V (Vertex.block f (fun _ => V))]
    exact h _ _ (fun j => j.elim)
  · intro Q K ι J dι fι dJ fJ V W hv hw
    let d (b : Bool) := bif b then J else ι
    let _ : ∀ b, DecidableEq (d b) := Bool.rec dι dJ
    let _ : ∀ b, Fintype (d b) := Bool.rec fι fJ
    let f : (Σ b, d b) ≃ ι ⊕ J := (Equiv.sumEquivSigmaBool ..).symm
    let X : ∀ b, Vertex K (d b) := Bool.rec V W
    have he : V.sum W = Vertex.block f X := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
    rw [he]
    exact h f X (by rintro (_|_); exact hv; exact hw)
  · intro Q K ι J _ _ _ _ V hv e
    let f : (Σ _ : Unit, ι) ≃ J :=
      (Equiv.sigmaEquivProd Unit ι).trans ((Equiv.uniqueProd ι Unit).trans e)
    have he : V.reindex e = Vertex.block f (fun _ => V) := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
    rw [he]
    exact h f _ (fun _ => hv)
end Drive
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Engine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox Mobile.Layout
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)
structure Station where
  P : GL ι ℂ
  gal : GK K → Equiv.Perm D.H
def Deck.terminal (V : Vertex K ι) : Station D := ⟨V.P, D.gal⟩
abbrev Cmd := AGL ι ℤ × Equiv.Perm D.H
def Deck.shift (v : ι → ℤ) : Cmd D := (AGL.shift v, D.move v)
variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)
def relative (g : AGL ι ℤ) : AGL ι ℂ :=
  AGL.linear y.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear x.P)⁻¹
lemma relative_mul (g f : AGL ι ℤ) :
    relative z y g * relative y x f = relative z x (g * f) := by
  simp [relative, mul_assoc]
lemma relative_one : relative x x 1 = 1 := by simp [relative]
lemma relative_terminal (g : AGL ι ℤ) :
    relative (D.terminal V) (D.terminal V) g = V.dR g := rfl
def aimed (m : ℕ) (w : Cmd D) : Matrix (D.State m J) (D.State m J) ℂ :=
  routed (Equiv.prodCongr w.2 1) fun _ => ρ (relative y x w.1)
lemma aimed_mul (w v : Cmd D) :
    aimed ρ z y m w * aimed ρ y x m v = aimed ρ z x m (w * v) := by
  rw [aimed, aimed, routed_mul_routed, ← map_mul, relative_mul]
  rfl
lemma aimed_one : aimed ρ x x m 1 = 1 := by
  rw [aimed, Prod.fst_one, relative_one, map_one]
  exact routed_one
lemma aimed_apply (w : Cmd D) (h' b' j' h b j) :
    aimed ρ y x m w ((h', b'), j') ((h, b), j) =
      if h' = w.2 h ∧ b' = b then ρ (relative y x w.1) j' j else 0 := by
  simp [aimed, routed]
lemma aimed_shift (v : ι → ℤ) :
    aimed ρ (D.terminal V) (D.terminal V) m (D.shift v) = D.ideal V ρ m v := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [aimed_apply]
  rfl
def Station.galIndex (σ : GK K) : Equiv.Perm (D.State m J) :=
  Equiv.prodCongr (Equiv.prodCongr (x.gal σ) 1) 1
def Covariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) i j, (σ : GQ) (M i j) =
    M (y.galIndex σ i) (x.galIndex σ j)
def Localized (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ a b, ∃ t : ℂ, (t ≠ 0 → D.center B a.1 = D.center B b.1) ∧
    blk M a b = t • ρ (relative y x (D.tile B a.1 * (D.tile B b.1)⁻¹))
omit [Fintype J] in
lemma Covariant.one :
    Covariant x x (1 : Matrix (D.State m J) (D.State m J) qbar) := by
  intro σ i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma Localized.one (B : ℕ) :
    Localized ρ x x B (1 : Matrix (D.State m J) (D.State m J) ℂ) := by
  intro a b
  rw [blk_one]
  split
  · subst b
    exact ⟨1, fun _ => rfl, by simp [relative_one]⟩
  · exact ⟨0, by simp⟩
variable {ρ z y x V} {B : ℕ}
omit [DecidableEq J] in
lemma Covariant.mul {M N : Matrix (D.State m J) (D.State m J) qbar}
    (hM : Covariant z y M) (hN : Covariant y x N) :
    Covariant z x (M * N) := by
  intro σ i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Fintype.sum_equiv (y.galIndex σ) _ _ fun k => by rw [map_mul, hM, hN]
lemma Localized.mul {M N : Matrix (D.State m J) (D.State m J) ℂ}
    (hM : Localized ρ z y B M) (hN : Localized ρ y x B N) :
    Localized ρ z x B (M * N) := by
  intro a b
  choose t ht ht' using hM a
  choose u hu hu' using fun c => hN c b
  refine ⟨∑ c, t c * u c, fun h => ?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ht c (left_ne_zero_of_mul hc)).trans (hu c (right_ne_zero_of_mul hc))
  · rw [blk_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ht', hu', smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, relative_mul]
    simp [mul_assoc]
omit [DecidableEq J] [Fintype J] in
lemma Covariant.invariant {M : Matrix (D.State m J) (D.State m J) qbar}
    (h : Covariant (D.terminal V) (D.terminal V) M) : D.Invariant M :=
  fun σ h' b' j' k b j => h σ ((h', b'), j') ((k, b), j)
lemma Localized.localizes {M : Matrix (D.State m J) (D.State m J) ℂ}
    (h : Localized ρ (D.terminal V) (D.terminal V) B M) :
    D.Localizes V ρ B M := by
  intro h' b' k b
  obtain ⟨t, ht, h⟩ := h (h', b') (k, b)
  exact ⟨t, ht, fun j' j => congrFun (congrFun h j') j⟩
structure Engine (V : Vertex K ι) (D : Deck K ι n)
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (p A m : ℕ) (H : ℝ) : Prop where
  p_one : 1 ≤ p
  m_one : 1 ≤ m
  cost : m ≤ H
  dim : Real.log (Fintype.card (D.State m J)) + 2 ≤ m
  move_add : ∀ u v, D.move (u + v) = D.move u * D.move v
namespace Engine
variable {H : ℝ} (e : Engine V D ρ p A m H)
def Run (_e : Engine V D ρ p A m H) (l : ℕ) (y x : Station D) (w : Cube ι A → Cmd D) : Prop :=
  ∃ M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar,
    (∀ a, Covariant y x (M a)) ∧
    MatHeight (l * H) M ∧
    (∀ a, MatSmall ((l : ℝ) * m) ((M a).map qbar.val)) ∧
    (∀ a, Near 0 ((l : ℝ) * m - (p : ℝ) * m)
      ((M a).map qbar.val) (aimed ρ y x m (w a))) ∧
    ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((l : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B))
          ((l : ℝ) * m - (p : ℝ) * B * m) ((M a).map qbar.val) L
lemma atom {w : Cube ι A → Cmd D}
    (M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar)
    (cov : ∀ a, Covariant y x (M a))
    (ht : MatHeight H M)
    (size : ∀ a, MatSmall ((m : ℝ) - 1) (ρ (relative y x (w a).1)))
    (ref : ∀ a, MatSmall (-((p : ℝ) * m))
      ((M a).map qbar.val - aimed ρ y x m (w a)))
    (loc : ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((Fintype.card (D.State m J) : ℝ) / ((p : ℝ) * B))
          (-((p : ℝ) * B * m)) ((M a).map qbar.val) L) :
    e.Run 1 y x w := by
  refine ⟨M, cov, by simpa, ?_, ?_, ?_⟩
  · intro a
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    have h : MatSmall ((m : ℝ) - 1) (aimed ρ y x m (w a)) := by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
      rw [aimed_apply]
      split
      · exact size _ _ _
      · rw [norm_zero]; positivity
    have hh := (ref a).add h
    rw [sub_add_cancel, max_eq_right] at hh
    · simpa using hh
    · exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hm)
  · intro a
    exact (ref a).near.mono le_rfl (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))
  · intro a B hb hba ha
    obtain ⟨L, h, h'⟩ := loc a hb hba ha
    exact ⟨L, h, h'.mono (by simp)
      (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))⟩
lemma idle (x : Station D) : e.Run 0 x x (fun _ => 1) := by
  refine ⟨fun _ => 1, fun _ => .one _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Nat.cast_zero, zero_mul]
  · exact MatHeight.one
  all_goals intro a; rw [Matrix.map_one _ (map_zero _) (map_one _)]
  · exact MatSmall.one
  · rw [aimed_one]
    exact Near.refl _ _
  · intro B _ _ _
    rw [zero_div]
    exact ⟨_, .one _ _ _, Near.refl _ _⟩
variable {e} {l r : ℕ}
lemma Run.mul {w v : Cube ι A → Cmd D}
    (h : e.Run l z y w) (h' : e.Run r y x v) :
    e.Run (l + r + 1) z x (fun a => w a * v a) := by
  obtain ⟨M, cm, hm, sm, rm, lm⟩ := h
  obtain ⟨N, cn, hn, sn, rn, ln⟩ := h'
  refine ⟨fun a => M a * N a, fun a => (cm a).mul (cn a), ?_, ?_, ?_, ?_⟩
  · exact (hm.mul hn).mono (by push_cast; linarith only [e.cost, e.dim])
  all_goals intro a; rw [Matrix.map_mul]
  · exact ((sm a).mul (sn a)).mono (by push_cast; linarith only [e.dim])
  · rw [← aimed_mul ρ z y x]
    exact ((rm a).mul_precision (rn a) (sm a) (sn a) (by positivity)).mono
      (by simp) (by push_cast; linarith only [e.dim])
  · intro B hb hba ha
    obtain ⟨L, hL, hL'⟩ := lm a hb hba ha
    obtain ⟨R, hR, hR'⟩ := ln a hb hba ha
    refine ⟨_, hL.mul hR, (hL'.mul_precision hR' (sm a) (sn a) (by positivity)).mono ?_ ?_⟩
    · rw [← add_div, ← add_mul]
      push_cast
      gcongr 2
      exact le_add_of_nonneg_right zero_le_one
    · push_cast
      linarith only [e.dim]
def Shifts (e : Engine V D ρ p A m H) (l : ℕ) (u : Cube ι A → ι → ℤ) : Prop :=
  e.Run l (D.terminal V) (D.terminal V) (fun a => D.shift (u a))
lemma Shifts.zero : e.Shifts 0 (fun _ => 0) := by
  unfold Shifts
  have h : D.move 0 = 1 := by simpa using (e.move_add 0 0).symm
  have h' : D.shift 0 = 1 := Prod.ext (by simp [Deck.shift]) h
  simpa only [h'] using e.idle (D.terminal V)
lemma Shifts.add {u v : Cube ι A → ι → ℤ}
    (hu : e.Shifts l u) (hv : e.Shifts r v) :
    e.Shifts (l + r + 1) (fun a => u a + v a) := by
  have h (a b) : D.shift (a + b) = D.shift a * D.shift b :=
    Prod.ext (AGL.shift_add _ _) (e.move_add _ _)
  unfold Shifts
  simp_rw [h]
  exact Run.mul hu hv
lemma shifts_sum {I : Type*} [Fintype I] {u : I → Cube ι A → ι → ℤ}
    (hu : ∀ i, e.Shifts l (u i)) :
    e.Shifts ((l + 1) * Fintype.card I) (fun a => ∑ i, u i a) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using (Shifts.zero (e := e))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    convert (hu i).add ih using 1
    ring
lemma gate {k c d : ℕ} (shift : e.Shifts l (fun a => a.1))
    (hp : l + k + 1 ≤ p) (hc : l * H ≤ c * m * Real.log ((n : ℝ) * d * A)) :
    Nonempty (Gate V D ρ k c A d m) := by
  obtain ⟨M, cov, ht, -, ref, loc⟩ := shift
  refine ⟨⟨M, fun a => (cov a).invariant, ht.affineHeight_le.trans hc, ?_, ?_⟩⟩
  · intro a
    rw [← aimed_shift]
    refine (ref a).small.mono ?_
    rw [← neg_mul, ← sub_mul]
    gcongr
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact_mod_cast show l + k ≤ p by omega
  · intro a B hb hba ha
    obtain ⟨L, hL, hL'⟩ := loc a hb hba ha
    have hp0 : (0 : ℝ) < p := by exact_mod_cast e.p_one
    refine ⟨L, hL.localizes, hL'.mono ?_ ?_⟩
    · calc
        _ ≤ (p : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B) := by
          gcongr
          omega
        _ = _ := mul_div_mul_left _ _ hp0.ne'
    · rw [← neg_mul, ← sub_mul]
      gcongr
      rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
      norm_cast
      calc
        l + B ≤ (l + 1) * B := by
          rw [add_mul, one_mul]
          gcongr
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ p * B := by gcongr; omega
end Engine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Scale ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {n d A c m : ℕ}
structure Scale (n d A c m : ℕ) : Prop where
  n_ge : 2 ≤ n
  d_ge : 2 ≤ d
  a_ge : 2 ≤ A
  c_ge : 2 ≤ c
  m_ge : (n * d * A)^c ≤ m
def budget (n d A c m : ℕ) : ℝ := c * m * Real.log ((n : ℝ) * d * A)
lemma two_pow_expand (p : ℕ) {x : ℕ} (hx : 2 ≤ x) : p * x ≤ x^(p+1) := by
  rw [pow_succ]
  gcongr
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx _)
lemma exp_expand {x y p c C : ℕ} (hx : 1 ≤ x) (hy : y ≤ x^p) (hc : p * c ≤ C) :
    y^c ≤ x^C := calc
  _ ≤ (x^p)^c := Nat.pow_le_pow_left hy _
  _ = x^(p*c) := (pow_mul ..).symm
  _ ≤ x^C := Nat.pow_le_pow_right hx hc
namespace Scale
variable (s : Scale n d A c m)
include s
lemma base : 8 ≤ n * d * A :=
  Nat.mul_le_mul (Nat.mul_le_mul s.n_ge s.d_ge) s.a_ge
lemma two : 2 ≤ n * d * A := le_trans (by decide) s.base
lemma one : 1 ≤ n * d * A := le_trans (by decide) s.two
lemma log : 1 ≤ Real.log ((n : ℝ) * d * A) := by
  have h : (8 : ℝ) ≤ n * d * A := by exact_mod_cast s.base
  exact (Real.le_log_iff_exp_le (by positivity)).2 ((le_of_lt Real.exp_one_lt_three).trans
    (le_trans (by norm_num) h))
lemma cost : m ≤ budget n d A c m := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.c_ge)
  simpa [budget] using mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (m : ℝ) by positivity))
    s.log zero_le_one (by positivity)
lemma sixtyfour : 64 ≤ m := by
  rw [show 64 = 8^2 by rfl]
  refine le_trans ?_ s.m_ge
  exact (Nat.pow_le_pow_left s.base _).trans (Nat.pow_le_pow_right s.one s.c_ge)
lemma room {t : ℕ} (ht : t + 1 ≤ c) : t * (n * d * A) ≤ m :=
  ((two_pow_expand t s.two).trans (Nat.pow_le_pow_right s.one ht)).trans s.m_ge
lemma shift_room {f : ℝ} {t : ℕ} (hf : f ≤ t) (ht : t + 2 ≤ c) :
    (d : ℝ) * (1 + f * A) ≤ m - 1 := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (d : ℝ) * (1 + (t:ℝ) * A) + 1 := by gcongr
    _ ≤ _ := by
      norm_cast
      refine le_trans ?_ (s.room (t := t+1) ht)
      have h₁ : 1 ≤ d := le_trans (by decide) s.d_ge
      have h₂ : 1 ≤ n := le_trans (by decide) s.n_ge
      calc
        _ = d + 1 + t * (d*A) := by ring
        _ ≤ d * A + t * (d*A) := by
          gcongr 1
          exact (show d + 1 ≤ d * 2 by omega).trans (Nat.mul_le_mul_left _ s.a_ge)
        _ = (t+1) * (1*d*A) := by ring
        _ ≤ _ := by gcongr
lemma degree : 4 * d ≤ m := calc
  _ = 1 * (2*d*2) := by ring
  _ ≤ 1 * (n*d*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ s.n_ge) s.a_ge)
  _ ≤ m := s.room s.c_ge
lemma expand {y p C : ℕ} (hy : y ≤ (n*d*A)^p) (hc : p*C ≤ c) : y^C ≤ m :=
  (exp_expand s.one hy hc).trans s.m_ge
lemma pay {y : ℝ} {p C : ℕ} (hy0 : 0 < y)
    (hy : y ≤ ((n:ℝ)*d*A)^p) (hc : p*C ≤ c) :
    C * m * Real.log y ≤ budget n d A c m := calc
  _ ≤ C * m * (p * Real.log ((n:ℝ)*d*A)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.log_pow] using Real.log_le_log hy0 hy) (by positivity)
  _ = ((p:ℝ)*C) * m * Real.log ((n:ℝ)*d*A) := by ring
  _ ≤ _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
      (zero_le_one.trans s.log)
lemma dim {h j : ℕ} (hh : h ≤ (n*A)^c) (hj : (j : ℝ) ≤ Real.exp d) :
    Real.log (↑(h*m*j : ℕ)) + 2 ≤ m := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast s.sixtyfour
  have he : (m : ℝ) ≤ Real.exp ((m:ℝ)/4) := by
    rw [show (m:ℝ)/4 = m/8 + m/8 by ring, Real.exp_add]
    have h : (m:ℝ)/8 ≤ Real.exp ((m:ℝ)/8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact le_trans (by nlinarith only [hm]) (mul_self_le_mul_self (by positivity) h)
  have hd : (d : ℝ) ≤ (m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact_mod_cast s.degree
  have hh' : h ≤ m :=
    hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge))) _).trans s.m_ge)
  rcases Nat.eq_zero_or_pos (h*m*j) with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    linarith only [hm]
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  push_cast
  calc
    _ ≤ Real.exp ((m:ℝ)/4) * Real.exp ((m:ℝ)/4) * Real.exp d :=
      mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hh').trans he) he (by positivity) (by positivity))
        hj (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hd, hm]
end Scale
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {V : Vertex K ι} {D : Deck K ι n}
lemma Deck.Good.mono_cost [NeZero n] (h : D.Good V c A)
    (hA : 2 ≤ A) {c' : ℕ} (h' : c ≤ c') : D.Good V c' A := by
  have hn := NeZero.pos n
  exact { h with
    card := h.card.trans (Nat.pow_le_pow_right (by positivity) h')
    small := fun hB hBA i z => (h.small hB hBA i z).trans (Nat.pow_le_pow_right (by omega) h') }
lemma ready_of_runs {Q : Prop} (l : ℕ)
    (h : ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
     ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A → ∃ D : Deck K ι n,
       D.Good V c A ∧ (Q → D.threshold = 0) ∧
       ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
         {d m : ℕ}, Scale n d A c m → D.threshold ≤ m → SmallRep d ρ →
         ∀ e : Engine V D ρ p A m (budget n d A c m),
           e.Shifts l (fun a => a.1)) :
    V.Ready Q := by
  intro k
  let p := l + k + 1
  have hp : 1 ≤ p := Nat.zero_lt_succ _
  obtain ⟨c, hc, h⟩ := h p hp
  have hc' : c ≤ (l+1) * c := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_, hc.trans hc', ?_⟩
  intro n A _ hn hA
  obtain ⟨D, hg, ht, hr⟩ := h hn hA
  refine ⟨D, hg.mono_cost hA hc', ht, ?_⟩
  intro J _ _ d m ρ hd hm ht' hρ
  have s : Scale n d A c m :=
    ⟨hn, hd, hA, hc, (Nat.pow_le_pow_right (by positivity) hc').trans hm⟩
  have e : Engine V D ρ p A m (budget n d A c m) := by
    refine ⟨hp, le_trans (by decide) s.sixtyfour, s.cost, ?_, hg.move_add⟩
    simpa only [Deck.State, Fintype.card_prod, Fintype.card_fin] using s.dim hg.card hρ.card
  refine Engine.gate (hr s ht' hρ e) le_rfl ?_
  push_cast
  rw [mul_assoc ((l:ℝ)+1), mul_assoc ((l:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((Nat.cast_nonneg' m).trans s.cost)
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Spectator ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)
def withSpectator [Zero R] (M : Matrix X X R) : Matrix T T R :=
  (blockDiagonal (fun _ => M)).submatrix e e
lemma withSpectator_apply [Zero R] (M : Matrix X X R) (i j) :
    withSpectator e M i j = if (e i).2 = (e j).2 then M (e i).1 (e j).1 else 0 :=
  blockDiagonal_apply (fun _ => M) (e i) (e j)
lemma withSpectator_map [Zero R] {R' : Type*} [Zero R']
    (M : Matrix X X R) (f : R → R') (hf : f 0 = 0) :
    (withSpectator e M).map f = withSpectator e (M.map f) := by
  ext
  simp only [Matrix.map_apply, withSpectator_apply, apply_ite f, hf]
lemma withSpectator_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {A : Type*} {M : A → Matrix X X R} {H : ℝ} (h : MatHeight H M) :
    MatHeight H (fun a => withSpectator e (M a)) := by
  apply h.restrict
  intro a i j
  rw [withSpectator_apply]
  split
  · exact fun _ => ⟨_, _, _, rfl⟩
  · simp
variable [NormedField R] {M N : Matrix X X R} {b p : ℝ}
lemma withSpectator_ref (h : MatSmall p (M - N)) :
    MatSmall p (withSpectator e M - withSpectator e N) := by
  intro i j
  rw [Matrix.sub_apply, withSpectator_apply, withSpectator_apply]
  split
  · exact h _ _
  · simp only [sub_self, norm_zero]
    positivity
lemma withSpectator_loc [Fintype X] [Fintype S] [Fintype T]
    (h : Near (Fintype.card X / b) p M N) :
    Near (Fintype.card T / b) p (withSpectator e M) (withSpectator e N) := by
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_div_assoc]
  simpa only [withSpectator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Near.blockDiagonal (fun _ : S => h)).submatrix e e
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ProdRightComm ===
section
section
namespace OAI.NumberTheory.Transcendence
variable (A B C : Type*)
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
lemma prodRightComm_symm : (prodRightComm A B C).symm = prodRightComm A C B := rfl
lemma prodRightComm_apply (x : (A × B) × C) :
    prodRightComm A B C x = ((x.1.1, x.2), x.1.2) := rfl
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm
section Tensor
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K' : Type*}
def onLast (H : Type*) [DecidableEq H] (M : Matrix (J × K) (J' × K') R) :
    Matrix ((H × J) × K) ((H × J') × K') R :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm
    ((1 : Matrix H H R) ⊗ₖ M)
def onSides (B : Type*) [DecidableEq B] (M : Matrix (I × K) (I' × K') R) :
    Matrix ((I × B) × K) ((I' × B) × K') R :=
  reindex (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (onLast B M)
variable {J'' K'' : Type*}
lemma onLast_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (I × J) × K) (j : (I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0 := by
  simp [onLast, one_apply]
lemma onLast_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onLast I (M * N) = onLast I M * onLast I N := by
  simp [onLast, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul]
lemma map_onLast [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f) := by
  ext
  simp [onLast_apply, apply_ite f]
lemma onLast_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onLast I (1 : Matrix (J × K) (J × K) R) = 1 := by
  simp [onLast]
lemma onSides_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (J × I) × K) (j : (J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0 := by
  simp [onSides, onLast_apply]
lemma onSides_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onSides I (M * N) = onSides I M * onSides I N := by
  simp only [onSides, reindex_apply, submatrix_mul_equiv, onLast_mul]
lemma map_onSides [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onSides I M).map f = onSides I (M.map f) := by
  ext
  simp [onSides_apply, apply_ite f]
lemma onSides_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onSides I (1 : Matrix (J × K) (J × K) R) = 1 := by
  rw [onSides, onLast_one, reindex_apply, submatrix_one_equiv]
end Tensor
variable {ι : Type} [DecidableEq ι] [Fintype ι]
structure Endpoint (ι : Type) [DecidableEq ι] [Fintype ι] where
  period : GQ → GL ι ℂ
  orient : GQ → (n : ℕ) → [NeZero n] → GL ι (ZMod n)
structure Transition (ι : Type) [DecidableEq ι] [Fintype ι] where
  K : IntermediateField ℚ ℂ
  valid : GQ → Prop
  grade : ι → ℕ
  src : Endpoint ι
  dst : Endpoint ι
  delta : qbar
  target : GL ι ℤ
  moves : GQ → Set (GL ι ℤ)
def Transition.dR (t : Transition ι) (σ : GQ) (g : GL ι ℤ) : GL ι ℂ :=
  t.dst.period σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g *
    (t.src.period σ)⁻¹
def Transition.step (t : Transition ι) (σ : GQ) (n : ℕ) [NeZero n] (g : GL ι ℤ) :
    GL ι (ZMod n) :=
  (t.dst.orient σ n)⁻¹ * GeneralLinearGroup.map (Int.castRingHom _) g *
    t.src.orient σ n
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Poly (ι J : Type) := Matrix J J (MvPolynomial (Bool × ι × ι) ℤ)
def run {R : Type} [CommRing R] (p : Poly ι J) (g : GL ι R) : Matrix J J R :=
  p.map (MvPolynomial.aeval (glEntries g))
omit [Fintype J] [DecidableEq J] in
lemma map_run {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Poly ι J) (g : GL ι R) :
    (run p g).map f = run p (GeneralLinearGroup.map f g) := by
  ext i j
  exact (aeval_glEntries_map_int f g _).symm
structure Test (grade : ι → ℕ) (d : ℕ) (p : Poly ι J) : Prop where
  degree (i j) : (p i j).totalDegree ≤ d
  norm (i j) : ‖p i j‖ ≤ Real.exp d
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  one : run p (1 : GL ι ℂ) = 1
  mul (g h : GL ι ℂ) :
    g.val.BlockUnitriangular grade → h.val.BlockUnitriangular grade →
    run p (g * h) = run p g * run p h
abbrev Hol (ι : Type) [DecidableEq ι] [Fintype ι] := GL ι (PowerSeries qbar)
structure Light (t : Transition ι) (c : ℕ) (h : Hol ι) : Prop where
  upper : h.val.BlockUnitriangular t.grade
  constant : GeneralLinearGroup.map PowerSeries.constantCoeff h = 1
  inField (v) (j : ℕ) :
    qbar.val (PowerSeries.coeff j (glEntries h v)) ∈ t.K
  height (N : ℕ) :
    Arith.affineHeight (fun i : (Bool × ι × ι) × Fin N =>
      PowerSeries.coeff i.2 (glEntries h i.1)) ≤ (c : ℝ) * N
abbrev Sheet (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) :=
  GL ι (ZMod n)
def simultaneous (t : Transition ι) (σ : GQ) (n : ℕ) [NeZero n]
    (p : Poly ι J) (g : GL ι ℤ) :
    Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  Matrix.of fun (u', i') (u, i) =>
    if u' = t.step σ n g * u then run p (t.dR σ g) i' i else 0
def IsSmall (b : ℕ) (g : GL ι ℤ) : Prop := ∀ v, (glEntries g v).natAbs ≤ b
variable {n m l : ℕ} [NeZero n]
def sandwich (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    Matrix ((Sheet ι n × J) × Fin m) ((Sheet ι n × J) × Fin l) qbar :=
  onLast (Sheet ι n) (jetMat m (run p h')) *
    onSides J F *
    onLast (Sheet ι n) (jetMat l (run p h))
lemma map_sandwich {S : Type} [CommRing S] (f : qbar →+* S)
    (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    (sandwich p h h' F).map f =
      onLast (Sheet ι n) (jetMat m
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h'))) *
      onSides J (F.map f) *
      onLast (Sheet ι n) (jetMat l
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h))) := by
  simp only [sandwich, Matrix.map_mul, map_onLast, map_onSides, ← map_run, jetMat_map]
def emb (σ : GQ) : qbar →+* ℂ := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
@[simp] lemma emb_apply (σ : GQ) (x : qbar) : emb σ x = (σ x : ℂ) := rfl
structure Realization (t : Transition ι) (h h' : Hol ι)
    (k c n a m : ℕ) [NeZero n] where
  l : ℕ
  le : l ≤ c * m
  ge : m ≤ l
  F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar
  height :
    Arith.affineHeight (fun i : (Sheet ι n × Fin m) × (Sheet ι n × Fin l) =>
      F i.1 i.2) ≤ c * m * Real.log n
  invariant (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (F (u', b') (u, b)) =
      F (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b)
  model {J : Type} [Fintype J] [DecidableEq J] {p : Poly ι J} {d b : ℕ} (σ : GQ) :
    1 ≤ d → (n * a)^c * d ≤ m → Test t.grade d p → t.valid σ → 2 ≤ b → b ≤ a →
      ∃ T, (σ = 1 → T = simultaneous t σ n p t.target) ∧
        Curves.Continuation.HasModel (c*m) (-(b*m))
          (Fintype.card (Sheet ι n × J) * (m : ℝ) / b) (-(k*m))
          (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g})
          (emb σ t.delta) T ((sandwich p h h' F).map (emb σ))
def Available (t : Transition ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ (c : ℕ) (h h' : Hol ι),
    2 ≤ c ∧ Light t c h ∧ Light t c h' ∧
      ∀ {n a : ℕ} [NeZero n], 2 ≤ n → 2 ≤ a →
        ∃ b : ℕ, (Q → b = 0) ∧ ∀ {m}, (n * a)^c ≤ m → b ≤ m →
          Nonempty (Realization t h h' k c n a m)
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Route ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Curves Matrix KaehlerDifferential
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}
def revLen (w : Word α n) : ℕ := n - w.val.length
structure Family (A : Cover L) (α V : Type) where
  H : Type
  [field : Field H]
  f : k →+* H
  σ : V → (H →+* ℂ)
  ι : V → (k →+* ℂ)
  restrict (v) (e : k) : σ v (f e) = ι v e
  dense : DenseRange (fun e v => σ v e)
  ω : α → Ω[A⁄k]
  basis : IsFormBasis ω
  b : ∀ v, PathBasis (A.Pt (ι v)) α
  a : Sol (RingHom.id k) A
noncomputable instance _inst_973b_field_1 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → {A : OAI.NumberTheory.Transcendence.Curves.Cover L} → {α V : Type} → (self : OAI.NumberTheory.Transcendence.Arc.Family A α V) → Field.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Arc.Family.field
namespace Family
variable (F : Family A α V) [Finite α] [DecidableEq α]
def p (n : ℕ) (v : V) (z : Sol (RingHom.id k) A) :=
  (F.b v).compGL F.ω n (F.a.extend (F.ι v)) (z.extend _)
def transport (n : ℕ) (v : V) {x y : A.Pt (F.ι v)} (q : πpath x y) :=
  (F.b v).transportGL ℤ n (F.b v) (F.a.extend (F.ι v)) q
def o (n : ℕ) (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A) (m : ℕ) [NeZero m] :=
  GeneralLinearGroup.map (ZHat.mod m)
    ((F.b v).galMatrix n (F.b v') (F.a.extend (F.ι v)) (z.extend _)
      (F.a.extend (F.ι v')) (z.extend _) (liftGQ τ))
structure Reads (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A)
    (e : Endpoint (Word α n)) : Prop where
  period : e.period τ = F.p n v' z
  orient (m : ℕ) [NeZero m] : e.orient τ m = F.o n v v' τ z m
structure Route (t : Transition (Word α n)) where
  x : Sol (RingHom.id k) A
  y : Sol (RingHom.id k) A
  γ : ∀ v, πpath (x.extend (F.ι v)) (y.extend _)
  r : F.H →+* qbar
  mem (e) : (r e : ℂ) ∈ t.K
  delta : t.delta = r (F.f (A.z x)) - r (F.f (A.z y))
  grade : t.grade = revLen
  low : GQ → V
  commute {τ} : t.valid τ → ∀ e, emb τ (r e) = F.σ (low τ) e
  high : V
  valid (g : GK t.K) : t.valid g
  low_gk (g : GK t.K) : low g = high
  src {τ} : t.valid τ → F.Reads high (low τ) τ x t.src
  dst {τ} : t.valid τ → F.Reads high (low τ) τ y t.dst
  target : t.target = F.transport n high (γ high)
  moves {τ} : t.valid τ →
    ∀ q : πpath (x.extend (F.ι (low τ))) (y.extend _),
      F.transport n (low τ) q ∈ t.moves τ
variable {F} {t : Transition (Word α n)} (R : F.Route t)
namespace Route
def ρ : k →+* qbar := R.r.comp F.f
theorem ρ_mem (e) : (R.ρ e : ℂ) ∈ t.K := R.mem _
@[simp] theorem low_one : R.low 1 = R.high := R.low_gk 1
theorem commute_low {τ} (h : t.valid τ) (e : k) :
    emb τ (R.ρ e) = F.ι (R.low τ) e :=
  (R.commute h _).trans (F.restrict ..)
theorem commute_high (e : k) : (R.ρ e : ℂ) = F.ι R.high e := by
  rw [← R.low_one]
  exact R.commute_low (R.valid 1) e
include R in
theorem finite_periods [Finite V] :
    {g | ∃ τ, t.valid τ ∧ (g = t.src.period τ ∨ g = t.dst.period τ)}.Finite := by
  apply ((Set.finite_range (fun v => F.p n v R.x)).union
    (Set.finite_range (fun v => F.p n v R.y))).subset
  rintro _ ⟨τ, h, rfl | rfl⟩
  · exact .inl ⟨_, (R.src h).period.symm⟩
  · exact .inr ⟨_, (R.dst h).period.symm⟩
end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHol ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries
variable {K L α : Type*} [Field K] [Field L]
def prim (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)
lemma constantCoeff_prim (f : K⟦X⟧) : constantCoeff (prim f) = 0 := by
  simp [prim]
lemma coeff_succ_prim (f : K⟦X⟧) (n : ℕ) : coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..
lemma derivative_prim [CharZero K] (f : K⟦X⟧) : PowerSeries.derivative K (prim f) = f := by
  ext n; rw [coeff_derivative, coeff_succ_prim, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
lemma map_prim (φ : K →+* L) (f : K⟦X⟧) : map φ (prim f) = prim (map φ f) := by
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim, coeff_map]
def word (ω : α → K⟦X⟧) : List α → K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)
def frame (n : ℕ) (ω : α → K⟦X⟧) : TWords K⟦X⟧ α n := Series.of (word ω)
variable (n : ℕ) (ω : α → K⟦X⟧)
lemma map_word (φ : K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, map_prim, ih]
lemma map_frame (φ : K →+* L) :
    Series.map (map φ) (frame n ω) = frame n (map φ ∘ ω) := by
  apply Series.ext; intro l hl
  simp [frame, Series.of_apply _ hl, map_word]
lemma frame_apply {l : List α} (h : l.length ≤ n) : frame n ω l = word ω l :=
  Series.of_apply _ h
lemma frame_nil : frame n ω [] = 1 := by
  simp [frame, word]
lemma aug_frame : Series.aug (frame n ω) = 1 := frame_nil n ω
lemma frame_cons (a) {l : List α} (h : l.length < n) :
    frame n ω (a::l) = prim (ω a * frame n ω l) := by
  rw [frame_apply _ _ h, frame_apply _ _ h.le, word]
lemma constantCoeff_frame :
    Series.map constantCoeff (frame n ω) = 1 := by
  apply Series.ext; intro l hl
  rw [Series.map_apply, Series.one_apply, frame_apply _ _ hl]
  cases l <;> simp [word, constantCoeff_prim]
variable {n}
structure Flat (H : TWords K⟦X⟧ α n) : Prop where
  deriv_nil : PowerSeries.derivative K (H []) = 0
  deriv_cons (a) (l : List α) (hl : l.length < n) :
    PowerSeries.derivative K (H (a :: l)) = ω a * H l
lemma flat_frame [CharZero K] : Flat ω (frame n ω) where
  deriv_nil := by simp [frame_nil]
  deriv_cons _ _ hl := by rw [frame_cons _ _ _ hl, derivative_prim]
variable {ω} {H H' : TWords K⟦X⟧ α n}
lemma Flat.mul_right (h : Flat ω H) (v : TWords K α n) :
    Flat ω (H * Series.map C v) where
  deriv_nil := by simp [Derivation.leibniz, h.deriv_nil]
  deriv_cons a l hl := by
    rw [Series.mul_apply H _ (l := a :: l) hl, Series.sum_splits_cons,
      Series.mul_apply H _ hl.le, Finset.mul_sum]
    simp only [Series.map_apply, map_add, map_sum, Derivation.leibniz, h.deriv_nil,
      derivative_C, smul_eq_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have := Series.split_lengths hp
    rw [h.deriv_cons _ _ (by omega), mul_comm, mul_assoc]
variable [CharZero K]
lemma Flat.unique (h : Flat ω H) (h' : Flat ω H')
    (h₀ : Series.map constantCoeff H = Series.map constantCoeff H') :
    H = H' := by
  have hc l : constantCoeff (H l) = constantCoeff (H' l) := by
    simpa using congrArg (fun f => Series.get f l) h₀
  apply Series.ext
  intro l hl
  induction l with
  | nil => exact derivative.ext (h.deriv_nil.trans h'.deriv_nil.symm) (hc _)
  | cons a l ih =>
    change l.length < n at hl
    refine derivative.ext ?_ (hc _)
    rw [h.deriv_cons _ _ hl, h'.deriv_cons _ _ hl, ih hl.le]
lemma Flat.eq_frame (h : Flat ω H)
    (h₀ : Series.map constantCoeff H = 1) : H = frame n ω :=
  h.unique (flat_frame _) (h₀.trans (constantCoeff_frame ..).symm)
lemma Flat.factor (h : Flat ω H) :
    H = frame n ω * Series.map C (Series.map constantCoeff H) := by
  refine h.unique ((flat_frame _).mul_right _) ?_
  rw [map_mul, constantCoeff_frame, one_mul]
  apply Series.ext; intro l hl
  simp
end OAI.NumberTheory.Transcendence.Curves.FormalHol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.PowerSeries ===
section
section
noncomputable section
open Finset
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open scoped MvPolynomialNorm
variable {ι κ K : Type*}
lemma exists_sorted_orders [Fintype ι] {n : ℕ} (f : ι → ℕ) (h : ∑ i, f i ≤ n) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, f (e i) ≤ n / (i.val + 1) := by
  let a := (Fintype.equivFin ι).symm
  let g := OrderDual.toDual ∘ f ∘ a
  let e := (Tuple.sort g).trans a
  have he : Antitone (f ∘ e) := Tuple.monotone_sort g
  refine ⟨e, fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i, f (e i) := by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i, f (e j) := sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j, f (e j) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ n := (e.sum_comp f).trans_le h
namespace Emb
variable [Field K] (v : Emb K)
lemma abv_sum_intCast_mul_le {s : Finset ι} {c : ι → ℤ} {x : ι → K} {a b : ℝ}
    (hb : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (h : ∀ i ∈ s, v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s, (c i : K) * x i) ≤ exp (v.arch b + a) := by
  by_cases hv : v.base = none
  · rw [arch, if_pos hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul, v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha : v.arch b = v.arch (log s.card) := by simp [arch, hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint : v.abv (c i : K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)
variable {d n : ℕ} {b : ℕ → ℝ} {B : ℝ}
lemma abv_gradedProd_le [Fintype ι] {x : ι → K} (f : ι → ℕ)
    (hd : Fintype.card ι ≤ d) (hf : ∑ i, f i ≤ n)
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i, f i ≤ n / (k+1) → v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i, x i) ≤ exp ((∑ k ∈ range d, b k) + B * (∑ i, f i : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k : Fin (Fintype.card ι), (b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, e.sum_comp, Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)
lemma abv_coeff_prod_le [Fintype ι] {x : ι → PowerSeries K}
    (hd : Fintype.card ι ≤ d) (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i, x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    calc
      _ ≤ ((2^(d+n) : ℕ) : ℝ) := Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := by
        rw [Nat.cast_pow, ← Nat.cast_add, ← mul_one (↑(d+n) : ℝ), exp_nat_mul]
        have : ((2:ℕ):ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he := (mem_finsuppAntidiag.mp hf).1
    have h := v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h
lemma abv_coeff_aeval_le {x : ι → PowerSeries K}
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h)
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum,
    add_assoc h, arch_add, add_assoc]
  have hk (z : ℤ) (q : PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q := by rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i : Σ j : f.support, Fin (f j)) := x i.fst
    have he : ∏ j ∈ f.support, x j ^ f j = ∏ i, y i := by
      simpa [Fintype.prod_sigma, y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))
lemma abv_coeff_aeval_le_linear {x : ι → PowerSeries K} {A : ℝ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → v.abv (PowerSeries.coeff j (x i)) ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    v.abv (PowerSeries.coeff n (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + (d * A + B * n)) := by
  simpa using (v.abv_coeff_aeval_le (b := fun _ => A) (B := B) (fun _ _ => hA)
    (fun _ _ i j hj => hx i j (hj.trans (Nat.div_le_self ..))) hd hp le_rfl)
end Emb
open Emb
variable [Field K]
def jetCoeffs (n : ℕ) (x : ι → PowerSeries K) : ι × Fin (n+1) → K :=
  fun t => PowerSeries.coeff t.2 (x t.1)
lemma norm_map_coeff_aeval_le (σ : K →+* ℂ) {x : ι → PowerSeries K} {A B : ℝ} {d n : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → ‖σ (PowerSeries.coeff j (x i))‖ ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    ‖σ (PowerSeries.coeff n (MvPolynomial.aeval x p))‖ ≤
      exp (h + d + n + (d * A + B * n)) :=
  abv_coeff_aeval_le_linear ⟨none, σ⟩ hA hx hd hp
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {d n : ℕ} {h : ℝ}
theorem affineHeight_jetCoeffs_aeval [Finite ι] (n : ℕ) (x : ι → PowerSeries K)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + ∑ k ∈ range d, affineHeight (jetCoeffs (n / (k+1)) x) := by
  let b (k : ℕ) (v : Emb K) := v.logsAff (jetCoeffs (n / (k+1)) x)
  let a (v : Emb K) := v.arch (h + d + n)
  have hb (k : ℕ) (v : Emb K) : 0 ≤ b k v := v.logsAff_nonneg (Set.finite_range _)
  suffices affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      mean K (fun v => a v + ∑ k ∈ range d, b k v) by
    rwa [mean_add a, mean_sum _ b, mean_arch, sum_congr rfl
      (fun k _ => mean_logsAff (Set.finite_range _))] at this
  apply affineHeight_le'
  · exact (light_arch _).add (light_sum (fun k _ => light_logsAff (Set.finite_range _)))
  · intro v
    exact add_nonneg (v.arch_nonneg (by positivity)) (sum_nonneg fun k _ => hb k v)
  · rintro v ⟨i,m⟩
    rw [← add_zero (∑ k ∈ range d, b k v), ← zero_mul (m.val : ℝ)]
    refine v.abv_coeff_aeval_le (fun k _ => hb k v) ?_ (hd i) (hp i) (Nat.lt_succ_iff.mp m.2)
    intro k _ i j hj
    rw [zero_mul, add_zero]
    exact v.abv_le_exp_logsAff (Set.finite_range (jetCoeffs (n / (k+1)) x))
      (i, ⟨j, Nat.lt_succ_iff.mpr hj⟩)
theorem affineHeight_jetCoeffs_aeval_linear [Finite ι] (n : ℕ)
    {x : ι → PowerSeries K} {A B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ m ≤ n, affineHeight (jetCoeffs m x) ≤ A + B * m)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + (d * A + B * n * (1 + log d)) := by
  apply (affineHeight_jetCoeffs_aeval n x hd hh hp).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ range d, (A + B * n * ((k+1 : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun k _ => (hx _ (Nat.div_le_self ..)).trans (add_le_add le_rfl ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le hB
    _ = d * A + B * n * harmonic d := by
      simp [sum_add_distrib, ← mul_sum, harmonic]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHeight ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open PowerSeries Real Emb
variable {K : Type*} [Field K] [CharZero K]
def LinearJetHeight (f : K⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, affineHeight (fun i : Fin (n+1) => coeff i f) ≤ C * (n+1)
namespace LinearJetHeight
variable {f g : K⟦X⟧}
lemma map_iff {L : Type*} [Field L] [CharZero L] (φ : K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f := by
  simp_rw [LinearJetHeight, coeff_map, affineHeight_map φ (fun i : Fin (_+1) => coeff i f)]
variable [Algebra.IsAlgebraic ℚ K]
lemma family {ι : Type*} [Finite ι] {F : ι → K⟦X⟧} (h : ∀ i, LinearJetHeight (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, affineHeight (jetCoeffs n F) ≤ C * (n + 1) := by
  let := Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1, Finset.mem_univ _, i.2, rfl⟩)
lemma add (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f + g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+a+b, by positivity, fun n => ?_⟩
  simp_rw [map_add]
  refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  linarith [hf n, hg n, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma mul (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f * g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+(a+b), by positivity, fun n => ?_⟩
  have ba := (budget_logsAff (Set.finite_range _)).mono (hf n)
  have bb := (budget_logsAff (Set.finite_range _)).mono (hg n)
  rw [add_mul, add_mul, one_mul]
  refine ((budget_arch (by positivity)).add (ba.add bb)).aff ?_
  intro v i
  rw [coeff_mul]
  apply v.abv_sum_le_of_card
  · refine le_trans ?_ (add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega : i.val + 1 ≤ n + 1 + 1)
  intro u hu
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  rw [map_mul, exp_add]
  refine mul_le_mul ?_ ?_ (v.abv.nonneg _) (exp_nonneg _)
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i f)) ⟨u.1,by omega⟩
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i g)) ⟨u.2,by omega⟩
lemma of_finite_range (h : (Set.range (fun i => coeff i f)).Finite) : LinearJetHeight f :=
  ⟨_, affineHeight_nonneg (fun i => coeff i f), fun n =>
    (affineHeight_comp_le h Fin.val).trans (le_mul_of_one_le_right
      (affineHeight_nonneg _) (by simp))⟩
lemma const (x : K) : LinearJetHeight (C x) := by
  refine of_finite_range (((Set.finite_singleton x).insert (0 : K)).subset ?_)
  rintro _ ⟨i,rfl⟩; by_cases h : i = 0 <;> simp [coeff_C,h]
end LinearJetHeight
variable [Algebra.IsAlgebraic ℚ K]
def linearJetAlgebra (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Subalgebra K K⟦X⟧ where
  carrier := {f | LinearJetHeight f}
  add_mem' := LinearJetHeight.add
  mul_mem' := LinearJetHeight.mul
  algebraMap_mem' x := by rw [PowerSeries.algebraMap_apply]; exact LinearJetHeight.const _
lemma mem_linearJetAlgebra (f : K⟦X⟧) : f ∈ linearJetAlgebra K ↔ LinearJetHeight f := Iff.rfl
lemma affineHeight_reciprocals (n : ℕ) :
    affineHeight (fun i : Fin (n+1) => (i.val : K)⁻¹) ≤ 7 * n := by
  have hd : (denom n 1 : ℝ) ≤ Real.exp (7*n) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one, Real.log_one, add_zero, mul_one] using denom.log_bound n 1
  have hdσ (σ : K →+* ℂ) : ‖σ (denom n 1)‖ ≤ Real.exp (7*n) := by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i : K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩ := (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk, Nat.cast_mul, mul_comm _ (k:K), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'), mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul, norm_mul, map_inv₀, map_natCast σ i.val, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
lemma LinearJetHeight.integrate {f : K⟦X⟧} (hf : LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f) := by
  obtain ⟨c, hc, hh⟩ := hf
  refine ⟨c + 7, by positivity, fun n => ?_⟩
  have hc' (i : ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i : K)⁻¹ := by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim, div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i : Fin (n+1) => coeff i f))
    (fun i : Fin (n+1) => ⟨i.val.pred, (Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)
end OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Transcendence.Curves
open Arith PowerSeries
lemma Series.inverse_mem {R S α : Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b : Bound} (B : S) {f : Series R α b} (h : ∀ l, f l ∈ B) (ha : Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B := by
  let φ : B →+* R := SubringClass.subtype B
  let g : Series B α b := Series.of fun l => ⟨_, h l⟩
  have hg : Series.map φ g = f := by apply Series.ext; intro l hl; simp only [Series.map_apply, g, Series.of_apply _ hl]; rfl
  have hu : Series.aug g = 1 := by
    rw [← hg, Series.aug_map] at ha
    ext
    exact ha
  rw [← hg, ← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu), Series.map_apply]
  exact (Ring.inverse g l).property
namespace FormalHol
variable {K α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω : α → K⟦X⟧}
lemma frame_height (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l) := by
  by_cases hl : l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem
lemma frame_height_inv (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l
end FormalHol
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.JetHeight ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Arith PowerSeries Real
theorem Window.series_le {L : Line qbar} {A : Cover L} {a c : qbar}
    {v : Emb qbar} {l : ℝ} (ha : A.Window a v l) (hc : A.Window c v l)
    {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
    {b : ℝ} (h : ∀ j, v.abv (A.jets a (n+1) (L.d ^ r • x) j) ≤ exp b)
    (p : A.Fiber (.id _) c) {i m : ℕ} (him : i ≤ m) :
    v.abv (coeff i (A.taylor p.val x)) ≤ exp ((2 * n + r + 2 + m) * l + b) := by
  refine (hc.clearing hx p i).trans
    ((mul_le_mul_of_nonneg_left (ha.bound hx (exp_nonneg _) h) (exp_nonneg _)).trans ?_)
  rw [← mul_assoc, ← exp_add, ← add_mul, ← exp_add]
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith) ha.nonneg) _)
variable [WindowKit]
private theorem jetHeight_id {L : Line qbar} (A : Cover L) (p : A.Pt (.id qbar)) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  obtain ⟨r,hx⟩ := exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
  let a := A.z p
  let J := A.jets a (n+1) (L.d ^ r • x)
  let g := A.deg.factorial
  have ha : L.d.eval a ≠ 0 := (A.eval_isUnit p).ne_zero
  obtain ⟨C,hC,h⟩ := WindowKit.bound L a ha
  obtain ⟨l,b,_,h⟩ := h g
  specialize h (A := A) (.inr rfl)
  have hC' : 0 ≤ C * log (g + 2) :=
    mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hJ := affineHeight_nonneg J
  refine ⟨(2 * n + r + 2) * (C * log (g + 2)) + affineHeight J,
    add_nonneg (mul_nonneg (by positivity) hC') hJ, fun m => ?_⟩
  have b1 := b.mul (by positivity : 0 ≤ 2 * (n : ℝ) + r + 2 + m)
  have b2 := Emb.budget_logsAff (Set.finite_range J)
  apply le_trans ((b1.add b2).aff fun v i => (h v).series_le (h v) hn
    (v.abv_le_exp_logsAff (Set.finite_range J)) ⟨p,rfl⟩ (Nat.le_of_lt_succ i.isLt))
  rw [add_mul _ (affineHeight J), mul_right_comm _ (C * _) ((m : ℝ) + 1)]
  gcongr
  · rw [mul_add, mul_one, add_comm]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · exact le_mul_of_one_le_right hJ (by simp)
theorem taylor_height {k : Type} [Field k] {L : Line k} (A : Cover L)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : k →+* K} (p : A.Pt ι) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] qbar).toRingHom
  let e := A.change (σ.comp ι)
  rw [← LinearJetHeight.map_iff σ, ← taylor_map,
    ← e.taylor_pt_symm (ι' := .id _) (p.map σ)]
  exact jetHeight_id _ _ _
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.HolMat ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Matrix KaehlerDifferential Filter Set
open scoped Topology
variable {k : Type} [Field k] {α : Type*}
section
variable {A : Type} [CommRing A] [Algebra k A] {ι : k →+* ℂ}
  {x y z x' y' : Sol ι A}
theorem regularHolonomy_cast (w : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y)
    (hx : x' = x) (hy : y' = y) :
    regularHolonomy w b (γ.cast hx hy) = regularHolonomy w b γ := by
  subst x' y'; simp
variable [IsAnalyticCurve (Sol ι A)] [Finite α] [DecidableEq α]
  (w : α → Ω[A⁄k]) (n : ℕ)
def holMat (γ : πpath x y) : GL (Word α n) ℂ :=
  ((holonomy_isUnit (.fin n) (oneForm ι ∘ w) γ).map Series.leftMatrix).unit
theorem holMat_val (γ : πpath x y) :
    (holMat w n γ).val = Series.leftMatrix (regularHolonomy w (.fin n) γ) := rfl
@[simp] theorem holMat_cast (γ : πpath x y) (hx : x' = x) (hy : y' = y) :
    holMat w n (γ.cast hx hy) = holMat w n γ := by
  subst x' y'; simp
@[simp] theorem holMat_refl (x : Sol ι A) : holMat w n (.refl x) = 1 :=
  Units.ext (by rw [holMat_val, Units.val_one, regularHolonomy, holonomy_refl, map_one])
theorem holMat_trans (γ : πpath x y) (δ : πpath y z) :
    holMat w n (γ.trans δ) = holMat w n δ * holMat w n γ :=
  Units.ext (by simp [holMat_val, regularHolonomy, holonomy_trans])
@[simp] theorem holMat_symm (γ : πpath x y) :
    holMat w n γ.symm = (holMat w n γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← holMat_trans])
end
namespace Series
variable {R : Type*} [CommRing R] {n : ℕ} [Finite α] [DecidableEq α]
  (F : TWords R α n)
theorem leftMatrix_eq_of_append {v w : Word α n} {l : List α} (h : l ++ w.val = v.val) :
    leftMatrix F v w = F l := by
  rw [leftMatrix_apply, mul_apply _ _ v.2]
  rw [Finset.sum_eq_single_of_mem (l, w.val) (by simpa)]
  · rw [W_apply, if_pos ⟨rfl, w.2⟩, mul_one]
  · rintro ⟨u, j⟩ hj hne
    rw [W_apply, if_neg, mul_zero]
    rintro ⟨rfl, _⟩
    exact hne (Prod.ext (List.append_cancel_right ((mem_splits.mp hj).trans h.symm)) rfl)
theorem leftMatrix_eq_of_non_suffix {v w : Word α n}
    (h : ¬ w.val <:+ v.val) : leftMatrix F v w = 0 := by
  rw [leftMatrix_apply, mul_apply _ _ v.2]
  refine Finset.sum_eq_zero ?_
  rintro ⟨u, j⟩ hj
  rw [W_apply, if_neg, mul_zero]
  rintro ⟨rfl, _⟩
  exact h ⟨u, mem_splits.mp hj⟩
end Series
namespace Cover
variable {L : Line k} (A : Cover L) {ι : k →+* ℂ}
instance instIsAnalyticCurve : IsAnalyticCurve (A.Pt ι) :=
  ⟨fun x => ⟨A.chart ι x, A.mem_chart_source ι x⟩⟩
open Analytic
lemma oneForm_eval {p : ℂ → A.Pt ι} {t : ℂ} (hp : HolAt p t) (w : Ω[A⁄k]) :
    (oneForm ι w).eval p t = p t (A.ω.symm w) * deriv (A.z ∘ p) t := by
  obtain ⟨a, rfl⟩ := A.ω.surjective w
  rw [LinearEquiv.symm_apply_apply, A.ω_apply, oneForm_eval_smul, oneForm_eval_D _ hp]
  rfl
variable (w : α → Ω[A⁄k]) (n : ℕ) (x : U (L.poles ι)) (a : A.Fiber ι x)
def directHol (t : ℂ) : TWords ℂ α n :=
  regularHolonomy w (.fin n) (A.lift (direct x (toU _ t)) a)
theorem directHol_nil (t) : A.directHol w n x a t [] = 1 :=
  holonomy_nil ..
theorem directHol_self : A.directHol w n x a x = 1 := by
  rw [directHol, toU_coe, direct_refl, A.lift_refl, regularHolonomy_cast, regularHolonomy]
  exact holonomy_refl ..
theorem directHol_deriv {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι))
    (i : α) {l : List α} (hl : l.length < n) :
    HasDerivAt (fun u => A.directHol w n x a u (i::l))
      (A.directSection x a t (A.ω.symm (w i)) * A.directHol w n x a t l) t := by
  have hp := A.holAt_directSection a h
  have hq : BranchAt (A.directSection x a) (fun u => A.lift (direct x (toU _ u)) a) t :=
    A.branch_directSection a h
  have hh := (holonomy_deriv_cons (b := .fin n) (oneForm ι ∘ w) _ i l hl).branch hp hq
  have hd : deriv (A.z ∘ A.directSection x a) t = 1 := by
    refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).deriv
    exact ((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
      fun _ hu => A.z_directSection a hu
  rw [Function.comp_apply, A.oneForm_eval hp, hd, mul_one] at hh
  exact hh
theorem analytic_directHol {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι))
    (l : List α) : AnalyticAt ℂ (fun u => A.directHol w n x a u l) t := by
  by_cases hl : (Bound.fin n).Allows l.length
  · cases l with
    | nil => simp_rw [directHol_nil]; exact analyticAt_const
    | cons i l =>
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
      exact (A.directHol_deriv w n x a ht i hl).differentiableAt
  · simp_rw [Series.apply_long _ hl]
    exact analyticAt_const
open PowerSeries FormalHol
variable {K K' : Type*} [Field K] [Field K'] {σ : k →+* K}
def holSeries (p : A.Pt σ) : TWords K⟦X⟧ α n :=
  FormalHol.frame n (fun i => A.taylor p (A.ω.symm (w i)))
theorem map_holSeries (p : A.Pt σ) (τ : K →+* K') :
    Series.map (PowerSeries.map τ) (A.holSeries w n p) = A.holSeries w n (p.map τ) := by
  unfold holSeries
  rw [map_frame]
  congr 1; ext1 i
  exact (A.taylor_map ..).symm
theorem taylor_directHol (l : List α) :
    taylorSeries x (fun u => A.directHol w n x a u l) = A.holSeries w n a.val l := by
  let F (l) := taylorSeries x (fun u => A.directHol w n x a u l)
  let H : TWords ℂ⟦X⟧ α n := Series.of F
  have he (l) : H l = F l := by
    by_cases h : (Bound.fin n).Allows l.length
    · exact Series.of_apply _ h
    · simp [Series.apply_long _ h, F]
  change F l = _
  suffices H = A.holSeries w n a.val by rw [←this, he]
  apply Flat.eq_frame
  · have h : segment ℝ (x : ℂ) x ⊆ U (L.poles ι) := by simp
    constructor
    · rw [he]; simp [F, directHol_nil]
    intro i l hl
    rw [he, he]
    dsimp only [F]
    have ht := (A.taylorSeries_eq_taylor ((isOpen_U _).eventually_mem x.property |>.mono
      fun _ hz => A.z_directSection a hz) (A.analytic_directSection a h) (A.ω.symm (w i)))
    simp only [directSection_coe, direct_refl, monodromy_refl, Equiv.refl_apply] at ht
    rw [←ht, ← taylorSeries_deriv, ← taylorSeries_fun_mul
      (A.analytic_directSection a h _) (A.analytic_directHol w n x a h _)]
    apply taylorSeries_congr
    filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
    exact (A.directHol_deriv w n x a ht i hl).deriv
  · apply Series.ext; intro l _
    simp [he, F, directHol_self]
theorem isUnit_holSeries (p : A.Pt σ) : IsUnit (A.holSeries w n p) :=
  Series.isUnit_iff.mpr (by rw [holSeries, aug_frame]; exact isUnit_one)
section
variable [Finite α] [DecidableEq α]
def forward (t : ℂ) : GL (Word α n) ℂ :=
  holMat w n (A.lift (direct x (toU _ t)) a)
theorem forward_coe (y : U (L.poles ι)) :
    A.forward w n x a y = holMat w n (A.lift (direct x y) a) := by
  rw [forward, toU_coe]
theorem forward_val (t) :
    (A.forward w n x a t).val = Series.leftMatrix (A.directHol w n x a t) := rfl
theorem forward_self : A.forward w n x a x = 1 := by
  rw [forward_coe, direct_refl, lift_refl, holMat_cast, holMat_refl]
theorem analytic_forward {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (i j) :
    AnalyticAt ℂ (fun u => (A.forward w n x a u).val i j) t := by
  simp_rw [forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    simp_rw [Series.leftMatrix_eq_of_append _ he]
    exact A.analytic_directHol w n x a h _
  · simp_rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact analyticAt_const
def holMatSeries (p : A.Pt σ) : GL (Word α n) K⟦X⟧ :=
  ((A.isUnit_holSeries w n p).map Series.leftMatrix).unit
theorem holMatSeries_val (p : A.Pt σ) :
    (A.holMatSeries w n p).val = Series.leftMatrix (A.holSeries w n p) := rfl
theorem map_holMatSeries (p : A.Pt σ) (τ : K →+* K') :
    GeneralLinearGroup.map (PowerSeries.map τ) (A.holMatSeries w n p) =
      A.holMatSeries w n (p.map τ) := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map (PowerSeries.map τ) = _
  rw [holMatSeries_val, Series.map_leftMatrix, map_holSeries, holMatSeries_val]
theorem constant_holMatSeries (p : A.Pt σ) :
    GeneralLinearGroup.map (constantCoeff (R := K)) (A.holMatSeries w n p) = 1 := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map constantCoeff = 1
  rw [holMatSeries_val, Series.map_leftMatrix, holSeries, constantCoeff_frame, map_one]
theorem taylor_forward (i j) :
    taylorSeries x (fun u => (A.forward w n x a u).val i j) =
      (A.holMatSeries w n a.val).val i j := by
  simp_rw [forward_val, holMatSeries_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    simp_rw [Series.leftMatrix_eq_of_append _ he, taylor_directHol]
  · simp [Series.leftMatrix_eq_of_non_suffix _ he]
theorem holMatSeries_inv_val (p : A.Pt σ) :
    ((A.holMatSeries w n p)⁻¹).val =
      Series.leftMatrix (Ring.inverse (A.holSeries w n p)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [holMatSeries_val, ← map_mul, Ring.mul_inverse_cancel _ (isUnit_holSeries ..), map_one]
open Arith
variable [WindowKit] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem holMatSeries_height (p : A.Pt σ) (i j) :
    LinearJetHeight ((A.holMatSeries w n p).val i j) := by
  rw [holMatSeries_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem
theorem holMatSeries_inv_height (p : A.Pt σ) (i j) :
    LinearJetHeight (((A.holMatSeries w n p)⁻¹).val i j) := by
  rw [holMatSeries_inv_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height_inv (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem
end
open Kernel
theorem exists_core_growth (ι : k →+* ℂ) (v : A) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ p : A.Pt ι, InCore (2*R) (A.proj ι p) → ‖p v‖ ≤ R^N := by
  obtain ⟨C, n, hC, h⟩ := A.exists_growth_bound ι v
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨m+2*n, fun R hR p hp => (h (2*R) (by linarith) p hp.norm_le
    (fun _ => hp.le_dist)).trans ?_⟩
  rw [pow_add, pow_mul]
  gcongr
  · exact hm.le.trans (pow_le_pow_left₀ (by norm_num) hR m)
  · nlinarith
theorem directHol_growth (ι : k →+* ℂ) (l : List α) (hl : l.length ≤ n) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ a : A.Fiber ι x, ∀ t ∈ segment ℝ (x : ℂ) y,
        ‖A.directHol w n x a t l‖ ≤ R^N := by
  induction l with
  | nil =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ => by simp [directHol_nil]⟩
  | cons i l ih =>
    obtain ⟨m, hm⟩ := A.exists_core_growth ι (A.ω.symm (w i))
    obtain ⟨k, hk⟩ := ih (le_of_lt hl)
    refine ⟨m+k+3, fun R hR x y e a t ht => ?_⟩
    have hR0 : 0 ≤ R := by linarith
    have c := convex_segment (𝕜 := ℝ) (x : ℂ) y
    have hx := left_mem_segment ℝ (x : ℂ) y
    have core (s : ℂ) (hs : s ∈ segment ℝ (x : ℂ) y) :
        InCore (2*R) (A.proj ι (A.directSection x a s)) := by
      apply e.segment_core
      change A.z _ ∈ _
      rwa [A.z_directSection a (e.segment_subset hs)]
    have ht' : ‖t‖ ≤ 2*R := by
      simpa only [show (A.proj ι (A.directSection x a t) : ℂ) = t from
        A.z_directSection a (e.segment_subset ht)] using (core t ht).norm_le
    have ht'' : ‖t - x.val‖ ≤ R^3 :=
      (norm_sub_le ..).trans (by
        have : 2^2 ≤ R^2 := by gcongr
        nlinarith [e.source.norm_le])
    rw [pow_add, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht'' (by positivity))
    rw [← sub_zero (A.directHol w n x a t (i::l)),
      ← show A.directHol w n x a x (i::l) = 0 by simp [directHol_self]]
    refine c.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => A.directHol w n x a s (i::l))
      (fun s hs => (A.directHol_deriv w n x a
        ((c.segment_subset hx hs).trans e.segment_subset) i hl).hasDerivWithinAt) ?_ hx ht
    intro s hs
    rw [norm_mul]
    exact mul_le_mul (hm R hR _ (core s hs)) (hk R hR x y e a s hs)
      (norm_nonneg _) (by positivity)
theorem holMat_growth [Finite α] [DecidableEq α] (ι : k →+* ℂ) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ (a : A.Fiber ι x) i j,
        ‖(holMat w n (A.lift (direct x y) a)).val i j‖ ≤ R^N := by
  choose N h using fun l : Word α n => A.directHol_growth w n ι l.val l.2
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun R hR x y e a i j => ?_⟩
  rw [← forward_coe, forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    have hl : l.length ≤ n := le_trans (by rw [←he, List.length_append]; omega)
      (show i.val.length ≤ n from i.2)
    exact (h ⟨l, hl⟩ R hR x y e a y (right_mem_segment ..)).trans
      (pow_le_pow_right₀ (by linarith) (hM (mem_range_self _)))
  · rw [Series.leftMatrix_eq_of_non_suffix _ he, norm_zero]
    positivity
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix ===
section
section
namespace OAI.NumberTheory.Transcendence
open Matrix
variable {m n p 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}
    [Fintype n]
lemma analyticAt_matrix_mul (A : E → Matrix m n 𝕜) (B : E → Matrix n p 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
    (hB : ∀ i j, AnalyticAt 𝕜 (fun z => B z i j) x) (i : m) (j : p) :
    AnalyticAt 𝕜 (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)
variable [DecidableEq n]
section
variable (A : E → Matrix n n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
include hA
lemma analyticAt_det : AnalyticAt 𝕜 (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)
lemma analyticAt_adjugate (i j) :
    AnalyticAt 𝕜 (fun z => (A z).adjugate i j) x := by
  simp only [adjugate_apply]
  apply analyticAt_det
  intro i' j'
  by_cases h : i' = j
  · subst i'
    simp only [updateRow_self]
    exact analyticAt_const
  · simp only [updateRow_ne h]
    exact hA i' j'
lemma analyticAt_matrix_inv (hne : (A x).det ≠ 0) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((analyticAt_det A hA).inv hne).mul (analyticAt_adjugate A hA i j)
end
lemma analyticAt_GL_inv (A : E → GL n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => (A z).val i j) x) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹.val i j) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact analyticAt_matrix_inv _ hA (Matrix.isUnits_det_units (A x)).ne_zero i j
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteHol ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Curves Matrix Arith Groups
lemma Groups.glEntries_inv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g : GL ι R) (v) :
    glEntries g⁻¹ v = glEntries g (!v.1, v.2) := by
  rcases v with ⟨_ | _, _⟩ <;> rfl
namespace Arc
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma Light.inv {t : Transition ι} {c : ℕ} {h : Hol ι}
    (hh : Light t c h) : Light t c h⁻¹ where
  upper := hh.upper.left_inverse (Units.inv_mul h)
  constant := by rw [map_inv, hh.constant, inv_one]
  inField v j := by rw [glEntries_inv]; exact hh.inField ..
  height N := by
    refine le_trans (affineHeight_mono (Set.finite_range _) ?_) (hh.height N)
    rintro _ ⟨⟨v,i⟩, rfl⟩
    simp only [glEntries_inv]
    exact ⟨(_, i), rfl⟩
lemma taylorSeries_glEntries {x : ℂ} {g : ℂ → GL ι ℂ}
    {G : GL ι (PowerSeries ℂ)}
    (ha : ∀ i j, AnalyticAt ℂ (fun z => (g z).val i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => (g z).val i j) = G.val i j)
    (v) : taylorSeries x (fun z => glEntries (g z) v) = glEntries G v := by
  rcases v with ⟨_ | _, i, j⟩
  · exact ht i j
  let M := Matrix.of fun i j => taylorSeries x (fun z => ((g z)⁻¹).val i j)
  change M i j = _
  suffices G.val * M = 1 by
    rw [← Units.inv_eq_of_mul_eq_one_right this]
    rfl
  have hb := analyticAt_GL_inv g ha
  ext a b : 1
  simp only [mul_apply, ← ht, M, of_apply]
  simp_rw [← taylorSeries_fun_mul (ha _ _) (hb _ _)]
  rw [← taylorSeries_fun_sum (fun _ _ => (ha _ _).fun_mul (hb _ _))]
  simp only [← mul_apply, Units.mul_inv, taylorSeries_const]
  simp [one_apply, apply_ite PowerSeries.C]
end
variable {k α V : Type} [Field k] [Finite α] [DecidableEq α] {L : Line k}
variable {A : Cover L} {n : ℕ}
open Curves.Series
omit [Finite α] [DecidableEq α] in
lemma revLen_lt {u v : Word α n} : revLen u < revLen v ↔ v.val.length < u.val.length := by
  have := u.length_le
  have := v.length_le
  unfold revLen
  omega
lemma tri_leftMatrix {R : Type} [CommRing R] (f : TWords R α n) (h : aug f = 1) :
    (leftMatrix f).BlockUnitriangular revLen :=
  (blockUnitriangular_leftMatrix f h).mono (fun _ _ hv => revLen_lt.mpr hv)
namespace Family
variable (F : Family A α V)
lemma p_tri [Curves.Perfect] [CurveTopo] (n) (v) (z) : (F.p n v z).val.BlockTriangular revLen := by
  intro i j h
  exact (F.b v).compGL_triangular F.basis n _ _ i j (revLen_lt.mp h)
variable {v : V} {x y : A.Pt (F.ι v)} (q : πpath x y)
lemma transport_tri (n) : (F.transport n v q).val.BlockUnitriangular revLen := by
  rw [transport, PathBasis.transportGL_same]
  exact tri_leftMatrix _ (by simp)
lemma holMat_tri (n) : (holMat F.ω n q).val.BlockUnitriangular revLen := by
  rw [holMat_val]
  exact tri_leftMatrix _ (by simp [regularHolonomy])
@[simp] lemma transport_symm (n) : F.transport n v q.symm = (F.transport n v q)⁻¹ :=
  PathBasis.transportGL_symm ..
namespace Route
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}
lemma dR_transport [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _)) :
    t.dR τ (F.transport n _ q) = holMat F.ω n q := by
  rw [Transition.dR, (R.dst h).period, (R.src h).period, transport, PathBasis.map_transportGL,
    mul_inv_eq_iff_eq_mul]
  apply Units.ext
  exact (F.b _).compGL_transport _ F.basis n _ q
variable (z : Sol (RingHom.id k) A)
def hol : Hol (Word α n) := A.holMatSeries F.ω n (z.extend R.ρ)
lemma map_hol {B : Type} [Field B] (g : qbar →+* B) {j : k →+* B}
    (hj : ∀ e, g (R.ρ e) = j e) :
    GeneralLinearGroup.map (PowerSeries.map g) (R.hol z) =
      A.holMatSeries F.ω n (z.extend j) := by
  obtain rfl : g.comp R.ρ = j := RingHom.ext hj
  exact A.map_holMatSeries ..
lemma hol_inField (v) (l : ℕ) :
    qbar.val (PowerSeries.coeff l (glEntries (R.hol z) v)) ∈ t.K := by
  have : R.hol z =
      GeneralLinearGroup.map (PowerSeries.map R.ρ) (A.holMatSeries F.ω n z) :=
    (A.map_holMatSeries ..).symm
  rw [this, glEntries_map, Function.comp_apply, PowerSeries.coeff_map]
  exact R.ρ_mem _
lemma eventually_light [Cover.WindowKit] :
    ∀ᶠ c : ℕ in Filter.atTop, Light t c (R.hol z) := by
  obtain ⟨C,hC,h⟩ := LinearJetHeight.family (F := glEntries (R.hol z)) (by
    rintro ⟨_ | _, i, j⟩
    · exact A.holMatSeries_height ..
    · exact A.holMatSeries_inv_height ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop C)]
    with c (hc : C ≤ (c : ℝ))
  refine ⟨?_, A.constant_holMatSeries .., R.hol_inField z, ?_⟩
  · rw [R.grade, hol, A.holMatSeries_val]
    exact tri_leftMatrix _ (by rw [Cover.holSeries, FormalHol.aug_frame])
  · rintro (_ | N)
    · refine le_trans (congrArg affineHeight (Subsingleton.elim _ 0)).le ?_
      simp
    · push_cast
      exact (h N).trans (mul_le_mul_of_nonneg_right hc (by positivity))
end Route
def mark (v : V) (z : Sol (RingHom.id k) A) : U (L.poles (F.ι v)) :=
  A.proj (F.ι v) (z.extend _)
def pin (v : V) (z : Sol (RingHom.id k) A) : A.Fiber (F.ι v) (F.mark v z) :=
  ⟨z.extend _, rfl⟩
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}
lemma Route.taylor_forward (h : t.valid τ) (z : Sol (RingHom.id k) A) (u) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries (A.forward F.ω n _ (F.pin (R.low τ) z) w) u) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) u) := by
  have hm := R.map_hol z (emb τ) (R.commute_low h)
  rw [taylorSeries_glEntries (A.analytic_forward _ _ _ _ (by simp)) (A.taylor_forward _ _ _ _)]
  rw [pin, ← hm, glEntries_map]
  rfl
end Family
end Arc
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteLabels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc.Family
open Curves Matrix Cover
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
section
variable (F : Family A α V) (s : A.FrameSheet F.a α n m)
def label (v : V) (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    s.E.Fiber (F.ι v) (F.mark v z) :=
  (s.label (F.b v) _).symm (F.pin v z, u)
@[simp] lemma pullFiber_label (v z u) :
    pullFiber s.proj (F.label s v z u) = F.pin v z :=
  s.pullFiber_label_symm ..
@[simp] lemma tag_label (v z u) :
    s.tag (F.b v) (F.label s v z u).val = u :=
  s.tag_label_symm ..
lemma pull_label (v z u) :
    pull s.proj (F.label s v z u).val = z.extend (F.ι v) :=
  congrArg Subtype.val (F.pullFiber_label ..)
end
namespace Route
variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}
abbrev Spot (z : Sol (RingHom.id k) A) :=
  s.E.Fiber R.ρ (R.ρ (A.z z))
def view (h : t.valid τ) (z : Sol (RingHom.id k) A) :
    R.Spot s z ≃ s.E.Fiber (F.ι (R.low τ)) (F.mark (R.low τ) z) :=
  s.E.mapFiberOf (emb τ) (RingHom.ext (R.commute_low h)) (R.commute_low h _)
lemma view_apply (h : t.valid τ) (z q b) :
    (R.view s h z q).val b = emb τ (q.val b) :=
  s.E.mapFiberOf_apply ..
def tag (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    R.Spot s z :=
  (s.E.mapFiberOf qbar.val.toRingHom (RingHom.ext R.commute_high) (R.commute_high _)).symm
    (F.label s R.high z u)
lemma tag_high (z u b) :
    ((R.tag s z u).val b : ℂ) = (F.label s R.high z u).val b :=
  s.E.mapFiberOf_symm_apply qbar.val.toRingHom
    (RingHom.ext R.commute_high) (R.commute_high (A.z z)) (F.label s R.high z u) b
lemma pull_tag (z u) : pull s.proj (R.tag s z u).val = z.extend R.ρ := by
  apply Sol.ext; intro a; apply Subtype.ext
  rw [pull_apply, tag_high, ← pull_apply, pull_label]
  exact (R.commute_high _).symm
lemma view_tag (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e)
    (u : Sheet (Word α n) m) :
    R.view s h z (R.tag s z u) =
      F.label s (R.low τ) z (e.orient τ m * u) := by
  have hc : Sol.Conj (liftGQ τ) (F.label s R.high z u).val
      (R.view s h z (R.tag s z u)).val := by
    intro b
    rw [← R.tag_high, ← coe_galRes, galRes_liftGQ, R.view_apply, emb_apply]
  have hp : pull s.proj (R.view s h z (R.tag s z u)).val = z.extend _ := by
    apply Sol.ext; intro a
    rw [pull_apply, view_apply, ← pull_apply, pull_tag]
    exact R.commute_low h _
  apply Subtype.ext
  apply (s.bijective (F.b (R.low τ))).injective
  dsimp only
  rw [s.tag_conj (F.b R.high) _ hc, hp, pull_label, pull_label, tag_label, tag_label, he.orient]
  rfl
lemma tag_low (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e) (u b) :
    emb τ ((R.tag s z u).val b) =
      (F.label s (R.low τ) z (e.orient τ m * u)).val b := by
  rw [← R.view_tag s h he, view_apply]
variable (g : GK t.K)
lemma ρ_fixed (a) : (g : GQ) (R.ρ a) = R.ρ a :=
  g.property ⟨_, R.ρ_mem a⟩
def spotsPerm (z) : Equiv.Perm (R.Spot s z) :=
  s.E.mapFiberOf (g : GQ).toAlgHom.toRingHom (RingHom.ext (R.ρ_fixed g)) (R.ρ_fixed g _)
lemma spotsPerm_apply (z q b) : (R.spotsPerm s g z q).val b = (g : GQ) (q.val b) :=
  s.E.mapFiberOf_apply ..
lemma tag_gk {z e} (he : F.Reads R.high (R.low g) g z e) (u b) :
    (g : GQ) ((R.tag s z u).val b) = (R.tag s z (e.orient g m * u)).val b := by
  apply Subtype.val_injective
  rw [tag_high]
  rw [← R.low_gk g]
  exact R.tag_low s (R.valid g) he u b
end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Display ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Matrix MatrixApprox
open scoped Kronecker
variable {A : Finset ℂ}
structure Display (ι : U A → Type*) (S : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  move {x y : U A} : πpath x y → Matrix (ι y) (ι x) ℂ
namespace Display
variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)
abbrev write (x) := (D.chart x).mat
abbrev read (x) := (D.chart x).inv
def paint {x y : U A} (p : πpath x y) : Matrix S S ℂ :=
  (D.chart y).change (D.chart x) (D.move p)
lemma paint_write {x y : U A} (p : πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..
lemma read_paint {x y : U A} (p : πpath x y) :
    D.read y * D.paint p = D.move p * D.read x := by
  classical
  rw [paint, Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [read]
variable {H H' : Type*} {x y : U A}
def ins (r : H → ι x) : Matrix S H ℂ := (D.write x).submatrix id r
def out (r : H → ι x) : Matrix H S ℂ := (D.read x).submatrix r id
lemma out_paint_ins (r : H → ι x) (r' : H' → ι y) (p : πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r := by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc, D.paint_write, ← Matrix.mul_assoc]
  simp [read, write]
def page (r : H → ι x) : Matrix S H (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i (r j)
def scan (r : H → ι x) : Matrix H S (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.move (direct (toU _ z) x) * D.read (toU _ z)) (r i) j
variable [∀ x, DecidableEq (ι x)]
structure Sound : Prop where
  refl (x : U A) : D.move (.refl x) = 1
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    D.move (p.trans q) = D.move q * D.move p
  analytic (x : U A) (i j) : AnalyticAt ℂ (fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i j) (x : ℂ)
namespace Sound
variable {D} (h : D.Sound)
include h
lemma paint_trans {z} (p : πpath x y) (q : πpath y z) :
    D.paint (p.trans q) = D.paint q * D.paint p := by
  rw [paint, h.trans]
  exact Coord.change_mul ..
lemma paint_analytic (i j) :
    AnalyticAt ℂ (fun z => D.paint (direct x (toU _ z)) i j) (x : ℂ) :=
  analyticAt_matrix_mul _ (fun _ => D.read x)
    (h.analytic x) (fun _ _ => analyticAt_const) i j
variable [DecidableEq S]
lemma paint_refl (x : U A) : D.paint (.refl x) = 1 := by
  rw [paint, h.refl, Coord.change_one]
def iso (p : πpath x y) : GL S ℂ where
  val := D.paint p
  inv := D.paint p.symm
  val_inv := by rw [← h.paint_trans, Path.Homotopic.Quotient.symm_trans, h.paint_refl]
  inv_val := by rw [← h.paint_trans, Path.Homotopic.Quotient.trans_symm, h.paint_refl]
def system : System A S where
  T := D.paint
  refl := h.paint_refl
  trans := h.paint_trans
  analytic _ := h.paint_analytic
  analytic_rev x i j := by
    simp_rw [← direct_symm x]
    exact analyticAt_GL_inv (fun z => h.iso (direct x (toU _ z))) h.paint_analytic i j
lemma H_mul (r : H → ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page, of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply, System.H, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const, taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const
lemma mul_I (r : H → ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan, of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply, System.I, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)
lemma fullG (r : H → ι x) (r' : H' → ι y)
    (m t : ℕ) (z : ℕ → U A) (hx : z 0 = x) (hy : z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1 : Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
      jetMat (len m t) (D.page r) := by
  simp only [← h.H_mul, ← h.mul_I, jetMat_mul, jetMat_C, System.fullG,
    System.full, Matrix.mul_assoc, hx, hy]
lemma out_transfer_ins (r : H → ι x) (r' : H' → ι y)
    {x' y'} (p : πpath x' y') (hx : x' = x) (hy : y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r := by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p
end Sound
end Display
structure Wreath (ι : U A → Type*) (S J : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  act {x y : U A} : πpath x y → (ι x ≃ ι y)
  block {x y : U A} : πpath x y → ι x → Matrix J J ℂ
namespace Wreath
variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]
structure Sound : Prop where
  refl (x : U A) : W.act (.refl x) = .refl _
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    W.act (p.trans q) = (W.act p).trans (W.act q)
  refl_block (x : U A) (i) : W.block (.refl x) i = 1
  trans_block {x y z : U A} (p : πpath x y) (q : πpath y z) (i) :
    W.block (p.trans q) i = W.block q (W.act p i) * W.block p i
  analytic_chart (x : U A) (s i) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) i)) (x : ℂ)
  analytic_block (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    W.block (direct x (toU _ z)) i a b) (x : ℂ)
  analytic_chart_rev (x : U A) (i s) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) i) s) (x : ℂ)
  analytic_block_rev (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    let p := direct x (toU _ z)
    W.block p.symm (W.act p i) a b) (x : ℂ)
lemma Sound.symm {W : Wreath ι S J} (h : W.Sound) (p : πpath x y) :
    W.act p.symm = (W.act p).symm := by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← h.trans,
      Path.Homotopic.Quotient.symm_trans, h.refl]
  rfl
variable [∀ x, DecidableEq (ι x)]
def display : Display (fun x => ι x × J) (S × J) where
  chart x := (W.chart x).kronecker (.refl ℂ J)
  move p := (route (W.act p) (W.block p)).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)
omit [DecidableEq J] in
lemma move_apply (p : πpath x y) (i j) :
    W.display.move p i j =
      if i.1 = W.act p j.1 then W.block p j.1 i.2 j.2 else 0 :=
  rfl
lemma write_def (x : U A) : W.display.write x = (W.chart x).mat ⊗ₖ 1 := by
  simp [Display.write, display]
lemma read_def (x : U A) : W.display.read x = (W.chart x).inv ⊗ₖ 1 := by
  simp [Display.read, display]
lemma write_move_apply (p : πpath x y) (i j) :
    (W.display.write y * W.display.move p) i j =
      (W.chart y).mat i.1 (W.act p j.1) * W.block p j.1 i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, write_def]
  simp [W.move_apply, one_apply]
lemma move_read_apply (p : πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, read_def]
  simp [W.move_apply, one_apply, ← Equiv.symm_apply_eq]
namespace Sound
variable {W} (h : W.Sound)
include h
lemma display : W.display.Sound where
  refl x := by
    simp only [Wreath.display, h.refl, Equiv.coe_refl]
    rw [show W.block (.refl x) = _ from funext (h.refl_block x)]
    rw [route_one, submatrix_one_equiv]
  trans p q := by
    simp only [Wreath.display]
    rw [submatrix_mul_equiv, route_mul, h.trans,
      show W.block (p.trans q) = _ from funext (h.trans_block p q)]
    rfl
  analytic x i j := by
    simp_rw [W.write_move_apply]
    exact (h.analytic_chart x _ _).mul (h.analytic_block x _ _ _)
variable {H : Type*} (r : H → ι x)
lemma page_eq (F : Matrix S H (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ s i, taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page, of_apply, W.write_move_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _), hf, hm]
  rfl
lemma scan_eq (F : Matrix H S (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ i s, taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      let p := direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan, of_apply, W.move_read_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [← direct_symm x, h.symm, Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _), hf,
      hm, mul_comm]
  rfl
end Sound
variable {a b : ℝ} {p : πpath x y}
omit [DecidableEq J]
lemma move_small (hb : ∀ i, MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _
lemma chart_small (h : (W.chart x).Small b) :
    (W.display.chart x).Small b := by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)
lemma paint_small (hb : ∀ i, MatSmall a (W.block p i))
    (hx : (W.chart x).Small b) (hy : (W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)
end Wreath
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Tracing ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval
variable {A : Finset ℂ} {x y : U A} {t : ℕ}
def Traces (p : πpath x y) (t : ℕ) (z : ℕ → U A) : Prop :=
  ∃ (hx : z 0 = x) (hy : z t = y), path t z = p.cast hx hy
variable {p : πpath x y} {z : ℕ → U A}
lemma Traces.source (h : Traces p t z) : z 0 = x :=
  h.choose
lemma Traces.target (h : Traces p t z) : z t = y :=
  h.choose_spec.choose
lemma Traces.path_eq (h : Traces p t z) : path t z = p.cast h.source h.target :=
  h.choose_spec.choose_spec
private lemma uniform_partition (ht : 0 < t) :
    ∃ s : ℕ → I, s 0 = 0 ∧ s t = 1 ∧ ∀ i, dist (s i) (s (i+1)) ≤ 1 / (t : ℝ) := by
  have ht' := Nat.cast_pos (α := ℝ) |>.mpr ht
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i:ℝ) / t), ?_, ?_, fun i => ?_⟩
  · simp
  · simp [ht'.ne']
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, ← sub_div]
  simp [abs_of_pos ht']
private lemma sample {R : ℝ} (γ : Path x y) (s : ℕ → I)
    (hs : s 0 = 0) (ht : s t = 1)
    (h : ∀ i r, r ∈ uIcc (s i) (s (i+1)) → Edge R (γ (s i)) (γ r)) :
    Traces (mk γ) t (fun i => γ (s i)) := by
  have key (i : ℕ) : path i (fun i => γ (s i)) = mk (γ.subpath (s 0) (s i)) := by
    induction i with
    | zero => rw [path, γ.subpath_self, mk_refl]
    | succ i ih =>
      have E : mk (γ.subpath (s i) (s (i+1))) = direct (γ (s i)) (γ (s (i+1))) := by
        refine eq_direct (convex_bubble (γ (s i))) (bubble_subset _) fun b => ?_
        obtain ⟨r,hr,hr'⟩ := (γ.range_subpath (s i) (s (i+1))).le (mem_range_self b)
        rw [← hr']
        exact (h i r hr).mem_bubble
      rw [path_step, ih, ← E, ← mk_trans]
      exact eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
  unfold Traces
  rw [key]
  change ∃ (hx : γ (s 0) = x) (hy : γ (s t) = y),
    mk (γ.subpath (s 0) (s t)) = (mk γ).cast hx hy
  rw [hs, ht]
  exact ⟨γ.source, γ.target, by rw [γ.subpath_zero_one, mk_cast]⟩
lemma eventually_sample (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ z, (∀ i, InCore R (z i)) ∧ (∀ i, dist (z i) (z (i+1)) ≤ δ) ∧ Traces p t z := by
  induction p using πpath.ind with | mk γ =>
  filter_upwards [eventually_gt_atTop 0,
      eventually_subset_core (isCompact_range γ.continuous)] with R hR hc δ hδ
  obtain ⟨ε, hε, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous)
    (min δ (1 / R / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)]
    with t ht (het : 1 / (t : ℝ) < ε)
  obtain ⟨s,h₀,h₁,hs⟩ := uniform_partition ht
  have core r := hc (mem_range_self r)
  refine ⟨_, fun i => core (s i),
    fun i => (hcont ((hs i).trans_lt het)).le.trans (min_le_left ..),
    sample (R := R) γ s h₀ h₁ ?_⟩
  intro i r hr
  have hd : dist (s i) r ≤ dist (s i) (s (i+1)) := by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact Real.dist_le_of_mem_uIcc left_mem_uIcc hr
  exact .of_dist (core _) (core _)
    ((hcont ((hd.trans (hs i)).trans_lt het)).le.trans (min_le_right ..))
lemma path_square {z' : ℕ → U A} {R S : ℝ}
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) :
    (path t z).trans (direct (z t) (z' t)) = (direct (z 0) (z' 0)).trans (path t z') := by
  induction t with
  | zero => rw [path, path, refl_trans, trans_refl]
  | succ i ih =>
    specialize ih (fun j hj => he j (by omega)) (fun j hj => he' j (by omega))
      (fun j hj => h j (by omega))
    rw [path_step, path_step, ← trans_assoc _ (path i z'), ← ih, trans_assoc, trans_assoc,
      (he i (by omega)).direct_trans (h _ le_rfl),
      (h i (by omega)).direct_trans (he' i (by omega))]
lemma Traces.congr {z' : ℕ → U A} {R S : ℝ} (hz : Traces p t z)
    (hx : z' 0 = x) (hy : z' t = y)
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) : Traces p t z' := by
  have aux {a b c d : U A} (h₁ : a = x) (h₂ : b = y) (h₃ : c = x) (h₄ : d = y)
      {q : πpath c d} (e : (p.cast h₁ h₂).trans (direct b d) = (direct a c).trans q) :
      q = p.cast h₃ h₄ := by
    subst a b c d
    simpa using e.symm
  have e := path_square he he' h
  rw [hz.path_eq] at e
  exact ⟨hx, hy, aux _ _ hx hy e⟩
private lemma perturb {R δ ε : ℝ} (hR : 1 ≤ R) (hδ : 3 * ε ≤ δ) (hε : 3 * ε ≤ 1 / (2 * R) / 2)
    (hc : ∀ i, InCore R (z i)) (hd : ∀ i, dist (z i) (z (i+1)) ≤ ε)
    (hz : Traces p t z)
    {w : ℕ → ℂ} (hx : w 0 = x) (hy : w t = y) (hw : ∀ i, dist (z i : ℂ) (w i) ≤ ε) :
    ∃ z', (∀ i, w i = (z' i : ℂ)) ∧ Chain (2 * R) δ t z' ∧ Traces p t z' := by
  have hε0 := dist_nonneg.trans (hd 0)
  have hr := one_pos.trans_le hR
  have hε' : ε ≤ 1 / R / 2 := by rw [mul_comm 2, ← div_div] at hε; linarith
  let z' (i) : U A :=
    ⟨w i, (hc i).ball_subset (Metric.mem_ball'.mpr <|
      ((hw i).trans hε').trans_lt (half_lt_self (by positivity)))⟩
  have hw : ∀ i, dist (z i) (z' i) ≤ ε := hw
  have hc' i := (hc i).of_close hR ((hw i).trans hε')
  have hd' i : dist (z' i) (z' (i+1)) ≤ 3 * ε := by
    linarith [hd i, hw i, hw (i+1), dist_triangle4 (z' i) (z i) (z (i+1)) (z' (i+1)),
      dist_comm (z i) (z' i)]
  exact ⟨z', fun _ => rfl, ⟨fun _ => hc' _, fun _ => (hd' _).trans hδ⟩,
    hz.congr (Subtype.ext hx) (Subtype.ext hy)
      (fun i _ => .of_dist (hc i) (hc _) ((hd i).trans hε'))
      (fun i _ => .of_dist (hc' i) (hc' _) ((hd' i).trans hε))
      (fun i _ => .of_dist ((hc i).mono hr (by linarith)) (hc' _) (by linarith [hw i]))⟩
variable {K : Type*}
lemma eventually_tracing_pi {ι : Type*} [Finite ι] {A : ι → Finset ℂ}
    {x y : ∀ v, U (A v)} {f : K → ι → ℂ} (hf : DenseRange f)
    {a b : K} (ha : ∀ v, f a v = x v) (hb : ∀ v, f b v = y v)
    (p : ∀ v, πpath (x v) (y v)) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∀ v, ∃ z : ℕ → U (A v), (∀ i, f (w i) v = z i) ∧ Chain R δ t z ∧ Traces (p v) t z := by
  cases nonempty_fintype ι
  have h : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_all.mpr fun v => eventually_sample (p v))]
    with R hR hs δ hδ
  rw [show R = 2 * (R / 2) by ring]
  generalize R / 2 = S at hR hs ⊢
  let ε := min δ (1 / (2*S) / 2) / 3
  have hs' := one_pos.trans_le hR
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun v => hs v ε hε]
    with t ht h
  choose z hc hd hz using h
  choose u hu using fun i => Metric.denseRange_iff.mp hf (fun v => (z v i : ℂ)) ε hε
  let w i := if i = 0 then a else if i = t then b else u i
  have hw : w 0 = a := if_pos rfl
  have hw' : w t = b := by simp [w, ht.ne']
  refine ⟨w, hw, hw', fun v => perturb hR ?_ ?_ (hc v) (hd v) (hz v) ?_ ?_ ?_⟩
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_left ..
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_right ..
  · rw [hw, ha]
  · rw [hw', hb]
  · intro i
    by_cases hi : i = 0
    · rw [hi, hw, ha, (hz v).source, dist_self]
      exact hε.le
    by_cases hi' : i = t
    · rw [hi', hw', hb, (hz v).target, dist_self]
      exact hε.le
    rw [show w i = u i by simp [w, hi, hi']]
    exact (dist_le_pi_dist (fun v => (z v i : ℂ)) _ v).trans (hu i).le
lemma eventually_tracing {f : K → ℂ} (hf : DenseRange f)
    {a b : K} (ha : f a = x) (hb : f b = y) (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∃ z : ℕ → U A, (∀ i, f (w i) = z i) ∧ Chain R δ t z ∧ Traces p t z := by
  have hd : DenseRange (fun k (_ : Unit) => f k) :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp hf
      (Homeomorph.funUnique Unit ℂ).symm.continuous
  simpa only [forall_const] using
    eventually_tracing_pi hd (fun _ => ha) (fun _ => hb) (fun _ => p)
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Preparation ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (log exp)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}
structure Terrain (ι : Type) [DecidableEq ι] [Fintype ι]
    (S : Type) [Fintype S] (A : Finset ℂ) where
  F : U A → Type
  [fin : ∀ x, Fintype (F x)]
  chart (x) : Coord S (F x) ℂ
  act {x y : U A} : πpath x y → F x ≃ F y
  tr {x y : U A} : πpath x y → F x → GL ι ℂ
noncomputable instance _inst_b703_fin_1 : {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {S : Type} → [inst_2 : Fintype.{0} S] → {A : Finset.{0} ℂ} → (self : OAI.NumberTheory.Transcendence.Arc.Terrain ι S A) → (x : ↑(OAI.NumberTheory.Transcendence.Curves.U A)) → Fintype.{0} (self.F x) := @_root_.OAI.NumberTheory.Transcendence.Arc.Terrain.fin
namespace Terrain
variable {S : Type} [Fintype S] {A : Finset ℂ} (T : Terrain ι S A)
def localMat (x) (u : T.F x) (z : ℂ) : GL ι ℂ :=
  T.tr (direct x (toU _ z)) u
def localWrite (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)
def localRead (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s
structure Moderate (grade : ι → ℕ) (C H : ℝ) : Prop where
  refl (x) : T.act (.refl x) = .refl _
  trans {x y z} (p : πpath x y) (q : πpath y z) :
    T.act (p.trans q) = (T.act p).trans (T.act q)
  refl_tr (x) (u) : T.tr (.refl x) u = 1
  trans_tr {x y z} (p : πpath x y) (q : πpath y z) (u) :
    T.tr (p.trans q) u = T.tr q (T.act p u) * T.tr p u
  upper {x y} (p : πpath x y) (u) : (T.tr p u).val.BlockUnitriangular grade
  analytic_write (x u s) : AnalyticAt ℂ (T.localWrite x u s) x
  analytic_read (x u s) : AnalyticAt ℂ (T.localRead x u s) x
  analytic (x u i j) : AnalyticAt ℂ (fun z => (T.localMat x u z).val i j) (x : ℂ)
  chart_small {x r} : 1 ≤ r → InCore (exp r) x → (T.chart x).Small (H + C * r)
  tr_small {x y r} (u) : 1 ≤ r → Edge (exp r) x y →
    MatSmall (C * r) (T.tr (direct x y) u).val
variable [NeZero n] {x y : U A}
structure Match (a : Sheet ι n → T.F x) (b : Sheet ι n → T.F y)
    (t : Transition ι) (σ : GQ) (p : πpath x y) (g : GL ι ℤ) : Prop where
  matrix (u) : T.tr p (a u) = t.dR σ g
  update (u' u) : b u' = T.act p (a u) ↔ u' = t.step σ n g * u
end Terrain
structure Slot (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  S : Type
  [fin : Fintype S]
  write : Matrix S (Sheet ι n) (PowerSeries qbar)
  read : Matrix (Sheet ι n) S (PowerSeries qbar)
noncomputable instance _inst_b703_fin_2 : {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {n : ℕ} → (self : OAI.NumberTheory.Transcendence.Arc.Slot ι n) → Fintype.{0} self.S := @_root_.OAI.NumberTheory.Transcendence.Arc.Slot.fin
namespace Slot
variable [NeZero n]
structure Controlled (s : Slot ι n) (t : Transition ι) (C H : ℝ) : Prop where
  card : (Fintype.card s.S : ℝ) ≤ C * Fintype.card (Sheet ι n)
  height_write (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.write)
  height_read (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.read)
  invariant (σ : GK t.K) : ∃ e : Equiv.Perm s.S,
    (∀ i u, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.write i u) =
      s.write (e i) (t.src.orient σ n * u)) ∧
    (∀ u i, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.read u i) =
      s.read (t.dst.orient σ n * u) (e i))
structure Scene (s : Slot ι n) (t : Transition ι) (h h' : Hol ι) (σ : GQ)
    (R δ : ℝ) (l : ℕ) (w : ℕ → qbar) (C H : ℝ) where
  A : Finset ℂ
  geom : Geometry A R
  T : Terrain ι s.S A
  moderate : T.Moderate t.grade C H
  x : U A
  y : U A
  a : Sheet ι n → T.F x
  b : Sheet ι n → T.F y
  z : ℕ → U A
  chain : Chain R δ l z
  base (i) : emb σ (w i) = z i
  path : πpath x y
  traces : Traces path l z
  target : σ = 1 → T.Match a b t σ path t.target
  moves (p : πpath x y) :
    (∀ u' u, b u' ≠ T.act p (a u)) ∨
      (∃ g ∈ t.moves σ, T.Match a b t σ p g)
  write (i u) :
    taylorSeries x (T.localWrite x (a u) i) =
      PowerSeries.map (emb σ) (s.write i u)
  read (u i) :
    taylorSeries y (T.localRead y (b u) i) =
      PowerSeries.map (emb σ) (s.read u i)
  hol (u v) :
    taylorSeries x (fun z => glEntries (T.localMat x (a u) z) v) =
      PowerSeries.map (emb σ) (glEntries h v)
  hol' (u v) :
    taylorSeries y (fun z => glEntries (T.localMat y (b u) z)⁻¹ v) =
      PowerSeries.map (emb σ) (glEntries h' v)
end Slot
def Prepared (t : Transition ι) (Q : Prop) : Prop :=
  {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite ∧
  ∃ R : ℝ, 100 ≤ R ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (l : ℕ) (w : ℕ → qbar) (C : ℕ) (h h' : Hol ι),
      (∀ i, (w i : ℂ) ∈ t.K) ∧ t.delta = w 0 - w l ∧
      1 ≤ C ∧ Light t C h ∧ Light t C h' ∧
      ∀ n : ℕ, [NeZero n] → 2 ≤ n →
        ∃ (s : Slot ι n) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧
          s.Controlled t C H ∧
          ∀ σ, t.valid σ → Nonempty (s.Scene t h h' σ R δ l w C H)
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.TransferChart ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
namespace Transfer
variable (T : A.Transfer)
section
variable {ι : k →+* ℂ} {S : Type} [Fintype S]
def chart {w : U (L.poles ι)} (e : S ≃ A.Fiber ι w) (x : U (L.poles ι)) :
    Coord S (A.Fiber ι x) ℂ where
  mat := Matrix.of fun s p => T.K true p.val (e s).val
  inv := Matrix.of fun p s => T.K false p.val (e s).val
  mat_inv := by
    intro d
    ext i j
    rw [one_apply, mul_apply]
    simpa using T.sum_sheet true (L.eval_isUnit_coe ι x).ne_zero (e i) (e j)
  inv_mat := by
    intro d
    ext i j
    rw [one_apply, mul_apply, ← Equiv.sum_comp e.symm]
    by_cases h : i = j <;> simpa [h] using T.sum_slot false (L.eval_isUnit_coe ι w).ne_zero i j
lemma analytic_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (A.directSection x p z) q) (x : ℂ) :=
  T.analyticAt_K (A.analytic_directSection p (by simp)) b q
lemma taylor_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (A.directSection x p z) q) = T.series b p.val q := by
  rw [T.taylorSeries_K _ (A.analytic_directSection p (by simp))]
  · rw [directSection_coe, direct_refl, monodromy_refl]; rfl
  · filter_upwards [(isOpen_U _).eventually_mem x.property] with z hz
    exact A.z_directSection p hz
end
structure Bound (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (n : ℕ) (C H : ℝ) : Prop where
  height (m : ℕ) : affineHeight (T.coeffs ρ a Z m) ≤ H + C * m * log n
  core {ι : k →+* ℂ} {x : U (L.poles ι)} (b)
    (p : A.Fiber ι x) (q : A.Fiber ι (ι a)) {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    ‖T.K b p.val q.val‖ ≤ exp (H + C * r)
lemma Bound.chart_small {ρ a Z n C H} {T : A.Transfer} (h : T.Bound ρ a Z n C H)
    {ι : k →+* ℂ} {S : Type} [Fintype S] {w : U (L.poles ι)} (hw : (w : ℂ) = ι a)
    (e : S ≃ A.Fiber ι w) {x : U (L.poles ι)} {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    (T.chart e x).Small (H + C * r) :=
  let q (s) : A.Fiber ι (ι a) := ⟨(e s).val, (e s).property.trans hw⟩
  ⟨fun s p => h.core true p (q s) hr hx, fun p s => h.core false p (q s) hr hx⟩
end Transfer
lemma HasTransfer.eventually_bound [NumberField k] {Q : Prop} (h : HasTransfer Q)
    (L : Line k) (ρ : k →+* qbar) (a : k) (ha : L.d.eval a ≠ 0)
    (Z : Finset qbar) (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {A B : Cover L}, A.SplitBy B → B.Regular → A.deg + B.deg + 2 ≤ n^d →
        ∃ (T : A.Transfer) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧ T.Bound ρ a Z n C H := by
  obtain ⟨c, _, h'⟩ := h L ρ a ha Z
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (d * c)]
    with C hc hd n hn A B hs hr hg
  obtain ⟨H,hH,hQ,T,ht⟩ := h' hs hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg' : (A.deg : ℝ) + B.deg + 2 ≤ (n : ℝ)^d := by exact_mod_cast hg
  refine ⟨T, H, hH, fun q => (hQ q).trans ?_, ⟨fun m => (ht.height m).trans ?_, ?_⟩⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn' hd)
    rw [pow_mul]; gcongr
  · apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hg')
      (by positivity)) ?_
    rw [Real.log_pow, ← mul_assoc, mul_comm _ (d:ℝ), ← mul_assoc]
    have := Real.log_nonneg hn'
    gcongr
    exact_mod_cast hd
  · intro ι x b p q r hr hx
    refine (ht.arch _ _ _ q hr ?_ ?_).trans ?_
    · rw [p.property]; exact hx.norm_le
    · intro z hz
      rw [p.property, ← dist_eq_norm, Real.exp_neg, ← one_div]
      exact hx.le_dist hz
    · gcongr
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.JetMatHeight ===
section
section
namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox Arith Emb
variable {K I J X : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma jetMat_height {n : ℕ} {f : Matrix I J (PowerSeries K)} {x : X → K}
    (hx : (Set.range x).Finite)
    (h : ∀ i j m, m < n → PowerSeries.coeff m (f i j) ∈ Set.range x) :
    SmallHeight (affineHeight x) (jetMat n f) := by
  refine ⟨_, Budget.logsAff hx, ?_⟩
  intro v _ i j
  simp only [jetMat_apply]
  split
  · obtain ⟨a, ha⟩ := h i.1 j.1 (i.2 - j.2 : ℕ) (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · rw [map_zero]
    positivity
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteScene ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc.Family
open Curves Matrix Cover
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)
def EdgeBound (F : Family A α V) (n : ℕ) (v : V) (C : ℝ) : Prop :=
  ∀ {x y : U (L.poles (F.ι v))} {r} (u : A.Fiber (F.ι v) x),
    1 ≤ r → Edge (exp r) x y →
      MatSmall (C * r) (holMat F.ω n (A.lift (direct x y) u)).val
lemma eventually_edgeBound (F : Family A α V) (n) (v) :
    ∀ᶠ C : ℕ in atTop, F.EdgeBound n v C := by
  obtain ⟨c,hc⟩ := A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)
namespace Route
variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}
def centers : Finset qbar := {R.ρ (A.z R.x), R.ρ (A.z R.y)}
lemma source_ne : L.d.eval (A.z R.x) ≠ 0 := (A.eval_isUnit R.x).ne_zero
variable (T : s.E.Transfer) {C H : ℝ}
abbrev Tame (C H : ℝ) :=
  T.Bound R.ρ (A.z R.x) R.centers m C H
def slot : Slot (Word α n) m where
  S := R.Spot s R.x
  write := Matrix.of fun i u => T.series true (R.tag s R.x u).val i.val
  read := Matrix.of fun u i => T.series false (R.tag s R.y u).val i.val
lemma slot_card : Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m) := by
  have hs := s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card] at hs
  exact hs
lemma slot_controlled (hc : (A.deg : ℝ) ≤ C) (ht : R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card := by rw [slot_card, Nat.cast_mul]; gcongr
  height_write l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _, fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩
variable (h : t.valid τ)
def terrain (h : t.valid τ) :
    Terrain (Word α n) (R.slot s T).S (L.poles (F.ι (R.low τ))) where
  F x := s.E.Fiber (F.ι (R.low τ)) x
  chart := T.chart (R.view s h R.x)
  act p := s.E.monodromy p
  tr p u := holMat F.ω n (A.lift p (pullFiber s.proj u))
lemma moderate (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C) :
    (R.terrain s T h).Moderate t.grade C H where
  refl := s.E.monodromy_refl
  trans p q := Equiv.ext (s.E.monodromy_trans p q)
  refl_tr x u := by
    simp only [terrain, lift_refl, holMat_cast, holMat_refl]
  trans_tr p q u := by
    change holMat F.ω n (A.lift _ (pullFiber s.proj u)) =
      holMat F.ω n (A.lift q (pullFiber s.proj (s.E.monodromy p u))) * holMat F.ω n (A.lift p _)
    erw [lift_trans, holMat_cast, holMat_trans, ← monodromy_pull]
  upper p u := by rw [R.grade]; exact F.holMat_tri _ _
  analytic_write x u i := T.analytic_K_direct true x u (R.view s h _ i).val
  analytic_read x u i := T.analytic_K_direct false x u (R.view s h _ i).val
  analytic x u := A.analytic_forward F.ω n x (pullFiber s.proj u) (by simp)
  chart_small hr hx := ht.chart_small rfl (R.view s h _) (zero_le_one.trans hr) hx
  tr_small u := he (pullFiber s.proj u)
omit [NeZero m] in
lemma transportGL_cast {v : V} {x y x' y' : A.Pt (F.ι v)}
    (p : πpath x y) (hx : x' = x) (hy : y' = y) (a) :
    (F.b v).transportGL (ZMod m) n (F.b v) a (p.cast hx hy) =
    (F.b v).transportGL (ZMod m) n (F.b v) a p := by
  subst x' y'; simp
def entrance (τ : GQ) (z : Sol (RingHom.id k) A) (e : Endpoint (Word α n))
    (u : Sheet (Word α n) m) :=
  F.label s (R.low τ) z (e.orient τ m * u)
variable (p : πpath (F.mark (R.low τ) R.x) (F.mark (R.low τ) R.y))
section
variable [Curves.Perfect] [CurveTopo]
lemma matches_projection
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _))
    (hq : q.map (A.projC _) = p) :
    (R.terrain s T h).Match (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p
      (F.transport n _ q) := by
  have hs : q.map (A.projC _) = p.cast rfl rfl := by simpa using hq
  have hl := A.lift_unique p (F.pin _ _) (F.pin _ _) q hs
  have hm := A.monodromy_eq p (F.pin _ _) (F.pin _ _) q hs
  constructor
  · intro u
    change holMat F.ω n (A.lift p (pullFiber s.proj (F.label s _ R.x _))) = _
    erw [pullFiber_label, hl, holMat_cast]
    exact (R.dR_transport h q).symm
  · intro u' u
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) ↔ _
    rw [← (s.label (F.b (R.low τ)) _).injective.eq_iff,
      FrameSheet.label_apply, FrameSheet.label_apply,
      ← monodromy_pull, FrameSheet.tag_monodromy_same, pullFiber_label, pullFiber_label,
      tag_label, tag_label, hl, Prod.mk.injEq, and_iff_right hm.symm]
    erw [transportGL_cast (F := F) (n := n) (m := m) q _ _ _]
    rw [Transition.step, transport, PathBasis.map_transportGL, mul_assoc, mul_assoc,
      eq_inv_mul_iff_mul_eq]
lemma matches_or :
     (∀ u' u, R.entrance s τ R.y t.dst u' ≠
        (R.terrain s T h).act p (R.entrance s τ R.x t.src u)) ∨
      ∃ g ∈ t.moves τ, (R.terrain s T h).Match
        (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p g := by
  by_cases he : A.monodromy p (F.pin _ R.x) = F.pin _ R.y
  · let q := (A.lift p (F.pin _ R.x)).cast rfl (congrArg Subtype.val he.symm)
    right
    refine ⟨_, R.moves h q, R.matches_projection s T h p q ?_⟩
    change q.map _ = _
    dsimp only [q]
    rw [Path.Homotopic.Quotient.map_cast, proj_lift, Path.Homotopic.Quotient.cast_cast]
    change p.cast rfl rfl = p
    simp
  · left
    intro u' u e
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) at e
    have := congrArg (pullFiber s.proj) e.symm
    rw [← monodromy_pull, pullFiber_label, pullFiber_label] at this
    exact he this
end
lemma taylor_local (z e u v) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries ((R.terrain s T h).localMat _ (R.entrance s τ z e u) w) v) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) v) := by
  change taylorSeries _
    (fun w => glEntries (A.forward F.ω n _ (pullFiber s.proj (F.label s _ z _)) w) v) = _
  rw [pullFiber_label]
  exact R.taylor_forward h z v
lemma taylor_write (i u) :
    taylorSeries (F.mark (R.low τ) R.x)
      ((R.terrain s T h).localWrite _ (R.entrance s τ R.x t.src u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).write i u) :=
  (T.taylor_K_direct true _ _ _).trans (T.map_series_of (emb τ) true _ _ _ _
    (R.tag_low s h (R.src h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
lemma taylor_read (u i) :
    taylorSeries (F.mark (R.low τ) R.y)
      ((R.terrain s T h).localRead _ (R.entrance s τ R.y t.dst u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).read u i) :=
  (T.taylor_K_direct false _ _ _).trans (T.map_series_of (emb τ) false _ _ _ _
    (R.tag_low s h (R.dst h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
def linePath (v) : πpath (F.mark v R.x) (F.mark v R.y) :=
  (R.γ v).map (A.projC _)
def scene [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C)
    {B δ : ℝ} (hg : Geometry (L.poles (F.ι (R.low τ))) B)
    {l : ℕ} {w : ℕ → qbar} {z : ℕ → U (L.poles (F.ι (R.low τ)))}
    (hw : ∀ i, emb τ (w i) = z i) (hc : Chain B δ l z)
    (hz : Traces (R.linePath (R.low τ)) l z) :
    (R.slot s T).Scene t (R.hol R.x) (R.hol R.y)⁻¹ τ B δ l w C H where
  A := _
  geom := hg
  T := R.terrain s T h
  moderate := R.moderate s T h ht he
  x := _
  y := _
  a := R.entrance s τ R.x t.src
  b := R.entrance s τ R.y t.dst
  z := z
  chain := hc
  base := hw
  path := _
  traces := hz
  target e := by
    have hg' : t.target = F.transport n (R.low τ) (R.γ _) := by rw [R.target, e, low_one]
    rw [hg']
    exact R.matches_projection s T h _ _ rfl
  moves p := R.matches_or s T h p
  write := R.taylor_write s T h
  read := R.taylor_read s T h
  hol := R.taylor_local s T h R.x t.src
  hol' u v := by
    simp only [glEntries_inv]
    exact R.taylor_local s T h R.y t.dst u _
end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Cut ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox
open scoped Kronecker
variable {m n : ℕ}
section Arithmetic
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
open Arith Emb
lemma translateMat_family_height (m n : ℕ) {X : Type*} (z : X → K)
    (hz : (Set.range z).Finite) :
    MatHeight ((1 + affineHeight z) * n) (fun x => translateMat m n (z x)) := by
  rw [add_mul, one_mul, mul_comm (affineHeight z)]
  refine ⟨_, (Budget.arch (Nat.cast_nonneg n)).add
    ((Budget.logsAff hz).const_mul (Nat.cast_nonneg n)), ?_⟩
  intro v x i j
  simp only [translateMat_apply]
  apply v.abv_mul_le
  · rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, ← Real.norm_eq_abs]
    exact (norm_natCast_choose_le ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  · refine (v.abv_pow_le (v.abv_le_exp_logsAff hz x) _).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans j.isLt.le)) (v.logsAff_nonneg hz))
lemma translateMat_height (m n : ℕ) (z : K) :
    SmallHeight ((1 + height z) * n) (translateMat m n z) :=
  translateMat_family_height m n (fun _ : Unit => z) (Set.finite_range _)
namespace Curves.Continuation
lemma tau_height (t : ℕ) (z : ℕ → K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, SmallHeight (c * m) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    exact ⟨0, le_rfl, fun m => by rw [tau_zero, zero_mul]; exact SmallHeight.one⟩
  | succ t ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i => z (i+1))
    have hz := height_nonneg (z 1 - z 0)
    refine ⟨c + (1 + height (z 1 - z 0)) * 2^(t+1) + 2^t, by positivity, fun m => ?_⟩
    rw [tau_succ]
    refine ((h m).mul (translateMat_height ..)).mono ?_
    rw [add_mul (c+_), Fintype.card_fin, len_eq, len_eq]
    push_cast
    apply add_le_add
    · rw [add_mul c, mul_assoc]
    · exact Real.log_le_self (by positivity)
end Curves.Continuation
end Arithmetic
namespace Curves.Continuation
variable {R S I J : Type*} [Fintype J] [DecidableEq J] {a r : ℝ}
lemma cut_map [CommSemiring R] [CommSemiring S]
    (d : R) (M : Matrix (I × Fin m) (J × Fin n) R) (f : R →+* S) :
    (cut d M).map f = cut (f d) (M.map f) := by
  rw [cut, cut, Matrix.map_mul, map_kronecker, translateMat_map,
    Matrix.map_one _ (map_zero _) (map_one _)]
lemma cut_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {M : Matrix (I × Fin m) (J × Fin n) R} (h : SmallHeight a M) (d : R) :
    SmallHeight (a + (1 + Arith.height d) * m + Real.log (Fintype.card (J × Fin n))) (cut d M) := by
  apply h.mul
  exact (SmallHeight.one.kronecker (translateMat_height ..)).mono (zero_add _).le
lemma cut_near [NormedField R]
    {M N : Matrix (I × Fin m) (J × Fin n) R} (h : Near r a M N)
    {d : R} {b : ℝ} (hb : 0 ≤ b) (hd : ‖d‖ ≤ Real.exp b) :
    Near r (a + (1+b)*m + Real.log (Fintype.card (J × Fin n))) (cut d M) (cut d N) := by
  apply h.mul_right
  exact (MatSmall.one.kronecker (translateMat_small _ _ hb hd)).mono (zero_add _).le
lemma cut_kronecker [CommSemiring R] (d : R)
    (M : Matrix I J R) (N : Matrix (Fin m) (Fin n) R) :
    cut d (M ⊗ₖ N) = M ⊗ₖ (N * translateMat n m d) := by
  rw [cut, ← mul_kronecker_mul, Matrix.mul_one]
lemma allowed_right {l : ℕ} {s : Set (Matrix I J ℂ)}
    {M : Matrix (I × Fin m) (J × Fin n) ℂ} (h : M ∈ allowed m n s)
    (A : Matrix (Fin n) (Fin l) ℂ) :
    M * ((1 : Matrix J J ℂ) ⊗ₖ A) ∈ allowed m l s := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨L, hL, N, rfl⟩ := h
    rw [← mul_kronecker_mul, Matrix.mul_one]
    exact Submodule.subset_span ⟨L, hL, _, rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h
lemma cut_allowed {s : Set (Matrix I J ℂ)}
    {M : Matrix (I × Fin m) (J × Fin n) ℂ} (h : M ∈ allowed m n s)
    (d : ℂ) : cut d M ∈ allowed m m s :=
  allowed_right h _
end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TateAlgebra ===
section
section
noncomputable section
open Filter
open scoped Topology
namespace PowerSeries
variable (K : Type*) [NormedField K] [IsUltrametricDist K]
def restrictedSubalgebra (r : ℝ) : Subalgebra K (PowerSeries K) where
  carrier := {f | IsRestricted r f}
  add_mem' := PowerSeries.isRestricted.add r
  mul_mem' := PowerSeries.isRestricted.mul r
  algebraMap_mem' := PowerSeries.isRestricted_C r
def Tate (r : ℝ) : Type _ := restrictedSubalgebra K r
deriving CommRing, Algebra K
namespace Tate
variable {K} {r : ℝ}
def forget : Tate K r →ₐ[K] PowerSeries K := (restrictedSubalgebra K r).val
instance : CoeOut (Tate K r) (PowerSeries K) := ⟨forget⟩
lemma forget_injective : Function.Injective (forget (K := K) (r := r)) :=
  Subtype.val_injective
lemma ext {f g : Tate K r}
    (h : ∀ i : ℕ, coeff i (forget f) = coeff i (forget g)) : f = g :=
  forget_injective (PowerSeries.ext h)
lemma restricted (f : Tate K r) : IsRestricted r (forget f) := f.2
@[simp]
lemma forget_algebraMap (a : K) : forget (algebraMap K (Tate K r) a) = C a := rfl
def var : Tate K r :=
  ⟨X, by
    rw [show (X : K⟦X⟧) = monomial 1 1 by ext; rw [coeff_monomial, coeff_X]]
    exact PowerSeries.isRestricted_monomial r 1 1⟩
@[simp] lemma forget_var : forget (var : Tate K r) = X := rfl
instance : Norm (Tate K r) where
  norm f := gaussNorm norm r (forget f)
lemma norm_eq (f : Tate K r) :
    ‖f‖ = ⨆ i : ℕ, ‖coeff i (forget f)‖ * r ^ i :=
  gaussNorm_eq norm r _
lemma hasGaussNorm (f : Tate K r) : HasGaussNorm norm r (forget f) :=
  ((PowerSeries.isRestricted_iff' r _).mp f.restricted).bddAbove_range
lemma coeff_le (f : Tate K r) (i : ℕ) :
    ‖coeff i (forget f)‖ * r ^ i ≤ ‖f‖ :=
  le_gaussNorm norm r _ f.hasGaussNorm i
lemma norm_le_iff {f : Tate K r} {a : ℝ} :
    ‖f‖ ≤ a ↔ ∀ i : ℕ, ‖coeff i (forget f)‖ * r ^ i ≤ a :=
  norm_eq f ▸ ciSup_le_iff f.hasGaussNorm
variable [hr : Fact (0 < r)]
lemma norm_add_le_max (f g : Tate K r) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  gaussNorm_add_le_max norm r (forget f) (forget g) hr.out.le norm_nonneg
    IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm
lemma normedSpaceCore : NormedSpace.Core K (Tate K r) where
  norm_nonneg f := gaussNorm_nonneg norm r (forget f) norm_nonneg
  norm_smul c f := by
    rw [norm_eq, norm_eq, Real.mul_iSup_of_nonneg (norm_nonneg _)]
    simp only [map_smul, norm_smul, mul_assoc]
  norm_triangle f g := by
    have h (f : Tate K r) : 0 ≤ ‖f‖ := gaussNorm_nonneg norm r (forget f) norm_nonneg
    exact (norm_add_le_max f g).trans <|
      max_le (le_add_of_nonneg_right (h g)) (le_add_of_nonneg_left (h f))
  norm_eq_zero_iff f :=
    (gaussNorm_eq_zero_iff norm r (forget f) norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) hr.out f.hasGaussNorm).trans (map_eq_zero_iff _ forget_injective)
instance : NormedAddCommGroup (Tate K r) := .ofCore normedSpaceCore
instance : IsUltrametricDist (Tate K r) :=
  .isUltrametricDist_of_isNonarchimedean_norm norm_add_le_max
instance : NormedCommRing (Tate K r) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le f g := by
    refine norm_le_iff.mpr fun i => ?_
    rw [map_mul, coeff_mul]
    obtain ⟨⟨a,b⟩,h,hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.HasAntidiagonal.antidiagonal i)
      (fun x => coeff x.1 (forget f) * coeff x.2 (forget g))
    obtain rfl : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp (h ⟨(i,0), by simp⟩)
    exact (mul_le_mul_of_nonneg_right hmax (pow_nonneg hr.out.le _)).trans <| by
      rw [pow_add, norm_mul, mul_mul_mul_comm]
      exact mul_le_mul (f.coeff_le _) (g.coeff_le _) (by have := hr.out; positivity) (norm_nonneg _)
instance : NormedAlgebra K (Tate K r) where
  norm_smul_le c f := (normedSpaceCore.norm_smul c f).le
@[simp] lemma norm_var : ‖(var : Tate K r)‖ = r := by
  refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
  · rw [forget_var, coeff_X]
    split
    · subst i; simp
    · simpa using hr.out.le
  · simpa [coeff_X] using (var : Tate K r).coeff_le 1
instance : NormOneClass (Tate K r) where
  norm_one := by
    refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
    · rw [map_one, coeff_one]
      split
      · subst i; simp
      · simp
    · simpa using (1 : Tate K r).coeff_le 0
lemma lipschitzWith_coeff (i : ℕ) :
    LipschitzWith ((r ^ i)⁻¹).toNNReal (fun f : Tate K r => coeff i (forget f)) := by
  have hr' : 0 < r ^ i := pow_pos hr.out _
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr'.le), ← div_eq_inv_mul,
    le_div_iff₀ hr', dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact coeff_le _ _
lemma continuous_coeff (i : ℕ) :
    Continuous (fun f : Tate K r => coeff i (forget f)) :=
  (lipschitzWith_coeff i).continuous
instance [CompleteSpace K] : CompleteSpace (Tate K r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose a ha using fun i => cauchySeq_tendsto_of_complete
    ((lipschitzWith_coeff i).uniformContinuous.comp_cauchySeq hu)
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ i, ‖coeff i (forget (u n)) - a i‖ * r ^ i ≤ ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun n hn i => le_of_tendsto
      (((ha i).const_sub _).norm.mul_const _) ?_⟩
    refine (eventually_ge_atTop N).mono fun m hm => ?_
    simpa using (norm_le_iff (f := u n - u m) (a := ε)).mp (by rw [← dist_eq_norm]; exact (hN n hn m hm).le) i
  have hf : IsRestricted r (mk a) := by
    rw [PowerSeries.isRestricted_iff']
    refine Metric.tendsto_atTop.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
    obtain ⟨I,hI⟩ := Metric.tendsto_atTop.mp
      ((PowerSeries.isRestricted_iff' r _).mp (restricted (u N))) (ε / 3) (by positivity)
    refine ⟨I, fun i hi => ?_⟩
    have hb := (le_abs_self _).trans_lt (by simpa only [dist_zero_right, Real.norm_eq_abs] using hI i hi)
    rw [coeff_mk, dist_zero_right, Real.norm_of_nonneg (by have := hr.out; positivity)]
    have h₁ := mul_le_mul_of_nonneg_right
      (norm_sub_le (coeff i (forget (u N))) (coeff i (forget (u N)) - a i))
      (pow_nonneg hr.out.le i)
    rw [sub_sub_cancel, add_mul] at h₁
    linarith [hN N le_rfl i]
  refine ⟨⟨_,hf⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h _ (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  erw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  erw [map_sub]
  change ‖coeff i (forget (u n)) - coeff i (mk a)‖ * r ^ i ≤ ε / 2
  rw [coeff_mk]
  exact hN n hn i
lemma hasSum_power (f : Tate K r) :
    HasSum (fun i => coeff i (forget f) • var ^ i) f := by
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
    ((PowerSeries.isRestricted_iff' r _).mp f.restricted) _ (half_pos he)
  refine ⟨Finset.range N, fun s hs => ?_⟩
  rw [dist_eq_norm']
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  simp [coeff_X_pow]
  split
  next => simp [(half_pos he).le]
  next hi =>
    rw [sub_zero]
    have h := hN i (not_lt.mp fun h => hi (hs (Finset.mem_range.mpr h)))
    exact (le_abs_self _).trans (by simpa only [dist_zero_right, Real.norm_eq_abs] using h.le)
lemma induction {p : Tate K r → Prop}
    (closed : IsClosed {f | p f})
    (power : ∀ (a : K) (n : ℕ), p (a • var ^ n))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : Tate K r) : p f := by
  refine closed.mem_of_tendsto f.hasSum_power (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ add (by simpa using power 0 0) (fun i _ => power _ i)
section evaluation
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A] {x : A} (hx : ‖x‖ ≤ r)
include hx
omit hr in
lemma summable (f : Tate K r) : Summable fun i => coeff i (forget f) • x ^ i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun i => ?_) ((PowerSeries.isRestricted_iff' r _).mp f.restricted)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
def evalLin : Tate K r →ₗ[K] A where
  toFun f := ∑' i, coeff i (forget f) • x ^ i
  map_add' f g := by
    simp only [map_add, add_smul]
    exact (summable hx f).tsum_add (summable hx g)
  map_smul' c f := by
    simp only [map_smul, smul_assoc, RingHom.id_apply]
    exact ((summable hx f).hasSum.const_smul c).tsum_eq
lemma evalLin_le (f : Tate K r) : ‖evalLin hx f‖ ≤ ‖f‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => le_trans ?_ (f.coeff_le i)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
lemma evalLin_continuous : Continuous (evalLin hx : Tate K r → A) := by
  refine ((evalLin hx).mkContinuous 1 ?_).continuous
  simpa using evalLin_le hx (K := K)
lemma evalLin_pow (i : ℕ) : evalLin (K := K) hx (var ^ i) = x ^ i := by
  simp [evalLin, coeff_X_pow]
def eval : Tate K r →ₐ[K] A :=
  .ofLinearMap (evalLin hx)
    (by simpa using evalLin_pow (K := K) hx 0)
    (by
      intro f g
      have := evalLin_continuous (K := K) hx
      induction f using induction with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | power a i =>
        induction g using induction with
        | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | power b j =>
          rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul,
            smul_mul_smul_comm, evalLin_pow, evalLin_pow, evalLin_pow, pow_add])
@[simp]
lemma eval_var : eval (K := K) hx var = x := by
  simpa [eval] using evalLin_pow (K := K) hx 1
lemma norm_eval_le (f : Tate K r) : ‖eval hx f‖ ≤ ‖f‖ := evalLin_le hx f
lemma continuous_eval : Continuous (eval (K := K) hx) := evalLin_continuous hx
lemma hasSum_eval (f : Tate K r) :
    HasSum (fun i => coeff i (forget f) • x ^ i) (eval hx f) :=
  (summable hx f).hasSum
end evaluation
lemma hom_ext {A : Type*} [NormedRing A] [NormedAlgebra K A]
    (f g : Tate K r →ₐ[K] A) (hf : Continuous f) (hg : Continuous g)
    (h : f var = g var) :
    f = g := by
  refine AlgHom.ext fun p => ?_
  induction p using induction with
  | closed => exact isClosed_eq hf hg
  | power _ _ => simp [h]
  | add _ _ i j => rw [map_add, map_add, i, j]
section translate
variable [CompleteSpace K]
def translate {a : K} (ha : ‖a‖ ≤ r) : Tate K r →ₐ[K] Tate K r :=
  eval (x := var + algebraMap K _ a) ((norm_add_le_max ..).trans (by simp [ha]))
@[simp] lemma translate_var {a : K} (ha : ‖a‖ ≤ r) :
    translate ha var = var + algebraMap K _ a := eval_var _
lemma norm_translate_le {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    ‖translate ha f‖ ≤ ‖f‖ := norm_eval_le _ _
lemma continuous_translate {a : K} (ha : ‖a‖ ≤ r) : Continuous (translate ha) :=
  continuous_eval _
@[simp]
lemma translate_zero (f : Tate K r) :
    translate (a := 0) (by simpa using hr.out.le) f = f := by
  have h0 : ‖(0:K)‖ ≤ r := by simpa using hr.out.le
  exact DFunLike.congr_fun (hom_ext (translate h0) (AlgHom.id K _) (continuous_translate h0)
    continuous_id (by simp)) f
lemma translate_translate {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (f : Tate K r) :
    translate hb (translate ha f) = translate (a := a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f := by
  have hab : ‖a+b‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((translate hb).comp (translate ha)) (translate hab)
    ((continuous_translate hb).comp (continuous_translate ha)) (continuous_translate hab) ?_) f
  simp [add_comm, add_left_comm]
lemma eval_translate {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (f : Tate K r) :
    eval hb (translate ha f) = eval (x := a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f := by
  have hab : ‖a+b‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((eval hb).comp (translate ha)) (eval hab)
    ((continuous_eval hb).comp (continuous_translate ha)) (continuous_eval hab) ?_) f
  simp [add_comm]
@[simp]
lemma eval_zero_arg (f : Tate K r) :
    eval (x := (0:K)) (by simpa using hr.out.le) f = constantCoeff (forget f) := by
  rw [← (hasSum_eval _ _).tsum_eq, tsum_eq_single 0]
  · simp
  intro b hb
  simp [hb]
@[simp]
lemma constantCoeff_translate {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    constantCoeff (forget (translate ha f)) = eval ha f := by
  rw [← eval_zero_arg, eval_translate]
  simp
end translate
section restrict
variable {s : ℝ} [hs : Fact (0 < s)]
def restrict (h : s ≤ r) : Tate K r →ₐ[K] Tate K s where
  toFun f := ⟨forget f, (PowerSeries.isRestricted_iff' s _).mpr
    (squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.out.le _))
      (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _))
      ((PowerSeries.isRestricted_iff' r _).mp f.restricted))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
omit hr in
@[simp]
lemma forget_restrict (h : s ≤ r) (f : Tate K r) : forget (restrict h f) = forget f := rfl
omit hr in
lemma norm_restrict_le (h : s ≤ r) (f : Tate K r) : ‖restrict h f‖ ≤ ‖f‖ := by
  rw [norm_le_iff]
  intro i
  rw [forget_restrict]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _)).trans
    (coeff_le f i)
lemma continuous_restrict (h : s ≤ r) : Continuous (restrict h : Tate K r → _) := by
  refine ((restrict h (K := K)).toLinearMap.mkContinuous 1 ?_).continuous
  intro f
  simpa using norm_restrict_le h f
lemma eval_restrict [CompleteSpace K] (h : s ≤ r) {a : K} (ha : ‖a‖ ≤ s)
    (f : Tate K r) : eval ha (restrict h f) = eval (ha.trans h) f :=
  (hasSum_eval ha (restrict h f)).unique (hasSum_eval (ha.trans h) f)
end restrict
lemma coeff_derivative_le (f : Tate K r) (i : ℕ) :
    ‖coeff i ((PowerSeries.derivative (R := K)) (forget f))‖ * r ^ i ≤
      r⁻¹ * (‖coeff (i+1) (forget f)‖ * r ^ (i+1)) := by
  rw [coeff_derivative, ← Nat.cast_add_one, norm_mul, ← div_eq_inv_mul,
    pow_succ, ← mul_assoc _ _ r, mul_div_cancel_right₀ _ hr.out.ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    (pow_nonneg hr.out.le _)
def derivation : Derivation K (Tate K r) (Tate K r) where
  toFun f := ⟨PowerSeries.derivative K (forget f), by
    apply (PowerSeries.isRestricted_iff' r _).mpr
    refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.out.le _))
      f.coeff_derivative_le ?_
    simpa using (((PowerSeries.isRestricted_iff' r _).mp f.restricted).comp
      (tendsto_add_atTop_nat 1)).const_mul r⁻¹⟩
  map_add' f g := forget_injective (map_add (PowerSeries.derivative (R := K)) (forget f) (forget g))
  map_smul' c f := forget_injective (map_smul (PowerSeries.derivative (R := K)).toLinearMap c (forget f))
  map_one_eq_zero' := forget_injective ((PowerSeries.derivative (R := K)).map_one_eq_zero)
  leibniz' f g := forget_injective ((PowerSeries.derivative (R := K)).leibniz (forget f) (forget g))
@[simp] lemma forget_derivation (f : Tate K r) :
    forget (derivation f) = PowerSeries.derivative K (forget f) := rfl
lemma continuous_derivation : Continuous (derivation : Tate K r → _) := by
  refine ((derivation (K := K) (r := r)).toLinearMap.mkContinuous r⁻¹ ?_).continuous
  intro f
  exact norm_le_iff.mpr fun i => (f.coeff_derivative_le i).trans
    (mul_le_mul_of_nonneg_left (f.coeff_le _) (inv_nonneg.mpr hr.out.le))
@[simp] lemma derivation_var : derivation (var : Tate K r) = 1 :=
  forget_injective derivative_X
lemma derivation_translate [CompleteSpace K] {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    derivation (translate ha f) = translate ha (derivation f) := by
  induction f using induction with
  | closed =>
    exact isClosed_eq (continuous_derivation.comp (continuous_translate ha))
      ((continuous_translate ha).comp continuous_derivation)
  | add _ _ i j => rw [map_add, map_add, map_add, map_add, i, j]
  | power _ _ =>
    simp [Derivation.map_smul, Derivation.leibniz_pow]
end Tate
end PowerSeries
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TateJet ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open PowerSeries MatrixApprox
open Real (exp)
open scoped Kronecker
namespace TateJet
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {r : ℝ} [hr : Fact (0 < r)]
omit hr in
lemma coeff_le {a s : ℝ} (hs : exp (-s) ≤ r)
    {f : Tate K r} (h : ‖f‖ ≤ exp a) (k : ℕ) :
    ‖coeff k (Tate.forget f)‖ ≤ exp (a + k*s) := by
  rw [← sub_neg_eq_add, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), ← mul_neg,
    Real.exp_nat_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_nonneg _) hs k) (norm_nonneg _)) ((f.coeff_le k).trans h)
variable [CompleteSpace K]
variable {x : K}
lemma translateMat_eq (hx : ‖x‖ ≤ r) {m n : ℕ} (i : Fin m) (j : Fin n) :
    translateMat m n x i j = coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j.val))) := by
  rw [translateMat, Matrix.of_apply, ← Polynomial.coeff_coe]
  simp [Polynomial.taylor_pow]
lemma coeff_translate_var_pow (hx : ‖x‖ ≤ r) (i j : ℕ) :
    coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j))) =
      (j.choose i : K) * x ^ (j - i) :=
  (translateMat_eq hx (Fin.last i) (Fin.last j)).symm.trans (translateMat_apply ..)
lemma hasSum_translate (hx : ‖x‖ ≤ r) (f : Tate K r) (i : ℕ) :
    HasSum (fun j : ℕ => (j.choose i : K) * x ^ (j-i) * coeff j (Tate.forget f))
      (coeff i (Tate.forget (Tate.translate hx f))) := by
  have h := f.hasSum_power.map (Tate.translate hx) (Tate.continuous_translate hx)
  refine (h.map ((coeff i).comp Tate.forget.toLinearMap)
    (Tate.continuous_coeff i)).congr_fun (fun j => ?_)
  simp only [Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul]
  rw [coeff_translate_var_pow, smul_eq_mul, mul_comm]
variable {s t a : ℝ}
lemma error (hr' : exp (-s) ≤ r) (ht : 0 ≤ t) (hst : s ≤ t)
    (hx : ‖x‖ ≤ r) (hxt : ‖x‖ ≤ exp (-t))
    {f : Tate K r} (hf : ‖f‖ ≤ exp a)
    {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    ‖(∑ j : Fin n, translateMat m n x i j * coeff j (Tate.forget f)) -
      coeff i (Tate.forget (Tate.translate hx f))‖ ≤ exp (a + s*n - t*(n-m)) := by
  simp only [translateMat_apply]
  rw [norm_sub_rev, Fin.sum_univ_eq_sum_range (fun j => (j.choose i.val : K) *
    x^(j-i.val) * coeff j (Tate.forget f))]
  rw [← ((hasSum_nat_add_iff' n).mpr (hasSum_translate hx f i)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun j => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  apply le_trans (mul_le_mul
    ((mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hxt _)) (coeff_le hr' hf _)
        (norm_nonneg _) (by positivity))
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_add]
  have : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
  nlinarith
variable {α β : Type*} {F : Matrix α β (Tate K r)}
omit hr [CompleteSpace K] in
lemma small (hr' : exp (-s) ≤ r) (hs : 0 ≤ s) (hF : MatSmall a F) (m : ℕ) :
    MatSmall (a + m*s) (jetMat m (F.map Tate.forget)) := by
  intro i j
  rw [jetMat_apply]
  split
  · refine (coeff_le hr' (hF _ _) _).trans ?_
    apply Real.exp_le_exp.mpr
    gcongr
    omega
  · rw [norm_zero]
    exact Real.exp_nonneg _
lemma move [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hr' : exp (-s) ≤ r) (hr₁ : r ≤ 1) (hst : s ≤ t)
    (hx : ‖x‖ ≤ r) (hxt : ‖x‖ ≤ exp (-t)) (hF : MatSmall a F)
    {m n : ℕ} (hmn : m ≤ n) :
    MatSmall (a + s*n - t*(n-m))
      (((1 : Matrix α α K) ⊗ₖ translateMat m n x) * jetMat n (F.map Tate.forget) -
        jetMat m ((F.map (Tate.translate hx)).map Tate.forget) *
          ((1 : Matrix β β K) ⊗ₖ translateMat m n x)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, jetMat_apply']
  have ht : 0 ≤ t := by
    simpa using (Real.exp_le_exp.mpr (neg_le_neg hst)).trans (hr'.trans hr₁)
  have hf : ‖F u v * Tate.var ^ j.val‖ ≤ exp a := (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le ..).trans
      (by rw [Tate.norm_var]; exact pow_le_one₀ hr.out.le hr₁))).trans (hF u v))
  have h := error hr' ht hst hx hxt hf hmn i
  rw [map_mul (Tate.translate hx), map_mul, map_mul, coeff_mul_jet m] at h
  simpa only [translateMat_eq hx, map_pow, Tate.forget_var] using h
end TateJet
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Transport.LoopDress ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker
variable {α β γ Y : Type*} {m n k : ℕ} {R R' : Type*}
abbrev Wire (α Y : Type*) (m : ℕ) := (α × Y) × Fin m
def swap : Wire α Y m ≃ (α × Fin m) × Y where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
section
variable [CommRing R]
def acts (α : Type*) [DecidableEq α] (m : ℕ) (C : Matrix Y Y R) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  (1 ⊗ₖ C) ⊗ₖ 1
section
variable [DecidableEq α]
lemma acts_swap (C : Matrix Y Y R) :
    acts α m C = ((1 : Matrix (α × Fin m) (α × Fin m) R) ⊗ₖ C).submatrix swap swap := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [acts, swap, h, g]
lemma acts_mul [Fintype α] [Fintype Y] (C D : Matrix Y Y R) :
    acts α m (C * D) = acts α m C * acts α m D := by
  unfold acts
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp
lemma acts_one [DecidableEq Y] :
    acts α m (1 : Matrix Y Y R) = 1 := by
  simp [acts]
lemma map_acts [CommRing R'] (φ : R →+* R') (C : Matrix Y Y R) :
    (acts α m C).map φ = acts α m (C.map φ) := by
  simp [acts, map_kronecker]
end
open scoped PowerSeries
def widen (Y : Type*) [DecidableEq Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y m) (Wire α Y n) R :=
  (S ⊗ₖ (1 : Matrix Y Y R)).submatrix swap swap
section
variable [DecidableEq Y]
lemma widen_sub (S S' : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S-S') = widen Y S - widen Y S' := by
  unfold widen
  rw [sub_kronecker]
  rfl
lemma widen_mul [Fintype β] [Fintype Y]
    (S : Matrix (γ × Fin k) (β × Fin m) R) (T : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S * T) = widen Y S * widen Y T := by
  unfold widen
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
lemma widen_kron (P : Matrix β α R) (T : Matrix (Fin m) (Fin n) R) :
    widen Y (P ⊗ₖ T) = (P ⊗ₖ (1 : Matrix Y Y R)) ⊗ₖ T := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  exact mul_right_comm ..
lemma widen_jet (A : Matrix β α R⟦X⟧) :
    widen Y (jetMat m A) = jetMat m (A ⊗ₖ (1 : Matrix Y Y R⟦X⟧)) := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i' = j' <;>
    simp [widen, swap, jetMat_apply', h]
lemma map_widen [CommRing R'] (φ : R →+* R')
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    (widen Y S).map φ = widen Y (S.map φ) := by
  simp [widen, ← Matrix.submatrix_map, map_kronecker]
lemma acts_widen [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] [Fintype Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) (C : Matrix Y Y R) :
    acts β m C * widen Y S = widen Y S * acts α n C := by
  rw [acts_swap, acts_swap, widen, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp
end
def band (α : Type*) [DecidableEq α] (m : ℕ) (H : Matrix Y Y R⟦X⟧) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  jetMat m ((1 : Matrix α α _) ⊗ₖ H)
section
variable [DecidableEq α]
lemma map_band [CommRing R'] (φ : R →+* R') (H : Matrix Y Y R⟦X⟧) :
    (band α m H).map φ = band α m (H.map (PowerSeries.map φ)) := by
  simp [band, ← jetMat_map, map_kronecker]
lemma band_const (C : Matrix Y Y R) :
    band α m (C.map PowerSeries.C) = acts α m C := by
  rw [acts, ← jetMat_C]
  simp [band, map_kronecker]
lemma band_mul [Fintype α] [Fintype Y] (H K : Matrix Y Y R⟦X⟧) :
    band α m (H * K) = band α m H * band α m K := by
  simp [band, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
end
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq Y]
omit [Fintype α] in
lemma band_mul_jet [DecidableEq β]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (jetMat m J) = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
omit [Fintype β] in
lemma jet_mul_band [DecidableEq α]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    widen Y (jetMat m J) * band α m H = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
lemma band_mul_sheet [DecidableEq α] [DecidableEq β]
    (P : Matrix β α R) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) =
    widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * band α m H := by
  rw [← jetMat_C, band_mul_jet, jet_mul_band]
variable [DecidableEq α] [DecidableEq β]
def enrich (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :=
  band β m K * widen Y S * band α n H
lemma map_enrich [CommRing R'] (φ : R →+* R')
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    (enrich H K S).map φ =
      enrich (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ) := by
  simp [enrich, Matrix.map_mul, map_band, map_widen]
omit [DecidableEq Y] in
lemma acts_band {C : Matrix Y Y R} {H : Matrix Y Y R⟦X⟧}
    (h : Commute (C.map PowerSeries.C) H) :
    acts α m C * band α m H = band α m H * acts α m C := by
  rw [← band_const, ← band_mul, h.eq, band_mul]
lemma acts_enrich {H K : Matrix Y Y R⟦X⟧} {C : Matrix Y Y R}
    (h : Commute (C.map PowerSeries.C) H)
    (g : Commute (C.map PowerSeries.C) K)
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    acts β m C * enrich H K S = enrich H K S * acts α n C := by
  rw [enrich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, acts_band g,
    Matrix.mul_assoc (band β m K), acts_widen,
    ← Matrix.mul_assoc (band β m K), Matrix.mul_assoc, acts_band h, ← Matrix.mul_assoc]
end
section crop
def crop (h : k ≤ m) (A : Matrix (β × Fin m) (α × Fin m) R) :
    Matrix (β × Fin k) (α × Fin k) R :=
  A.submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h))
lemma crop_kron [CommRing R] (h : k ≤ m)
    (P : Matrix β α R) (T : Matrix (Fin m) (Fin m) R) :
    crop h (P ⊗ₖ T) = P ⊗ₖ (T.submatrix (Fin.castLE h) (Fin.castLE h)) :=
  rfl
lemma crop_wire [CommRing R] (h : k ≤ m) (P : Matrix β α R) :
    crop h (P ⊗ₖ 1) = P ⊗ₖ 1 := by
  rw [crop_kron, Matrix.submatrix_one _ (Fin.castLE_injective h)]
lemma through_crop [CommRing R] [Fintype α] [Fintype β]
    (h : k ≤ m) {A : Matrix (β × Fin m) (α × Fin m) R}
    {P : Matrix β β R} {Q : Matrix α α R}
    (hc : (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * A = A * (Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) R))) :
    (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) * crop h A = crop h A * (Q ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  simpa [crop, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
    using congrFun (congrFun hc (u, Fin.castLE h i)) (v, Fin.castLE h j)
end crop
section
open scoped PowerSeries
variable [CommRing R]
variable [Fintype α] [Fintype β] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq Y]
def run (h : k ≤ m) (d : R)
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y k) (Wire α Y k) R :=
  crop h (cut d (enrich H K S))
lemma map_run [CommRing R'] (φ : R →+* R') (h : k ≤ m) (d : R)
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    (run h d H K S).map φ =
      run h (φ d) (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ) := by
  simp [run, crop, ← Matrix.submatrix_map, cut_map, map_enrich]
lemma acts_run (h : k ≤ m) (d : R)
    {H K : Matrix Y Y R⟦X⟧} {C : Matrix Y Y R}
    (h₁ : Commute (C.map PowerSeries.C) H)
    (h₂ : Commute (C.map PowerSeries.C) K)
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    acts β k C * run h d H K S = run h d H K S * acts α k C := by
  apply through_crop
  rw [← acts]
  rw [cut, ← Matrix.mul_assoc, acts_enrich h₁ h₂, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [acts, ← Matrix.mul_kronecker_mul]
end
section
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq Y]
variable {A : Finset ℂ} (s : System A γ) (t : System A Y)
def tensorSystem : System A (γ × Y) where
  T p := s.T p ⊗ₖ t.T p
  refl x := by simp [s.refl, t.refl]
  trans p q := by rw [s.trans, t.trans, Matrix.mul_kronecker_mul]
  analytic x i j := (s.analytic x _ _).mul (t.analytic x _ _)
  analytic_rev x i j := (s.analytic_rev x _ _).mul (t.analytic_rev x _ _)
lemma H_tensorSystem (x) :
    (tensorSystem s t).H x = s.H x ⊗ₖ t.H x := by
  ext i j : 1
  exact taylorSeries_fun_mul (s.analytic x i.1 j.1) (t.analytic x i.2 j.2)
lemma I_tensorSystem (x) :
    (tensorSystem s t).I x = s.I x ⊗ₖ t.I x := by
  ext i j : 1
  exact taylorSeries_fun_mul (s.analytic_rev x i.1 j.1) (t.analytic_rev x i.2 j.2)
lemma enrich_full (m r : ℕ) (z : ℕ → U A) :
    enrich (t.H (z 0)) (t.I (z r)) (s.full m r z) = (tensorSystem s t).full m r z := by
  rw [enrich, System.full, System.full, H_tensorSystem, I_tensorSystem, widen_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (widen Y (jetMat _ _)), jet_mul_band]
  rw [widen_mul, ← Matrix.mul_assoc, band_mul_jet, widen_kron, Matrix.one_kronecker_one]
lemma enrich_fullG (m r : ℕ) (z : ℕ → U A)
    (a : Matrix γ α ℂ) (b : Matrix β γ ℂ) :
    enrich (t.H (z 0)) (t.I (z r)) (s.fullG m r z a b) =
      (tensorSystem s t).fullG m r z (a ⊗ₖ 1) (b ⊗ₖ 1) := by
  rw [System.fullG, System.fullG, ← enrich_full]
  unfold enrich
  rw [widen_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (widen Y (a ⊗ₖ 1)), ← band_mul_sheet,
    widen_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, band_mul_sheet, widen_kron, widen_kron]
  simp only [Matrix.mul_assoc]
end
lemma lowRank_enrich
    [Field R] [Fintype α] [Fintype β] [Fintype Y]
    [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (H K : Matrix Y Y (PowerSeries R))
    {S S' : Matrix (β × Fin m) (α × Fin n) R}
    {w : ℝ} (h : LowRank w (S - S')) :
    LowRank (w * Fintype.card Y) (enrich H K S - enrich H K S') := by
  rw [enrich, enrich, ← Matrix.sub_mul, ← Matrix.mul_sub, ← widen_sub]
  apply LowRank.mul_right
  apply LowRank.mul_left
  exact (h.kronecker (LowRank.width (1 : Matrix Y Y R))).submatrix _ _
section span
lemma kron_mem {D : Set (Matrix β α ℂ)} {P : Matrix β α ℂ}
    (h : P ∈ D) (B : Matrix (Fin m) (Fin n) ℂ) :
    P ⊗ₖ B ∈ allowed m n D :=
  Submodule.subset_span ⟨P,h,B,rfl⟩
lemma allowed_mono {D D' : Set (Matrix β α ℂ)} (h : D ⊆ D') :
    allowed m n D ≤ allowed m n D' :=
  Submodule.span_mono (by rintro _ ⟨_,h₁,_,rfl⟩; exact ⟨_,h h₁,_,rfl⟩)
lemma allowed_mul [Fintype β]
    {D : Set (Matrix β α ℂ)} {D' : Set (Matrix γ β ℂ)} {D'' : Set (Matrix γ α ℂ)}
    (h : ∀ P ∈ D', ∀ Q ∈ D, P * Q ∈ D'')
    {A : Matrix (γ × Fin k) (β × Fin m) ℂ} {B : Matrix (β × Fin m) (α × Fin n) ℂ}
    (hA : A ∈ allowed k m D') (hB : B ∈ allowed m n D) :
    A * B ∈ allowed k n D'' := by
  induction hA using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih jh => rw [Matrix.add_mul]; exact add_mem ih jh
  | smul _ _ _ ih => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ih
  | mem _ hp =>
    induction hB using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih jh => rw [Matrix.mul_add]; exact add_mem ih jh
    | smul _ _ _ ih => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ih
    | mem _ hq =>
      obtain ⟨_,hp,_,rfl⟩ := hp
      obtain ⟨_,hq,_,rfl⟩ := hq
      rw [← Matrix.mul_kronecker_mul]
      exact kron_mem (h _ hp _ hq) _
lemma crop_allowed {D : Set (Matrix β α ℂ)} {A : Matrix (β × Fin m) (α × Fin m) ℂ}
    (hA : A ∈ allowed m m D) (h : k ≤ m) : crop h A ∈ allowed k k D := by
  induction hA using Submodule.span_induction with
  | zero => exact (allowed k k D).zero_mem
  | add _ _ _ _ ih jh => exact (allowed k k D).add_mem ih jh
  | smul c _ _ ih => exact (allowed k k D).smul_mem c ih
  | mem _ hp =>
    obtain ⟨_,hp,_,rfl⟩ := hp
    rw [crop_kron]
    exact kron_mem hp _
end span
section
lemma low_model [Fintype α] [DecidableEq α] (hk : k ≤ m)
    {F G : Matrix (β × Fin m) (α × Fin n) ℂ}
    {a e w w' j : ℝ} {D : Set (Matrix β α ℂ)} {P : Matrix β α ℂ} {d : ℂ}
    (h : HasModel a e w j D d P F) (hG : LowRank w' (G-F))
    {b : ℝ} (hb : 0 ≤ b) (hd : ‖d‖ ≤ Real.exp b) :
    ∃ M ∈ allowed k k D, MatSmall j (M - P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
      Near (w+w') (e + (1+b)*m + Real.log (Fintype.card (α × Fin n))) (crop hk (cut d G)) M := by
  obtain ⟨_,_,M,hM,_,hJ,hF⟩ := h
  refine ⟨_, crop_allowed (cut_allowed hM d) hk, ?_, ?_⟩
  · rw [← crop_wire hk]; exact hJ.submatrix _ _
  have hN := (hF.symm.trans_lowRank (by simpa using hG.neg)).symm
  exact (cut_near hN hb hd).submatrix _ _
end
section padic
open PowerSeries
open Real (exp)
variable [NormedField R] [IsUltrametricDist R]
lemma disk_translateMat {d : R} (hd : ‖d‖ ≤ 1) : MatSmall 0 (translateMat m n d) := by
  intro i j
  rw [translateMat_apply, Real.exp_zero, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans (pow_le_one₀ (norm_nonneg _) hd)
variable {r : ℝ} [Fact (0 < r)]
private lemma small_copies (α : Type*) [DecidableEq α]
    {a : ℝ} {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) :
    MatSmall a ((1 : Matrix α α _) ⊗ₖ H) := by
  intro i j
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split
  · rw [one_mul]; exact h _ _
  rw [zero_mul, norm_zero]; exact Real.exp_nonneg _
private lemma small_band (α : Type*) [DecidableEq α]
    {a t : ℝ} (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r)
    {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) (m : ℕ) :
    MatSmall (a + m * (t/10)) (band α m (H.map Tate.forget)) := by
  simpa [band, map_kronecker] using TateJet.small hr (by positivity) (small_copies α h) m
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
variable {a t : ℝ} {P : Matrix β α R} {d : R}
variable [CompleteSpace R]
private lemma shift_sheet
    (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r) (hr₁ : r ≤ 1)
    (hd : ‖d‖ ≤ r) (hdt : ‖d‖ ≤ Real.exp (-t)) (hP : MatSmall 0 P)
    {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) (hn : n = 2*m) :
    Near 0 (a + (t/10)*n - t*(n-m))
      (widen Y (P ⊗ₖ translateMat m n d) * band α n (H.map Tate.forget))
      (band β m ((H.map (Tate.translate hd)).map Tate.forget) *
       widen Y (P ⊗ₖ translateMat m n d)) := by
  have hw : widen Y (P ⊗ₖ translateMat m n d) =
      widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) *
      ((1 : Matrix (α × Y) (α × Y) R) ⊗ₖ translateMat m n d) := by
    simp [widen_kron, ← Matrix.mul_kronecker_mul]
  rw [hw, Matrix.mul_assoc, ← Matrix.mul_assoc (band β m _), band_mul_sheet,
    Matrix.mul_assoc, ← zero_add (a + _ - _)]
  refine Near.mul_left_ultra ?_ ?_
  · simpa [band, map_kronecker] using
      (TateJet.move hr hr₁ (by linarith) hd hdt (small_copies α h) (show m ≤ n by omega)).near
  · rw [widen_kron]
    exact ((hP.kronecker MatSmall.one).kronecker MatSmall.one).mono (by simp)
omit [Fact (0 < r)] [DecidableEq Y] [CompleteSpace R] in
private lemma compose_frame
    (K H : Matrix Y Y (Tate R r)) (D : Matrix Y Y R)
    (h : K * H = D.map (algebraMap R _)) :
    band β m (K.map Tate.forget) * band β m (H.map Tate.forget) =
      acts β m D := by
  rw [← band_mul, ← Matrix.map_mul, h, ← band_const]
  congr 1
omit [IsUltrametricDist R] [CompleteSpace R] in
private lemma exact_cut (P : Matrix β α R) (D : Matrix Y Y R) (d : R) (hmn : m ≤ n) :
    cut (-d) (acts β m D * widen Y (P ⊗ₖ translateMat m n d)) =
      (P ⊗ₖ D) ⊗ₖ 1 := by
  simp [cut, acts, widen_kron, ← Matrix.mul_kronecker_mul, translateMat_mul hmn]
lemma disk_run
    (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r) (hr₁ : r ≤ 1)
    (hd : ‖d‖ ≤ r) (hdt : ‖d‖ ≤ Real.exp (-t))
    (hn : n = 2*m) (hk : k ≤ m)
    (hP : MatSmall 0 P)
    {H K : Matrix Y Y (Tate R r)} (hH : MatSmall a H) (hK : MatSmall a K)
    {D : Matrix Y Y R} (hD : K * H.map (Tate.translate hd) = D.map (algebraMap R _))
    {w : ℝ} {S : Matrix (β × Fin m) (α × Fin n) R}
    (hS : Near w (-t*m) S (P ⊗ₖ translateMat m n d)) :
    Near (w * Fintype.card Y) (2*a - t/2*m)
      (run hk (-d) (H.map Tate.forget) (K.map Tate.forget) S)
      ((P ⊗ₖ D) ⊗ₖ 1) := by
  have hw : Near (w * Fintype.card Y) (-t*m)
      (widen Y S) (widen Y (P ⊗ₖ translateMat m n d)) := by
    rw [← add_zero (-t * _)]
    exact (hS.kronecker_right MatSmall.one).submatrix _ _
  have hw := hw.mul_right_ultra (small_band α ht hr hH n)
  have hm := shift_sheet ht hr hr₁ hd hdt hP hH hn
  rw [show a + t/10*n - t*(n-m) = -t*m + (a+n*(t/10))
      by rw [hn, Nat.cast_mul, Nat.cast_ofNat]; ring] at hm
  have he := (hw.trans_ultra hm).mul_left_ultra (small_band β ht hr hK m)
  rw [add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compose_frame _ _ _ hD] at he
  rw [run, ← crop_wire hk, ← exact_cut P D d (show m ≤ n by omega)]
  have hb : ‖-d‖ ≤ 1 := by rw [norm_neg]; exact hd.trans hr₁
  unfold crop
  apply Near.submatrix
  refine (he.mul_right_ultra (MatSmall.one.kronecker (disk_translateMat hb))).mono le_rfl ?_
  rw [hn, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith
end padic
section height
open Arith
open Real (log)
open scoped PowerSeries
variable [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
lemma height_widen (Y : Type*) [DecidableEq Y] {S : Matrix (β × Fin m) (α × Fin n) R}
    {a : ℝ} (h : SmallHeight a S) : SmallHeight a (widen Y S) := by
  rw [← add_zero a]
  exact (h.kronecker SmallHeight.one).submatrix _ _
lemma height_band (α : Type*) [DecidableEq α] [Finite Y] {H : Matrix Y Y R⟦X⟧} {a : ℝ}
    (h : affineHeight (fun t : (Y × Y) × Fin (m+1) =>
      PowerSeries.coeff t.2 (H t.1.1 t.1.2)) ≤ a) :
    SmallHeight a (band α m H) := by
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩
  simp only [band, jetMat_apply]
  split
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split
    · rw [one_mul]
      exact v.abv_le_exp_logsAff (Set.finite_range (fun t : (Y × Y) × Fin (m+1) =>
        PowerSeries.coeff t.2 (H t.1.1 t.1.2)))
        ((i.1.2,j.1.2),⟨i.2.val-j.2.val,by omega⟩)
    · rw [zero_mul, map_zero, map_zero]; exact Real.exp_nonneg _
  rw [map_zero]; exact Real.exp_nonneg _
lemma height_run
    [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (hk : k ≤ m)
    {d : R} {H K : Matrix Y Y R⟦X⟧}
    {S : Matrix (β × Fin m) (α × Fin n) R} {a : ℝ}
    (hd : (1 + height d)*m ≤ a)
    (hH : SmallHeight a (band α n H))
    (hK : SmallHeight a (band β m K))
    (hS : SmallHeight a S)
    (ha : log (Fintype.card (Wire α Y n)) ≤ a)
    (hb : log (Fintype.card (Wire β Y m)) ≤ a) :
    SmallHeight (7*a) (run hk d H K S) := by
  refine SmallHeight.submatrix
    ((cut_height ((hK.mul (height_widen Y hS)).mul hH) d).mono ?_) _ _
  unfold Wire at *
  linarith
end height
end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.SlotGate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker
section
variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}
def wrap (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R) : Matrix (H × Fin m) (H × Fin l) R :=
  jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w
lemma wrap_def [DecidableEq S] (w : Matrix S H (PowerSeries R))
    (r : Matrix H S (PowerSeries R)) (t : Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w := by
  have he : ‹DecidableEq S› = Classical.typeDecidableEq S := Subsingleton.elim _ _
  rw [he]
  rfl
variable (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R)
lemma map_wrap {R' : Type*} [CommRing R'] (f : R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f) := by
  simp [wrap, Matrix.map_mul, jetMat_map, MatrixApprox.map_kronecker]
lemma wrap_relabel {H' S' : Type*} [Fintype S'] (e : S' ≃ S) (i j : H' → H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id) := by
  rw [wrap, wrap, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1 : Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1 : Matrix S' S' R) ⊗ₖ t := by
    ext; simp [one_apply]
  rw [he]
  rfl
variable {J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
open Exponential.Transport.Loop in
lemma wrap_tensor (M M' : Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t := by
  have hl (m) (M : Matrix J J (PowerSeries R)) : onLast H (jetMat m M) = band H m M := by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h : i = j <;> simp [band, onLast_apply, jetMat_apply', h]
  have hs : onSides J (wrap w r t) = widen J (wrap w r t) := by
    ext
    simp [onSides_apply, widen, Exponential.Transport.Loop.swap, one_apply]
  rw [hl, hl, hs, wrap_def, wrap_def, widen_mul, widen_mul, widen_kron,
      one_kronecker_one, ← band_mul_jet, ← jet_mul_band]
  simp only [Matrix.mul_assoc]
end
variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]
namespace Slot
def gate (s : Slot ι n) (m l : ℕ) (w : ℕ → qbar) :=
  wrap s.write s.read (tau m l w)
variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}
lemma Controlled.gate_invariant (h : s.Controlled t C H) (hw : ∀ i, (w i : ℂ) ∈ t.K)
    (m l : ℕ) (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (s.gate m l w (u', b') (u, b)) =
      s.gate m l w (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b) := by
  obtain ⟨e, ha, hb⟩ := h.invariant σ
  let f := (σ : GQ).toAlgHom.toRingHom
  have he : (fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl : s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr : s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u', b') (u, b) = _
  rw [gate, map_wrap, hl, hr, map_tau, he, wrap_relabel]
  rfl
def lifted (σ : GQ) (h : Hol ι) : GL ι (PowerSeries ℂ) :=
  GeneralLinearGroup.map (PowerSeries.map (emb σ)) h
lemma map_sandwich_gate {J : Type} [DecidableEq J] [Fintype J] (p : Poly ι J)
    (σ : GQ) (h h' : Hol ι) (m l : ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))) := by
  rw [map_sandwich, gate, map_wrap, map_tau, wrap_tensor]
  rfl
open Real (log exp)
lemma gate_height (t : Transition ι) (l : ℕ) (w : ℕ → qbar) (C : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∀ (s : Slot ι n) (H : ℝ), s.Controlled t C H →
      ∀ m : ℕ, (Fintype.card s.S : ℝ) ≤ m → H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w) := by
  obtain ⟨c, hc, hτ⟩ := tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k : ℕ) : log (Fintype.card (s.S × Fin k)) ≤ (m : ℝ) + k := by
    by_cases hz : Fintype.card (s.S × Fin k) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hexp (x : ℝ) : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he := hlog (len m l)
  have eq : (len m l : ℝ) = 2 ^ l * m := by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH, hlog m, he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m : ℝ) by positivity)]
end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Arithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix Groups MatrixApprox Arith Curves.Continuation
open scoped Kronecker MvPolynomialNorm
variable {ι J : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J]
    {k c n a m d : ℕ} [NeZero n]
    {t : Transition ι} {h h' : Hol ι} {p : Poly ι J}
abbrev Index (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) (J : Type) (m : ℕ) :=
  (Sheet ι n × J) × Fin m
variable (R : Realization t h h' k c n a m)
def Realization.square (p : Poly ι J) : Matrix (Index ι n J m) (Index ι n J m) qbar :=
  cut t.delta (sandwich p h h' R.F)
lemma Light.map (hh : Light t c h) (σ : GK t.K) :
    GeneralLinearGroup.map (PowerSeries.map ((σ : GQ).toAlgHom.toRingHom)) h = h := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro l
  change PowerSeries.coeff l (PowerSeries.map (σ : GQ).toAlgHom.toRingHom (h.val i j)) = _
  rw [PowerSeries.coeff_map]
  exact (mem_GK _).mp σ.property _ (hh.inField (false,i,j) l)
section
variable {S I I' J₀ J' H : Type*} [CommSemiring S]
lemma onLast_perm [DecidableEq H] (e : Equiv.Perm H) (M : Matrix (I × J₀) (I' × J') S) :
    (onLast H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _)) = onLast H M := by
  ext
  simp [onLast_apply]
lemma onSides_perm [DecidableEq H] (e : Equiv.Perm I) (f : Equiv.Perm I')
    (M : Matrix (I × J₀) (I' × J') S) :
    (onSides H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr f (.refl _)) (.refl _)) =
        onSides H (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  ext
  rw [submatrix_apply, onSides_apply, onSides_apply]
  rfl
lemma cut_perm [DecidableEq I'] [Fintype I'] {l : ℕ} (z : S)
    (M : Matrix (I × Fin m) (I' × Fin l) S) (e : Equiv.Perm I) (f : Equiv.Perm I') :
    (cut z M).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _)) =
      cut z (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  rw [cut, cut, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr f (.refl _))]
  congr 1
  ext
  simp [one_apply]
end
def Endpoint.perm (x : Endpoint ι) (σ : GQ) : Equiv.Perm (Index ι n J m) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.mulLeft (x.orient σ n)) (.refl _)) (.refl _)
lemma Realization.sandwich_invariant (hh : Light t c h) (hh' : Light t c h')
    (σ : GK t.K) :
    (sandwich p h h' R.F).map (σ : GQ).toAlgHom.toRingHom =
      (sandwich p h h' R.F).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  rw [map_sandwich, hh.map, hh'.map, sandwich,
    ← submatrix_mul_equiv _ _ _ (t.src.perm σ),
    ← submatrix_mul_equiv _ _ _ (t.dst.perm σ)]
  unfold Endpoint.perm
  rw [onLast_perm, onLast_perm, onSides_perm]
  congr 3
  exact Matrix.ext fun _ _ => R.invariant σ _ _ _ _
lemma Realization.square_invariant (hh : Light t c h) (hh' : Light t c h')
    (hd : (t.delta : ℂ) ∈ t.K) (σ : GK t.K) :
    (R.square p).map (σ : GQ) =
      (R.square p).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  have hz : (σ : GQ).toAlgHom.toRingHom t.delta = t.delta :=
    (mem_GK _).mp σ.property _ hd
  change (R.square p).map (σ : GQ).toAlgHom.toRingHom = _
  rw [square, cut_map, sandwich_invariant R hh hh', hz]
  exact (cut_perm ..).symm
section
variable {S I I' J₀ J' : Type*} [Field S] [CharZero S] [Algebra.IsAlgebraic ℚ S]
    (H : Type*) [DecidableEq H]
    {M : Matrix (I × J₀) (I' × J') S} {c : ℝ}
lemma height_onLast (h : SmallHeight c M) : SmallHeight c (onLast H M) := by
  apply h.restrict
  intro i j
  rw [onLast_apply]
  split
  · exact fun _ => ⟨_, _, rfl⟩
  · simp
lemma height_onSides (h : SmallHeight c M) : SmallHeight c (onSides H M) := by
  exact (height_onLast H h).reindex ..
end
def jetCost (c d m : ℕ) : ℝ :=
  (d : ℝ) + d + m + ((d : ℝ)*c + c * m * (1 + Real.log d))
private lemma jetMat_coeffs_height {S I I' : Type*} [Field S] [CharZero S]
    [Algebra.IsAlgebraic ℚ S] [Finite I] [Finite I']
    (f : Matrix I I' (PowerSeries S)) (m : ℕ) :
    SmallHeight (affineHeight (jetCoeffs m (fun ij : I × I' => f ij.1 ij.2))) (jetMat m f) := by
  apply jetMat_height (Set.finite_range _)
  exact fun i j l hl => ⟨((i,j), ⟨l, by omega⟩), rfl⟩
omit [DecidableEq J] [Fintype J] in
lemma run_apply {S : Type} [CommRing S] [alg : Algebra ℤ S] (p : Poly ι J) (g : GL ι S) (i j) :
    run p g i j = MvPolynomial.aeval (glEntries g) (p i j) := by
  have h : alg = Ring.toIntAlgebra S := Subsingleton.elim _ _
  subst alg
  rfl
lemma Light.jet_height (hh : Light t c h) (hp : Test t.grade d p) (m : ℕ) :
    SmallHeight (jetCost c d m) (jetMat m (run p h)) := by
  let x := glEntries h
  have hx (l : ℕ) (_ : l ≤ m) : affineHeight (jetCoeffs l x) ≤ c + (c : ℝ) * l := by
    exact (hh.height (l+1)).trans (by push_cast; exact le_of_eq (by ring))
  have he := affineHeight_jetCoeffs_aeval_linear m (by positivity) hx
    (p := fun ij : J × J => p ij.1 ij.2)
    (fun _ => hp.degree _ _) (by positivity) (fun _ => hp.norm _ _)
  apply (jetMat_coeffs_height _ _).mono
  simp_rw [run_apply p h]
  exact he
def logIndex (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n]
    (J : Type) [Fintype J] (m : ℕ) : ℝ :=
  Real.log (Fintype.card (Index ι n J m))
lemma Realization.sandwich_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l) (sandwich p h h' R.F) :=
  ((height_onLast _ (hh'.jet_height hp m)).mul
    (height_onSides _ (smallHeight_iff.mpr R.height))).mul
    (height_onLast _ (hh.jet_height hp R.l))
lemma Realization.square_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l +
      (1 + Arith.height t.delta) * m + logIndex ι n J R.l) (R.square p) :=
  cut_height (R.sandwich_height hh hh' hp) _
lemma Realization.square_ref (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (ht : t.valid 1) (ha : 2 ≤ a) :
    MatSmall (-((k : ℝ)*m))
      ((R.square p).map qbar.val -
        (simultaneous t 1 n p t.target ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  obtain ⟨T, he, h⟩ := R.model 1 hd hm hp ht ha le_rfl
  change MatSmall _ ((R.square p).map (emb 1) - _)
  rw [square, cut_map, ← he rfl]
  exact h.2.1
lemma Realization.square_loc (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (σ : GQ) (ht : t.valid σ)
    {b : ℕ} (hb : 2 ≤ b) (hba : b ≤ a)
    {u : ℝ} (hu : 0 ≤ u) (hu' : ‖emb σ t.delta‖ ≤ Real.exp u) :
    ∃ L ∈ allowed m m
        (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g}),
      Near ((Fintype.card (Index ι n J m) : ℝ) / b)
        (-((b : ℝ)*m) + (1+u)*m + logIndex ι n J R.l)
        ((R.square p).map (emb σ)) L := by
  obtain ⟨_, _, _, _, M, hs, _, _, h⟩ := R.model σ hd hm hp ht hb hba
  rw [square, cut_map]
  refine ⟨_, cut_allowed hs (emb σ t.delta), ?_⟩
  have hn := cut_near h hu hu'
  simpa only [logIndex, Index, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hn
omit [DecidableEq J] [Fintype J] in
lemma allowed_register {σ : GQ} {s : Set (GL ι ℤ)} {l : ℕ}
    {M : Matrix (Index ι n J m) (Index ι n J l) ℂ}
    (h : M ∈ allowed m l (simultaneous t σ n p '' s))
    (u' u : Sheet ι n) (b' : Fin m) (b : Fin l) :
    M.submatrix (fun j => ((u', j), b')) (fun j => ((u, j), b)) ∈
      Submodule.span ℂ
        ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, ⟨g, hg, rfl⟩, L, rfl⟩ := h
    by_cases hu : u' = t.step σ n g * u
    · have hm : run p (t.dR σ g) ∈ Submodule.span ℂ
          ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) :=
        Submodule.subset_span ⟨g, ⟨hg, hu⟩, rfl⟩
      convert Submodule.smul_mem _ (L b' b) hm using 1
      ext
      simp [simultaneous, hu, mul_comm]
    · convert (Submodule.zero_mem _) using 1
      ext
      simp [simultaneous, hu]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ _ h => exact Submodule.smul_mem _ _ h
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Scene ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm
variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}
lemma analytic_entries {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (v) : AnalyticAt ℂ (fun z => glEntries (f z) v) x := by
  rcases v with ⟨_|_,i,j⟩
  · exact hf i j
  · exact analyticAt_GL_inv f hf i j
lemma analytic_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (p : Poly ι J) (i j) :
    AnalyticAt ℂ (fun z => run p (f z) i j) x := by
  simp_rw [run_apply]
  exact .aeval_mvPolynomial (analytic_entries hf) _
lemma taylorSeries_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F : GL ι (PowerSeries ℂ)}
    (he : ∀ v, taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p : Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j := by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf), funext he]
variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}
lemma Test.small_run (hp : Test gr d p)
    {g : GL ι ℂ} {u : ℝ} (hu : 0 ≤ u) (hg : MatSmall u g.val) (hg' : MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g) := by
  have he : ∀ v, ‖glEntries g v‖ ≤ exp u := by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb := Real.one_le_exp hu
  intro i j
  rw [run_apply, MvPolynomial.aeval_def, Real.exp_add, Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]
namespace Terrain
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}
def test (T : Terrain ι S A) (p : Poly ι J) : Wreath T.F S J where
  chart := T.chart
  act := T.act
  block q i := run p (T.tr q i)
namespace Moderate
variable (h : T.Moderate gr C H)
include h
lemma tr_inv (q : πpath x y) (i) :
    T.tr q.symm (T.act q i) = (T.tr q i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.trans_tr, Path.Homotopic.Quotient.trans_symm, h.refl_tr]
lemma analytic_inv (x u i j) :
    AnalyticAt ℂ (fun z => (T.localMat x u z)⁻¹.val i j) (x : ℂ) :=
  analyticAt_GL_inv _ (h.analytic x u) i j
lemma test_sound (hp : Test gr d p) : (T.test p).Sound where
  refl := h.refl
  trans := h.trans
  refl_block x i := by simp [test, h.refl_tr, hp.one]
  trans_block q q' i := by
    simp only [test]
    rw [h.trans_tr, hp.mul _ _ (h.upper _ _) (h.upper _ _)]
  analytic_chart x s i := h.analytic_write x i s
  analytic_block x i := analytic_run (h.analytic x i) p
  analytic_chart_rev := h.analytic_read
  analytic_block_rev x i a b := by
    simp only [test, h.tr_inv]
    exact analytic_run (h.analytic_inv x i) p a b
lemma block_small (hp : Test gr d p) {r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (he : Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i) := by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv, direct_symm]
  exact h.tr_small _ hr he.symm
end Moderate
end Terrain
namespace Slot.Scene
variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}
variable (P : s.Scene t h h' σ R δ l w C H)
def D (p : Poly ι J) := (P.T.test p).display
lemma sound (hp : Test t.grade d p) : (P.D p).Sound :=
  (P.moderate.test_sound hp).display
def ins (p : Poly ι J) : Matrix (s.S × J) (Sheet ι n × J) ℂ :=
  (P.D p).ins (Prod.map P.a id)
def out (p : Poly ι J) : Matrix (Sheet ι n × J) (s.S × J) ℂ :=
  (P.D p).out (Prod.map P.b id)
lemma page (hp : Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h) := by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol u v) p
lemma scan (hp : Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h') := by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test, P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol' u v) p
lemma full_gate (hp : Test t.grade d p) (m : ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ) := by
  rw [ins, out, (P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp, P.page hp, map_sandwich_gate, wrap_def, funext P.base]
def thru (p : Poly ι J) (q : πpath P.x P.y) : Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  ((P.D p).move q).submatrix (Prod.map P.b id) (Prod.map P.a id)
lemma out_transfer_ins (hp : Test t.grade d p) (q : πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target
section
omit [DecidableEq J]
variable (p) in
lemma thru_apply (q : πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl
lemma thru_of_match (p : Poly ι J) {q : πpath P.x P.y} {g : GL ι ℤ}
    (hm : P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g := by
  ext i j
  simp only [thru_apply, hm.update, hm.matrix]
  rfl
lemma thru_moves (p : Poly ι J) (q : πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ, P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g := by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply, if_neg (e _ _)]
    rfl
  · exact Or.inr ⟨_, hg, hm, P.thru_of_match p hm⟩
end
lemma thru_target (hp : Test t.grade d p) (hσ : σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target := by
  rw [P.out_transfer_ins hp, P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)
section
omit [DecidableEq J]
lemma ins_small (p : Poly ι J) : MatSmall (H + C * R) (P.ins p) := by
  have hx : InCore R P.x := P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx' := hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _
lemma out_small (p : Poly ι J) : MatSmall (H + C * R) (P.out p) := by
  have hy : InCore R P.y := P.traces.target ▸ P.chain.inCore le_rfl
  have hy' := hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _
end
lemma growth (hp : Test t.grade d p) {r b : ℝ}
    (hr : R ≤ r) (hC : 1 ≤ C) (hH : 0 ≤ H) (hd : 1 ≤ (d : ℝ))
    (hb : 8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J) : ℝ) ≤ exp b ∧
    (∀ {x y}, Edge (exp r) x y → MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p) := by
  have hs := Nat.cast_nonneg (α := ℝ) (Fintype.card s.S)
  have hr' := P.geom.one_le.trans hr
  have hcr := one_le_mul_of_one_le_of_one_le hC hr'
  have h₁ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hcr
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ C * r) hd
  have hcard : (Fintype.card (s.S × J) : ℝ) ≤ exp (Fintype.card s.S + d) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog : log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d := by
    by_cases hz : Fintype.card (s.S × J) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio : H + C * R ≤ b := by
    linarith only [hb, hs, hH, hcr, h₂, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb, hs, hH, hd, h₁])), ?_,
    (P.ins_small p).mono hio, (P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card, ← ((P.D p).chart x).card]
  linarith only [hlog, hb, hH, hs, hd, h₁, h₂]
end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.UnitriangularGrowth ===
section
section
namespace Matrix
variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]
theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x]; positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)
end Matrix
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowBound ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter
variable {α : Type*}
def PowBound (f B : α → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, |f x| ≤ (max 2 |B x|)^n
namespace PowBound
variable {B f g : α → ℝ}
lemma eventual (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |f x| ≤ (max 2 |B x|)^n := by
  obtain ⟨n,h⟩ := hf
  filter_upwards [eventually_ge_atTop n] with n' hn x
  exact (h x).trans (pow_le_pow_right₀ (le_max_of_le_left one_le_two) hn)
lemma bound (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 2 ≤ B x → f x ≤ B x ^ n := by
  filter_upwards [hf.eventual] with n h x hx
  have hx' : 0 ≤ B x := zero_le_two.trans hx
  simpa [abs_of_nonneg hx', max_eq_right hx] using (le_abs_self _).trans (h x)
lemma self (B : α → ℝ) : PowBound (B := B) B :=
  ⟨1, fun _ => by simp⟩
lemma arg : PowBound (fun x : ℝ => x) (fun x => x) := self _
lemma const (c : ℝ) : PowBound (B := B) (fun _ => c) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |c| one_lt_two
  exact ⟨n, fun _ => h.le.trans (pow_le_pow_left₀ zero_le_two (le_max_left ..) _)⟩
lemma mono (hg : PowBound g B) (h : ∀ x, |f x| ≤ |g x|) : PowBound f B :=
  hg.imp fun _ hn x => (h x).trans (hn x)
lemma of_le (hg : PowBound g B) (h₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : PowBound f B :=
  hg.mono fun x => by rw [abs_of_nonneg (h₀ x)]; exact (h x).trans (le_abs_self _)
lemma add (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x + g x) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n+1, fun x => (abs_add_le ..).trans ((add_le_add (h x) (k x)).trans ?_)⟩
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_left ..)
    (pow_nonneg (le_max_of_le_left zero_le_two) _)
lemma neg (hf : PowBound f B) : PowBound (B := B) (fun x => -f x) :=
  hf.mono fun x => by simp
lemma sub (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma mul (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x * g x) := by
  obtain ⟨m,h⟩ := hf
  obtain ⟨n,k⟩ := hg
  refine ⟨m+n, fun x => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))
lemma pow (hf : PowBound f B) (m : ℕ) :
    PowBound (B := B) (fun x => f x ^ m) := by
  obtain ⟨n,h⟩ := hf
  refine ⟨n*m, fun x => ?_⟩
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _
lemma abs (hf : PowBound f B) : PowBound (B := B) (fun x => |f x|) :=
  hf.mono fun x => by simp
lemma max (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => max (f x) (g x)) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n, fun x => ?_⟩
  beta_reduce
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle]; exact k x
  · rw [max_eq_left hle]; exact h x
lemma ceil (hf : PowBound f B) :
    PowBound (B := B) (fun x => ⌈f x⌉₊) :=
  (hf.abs.add (const 1)).of_le (fun _ => Nat.cast_nonneg _) fun _ =>
    (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le
lemma comp {β : Type*} (hf : PowBound f B) (u : β → α) :
    PowBound (fun x => f (u x)) (fun x => B (u x)) :=
  hf.imp fun _ h x => h (u x)
lemma trans (hf : PowBound f g) (hg : PowBound g B) :
    PowBound f B := by
  obtain ⟨n,h⟩ := hf
  exact (((const 2).max hg.abs).pow n).mono
    fun x => (h x).trans (le_abs_self _)
end PowBound
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Short ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
namespace Terrain.Moderate
variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A} {q : πpath x y} {N : ℕ}
private lemma tr_list (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ∃ l : List (Matrix ι ι ℂ), l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l, M.BlockUnitriangular gr ∧ MatSmall (C * R) M := by
  induction hq with
  | refl =>
    exact ⟨[], rfl, by rw [h.refl_tr]; rfl, by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l, hl, hq, hb⟩ := ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l, by simp [hl], by simp [hq], ?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper .., h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM
private def trBound (ι : Type) [Fintype ι] (C R : ℝ) (N : ℕ) : ℝ :=
  Fintype.card ι * (1 + N * (Fintype.card ι * exp (C * R))) ^ Fintype.card ι
private lemma tr_le (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N := by
  obtain ⟨l, hl, e, hb⟩ := h.tr_list hR hq u
  rw [← e, trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)
end Terrain.Moderate
open Terrain.Moderate
private lemma isSmall_of_le {g : GL ι ℤ} {b : ℕ}
    (h : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h' : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g := by
  intro v
  have e : ‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b := by
    rcases v with ⟨_|_,i,j⟩
    · exact (entry_le_opNorm _ i j).trans h
    · exact (entry_le_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α := ℝ)]
  simpa [glEntries_map] using e
private lemma norm_three {B M : ℝ} {L R T : GL ι ℂ}
    (hL : ‖L.val‖ ≤ B) (hR : ‖R.val‖ ≤ B) (hT : ‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B := by
  have hB := (norm_nonneg _).trans hL
  have hM := (norm_nonneg _).trans hT
  rw [Units.val_mul, Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)
lemma eventually_matches_small {t : Transition ι}
    (ht : {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ {S : Type} [Fintype S] {A H} {T : Terrain ι S A} (_ : T.Moderate t.grade C H)
        {x y} {n : ℕ} [NeZero n] {a : Sheet ι n → T.F x} {a' : Sheet ι n → T.F y}
        {p : πpath x y} {σ} (_ : t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p → T.Match a a' t σ p g → IsSmall (b^c) g := by
  obtain ⟨B,hB⟩ := (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow : PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x) := by
    unfold trBound
    exact ((PowBound.const B).mul ((PowBound.const _).mul
      (((PowBound.const 1).add (((((PowBound.const D).mul PowBound.arg).pow 20).ceil).mul
        (PowBound.const _))).pow _))).mul (PowBound.const B)
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs, hs'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inl rfl⟩, rfl⟩)
  obtain ⟨hd, hd'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inr rfl⟩, rfl⟩)
  specialize hc (b : ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq : GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ := by
    rw [hm.matrix, Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h.tr_inv, ← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Card ===
section
section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix
lemma card_sheet_le (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n] :
    Fintype.card (Sheet ι n) ≤ n ^ (Fintype.card ι * Fintype.card ι) := by
  calc
    _ ≤ Fintype.card (Matrix ι ι (ZMod n)) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    _ = _ := by rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_mul]
end OAI.NumberTheory.Transcendence.Arc
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Available ===
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
lemma HasModel.widen_span {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m n : ℕ} {h p r j : ℝ} {S S' : Set (Matrix X Y ℂ)} {d : ℂ} {g : Matrix X Y ℂ}
    {F : Matrix (X × Fin m) (Y × Fin n) ℂ}
    (hf : HasModel h p r j S d g F) (hs : S ⊆ Submodule.span ℂ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1,h2,M,mem_allowed_iff.mpr fun i k =>
    (Submodule.span_le.mpr hs) (mem_allowed_iff.mp h3 i k),h4⟩
end OAI.NumberTheory.Transcendence.Curves.Continuation
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {t : Transition ι}
lemma Light.mono {h : Hol ι} {c c' : ℕ} (hh : Light t c h) (hle : c ≤ c') :
    Light t c' h where
  upper := hh.upper
  constant := hh.constant
  inField := hh.inField
  height N := (hh.height N).trans (by gcongr)
private lemma scale (Q : Prop) {D : ℝ} (hD : 1 ≤ D) {C : ℕ} (hC : 1 ≤ (C : ℝ))
    (t : Transition ι) :
    ∀ᶠ c : ℕ in atTop, ∀ (n a : ℕ) [NeZero n] (_ : 2 ≤ n) (_ : 2 ≤ a)
      (s : Slot ι n) (H : ℝ) (_ : 1 ≤ H) (_ : Q → H ≤ (n : ℝ)^C)
      (_ : s.Controlled t C H),
      ∃ e : ℕ, (Q → e = 0) ∧ ∀ m : ℕ, e ≤ m →
        ∀ b d : ℕ, 2 ≤ b → b ≤ a → 1 ≤ d → (n*a)^c * d ≤ m →
        let r := (D * b)^20
        (Fintype.card s.S : ℝ) ≤ m ∧ H ≤ m ∧ r ≤ m ∧
        8 * (H + Fintype.card s.S + d * (C * r)) ≤ m / r := by
  let f := Fintype.card ι * Fintype.card ι
  let r (x : ℝ) := (D*x)^20
  have h₁ : PowBound (fun x => (24 * x^C) * r x) (fun x => x) := by
    unfold r; exact ((PowBound.const 24).mul (PowBound.arg.pow C)).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₂ : PowBound (fun x => (24 * (C * x^f)) * r x) (fun x => x) := by
    unfold r; exact ((PowBound.const 24).mul ((PowBound.const (C : ℝ)).mul (PowBound.arg.pow f))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₃ : PowBound (fun x => (24 * (C * r x)) * r x) (fun x => x) := by
    unfold r; exact ((PowBound.const 24).mul ((PowBound.const (C : ℝ)).mul (((PowBound.const D).mul PowBound.arg).pow 20))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  filter_upwards [h₁.bound, h₂.bound, h₃.bound] with c hc₁ hc₂ hc₃
  intro n a _ hn ha s H hH hQ hs
  let y : ℝ := ((n*a : ℕ) : ℝ)
  have hnya : n ≤ n*a := Nat.le_mul_of_pos_right _ (by omega)
  have haya : a ≤ n*a := Nat.le_mul_of_pos_left _ (by omega)
  have hny : (n : ℝ) ≤ y := Nat.cast_le.mpr hnya
  have hy : 2 ≤ y := le_trans (by exact_mod_cast hn) hny
  refine ⟨if Q then 0 else ⌈24 * H * r y⌉₊, fun h => if_pos h,
    fun m he b d hb hba hd hm' => ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : y^c * d ≤ m := by unfold y; exact_mod_cast hm'
  have hm₀ : y^c ≤ (m : ℝ) := (le_mul_of_one_le_right (by positivity) hd').trans hm
  have hr : 1 ≤ r b :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast (by omega : 1 ≤ b)))
  have hr' : r b ≤ r y := by unfold r; gcongr; exact Nat.cast_le.mpr (hba.trans haya)
  have hh : 24 * H * r b ≤ m := by
    by_cases h : Q
    · refine le_trans ?_ ((hc₁ y hy).trans hm₀)
      have hu := (hQ h).trans (pow_le_pow_left₀ (by positivity) hny C)
      gcongr
    · rw [if_neg h] at he
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans (Nat.ceil_le.mp he)
  have hs' : 24 * Fintype.card s.S * r b ≤ m := by
    have hsheet : (Fintype.card (Sheet ι n) : ℝ) ≤ (n : ℝ)^f := by
      exact_mod_cast card_sheet_le ι n
    have hs'' : (Fintype.card s.S : ℝ) ≤ C * y^f :=
      hs.card.trans (mul_le_mul_of_nonneg_left
        (hsheet.trans (pow_le_pow_left₀ (by positivity) hny _)) (by positivity))
    refine le_trans ?_ ((hc₂ y hy).trans hm₀)
    gcongr
  have hc : (24 * (C * r b)) * r b * d ≤ m := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hc₃ y hy) (by positivity)).trans hm)
    have hry := hr.trans hr'
    gcongr
  have aux {x : ℝ} (hx : 0 ≤ x) : x ≤ 24 * x * r b :=
    (le_mul_of_one_le_left hx (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  refine ⟨(aux (by positivity)).trans hs', (aux (by positivity)).trans hh,
    (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_mul_of_one_le_of_one_le
      (by norm_num) hH)).trans hh, ?_⟩
  change 8 * (H + Fintype.card s.S + d * (C * r b)) ≤ m / r b
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh, hs', hc]
private lemma rank_budget {n : ℕ} [NeZero n] {s : Slot ι n} {C D H : ℝ}
    (hs : s.Controlled t C H) (hD : 0 < D) (hCD : C ≤ D)
    (J : Type) [Fintype J] (m b : ℕ) :
    Fintype.card (s.S × J) * (m : ℝ) / (D * b) ≤
      Fintype.card (Sheet ι n × J) * (m : ℝ) / b := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' hD).mpr ?_) (by positivity)
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc D, ← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hs.card.trans (mul_le_mul_of_nonneg_right hCD (by positivity))) (by positivity)
lemma Prepared.available (hc : ContinuationClaim) {Q : Prop}
    (hp : Prepared t Q) : Available t Q := by
  intro k
  obtain ⟨hf, R, hR₀, prep⟩ := hp
  have hR : 1 ≤ R := by linarith only [hR₀]
  obtain ⟨δ, hδ, cont⟩ := hc R (k+1) hR₀ (by simp)
  obtain ⟨l, w, C, h, h', hw, hdelta, hC, hh, hh', prep⟩ := prep δ hδ
  obtain ⟨U, _, hcont⟩ := cont l
  obtain ⟨X₀, kont⟩ := eventually_atTop.1 hcont
  obtain ⟨D, hDC, hDR, hDX⟩ :=
    ((eventually_ge_atTop (C : ℝ)).and
      ((eventually_ge_atTop R).and (eventually_ge_atTop X₀))).exists
  have hD := hR.trans hDR
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨B,hB⟩ := Slot.gate_height t l w C
  obtain ⟨c, hc2, hcl, hcC, hcB, hcU, scl, short⟩ :=
    ((eventually_ge_atTop 2).and <|
     (eventually_ge_atTop (2^l)).and <|
     (eventually_ge_atTop C).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and <|
     (scale Q hD hC' t).and
       (eventually_matches_small hf C (4*R) D (by linarith only [hR]))).exists
  refine ⟨c,h,h',hc2,hh.mono hcC,hh'.mono hcC,?_⟩
  intro n a _ hn ha
  obtain ⟨s,H,hH,hQ,hs,scenes⟩ := prep n hn
  obtain ⟨e,he,scl⟩ := scl n a hn ha s H hH hQ hs
  refine ⟨e, he, ?_⟩
  intro m hm he
  refine ⟨{
    l := len m l
    le := by rw [len_eq]; exact Nat.mul_le_mul_right m hcl
    ge := le_len _ _
    F := s.gate m l w
    height := ?_
    invariant := hs.gate_invariant hw _ _
    model := ?_ }⟩
  · obtain ⟨hs',hh',-⟩ := scl m he a 1 ha le_rfl le_rfl (by rwa [mul_one])
    exact smallHeight_iff.mp ((hB n hn s H hs m hs' hh').mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity))
      (Real.log_natCast_nonneg n)))
  · intro J _ _ p d b σ hd hmd hp hσ hb hba
    obtain ⟨_,_,hmr,hbudget⟩ := scl m he b d hb hba hd hmd
    obtain ⟨P⟩ := scenes σ hσ
    have hDb : D ≤ D * b :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
    obtain ⟨u,v,y,z⟩ := P.growth hp
      (hDR.trans (hDb.trans (le_self_pow₀ (hD.trans hDb) (by norm_num))))
      hC' (by positivity) (by exact_mod_cast hd) hbudget
    have M := kont _ (hDX.trans hDb) m hmr P.geom (P.sound hp).system P.z P.chain
      (P.ins p) (P.out p) u v y z
    refine ⟨_, P.thru_target hp, ?_⟩
    rw [← P.full_gate hp, hdelta, map_sub, P.base, P.base]
    refine (M.mono (mul_le_mul_of_nonneg_right hcU (by positivity)) ?_
      (rank_budget hs (by positivity) hDC J m b) ?_).widen_span ?_
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hD) (by positivity)
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
    · rintro _ ⟨q,hq,rfl⟩
      rw [P.out_transfer_ins hp]
      rcases P.thru_moves p (q.cast P.traces.source.symm P.traces.target.symm)
        with e|⟨g,hg,hm,e⟩
      · rw [e]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g,⟨hg,short b hb P.moderate hσ (hq.cast ..) hm⟩, e.symm⟩
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteAvailable ===
section
section
namespace OAI.NumberTheory.Transcendence.Arc.Family.Route
open Curves Cover Continuation Kernel Filter
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n : ℕ}
variable {F : Family A α V} {t : Transition (Word α n)} (R : F.Route t) {Q : Prop}
include R in
private lemma split_bound :
    ∃ d : ℕ, ∀ m : ℕ, [NeZero m] → 2 ≤ m → ∀ s : A.FrameSheet F.a α n m,
      ∃ B : Cover L, s.E.SplitBy B ∧ B.Regular ∧ s.E.deg + B.deg + 2 ≤ m^d := by
  let l := Fintype.card (Word α n)
  let e := Nat.card (Word α n) ^ 2 * A.deg
  have h : PowBound (fun x => (A.deg : ℝ) * x^(l*l) +
    A.deg.factorial * x^e + 2) (fun x => x) :=
    (((PowBound.const (A.deg : ℝ)).mul (PowBound.arg.pow (l*l))).add ((PowBound.const (A.deg.factorial : ℝ)).mul (PowBound.arg.pow e))).add (PowBound.const 2)
  obtain ⟨d, hd⟩ := h.bound.exists
  refine ⟨d, fun m _ hm s => ?_⟩
  obtain ⟨B, hr, hs, hB⟩ := s.split
  have hE : s.E.deg ≤ A.deg * m ^ (l*l) := by
    rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (card_sheet_le _ _)
  refine ⟨B, hs, hr, le_trans (Nat.add_le_add_right (Nat.add_le_add hE hB) _) ?_⟩
  exact_mod_cast hd m (by exact_mod_cast hm)
variable [NumberField k] [Finite V] [FrameSheets] [Curves.Perfect] [CurveTopo] [WindowKit]
include R
theorem prepared (hT : HasTransfer Q) : Prepared t Q := by
  have ha (z v) : F.σ v (F.f (A.z z)) = (F.mark v z : ℂ) := F.restrict ..
  obtain ⟨B, hB, hg, trace⟩ := ((eventually_ge_atTop (100 : ℝ)).and <|
    (eventually_all.mpr (fun v => eventually_geometry (L.poles (F.ι v)))).and <|
    eventually_tracing_pi F.dense (ha R.x) (ha R.y) R.linePath).exists
  obtain ⟨d,hd⟩ := R.split_bound
  obtain ⟨C,hC,hA,hx,hy,he,hT'⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_ge_atTop A.deg).and <|
    (R.eventually_light R.x).and <|
    (R.eventually_light R.y).and <|
    (eventually_all.mpr (F.eventually_edgeBound n)).and <|
    hT.eventually_bound L R.ρ (A.z R.x) R.source_ne R.centers d).exists
  refine ⟨R.finite_periods, B, hB, fun δ hδ => ?_⟩
  obtain ⟨l,w,w₀,w₁,hw⟩ := (trace δ hδ).exists
  refine ⟨l, fun i => R.r (w i), C, _, _, fun i => R.mem _, ?_, hC, hx, hy.inv, ?_⟩
  · simp only [w₀, w₁, R.delta]
  intro m _ hm
  obtain ⟨s⟩ := FrameSheets.nonempty (F.b R.high) F.a n m
  obtain ⟨_, hs, hr, hb⟩ := hd m hm s
  obtain ⟨T,H,hH,hQ,ht⟩ := hT' (by omega : 1 ≤ m) hs hr hb
  refine ⟨_, H, hH, hQ, R.slot_controlled s T (Nat.cast_le.mpr hA) ht, fun τ h => ?_⟩
  obtain ⟨z,heq,hc,hz⟩ := hw (R.low τ)
  exact ⟨R.scene s T h ht (he _) (hg _)
    (fun i => (R.commute h _).trans (heq i)) hc hz⟩
theorem available (hT : HasTransfer Q) (hc : ContinuationClaim) : Available t Q :=
  Prepared.available hc (R.prepared hT)
end OAI.NumberTheory.Transcendence.Arc.Family.Route
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.AGL.Tile ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Function
section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
def freeOrbitEquiv (h : ∀ x : X, Injective fun g : G => g • x) :
    X ≃ (MulAction.orbitRel.Quotient G X) × G :=
  (Equiv.ofBijective (fun p : (MulAction.orbitRel.Quotient G X) × G => p.2 • p.1.out) (by
    let q := Quotient.mk (MulAction.orbitRel G X)
    have hq (ω : (MulAction.orbitRel.Quotient G X)) (g : G) : q (g • ω.out) = ω :=
      (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).trans ω.out_eq
    constructor
    · rintro ⟨ω, g⟩ ⟨ω', g'⟩ he
      change g • ω.out = g' • ω'.out at he
      have : ω = ω' := by simpa only [hq] using congrArg q he
      subst ω'
      exact Prod.ext rfl (h ω.out he)
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (q x).out_eq.symm
      exact ⟨(q x, g), hg⟩)).symm
variable (h : ∀ x : X, Injective fun g : G => g • x)
theorem freeOrbitEquiv_symm_apply (p : (MulAction.orbitRel.Quotient G X) × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl
theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]
end Orbit
namespace AGL
open Matrix
variable {ι α R S : Type*}
section Slot
variable [Preorder α]
def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True
structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j
theorem _root_.OAI.NumberTheory.Transcendence.AGL.Slot.ext_iff.{_su0, _su1} {ι : Type _su0} {α : Type _su1} {inst : Preorder.{_su1} α} {b : ι → α} {x y : OAI.NumberTheory.Transcendence.AGL.Slot.{_su0, _su1} b} : Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_su0, _su1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_su0, _su1} y) ∧ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_su0, _su1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_su0, _su1} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.AGL.Slot.ext.{_su0, _su1} {ι : Type _su0} {α : Type _su1} {inst : Preorder.{_su1} α} {b : ι → α} {x y : OAI.NumberTheory.Transcendence.AGL.Slot.{_su0, _su1} b} : Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_su0, _su1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_su0, _su1} y) → Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_su0, _su1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_su0, _su1} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
variable {b : ι → α}
theorem Slot.injective : Injective fun r : Slot b => (r.i, r.j) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
instance [Finite ι] : Finite (Slot b) := .of_injective _ Slot.injective
instance [Finite ι] : Fintype (Slot b) := .ofFinite _
theorem Slot.card_le [Fintype ι] (b : ι → α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) := by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))
end Slot
variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]
def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i
@[simp] theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
@[simp] theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl
theorem ext_entry {f g : AGL ι R} (h : ∀ i j, f.entry i j = g.entry i j) : f = g :=
  AGL.ext (Units.ext (Matrix.ext fun i j => h i j)) (funext fun i => h i none)
theorem entry_map (f : R →+* S) (g : AGL ι R) (i : ι) (j : Option ι) :
    (map f g).entry i j = f (g.entry i j) := by cases j <;> rfl
theorem entry_mul (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j = (∑ k, f.lin.val i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  cases j with
  | none => rw [if_pos rfl]; rfl
  | some _ => rw [if_neg (by simp), add_zero]; exact mul_apply ..
theorem entry_mul_sub (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j - g.entry i j = (∑ k, (f.lin.val - 1) i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  simp [sub_mul, Matrix.one_apply, Finset.sum_sub_distrib, entry_mul, add_sub_right_comm]
variable {b : ι → α}
def upper (b : ι → α) (R : Type*) [CommRing R] : Subgroup (AGL ι R) where
  carrier := {g | g.lin.val.BlockUnitriangular b}
  one_mem' := blockUnitriangular_one
  mul_mem' := BlockUnitriangular.mul
  inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul
theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ g.lin.val.BlockUnitriangular b := Iff.rfl
theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one
theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f
def mapUpper (b : ι → α) (f : R →+* S) : upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2
@[simp] theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl
theorem entry_of_not_isSlot {g : AGL ι R} (hg : g ∈ upper b R) {i : ι} {j : Option ι}
    (h : ¬ isSlot b i j) : g.entry i j = (1 : AGL ι R).entry i j := by
  cases j with
  | some _ => exact mem_upper.mp hg h
  | none => exact (h trivial).elim
theorem bijective_slots :
    Bijective fun g : upper b R => fun s : Slot b => g.val.entry s.i s.j := by
  classical
  constructor
  · intro f g e
    refine Subtype.ext (ext_entry fun i j => ?_)
    by_cases h : isSlot b i j
    · exact congrFun e ⟨i, j, h⟩
    · rw [entry_of_not_isSlot f.2 h, entry_of_not_isSlot g.2 h]
  · intro v
    let M := Matrix.of fun i j : ι =>
      if h : b i < b j then v ⟨i, some j, h⟩ else (1 : Matrix ι ι R) i j
    have hM : M.BlockUnitriangular b := fun _ _ h => dif_neg h
    refine ⟨⟨⟨hM.isUnit.unit, fun i => v ⟨i, none, trivial⟩⟩, hM⟩, funext ?_⟩
    rintro ⟨i, _ | j, h⟩
    · rfl
    · exact dif_pos h
def upperEquiv (b : ι → α) (R : Type*) [CommRing R] :
    upper b R ≃ (Slot b → R) :=
  Equiv.ofBijective _ bijective_slots
theorem upperEquiv_symm_entry (v : Slot b → R) {i : ι} {j : Option ι} (h : isSlot b i j) :
    ((upperEquiv b R).symm v).val.entry i j = v ⟨i, j, h⟩ :=
  congrFun ((upperEquiv b R).apply_symm_apply v) ⟨i, j, h⟩
structure Tiling (b : ι → α) (V : ℕ) where
  w : ι → ℕ
  dvd (i : ι) : w i ∣ V
namespace Tiling
variable {V : ℕ} (T : Tiling b V)
omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)
def Box (m : ι → ℕ) (g : AGL ι ℤ) : Prop :=
  ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j →
    m i ≤ g.entry i j ∧ g.entry i j + m i < T.w i
theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]
theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega
abbrev Fine := (s : Slot b) → Fin (T.w s.i)
abbrev Coarse := (s : Slot b) → Fin (V / T.w s.i)
def fine (x : T.Fine) : upper b ℤ :=
  (upperEquiv b ℤ).symm fun s => (x s).val
theorem fine_entry (x : T.Fine) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.fine x).val.entry i j = (x ⟨i, j, h⟩).val :=
  upperEquiv_symm_entry _ h
theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩
theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)
def coarse (y : T.Coarse) : upper b (ZMod V) :=
  (upperEquiv b _).symm fun s => (y s).val * (T.w s.i : ZMod V)
theorem coarse_entry (y : T.Coarse) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.coarse y).val.entry i j = (y ⟨i, j, h⟩).val * (T.w i : ZMod V) :=
  upperEquiv_symm_entry _ h
def combine (p : T.Fine × T.Coarse) : upper b (ZMod V) :=
  mapUpper b (Int.castRingHom _) (T.fine p.1) * (T.coarse p.2)⁻¹
theorem combine_mul_coarse (p : T.Fine × T.Coarse) :
    (T.combine p).val * (T.coarse p.2).val =
      map (Int.castRingHom _) (T.fine p.1) := by
  simp [combine]
theorem digits_unique {w : ℕ} (hw : w ∣ V) {x x' : Fin w} {y y' : Fin (V/w)}
    (h : (x.val : ZMod V) - y.val * w = x'.val - y'.val * w) :
    x = x' ∧ y = y' := by
  have hx : (x.val : ZMod w) = x'.val := by
    simpa only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero] using
      congrArg (ZMod.castHom hw (ZMod w)) h
  have he : x = x' := Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt x'.isLt] using
      congrArg ZMod.val hx)
  subst x'
  rw [sub_right_inj, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have hw0 := x.pos
  have hy (y : Fin (V/w)) : y.val * w < V :=
    ((Nat.mul_lt_mul_right hw0).mpr y.isLt).trans_eq (Nat.div_mul_cancel hw)
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hy _), ZMod.val_natCast_of_lt (hy _)] at e
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right hw0 e)⟩
theorem combine_inj_slot (p p' : T.Fine × T.Coarse)
    (hl : (T.combine p).val.lin = (T.combine p').val.lin)
    (j : Option ι)
    (ho : j = none → (T.combine p).val.offset = (T.combine p').val.offset)
    {i : ι} (hs : isSlot b i j) :
    p.1 ⟨i, j, hs⟩ = p'.1 ⟨i, j, hs⟩ ∧ p.2 ⟨i, j, hs⟩ = p'.2 ⟨i, j, hs⟩ := by
  have wf : WellFounded fun i j => b j < b i := by
    let := Preorder.lift b
    exact wellFounded_gt (α := ι)
  induction i using wf.induction with
  | h i ih =>
    have he : ((T.combine p).val * (T.coarse p.2).val).entry i j - (T.coarse p.2).val.entry i j =
        ((T.combine p').val * (T.coarse p'.2).val).entry i j - (T.coarse p'.2).val.entry i j := by
      rw [entry_mul_sub, entry_mul_sub, hl]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · by_cases hk : b i < b k
        · by_cases hkj : isSlot b k j
          · rw [coarse_entry _ _ hkj, coarse_entry _ _ hkj, (ih k hk hkj).2]
          · rw [entry_of_not_isSlot (T.coarse p.2).2 hkj,
              entry_of_not_isSlot (T.coarse p'.2).2 hkj]
        · rw [(mem_upper.mp (T.combine p').2).sub_one hk, zero_mul, zero_mul]
      · split_ifs with hj
        · rw [ho hj]
        · rfl
    apply digits_unique (T.dvd i)
    simpa only [combine_mul_coarse, entry_map, fine_entry _ _ hs,
      coarse_entry _ _ hs, map_natCast] using he
variable [NeZero V]
theorem bijective_combine : Bijective T.combine := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p p' e
    have h (s : Slot b) : p.1 s = p'.1 s ∧ p.2 s = p'.2 s :=
      T.combine_inj_slot p p' (by rw [e]) s.j (fun _ => by rw [e]) s.h
    exact Prod.ext (funext fun s => (h s).1) (funext fun s => (h s).2)
  · rw [Fintype.card_congr (upperEquiv b (ZMod V)), Fintype.card_prod]
    simp only [Fine, Coarse, Fintype.card_pi, Fintype.card_fin, ← Finset.prod_mul_distrib, ZMod.card]
    exact Finset.prod_congr rfl fun s _ => Nat.mul_div_cancel' (T.dvd _)
def pairEquiv : upper b (ZMod V) ≃ T.Fine × T.Coarse :=
  (Equiv.ofBijective _ T.bijective_combine).symm
def parts : AGL ι (ZMod V) ≃ (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse :=
  (freeOrbitEquiv fun _ _ _ h => Subtype.ext (mul_right_cancel h)).trans
    (Equiv.prodCongr (Equiv.refl _) T.pairEquiv)
theorem parts_symm (t : (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse) :
    T.parts.symm t = (T.combine t.2).val * t.1.out := rfl
theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val := by
  let g : upper b (ZMod V) := ⟨u, hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)
def tile (a : AGL ι (ZMod V)) : AGL ι ℤ :=
  T.fine (T.parts a).2.1
theorem tile_mem_upper (a : AGL ι (ZMod V)) : T.tile a ∈ upper b ℤ :=
  (T.fine _).2
theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _
theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h
theorem lin_tile_eq {a a' : AGL ι (ZMod V)} (h : a.lin = a'.lin) :
    (T.tile a).lin = (T.tile a').lin := by
  have hl : (T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin := by
    have he : a = shift (a.offset - a'.offset) * a' := AGL.ext (by simp [h]) (by simp)
    rw [he, T.combine_parts_mul (shift_mem_upper ..)]
    simp
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
  by_cases hij : isSlot b i (some j)
  · rw [tile_entry _ _ hij, tile_entry _ _ hij, (T.combine_inj_slot _ _ hl _ (by simp) hij).1]
  · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
      entry_of_not_isSlot (T.tile_mem_upper a') hij]
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a := by
  let p := (T.parts a).2
  let g' : upper b ℤ := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
  have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
    rfl
  simp only [tile, he, hx]
  rfl
theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i := by
  by_cases h : isSlot b i j
  · have := T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b := 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp
def cost (g : AGL ι ℤ) (i : ι) : ℕ :=
  (∑ k, ((g.lin.val - 1) i k).natAbs * T.w k) + (g.offset i).natAbs
theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i := by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp
def Interior (m : ι → ℕ) (t : ℕ) (a : AGL ι (ZMod V)) : Prop :=
  T.Box (fun i => t * m i) (T.tile a)
theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha
theorem interior_zero (m : ι → ℕ) (a : AGL ι (ZMod V)) : T.Interior m 0 a := by
  simpa only [Interior, zero_mul] using! T.tile_box a
theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) := by
  have h : T.Box (fun i => t * m i) (g * T.tile a) := by
    intro i j hij
    have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have := ha hij
    simp only [add_mul, one_mul] at this ⊢
    omega
  have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he, by simpa only [Interior, he]⟩
end Tiling
end AGL
def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}
theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h
theorem weaken (h : Rare A p) (hB : B ≤ A) : Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h
protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h
theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)
theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)
end Rare
namespace AGL.Tiling
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)
theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a) := by
  have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
      (y := s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push Not at ha
  obtain ⟨i, j, hij, hbad⟩ := ha
  refine ⟨⟨i, j, hij⟩, ?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega
open Matrix
structure Adequate (U H : ℕ) (m : ι → ℕ) : Prop where
  rare : Rare H (fun a => ¬ T.Interior m H a)
  cost_le : ∀ g : AGL ι ℤ, g ∈ upper b ℤ →
    (∀ i j, (g.lin.val i j).natAbs ≤ H) → (∀ i, (g.offset i).natAbs ≤ U * H) → T.cost g ≤ m
def stride (d C : ℕ) : ℕ :=
  C + C + C + d * (d+1) * 2 * (d+1)
def exponent (d C : ℕ) : ℕ :=
  stride d C * d
theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) := by
  let d := Fintype.card ι
  let H := A ^ C
  let B := A ^ stride d C
  have hB : 0 < B := Nat.pow_pos (by omega)
  have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
  rw [he] at hV ⊢
  let k i := d - blockDepth b i
  have hk i : k i ≤ d := Nat.sub_le ..
  let T : Tiling b V := {
    w := fun i => U * B ^ k i
    dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i := U * B ^ (k i - 1)
  have hw i : T.w i = v i * B := by
    have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
  let m i := (d+1) * (H * v i)
  refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
        unfold m H
        ac_rfl
      _ ≤ v i * B := by
        simp only [B, stride, pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij : b i < b j
      · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
        have hkij : k j ≤ k i - 1 := by
          have := blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
    simp [T, k, he']
theorem shift_tile (z : ι → ZMod V) (hw : ∀ i, z i ≠ 0 → T.w i = V)
    (a : AGL ι (ZMod V)) :
    ∃ y : ι → ℤ, (∀ i, z i = 0 → y i = 0) ∧ (∀ i, (y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a := by
  let o := (T.tile a).offset
  let y i := if z i = 0 then 0 else ((z i + (o i : ZMod V)).val : ℤ) - o i
  have hm : map (Int.castRingHom _) (shift y) = shift z := by
    rw [map_shift]; congr 1; funext i
    by_cases h : z i = 0 <;> simp [y, h]
  have ho (i : ι) : 0 ≤ o i ∧ o i < T.w i :=
    T.box_zero.mp (T.tile_box a) (j := none) trivial
  have hy (i : ι) : 0 ≤ o i + y i ∧ o i + y i < T.w i := by
    by_cases h : z i = 0
    · simpa [y, h] using ho i
    have := (z i + (o i : ZMod V)).val_lt
    simp only [y, if_neg h, hw i h]
    omega
  refine ⟨y, fun _ h => if_pos h, fun i => ?_, ?_⟩
  · have := Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
    have := ho i; have := hy i; omega
  · rw [← hm]
    apply T.tile_mul (shift_mem_upper ..)
    rw [T.box_zero]
    rintro i (_ | j) hij
    · simpa using hy i
    · simpa using T.box_zero.mp (T.tile_box a) hij
end AGL.Tiling
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ}
theorem int_natAbs_det_bound (M : Matrix ι ι ℤ) (h : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  rw [det_apply', ← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _
theorem int_natAbs_inv_mulVec_bound (g : GL ι ℤ) (hg : ∀ i j, (g.val i j).natAbs ≤ W)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ W) (i : ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have he : g.val.adjugate = g.val.det • g⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd : g.val.det.natAbs = 1 := Int.units_natAbs (GeneralLinearGroup.det g)
  have h : ∀ j k, ((g.val.updateCol i b) j k).natAbs ≤ W := by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have := int_natAbs_det_bound _ h
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, he, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Int.natAbs_mul, hd, one_mul] at this
  exact this
theorem AGL.coord_natAbs_le (hW : 1 ≤ W) (g : AGL ι ℤ)
    (hg : ∀ i j, (g.entry i j).natAbs ≤ W) (r : Coord ι) :
    (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have hd : 0 < Fintype.card ι := by
    cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
  have h : W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  cases r with
  | lin i j => exact (hg i (some j)).trans h
  | offset i => exact (hg i none).trans h
  | linInv i j =>
    simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
      (fun i j => hg i (some j)) (Pi.single j 1) (by
        intro k; by_cases h : k = j <;> simp [h, hW]) i
  | offsetInv i =>
    rw [coord, offset_inv, Pi.neg_apply, Int.natAbs_neg]
    exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i
namespace AGL.Tiling
def coordExponent (d C : ℕ) : ℕ :=
  d.factorial + exponent d C * d
theorem turnkey {α : Type*} [Preorder α] (b : ι → α) (C : ℕ) {A V : ℕ} [NeZero V]
    (hA : 2 ≤ A) (hV : A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate 1 (A ^ C) m ∧
      ∀ a r, ((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C := by
  obtain ⟨T, m, hm, hw, _⟩ := exists_adequate b C 1 (V := V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T, m, hm, fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
end AGL.Tiling
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Deploy ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine
open Matrix
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}
structure Short (b : ι → ℕ) (L : ℕ) (g : AGL ι ℤ) : Prop where
  upper : g ∈ AGL.upper b ℤ
  lin (i j) : (g.lin.val i j).natAbs ≤ L
  offset (i) : (g.offset i).natAbs ≤ L
lemma Short.mono {b : ι → ℕ} {g : AGL ι ℤ} {L L' : ℕ}
    (h : Short b L g) (hle : L ≤ L') : Short b L' g :=
  ⟨h.upper, fun i j => (h.lin i j).trans hle, fun i => (h.offset i).trans hle⟩
abbrev Tiles (ι : Type) [DecidableEq ι] [Fintype ι] (N : ℕ) :=
  ℕ → AGL ι (ZMod N) → AGL ι ℤ
def step (N : ℕ) : AGL ι ℤ →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.map (Int.castRingHom (ZMod N)))
def gal (N : ℕ) [NeZero N] (x : Vertex K ι) :
    GK K →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.linear.comp (x.galMod N))
def StableTile (b : ι → ℕ) (L : ℕ) (t : AGL ι (ZMod N) → AGL ι ℤ)
    (h : AGL ι (ZMod N)) : Prop :=
  ∀ g, Short b L g → t (step N g h) = g * t h
def Stable (b : ι → ℕ) (p A c : ℕ) (t : Tiles ι N) : Prop :=
  ∀ {B : ℕ}, 2 ≤ B → B ≤ A →
    Rare (2*p*B) fun h => ¬StableTile b (B^c) (t B) h
lemma Stable.mono [NeZero N] {b : ι → ℕ} {t : Tiles ι N} {c' : ℕ}
    (ht : Stable b p A c t) (hle : c' ≤ c) : Stable b p A c' t := by
  intro B hB hBA
  exact (ht hB hBA).mono fun _ hn hs => hn fun g hg =>
    hs g (hg.mono (Nat.pow_le_pow_right (by omega) hle))
open AGL.Tiling in
lemma stable_exists (b : ι → ℕ) (p c : ℕ) :
    ∃ r : ℕ, ∀ {n A : ℕ}, 2 ≤ n → 2 ≤ A →
      ∃ N : ℕ, 2 ≤ N ∧ n ∣ N ∧ N ≤ n * A^r ∧
      ∃ t : Tiles ι N, Stable b p A c t ∧
        ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((t B h).coord z).natAbs ≤ B^r := by
  let C := max c (2*p+1)
  let e := exponent (Fintype.card ι) C
  let f := coordExponent (Fintype.card ι) C
  let r := max (2*e) (2*f)
  let power (Z : ℕ) := 2 ^ (Nat.log 2 Z + 1)
  have bound {Z : ℕ} (hZ : 2 ≤ Z) : power Z ≤ Z^2 := by
    unfold power
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hZ
  refine ⟨r, ?_⟩
  intro n A hn hA
  let N := n * (power A)^e
  have hN : 2 ≤ N := hn.trans (Nat.le_mul_of_pos_right _ (by unfold power; positivity))
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, hN, dvd_mul_right .., Nat.mul_le_mul_left _
    (exp_expand (by omega) (bound hA) (le_max_left ..)), ?_⟩
  have build (B : ℕ) (hB : 2 ≤ B) (hBA : B ≤ A) :
      ∃ t : AGL ι (ZMod N) → AGL ι ℤ,
        Rare (2*p*B) (fun h => ¬StableTile b (B^c) t h) ∧
        ∀ h z, ((t h).coord z).natAbs ≤ B^r := by
    have hp : B ≤ power B := (Nat.lt_pow_succ_log_self (by decide) B).le
    have hd : (power B)^e ∣ N := by
      have he : power B ∣ power A := pow_dvd_pow _ (Nat.succ_le_succ (Nat.log_mono_right hBA))
      exact (pow_dvd_pow_of_dvd he e).trans (dvd_mul_left ..)
    obtain ⟨T, m, hm, ht⟩ := turnkey b C (hB.trans hp) hd
    refine ⟨T.tile, ?_, fun h z => (ht h z).trans
      (exp_expand (by omega) (bound hB) (le_max_right ..))⟩
    have hw (a : ℕ) (ha : a ≤ C) : B^a ≤ power B ^ C :=
      (Nat.pow_le_pow_right (by omega : 0 < B) ha).trans (Nat.pow_le_pow_left hp _)
    refine (hm.rare.weaken ((two_pow_expand (2*p) hB).trans (hw _ (le_max_right ..)))).mono ?_
    intro h hn hi
    refine hn fun g hg => ?_
    have hg' := hg.mono (hw _ (le_max_left ..))
    exact (T.step hg.upper (hm.cost_le g hg.upper hg'.lin (by simpa using hg'.offset))
      (T.interior_mono (Nat.one_le_pow _ _ (by omega)) hi)).1
  choose! t ht ht' using build
  exact ⟨t, fun {_} => ht _, fun {_} => ht' _⟩
structure Plan (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι]
    (n N : ℕ) where
  base : Vertex K ι
  dvd : n ∣ N
  tiles : Tiles ι N
  threshold : ℕ
namespace Plan
variable [NeZero N] (F : Plan K ι n N)
abbrev deck : Deck K ι n where
  H := AGL ι (ZMod N)
  decEq := Classical.typeDecidableEq _
  frame := AGL.map (ZMod.castHom F.dvd (ZMod n))
  gal := gal N F.base
  move u := step N (AGL.shift u)
  threshold := F.threshold
  tile := F.tiles
def station (x : Vertex K ι) : Station F.deck where
  P := x.P
  gal := gal N x
def cmd : AGL ι ℤ →* Cmd F.deck :=
  (MonoidHom.id _).prod (step N)
lemma frame_step (g : AGL ι ℤ) (h : AGL ι (ZMod N)) :
    F.deck.frame (step N g h) = AGL.map (Int.castRingHom _) g * F.deck.frame h := by
  let φ := ZMod.castHom F.dvd (ZMod n)
  change AGL.map φ (AGL.map (Int.castRingHom (ZMod N)) g * h) = _
  rw [map_mul, AGL.map_map,
    show φ.comp _ = Int.castRingHom (ZMod n) from Subsingleton.elim _ _]
lemma good [NeZero n] (hcard : N ^ Fintype.card (AGL.Coord ι) ≤ (n*A)^c)
    (ht : ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((F.tiles B h).coord z).natAbs ≤ B^c) :
    F.deck.Good F.base c A where
  card := AGL.card_le.trans (by rwa [ZMod.card])
  small := ht
  frame_gal := by
    intro σ h
    let φ := ZMod.castHom F.dvd (ZMod n)
    have hm : GeneralLinearGroup.map φ (F.base.galMod N σ) = F.base.galMod n σ := by
      change GeneralLinearGroup.map (φ.comp (ZHat.mod N)) (F.base.gal σ) = _
      rw [ZHat.eq_mod _ (φ.comp (ZHat.mod N))]
      rfl
    change AGL.map φ (AGL.linear (F.base.galMod N σ) * (show AGL ι (ZMod N) from h)) = _
    rw [map_mul, AGL.map_linear, hm]
  frame_move := by
    intro u h
    change F.deck.frame (step N (AGL.shift u) h) = _
    rw [frame_step, AGL.map_shift]
    rfl
  move_add := by
    intro u v
    change step N (AGL.shift (u + v)) = _
    rw [AGL.shift_add, map_mul]
end Plan
abbrev Move (ι : Type) [DecidableEq ι] [Fintype ι] := (ι → ℤ) → AGL ι ℤ
def Deploy (b : ι → ℕ) (Q : Prop) (y x : Vertex K ι) (w : Move ι) : Prop :=
  ∃ l : ℕ, ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
   ∀ {N A : ℕ} [NeZero N], 2 ≤ N → 2 ≤ A → ∃ t : ℕ, (Q → t = 0) ∧
    ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
        {d m : ℕ} {H : ℝ},
      Scale N d A c m → t ≤ m → SmallRep d ρ → budget N d A c m ≤ H →
      ∀ {n : ℕ} (F : Plan K ι n N), Stable b p A c F.tiles →
      ∀ e : Engine F.base F.deck ρ p A m H,
        e.Run l (F.station y) (F.station x) (fun a => F.cmd (w a.1))
variable {b : ι → ℕ} {Q : Prop} {x y z : Vertex K ι}
lemma scale_mono (s : Scale N d A c m) {r : ℕ} (hr : 2 ≤ r) (hle : r ≤ c) :
    Scale N d A r m :=
  ⟨s.n_ge, s.d_ge, s.a_ge, hr, (Nat.pow_le_pow_right s.one hle).trans s.m_ge⟩
lemma budget_mono (s : Scale N d A c m) {r : ℕ} (hle : r ≤ c) :
    budget N d A r m ≤ budget N d A c m := by
  have := s.log
  unfold budget
  gcongr
lemma Deploy.one : Deploy b Q x x (fun _ => 1) := by
  refine ⟨0, fun p _ => ⟨2, le_rfl, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H _ _ _ _ n F _ e
  simpa only [map_one] using e.idle (F.station x)
lemma Deploy.mul {w v : Move ι}
    (hw : Deploy b Q z y w) (hv : Deploy b Q y x v) :
    Deploy b Q z x (fun a => w a * v a) := by
  obtain ⟨l, hl⟩ := hw
  obtain ⟨r, hr⟩ := hv
  refine ⟨l+r+1, fun p hp => ?_⟩
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨c', hc', h'⟩ := hr p hp
  have he := le_max_left c c'
  have he' := le_max_right c c'
  refine ⟨_, hc.trans he, ?_⟩
  intro N A _ hN hA
  obtain ⟨t, ht, hw⟩ := h hN hA
  obtain ⟨t', ht', hv⟩ := h' hN hA
  refine ⟨max t t', (fun hQ => by rw [ht hQ, ht' hQ, max_self]), ?_⟩
  intro J _ _ ρ d m H s hm hρ hH n F hs e
  simp_rw [map_mul]
  exact Engine.Run.mul
    (hw (scale_mono s hc he) ((le_max_left ..).trans hm) hρ
      ((budget_mono s he).trans hH) F (hs.mono he) e)
    (hv (scale_mono s hc' he') ((le_max_right ..).trans hm) hρ
      ((budget_mono s he').trans hH) F (hs.mono he') e)
lemma Deploy.ready (h : Deploy b Q x x (fun a => AGL.shift a)) :
    x.Ready Q := by
  obtain ⟨l, hl⟩ := h
  apply ready_of_runs l
  intro p hp
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨r, hr⟩ := stable_exists b p c
  let C := max ((r+1)*c) ((r+1)*Fintype.card (AGL.Coord ι))
  have hc' : (r+1)*c ≤ C := le_max_left ..
  have h2 : 2 ≤ C :=
    hc.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans hc')
  have hr' : r ≤ C :=
    (Nat.le_succ r).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < c)).trans hc')
  refine ⟨C, h2, ?_⟩
  intro n A _ hn hA
  obtain ⟨N, hN, hd, hle, T, hT, htile⟩ := hr hn hA
  have : NeZero N := ⟨by omega⟩
  obtain ⟨t, ht, hw⟩ := h hN hA
  let F : Plan K ι n N := ⟨x, hd, T, t⟩
  have hb : A ≤ n*A := Nat.le_mul_of_pos_left _ (by omega)
  have hpow (d : ℕ) (hd : 1 ≤ d) : N*d*A ≤ (n*d*A)^(r+1) := calc
    _ ≤ n*A^r*d*A := by gcongr 2
    _ = n*d*A*A^r := by ring
    _ ≤ _ := by
      rw [pow_succ']
      gcongr
      exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨F.deck, F.good ?_ ?_, ht, ?_⟩
  · have h1 : N ≤ (n*A)^(r+1) := by
      have h' := hpow 1 le_rfl
      rw [mul_one, mul_one] at h'
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < A)).trans h'
    exact exp_expand (by omega) h1 (le_max_right ..)
  · intro B hB hBA h z
    exact (htile hB hBA h z).trans (Nat.pow_le_pow_right (by omega) hr')
  · intro J _ _ ρ d m s hm hρ e
    have hd := s.d_ge
    have hy := hpow d (by omega)
    have s' : Scale N d A c m :=
      ⟨hN, hd, hA, hc, s.expand hy hc'⟩
    exact hw s' hm hρ (s.pay (by positivity) (by exact_mod_cast hy) hc') F hT e
end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Erase ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Affine
open Matrix MatrixApprox Mobile.Layout
section
variable {I J : Type*} {den : ℕ}
lemma lowRank_rare_cols {k : Type*} [Field k] [Fintype J]
    (hd : 0 < den) {P : J → Prop} (h : Rare den P) {M : Matrix I J k}
    (hm : ∀ i j, ¬P j → M i j = 0) :
    LowRank ((Fintype.card J : ℝ) / den) M := by
  classical
  refine (LowRank.of_cols P hm).mono ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ)<den), mul_comm,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast h
end
namespace Plan
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    (F : Plan K ι n N)
def Supported (ρ : AGL ι ℂ →* Matrix J J ℂ) (b : ι → ℕ)
    (y x : Vertex K ι) (L : ℕ)
    (M : Matrix (F.deck.State m J) (F.deck.State m J) ℂ) : Prop :=
  ∀ a' a, blk M a' a ∈ Submodule.span ℂ
    ((fun g => ρ (relative (F.station y) (F.station x) g)) ''
      {g | Short b L g ∧ a'.1 = step N g a.1})
variable {F} {ρ : AGL ι ℂ →* Matrix J J ℂ} {b : ι → ℕ} {y x : Vertex K ι}
    {L B : ℕ} {M M₀ : Matrix (F.deck.State m J) (F.deck.State m J) ℂ}
lemma Supported.localizedBlock (h : F.Supported ρ b y x L M)
    (a' a : F.deck.H × Fin m)
    (hs : StableTile b L (F.tiles B) a.1) :
    ∃ t : ℂ, (t ≠ 0 → F.deck.center B a'.1 = F.deck.center B a.1) ∧
      blk M a' a = t • ρ (relative (F.station y) (F.station x)
        (F.tiles B a'.1 * (F.tiles B a.1)⁻¹)) := by
  let s := {g | Short b L g ∧ a'.1 = step N g a.1}
  have hm := h a' a
  rcases s.eq_empty_or_nonempty with hem|hne
  · unfold s at hem
    rw [hem, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
    exact ⟨0, by simp [hm]⟩
  have ht (g) (hg : g ∈ s) : F.tiles B a'.1 = g * F.tiles B a.1 :=
    hg.2.symm ▸ hs g hg.1
  have hcenter : F.deck.center B a'.1 = F.deck.center B a.1 := by
    obtain ⟨g, hg⟩ := hne
    let r := AGL.map (ι := ι) (Int.castRingHom (ZMod n))
    change (r (F.tiles B a'.1))⁻¹ * F.deck.frame a'.1 =
      (r (F.tiles B a.1))⁻¹ * F.deck.frame a.1
    rw [ht g hg, hg.2, frame_step, map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let T := F.tiles B a'.1 * (F.tiles B a.1)⁻¹
  have hz : blk M a' a ∈ ℂ ∙ ρ (relative (F.station y) (F.station x) T) := by
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨g, hg, rfl⟩
    have hg' : T = g := by unfold T; rw [ht g hg, mul_inv_cancel_right]
    exact Set.mem_singleton_iff.mpr (by rw [hg'])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨t, fun _ => hcenter, ht.symm⟩
lemma Supported.erase (h : F.Supported ρ b y x (B^c) M)
    (hp : 1 ≤ p) (hB : 2 ≤ B) (hBA : B ≤ A) (hs : Stable b p A c F.tiles)
    {z : ℝ}
    (hn : Near ((Fintype.card (F.deck.State m J) : ℝ) / (2*p*B)) z M₀ M) :
    ∃ N, Localized ρ (F.station y) (F.station x) B N ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / ((p:ℝ)*B)) z M₀ N := by
  classical
  let good := StableTile b (B^c) (F.tiles B)
  let L := Matrix.of fun i j => if good j.1.1 then M i j else 0
  refine ⟨L, ?_, ?_⟩
  · intro a' a
    by_cases hg : good a.1
    · rw [show blk L a' a = blk M a' a by ext; simp [blk_apply, L, hg]]
      exact h.localizedBlock _ _ hg
    · refine ⟨0, by simp, ?_⟩
      ext
      simp [blk_apply, L, hg]
  · have hl : LowRank ((Fintype.card (F.deck.State m J) : ℝ) / ↑(2*p*B)) (M - L) := by
      apply lowRank_rare_cols (by positivity) (((hs hB hBA).fst (Fin m)).fst J)
      intro i j hj
      have : good j.1.1 := not_not.mp hj
      simp [L, this]
    push_cast at hl
    refine (hn.trans_lowRank hl).mono ?_ le_rfl
    rw [mul_assoc, ← add_div, ← two_mul,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
lemma supported_aimed {g : AGL ι ℤ} (hg : Short b L g) :
    F.Supported ρ b y x L (aimed ρ (F.station y) (F.station x) m (F.cmd g)) := by
  classical
  intro a' a
  rw [aimed, blk_routed]
  split
  · subst a'
    exact Submodule.subset_span ⟨g, ⟨hg, rfl⟩, rfl⟩
  · exact Submodule.zero_mem _
end Plan
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Step ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Groups MatrixApprox Arc Curves.Continuation
open scoped Kronecker
variable {ι : Type} [DecidableEq ι] [Fintype ι]
namespace AGL
variable {S : Type} [CommRing S]
def spectator (g : AGL ι S) : ι → S := g⁻¹.offset
lemma spectator_left (f : GL ι S) (g : AGL ι S) :
    (linear f * g).spectator = g.spectator := by
  simp [spectator, ← map_inv]
def splitLeft : AGL ι S ≃ GL ι S × (ι → S) where
  toFun g := (g.lin, g.spectator)
  invFun p := (⟨p.1⁻¹, p.2⟩ : AGL ι S)⁻¹
  left_inv g := by
    apply inv_injective
    simp only [inv_inv]
    rfl
  right_inv p := by simp [spectator]
lemma eq_left_mul (f : GL ι S) (h g : AGL ι S) :
    h = linear f * g ↔ h.lin = f * g.lin ∧ h.spectator = g.spectator := by
  rw [← splitLeft.injective.eq_iff, Prod.ext_iff]
  simp [splitLeft, spectator_left]
end AGL
namespace Drive
variable {K : IntermediateField ℚ ℂ} {J : Type} [DecidableEq J] [Fintype J]
    {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}
lemma SmallRep.exists_test (h : SmallRep d ρ) (grade : ι → ℕ) :
    ∃ p, Test grade d p ∧ ∀ g, run p g = ρ (AGL.linear g) := by
  have hp (i j) : Representable glEntries d (fun g => ρ (AGL.linear g) i j) := by
    apply ((smallRep_iff.mp h).2 i j).restrict AGL.linear
    rintro (x|x|x|x)
    · exact .inr (.inr ⟨(false, _, _), fun _ => rfl⟩)
    · exact .inr (.inr ⟨(true, _, _), fun _ => rfl⟩)
    · exact .inl fun _ => rfl
    · exact .inl (fun _ => by rw [AGL.coord, ← map_inv]; rfl)
  choose P hdeg hnorm hP using hp
  let p := Matrix.of P
  have hr (g) : run p g = ρ (AGL.linear g) := by
    ext i j
    rw [run_apply]
    exact hP i j g
  exact ⟨p, ⟨hdeg, hnorm, h.card, by simp [hr], fun _ _ _ _ => by simp [hr]⟩, hr⟩
namespace Affine
structure EndpointMatch (x : Vertex K ι) (src : Arc.Endpoint ι) : Prop where
  period : src.period 1 = x.P
  orient (σ : GK K) (N : ℕ) [NeZero N] : src.orient σ N = x.galMod N σ
structure Fits (b : ι → ℕ) (y x : Vertex K ι) (t : Transition ι) : Prop where
  field : t.K ≤ K
  valid : t.valid 1
  src : EndpointMatch x t.src
  dst : EndpointMatch y t.dst
  delta : (t.delta : ℂ) ∈ t.K
  upper : ∀ g ∈ t.moves 1, g.val.BlockUnitriangular b
variable {n N m : ℕ} [NeZero N]
    {x y : Vertex K ι} {t : Transition ι} {b : ι → ℕ}
    (F : Plan K ι n N)
lemma EndpointMatch.orient_one {src : Arc.Endpoint ι} (h : EndpointMatch x src) :
    src.orient 1 N = 1 := by simpa using h.orient 1 N
lemma Fits.step_iff (ht : Fits b y x t) (g : GL ι ℤ) (u' u : AGL ι (ZMod N)) :
    u' = step N (AGL.linear g) u ↔
      u'.lin = t.step 1 N g * u.lin ∧ u'.spectator = u.spectator := by
  change u' = AGL.map (Int.castRingHom _) (AGL.linear g) * u ↔ _
  rw [AGL.map_linear, AGL.eq_left_mul]
  simp [Transition.step, ht.src.orient_one, ht.dst.orient_one]
lemma Fits.relative_eq (ht : Fits b y x t) (g : GL ι ℤ) :
    relative (F.station y) (F.station x) (AGL.linear g) = AGL.linear (t.dR 1 g) := by
  rw [relative, AGL.map_linear, Transition.dR, ht.src.period, ht.dst.period,
    map_mul, map_mul, map_inv]
  rfl
def Plan.split :
    F.deck.State m J ≃ Index ι N J m × (ι → ZMod N) :=
  (prodRightComm ..).trans <|
  (Equiv.prodCongr
    ((Equiv.prodCongr AGL.splitLeft (.refl _)).trans (prodRightComm ..))
    (.refl _)).trans (prodRightComm ..)
def Plan.lift {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S) :
    Matrix (F.deck.State m J) (F.deck.State m J) S :=
  withSpectator F.split M
omit [DecidableEq J] [Fintype J] in
lemma Plan.lift_apply {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S)
    (u' : AGL ι (ZMod N)) (b' j') (u : AGL ι (ZMod N)) (b j) :
    F.lift M ((u', b'), j') ((u, b), j) =
      if u'.spectator = u.spectator then M ((u'.lin, j'), b') ((u.lin, j), b) else 0 :=
  withSpectator_apply ..
namespace Fits
variable {p : Poly ι J}
lemma lift_simultaneous (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    (g : GL ι ℤ) :
    F.lift (simultaneous t 1 N p g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      aimed ρ (F.station y) (F.station x) m (F.cmd (AGL.linear g)) := by
  classical
  apply Matrix.ext
  rintro ⟨⟨u', r'⟩, j'⟩ ⟨⟨u, r⟩, j⟩
  rw [Plan.lift_apply, aimed_apply]
  change _ = if u' = step N (AGL.linear g) u ∧ r' = r then
    ρ (relative (F.station y) (F.station x) (AGL.linear g)) j' j else 0
  rw [ht.relative_eq]
  simp only [kroneckerMap_apply, simultaneous, of_apply, one_apply, ht.step_iff, hp]
  split_ifs <;> simp_all
lemma lift_support (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    {s S : ℕ} (hs : s ≤ S) {M : Matrix (Index ι N J m) (Index ι N J m) ℂ}
    (h : M ∈ allowed m m
      (simultaneous t 1 N p '' {g | g ∈ t.moves 1 ∧ IsSmall s g})) :
    F.Supported ρ b y x S (F.lift M) := by
  rintro ⟨(u' : AGL ι _), r'⟩ ⟨(u : AGL ι _), r⟩
  by_cases hu : u'.spectator = u.spectator
  · have he : Mobile.Layout.blk (F.lift M) (u', r') (u, r) =
        M.submatrix (fun j => ((u'.lin, j), r')) (fun j => ((u.lin, j), r)) := by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, if_pos hu]
      rfl
    rw [he]
    refine Submodule.span_mono ?_ (allowed_register h _ _ _ _)
    rintro _ ⟨g, ⟨⟨hg, hg'⟩, he⟩, rfl⟩
    refine ⟨AGL.linear g, ⟨⟨?_, ?_, ?_⟩, (ht.step_iff ..).mpr ⟨he, hu⟩⟩, ?_⟩
    · exact ht.upper g hg
    · exact fun i j => (hg' (false,i,j)).trans hs
    · simp
    · simp only [hp, ht.relative_eq]
  · rw [show Mobile.Layout.blk (F.lift M) (u', r') (u, r) = 0 by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, if_neg hu]
      rfl]
    exact Submodule.zero_mem _
variable {k c a : ℕ} {h h' : Hol ι}
lemma lift_square_covariant (ht : Fits b y x t)
    (R : Realization t h h' k c N a m) (hh : Light t c h) (hh' : Light t c h') :
    Covariant (F.station y) (F.station x) (F.lift (R.square p)) := by
  rintro σ ⟨⟨(u' : AGL ι _), r'⟩, j'⟩ ⟨⟨(u : AGL ι _), r⟩, j⟩
  change _ = F.lift (R.square p) ((AGL.linear (y.galMod N σ) * u', r'), j')
    ((AGL.linear (x.galMod N σ) * u, r), j)
  rw [Plan.lift_apply, Plan.lift_apply, AGL.spectator_left, AGL.spectator_left]
  split
  · rw [AGL.lin_mul, AGL.lin_mul, AGL.lin_linear, AGL.lin_linear,
      ← ht.src.orient, ← ht.dst.orient]
    exact congrFun (congrFun
      (R.square_invariant (p := p) hh hh' ht.delta ⟨σ, GK_antitone ht.field σ.property⟩)
      ((u'.lin, j'), r')) ((u.lin, j), r)
  · exact map_zero _
end Fits
end Affine
end Drive
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Fixed ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Affine
open Matrix MatrixApprox
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    {b : ι → ℕ} {Q : Prop} {x y : Vertex K ι}
structure Fixed (x : Vertex K ι) (v : ι → ℤ) : Prop where
  dR : x.P.val *ᵥ (fun i => (v i : ℂ)) = fun i => (v i : ℂ)
  gal (N : ℕ) [NeZero N] (σ : GK K) :
    (x.galMod N σ).val *ᵥ (fun i => (v i : ZMod N)) = fun i => (v i : ZMod N)
variable {v : ι → ℤ}
lemma Fixed.smul (h : Fixed x v) (z : ℤ) : Fixed x (z • v) := by
  have e (R : Type) [CommRing R] : (fun i => ((z • v) i : R)) = z • (fun i => (v i : R)) := by
    ext
    simp
  exact ⟨by rw [e, mulVec_smul, h.dR], fun N _ σ => by rw [e, mulVec_smul, h.gal]⟩
lemma Fixed.shift_dR (h : Fixed x v) :
    x.dR (AGL.shift v) = AGL.map (Int.castRingHom _) (AGL.shift v) := by
  rw [Vertex.dR_shift, h.dR, AGL.map_shift]
  rfl
lemma Fixed.shift_step (h : Fixed x v) (σ : GK K) (u : AGL ι (ZMod N)) :
    step N (AGL.shift v) (Affine.gal N x σ u) = Affine.gal N x σ (step N (AGL.shift v) u) := by
  let g := AGL.linear (x.galMod N σ)
  let f := AGL.map (Int.castRingHom (ZMod N)) (AGL.shift v)
  change f * (g * u) = g * (f * u)
  have he : g * f * g⁻¹ = f := by
    unfold f g
    rw [AGL.map_shift, AGL.conj_shift, AGL.lin_linear]
    exact congrArg AGL.shift (h.gal N σ)
  rw [← mul_assoc, ← mul_assoc, (mul_inv_eq_iff_eq_mul.mp he)]
variable {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}
lemma Fixed.exact_gate (h : Fixed x v)
    (F : Plan K ι n N)
    (hρ : SmallRep d ρ) {H : ℝ}
    (hs : MatSmall H (ρ (x.dR (AGL.shift v)))) :
    ∃ M : Matrix (F.deck.State m J) (F.deck.State m J) qbar,
      M.map qbar.val = aimed ρ (F.station x) (F.station x) m (F.cmd (AGL.shift v)) ∧
      Covariant (F.station x) (F.station x) M ∧
      ∀ (w : Arith.Emb qbar) i j, w.abv (M i j) ≤ Real.exp (w.arch H) := by
  classical
  let g := AGL.shift v
  obtain ⟨r, hr⟩ := hρ.integral g
  rw [← h.shift_dR] at hr
  let M : Matrix (F.deck.State m J) (F.deck.State m J) qbar :=
    Matrix.of fun ((h', b'), j') ((h, b), j) =>
      if h' = (F.cmd g).2 h ∧ b' = b then (r j' j : qbar) else 0
  refine ⟨M, ?_, ?_, ?_⟩
  · apply Matrix.ext
    rintro ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    rw [aimed_apply]
    simp only [M, of_apply, map_apply]
    split
    · rw [map_intCast]
      exact congrFun (congrFun hr j') j
    · exact map_zero _
  · rintro σ ⟨⟨u', b'⟩, j'⟩ ⟨⟨u, b⟩, j⟩
    let G : Equiv.Perm F.deck.H := Affine.gal N x σ
    change _ = M ((G u', b'), j') ((G u, b), j)
    simp only [M, of_apply, apply_ite (σ : GQ), map_intCast, map_zero]
    refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
    have he : (F.cmd g).2 (G u) = G ((F.cmd g).2 u) := h.shift_step σ u
    rw [he]
    exact G.injective.eq_iff.symm
  · rintro w ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    simp only [M, of_apply]
    split
    · apply w.abv_intCast_le
      rw [← Complex.norm_intCast]
      rw [← hr] at hs
      exact hs j' j
    · rw [map_zero]; positivity
lemma short_shift (b : ι → ℕ) {L : ℕ} (hL : 1 ≤ L) (hv : ∀ i, (v i).natAbs ≤ L) :
    Short b L (AGL.shift v) := by
  refine ⟨AGL.shift_mem_upper .., ?_, hv⟩
  intro i j
  by_cases h : i = j <;> simp [one_apply, h, hL]
lemma Fixed.deploy (hv : Fixed x v) (i : ι) :
    Deploy b Q x x (fun a => AGL.shift (a i • v)) := by
  obtain ⟨t, ht⟩ := (Set.finite_range (fun i => (v i).natAbs)).bddAbove
  have bound {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) (j : ι) :
      ((z • v) j).natAbs ≤ t * B := by
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (ht (Set.mem_range_self j)) hz
  refine ⟨1, fun p hp => ⟨t+2, by omega, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H s _ hρ _ n F stable e
  have size (a : Cube ι A) : MatSmall ((m:ℝ)-1) (ρ (x.dR (AGL.shift (a.1 i • v)))) := by
    rw [(hv.smul _).shift_dR, AGL.map_shift]
    refine (hρ.bound_shift (by positivity) ?_).mono (s.shift_room le_rfl le_rfl)
    intro j
    rw [Function.comp_apply, Int.coe_castRingHom, Complex.norm_intCast,
      ← Int.cast_abs, ← Nat.cast_natAbs]
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast bound (a.2 i) j
  choose M mapM cov htM using (fun a => (hv.smul _).exact_gate (m := m) F hρ (size a))
  refine e.atom M cov ?_ size ?_ ?_
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    exact ⟨_, (Arith.Emb.Budget.arch (sub_nonneg.mpr hm)).mono
      ((sub_le_self _ zero_le_one).trans e.cost), fun w a => htM a w⟩
  · intro a
    rw [mapM, sub_self]
    exact MatSmall.zero
  · intro a B hB hBA ha
    rw [mapM]
    have hs : Short b (B^(t+2)) (AGL.shift (a.1 i • v)) := by
      refine short_shift _ (Nat.one_le_pow _ _ (by omega)) fun j => ?_
      exact (bound (ha i) j).trans ((two_pow_expand t hB).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (Plan.supported_aimed hs).erase hp hB hBA stable
      ((Near.refl _ _).mono (by positivity) le_rfl)
lemma Deploy.shift_add {w u : (ι → ℤ) → ι → ℤ}
    (hw : Deploy b Q x x (fun a => AGL.shift (w a)))
    (hu : Deploy b Q x x (fun a => AGL.shift (u a))) :
    Deploy b Q x x (fun a => AGL.shift (w a + u a)) := by
  simp_rw [AGL.shift_add]
  exact hw.mul hu
def directions (b : ι → ℕ) (Q : Prop) (x : Vertex K ι) : Submodule ℤ (ι → ℤ) where
  carrier := {v | ∀ (i : ι) (z : ℤ), Deploy b Q x x (fun a => AGL.shift (a i • z • v))}
  zero_mem' := by
    intro i z
    simp only [smul_zero, AGL.shift_zero]
    exact Deploy.one
  add_mem' := by
    intro v w hv hw i z
    simp_rw [smul_add]
    exact Deploy.shift_add (hv i z) (hw i z)
  smul_mem' := by
    intro c v hv i z
    simpa only [mul_smul] using hv i (z*c)
lemma Fixed.direction (hv : Fixed x v) :
    v ∈ directions b Q x :=
  fun i z => (hv.smul z).deploy i
lemma direction_transport {g : GL ι ℤ}
    (hf : Deploy b Q y x (fun _ => AGL.linear g))
    (hr : Deploy b Q x y (fun _ => AGL.linear g⁻¹))
    (hv : v ∈ directions b Q x) :
    g.val *ᵥ v ∈ directions b Q y := by
  intro i z
  simpa only [map_inv, AGL.conj_shift, AGL.lin_linear, mulVec_smul] using
    (hf.mul (hv i z)).mul hr
lemma ready_of_directions (h : directions b Q x = ⊤) : x.Ready Q := by
  apply Deploy.ready (b := b)
  have aux (s : Finset ι) :
      Deploy b Q x x (fun a => AGL.shift (∑ i ∈ s, Pi.single i (a i))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty, AGL.shift_zero]
      exact Deploy.one
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Deploy.shift_add (w := fun a => Pi.single i (a i)) ?_ ih
      have he : Pi.single i 1 ∈ directions b Q x := by rw [h]; trivial
      simpa only [one_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using he i 1
  simpa only [Finset.univ_sum_single] using aux Finset.univ
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Primitive ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox Arc
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {J : Type} [DecidableEq J] [Fintype J]
    {N A d m c C : ℕ} {t : Transition ι}
namespace Scale
variable (s : Scale N d A C m)
include s
lemma d_base : d ≤ N*d*A :=
  (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) s.n_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))
lemma n_base : N ≤ N*d*A :=
  (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))
lemma arc_size {q : ℕ} (hc : (q+1)*c + 1 ≤ C) : (N*(q*A))^c * d ≤ m := by
  have hy : N*(q*A) ≤ (N*d*A)^(q+1) := by
    rw [mul_left_comm]
    refine le_trans ?_ (two_pow_expand q s.two)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)))
  refine le_trans ?_ ((Nat.pow_le_pow_right s.one hc).trans s.m_ge)
  rw [pow_succ, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hy _) s.d_base
omit [DecidableEq J] in
lemma arc_dim [NeZero N] (hj : (Fintype.card J : ℝ) ≤ Real.exp d)
    (hc : Fintype.card ι * Fintype.card ι + c ≤ C)
    {l : ℕ} (hl : l ≤ c * m) :
    logIndex ι N J l ≤ m := by
  let h := Fintype.card (Sheet ι N)
  have hN : N ≤ N*A :=
    Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge)
  have hb := s.n_ge.trans hN
  have hh : h * c ≤ (N*A)^C := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N*A) hc)
    rw [pow_add]
    exact Nat.mul_le_mul ((card_sheet_le ..).trans (Nat.pow_le_pow_left hN _))
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
  have hd := s.dim hh hj
  simp only [logIndex, Index, Fintype.card_prod, Fintype.card_fin]
  change Real.log (↑(h * Fintype.card J * l : ℕ)) ≤ _
  rcases Nat.eq_zero_or_pos (h * Fintype.card J * l) with h0 | h0
  · simp [h0]
  refine le_trans (Real.log_le_log (by positivity) ?_)
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hd)
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ hl).trans_eq (by ring))
omit s in
def jetFee (c : ℕ) : ℝ := (1+1+c) + (c + c*c*2)
lemma arc_jet {l : ℕ} (hl : l ≤ c*m) :
    jetCost c d l ≤ jetFee c * m * Real.log ((N:ℝ)*d*A) := by
  let L := Real.log ((N:ℝ)*d*A)
  have hd := s.d_ge
  have hlog : 1 + Real.log d ≤ 2*L := by
    rw [two_mul]
    exact add_le_add s.log (Real.log_le_log (by positivity) (by exact_mod_cast s.d_base))
  have hm := s.degree
  have hd' : (d:ℝ) ≤ m*L :=
    (Nat.cast_le.mpr (by omega : d ≤ m)).trans (le_mul_of_one_le_right (by positivity) s.log)
  have hl' : (l:ℝ) ≤ c*m := by exact_mod_cast hl
  have := Real.log_natCast_nonneg d
  unfold jetCost jetFee
  calc
    _ ≤ (m*L + m*L + c*m*L) + ((m*L)*c + c*(c*m)*(2*L)) := by
      have := hl'.trans (le_mul_of_one_le_right (by positivity) s.log)
      have : 1 ≤ L := s.log
      gcongr
    _ = _ := by unfold L; ring
omit s in
def arcFee (c : ℕ) (t : Transition ι) : ℝ :=
  2 * jetFee c + c + 3 + (1 + Arith.height t.delta)
lemma arc_height [NeZero N] (hc : 2 ≤ c)
    (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    (hfee : arcFee c t ≤ C) {p : Poly ι J} {h h' : Hol ι} {k a : ℕ}
    (R : Realization t h h' k c N a m)
    (hh : Light t c h) (hh' : Light t c h') (hp : Test t.grade d p) :
    SmallHeight (budget N d A C m) (R.square p) := by
  refine (R.square_height hh hh' hp).mono ?_
  let L := Real.log ((N:ℝ)*d*A)
  have hn := s.n_ge
  have hm : m ≤ c*m := Nat.le_mul_of_pos_left _ (by omega)
  have hlog : Real.log N ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast s.n_base)
  let w := 1 + Arith.height t.delta
  have hw : 0 ≤ w := add_nonneg zero_le_one (Arith.height_nonneg _)
  have hml : (m:ℝ) ≤ m*L := le_mul_of_one_le_right (by positivity) s.log
  calc
    _ ≤ jetFee c * m * L + c * m * L + m*L + jetFee c * m * L + m*L +
        w * (m*L) + m*L :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (s.arc_jet hm) (mul_le_mul_of_nonneg_left hlog (by positivity)))
        ((s.arc_dim hp.card hdim hm).trans hml)) (s.arc_jet R.le))
        ((s.arc_dim hp.card hdim R.le).trans hml))
        (mul_le_mul_of_nonneg_left hml hw))
        ((s.arc_dim hp.card hdim R.le).trans hml)
    _ = arcFee c t * m * L := by unfold arcFee w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity))
      (zero_le_one.trans s.log)
end Scale
namespace Affine
variable {K : IntermediateField ℚ ℂ} {x y : Vertex K ι}
    {b : ι → ℕ} {n k q : ℕ}
section
variable [NeZero N]
omit [DecidableEq J] [Fintype J] in
lemma Plan.map_lift (F : Plan K ι n N)
    (M : Matrix (Index ι N J m) (Index ι N J m) qbar) :
    (F.lift M).map qbar.val = F.lift (M.map qbar.val) :=
  withSpectator_map _ _ _ (map_zero _)
lemma Fits.localized (ht : Fits b y x t)
    (s : Scale N d A C m) (hk : 1 ≤ k)
    (hq : 2*k ≤ q) (hu : k + (2 + ‖emb 1 t.delta‖) ≤ q)
    (hc : (q+1)*c + 1 ≤ C) (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    {h h' : Hol ι} (R : Realization t h h' k c N (q*A) m)
    {p : Poly ι J} (hp : Test t.grade d p)
    {ρ : AGL ι ℂ →* Matrix J J ℂ}
    (hr : ∀ g, run p g = ρ (AGL.linear g))
    {F : Plan K ι n N} (hs : Stable b k A C F.tiles)
    {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) :
    ∃ L, Localized ρ (F.station y) (F.station x) B L ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / (k*B))
        (-((k:ℝ)*B*m)) ((F.lift (R.square p)).map qbar.val) L := by
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hb : 2 ≤ q*B := hB.trans (Nat.le_mul_of_pos_left _ (by omega))
  let u := ‖emb 1 t.delta‖
  have hu0 : 0 ≤ u := norm_nonneg _
  obtain ⟨L, hL, hn⟩ := R.square_loc hp hd (s.arc_size hc) 1 ht.valid hb
    (Nat.mul_le_mul_left q hBA) hu0
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : (q*B)^c ≤ B^C :=
    exp_expand (by omega) (two_pow_expand q hB) (by omega)
  rw [Plan.map_lift]
  refine (ht.lift_support F hr he hL).erase hk hB hBA hs ?_
  apply withSpectator_loc
  refine hn.mono ?_ ?_
  · push_cast
    gcongr
    exact_mod_cast hq
  · push_cast
    have hL' := s.arc_dim hp.card hdim R.le
    have hw : 2 + u ≤ (q:ℝ)*B - k*B := by
      rw [← sub_mul]
      exact (le_mul_of_one_le_right (show 0 ≤ 2+u by positivity)
        (show (1:ℝ) ≤ B by exact_mod_cast show 1 ≤ B by omega)).trans
        (mul_le_mul_of_nonneg_right (le_sub_comm.mpr (by linarith only [hu])) (by positivity))
    linarith only [hL', mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)]
end
variable {Q : Prop}
open Filter in
theorem Fits.deploy (ht : Fits b y x t) (hav : Available t Q) :
    Deploy b Q y x (fun _ => AGL.linear t.target) := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨c, h, h', hc, hh, hh', hR⟩ := hav k
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((k:ℝ) + (2 + ‖emb 1 t.delta‖))
  let q := max (2*k) q₀
  have hq : 2*k ≤ q := le_max_left ..
  have hu := hq₀.le.trans (Nat.cast_le.mpr (le_max_right (2*k) q₀))
  have hq1 : 1 ≤ q := by omega
  let g := AGL.linear (t.dR 1 t.target)
  obtain ⟨r, hr⟩ := (Set.finite_range fun z => ‖g.coord z‖).bddAbove
  obtain ⟨f, hf⟩ := exists_nat_gt r
  have hgb (z) : ‖g.coord z‖ ≤ Real.exp f :=
    ((hr (Set.mem_range_self z)).trans hf.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  obtain ⟨fee, hfee⟩ := exists_nat_gt (Scale.arcFee c t)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((q+1)*c + 1),
    eventually_ge_atTop (Fintype.card ι * Fintype.card ι + c),
    eventually_ge_atTop (f+2), eventually_ge_atTop fee]
    with C h2 hC hdC hfC hfeeC
  refine ⟨h2, ?_⟩
  intro N A _ hN hA
  have ha : 2 ≤ q*A := hA.trans (Nat.le_mul_of_pos_left _ hq1)
  obtain ⟨t₀, ht₀, hR'⟩ := hR hN ha
  refine ⟨t₀, ht₀, ?_⟩
  intro J _ _ ρ d m H s hm₀ hρ hH n F hs e
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hm := s.arc_size hC
  obtain ⟨R⟩ := hR' ((Nat.le_mul_of_pos_right _ hd).trans hm) hm₀
  obtain ⟨p, hp, hp'⟩ := hρ.exists_test t.grade
  refine e.atom (fun _ => F.lift (R.square p)) (fun _ => ht.lift_square_covariant F R hh hh')
    ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((s.arc_height hc hdC (hfee.le.trans (Nat.cast_le.mpr hfeeC)) R hh hh' hp).mono hH).const
  · intro
    change MatSmall _ (ρ (relative _ _ (AGL.linear t.target)))
    rw [ht.relative_eq]
    refine (hρ.bound (by positivity) hgb).mono (le_trans ?_ (s.shift_room le_rfl hfC))
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast show 1 ≤ A by omega)
  · intro
    rw [Plan.map_lift, ← ht.lift_simultaneous F hp']
    exact withSpectator_ref _ (R.square_ref hp hd hm ht.valid ha)
  · exact fun _ _ hB hBA _ => ht.localized s hk hq hu hC hdC R hp hp' hs hB hBA
theorem ready_of_arcs {I : Type*} (f r : I → Transition ι)
    (hf : ∀ i, Fits b y x (f i) ∧ Available (f i) Q)
    (hr : ∀ i, Fits b x y (r i) ∧ Available (r i) Q)
    (hinv : ∀ i, (r i).target = (f i).target⁻¹)
    {v : ι → ℤ} (hv : Fixed x v)
    (span : Submodule.span ℤ (Set.range fun i => (f i).target.val *ᵥ v) = ⊤) :
    y.Ready Q := by
  apply ready_of_directions (b := b)
  apply top_unique
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact direction_transport ((hf i).1.deploy (hf i).2)
    (by rw [← hinv]; exact (hr i).1.deploy (hr i).2) hv.direction
end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Cyclic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Curves Matrix Curves.Series
variable (α : Type) [Finite α] [DecidableEq α]
def nilVec (n : ℕ) : Word α n → ℤ :=
  (1 : TWords ℤ α n).coeff
omit [Finite α] [DecidableEq α] in
lemma nilVec_cast (n : ℕ) (R : Type) [CommRing R] :
    (fun i => (nilVec α n i : R)) = (1 : TWords R α n).coeff := by
  ext i
  simp [nilVec]
namespace Family
variable {α} {k V : Type} [Field k] {L : Line k} {A : Cover L}
variable (F : Family A α V) (n : ℕ) (v : V)
lemma span (x y : A.Pt (F.ι v)) :
    Submodule.span ℤ (Set.range fun q : πpath x y =>
      (F.transport n v q).val *ᵥ nilVec α n) = ⊤ := by
  simp only [transport, PathBasis.transportGL_same, nilVec, leftMatrix_mulVec, mul_one]
  exact (F.b v).span_betti_coeff ..
lemma o_fixed [ProGalois] (v' : V) (τ : GQ)
    (h : ∀ r, liftGQ τ (F.ι v r) = F.ι v' r) (m : ℕ) [NeZero m] :
    (F.o n v v' τ F.a m).val *ᵥ (fun i => (nilVec α n i : ZMod m)) =
      fun i => (nilVec α n i : ZMod m) := by
  rw [nilVec_cast, o]
  simpa using (F.b v).mod_galMatrix_proBetti n (F.b v') m (.refl (F.a.conj_extend h))
lemma p_fixed [Curves.Perfect] [CurveTopo] :
    (F.p n v F.a).val *ᵥ (fun i => (nilVec α n i : ℂ)) =
      fun i => (nilVec α n i : ℂ) := by
  rw [nilVec_cast, p]
  let : IsAnalyticCurve (A.Pt (F.ι v)) := analyticCurve
  simpa [regularHolonomy] using (F.b v).compGL_betti F.basis n (.refl (F.a.extend (F.ι v)))
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Path ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Path
open Curves Arc Matrix
variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))
def family (h : Dense (K : Set ℂ)) : Family A α Unit where
  H := K
  f := RingHom.id _
  σ _ := algebraMap K ℂ
  ι _ := algebraMap K ℂ
  restrict _ _ := rfl
  dense :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp
      h.denseRange_val (Homeomorph.funUnique Unit ℂ).symm.continuous
  ω := F.ω
  basis := F.basis
  b _ := F.b
  a := F.x
variable [Finite α] [DecidableEq α] (n : ℕ)
def vertex (z : Sol (RingHom.id K) A) := ({ F with y := z }).vertex n
def endpoint (z : Sol (RingHom.id K) A) : Endpoint (Word α n) where
  period _ := (family F h).p n () z
  orient τ := (family F h).o n () () τ z
variable [NumberField K]
lemma endpointMatch [ProGalois] (z) :
    Affine.EndpointMatch (vertex F n z) (endpoint F h n z) where
  period := rfl
  orient τ m _ :=
    congrArg (GeneralLinearGroup.map (ZHat.mod m)) (F.b.gal_apply n F.x z τ (galRes_liftGQ _)).symm
variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))
def transition : Transition (Word α n) where
  K := K
  valid τ := τ ∈ GK K
  grade := revLen
  src := endpoint F h n x
  dst := endpoint F h n y
  delta := inclQbar K (A.z x) - inclQbar K (A.z y)
  target := (family F h).transport n () p
  moves _ := {g | g.val.BlockUnitriangular revLen}
lemma fits [ProGalois] :
    Affine.Fits revLen (vertex F n y) (vertex F n x) (transition F h n x y p) where
  field := le_rfl
  valid := (GK K).one_mem
  src := endpointMatch F h n x
  dst := endpointMatch F h n y
  delta := K.sub_mem (A.z x).property (A.z y).property
  upper _ := id
def route : (family F h).Route (transition F h n x y p) where
  x := x
  y := y
  γ _ := p
  r := (inclQbar K).toRingHom
  mem e := (e : K).property
  delta := rfl
  grade := rfl
  low _ := ()
  commute hv e := congrArg Subtype.val ((mem_GK_iff_incl K).mp hv e)
  high := ()
  valid g := g.property
  low_gk _ := rfl
  src _ := ⟨rfl, fun _ _ => rfl⟩
  dst _ := ⟨rfl, fun _ _ => rfl⟩
  target := rfl
  moves _ q := (family F h).transport_tri q n
open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo]
include h
lemma fixed : Affine.Fixed (vertex F n F.x) (nilVec α n) where
  dR := (family F h).p_fixed n ()
  gal m _ τ := by
    rw [← (endpointMatch F h n F.x).orient τ m]
    have hg : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
    exact (family F h).o_fixed n () () τ
      (fun e => (galRes_mem_GK K).mp hg _ e.property) m
variable [FrameSheets] [WindowKit]
theorem ready {Q : Prop} (hT : HasTransfer Q) (hc : ContinuationClaim) :
    (F.vertex n).Ready Q :=
  Affine.ready_of_arcs (b := revLen)
    (transition F h n F.x F.y)
    (fun q => transition F h n F.y F.x q.symm)
    (fun q => ⟨fits .., (route F h n F.x F.y q).available hT hc⟩)
    (fun q => ⟨fits .., (route F h n F.y F.x q.symm).available hT hc⟩)
    (fun q => (family F h).transport_symm q n)
    (fixed F h n)
    ((family F h).span n () F.xc F.yc)
omit h
theorem assemblyStepReadyQual (hT : HasTransferQual) (hc : ContinuationClaim) :
    CoverReadyQual where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc
theorem assemblyStepReadyQuant (hT : HasTransferQuant) (hc : ContinuationClaim) :
    CoverReadyQuant where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc
end OAI.NumberTheory.Transcendence.Drive.Path
end
end
end


theorem OMAFold.N74e6beecc8fd.sol_H2 : OMAFold.N74e6beecc8fd.H2 := by
  intro hCT hP hPG hFS hWK hTQ hCC
  haveI := hCT; haveI := hP; haveI := hPG; haveI := hFS; haveI := hWK
  exact OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual hTQ hCC
end


theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H2_R1.H4 := OMAFold.N74e6beecc8fd.main OMAFold.N74e6beecc8fd.sol_H1 OMAFold.N74e6beecc8fd.sol_H2
