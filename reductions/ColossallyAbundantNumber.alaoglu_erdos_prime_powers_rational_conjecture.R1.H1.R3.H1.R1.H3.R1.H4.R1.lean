import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.Shift ===
section
section
open Matrix
namespace OAI.NumberTheory.Transcendence
variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}
public def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0
public def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0
public def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0
theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne
theorem ShiftGE.down [Zero R] (h : ShiftGE d e a M) (hle : b ≤ a) :
    ShiftGE d e b M := fun _ _ hij => h (hij.trans_le hle)
namespace ShiftGE
protected theorem zero [Zero R] : ShiftGE d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftGE d e a M) (s : S) : ShiftGE d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftGE d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftGE d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    ShiftGE d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftGE
namespace ShiftHomog
protected theorem zero [Zero R] : ShiftHomog d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftHomog d e a M) (s : S) : ShiftHomog d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftHomog d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftHomog d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f 0 N) :
    ShiftHomog d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e 0 M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftHomog
theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl
theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, if_neg hij]
theorem ShiftHomog.part_eq [Zero R] (h : ShiftHomog d e a M) :
    shiftPart d e a M = M := by
  ext i j
  rw [shiftPart_apply]
  split
  · rfl
  · exact (h ‹_›).symm
theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, if_pos eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'
theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp
theorem ShiftGE.part_zero [Zero R] (h : ShiftGE d e b M) (hab : a < b) :
    shiftPart d e a M = 0 := by
  ext i j
  rw [shiftPart_apply]
  split
  · exact h (by omega)
  · rfl
theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [if_neg hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [if_pos heq, if_pos (by omega)]
    · rw [if_neg hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm
protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)
protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _
protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge
@[simp]
theorem shiftPart_zero_one [DecidableEq m] [Zero R] [One R] :
    shiftPart d d 0 (1 : Matrix m m R) = 1 := ShiftHomog.one.part_eq
section
variable [DecidableEq m] [Fintype m] {A : Matrix m m R}
theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp only [Nat.cast_add, Nat.cast_one]; omega))
end
theorem shiftGE_zero_iff [Zero R] (A : Matrix m m R) :
    ShiftGE d d 0 A ↔ A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
  constructor
  · exact fun h i j hij => h (sub_neg.mpr hij)
  · exact fun h i j hij => h (show d i < d j from sub_neg.mp hij)
protected theorem ShiftGE.inv [DecidableEq m] [Fintype m] [CommRing R] {A : GL m R}
    (h : ShiftGE d d 0 A.val) : ShiftGE d d 0 (A⁻¹).val := by
  let := A.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv, shiftGE_zero_iff]
  exact blockTriangular_inv_of_blockTriangular ((shiftGE_zero_iff _).mp h)
public def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]
theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl
public def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0
namespace TriDeg
variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}
theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), if_neg]
  rintro rfl
  omega
theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [if_neg]; rintro rfl; omega
theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, if_pos (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [if_neg (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)
theorem map [Field S] (h : TriDeg d x A) (σ : R →+* S) :
    TriDeg d (σ x) (A.map σ) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, apply_ite σ, map_zero, map_zpow₀]
protected theorem one : TriDeg d 1 (1 : Matrix m m R) :=
  fun i j _ => by simp [Matrix.one_apply]
protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..
theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part
variable [Fintype m]
theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal
theorem part_val {x : Rˣ} (h : TriDeg d x.val A) :
    shiftPart d d 0 A = (gradeUnit d x).val := by
  rw [h.part, gradeUnit_val]
  simp
theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]
theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent
theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit
protected theorem inv {A : GL m R} (h : TriDeg d x A.val) (hx : x ≠ 0) :
    TriDeg d (x⁻¹) (A⁻¹).val := by
  refine mk h.ge.inv ?_
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A.val at h
  have hp := h.ge.part_mul h.ge.inv
  rw [add_zero, Units.mul_inv, shiftPart_zero_one, h.part_val] at hp
  have he := congrArg ((gradeUnit d u)⁻¹.val * ·) hp
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one, ← map_inv] at he
  rw [← he, gradeUnit_val]
  simp [u]
end TriDeg
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs ===
section
section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence.MixedTate
public structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext_iff {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n} : Eq.{1} x y ↔ Eq.{1} x.deg y.deg ∧ Eq.{1} x.P y.P := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n} : Eq.{1} x.deg y.deg → Eq.{1} x.P y.P → Eq.{1} x y := by cases x; cases y; intros; simp_all
namespace TMatrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩
@[simp]
lemma ofMatrix_deg (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).deg = d := rfl
@[simp]
lemma ofMatrix_val (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).P.val = M := rfl
variable (p : TMatrix n)
lemma triangular_inv : TriDeg p.deg (tatePeriod⁻¹) (p.P⁻¹).val :=
  p.triangular.inv tatePeriod_ne_zero
public def unip : Matrix n n ℂ := (gradeUnit p.deg tatePeriodUnit⁻¹).val * p.P.val
lemma triDeg_unip : TriDeg p.deg 1 p.unip := by
  simpa [unip] using (TriDeg.grade tatePeriodUnit⁻¹).mul p.triangular
lemma unip_apply (i j) : p.unip i j = p.P i j / tatePeriod ^ p.deg i := by
  rw [unip, gradeUnit_val, diagonal_mul]
  simp [div_eq_inv_mul]
public def sv : Matrix n n ℂ :=
  p.P.val * (p.P⁻¹).val.map (starRingEnd ℂ) * (gradeUnit p.deg (-1)).val
lemma triDeg_sv : TriDeg p.deg 1 p.sv := by
  simpa [sv] using
    (p.triangular.mul (p.triangular_inv.map (starRingEnd ℂ))).mul (TriDeg.grade (-1))
lemma sv_nilpotent : IsNilpotent (p.sv - 1) :=
  p.triDeg_sv.isNilpotent_sub_one
public def twist (k : ℤ) : TMatrix n :=
  ofMatrix (fun i => p.deg i + k) ((tatePeriod ^ k) • p.P.val) <| by
    intro i j hij
    rw [Matrix.smul_apply, p.triangular i j (by dsimp at hij; omega)]
    split
    · rw [smul_eq_mul, mul_comm, zpow_add₀ tatePeriod_ne_zero]
    · rw [smul_zero]
@[simp]
lemma twist_deg (k : ℤ) (i : n) : (p.twist k).deg i = p.deg i + k := rfl
@[simp]
lemma twist_val (k : ℤ) : (p.twist k).P.val = (tatePeriod ^ k) • p.P.val := rfl
@[simp]
lemma twist_unip (k : ℤ) : (p.twist k).unip = p.unip := by
  ext i j
  rw [unip_apply, unip_apply, twist_val, Matrix.smul_apply, smul_eq_mul, twist_deg,
    add_comm, zpow_add₀ tatePeriod_ne_zero, mul_div_mul_left]
  exact zpow_ne_zero _ tatePeriod_ne_zero
lemma twist_val_inv (k : ℤ) :
    ((p.twist k).P⁻¹).val = (tatePeriod ^ k)⁻¹ • (p.P⁻¹).val := by
  rw [← one_mul ((p.twist k).P⁻¹).val]
  have h : ((tatePeriod ^ k)⁻¹ • (p.P⁻¹).val) * (p.twist k).P.val = 1 := by
    rw [twist_val, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero _ tatePeriod_ne_zero), one_smul, Units.inv_mul]
  rw [← h, mul_assoc, Units.mul_inv, mul_one]
@[simp]
lemma twist_sv (k : ℤ) : (p.twist k).sv = p.sv := by
  have grade : (gradeUnit (p.twist k).deg (-1:ℂˣ)).val =
      ((-1 : ℂ) ^ k) • (gradeUnit p.deg (-1)).val := by
    rw [gradeUnit_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (neg_ne_zero.mpr one_ne_zero : (-1:ℂ) ≠ 0), mul_comm]
  rw [sv, sv, twist_val, twist_val_inv, grade,
    Matrix.map_smulₛₗ _ (starRingEnd ℂ) _ (fun _ => map_mul _ _ _),
    map_inv₀, map_zpow₀, conj_tatePeriod,
    mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, ← mul_zpow, neg_one_mul, smul_smul, mul_inv_cancel₀, one_smul]
  exact zpow_ne_zero _ (neg_ne_zero.mpr tatePeriod_ne_zero)
lemma sv_intertwine (q : TMatrix m) (f fB : Matrix m n ℂ)
    (deg : ShiftHomog q.deg p.deg 0 f)
    (period : f * p.P.val = q.P.val * fB)
    (real : f.map (starRingEnd ℂ) = f)
    (realB : fB.map (starRingEnd ℂ) = fB) :
    f * p.sv = q.sv * f := by
  have hi : fB * (p.P⁻¹).val = (q.P⁻¹).val * f := by
    have := congrArg (fun x : Matrix m n ℂ => (q.P⁻¹).val * x * (p.P⁻¹).val) period.symm
    rw [← Matrix.mul_assoc _ _ fB, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this
  have hi' := congrArg (fun x : Matrix m n ℂ => x.map (starRingEnd ℂ)) hi
  rw [Matrix.map_mul, Matrix.map_mul, real, realB] at hi'
  have hg : f * (gradeUnit p.deg (-1:ℂˣ)).val = (gradeUnit q.deg (-1:ℂˣ)).val * f := by
    ext i j
    rw [gradeUnit_val, gradeUnit_val, diagonal_mul, mul_diagonal]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [deg hij, zero_mul, mul_zero]
  rw [sv, sv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, period, Matrix.mul_assoc _ fB, hi']
  simp_rw [Matrix.mul_assoc]
  rw [hg]
public def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp
lemma step_deg (d : ℕ) (z : ℂ) : (step d z).deg = ![(d:ℤ)+1, 0] := rfl
lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set
variable {α : Type} (p : α ↪ ℂ)
public def poleDomain : Set ℂ := (Set.range p)ᶜ
theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]
theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a
theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl
public instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)
public instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance
public def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)
theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl
public abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ
public def ordinaryRat (x y : poleDomain p) (n : ℕ) : Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (Set.range (fun γ : πpath x y => poleHolonomy p (.fin n) γ))
theorem poleHolonomy_mem {x y : poleDomain p} (n : ℕ) (γ : πpath x y) :
    poleHolonomy p (.fin n) γ ∈ ordinaryRat p x y n :=
  Submodule.subset_span ⟨γ, rfl⟩
section
open MixedTate Matrix
variable [DecidableEq α] [Finite α] {n : ℕ}
public def wordColumn (P : TMatrix (Word α n)) (j : Word α n) : TWords ℂ α n :=
  ⟨fun w => P.P w j⟩
theorem wordColumn_coeff (P : TMatrix (Word α n)) (j w : Word α n) :
    wordColumn P j w = P.P w j :=
  (Series.coeff_eq _ w).symm
public structure IsWordMatrix (V : Submodule ℚ (TWords ℂ α n)) (P : TMatrix (Word α n)) : Prop where
  deg (w : Word α n) : P.deg w = w.val.length
  span : Submodule.span ℚ (Set.range (wordColumn P)) = V
public abbrev IsPathMatrix (x y : poleDomain p) (n : ℕ) (P : TMatrix (Word α n)) : Prop :=
  IsWordMatrix (ordinaryRat p x y n) P
namespace IsWordMatrix
variable {V : Submodule ℚ (TWords ℂ α n)} {P : TMatrix (Word α n)}
theorem column_mem (h : IsWordMatrix V P) (i) : wordColumn P i ∈ V :=
  h.span ▸ Submodule.subset_span ⟨i, rfl⟩
theorem coeff_sum (P : TMatrix (Word α n)) (c : Word α n → ℚ) :
    (∑ i, c i • wordColumn P i).coeff =
      P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  funext w
  rw [Series.coeff_eq]
  simp only [Series.sum_apply, Series.smul_apply, wordColumn_coeff,
    Matrix.mulVec, dotProduct, Rat.smul_def, mul_comm]
theorem mem_iff (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∃ c : Word α n → ℚ, v.coeff = P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  rw [← h.span, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [← coeff_sum, Series.coeff_injective.eq_iff, eq_comm]
theorem mem_iff' (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∀ i, ((P.P⁻¹).val *ᵥ v.coeff) i ∈ Set.range (fun c : ℚ => (c : ℂ)) := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨c, e⟩ i
    rw [e, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [funext hc, mulVec_mulVec, Units.mul_inv, one_mulVec]
end IsWordMatrix
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Pole ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Topology Filter unitInterval
variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}
namespace HasPathDerivAt
variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}
theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)
theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))
end HasPathDerivAt
@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp
namespace OneForm
public def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)
variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)
theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]
variable [IsAnalyticCurve C]
theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp
theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq
end OneForm
theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp
section
variable {α : Type} (p : α ↪ ℂ)
theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  apply OneForm.ext; intro f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]
variable [Finite α] {x y : poleDomain p}
theorem exp_single_pole (i) (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [poleForm p i]) =
      ((y : ℂ) - p i) / ((x : ℂ) - p i) := by
  rw [poleForm_eq_dlog, OneForm.exp_dlog]
theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _
variable [DecidableEq α]
theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu
theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩
open MixedTate Matrix Series
theorem exists_adjusted_matrix [FreeLine] (x y : poleDomain p)
    {n : ℕ} (L R : TWords ℂ α n) (hL : aug L = 1) (hR : aug R = 1) :
    ∃ P : TMatrix (Word α n), IsWordMatrix (Submodule.span ℚ
      (Set.range (fun γ : πpath x y => L * poleHolonomy p (.fin n) γ * R))) P := by
  obtain ⟨b, hb⟩ := exists_normal_pole_basis p
  let B := b.comparison n (poleForm p) x y
  let F : TWords ℂ α n →ₗ[ℂ] TWords ℂ α n := (LinearMap.mulRight _ R).comp
    ((LinearMap.mulLeft _ L).comp B)
  have ht : TriDeg (fun w : Word α n => (w.val.length : ℤ)) tatePeriod (Series.toMatrix F) := by
    intro v w h
    dsimp only at h ⊢
    have hw : (B (W w.val)).OrderGE v.val.length :=
      b.orderGE_lift _ _ _ ((orderGE_W _).mono (by omega))
    rw [Series.toMatrix_apply]
    change (L * B (W w.val) * R) v.val = _
    rw [(hw.mul_left L).leading_mul_right, hw.leading_mul_left, hL, hR, one_mul, mul_one,
      ← Series.toMatrix_apply B v w]
    unfold B PathBasis.comparison
    rw [b.tri_lift (r := tatePeriod) _ _ _ _ _ _ (by omega), zpow_natCast]
    · split
      · subst v; rfl
      · rfl
    · intro hn i j
      change holonomy _ _ _ _ = _
      rw [holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
      exact hb x i j
  let P := TMatrix.ofMatrix _ _ ht
  refine ⟨P, fun _ => rfl, ?_⟩
  have hcol : wordColumn P = (fun w => F (W w.val)) := by
    funext w
    apply Series.coeff_injective
    funext v
    rw [coeff_eq, coeff_eq, wordColumn_coeff]
    exact Series.toMatrix_apply _ _ _
  have hpath (γ : πpath x y) :
      L * poleHolonomy p (.fin n) γ * R = F (b.betti ℂ n γ) := by
    unfold poleHolonomy
    rw [← b.comparison_betti]
    rfl
  simp_rw [hcol, hpath]
  exact (b.span_apply x y (F.restrictScalars ℚ)).symm
theorem exists_path_matrix [FreeLine] (x y : poleDomain p) (n : ℕ) :
    ∃ P, IsPathMatrix p x y n P := by
  simpa only [one_mul, mul_one] using! exists_adjusted_matrix p x y (n := n) 1 1 (map_one _) (map_one _)
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Line ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential Polynomial
variable {α k : Type} [Field k] (p : α ↪ k)
public def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩
@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl
variable [Finite α]
public def poleLine : Line k := .punctured (Set.finite_range p).toFinset
theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]
public def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)
@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..
theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i
public def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit
theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl
public def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t
theorem poleDlog_eq (i : α) :
    poleDlog p i = ((poleUnit p i)⁻¹).val • D k _ (poleUnit p i).val := by
  simp [poleUnit_val, poleDlog]
variable (ι : k →+* ℂ)
theorem U_poleLine :
    U ((poleLine p).poles ι) = poleDomain (poleMap p ι) := by
  ext
  simp only [U, Set.mem_compl_iff, Finset.mem_coe, Line.mem_poles,
    mem_poleDomain, poleMap_apply]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using poleLine_eval p ι _
public def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)
theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl
@[simp] theorem poleEquiv_symm_t (z) :
    (poleEquiv p ι).symm z (poleLine p).t = z :=
  congrArg Subtype.val ((poleEquiv p ι).apply_symm_apply _)
theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _
theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous
variable {ι}
theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  apply OneForm.ext; intro f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl
section
variable [CurveTopo]
noncomputable local instance _linst_13b8_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm
theorem ordinaryRat_poleEquiv (x y : Sol ι (poleLine p).R) (n : ℕ) :
    ordinaryRat (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) n =
      Submodule.span ℚ (Set.range (fun γ : πpath x y =>
        regularHolonomy (poleDlog p) (.fin n) γ)) := by
  rw [ordinaryRat, ← (PathBasis.viaHomeo (poleEquiv p ι) x y).surjective.range_comp]
  simp_rw [← poleHolonomy_map]
  rfl
variable [DecidableEq α] [FreeLine] (ι)
theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this
omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩
end
theorem exists_polePt {z : poleDomain (poleMap p ι)} (hz : (z : ℂ) ∈ Set.range ι) :
    ∃ x : Sol (RingHom.id k) (poleLine p).R, poleEquiv p ι (x.map ι) = z := by
  obtain ⟨a, ha⟩ := hz
  have h (i) : IsUnit (a - p i) := by
    refine (sub_ne_zero.mpr ?_).isUnit
    rintro rfl
    exact ne_pole _ z i ha.symm
  refine ⟨polePt p (RingHom.id k) a h, Subtype.ext ?_⟩
  exact (congrArg ι (polePt_t ..)).trans ha
section
variable {p : α ↪ ℂ} {x y : poleDomain p} [CurveTopo] [IteratedComparison]
theorem ordinaryRat_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    {n : ℕ} {v : TWords ℂ α n} (hv : v ∈ ordinaryRat p x y n)
    (w : Word α n) :
    v w ∈ periodField := by
  obtain ⟨p, rfl⟩ : ∃ q : α ↪ qbar, poleMap q (algebraMap qbar ℂ) = p :=
    ⟨⟨fun i => ⟨_, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_polePt p (z := x) ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exists_polePt p (z := y) ⟨⟨_, hy⟩, rfl⟩
  rw [ordinaryRat_poleEquiv] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨γ, rfl⟩ := h
    rw [regularHolonomy_apply _ _ w.2]
    exact regularWord.mem_periodField γ _ (fun a => (x a).property) (fun a => (y a).property)
  | zero => simp
  | add _ _ _ _ hv hu => rw [Series.add_apply]; exact periodField.add_mem hv hu
  | smul a _ _ hv =>
    rw [Series.smul_apply, Rat.smul_def]
    exact periodField.mul_mem (by simp) hv
theorem IsPathMatrix.period [DecidableEq α] {n P} (h : IsPathMatrix p x y n P)
    (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar) (i j) :
    P.P i j ∈ periodField := by
  rw [← wordColumn_coeff]
  exact ordinaryRat_period hp hx hy (h.column_mem j) i
theorem poleHolonomy_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    (γ : πpath x y) (l) :
    poleHolonomy p .top γ l ∈ periodField := by
  have := ordinaryRat_period hp hx hy (poleHolonomy_mem p l.length γ) ⟨l, le_rfl⟩
  simpa [poleHolonomy, holonomy_apply] using this
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Polynomial
variable (k : Type) [Field k]
public def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl
public abbrev line := poleLine (puncture k)
public abbrev R := (line k).R
public abbrev t : R k := (line k).t
@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]
theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h
public abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()
@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]
theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]
local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
public def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k
@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm
variable {k}
section
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)
@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..
theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h
end
@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero
public def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one
@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..
variable {ι : k →+* ℂ} {x y : Sol ι (R k)}
open Complex
public def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])
@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)
theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H
section
variable [CurveTopo]
noncomputable local instance _linst_3d55_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl
theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]
theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω, exp_single_pole]
  simp [poleEquiv_apply]
end
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
public structure IsOpposed (W F G : ℤ → Submodule ℂ V) : Prop where
  monoW : Monotone W
  antiF : Antitone F
  antiG : Antitone G
  botW : ∃ n, W n = ⊥
  topW : ∃ n, W n = ⊤
  botF : ∃ p, F p = ⊥
  topF : ∃ p, F p = ⊤
  botG : ∃ q, G q = ⊥
  topG : ∃ q, G q = ⊤
  disjoint (n p q : ℤ) : p + q = n + 1 →
    (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)
  spanning (n p q : ℤ) : p + q = n + 1 →
    W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q)
variable (W F G : ℤ → Submodule ℂ V)
public def deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V :=
  ⨆ j ≤ n, W j ⊓ G (j - p + 1)
public def delignePiece (i : ℤ × ℤ) : Submodule ℂ V :=
  let n := i.1 + i.2
  (W n ⊓ F i.1) ⊓ ((W n ⊓ G i.2) ⊔ deligneTail W G n i.1)
public def deligneColumn (p : ℤ) : Submodule ℂ V :=
  ⨆ q : ℤ, delignePiece W F G (p,q)
lemma delignePiece_le_W (i : ℤ × ℤ) :
    delignePiece W F G i ≤ W (i.1 + i.2) :=
  le_trans inf_le_left inf_le_left
lemma delignePiece_le_F (i : ℤ × ℤ) :
    delignePiece W F G i ≤ F i.1 :=
  le_trans inf_le_left inf_le_right
lemma deligneColumn_le_F (p : ℤ) :
    deligneColumn W F G p ≤ F p :=
  iSup_le fun q => delignePiece_le_F W F G (p,q)
variable {W F G}
lemma IsOpposed.swap (h : IsOpposed W F G) : IsOpposed W G F where
  monoW := h.monoW
  antiF := h.antiG
  antiG := h.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botG
  topF := h.topG
  botG := h.botF
  topG := h.topF
  disjoint n p q hpq := by
    rw [inf_comm]
    exact h.disjoint _ _ _ ((add_comm q p).trans hpq)
  spanning n p q hpq := by
    rw [sup_right_comm]
    exact h.spanning _ _ _ ((add_comm q p).trans hpq)
variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
variable {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable (f : V →ₛₗ[σ] V')
lemma map_deligneTail_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hG : ∀ q, (G q).map f ≤ G' q) (n p : ℤ) :
    (deligneTail W G n p).map f ≤ deligneTail W' G' n p := by
  simp only [deligneTail, Submodule.map_iSup]
  exact iSup₂_mono fun _ _ =>
    (Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _))
lemma map_delignePiece_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (i : ℤ × ℤ) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i := by
  simp only [delignePiece]
  refine (Submodule.map_inf_le f).trans (inf_le_inf
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hF _))) ?_)
  rw [Submodule.map_sup]
  exact sup_le_sup
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _)))
    (map_deligneTail_le f hW hG _ _)
lemma map_deligneColumn_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (p : ℤ) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p := by
  simp only [deligneColumn, Submodule.map_iSup]
  exact iSup_mono fun _ => map_delignePiece_le f hW hF hG _
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public abbrev HT := ℂˣ × ℂˣ
public def hodgeChar (i : ℤ × ℤ) : HT →* ℂ where
  toFun t := (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2
  map_one' := by simp
  map_mul' t s := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    exact mul_mul_mul_comm ..
lemma hodgeChar_apply (i : ℤ × ℤ) (t : HT) :
    hodgeChar i t = (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2 := rfl
lemma hodgeChar_add (i j : ℤ × ℤ) (t : HT) :
    hodgeChar (i + j) t = hodgeChar i t * hodgeChar j t := by
  simp only [hodgeChar_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _)]
  exact mul_mul_mul_comm ..
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
public def conjSub : Submodule ℂ V ≃o Submodule ℂ V :=
  (Submodule.orderIsoMapComap (starLinearEquiv ℂ)).symm
@[simp]
lemma mem_conjSub (S : Submodule ℂ V) (x : V) : x ∈ conjSub S ↔ star x ∈ S := Iff.rfl
@[simp]
lemma conjSub_conjSub (S : Submodule ℂ V) : conjSub (conjSub S) = S := by
  ext
  simp
lemma map_star_eq (S : Submodule ℂ V) :
    S.map (starLinearEquiv ℂ).toLinearMap = conjSub S := by
  change conjSub.symm S = _
  rw [OrderIso.symm_apply_eq, conjSub_conjSub]
end
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public structure MHS (n : Type) [DecidableEq n] [Fintype n] where
  W : ℤ → Submodule ℂ (n → ℂ)
  F : ℤ → Submodule ℂ (n → ℂ)
  defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (W w))
  opposed : IsOpposed W F (fun q => conjSub (F q))
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext_iff {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n} : Eq.{1} x y ↔ Eq.{1} x.W y.W ∧ Eq.{1} x.F y.F := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n} : Eq.{1} x.W y.W → Eq.{1} x.F y.F → Eq.{1} x y := by cases x; cases y; intros; simp_all
public structure MHS.IsHom (M : MHS n) (N : MHS m) (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  map_W (w : ℤ) : (M.W w).map f.mulVecLin ≤ N.W w
  map_F (p : ℤ) : (M.F p).map f.mulVecLin ≤ N.F p
public structure MHS.IsSub (M : MHS n) (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  opposed : IsOpposed (fun w => (M.W w).comap S.subtype)
    (fun p => (M.F p).comap S.subtype) (fun q => (conjSub (M.F q)).comap S.subtype)
public def MHS.IsHodge (M : MHS n) (v : n → ℂ) : Prop :=
  IsRationalPoint ℚ v ∧ v ∈ M.W 0 ∧ v ∈ M.F 0
public def hodgeSpace (T : HT → GL n ℂ) (i : ℤ × ℤ) : Submodule ℂ (n → ℂ) :=
  ⨅ t, Module.End.eigenspace (T t).val.mulVecLin (hodgeChar i t)
lemma mem_hodgeSpace {T : HT → GL n ℂ} {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ hodgeSpace T i ↔ ∀ t, (T t).val *ᵥ v = hodgeChar i t • v :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)
public def hodgeAction (W F : ℤ → Submodule ℂ (n → ℂ)) : HT →* GL n ℂ :=
  Classical.epsilon fun T => ∀ i,
    delignePiece W F (fun q => conjSub (F q)) i ≤ hodgeSpace T i
namespace MHS
variable (M : MHS n)
public def piece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  delignePiece M.W M.F (fun q => conjSub (M.F q))
public def action : HT →* GL n ℂ := hodgeAction M.W M.F
public def mu : ℂˣ →* GL n ℂ :=
  M.action.comp (MonoidHom.inl _ _)
lemma mu_apply (z : ℂˣ) : M.mu z = M.action (z,1) := rfl
public def mt : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range M.action)
lemma action_mem_mt (t : HT) : M.action t ∈ M.mt :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t)
lemma zClosed_mt : ZClosed (SetLike.coe M.mt) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe M.mt) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (h : ∀ t, M.action t ∈ G) :
    M.mt ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
public def sys : RSys ⊤ HT n where
  P := 1
  T := M.action
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_P : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{0} M.sys) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_T : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n) (a : OAI.NumberTheory.Transcendence.Groups.HT), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{0} M.sys a) (M.action a) := by intros; rfl
end MHS
public abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (h : HT → I)
public structure HasMHS (M : MHS n) : Prop where
  act (t : HT) : X.T (h t) = M.action t
  defined (p : ℤ) : DefinedOver K (SetLike.coe (X.dRSub (M.F p)))
public def IsMHS : Prop := ∃ M, X.HasMHS h M
variable {X h} in
lemma HasMHS.isMHS {M : MHS n} (hM : X.HasMHS h M) : X.IsMHS h := ⟨M, hM⟩
public def hodgePiece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  hodgeSpace (fun t => X.T (h t))
public def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : i.1 + i.2 ≤ w, X.hodgePiece h i
public def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : p ≤ i.1, X.hodgePiece h i
public def FdR (p : ℤ) : Submodule ℂ (n → ℂ) :=
  X.dRSub (X.F h p)
public def mt : Subgroup (GL n ℂ) :=
  (X.restrict ⊤ h).group
variable {X h}
lemma mem_hodgePiece {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ X.hodgePiece h i ↔ ∀ t, (X.T (h t)).val *ᵥ v = hodgeChar i t • v :=
  mem_hodgeSpace
variable (X h)
lemma hodgePiece_le_W (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.W h (i.1 + i.2) :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma hodgePiece_le_F (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.F h i.1 :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma mono_W : Monotone (X.W h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (le_trans hi hle) le_rfl
lemma anti_F : Antitone (X.F h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (hle.trans hi) le_rfl
lemma anti_FdR : Antitone (X.FdR h) :=
  fun _ _ hle => Submodule.map_mono (X.anti_F h hle)
lemma T_mem_mt (t : HT) : X.T (h t) ∈ X.mt h :=
  (X.restrict ⊤ h).T_mem_group t
lemma zClosed_mt : ZClosed (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).zClosed_group
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).definedOver_group
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (ha : ∀ t, X.T (h t) ∈ G) :
    X.mt h ≤ G := by
  refine (X.restrict ⊤ h).group_le hG hQ ha (fun σ hσ => ?_)
  have : σ = .refl _ := RingEquiv.ext fun z => hσ ⟨z, trivial⟩
  rw [jump, this, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma mt_le_group : X.mt h ≤ X.group :=
  X.mt_minimal h X.zClosed_group X.definedOver_group (fun _ => X.T_mem_group _)
variable {X h}
lemma HasMHS.mt_eq {M : MHS n} (hM : X.HasMHS h M) :
    X.mt h = M.mt := by
  apply le_antisymm
  · apply X.mt_minimal h M.zClosed_mt M.definedOver_mt
    intro t
    rw [hM.act]
    exact M.action_mem_mt t
  · apply M.mt_minimal (X.zClosed_mt h) (X.definedOver_mt h)
    intro t
    rw [← hM.act]
    exact X.T_mem_mt h t
variable {Y : RSys K I m} {f : Matrix m n ℂ}
lemma IsHom.map_hodgePiece_le (hf : X.IsHom Y f) (h : HT → I) (i : ℤ × ℤ) :
    (X.hodgePiece h i).map f.mulVecLin ≤ Y.hodgePiece h i := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  refine mem_hodgePiece.mpr fun t => ?_
  change _ *ᵥ (f *ᵥ v) = _ • (f *ᵥ v)
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, mem_hodgePiece.mp hv, mulVec_smul]
lemma IsHom.map_W_le (hf : X.IsHom Y f) (h : HT → I) (w : ℤ) :
    (X.W h w).map f.mulVecLin ≤ Y.W h w := by
  simp only [W, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
lemma IsHom.map_F_le (hf : X.IsHom Y f) (h : HT → I) (p : ℤ) :
    (X.F h p).map f.mulVecLin ≤ Y.F h p := by
  simp only [F, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section matrix
variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
public def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv
lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl
lemma gl1_symm_val (a : Rˣ) : (gl1.symm a).val () () = a.val := rfl
lemma gl1_eq_det (g : GL Unit R) : gl1 g = g.det :=
  Units.ext (Matrix.det_unique g.val).symm
@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl
@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())
lemma gl1_symm_eq_scalar (a : Rˣ) : gl1.symm a = GeneralLinearGroup.scalar Unit a :=
  gl1.injective (by simp)
lemma gl1_smul_eq (g h : GL Unit R) : gl1 g • h = g * h :=
  gl1.injective (by simp)
lemma gl_unit_comm (g h : GL Unit R) : g * h = h * g :=
  gl1.injective (by simp [mul_comm])
lemma gl_smul_val (a : Rˣ) (g : GL n R) : (a • g).val = a.val • g.val := rfl
lemma gl_smul_inv_val (a : Rˣ) (g : GL n R) :
    ((a • g)⁻¹).val = (a⁻¹).val • (g⁻¹).val := rfl
lemma gl_smul_inv (a : Rˣ) (g : GL n R) : (a • g)⁻¹ = a⁻¹ • g⁻¹ := Units.ext rfl
lemma gl_smul_mul (a : Rˣ) (g h : GL n R) : a • g * h = a • (g * h) :=
  Units.ext (smul_mul_assoc a g.val h.val)
lemma gl_mul_smul (a : Rˣ) (g h : GL n R) : g * a • h = a • (g * h) :=
  Units.ext (_root_.mul_smul_comm a g.val h.val)
lemma gl_smul_mul_smul (a : Rˣ) (g : GL n R) (b : Rˣ) (h : GL n R) :
    a • g * b • h = (a * b) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, mul_smul]
lemma gl_smul_eq_scalar (a : Rˣ) (g : GL n R) :
    a • g = GeneralLinearGroup.scalar n a * g :=
  Units.ext (Algebra.smul_def a.val g.val)
lemma gl_smul_zpow (a : Rˣ) (g : GL n R) (z : ℤ) :
    (a • g) ^ z = (a ^ z) • (g ^ z) := by
  rw [gl_smul_eq_scalar, gl_smul_eq_scalar, map_zpow,
    Commute.mul_zpow (GeneralLinearGroup.scalar_commute ..)]
lemma gl1_smul_eq_reindex (t : GL Unit R) (g : GL n R) :
    gl1 t • g = glReindex (Equiv.prodPUnit n) (glTens (g, t)) := by
  ext i j
  exact _root_.mul_comm (t.val () ()) (g.val i j)
lemma glDual_unit (g : GL Unit R) : glDual g = g⁻¹ := Units.ext rfl
lemma glDual_smul (a : Rˣ) (g : GL n R) : glDual (a • g) = a⁻¹ • glDual g := Units.ext rfl
variable {m : Type*} [DecidableEq m] [Fintype m]
lemma glSum_smul (a : Rˣ) (g : GL n R) (h : GL m R) :
    glSum (a • g, a • h) = a • glSum (g, h) := by
  rw [Units.ext_iff, glSum_val, gl_smul_val _ (glSum _), glSum_val, fromBlocks_smul,
    smul_zero, smul_zero]
  rfl
lemma glTens_smul_left (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (a • g, h) = a • glTens (g, h) :=
  Units.ext (smul_kronecker a g.val h.val)
lemma glTens_smul_right (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (g, a • h) = a • glTens (g, h) :=
  Units.ext (kronecker_smul a g.val h.val)
lemma glReindex_smul (e : n ≃ m) (a : Rˣ) (g : GL n R) :
    glReindex e (a • g) = a • glReindex e g := rfl
variable {S : Type*} [CommRing S]
lemma gl1_map (σ : R →+* S) (t : GL Unit R) :
    gl1 (GeneralLinearGroup.map σ t) = Units.map σ.toMonoidHom (gl1 t) := rfl
lemma gl_map_smul (σ : R →+* S) (a : Rˣ) (g : GL n R) :
    GeneralLinearGroup.map σ (a • g) = Units.map σ.toMonoidHom a • GeneralLinearGroup.map σ g := by
  rw [gl_smul_eq_scalar, map_mul, GeneralLinearGroup.map_scalar, ← gl_smul_eq_scalar]
  rfl
end matrix
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)
public def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_su0} X t)) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} t)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_su0} X t) i) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} t i)) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
public def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (a : ℤ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_su0} t a)) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} t) a) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (a : ℤ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_su0} t a) i) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} t i) a) := by intros; rfl
public def tateTwist (a : ℤ) : RSys K I n := X.lineTwist (t.linePow a)
@[simp] lemma tateTwist_P (a : ℤ) : (X.tateTwist t a).P = (gl1 t.P ^ a) • X.P := by
  rw [tateTwist, lineTwist_P, linePow_P, map_zpow]
@[simp] lemma tateTwist_T (a : ℤ) (i : I) :
    (X.tateTwist t a).T i = (gl1 (t.T i) ^ a) • X.T i := by
  rw [tateTwist, lineTwist_T, linePow_T, map_zpow]
lemma lineTwist_eq_tens :
    X.lineTwist t = (X.tens t).reindex (Equiv.prodPUnit n) :=
  RSys.ext (gl1_smul_eq_reindex ..) (funext fun _ => gl1_smul_eq_reindex ..)
lemma lineTwist_comm : t.lineTwist t' = t'.lineTwist t := by
  simp only [RSys.ext_iff, funext_iff, lineTwist_P, lineTwist_T, gl1_smul_eq, gl_unit_comm,
    implies_true, and_self]
@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma unit_lineTwist : (unit K I).lineTwist t = t := by
  rw [lineTwist_comm, lineTwist_unit]
lemma lineTwist_assoc :
    (X.lineTwist t).lineTwist t' = X.lineTwist (t.lineTwist t') := by
  simp [RSys.ext_iff, funext_iff, mul_smul]
@[simp] lemma lineTwist_dual_self : t.lineTwist t.dual = unit K I := by
  simp [RSys.ext_iff, funext_iff, gl1_smul_eq, glDual_unit, -map_inv]
@[simp] lemma lineTwist_lineTwist_dual : (X.lineTwist t).lineTwist t.dual = X := by
  rw [lineTwist_assoc, lineTwist_dual_self, lineTwist_unit]
@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]
@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]
lemma linePow_neg (a : ℤ) : t.linePow (-a) = (t.linePow a).dual := by
  simp [RSys.ext_iff, funext_iff, glDual_unit]
@[simp] lemma linePow_neg_one : t.linePow (-1) = t.dual := by rw [linePow_neg, linePow_one]
lemma linePow_add (a b : ℤ) : t.linePow (a + b) = (t.linePow a).lineTwist (t.linePow b) := by
  rw [lineTwist_comm]
  simp [RSys.ext_iff, funext_iff, _root_.zpow_add, gl1_smul_eq, -map_zpow]
lemma linePow_mul (a b : ℤ) : t.linePow (a * b) = (t.linePow a).linePow b := by
  simp [RSys.ext_iff, funext_iff, _root_.zpow_mul]
lemma tateTwist_add (a b : ℤ) :
    X.tateTwist t (a + b) = (X.tateTwist t a).tateTwist t b := by
  rw [tateTwist, linePow_add, ← lineTwist_assoc, tateTwist, tateTwist]
@[simp] lemma tateTwist_zero : X.tateTwist t 0 = X := by
  rw [tateTwist, linePow_zero, lineTwist_unit]
lemma tateTwist_one : X.tateTwist t 1 = X.lineTwist t := by rw [tateTwist, linePow_one]
@[simp] lemma unit_tateTwist (a : ℤ) : (unit K I).tateTwist t a = t.linePow a :=
  unit_lineTwist ..
lemma tateTwist_dual (a : ℤ) : X.tateTwist t.dual a = X.tateTwist t (-a) := by
  rw [tateTwist, tateTwist, ← linePow_neg_one, ← linePow_mul, neg_one_mul]
@[simp] lemma tateTwist_tateTwist_neg (a : ℤ) :
    (X.tateTwist t a).tateTwist t (-a) = X := by
  rw [← tateTwist_add, add_neg_cancel, tateTwist_zero]
@[simp] lemma tateTwist_neg_tateTwist (a : ℤ) :
    (X.tateTwist t (-a)).tateTwist t a = X := by
  rw [← tateTwist_add, neg_add_cancel, tateTwist_zero]
lemma dual_lineTwist : (X.lineTwist t).dual = X.dual.lineTwist t.dual := by
  simp [RSys.ext_iff, funext_iff, glDual_smul, glDual_unit]
lemma dual_tateTwist (a : ℤ) :
    (X.tateTwist t a).dual = X.dual.tateTwist t (-a) := by
  rw [tateTwist, dual_lineTwist, tateTwist, linePow_neg]
lemma sum_lineTwist : (X.lineTwist t).sum (Y.lineTwist t) = (X.sum Y).lineTwist t :=
  RSys.ext (glSum_smul ..) (funext fun _ => glSum_smul ..)
lemma tens_lineTwist_left : (X.lineTwist t).tens Y = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_left ..) (funext fun _ => glTens_smul_left ..)
lemma tens_lineTwist_right : X.tens (Y.lineTwist t) = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_right ..) (funext fun _ => glTens_smul_right ..)
lemma tens_lineTwist :
    (X.lineTwist t).tens (Y.lineTwist t') = (X.tens Y).lineTwist (t.lineTwist t') := by
  rw [tens_lineTwist_right, tens_lineTwist_left, lineTwist_assoc]
lemma sum_tateTwist (a : ℤ) :
    (X.tateTwist t a).sum (Y.tateTwist t a) = (X.sum Y).tateTwist t a :=
  sum_lineTwist ..
lemma tens_tateTwist_left (a : ℤ) :
    (X.tateTwist t a).tens Y = (X.tens Y).tateTwist t a :=
  tens_lineTwist_left ..
lemma tens_tateTwist_right (a : ℤ) :
    X.tens (Y.tateTwist t a) = (X.tens Y).tateTwist t a :=
  tens_lineTwist_right ..
lemma tens_tateTwist (a b : ℤ) :
    (X.tateTwist t a).tens (Y.tateTwist t b) = (X.tens Y).tateTwist t (a + b) := by
  rw [tens_tateTwist_right, tens_tateTwist_left, tateTwist_add]
@[simp] lemma lineTwist_dR (f : Matrix m n ℂ) :
    (X.lineTwist t).dR (Y.lineTwist t) f = X.dR Y f := by
  rw [dR, dR, lineTwist_P, lineTwist_P, Units.val_smul, gl_smul_inv, Units.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul]
@[simp] lemma tateTwist_dR (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).dR (Y.tateTwist t a) f = X.dR Y f :=
  lineTwist_dR ..
section
variable {X Y}
lemma IsHom.lineTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f where
  rat := h.rat
  rat_dR := by rw [lineTwist_dR]; exact h.rat_dR
  comm i := by
    rw [lineTwist_T, lineTwist_T, gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul,
      h.comm]
lemma IsHom.tateTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) (a : ℤ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f :=
  h.lineTwist _
lemma Subquotient.lineTwist (h : X.Subquotient Y) :
    (X.lineTwist t).Subquotient (Y.lineTwist t) := by
  obtain ⟨u, Z, i, p, him, hii, hpm, hps⟩ := h
  exact ⟨u, Z.lineTwist t, i, p, him.lineTwist t, hii, hpm.lineTwist t, hps⟩
lemma Subquotient.tateTwist (h : X.Subquotient Y) (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) :=
  h.lineTwist _
end
lemma lineTwist_isHom (f : Matrix m n ℂ) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f ↔ X.IsHom Y f :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isHom (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f ↔ X.IsHom Y f :=
  lineTwist_isHom ..
lemma lineTwist_subquotient :
    (X.lineTwist t).Subquotient (Y.lineTwist t) ↔ X.Subquotient Y :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_subquotient (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) ↔ X.Subquotient Y :=
  lineTwist_subquotient ..
@[simp] lemma lineTwist_dRSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).dRSub U = X.dRSub U := by
  rw [dRSub, dRSub, lineTwist_P, gl_smul_val]
  change Submodule.map (Matrix.toLin' _) U = _
  rw [map_smul]
  exact Submodule.map_smul _ _ _ (Units.ne_zero _)
@[simp] lemma tateTwist_dRSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).dRSub U = X.dRSub U :=
  lineTwist_dRSub ..
variable {X} in
lemma IsSub.lineTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) :
    (X.lineTwist t).IsSub U where
  defined := h.defined
  defined_dR := by rw [lineTwist_dRSub]; exact h.defined_dR
  stable i _ hv := by
    rw [lineTwist_T, gl_smul_val, smul_mulVec]
    exact U.smul_mem _ (h.stable i hv)
variable {X} in
lemma IsSub.tateTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) (a : ℤ) :
    (X.tateTwist t a).IsSub U :=
  h.lineTwist _
lemma lineTwist_isSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).IsSub U ↔ X.IsSub U :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).IsSub U ↔ X.IsSub U :=
  lineTwist_isSub ..
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped ComplexOrder
public def weilParam : HT :=
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  (i, -i)
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (h : HT → I)
public def PureWeight (w : ℤ) : Prop :=
  ∀ z : ℂˣ, X.T (h (z, z)) = (z ^ w) • 1
public structure GoodWeights : Prop where
  mhs : X.IsMHS h
  isSub_W (w : ℤ) : X.IsSub (X.W h w)
public structure Mixed (p : ℤ → Pred K I) : Prop extends X.GoodWeights h where
  prop {w : ℤ} {a : Type} [DecidableEq a] [Fintype a] [Nonempty a] {Y : RSys K I a}
    (hs : Y.Subquotient X) (hw : Y.PureWeight h w) : p w Y
public structure IsPolarization (i : I) (target : RSys K I Unit)
    (B : Matrix n n ℂ) : Prop where
  isHom : X.IsHom (X.dual.lineTwist target) B
  posDef : (B * (X.T i).val).PosDef
public def Polarizable (i : I) (target : RSys K I Unit) : Prop :=
  ∃ B, X.IsPolarization i target B
public def TateAction (t : RSys K I Unit) (h : HT → I) : Prop :=
  ∀ z, gl1 (t.T (h z)) = (z.1 * z.2)⁻¹
variable {X h} {w w' : ℤ} {t : RSys K I Unit}
variable {Y : RSys K I m}
lemma IsPolarization.isUnit {i : I} {B} (hB : X.IsPolarization i t B) : IsUnit B := by
  simpa only [Units.mul_inv_cancel_right] using
    hB.posDef.isUnit.mul (X.T i)⁻¹.isUnit
lemma IsPolarization.pos {i : I} {B} (hB : X.IsPolarization i t B)
    {x : n → ℂ} (hx : x ≠ 0) : 0 < star x ⬝ᵥ (B *ᵥ ((X.T i).val *ᵥ x)) := by
  rw [mulVec_mulVec]
  exact hB.posDef.dotProduct_mulVec_pos hx
lemma TateAction.pureWeight (ht : t.TateAction h) : t.PureWeight h (-2) := by
  intro z
  apply gl1.injective
  rw [ht, gl1_smul, map_one, mul_one, _root_.zpow_neg, zpow_ofNat, sq]
lemma TateAction.weil (ht : t.TateAction h) : t.T (h weilParam) = 1 := by
  apply gl1.injective
  rw [map_one, ht, inv_eq_one]
  apply Units.ext
  change Complex.I * -Complex.I = 1
  rw [mul_neg, Complex.I_mul_I, neg_neg]
lemma pureWeight_iff_mulVec :
    X.PureWeight h w ↔
      ∀ z : ℂˣ, ∀ x, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w) • x := by
  refine forall_congr' fun z => ?_
  rw [Units.ext_iff, ext_iff_mulVec, gl_smul_val, Units.val_one, Units.val_zpow_eq_zpow_val]
  simp_rw [smul_mulVec, one_mulVec]
lemma PureWeight.of_mono (hy : Y.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z x
  apply hi
  rw [mulVec_mulVec, hf.comm, ← mulVec_mulVec, hy, mulVec_smul]
lemma PureWeight.of_epi (hx : X.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hs : Function.Surjective f.mulVec) : Y.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z y
  obtain ⟨x, rfl⟩ := hs y
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, hx, mulVec_smul]
lemma PureWeight.subquotient (hy : Y.PureWeight h w) (hs : X.Subquotient Y) :
    X.PureWeight h w := by
  obtain ⟨_, _, _, _, hf, hi, hg, hsurj⟩ := hs
  exact (hy.of_mono hf hi).of_epi hg hsurj
variable (K h) in
lemma unit_pureWeight : (unit K I).PureWeight h 0 := by
  intro z
  rw [zpow_zero, one_smul, unit_T]
lemma PureWeight.sum (hx : X.PureWeight h w) (hy : Y.PureWeight h w) :
    (X.sum Y).PureWeight h w := by
  intro z
  rw [sum_T, hx, hy, glSum_smul, Prod.mk_one_one, map_one]
lemma PureWeight.tens (hx : X.PureWeight h w) (hy : Y.PureWeight h w') :
    (X.tens Y).PureWeight h (w + w') := by
  intro z
  rw [tens_T, hx, hy, glTens_smul_left, glTens_smul_right, Prod.mk_one_one,
    map_one, _root_.zpow_add, mul_smul]
lemma PureWeight.dual (hx : X.PureWeight h w) : X.dual.PureWeight h (-w) := by
  intro z
  rw [dual_T, hx, glDual_smul, map_one, _root_.zpow_neg]
lemma PureWeight.reindex (hx : X.PureWeight h w) (e : n ≃ m) :
    (X.reindex e).PureWeight h w := by
  intro z
  rw [reindex_T, hx, glReindex_smul, map_one]
lemma PureWeight.lineTwist (hx : X.PureWeight h w) (ht : t.PureWeight h w') :
    (X.lineTwist t).PureWeight h (w + w') := by
  rw [lineTwist_eq_tens]
  exact (hx.tens ht).reindex _
lemma PureWeight.linePow (ht : t.PureWeight h w) (a : ℤ) :
    (t.linePow a).PureWeight h (w * a) := by
  intro z
  rw [linePow_T, ht, gl_smul_zpow, _root_.one_zpow, _root_.zpow_mul]
lemma PureWeight.tateTwist (hx : X.PureWeight h w) (ht : t.TateAction h)
    (a : ℤ) : (X.tateTwist t a).PureWeight h (w - 2 * a) := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact hx.lineTwist (ht.pureWeight.linePow a)
lemma PureWeight.eq_of_act (hx : X.PureWeight h w) {x : n → ℂ} (hne : x ≠ 0)
    (ha : ∀ z : ℂˣ, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w') • x) : w = w' := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have he : (2 : ℂ) ^ w = 2 ^ w' :=
    smul_left_injective ℂ hne ((pureWeight_iff_mulVec.mp hx z x).symm.trans (ha z))
  exact (zpow_right_strictMono₀ one_lt_two).injective he
lemma PureWeight.unique [Nonempty n] (hx : X.PureWeight h w) (hx' : X.PureWeight h w') :
    w = w' :=
  hx.eq_of_act (one_ne_zero : (1 : n → ℂ) ≠ 0) (fun z => pureWeight_iff_mulVec.mp hx' z _)
lemma PureWeight.hodgePiece_eq_bot (hx : X.PureWeight h w) {i : ℤ × ℤ}
    (hne : w ≠ i.1 + i.2) : X.hodgePiece h i = ⊥ := by
  refine eq_bot_iff.mpr fun x hx' => ?_
  rw [Submodule.mem_bot]
  by_contra hxx
  refine hne (hx.eq_of_act hxx fun z => ?_)
  rw [mem_hodgePiece.mp hx', hodgeChar_apply, _root_.zpow_add₀ z.ne_zero]
lemma PureWeight.W_eq_bot (hx : X.PureWeight h w) (hlt : w' < w) :
    X.W h w' = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun _ hi => (hx.hodgePiece_eq_bot (hi.trans_lt hlt).ne').le)
lemma PureWeight.W_eq_top_of_exhaustive (hx : X.PureWeight h w)
    (hw : ⨆ i, X.hodgePiece h i = ⊤) : X.W h w = ⊤ := by
  refine top_unique ?_
  rw [← hw]
  refine iSup_le fun i => ?_
  by_cases he : w = i.1 + i.2
  · rw [he]
    exact X.hodgePiece_le_W h i
  · rw [hx.hodgePiece_eq_bot he]
    exact bot_le
lemma pureWeight_of_W (hlo : X.W h (w - 1) = ⊥) (hhi : X.W h w = ⊤) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec]
  intro z
  suffices ⊤ ≤ Module.End.eigenspace (X.T (h (z, z))).val.mulVecLin ((z : ℂ) ^ w) from
    fun _ => Module.End.mem_eigenspace_iff.mp (this trivial)
  rw [← hhi]
  refine iSup₂_le fun i hi => ?_
  rcases hi.eq_or_lt with he | hlt
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, ← he, zpow_add₀ z.ne_zero]
    exact mem_hodgePiece.mp hx (z, z)
  · exact le_trans (X.hodgePiece_le_W h i) <| le_trans
      (X.mono_W h (Int.le_sub_one_of_lt hlt))
      (hlo.trans_le bot_le)
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.Tate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹
@[simp]
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _
lemma hTate_P_apply : hTate.P () () = tatePeriod := rfl
@[simp]
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _
lemma hTate_tateAction : hTate.TateAction id := gl1_hTate_T
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.MixedTate
open Groups
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def TMatrix.toSys (p : TMatrix n) : HSys n where
  P := p.P
  T t := p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P
public def kummer (z : ℂ) : HSys (Fin 2) := (TMatrix.step 0 z).toSys
lemma kummer_P (z : ℂ) :
    (kummer z).P.val = !![tatePeriod, z; 0, 1] := by
  change (TMatrix.step _ _).P.val = _
  rw [TMatrix.step_P, zero_add, pow_one]
namespace TMatrix
variable (p : TMatrix n) (q : TMatrix m)
@[simp]
lemma toSys_P : p.toSys.P = p.P := rfl
lemma toSys_T (t : HT) :
    p.toSys.T t = p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P := rfl
lemma twist_toSys (k : ℤ) :
    (p.twist k).toSys = p.toSys.tateTwist hTate k := by
  have hp : (p.twist k).P = (tatePeriodUnit ^ k) • p.P := Units.ext (by
    rw [gl_smul_val, twist_val, Units.val_zpow_eq_zpow_val]; rfl)
  have hg (x : ℂˣ) :
      gradeUnit (p.twist k).deg x = (x ^ k) • gradeUnit p.deg x := Units.ext (by
    rw [gradeUnit_val, gl_smul_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (Units.ne_zero _), mul_comm])
  apply RSys.ext
  · rw [toSys_P, hp, RSys.tateTwist_P, gl1_hTate_P, toSys_P]
  · ext1 t
    rw [toSys_T, hp, hg, RSys.tateTwist_T, gl1_hTate_T, toSys_T,
      gl_smul_inv, gl_mul_smul, gl_smul_mul, gl_smul_mul,
      smul_inv_smul, gl_mul_smul, gl_smul_mul]
public def tate (k : ℤ) : TMatrix Unit where
  deg _ := k
  P := hTate.P ^ k
  triangular := by
    rintro ⟨⟩ ⟨⟩ _
    rw [if_pos rfl, ← gl1_val, map_zpow, gl1_hTate_P]
    simp
@[simp]
lemma tate_deg (k : ℤ) (i : Unit) : (tate k).deg i = k := rfl
lemma tate_P (k : ℤ) : (tate k).P = hTate.P ^ k := rfl
@[simp]
lemma tate_P_apply (k : ℤ) : (tate k).P () () = tatePeriod ^ k :=
  ((tate k).triangular _ _ le_rfl).trans (if_pos rfl)
lemma tate_toSys (k : ℤ) : (tate k).toSys = hTate.linePow k := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, gl_unit_comm _ (gradeUnit _ _), mul_assoc, inv_mul_cancel, mul_one]
  apply gl1.injective
  rw [RSys.linePow_T, map_zpow, gl1_hTate_T]
  exact Units.ext (by rw [gl1_val, gradeUnit_val, diagonal_apply_eq, tate_deg])
@[simp]
lemma tate_one_toSys : (tate 1).toSys = hTate := by rw [tate_toSys, RSys.linePow_one]
@[simp]
lemma tate_zero_toSys : (tate 0).toSys = RSys.unit qbar HT := by
  rw [tate_toSys, RSys.linePow_zero]
public def sum : TMatrix (n ⊕ m) where
  deg := Sum.elim p.deg q.deg
  P := glSum (p.P, q.P)
  triangular := by
    rintro (i|i) (j|j) hij
    · simpa [glSum_val] using p.triangular i j hij
    · simp [glSum_val]
    · simp [glSum_val]
    · simpa [glSum_val] using q.triangular i j hij
lemma sum_deg : (p.sum q).deg = Sum.elim p.deg q.deg := rfl
lemma sum_P : (p.sum q).P = glSum (p.P, q.P) := rfl
lemma grade_sum (x : ℂˣ) :
    gradeUnit (p.sum q).deg x = glSum (gradeUnit p.deg x, gradeUnit q.deg x) := by
  apply Units.ext
  rw [gradeUnit_val, glSum_val, gradeUnit_val, gradeUnit_val]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [diagonal_apply, sum_deg]
lemma sum_toSys : (p.sum q).toSys = p.toSys.sum q.toSys := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, sum_P, grade_sum, ← map_inv, ← map_mul, ← map_mul]
  rfl
public abbrev dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  p.toSys.dR q.toSys f
lemma dR_eq (f : Matrix m n ℂ) :
    p.dR q f = q.P.val * f * (p.P⁻¹).val := rfl
lemma dR_eq_iff (f d : Matrix m n ℂ) :
    p.dR q f = d ↔ q.P.val * f = d * p.P.val := by
  rw [dR_eq]
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma of_dR (f : Matrix m n ℂ) :
    (q.P⁻¹).val * p.dR q f * p.P.val = f := by
  rw [Matrix.mul_assoc, ← (p.dR_eq_iff q f _).mp rfl, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]
lemma dR_injective : Function.Injective (p.dR q) := by
  intro f g h
  rw [← of_dR p q f, h, of_dR]
lemma dR_mul_T (f : Matrix m n ℂ) (t : HT) :
    p.dR q (f * (p.toSys.T t).val) = p.dR q f * (gradeUnit p.deg ((t.1 * t.2)⁻¹)).val := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma dR_T_mul (f : Matrix m n ℂ) (t : HT) :
    p.dR q ((q.toSys.T t).val * f) = (gradeUnit q.deg ((t.1 * t.2)⁻¹)).val * p.dR q f := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
open scoped ComplexOrder in
lemma comm_iff (f : Matrix m n ℂ) :
    (∀ t, f * (p.toSys.T t).val = (q.toSys.T t).val * f) ↔
      ShiftHomog q.deg p.deg 0 (p.dR q f) := by
  simp_rw [← (dR_injective p q).eq_iff
    (a := f * (_ : Matrix n n ℂ)) (b := (_ : Matrix m m ℂ) * f), dR_mul_T, dR_T_mul, gradeUnit_val]
  constructor
  · intro h i j hij
    let u : ℂˣ := Units.mk0 2 (by norm_num)
    have e := congr($(h (u⁻¹, 1)) i j)
    simp only [mul_diagonal, diagonal_mul, mul_one, inv_inv, Units.val_zpow_eq_zpow_val] at e
    rw [mul_comm _ (p.dR q f i j)] at e
    by_contra hn
    have hmono := zpow_right_strictMono₀ (show (1 : ℂ) < u from one_lt_two)
    exact hij (sub_eq_zero.mpr (hmono.injective (mul_left_cancel₀ hn e)).symm)
  · intro h t
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [h hij, zero_mul, mul_zero]
variable {p q} {f : Matrix m n ℂ} {k : ℤ}
lemma dR_shiftGE_iff :
    ShiftGE q.deg p.deg k (p.dR q f) ↔ ShiftGE q.deg p.deg k f := by
  constructor
  · intro h
    rw [← of_dR p q f]
    exact (q.triangular_inv.ge.zero_mul h).mul_zero p.triangular.ge
  · intro h
    exact (q.triangular.ge.zero_mul h).mul_zero p.triangular_inv.ge
lemma dR_part (h : ShiftGE q.deg p.deg k f) :
    shiftPart q.deg p.deg k (p.dR q f) =
      (tatePeriod ^ k) • shiftPart q.deg p.deg k f := by
  have he := (q.triangular.ge.zero_mul h).part_mul p.triangular_inv.ge
  have he' := q.triangular.ge.part_mul h
  rw [zero_add] at he'
  rw [add_zero, he', q.triangular.part, p.triangular_inv.part] at he
  rw [dR_eq, he]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    mul_right_comm, shiftPart_apply]
  split
  · rw [← ‹_ = k›, zpow_sub₀ tatePeriod_ne_zero, _root_.inv_zpow, div_eq_mul_inv]
  · rw [mul_zero, mul_zero]
lemma dR_of_homog (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    p.dR q f = shiftPart q.deg p.deg 0 f := by
  simpa only [h.part_eq, _root_.zpow_zero, one_smul] using dR_part (dR_shiftGE_iff.mp h.ge)
lemma rat_dR_of_homog (hf : IsRationalPoint ℚ f)
    (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    IsRationalPoint ℚ (p.dR q f) := by
  rw [dR_of_homog h, isRationalPoint_matrix_iff]
  intro i j
  rw [shiftPart_apply]
  split
  · exact isRationalPoint_matrix_iff.mp hf i j
  · exact fun σ _ => map_zero σ
lemma isHom_iff :
    p.toSys.IsHom q.toSys f ↔
      IsRationalPoint ℚ f ∧ ShiftHomog q.deg p.deg 0 (p.dR q f) :=
  ⟨fun h => ⟨h.rat, (comm_iff p q f).mp h.comm⟩,
    fun ⟨hf,h⟩ => ⟨hf, (rat_dR_of_homog hf h).of_rat _, (comm_iff p q f).mpr h⟩⟩
lemma isHom_of_period (d : Matrix m n ℂ) (hf : IsRationalPoint ℚ f)
    (hd : ShiftHomog q.deg p.deg 0 d) (hp : q.P.val * f = d * p.P.val) :
    p.toSys.IsHom q.toSys f :=
  isHom_iff.mpr ⟨hf, ((dR_eq_iff ..).mpr hp).symm ▸ hd⟩
lemma shiftGE_of_isHom (h : p.toSys.IsHom q.toSys f) : ShiftGE q.deg p.deg 0 f :=
  dR_shiftGE_iff.mp (isHom_iff.mp h).2.ge
lemma dR_of_isHom (h : p.toSys.IsHom q.toSys f) :
    p.dR q f = shiftPart q.deg p.deg 0 f :=
  dR_of_homog (isHom_iff.mp h).2
lemma rat_dR_of_isHom (h : p.toSys.IsHom q.toSys f) : IsRationalPoint ℚ (p.dR q f) :=
  rat_dR_of_homog h.rat (isHom_iff.mp h).2
lemma dR_sv (h : p.toSys.IsHom q.toSys f) :
    p.dR q f * p.sv = q.sv * p.dR q f :=
  sv_intertwine p q _ f (isHom_iff.mp h).2 ((dR_eq_iff ..).mp rfl).symm
    (rat_dR_of_isHom h Complex.conjAe.toRingEquiv (.rat _))
    (h.rat Complex.conjAe.toRingEquiv (.rat _))
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Reindex ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix
open Matrix Groups
variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]
variable (p : TMatrix n) (e : n ≃ m)
public def reindex : TMatrix m where
  deg i := p.deg (e.symm i)
  P := glReindex e p.P
  triangular i j h := by simpa using p.triangular _ _ h
@[simp] theorem reindex_deg (i) : (p.reindex e).deg i = p.deg (e.symm i) := rfl
theorem reindex_P : (p.reindex e).P = glReindex e p.P := rfl
theorem reindex_apply (i j) :
    (p.reindex e).P i j = p.P (e.symm i) (e.symm j) := rfl
@[simp] theorem reindex_refl : p.reindex (.refl _) = p := rfl
theorem reindex_trans (f : m ≃ k) : p.reindex (e.trans f) = (p.reindex e).reindex f := rfl
@[simp] theorem reindex_symm : (p.reindex e).reindex e.symm = p := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]
theorem grade_reindex (x : ℂˣ) :
    gradeUnit (p.reindex e).deg x = glReindex e (gradeUnit p.deg x) := by
  apply Units.ext
  rw [glReindex_val, gradeUnit_val, gradeUnit_val]
  ext
  simp [diagonal_apply]
theorem reindex_toSys : (p.reindex e).toSys = p.toSys.reindex e := by
  refine RSys.ext rfl (funext fun t => ?_)
  rw [RSys.reindex_T, toSys_T, toSys_T, reindex_P, grade_reindex, map_mul, map_mul, map_inv _ p.P]
end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Matrix ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Complex Matrix MixedTate
public def letter : Word Unit 1 := ⟨[()], le_rfl⟩
public def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩
@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl
theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw
theorem extSeries {A : Type*} [Zero A] {x y : TWords A Unit 1}
    (h : x letter = y letter) (g : x empty = y empty) : x = y := by
  apply Series.coeff_injective
  funext i
  rw [Series.coeff_eq, Series.coeff_eq]
  cases i using casesWord
  · exact h
  · exact g
public def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]
@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1
variable (ℓ : ℂ)
public def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv
theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]
theorem matrix_toSys : (matrix ℓ).toSys = (kummer ℓ).reindex wordEquiv :=
  TMatrix.reindex_toSys ..
theorem matrix_deg (i) : (matrix ℓ).deg i = (i.val.length : ℤ) := by
  cases i using casesWord <;> simp [matrix, TMatrix.step_deg]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
private theorem hol_eq
    (γ : πpath (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y)) (n : ℤ)
    (hn : iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()] = ℓ + n * tatePeriod) :
    poleHolonomy (poleMap (puncture k) ι) (.fin 1) γ =
      (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty := by
  apply extSeries <;>
    rw [Series.add_apply, Series.smul_apply, wordColumn_coeff, wordColumn_coeff,
      poleHolonomy, holonomy_apply _ _ (BWord.allows_length _)] <;>
    simp [hn, matrix_apply, add_comm, Rat.smul_def]
theorem isPathMatrix (h : exp ℓ = y (t k) / x (t k)) :
    IsPathMatrix (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1 (matrix ℓ) := by
  refine ⟨matrix_deg ℓ, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · let V := ordinaryRat (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1
    have hmem (n : ℤ) :
        (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty ∈ V := by
      have hn : exp (ℓ + n * tatePeriod) = y (t k) / x (t k) := by
        rw [← h, exp_add, exp_int_mul, exp_tatePeriod, _root_.one_zpow, mul_one]
      rw [← hol_eq _ _ _ (single_expPath _ hn)]
      exact poleHolonomy_mem _ _ _
    have he : wordColumn (matrix ℓ) empty ∈ V := by simpa using hmem 0
    rintro _ ⟨w,rfl⟩
    cases w using casesWord
    · simpa using V.sub_mem (hmem 1) he
    · exact he
  · rintro _ ⟨γ,rfl⟩
    have he : exp (iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()]) = exp ℓ := by
      simp [exp_single_pole, h, poleEquiv_apply]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    dsimp only [SetLike.mem_coe]
    rw [hol_eq _ _ _ hn]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
      (Submodule.subset_span ⟨_,rfl⟩)
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basis ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace PathBasis
theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]
end PathBasis
namespace GM
open Matrix Complex
theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
public abbrev forms (k : Type) [Field k] := poleDlog (puncture k)
public def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P
variable [CurveTopo] [Perfect] [FreeLine] {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}
theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp
    exact H.trans g
  · rw [b.compGL_triangular B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading B _ _ _ _ _ rfl]
    rfl
theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (if_pos rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve
    exact ⟨b, aligned_of hg (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of (by rw [hc, hg]) (by rw [hr, regularWord_expPath])⟩
theorem Aligned.log_eq (h : Aligned b x y ℓ) (γ : πpath x y) :
    regularWord γ [ω k] = tatePeriod * (b.betti ℤ 1 γ [()] : ℂ) + ℓ := by
  have H := congrFun (b.compGL_betti (poleDlog_basis (puncture k) ι) _ γ) letter
  rw [h, regularHolonomy_coeff, Matrix.mulVec, dotProduct, sumWord, Series.coeff_eq,
    Series.coeff_eq] at H
  simp [matrix_apply] at H
  rw [← b.map_betti (Int.castRingHom ℂ)] at H
  simpa [-PathBasis.map_betti] using H.symm
end GM
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v
public structure Site where
  Obj : Type u
  [cat : Category.{0} Obj]
  pt : Type u
  ptOver : Obj → pt → Type
  map {U V : Obj} (f : U ⟶ V) (p : pt) : ptOver U p → ptOver V p
  map_id {U : Obj} (p : pt) (x : ptOver U p) : map (𝟙 U) p x = x
  map_comp {U V W : Obj} (f : U ⟶ V) (g : V ⟶ W) (p : pt) (x : ptOver U p) :
    map ((f ≫ g)) p x = map g p (map f p x)
  inhabited (p : pt) : ∃ U, Nonempty (ptOver U p)
  refine_pair {p : pt} {U V : Obj} (x : ptOver U p) (y : ptOver V p) :
    ∃ (W : Obj) (z : ptOver W p) (f : W ⟶ U) (g : W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V : Obj} (f g : U ⟶ V) {p : pt} (x : ptOver U p) :
    map f p x = map g p x →
    ∃ (W : Obj) (z : ptOver W p) (i : W ⟶ U), map i p z = x ∧ (i ≫ f) = (i ≫ g)
public noncomputable instance _inst_9602_cat_1.{_su0} : (self : OAI.NumberTheory.Transcendence.Site.{_su0}) → CategoryTheory.Category.{0, _su0} (OAI.NumberTheory.Transcendence.Site.Obj.{_su0} self) := @_root_.OAI.NumberTheory.Transcendence.Site.cat.{_su0}
@[simp] theorem _simp_9602_map_id_2.{_su0} : ∀ (self : OAI.NumberTheory.Transcendence.Site.{_su0}) {U : OAI.NumberTheory.Transcendence.Site.Obj.{_su0} self} (p : OAI.NumberTheory.Transcendence.Site.pt.{_su0} self) (x : OAI.NumberTheory.Transcendence.Site.ptOver.{_su0} self U p), Eq.{1} (OAI.NumberTheory.Transcendence.Site.map.{_su0} self (CategoryTheory.CategoryStruct.id.{0, _su0} U) p x) x := @_root_.OAI.NumberTheory.Transcendence.Site.map_id.{_su0}
@[simp] theorem _simp_9602_map_comp_3.{_su0} : ∀ (self : OAI.NumberTheory.Transcendence.Site.{_su0}) {U V W : OAI.NumberTheory.Transcendence.Site.Obj.{_su0} self} (f : Quiver.Hom.{0, _su0} U V) (g : Quiver.Hom.{0, _su0} V W) (p : OAI.NumberTheory.Transcendence.Site.pt.{_su0} self) (x : OAI.NumberTheory.Transcendence.Site.ptOver.{_su0} self U p), Eq.{1} (OAI.NumberTheory.Transcendence.Site.map.{_su0} self (CategoryTheory.CategoryStruct.comp.{0, _su0} f g) p x) (OAI.NumberTheory.Transcendence.Site.map.{_su0} self g p (OAI.NumberTheory.Transcendence.Site.map.{_su0} self f p x)) := @_root_.OAI.NumberTheory.Transcendence.Site.map_comp.{_su0}
public abbrev Site.Fam (S : Site) (A : S.pt → Type*) (U : S.Obj) :=
  ∀ p, S.ptOver U p → A p
public structure Sheets {S : Site.{u}} (A : S.pt → Type v) where
  Good {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U : S.Obj} {s : S.Fam A U} (h : ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))) : Good s
  exists_good {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Good s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Good s) (ht : Good t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)
namespace Sheets
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
public def Global (a : Sheets A) (s : ∀ p, A p) : Prop :=
  ∀ U, a.Good (U := U) (fun p _ => s p)
public def Map (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, a.Good s → b.Good (fun p x => f p (s p x))
public def Map₂ (a : Sheets A) (b : Sheets B) (c : Sheets C) (f : ∀ p, A p → B p → C p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄,
    a.Good s → b.Good t → c.Good (fun p x => f p (s p x) (t p x))
public structure Hom (a : Sheets A) (b : Sheets B) where
  app : ∀ p, A p → B p
  map : a.Map b app
theorem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.ext.{_su0, _su1, _su2} {S : OAI.NumberTheory.Transcendence.Site.{_su2}} {A : OAI.NumberTheory.Transcendence.Site.pt.{_su2} S → Type _su0} {B : OAI.NumberTheory.Transcendence.Site.pt.{_su2} S → Type _su1} {a : OAI.NumberTheory.Transcendence.Sheets.{_su2, _su0} A} {b : OAI.NumberTheory.Transcendence.Sheets.{_su2, _su1} B} {x y : OAI.NumberTheory.Transcendence.Sheets.Hom.{_su0, _su1, _su2} a b} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.Sheets.Hom.app.{_su0, _su1, _su2} x) (OAI.NumberTheory.Transcendence.Sheets.Hom.app.{_su0, _su1, _su2} y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.ext_iff.{_su0, _su1, _su2} {S : OAI.NumberTheory.Transcendence.Site.{_su2}} {A : OAI.NumberTheory.Transcendence.Site.pt.{_su2} S → Type _su0} {B : OAI.NumberTheory.Transcendence.Site.pt.{_su2} S → Type _su1} {a : OAI.NumberTheory.Transcendence.Sheets.{_su2, _su0} A} {b : OAI.NumberTheory.Transcendence.Sheets.{_su2, _su1} B} {x y : OAI.NumberTheory.Transcendence.Sheets.Hom.{_su0, _su1, _su2} a b} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.Sheets.Hom.app.{_su0, _su1, _su2} x) (OAI.NumberTheory.Transcendence.Sheets.Hom.app.{_su0, _su1, _su2} y) := by cases x; cases y; simp
public instance {a : Sheets A} {b : Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p, A p → B p) :=
  ⟨Hom.app⟩
end Sheets
public structure Sh (S : Site.{u}) where
  carrier : S.pt → Type v
  sheets : Sheets carrier
variable {S : Site}
public instance {S : Site.{u}} : CoeFun (Sh.{u,v} S) (fun _ => S.pt → Type v) :=
  ⟨Sh.carrier⟩
public abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets
public structure Geom (S : Site) (T : Site) where
  pt : S.pt → T.pt
  overS (U : T.Obj) : Sheets (S := S) (fun p => T.ptOver U (pt p))
  map {U V : T.Obj} (f : U ⟶ V) :
    (overS U).Map (overS V) (fun p => T.map f (pt p))
public class Sheets.Additive {A : S.pt → Type*} [∀ p, AddCommGroup (A p)] (a : Sheets A) : Prop where
  zero : a.Global (fun _ => 0)
  add : a.Map₂ a a (fun _ => (· + ·))
  neg : a.Map a (fun _ => (- ·))
public instance {T : Site} : CoeFun (Geom S T) (fun _ => S.pt → T.pt) :=
  ⟨Geom.pt⟩
public structure AbSh (S : Site.{u}) where
  stalk : S.pt → AddCommGrpCat.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
public noncomputable instance _inst_9602_additive_4.{_su0, _su1} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_su0}} (self : OAI.NumberTheory.Transcendence.AbSh.{_su0, _su1} S), OAI.NumberTheory.Transcendence.Sheets.Additive.{_su1, _su0} (OAI.NumberTheory.Transcendence.AbSh.sheets.{_su0, _su1} self) := @_root_.OAI.NumberTheory.Transcendence.AbSh.additive.{_su0, _su1}
public abbrev AbSh.toSh (A : AbSh S) : Sh S := ⟨_, A.sheets⟩
public structure AbSh.Hom (A : AbSh S) (B : AbSh S) where
  app : ∀ p, A.stalk p →+ B.stalk p
  map : A.sheets.Map B.sheets (fun p => app p)
theorem _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.ext_iff.{_su0, _su1, _su2} {S : OAI.NumberTheory.Transcendence.Site.{_su0}} {A : OAI.NumberTheory.Transcendence.AbSh.{_su0, _su1} S} {B : OAI.NumberTheory.Transcendence.AbSh.{_su0, _su2} S} {x y : OAI.NumberTheory.Transcendence.AbSh.Hom.{_su0, _su1, _su2} A B} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.AbSh.Hom.app.{_su0, _su1, _su2} x) (OAI.NumberTheory.Transcendence.AbSh.Hom.app.{_su0, _su1, _su2} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.ext.{_su0, _su1, _su2} {S : OAI.NumberTheory.Transcendence.Site.{_su0}} {A : OAI.NumberTheory.Transcendence.AbSh.{_su0, _su1} S} {B : OAI.NumberTheory.Transcendence.AbSh.{_su0, _su2} S} {x y : OAI.NumberTheory.Transcendence.AbSh.Hom.{_su0, _su1, _su2} A B} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.AbSh.Hom.app.{_su0, _su1, _su2} x) (OAI.NumberTheory.Transcendence.AbSh.Hom.app.{_su0, _su1, _su2} y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Basic ===
section
section
noncomputable section
universe u
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}
namespace Sheets
public def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)
public structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)
theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩
theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)
public structure Frame (a : Sheets A) (U : S.Obj) (I : Type*) where
  equiv (p : S.pt) (x : S.ptOver U p) : I ≃ A p
  good (i : I) : a.Good (fun p x => equiv p x i)
variable {U V : S.Obj} {I : Type*} {J : Type*}
public instance : CoeFun (a.Frame U I) (fun _ => ∀ p, S.ptOver U p → (I ≃ A p)) :=
  ⟨Frame.equiv⟩
public def Frame.res (e : a.Frame U I) (f : V ⟶ U) : a.Frame V I :=
  ⟨fun p y => e p (S.map f p y), fun i => a.res f (e.good i)⟩
public def Frame.relabel (e : a.Frame U I) (f : J ≃ I) : a.Frame U J :=
  ⟨fun p y => f.trans (e p y), fun i => e.good (f i)⟩
theorem IsLocal.frame (ha : a.IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : a.Frame U (A p)), e p x = .refl _ := by
  obtain ⟨U, x, e, he⟩ := ha p
  exact ⟨U, x, Frame.relabel ⟨e, he⟩ (e p x).symm, Equiv.symm_trans_self _⟩
theorem IsLocal.refine_frame (ha : a.IsLocal) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) (e : a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _ := by
  obtain ⟨W, z, d, hd⟩ := ha.frame p
  obtain ⟨V, y, f, g, hy, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, f, d.res g, hy, hd⟩
theorem IsLocal.of_frames
    (h : ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p) (I : Type*), Nonempty (a.Frame U I)) :
    a.IsLocal := by
  intro p
  obtain ⟨U, x, I, ⟨e⟩⟩ := h p
  let d := e.relabel (e p x).symm
  exact ⟨U, x, d, d.good⟩
public def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩
theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa
theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs
theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)
theorem IsLocal.reindex (ha : a.IsLocal) (e : ∀ p, A p ≃ B p) : (a.reindex e).IsLocal :=
  ha.of_map e (a.map_reindex e)
end Sheets
namespace Site
public structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal
public abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)
theorem FTest.lisse (T : FTest S) : T.sheets.Lisse :=
  ⟨T.isLocal, fun _ => inferInstance⟩
public structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site
namespace Sheets.Lisse
public structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)
theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩
public def model (ha : a.Lisse) : Model a := ha.nonempty_model.some
end Sheets.Lisse
namespace Site.FPath
variable {x y z w : S.pt}
public def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)
theorem tr_map (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p} (hf : a.Map b f) (i : A x) :
    g.tr hb (f x i) = f y (g.tr ha i) := by
  let f' : ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr, f'] using g.natural f' (ha.model.equiv x i)
theorem tr_hom (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    (f : a.Hom b) (i : A x) : g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i
theorem tr_test (g : S.FPath x y) (T : FTest S) : g.tr T.lisse = g.test T := by
  ext i
  have h := g.natural (T := T) (R := T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p, T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr, h]
theorem test_ext {g h : S.FPath x y} (H : ∀ T, g.test T = h.test T) : g = h := by
  cases g; cases h
  congr; exact funext H
theorem ext {g h : S.FPath x y}
    (H : ∀ {A : S.pt → Type} {a : Sheets A} (ha : a.Lisse), g.tr ha = h.tr ha) :
    g = h := test_ext fun T => by simpa only [tr_test] using H T.lisse
protected def refl (x : S.pt) : S.FPath x x := ⟨fun _ => .refl _, fun _ _ => rfl⟩
protected def trans (g : S.FPath x y) (h : S.FPath y z) : S.FPath x z where
  test T := (g.test T).trans (h.test T)
  natural f i := by simp [natural]
protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]
@[simp]
theorem tr_refl (x : S.pt) (ha : a.Lisse) : (FPath.refl x).tr ha = .refl _ := by
  ext; simp [tr, FPath.refl]
@[simp]
theorem tr_trans (g : S.FPath x y) (h : S.FPath y z) (ha : a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha) := by
  ext; simp [tr, FPath.trans]
@[simp]
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl
@[simp] theorem refl_trans (g : S.FPath x y) : (FPath.refl x).trans g = g := by apply FPath.ext; simp
@[simp] theorem trans_refl (g : S.FPath x y) : g.trans (.refl y) = g := by apply FPath.ext; simp
@[simp] theorem symm_trans (g : S.FPath x y) : g.symm.trans g = .refl y := by apply FPath.ext; simp
@[simp] theorem trans_symm (g : S.FPath x y) : g.trans g.symm = .refl x := by apply FPath.ext; simp
@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl
theorem symm_trans_rev (g : S.FPath x y) (h : S.FPath y z) :
    (g.trans h).symm = h.symm.trans g.symm := rfl
theorem trans_assoc (g : S.FPath x y) (h : S.FPath y z) (k : S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k) := rfl
public instance : Group (S.FPath x x) where
  mul g h := h.trans g
  one := .refl x
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm
theorem mul_def (g h : S.FPath x x) : g * h = h.trans g := rfl
theorem inv_def (g : S.FPath x x) : g⁻¹ = g.symm := rfl
theorem one_def : (1 : S.FPath x x) = .refl x := rfl
protected def cast (h : x = y) : S.FPath x y := h ▸ .refl _
theorem tr_cast (ha : a.Lisse) (h : x = y) :
    (FPath.cast h).tr ha = Equiv.cast (congrArg A h) := by
  subst y; exact tr_refl x ha
end Site.FPath
namespace Site
public def Clopen (S : Site) (P : S.pt → Prop) : Prop :=
  ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → (P p ↔ P q)
public def Preconnected (S : Site) : Prop :=
  ∀ ⦃P⦄, S.Clopen P → ∀ p q, (P p ↔ P q)
end Site
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Basic ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
namespace Site
theorem refine_square (S : Site) {U V W : S.Obj} (f : V ⟶ U) (g : W ⟶ U)
    {p : S.pt} (x : S.ptOver V p) (y : S.ptOver W p) (h : S.map f p x = S.map g p y) :
    ∃ (Z : S.Obj) (z : S.ptOver Z p) (i : Z ⟶ V) (j : Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ (i ≫ f) = (j ≫ g) := by
  obtain ⟨Z, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨Z', z', k, rfl, e⟩ := S.refine_eq ((i ≫ f)) ((j ≫ g)) z (by simpa using h)
  exact ⟨Z', z', (k ≫ i), (k ≫ j), S.map_comp .., S.map_comp .., by simpa using e⟩
end Site
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}
namespace Sheets
lemma Good.congr {s t : S.Fam A U} (hs : a.Good s)
    (h : ∀ p x, s p x = t p x) : a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs
lemma Good.res {s : S.Fam A U} (hs : a.Good s) (f : V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs
lemma exists_good_over (a : Sheets A) {p : S.pt} (x : S.ptOver U p) (v : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : S.Fam A V, a.Good s ∧ s p y = v := by
  obtain ⟨W, z, t, ht, rfl⟩ := a.exists_good v
  obtain ⟨V, y, i, j, rfl, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, i, rfl, _, ht.res j, rfl⟩
lemma Map.id (a : Sheets A) : a.Map a (fun _ x => x) :=
  fun _ _ h => h
lemma Map.comp {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hg : b.Map c g) (hf : a.Map b f) : a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)
lemma Map.global {f : ∀ p, A p → B p} (hf : a.Map b f) {s : ∀ p, A p} (hs : a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, (j ≫ i), S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'
lemma ext {a a' : Sheets A} (h : ∀ U (s : S.Fam A U), a.Good s ↔ a'.Good s) :
    a = a' := by
  have e : @a.Good = @a'.Good := funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl
lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩
public def id (a : Sheets A) : a.Hom a := ⟨_, Map.id _⟩
public def Hom.comp (g : b.Hom c) (f : a.Hom b) : a.Hom c :=
  ⟨_, g.map.comp f.map⟩
@[simp] lemma id_app (a : Sheets A) (p : S.pt) (x : A p) : a.id p x = x := rfl
@[simp] lemma Hom.comp_app (g : b.Hom c) (f : a.Hom b) (p : S.pt) (x : A p) :
    g.comp f p x = g p (f p x) := rfl
public structure Basis (A : S.pt → Type*) where
  Basic {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Basic s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Basic s) (ht : Basic t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)
namespace Basis
variable (e : Basis A)
public def Local (s : S.Fam A U) : Prop :=
  ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))
lemma local_of_basic {s : S.Fam A U} (h : e.Basic s) : e.Local s :=
  fun p x => ⟨U, x, 𝟙 U, S.map_id p x, e.res _ h⟩
lemma local_res {s : S.Fam A U} (h : e.Local s) (f : V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)) := by
  intro p x
  obtain ⟨W, y, g, he, hb⟩ := h p (S.map f p x)
  obtain ⟨Z, z, i, j, hx, _, sq⟩ := S.refine_square f g x y he.symm
  refine ⟨Z, z, i, hx, ?_⟩
  simpa only [← S.map_comp, sq] using e.res j hb
public def generate : Sheets A where
  Good := e.Local
  res f _ h := e.local_res h f
  locality h p x := by
    obtain ⟨V, y, i, rfl, h'⟩ := h p x
    obtain ⟨W, z, j, rfl, hb⟩ := h' p y
    exact ⟨W, z, (j ≫ i), S.map_comp .., by simpa using hb⟩
  exists_good v := by
    obtain ⟨U, x, s, hs, h⟩ := e.exists_basic v
    exact ⟨U, x, s, e.local_of_basic hs, h⟩
  local_eq hs ht _ x h := by
    obtain ⟨V, y, i, rfl, hsb⟩ := hs _ x
    obtain ⟨W, z, j, rfl, htb⟩ := e.local_res ht i _ y
    obtain ⟨Z, z', k, rfl, he⟩ := e.local_eq (e.res j hsb) htb z h
    exact ⟨Z, z', (k ≫ j ≫ i), by simp, by simpa using he⟩
lemma good {s : S.Fam A U} (h : e.Basic s) : e.generate.Good s :=
  e.local_of_basic h
lemma map {f : ∀ p, A p → B p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, e.Basic s → b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, i, h', hb⟩ := hs p x
  exact ⟨V, y, i, h', h hb⟩
lemma map₂ (e' : Basis B) {f : ∀ p, A p → B p → C p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄, e.Basic s → e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f := by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V, y, i, rfl, hs'⟩ := hs p x
  obtain ⟨W, z, j, rfl, ht'⟩ := (ht.res i) p y
  exact ⟨W, z, (j ≫ i), S.map_comp .., by simpa using h (e.res j hs') ht'⟩
end Basis
end Sheets
namespace Site
public def chartBasis (S : Site) (U : S.Obj) : Sheets.Basis (S.ptOver U) where
  Basic {V} s := ∃ f : V ⟶ U, S.map f = s
  res g _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨(g ≫ f), funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x := ⟨U, x, S.map (𝟙 U), ⟨𝟙 U, rfl⟩, S.map_id ..⟩
  local_eq hs ht _ x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, y, i, e, hi⟩ := S.refine_eq f g x h
    exact ⟨W, y, i, e, fun q z => by rw [← S.map_comp, ← S.map_comp, hi]⟩
public def chart (S : Site) (U : S.Obj) : Sheets (S.ptOver U) :=
  (S.chartBasis U).generate
lemma chart_good (S : Site) {U V : S.Obj} (f : V ⟶ U) : (S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f, rfl⟩
lemma chart_good_id (S : Site) (U : S.Obj) :
    (S.chart U).Good (U := U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..
end Site
namespace Sheets
lemma Good.map {s : S.Fam A U} (hs : a.Good s) : (S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f, rfl⟩; exact hs.res f)
lemma Map.good {s : S.Fam A U} (hs : (S.chart U).Map a s) : a.Good s :=
  hs (S.chart_good_id U)
public abbrev Sec (a : Sheets A) (U : S.Obj) := (S.chart U).Hom a
public def mkSec (a : Sheets A) (s : S.Fam A U) (hs : a.Good s) : a.Sec U :=
  ⟨s, hs.map⟩
@[simp] lemma mkSec_app (s : S.Fam A U) (hs : a.Good s) :
    (a.mkSec s hs).app = s := rfl
lemma Hom.good (s : a.Sec U) : a.Good s :=
  s.map.good
public def Hom.res (s : a.Sec U) (i : V ⟶ U) : a.Sec V :=
  a.mkSec _ (s.good.res i)
@[simp] lemma Hom.res_app (s : a.Sec U) (i : V ⟶ U) (p : S.pt) (x : S.ptOver V p) :
    s.res i p x = s p (S.map i p x) := rfl
public def constBasis (S : Site) (X : Type*) : Basis (fun _ : S.pt => X) where
  Basic s := ∃ x : X, s = fun _ _ => x
  res _ _ hs := by obtain ⟨x, rfl⟩ := hs; exact ⟨x, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨U, y.some, fun _ _ => x, ⟨x, rfl⟩, rfl⟩
  local_eq hs ht _ x h := by
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    exact ⟨_, x, 𝟙 _, S.map_id .., fun _ _ => h⟩
public def const (S : Site) (X : Type*) : Sheets (fun _ : S.pt => X) :=
  (constBasis S X).generate
lemma global_const {X : Type*} (S : Site) (x : X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x, rfl⟩
lemma map_from_const {X : Type*} {f : ∀ p, X → A p}
    (h : ∀ x, a.Global (fun p => f p x)) : (const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x, rfl⟩; exact h x U)
lemma map_const (S : Site) {X Y : Type*} (f : X → Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _
lemma map₂_const (S : Site) {X Y Z : Type*} (f : X → Y → Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact global_const S _ U)
public abbrev Sections (a : Sheets A) := (const S Unit).Hom a
public def mkGlobal (a : Sheets A) (s : ∀ p, A p) (hs : a.Global s) : a.Sections :=
  ⟨fun p _ => s p, map_from_const fun _ => hs⟩
@[simp] lemma mkGlobal_app (s : ∀ p, A p) (hs : a.Global s) (p : S.pt) :
    a.mkGlobal s hs p () = s p := rfl
lemma Hom.isGlobal (s : a.Sections) : a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())
end Sheets
public def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩
public def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩
public def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩
namespace Sheets
public instance const_additive (S : Site) (X : Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero := global_const S 0
  add := map₂_const S _
  neg := map_const S _
section
variable [∀ p, AddCommGroup (A p)]
lemma global_zero (a : Sheets A) [ha : a.Additive] : a.Global 0 := ha.zero
lemma good_zero (a : Sheets A) [a.Additive] (U : S.Obj) : a.Good (U := U) 0 :=
  a.global_zero U
variable [ha : a.Additive] {s t : S.Fam A U}
lemma Good.add (hs : a.Good s) (ht : a.Good t) : a.Good (s + t) := ha.add hs ht
lemma Good.neg (hs : a.Good s) : a.Good (-s) := ha.neg hs
lemma Good.sub (hs : a.Good s) (ht : a.Good t) : a.Good (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
lemma Good.nsmul (hs : a.Good s) (n : ℕ) : a.Good (n • s) := by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs
lemma Good.zsmul (hs : a.Good s) (z : ℤ) : a.Good (z • s) := by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg
end
namespace Hom
lemma app_injective : Function.Injective (fun f : a.Hom b => f.app) := by
  intro f g h
  exact Hom.ext h
variable [∀ p, AddCommGroup (B p)] [b.Additive]
public instance : Zero (a.Hom b) :=
  ⟨⟨0, fun _ _ _ => b.good_zero _⟩⟩
public instance : Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
public instance : Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩
public instance : Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
public instance : SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩
public instance : SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩
public instance : AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : a.Hom b).app = 0 := rfl
@[simp] lemma add_app (f g : a.Hom b) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : a.Hom b) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : a.Hom b) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : a.Hom b) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : a.Hom b) : (z • f).app = z • f.app := rfl
end Hom
public def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl
end Sheets
namespace AbSh
public abbrev Sec (A : AbSh S) (U : S.Obj) := A.sheets.Sec U
public abbrev Sections (A : AbSh S) := A.sheets.Sections
public def const (S : Site) (X : Type*) [AddCommGroup X] : AbSh S where
  stalk _ := AddCommGrpCat.of X
  sheets := Sheets.const S X
  additive := Sheets.const_additive S X
end AbSh
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Geom ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}
lemma lift_pair {W : T.Obj}
    (u : (f.overS U).Sec D) (v : (f.overS V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.overS W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.overS W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.overS U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.overS V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', (m ≫ l ≫ k), (f.overS W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'
public def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.overS U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.overS U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x ((k ≫ i)) ((k ≫ j)) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')
public def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate
lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.overS U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.overS U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)
lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)
lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.overS U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩
lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.overS U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']
lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)
lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.overS U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)
lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)
public instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg
public def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩
public def pullSec (s : a.Sec U) : (f.overS U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩
public def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)
@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl
public def pullSh (F : Sh T) : Sh S := ⟨_, f.pullSheets F.sheets⟩
public def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets
public def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  overS U := g.pullSheets (f.overS U)
  map i := g.pull_map (f.map i)
public def id (S : Site) : Geom S S where
  pt p := p
  overS := S.chart
  map i := (S.chart_good i).map
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.overS U).Map (g.overS U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl
lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map
lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map
lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _
@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _
@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _
lemma comp_pt (g : Geom R S) (p : R.pt) : (f.comp g) p = f (g p) := rfl
lemma id_pt (p : T.pt) : id T p = p := rfl
end Geom
lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Near ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
namespace Site
theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨(f ≫ k), by simpa⟩
variable {S : Site} {p : S.pt} {U V : S.Obj}
public abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)
namespace Near
variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}
theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩
theorem self (hp : Near x P) : P p x := by
  obtain ⟨_, y, _, rfl, h⟩ := hp
  exact h p y
theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩
theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, (g ≫ f), by simp, by simpa⟩
theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩
theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)
theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih
end Near
end Site
namespace Sheets
variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}
theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e
public def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2
theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩
theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1
theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2
theorem Map.pair {f : ∀ p, C p → A p} {g : ∀ p, C p → B p}
    (hf : c.Map a f) (hg : c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x, g p x)) :=
  fun _ _ h => ⟨hf h, hg h⟩
theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2
theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)
public instance [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}
public def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h
theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i
theorem Map.pi {d : ∀ i, Sheets (D i)} {f : ∀ i p, A p → D i p} (hf : ∀ i, a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v) := fun _ _ h i => hf i h
public instance {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg
theorem _root_.OAI.NumberTheory.Transcendence.Geom.pull_prod {R : Site} (f : Geom R S)
    (a : Sheets A) (b : Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))
theorem _root_.OAI.NumberTheory.Transcendence.Geom.pull_pi {R : Site} (f : Geom R S)
    (d : ∀ i, Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))
end Sheets
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}
namespace Sheets
theorem isLocal_const (S : Site) (I : Type*) : (const S I).IsLocal := by
  intro p
  obtain ⟨U, x⟩ := S.inhabited p
  exact ⟨U, x.some, fun _ _ => .refl I, fun i => global_const S i U⟩
theorem lisse_const (S : Site) (I : Type*) [Finite I] : (const S I).Lisse :=
  ⟨isLocal_const _ _, fun _ => inferInstance⟩
public def Frame.prod (e : a.Frame U I) (f : b.Frame U J) : (a.prod b).Frame U (I × J) where
  equiv p x := (e p x).prodCongr (f p x)
  good ij := ⟨e.good ij.1, f.good ij.2⟩
theorem IsLocal.prod (ha : a.IsLocal) (hb : b.IsLocal) : (a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame p
    obtain ⟨V, y, g, f, -⟩ := hb.refine_frame x
    exact ⟨V, y, _, ⟨(e.res g).prod f⟩⟩
theorem Lisse.prod (ha : a.Lisse) (hb : b.Lisse) : (a.prod b).Lisse where
  isLocal := ha.isLocal.prod hb.isLocal
  finite p := have := ha.finite p; have := hb.finite p; inferInstance
public def Frame.pi {M : ι → Type*} (e : ∀ i, (d i).Frame U (M i)) :
    (pi d).Frame U (∀ i, M i) where
  equiv p x := Equiv.piCongrRight fun i => e i p x
  good m i := (e i).good (m i)
theorem family_frame (hd : ∀ i, (d i).IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : ∀ i, (d i).Frame U (D i p)),
      ∀ i, e i p x = .refl _ := by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U, x, f, h⟩ := S.refine_family y
  exact ⟨U, x, fun i => (e i).res (f i), fun i => by simp [Frame.res, h, he]⟩
theorem IsLocal.pi (hd : ∀ i, (d i).IsLocal) : (pi d).IsLocal :=
  of_frames fun p => let ⟨_, x, e, _⟩ := family_frame hd p; ⟨_, x, _, ⟨.pi e⟩⟩
theorem Lisse.pi (hd : ∀ i, (d i).Lisse) : (pi d).Lisse where
  isLocal := IsLocal.pi fun i => (hd i).isLocal
  finite p := have := fun i => (hd i).finite p; inferInstance
public def Frame.pull (e : a.Frame U I) (f : Geom R S) {V : R.Obj} (u : (f.overS U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x := e (f p) (u p x)
  good i := f.pull_good u.good (e.good i)
theorem IsLocal.pull (ha : a.IsLocal) (f : Geom R S) : (f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame (f p)
    obtain ⟨V, y, u, hu, -⟩ := (f.overS U).exists_good x
    exact ⟨V, y, _, ⟨e.pull f (mkSec _ u hu)⟩⟩
theorem Lisse.pull (ha : a.Lisse) (f : Geom R S) : (f.pullSheets a).Lisse :=
  ⟨ha.isLocal.pull f, fun p => ha.finite (f p)⟩
end Sheets
namespace Site.FPath
variable {p q : S.pt}
open Sheets
theorem tr_prod (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb) := by
  ext v : 1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm
theorem tr_pi (g : S.FPath p q) (hd : ∀ i, (d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)) := by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm
theorem tr_map₂ (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (v : A p) (w : B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w) := by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v, w)
variable [∀ p, AddCommGroup (A p)] [hadd : a.Additive] in
public def trAdd (g : S.FPath p q) (ha : a.Lisse) : A p ≃+ A q :=
  ⟨g.tr ha, g.tr_map₂ ha ha ha hadd.add⟩
@[simp] theorem trAdd_toEquiv [∀ p, AddCommGroup (A p)] [a.Additive]
    (g : S.FPath p q) (ha : a.Lisse) : (g.trAdd ha).toEquiv = g.tr ha := rfl
theorem tr_congr (g : S.FPath p q) {a' : Sheets A} (e : a = a') (ha : a.Lisse) (ha' : a'.Lisse) :
    g.tr ha = g.tr ha' := by subst a'; rfl
theorem tr_global (g : S.FPath p q) (ha : a.Lisse)
    {s : ∀ r, A r} (hs : a.Global s) : g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()
@[simp]
theorem tr_const (g : S.FPath p q) (I : Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _ := by
  ext i
  exact g.tr_global _ (global_const S i)
end Site.FPath
namespace Geom
open Site.FPath
variable (f : Geom R S) {p q r : R.pt}
public def sendPath (g : R.FPath p q) : S.FPath (f p) (f q) where
  test t := g.tr (t.lisse.pull f)
  natural {_ _} k v := g.tr_hom _ _ (f.pullHom k) v
@[simp]
theorem sendPath_tr (g : R.FPath p q) (ha : a.Lisse) :
    (f.sendPath g).tr ha = g.tr (ha.pull f) := by
  ext v
  apply (ha.model.equiv (f q)).injective
  simp only [Site.FPath.tr, sendPath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact g.tr_map (ha.pull f) (ha.model.test.lisse.pull f) (f.pull_map ha.model.to_map) v
@[simp]
theorem sendPath_refl (p : R.pt) : f.sendPath (.refl p) = .refl _ := by apply Site.FPath.ext; simp
@[simp]
theorem sendPath_symm (g : R.FPath p q) :
    f.sendPath g.symm = (f.sendPath g).symm := by apply Site.FPath.ext; simp
theorem sendPath_trans (g : R.FPath p q) (h : R.FPath q r) :
    f.sendPath (g.trans h) = (f.sendPath g).trans (f.sendPath h) := by apply Site.FPath.ext; simp
theorem sendPath_comp {T : Site} (e : Geom S T) (g : R.FPath p q) :
    (e.comp f).sendPath g = e.sendPath (f.sendPath g) := by
  apply Site.FPath.ext
  intros
  erw [sendPath_tr, sendPath_tr, sendPath_tr]
  exact g.tr_congr (e.pull_comp f _) _ _
theorem sendPath_id (g : R.FPath p q) : (id R).sendPath g = g := by
  apply Site.FPath.ext
  intros
  rw [sendPath_tr]
  exact g.tr_congr (pull_id _) _ _
end Geom
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Comonad.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v
variable {S : Site.{u}} {A : S.pt → Type v}
namespace Site.G
public structure Rep (A : S.pt → Type*) (p : S.pt) where
  chart : S.Obj
  family : S.Fam A chart
  pt : S.ptOver chart p
namespace Rep
variable {p : S.pt}
public def Common (a b : Rep A p) : Prop :=
  ∃ (U : S.Obj) (x : S.ptOver U p) (i : U ⟶ a.chart) (j : U ⟶ b.chart),
    S.map i p x = a.pt ∧ S.map j p x = b.pt ∧
    ∀ q y, a.family q (S.map i q y) = b.family q (S.map j q y)
public instance : Setoid (Rep A p) where
  r := Common
  iseqv := by
    constructor
    · intro a
      exact ⟨a.chart, a.pt, 𝟙 _, 𝟙 _, S.map_id _ _, S.map_id _ _, fun _ _ => rfl⟩
    · rintro a b ⟨U, x, i, j, hi, hj, h⟩
      exact ⟨U, x, j, i, hj, hi, fun q y => (h q y).symm⟩
    · rintro a b c ⟨U, x, i, j, hi, hj, h⟩ ⟨V, y, k, l, hk, hl, h'⟩
      obtain ⟨W, z, f, g, hf, hg⟩ := S.refine_pair x y
      have eq : S.map (f ≫ j) p z = S.map (g ≫ k) p z := by simp [hf, hg, hj, hk]
      obtain ⟨T, t, e, he, heq⟩ := S.refine_eq _ _ _ eq
      refine ⟨T, t, e ≫ f ≫ i, e ≫ g ≫ l, by simp [he, hf, hi], by simp [he, hg, hl], ?_⟩
      intro q w
      simp only [map_comp]
      rw [h, ← h']
      simp only [← map_comp, Category.assoc, heq]
end Rep
end Site.G
namespace Site
public def G (A : S.pt → Type v) (p : S.pt) : Type (max u v) :=
  Quotient (α := G.Rep A p) inferInstance
namespace G
variable {p : S.pt} {U V : S.Obj}
variable {B : S.pt → Type*} {C : S.pt → Type*} {D : S.pt → Type*}
public def germ (s : S.Fam A U) (x : S.ptOver U p) : G A p :=
  Quotient.mk _ ⟨U, s, x⟩
theorem inductionOn {P : G A p → Prop} (g : G A p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p), P (germ s x)) : P g :=
  Quotient.inductionOn g (fun ⟨_, s, x⟩ => of_germ _ s x)
theorem germ_eq_iff (s : S.Fam A U) (x : S.ptOver U p)
    (t : S.Fam A V) (y : S.ptOver V p) :
    germ s x = germ t y ↔ ∃ (W : S.Obj) (z : S.ptOver W p) (i : W ⟶ U) (j : W ⟶ V),
      S.map i p z = x ∧ S.map j p z = y ∧ ∀ q w, s q (S.map i q w) = t q (S.map j q w) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩
theorem germ_eq (s t : S.Fam A U) (x : S.ptOver U p) :
    germ s x = germ t x ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q w, s q (S.map i q w) = t q (S.map i q w) := by
  rw [germ_eq_iff]
  constructor
  · rintro ⟨W, z, i, j, hi, hj, h⟩
    obtain ⟨V, y, k, hk, e⟩ := S.refine_eq i j z (hi.trans hj.symm)
    refine ⟨V, y, k ≫ i, by rw [map_comp, hk, hi], ?_⟩
    intro q w
    rw [map_comp, h, ← map_comp, ← e, map_comp]
  · rintro ⟨V, y, i, hi, h⟩; exact ⟨V, y, i, i, hi, hi, h⟩
theorem germ_congr {s t : S.Fam A U} {x : S.ptOver U p}
    (h : ∀ q y, s q y = t q y) : germ s x = germ t x :=
  congrArg (germ · x) (funext fun q => funext (h q))
theorem germ_res (s : S.Fam A U) (f : V ⟶ U) (y : S.ptOver V p) :
    germ (A := A) (fun q w => s q (S.map f q w)) y = germ s (S.map f p y) :=
  (germ_eq_iff ..).2 ⟨V, y, 𝟙 _, f, S.map_id .., rfl, by simp⟩
public def lift {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : ∀ {U V} (s : S.Fam A U) (i : V ⟶ U) (y : S.ptOver V p),
      f (fun q w => s q (S.map i q w)) y = f s (S.map i p y)) : G A p → α :=
  Quotient.lift (fun a => f a.family a.pt) (by
    rintro a b ⟨W, z, i, j, hi, hj, e⟩
    rw [← hi, ← hj, ← h, ← h]
    exact congrArg (f · z) (funext fun q => funext (e q)))
@[simp] theorem lift_germ {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : _) (s : S.Fam A U) (x : S.ptOver U p) :
    lift f h (germ s x) = f s x := rfl
theorem inductionOn₂ {P : G A p → G B p → Prop} (a : G A p) (b : G B p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p),
      P (germ s x) (germ t x)) : P a b := by
  induction a using inductionOn with | _ U s x =>
  induction b using inductionOn with | _ V t y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t j z]
  exact of_germ ..
theorem inductionOn₃ {P : G A p → G B p → G C p → Prop}
    (a : G A p) (b : G B p) (c : G C p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (u : S.Fam C U)
      (x : S.ptOver U p), P (germ s x) (germ t x) (germ u x)) : P a b c := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c using inductionOn with | _ V u y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z]
  exact of_germ ..
theorem inductionOn₄ {P : G A p → G B p → G C p → G D p → Prop}
    (a : G A p) (b : G B p) (c : G C p) (d : G D p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U)
      (u : S.Fam C U) (v : S.Fam D U) (x : S.ptOver U p),
      P (germ s x) (germ t x) (germ u x) (germ v x)) : P a b c d := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c, d using inductionOn₂ with | _ V u v y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z, ← germ_res v j z]
  exact of_germ ..
public def map (f : ∀ q, A q → B q) : G A p → G B p :=
  lift (fun s x => germ (fun q y => f q (s q y)) x)
    (fun s i x => germ_res (fun q y => f q (s q y)) i x)
@[simp] theorem map_germ (f : ∀ q, A q → B q) (s : S.Fam A U) (x : S.ptOver U p) :
    map f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
@[simp] theorem map_id (a : G A p) : map (fun _ x => x) a = a := by
  induction a using inductionOn; rfl
theorem map_map (f : ∀ q, B q → C q) (g : ∀ q, A q → B q) (a : G A p) :
    map f (map g a) = map (fun q x => f q (g q x)) a := by
  induction a using inductionOn; rfl
theorem map_injective {f : ∀ q, A q → B q} (h : ∀ q, Function.Injective (f q)) :
    Function.Injective (map (p := p) f) := by
  intro a b
  induction a, b using inductionOn₂ with | _ U s t x =>
  rw [map_germ, map_germ, germ_eq, germ_eq]
  rintro ⟨V, y, i, hi, e⟩
  exact ⟨V, y, i, hi, fun q z => h q (e q z)⟩
theorem map_surjective {f : ∀ q, A q → B q} (h : ∀ q, Function.Surjective (f q)) :
    Function.Surjective (map (p := p) f) := by
  intro b
  obtain ⟨g, hg⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
  exact ⟨map g b, by rw [map_map]; simp [hg]⟩
public def global (s : ∀ q, A q) (p : S.pt) : G A p :=
  germ (fun q _ => s q) (S.inhabited p).choose_spec.some
theorem global_eq_germ (s : ∀ q, A q) (x : S.ptOver U p) :
    global s p = germ (fun q _ => s q) x := by
  obtain ⟨_, _, _, _, hi, hj⟩ := S.refine_pair _ x
  exact (germ_eq_iff ..).2 ⟨_, _, _, _, hi, hj, fun _ _ => rfl⟩
@[simp] theorem map_global (f : ∀ q, A q → B q) (s : ∀ q, A q) (p : S.pt) :
    map f (global s p) = global (fun q => f q (s q)) p := rfl
public def unpair : G (fun q => A q × B q) p → (G A p × G B p) :=
  fun g => (map (fun _ => Prod.fst) g, map (fun _ => Prod.snd) g)
public def prodEquiv : G (fun q => A q × B q) p ≃ (G A p × G B p) :=
  Equiv.ofBijective unpair <| by
    constructor
    · intro a b
      induction a, b using inductionOn₂ with | _ U s t x =>
      intro h
      simp only [unpair, map_germ, Prod.mk.injEq] at h
      obtain ⟨V, y, i, hi, e⟩ := (germ_eq _ _ _).1 h.1
      rw [← hi, ← germ_res, ← germ_res]
      have h2 := h.2
      rw [← hi, ← germ_res, ← germ_res, germ_eq] at h2
      obtain ⟨W, z, j, hj, d⟩ := h2
      exact (germ_eq ..).2 ⟨W, z, j, hj, fun q w => Prod.ext (e q _) (d q w)⟩
    · rintro ⟨a, b⟩
      induction a, b using inductionOn₂ with | _ U s t x =>
      exact ⟨germ (fun q y => (s q y, t q y)) x, rfl⟩
public def pair (a : G A p) (b : G B p) : G (fun q => A q × B q) p :=
  prodEquiv.symm (a, b)
@[simp] theorem pair_germ (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p) :
    pair (germ s x) (germ t x) = germ (fun q y => (s q y, t q y)) x :=
  prodEquiv.symm_apply_eq.mpr rfl
public def map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) : G C p :=
  map (fun q x => f q x.1 x.2) (pair a b)
@[simp] theorem map₂_germ (f : ∀ q, A q → B q → C q) (s : S.Fam A U) (t : S.Fam B U)
    (x : S.ptOver U p) :
    map₂ f (germ s x) (germ t x) = germ (fun q y => f q (s q y) (t q y)) x := by
  rw [map₂, pair_germ, map_germ]
@[simp] theorem map₂_global (f : ∀ q, A q → B q → C q) (s : ∀ q, A q) (t : ∀ q, B q) :
    map₂ f (global s p) (global t p) = global (fun q => f q (s q) (t q)) p := by
  simp [global]
theorem map_map₂ (f : ∀ q, A q → B q → C q) (g : ∀ q, C q → D q)
    (a : G A p) (b : G B p) :
    map g (map₂ f a b) = map₂ (fun q x y => g q (f q x y)) a b := by
  induction a, b using inductionOn₂; simp
theorem map₂_map_left (f : ∀ q, C q → B q → D q) (g : ∀ q, A q → C q)
    (a : G A p) (b : G B p) :
    map₂ f (map g a) b = map₂ (fun q x y => f q (g q x) y) a b := by
  induction a, b using inductionOn₂; simp
theorem map₂_map_right (f : ∀ q, A q → C q → D q) (g : ∀ q, B q → C q)
    (a : G A p) (b : G B p) :
    map₂ f a (map g b) = map₂ (fun q x y => f q x (g q y)) a b := by
  induction a, b using inductionOn₂; simp
public def extract : G A p → A p :=
  lift (fun s x => s p x) (fun _ _ _ => rfl)
@[simp] theorem extract_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).extract = s p x := rfl
@[simp] theorem extract_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).extract = s p := rfl
public def dup : G A p → G (G A) p :=
  lift (fun s x => germ (fun _ y => germ s y) x)
    (by
      intro _ _ s i x
      rw [← germ_res]
      exact germ_congr (fun _ y => germ_res s i y))
@[simp] theorem dup_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).dup = germ (fun _ y => germ s y) x := rfl
@[simp] theorem dup_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).dup = global (global s) p := by
  obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
  rw [global_eq_germ _ x, global_eq_germ (global s) x, dup_germ]
  exact germ_congr (fun _ y => (global_eq_germ _ y).symm)
@[simp] theorem extract_dup (a : G A p) : a.dup.extract = a := by
  induction a using inductionOn; rfl
@[simp] theorem map_extract_dup (a : G A p) :
    map (fun _ => extract) a.dup = a := by
  induction a using inductionOn; rfl
theorem dup_dup (a : G A p) : a.dup.dup = map (fun _ => dup) a.dup := by
  induction a using inductionOn; rfl
@[simp] theorem extract_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).extract = f p a.extract := by
  induction a using inductionOn; rfl
theorem dup_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).dup = map (fun _ => map f) a.dup := by
  induction a using inductionOn; rfl
@[simp] theorem extract_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).extract = f p a.extract b.extract := by
  induction a, b using inductionOn₂; simp
theorem dup_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).dup = map₂ (fun _ => map₂ f) a.dup b.dup := by
  induction a, b using inductionOn₂; simp
public def Pred (P : ∀ q, A q → Prop) (a : G A p) : Prop :=
  ∃ y : G (fun q => Subtype (P q)) p, a = map (fun _ => Subtype.val) y
variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {R : ∀ q, C q → Prop}
theorem pred_germ {s : S.Fam A U} (x : S.ptOver U p)
    (h : ∀ q y, P q (s q y)) : Pred P (germ s x) :=
  ⟨germ (fun q y => ⟨s q y, h q y⟩) x, rfl⟩
theorem pred_global {s : ∀ q, A q} (p : S.pt) (h : ∀ q, P q (s q)) :
    Pred P (global s p) := pred_germ _ (fun q _ => h q)
theorem pred_germ_iff (s : S.Fam A U) (x : S.ptOver U p) :
    Pred P (germ s x) ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z)) := by
  constructor
  · rintro ⟨g, h⟩
    induction g using inductionOn with | _ W t w =>
    rw [map_germ, germ_eq_iff] at h
    obtain ⟨V, y, i, j, hi, _, e⟩ := h
    exact ⟨V, y, i, hi, fun q z => e q z ▸ (t q _).2⟩
  · rintro ⟨V, y, i, rfl, h⟩
    rw [← germ_res]
    exact pred_germ y h
theorem Pred.inductionOn {F : ∀ a : G A p, Pred P a → Prop} (a : G A p) (h : Pred P a)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)), F (germ s x) (pred_germ _ h)) : F a h := by
  obtain ⟨g, rfl⟩ := h
  induction g using G.inductionOn with | _ U s x =>
  exact of_germ U _ x (fun q y => (s q y).2)
theorem Pred.inductionOn₂ {F : ∀ a : G A p, Pred P a → ∀ b : G B p, Pred Q b → Prop}
    (a : G A p) (ha : Pred P a) (b : G B p) (hb : Pred Q b)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)) (h' : ∀ q y, Q q (t q y)),
      F (germ s x) (pred_germ _ h) (germ t x) (pred_germ _ h')) : F a ha b hb := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  exact of_germ U _ _ x (fun q y => (s q y).2) (fun q y => (t q y).2)
theorem Pred.mono {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a)
    (f : ∀ q x, P q x → P' q x) : Pred P' a := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact pred_germ _ (fun q y => f _ _ (hs q y))
theorem Pred.map {a : G A p} (h : Pred P a) {f : ∀ q, A q → B q}
    (hf : ∀ q x, P q x → Q q (f q x)) : Pred Q (map f a) := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [map_germ]
  exact pred_germ _ (fun q y => hf _ _ (hs q y))
theorem Pred.map₂ {a : G A p} (ha : Pred P a) {b : G B p} (hb : Pred Q b)
    {f : ∀ q, A q → B q → C q}
    (hf : ∀ q x y, P q x → Q q y → R q (f q x y)) : Pred R (map₂ f a b) := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ]
  exact pred_germ _ (fun q y => hf _ _ _ (hs q y) (ht q y))
theorem Pred.extract {a : G A p} (h : Pred P a) : P p a.extract := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact hs ..
theorem Pred.dup {a : G A p} (h : Pred P a) :
    Pred (fun _ => Pred P) a.dup := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [dup_germ]
  exact pred_germ _ (fun _ _ => pred_germ _ hs)
theorem Pred.and {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a) (h' : Pred P' a) :
    Pred (fun q x => P q x ∧ P' q x) a := by
  induction a, h using Pred.inductionOn with | _ U s x hs =>
  obtain ⟨V, y, i, hi, d⟩ := (pred_germ_iff ..).1 h'
  exact (pred_germ_iff ..).2 ⟨V, y, i, hi, fun q z => ⟨hs .., d q z⟩⟩
theorem pred_map_iff (f : ∀ q, A q → B q) (a : G A p) :
    Pred Q (map f a) ↔ Pred (fun q x => Q q (f q x)) a := by
  induction a using inductionOn
  rw [map_germ, pred_germ_iff, pred_germ_iff]
theorem pred_eq_iff (f g : ∀ q, A q → B q) (a : G A p) :
    Pred (fun q x => f q x = g q x) a ↔ map f a = map g a := by
  induction a using inductionOn
  rw [map_germ, map_germ, germ_eq, pred_germ_iff]
public def subtypeEquiv (P : ∀ q, A q → Prop) (p : S.pt) :
    G (fun q => Subtype (P q)) p ≃ Subtype (Pred (p := p) P) :=
  Equiv.ofBijective
    (fun a => ⟨map (fun _ => Subtype.val) a, a, rfl⟩)
    ⟨fun _ _ e => map_injective (fun _ => Subtype.val_injective) (congrArg Subtype.val e),
      fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e.symm⟩⟩
public structure IsCoaction (f : ∀ p, A p → G A p) : Prop where
  counit (p : S.pt) (a : A p) : (f p a).extract = a
  coassoc (p : S.pt) (a : A p) : (f p a).dup = map f (f p a)
theorem isCoaction_dup (A : S.pt → Type*) :
    IsCoaction (A := G A) (fun _ => dup) := ⟨fun _ => extract_dup, fun _ => dup_dup⟩
end G
end Site
open Site (G)
namespace Sheets
variable {B : S.pt → Type*} {C : S.pt → Type*}
variable {p : S.pt} {U V : S.Obj}
public def coact (a : Sheets A) (p : S.pt) (v : A p) : G A p :=
  let h := a.exists_good v
  G.germ h.choose_spec.choose_spec.choose h.choose_spec.choose
theorem coact_repr (a : Sheets A) (p : S.pt) (v : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      a.coact p v = G.germ s x ∧ a.Good s ∧ s p x = v :=
  ⟨_, _, _, rfl, (a.exists_good v).choose_spec.choose_spec.choose_spec⟩
theorem coact_good (a : Sheets A) {s : S.Fam A U} (hs : a.Good s) (x : S.ptOver U p) :
    a.coact p (s p x) = G.germ s x := by
  obtain ⟨V, y, t, e, ht, h⟩ := a.coact_repr p (s p x)
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [e, ← G.germ_res t j z, ← G.germ_res s i z, G.germ_eq]
  exact a.local_eq (a.res j ht) (a.res i hs) z h
theorem good_iff_coact (a : Sheets A) (s : S.Fam A U) :
    a.Good s ↔ ∀ p x, a.coact p (s p x) = G.germ s x := by
  refine ⟨fun hs _ => a.coact_good hs, fun h => a.locality ?_⟩
  intro p x
  obtain ⟨V, y, t, e, ht, _⟩ := a.coact_repr p (s p x)
  rw [h, G.germ_eq_iff] at e
  obtain ⟨W, z, i, j, hi, _, hst⟩ := e
  exact ⟨W, z, i, hi, by simp_rw [hst]; exact a.res j ht⟩
@[simp] theorem extract_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).extract = v := by
  obtain ⟨_, _, _, e, _, h⟩ := a.coact_repr p v
  rw [e, G.extract_germ, h]
theorem dup_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).dup = G.map a.coact (a.coact p v) := by
  obtain ⟨U, x, s, e, hs, _⟩ := a.coact_repr p v
  simp [e, a.coact_good hs]
theorem isCoaction_coact (a : Sheets A) : G.IsCoaction a.coact :=
  ⟨a.extract_coact, a.dup_coact⟩
theorem coact_injective (a : Sheets A) (p : S.pt) : Function.Injective (a.coact p) :=
  Function.LeftInverse.injective (a.extract_coact p)
theorem map_iff_coact (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) :
    a.Map b f ↔ ∀ p v, b.coact p (f p v) = G.map f (a.coact p v) := by
  constructor
  · intro h p v
    obtain ⟨_, _, _, e, hs, rfl⟩ := a.coact_repr p v
    rw [e, G.map_germ]
    exact b.coact_good (h hs) _
  · intro h _ _ hs
    exact (b.good_iff_coact _).2 (by simp [h, a.coact_good hs])
theorem Map.coact {a : Sheets A} {b : Sheets B} {f : ∀ p, A p → B p}
    (h : a.Map b f) (p : S.pt) (v : A p) :
    b.coact p (f p v) = G.map f (a.coact p v) :=
  (a.map_iff_coact b f).1 h _ _
theorem map₂_iff_coact (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (f : ∀ p, A p → B p → C p) :
    a.Map₂ b c f ↔ ∀ p u v, c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) := by
  constructor
  · intro h p u v
    obtain ⟨_, x, s, e, hs, rfl⟩ := a.coact_repr p u
    obtain ⟨_, y, t, d, ht, rfl⟩ := b.coact_repr p v
    obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
    rw [e, d, ← G.germ_res s i z, ← G.germ_res t j z, G.map₂_germ]
    exact c.coact_good (h (a.res i hs) (b.res j ht)) _
  · intro h _ _ _ hs ht
    exact (c.good_iff_coact _).2 (by simp [h, a.coact_good hs, b.coact_good ht])
theorem Map₂.coact {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {f : ∀ p, A p → B p → C p} (h : a.Map₂ b c f) (p : S.pt) (u : A p) (v : B p) :
    c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) :=
  (a.map₂_iff_coact ..).1 h _ _ _
theorem global_iff_coact (a : Sheets A) (f : ∀ p, A p) :
    a.Global f ↔ ∀ p, a.coact p (f p) = G.global f p := by
  constructor
  · intro h p
    unfold G.global
    exact a.coact_good (h _) _
  · intro h U
    exact (a.good_iff_coact _).2 (fun _ x => (h _).trans (G.global_eq_germ f x))
theorem Global.coact {a : Sheets A} {f : ∀ p, A p} (h : a.Global f) (p : S.pt) :
    a.coact p (f p) = G.global f p := (a.global_iff_coact _).1 h p
public def ofCoact (f : ∀ p, A p → G A p)
    (hf : ∀ p (a : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      (∀ q y, f q (s q y) = G.germ s y) ∧ s p x = a) : Sheets A where
  Good s := ∀ p x, f p (s p x) = G.germ s x
  res i _ hs p x := (hs p _).trans (G.germ_res _ i x).symm
  locality := by
    intro _ _ h p x
    obtain ⟨_, y, i, rfl, e⟩ := h p x
    exact (e _ _).trans (G.germ_res _ i y)
  exists_good := hf _
  local_eq hs ht _ x h := (G.germ_eq ..).1 (by rw [← hs, ← ht, h])
@[simp] theorem coact_ofCoact (f : ∀ p, A p → G A p) (hf : _) :
    (ofCoact f hf).coact = f := by
  funext p v
  obtain ⟨_, _, _, e, hs, rfl⟩ := (ofCoact f hf).coact_repr p v
  exact e.trans (hs ..).symm
public def ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) : Sheets A :=
  ofCoact f (by
    intro p v
    have e := h.coassoc p v
    have d := h.counit p v
    generalize f p v = g at d e
    induction g using G.inductionOn with | _ U s x =>
    rw [G.dup_germ, G.map_germ, G.germ_eq] at e
    obtain ⟨V, y, i, rfl, e⟩ := e
    exact ⟨V, y, fun q z => s q (S.map i q z), fun q z => by rw [G.germ_res, e], d⟩)
@[simp] theorem coact_ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) :
    (ofCoalgebra f h).coact = f := coact_ofCoact ..
theorem eq_of_coact_eq (a b : Sheets A) (h : a.coact = b.coact) : a = b := by
  have e : @Good _ _ a = @Good _ _ b := by
    funext U s
    rw [good_iff_coact, good_iff_coact, h]
  cases a; cases b; cases e; rfl
end Sheets
namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}
public def sheets (A : S.pt → Type*) : Sheets (G A) :=
  Sheets.ofCoalgebra _ (isCoaction_dup A)
@[simp] theorem coact_sheets (A : S.pt → Type*) :
    (sheets A).coact = fun _ => dup := Sheets.coact_ofCoalgebra _ _
theorem sheets_coact (a : Sheets A) :
    a.Map (sheets A) a.coact :=
  (a.map_iff_coact ..).2 (by rw [coact_sheets]; exact a.dup_coact)
theorem sheets_map (f : ∀ p, A p → B p) :
    (sheets A).Map (sheets B) (fun _ => map f) :=
  ((sheets A).map_iff_coact ..).2 (by simp [dup_map])
theorem sheets_map₂ (f : ∀ p, A p → B p → C p) :
    (sheets A).Map₂ (sheets B) (sheets C) (fun _ => map₂ f) :=
  ((sheets A).map₂_iff_coact ..).2 (by simp [dup_map₂])
theorem sheets_global (f : ∀ p, A p) : (sheets A).Global (global f) :=
  ((sheets A).global_iff_coact _).2 (by simp)
theorem sky_unique (a : Sheets A) (f : ∀ p, A p → G B p) (hf : a.Map (sheets B) f)
    (p : S.pt) (u : A p) :
    map (fun q v => (f q v).extract) (a.coact p u) = f p u := by
  rw [← map_map (fun _ => extract) f, ← hf.coact, coact_sheets, map_extract_dup]
theorem sky_ext {a : Sheets A} {f g : ∀ p, A p → G B p}
    (hf : a.Map (sheets B) f) (hg : a.Map (sheets B) g)
    (h : ∀ p u, (f p u).extract = (g p u).extract) : f = g := by
  funext p u
  rw [← sky_unique a f hf, ← sky_unique a g hg]
  simp_rw [h]
public def skyEquiv (a : Sheets A) (B : S.pt → Type*) :
    a.Hom (sheets B) ≃ (∀ p, A p → B p) where
  toFun f p u := (f p u).extract
  invFun f := {
    app := fun p u => map f (a.coact p u)
    map := fun _ _ hs => sheets_map f (sheets_coact a hs) }
  left_inv f := Sheets.Hom.ext (funext fun p => funext fun u =>
    sky_unique a f.app f.map p u)
  right_inv f := funext fun p => funext fun u =>
    show (map f (a.coact p u)).extract = f p u by simp
@[simp] theorem skyEquiv_apply (a : Sheets A) (f : a.Hom (sheets B)) (p) (u) :
    skyEquiv a B f p u = (f p u).extract := rfl
theorem skyEquiv_symm_apply (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    (skyEquiv a B).symm f p u = map f (a.coact p u) := rfl
@[simp] theorem extract_skyEquiv_symm (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    ((skyEquiv a B).symm f p u).extract = f p u := by simp [skyEquiv_symm_apply]
theorem good_sheets {U : S.Obj} (s : S.Fam (G A) U) :
    (sheets A).Good s ↔ ∀ p x, germ (fun q y => (s q y).extract) x = s p x := by
  constructor
  · intro h p x
    rw [← map_germ (fun _ => extract) s, ← (sheets A).coact_good h, coact_sheets,
      map_extract_dup]
  · intro h
    have eq := funext fun p => funext fun x => h p x
    rw [← eq]
    intro p x
    rfl
theorem good_germ {U : S.Obj} (s : S.Fam A U) : (sheets A).Good (fun _ x => germ s x) :=
  fun _ _ => rfl
end Site.G
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Comonad.Algebra ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Site.G
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}
section
variable [∀ q, One (A q)]
public instance : One (G A p) := ⟨global (fun _ => 1) p⟩
@[simp] theorem global_one :
    global (A := A) (fun _ => 1) p = 1 := rfl
theorem germ_one (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 1) x = 1 := (global_eq_germ (fun _ => 1) x).symm
theorem extract_one : (1 : G A p).extract = 1 := rfl
theorem dup_one : (1 : G A p).dup = 1 :=
  dup_global (fun _ => 1) p
end
section
variable [∀ q, Zero (A q)]
public instance : Zero (G A p) := ⟨global (fun _ => 0) p⟩
@[simp] theorem global_zero :
    global (A := A) (fun _ => 0) p = 0 := rfl
theorem germ_zero (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 0) x = 0 := (global_eq_germ (fun _ => 0) x).symm
@[simp] theorem extract_zero : (0 : G A p).extract = 0 := rfl
@[simp] theorem dup_zero : (0 : G A p).dup = 0 :=
  dup_global (fun _ => 0) p
end
section
variable [∀ q, Add (A q)]
public instance : Add (G A p) := ⟨map₂ (fun _ => (· + ·))⟩
theorem global_add (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q + t q) p = global s p + global t p :=
  (map₂_global (fun _ => (· + ·)) s t).symm
theorem germ_add (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y + t q y) x = germ s x + germ t x :=
  (map₂_germ (fun _ => (· + ·)) s t x).symm
@[simp] theorem extract_add (a : G A p) (b : G A p) :
    (a + b).extract = a.extract + b.extract :=
  extract_map₂ (fun _ => (· + ·)) a b
@[simp] theorem dup_add (a : G A p) (b : G A p) :
    (a + b).dup = a.dup + b.dup :=
  dup_map₂ (fun _ => (· + ·)) a b
end
section
variable [∀ q, Sub (A q)]
public instance : Sub (G A p) := ⟨map₂ (fun _ => (· - ·))⟩
theorem global_sub (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q - t q) p = global s p - global t p :=
  (map₂_global (fun _ => (· - ·)) s t).symm
theorem germ_sub (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y - t q y) x = germ s x - germ t x :=
  (map₂_germ (fun _ => (· - ·)) s t x).symm
@[simp] theorem extract_sub (a : G A p) (b : G A p) :
    (a - b).extract = a.extract - b.extract :=
  extract_map₂ (fun _ => (· - ·)) a b
@[simp] theorem dup_sub (a : G A p) (b : G A p) :
    (a - b).dup = a.dup - b.dup :=
  dup_map₂ (fun _ => (· - ·)) a b
end
section
variable [∀ q, Neg (A q)]
public instance : Neg (G A p) := ⟨map (fun _ => (- ·))⟩
theorem global_neg (s : ∀ q, A q) (p : S.pt) :
    global (fun q => -s q) p = -global s p := rfl
theorem germ_neg (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => -s q y) x = -germ s x := rfl
@[simp] theorem extract_neg (a : G A p) :
    (-a).extract = -a.extract :=
  extract_map (fun _ => (- ·)) a
@[simp] theorem dup_neg (a : G A p) :
    (-a).dup = -a.dup :=
  dup_map (fun _ => (- ·)) a
end
public instance [∀ q, AddSemigroup (A q)] : AddSemigroup (G A p) where
  add_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, add_assoc]
public instance [∀ q, AddCommSemigroup (A q)] : AddCommSemigroup (G A p) where
  add_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_add, ← germ_add]
    exact germ_congr (fun _ _ => add_comm ..)
section
variable [∀ q, SMul ℕ (A q)]
public instance : SMul ℕ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩
theorem germ_nsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl
end
section
variable [∀ q, SMul ℤ (A q)]
public instance : SMul ℤ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩
theorem germ_zsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl
end
public instance [∀ q, AddZeroClass (A q)] : AddZeroClass (G A p) where
  zero_add a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]; simp
  add_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]; simp
public instance [∀ q, AddMonoid (A q)] : AddMonoid (G A p) where
  nsmul n a := map (fun _ => (n • ·)) a
  nsmul_zero a := by
    induction a using inductionOn with | _ U s x =>
    change map _ _ = _
    rw [map_germ, ← germ_zero x]; simp
  nsmul_succ n a := by
    induction a using inductionOn
    change map _ _ = map _ _ + _
    simp [map_germ, ← germ_add, add_nsmul, one_nsmul]
public instance [∀ q, AddCommMonoid (A q)] : AddCommMonoid (G A p) where
public instance [∀ q, SubNegMonoid (A q)] : SubNegMonoid (G A p) where
  zsmul n a := map (fun _ => (n • ·)) a
  sub_eq_add_neg a b := by
    induction a, b using inductionOn₂
    simp [← germ_sub, ← germ_add, ← germ_neg, sub_eq_add_neg]
  zsmul_zero' a := by
    induction a using inductionOn with | _ U s x =>
    change map _ _ = _
    rw [map_germ, ← germ_zero x]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := by
    induction a using inductionOn
    change map _ _ = map _ _ + _
    rw [map_germ, map_germ, ← germ_add]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' n a := by
    induction a using inductionOn
    change map _ _ = -map _ _
    rw [map_germ, map_germ, ← germ_neg]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_neg' ..)
public instance [∀ q, AddGroup (A q)] : AddGroup (G A p) where
  neg_add_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_neg, ← germ_add]; simp
public instance [∀ q, AddCommGroup (A q)] : AddCommGroup (G A p) where
section AddMonoidHomDefs
variable [∀ q, AddZeroClass (A q)] [∀ q, AddZeroClass (B q)]
public def extractAddHom : G A p →+ A p where
  toFun := extract
  map_zero' := extract_zero
  map_add' := extract_add
@[simp] theorem extractAddHom_apply (a : G A p) : extractAddHom a = a.extract := rfl
public def dupAddHom : G A p →+ G (G A) p where
  toFun := dup
  map_zero' := dup_zero
  map_add' := dup_add
@[simp] theorem dupAddHom_apply (a : G A p) : dupAddHom a = a.dup := rfl
public def mapAddHom (f : ∀ q, A q →+ B q) : G A p →+ G B p where
  toFun := map (fun q => f q)
  map_zero' := by rw [← global_zero, map_global]; simp
  map_add' a b := by
    induction a, b using inductionOn₂
    simp [← germ_add]
theorem mapAddHom_apply (f : ∀ q, A q →+ B q) (a : G A p) :
    mapAddHom f a = G.map (fun q => f q) a := rfl
@[simp] theorem mapAddHom_germ (f : ∀ q, A q →+ B q) (s : S.Fam A U) (x : S.ptOver U p) :
    mapAddHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end AddMonoidHomDefs
section
variable [∀ q, Mul (A q)]
public instance : Mul (G A p) := ⟨map₂ (fun _ => (· * ·))⟩
theorem global_mul (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q * t q) p = global s p * global t p :=
  (map₂_global (fun _ => (· * ·)) s t).symm
theorem germ_mul (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y * t q y) x = germ s x * germ t x :=
  (map₂_germ (fun _ => (· * ·)) s t x).symm
theorem extract_mul (a : G A p) (b : G A p) :
    (a * b).extract = a.extract * b.extract :=
  extract_map₂ (fun _ => (· * ·)) a b
theorem dup_mul (a : G A p) (b : G A p) :
    (a * b).dup = a.dup * b.dup :=
  dup_map₂ (fun _ => (· * ·)) a b
end
section
variable [∀ q, Div (A q)]
public instance : Div (G A p) := ⟨map₂ (fun _ => (· / ·))⟩
theorem global_div (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q / t q) p = global s p / global t p :=
  (map₂_global (fun _ => (· / ·)) s t).symm
theorem germ_div (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y / t q y) x = germ s x / germ t x :=
  (map₂_germ (fun _ => (· / ·)) s t x).symm
theorem extract_div (a : G A p) (b : G A p) :
    (a / b).extract = a.extract / b.extract :=
  extract_map₂ (fun _ => (· / ·)) a b
theorem dup_div (a : G A p) (b : G A p) :
    (a / b).dup = a.dup / b.dup :=
  dup_map₂ (fun _ => (· / ·)) a b
end
section
variable [∀ q, SMul (R q) (A q)]
public instance : SMul (G R p) (G A p) := ⟨map₂ (fun _ => (· • ·))⟩
theorem global_smul (s : ∀ q, R q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q • t q) p = global s p • global t p :=
  (map₂_global (fun _ => (· • ·)) s t).symm
theorem germ_smul (s : S.Fam R U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y • t q y) x = germ s x • germ t x :=
  (map₂_germ (fun _ => (· • ·)) s t x).symm
@[simp] theorem extract_smul (a : G R p) (b : G A p) :
    (a • b).extract = a.extract • b.extract :=
  extract_map₂ (fun _ => (· • ·)) a b
@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b
end
section
variable [∀ q, Inv (A q)]
public instance : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩
theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl
theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl
theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a
theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a
end
public instance [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, mul_assoc]
public instance [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)
section
variable [∀ q, NPow (A q)]
public instance : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩
theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl
theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl
theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a
theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a
end
section
variable [∀ q, ZPow (A q)]
public instance : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩
theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl
theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl
theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a
theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a
end
public instance [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
public instance [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]
public instance [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where
public instance [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)
public instance [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp
public instance [∀ q, CommGroup (A q)] : CommGroup (G A p) where
section
variable [∀ q, NatCast (A q)]
public instance : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩
theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl
theorem germ_natCast (n : ℕ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm
@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl
@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p
end
section
variable [∀ q, IntCast (A q)]
public instance : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩
theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl
theorem germ_intCast (n : ℤ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm
@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl
@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p
end
public instance [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp
public instance [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp
public instance [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]
public instance [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
public instance [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where
public instance [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where
public instance [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where
public instance [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where
public instance [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where
public instance [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where
public instance [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where
public instance [∀ q, Semiring (A q)] : Semiring (G A p) where
public instance [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where
public instance [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where
public instance [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where
public instance [∀ q, Ring (A q)] : Ring (G A p) where
public instance [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where
public instance [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where
public instance [∀ q, CommRing (A q)] : CommRing (G A p) where
public instance [∀ q, Monoid (R q)] [∀ q, MulAction (R q) (A q)] :
    MulAction (G R p) (G A p) where
  one_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_smul]
    simp
  mul_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_smul, mul_smul]
public instance [∀ q, Monoid (R q)] [∀ q, AddMonoid (A q)] [∀ q, DistribMulAction (R q) (A q)] :
    DistribMulAction (G R p) (G A p) where
  smul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_smul]
    simp
  smul_add a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, smul_add]
public instance [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) where
  zero_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_zero x, ← germ_smul]
    simp
  add_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, add_smul]
section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]
public def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl
public def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul
theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl
public def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul
theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl
public def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]
theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl
theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end Monoid
section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]
public def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom
@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl
public def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom
@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl
public def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)
theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl
@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end Ring
public def constRingHom (K : Type*) [Semiring K] (p : S.pt) : K →+* G (fun _ => K) p where
  toFun a := global (fun _ => a) p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := global_mul ..
  map_add' _ _ := global_add ..
theorem constRingHom_apply (K : Type*) [Semiring K] (p : S.pt) (a : K) :
    constRingHom K p a = global (fun _ => a) p := rfl
public def constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) where
  smul k := map (fun _ a => k • a)
  one_smul a := by change map _ _ = _; simp
  mul_smul k l a := by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul]
  smul_zero k := by change map _ _ = _; rw [← global_zero, map_global]; simp
  smul_add k a b := by
    change map _ _ = map _ _ + map _ _
    induction a, b using inductionOn₂
    simp [← germ_add, smul_add]
  add_smul k l a := by
    change map _ _ = map _ _ + map _ _
    induction a using inductionOn
    simp [← germ_add, add_smul]
  zero_smul a := by
    change map _ _ = _
    induction a using inductionOn with | _ U s x =>
    rw [map_germ, ← germ_zero x]
    simp
public instance [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))
end OAI.NumberTheory.Transcendence.Site.G
namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)
section
variable [ha : a.Additive]
@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  ha.zero.coact p
@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  ha.add.coact ..
@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  ha.neg.coact ..
public def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p
@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl
@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y
end
theorem additive_of_coact_add
    (h : ∀ p x y, a.coact p (x+y) = a.coact p x + a.coact p y) :
    a.Additive := by
  have hz (p) : a.coact p 0 = 0 := by simpa using h p 0 0
  exact {
    zero := (global_iff_coact ..).2 hz
    add := (map₂_iff_coact ..).2 h
    neg := (map_iff_coact ..).2 (fun p x => by
      change _ = -a.coact p x
      exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz]))
  }
end OAI.NumberTheory.Transcendence.Sheets
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Comonad.Geom ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Site (G)
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}
public def gMap : G A (f p) → G (fun q => A (f q)) p :=
  G.lift (fun {U} s x => G.map (fun q => s (f q)) ((f.overS U).coact p x)) (by
    intro _ _ _ i y
    rw [(f.map i).coact, G.map_map])
theorem gMap_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gMap (G.germ s x) = G.map (fun q => s (f q)) ((f.overS U).coact p x) := rfl
theorem gMap_germ_good (s : T.Fam A U) {u : S.Fam (fun q => T.ptOver U (f q)) D}
    (hu : (f.overS U).Good u) (x : S.ptOver D p) :
    f.gMap (G.germ s (u p x)) = G.germ (fun q y => s (f q) (u q y)) x := by
  rw [gMap_germ, (f.overS U).coact_good hu, G.map_germ]
@[simp] theorem gMap_global (s : ∀ q, A q) :
    f.gMap (G.global s (f p)) = G.global (fun q => s (f q)) p := by
  obtain ⟨U, ⟨x⟩⟩ := T.inhabited (f p)
  obtain ⟨D, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  rw [G.global_eq_germ s (u p y), gMap_germ_good _ _ hu, ← G.global_eq_germ]
theorem gMap_map (g : ∀ q, A q → B q) (a : G A (f p)) :
    f.gMap (G.map g a) = G.map (fun q => g (f q)) (f.gMap a) := by
  induction a using G.inductionOn
  rw [G.map_germ, gMap_germ, gMap_germ, G.map_map]
theorem gMap_map₂ (g : ∀ q, A q → B q → C q) (a : G A (f p)) (b : G B (f p)) :
    f.gMap (G.map₂ g a b) = G.map₂ (fun q => g (f q)) (f.gMap a) (f.gMap b) := by
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good x
  simp [f.gMap_germ_good _ hu]
theorem gMap_pred {P : ∀ q, A q → Prop} {a : G A (f p)} (h : G.Pred P a) :
    G.Pred (fun q => P (f q)) (f.gMap a) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f.gMap y, f.gMap_map ..⟩
@[simp] theorem extract_gMap (a : G A (f p)) : (f.gMap a).extract = a.extract := by
  induction a using G.inductionOn
  simp [gMap_germ]
theorem dup_gMap (a : G A (f p)) :
    (f.gMap a).dup = G.map (fun _ => f.gMap) (f.gMap a.dup) := by
  induction a using G.inductionOn with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good x
  simp [f.gMap_germ_good _ hu]
theorem coact_pull (a : Sheets A) (p : S.pt) (x : A (f p)) :
    (f.pullSheets a).coact p x = f.gMap (a.coact (f p) x) := by
  obtain ⟨U, v, s, e, hs, rfl⟩ := a.coact_repr (f p) x
  rw [e]
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good v
  rw [f.gMap_germ_good _ hu]
  exact (f.pullSheets a).coact_good (f.pull_good hu hs) _
theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])
theorem id_gMap (q : T.pt) (a : G A q) : (id T).gMap (p := q) a = a := by
  induction a using G.inductionOn with | _ U s x =>
  exact (id T).gMap_germ_good s (T.chart_good_id U) x
theorem comp_gMap (g : Geom R S) (p : R.pt) (a : G A (f (g p))) :
    (f.comp g).gMap (p := p) a = g.gMap (f.gMap a) := by
  induction a using G.inductionOn with | _ U s x =>
  rw [f.gMap_germ, g.gMap_map]
  exact congrArg (G.map (fun q => s (f (g q)))) (g.coact_pull (f.overS U) p x)
theorem gMap_one [∀ q, One (A q)] : f.gMap (p := p) (A := A) 1 = 1 :=
  f.gMap_global (fun _ => 1)
theorem gMap_mul [∀ q, Mul (A q)] (a b : G A (f p)) :
    f.gMap (a*b) = f.gMap a * f.gMap b :=
  f.gMap_map₂ (fun _ => (· * ·)) a b
theorem gMap_inv [∀ q, Inv (A q)] (a : G A (f p)) : f.gMap a⁻¹ = (f.gMap a)⁻¹ :=
  f.gMap_map (fun _ => Inv.inv) a
@[simp] theorem gMap_smul [∀ q, SMul (A q) (B q)] (a : G A (f p)) (b : G B (f p)) :
    f.gMap (a • b) = f.gMap a • f.gMap b :=
  f.gMap_map₂ (fun _ => (· • ·)) a b
variable {X : S.pt → Type*} {Y : S.pt → Type*}
public def gOver (m : ∀ p, A (f p) → X p) (a : G A (f p)) : G X p :=
  G.map m (f.gMap a)
variable (m : ∀ p, A (f p) → X p)
theorem gOver_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gOver m (G.germ s x) =
    G.map (fun q y => m q (s (f q) y)) ((f.overS U).coact p x) := by
  rw [gOver, gMap_germ, G.map_map]
@[simp] theorem gOver_global (s : ∀ q, A q) :
    f.gOver m (G.global s (f p)) = G.global (fun q => m q (s (f q))) p := by
  simp [gOver]
theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..
theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]
@[simp] theorem extract_gOver (a : G A (f p)) : (f.gOver m a).extract = m p a.extract := by
  simp [gOver]
theorem dup_gOver (a : G A (f p)) :
    (f.gOver m a).dup = f.gOver (fun _ => f.gOver m) a.dup := by
  rw [gOver, G.dup_map, dup_gMap, G.map_map]; rfl
theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap
theorem map_pull_iff_coact (a : Sheets A) (b : Sheets X) :
    (f.pullSheets a).Map b m ↔
    ∀ p x, b.coact p (m p x) = f.gOver m (a.coact (f p) x) := by
  rw [Sheets.map_iff_coact]
  simp [coact_pull, gOver]
theorem gOver_gOver {Z : R.pt → Type*} (g : Geom R S)
    (n : ∀ q, X (g q) → Z q) (p : R.pt) (a : G A (f (g p))) :
    g.gOver n (f.gOver m a) =
    (f.comp g).gOver (fun q x => n q (m (g q) x)) (p := p) a := by
  unfold gOver
  erw [gMap_map, G.map_map]
  exact congrArg _ (f.comp_gMap g p a).symm
theorem id_gOver (k : ∀ q, A q → B q) (p : T.pt) (a : G A p) :
    (id T).gOver (p := p) (A := A) k a = G.map k a :=
  congrArg _ (id_gMap p a)
theorem gOver_map₂ {Z : S.pt → Type*}
    (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : G A (f p)) (b : G B (f p)) :
    f.gOver v (G.map₂ h a b) = G.map₂ k (f.gOver m a) (f.gOver u b) := by
  simp only [gOver, gMap_map₂, G.map_map₂, G.map₂_map_left, G.map₂_map_right, e]
@[simp] theorem gMap_zero [∀ q, Zero (A q)] : f.gMap (p := p) (A := A) 0 = 0 :=
  f.gMap_global (fun _ => 0)
@[simp] theorem gMap_add [∀ q, Add (A q)] (a b : G A (f p)) :
    f.gMap (a + b) = f.gMap a + f.gMap b :=
  f.gMap_map₂ (fun _ => (· + ·)) a b
@[simp] theorem gMap_neg [∀ q, Neg (A q)] (a : G A (f p)) : f.gMap (-a) = -(f.gMap a) :=
  f.gMap_map (fun _ => Neg.neg) a
public def gOverAddHom [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) : G A (f p) →+ G X p where
  toFun := f.gOver (fun p => h p)
  map_zero' := by rw [← G.global_zero, gOver_global]; simp [G.global_zero]
  map_add' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· + ·)) (fun _ => (· + ·)) (fun p x y => map_add (h p) x y)
theorem gOverAddHom_apply [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) (a : G A (f p)) :
    f.gOverAddHom h a = f.gOver (fun p => h p) a := rfl
public def gOverMulHom [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) : G A (f p) →* G X p where
  toFun := f.gOver (fun p => h p)
  map_one' := by rw [← G.global_one, gOver_global]; simp [G.global_one]
  map_mul' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· * ·)) (fun _ => (· * ·)) (fun p x y => map_mul (h p) x y)
theorem gOverMulHom_apply [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) (a : G A (f p)) :
    f.gOverMulHom h a = f.gOver (fun p => h p) a := rfl
public def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)
theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl
end Geom
@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p
@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Comonad.Finite ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open CategoryTheory
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}
public def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))
theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp
public def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩
public def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))
theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h
end OAI.NumberTheory.Transcendence.Sheets
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Quotient ===
section
section
namespace OAI.NumberTheory.Transcendence.Sheets
open CategoryTheory
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, (j ≫ i), S.map_comp .., _, ht.res j, rfl, by simpa using e⟩
theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩
theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, (j ≫ i), S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)
public def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))
theorem Map.kernelPairOpen (hf : a.Map b f) : a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h
public def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x
public def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate
theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩
theorem quotient_eq_of_map (hf : a.KernelPairOpen f)
    (hsurj : ∀ p, Function.Surjective (f p)) (h : a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)
end OAI.NumberTheory.Transcendence.Sheets
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Paths ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory Topology
variable {S : Site} {p q r : S.pt}
namespace Site
namespace FPath
local instance (a b : ℕ) : TopologicalSpace (Fin a ≃ Fin b) := ⊥
local instance (a b : ℕ) : DiscreteTopology (Fin a ≃ Fin b) := ⟨rfl⟩
public abbrev Space (p q : S.pt) := ∀ t : FTest S, t.obj p ≃ t.obj q
public structure Condition (S : Site) where
  a : FTest S
  b : FTest S
  f : a.sheets.Hom b.sheets
namespace Condition
public def Holds (c : Condition S) (g : Space p q) : Prop :=
  ∀ i, g c.b (c.f p i) = c.f q (g c.a i)
theorem Holds.trans {c : Condition S} {g : Space p q} {h : Space q r}
    (hg : c.Holds g) (hh : c.Holds h) :
    c.Holds (fun t => (g t).trans (h t)) := by
  intro i; unfold Holds at hg hh; simp only [Equiv.trans_apply, hg, hh]
theorem Holds.symm {c : Condition S} {g : Space p q} (hg : c.Holds g) :
    c.Holds (fun t => (g t).symm) := by
  intro i; dsimp; rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
theorem holds (c : Condition S) (g : S.FPath p q) : c.Holds g.test :=
  g.natural c.f
theorem closed (c : Condition S) : IsClosed {g : Space p q | c.Holds g} :=
  have h : Continuous (fun g : Space p q => (g c.a, g c.b)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  (isClosed_discrete {z : (c.a.obj p ≃ c.a.obj q) × (c.b.obj p ≃ c.b.obj q) |
    ∀ i, z.2 (c.f p i) = c.f q (z.1 i)}).preimage h
end Condition
theorem mem_range_test (g : Space p q) : g ∈ Set.range test ↔ ∀ c : Condition S, c.Holds g := by
  constructor
  · rintro ⟨h, rfl⟩ c; exact c.holds h
  · intro h
    exact ⟨⟨g, fun {t u} f => h ⟨t, u, f⟩⟩, rfl⟩
public instance : TopologicalSpace (S.FPath p q) :=
  .induced test inferInstance
theorem closedEmbedding_test : IsClosedEmbedding (test : S.FPath p q → _) :=
  ⟨⟨⟨rfl⟩, fun _ _ e => test_ext (congr_fun e)⟩, by
    rw [show Set.range test = {g : Space p q | ∀ c : Condition S, c.Holds g} from
      Set.ext mem_range_test, Set.ofPred_forall]; exact isClosed_iInter Condition.closed⟩
public instance : CompactSpace (S.FPath p q) := closedEmbedding_test.compactSpace
public instance : T2Space (S.FPath p q) := closedEmbedding_test.isEmbedding.t2Space
theorem locallyConstant_test (t : FTest S) : IsLocallyConstant (fun g : S.FPath p q => g.test t) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply _).comp closedEmbedding_test.continuous)
theorem continuous_of_test {X : Type*} [TopologicalSpace X] {f : X → S.FPath p q}
    (h : ∀ t, IsLocallyConstant fun x => (f x).test t) : Continuous f :=
  closedEmbedding_test.isInducing.continuous_iff.mpr
    (continuous_pi fun t => (h t).continuous)
theorem locallyConstant_tr {A : S.pt → Type*} {a : Sheets A} (ha : a.Lisse) :
    IsLocallyConstant (fun g : S.FPath p q => g.tr ha) :=
  (locallyConstant_test ha.model.test).comp fun e =>
    (ha.model.equiv p).trans (e.trans (ha.model.equiv q).symm)
theorem continuous_symm : Continuous (FPath.symm : S.FPath p q → _) :=
  continuous_of_test fun t => (locallyConstant_test t).comp Equiv.symm
theorem continuous_trans :
    Continuous (fun z : S.FPath p q × S.FPath q r => z.1.trans z.2) :=
  continuous_of_test fun t =>
    (((locallyConstant_test t).comp_continuous continuous_fst).prodMk
      ((locallyConstant_test t).comp_continuous continuous_snd)).comp fun z => z.1.trans z.2
public instance : IsTopologicalGroup (S.FPath p p) where
  continuous_inv := continuous_symm
  continuous_mul := continuous_trans.comp continuous_swap
theorem _root_.OAI.NumberTheory.Transcendence.Geom.continuous_sendPath {T : Site} (f : Geom S T) :
    Continuous (f.sendPath : S.FPath p q → _) :=
  continuous_of_test fun t => locallyConstant_tr (t.lisse.pull f)
theorem finite_control {U : Set (Space p q)} (ho : IsOpen U)
    (h : ∀ g : S.FPath p q, g.test ∈ U) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) → g ∈ U := by
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    _ Condition.closed (by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
      intro g hg hc
      obtain ⟨k, rfl⟩ := (mem_range_test _).mpr (Set.mem_iInter.mp hc)
      exact hg (h k))
  exact ⟨s, fun g hg => by
    by_contra hn
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hn (Set.mem_iInter₂.mpr hg)⟩
theorem finite_control_test (p q : S.pt) (ts : Finset (FTest S)) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) →
      ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t := by
  refine finite_control (U := {g | ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t})
    ?_ (fun k => ⟨k, fun _ _ => rfl⟩)
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_discrete {_}).preimage (continuous_apply _)
open Sheets
theorem nonempty_space (h : S.Preconnected) (p q : S.pt) : Nonempty (Space p q) := by
  refine Classical.nonempty_pi.mpr fun t => ?_
  let P r := Nonempty (t.obj p ≃ t.obj r)
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, e, -⟩ := t.isLocal.frame r
    exact ⟨U, x, fun _ y => ⟨Nonempty.map (·.trans (e _ y)), Nonempty.map (·.trans (e _ y).symm)⟩⟩
  exact (h this p q).mp ⟨.refl _⟩
theorem partial_frames (h : S.Preconnected) (p : S.pt)
    (s : Finset (Condition S)) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (_ : S.ptOver U p) (g : ∀ q, S.ptOver U q → Space p q),
      (∀ q y, ∀ c ∈ s, c.Holds (g q y)) ∧
      (∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => g q y t i)) := by
  classical
  let js := (s.image Condition.a ∪ s.image Condition.b) ∪ ts
  obtain ⟨U, x, e, he⟩ := family_frame (fun t : js => t.val.isLocal) p
  let g (q) (y : S.ptOver U q) : Space p q :=
    fun t => if ht : t ∈ js then e ⟨t, ht⟩ q y else (nonempty_space h p q).some t
  have hg (t : FTest S) (ht : t ∈ js) i :
      t.sheets.Good (fun q y => g q y t i) := by
    simpa only [g, dif_pos ht] using (e ⟨t, ht⟩).good i
  have : Near x (fun q y => ∀ c : s, c.val.Holds (g q y)) := by
    apply Near.all
    rintro ⟨c, hc⟩
    have ha : c.a ∈ js := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    have hb : c.b ∈ js := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    show Near x (fun q y => ∀ _, _)
    apply Near.all
    intro i
    exact (hg _ hb _).near_eq (c.f.map (hg _ ha i)) (by simp [g, ha, hb, he])
  obtain ⟨V, y, f, -, h'⟩ := this
  exact ⟨V, y, fun q z => g q (S.map f q z), fun q z c hc => h' q z ⟨c, hc⟩,
    fun _ ht i => (hg _ (Finset.mem_union_right _ ht) i).res f⟩
theorem nonempty (h : S.Preconnected) (p q : S.pt) : Nonempty (S.FPath p q) := by
  obtain ⟨s, hs⟩ := finite_control_test p q ∅
  let P r := ∃ g : Space p r, ∀ c ∈ s, c.Holds g
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, g, hg, -⟩ := partial_frames h r s ∅
    exact ⟨U, x, fun u y =>
      ⟨fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc)⟩,
       fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc).symm⟩⟩⟩
  obtain ⟨g, hg⟩ := (h this p q).mp ⟨fun _ => .refl _, fun _ _ _ => rfl⟩
  exact (hs g hg).nonempty
theorem frames (h : S.Preconnected) (p : S.pt) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (k : ∀ q, S.ptOver U q → S.FPath p q),
      k p x = .refl p ∧
      ∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => (k q y).test t i) := by
  obtain ⟨s, hs⟩ := finite_control_test p p ts
  obtain ⟨U, x, g, hc, hg⟩ := partial_frames h p s ts
  have (q) (y : S.ptOver U q) : ∃ k : S.FPath p q, ∀ t ∈ ts, k.test t = g q y t := by
    obtain ⟨l⟩ := nonempty h p q
    obtain ⟨k, hk⟩ := hs _ fun c hcs => (hc q y c hcs).trans (c.holds l.symm)
    exact ⟨k.trans l, fun t ht => by
      simp [FPath.trans, ← hk t ht, FPath.symm, Equiv.trans_assoc]⟩
  choose k hk using this
  exact ⟨U, x, fun q y => (k p x).symm.trans (k q y), symm_trans _,
    fun t ht i => (hg t ht ((k p x).symm.test t i)).congr
      (fun q y => by simp [FPath.trans, hk q y t ht])⟩
public structure Web (p : S.pt) where
  U : S.Obj
  x : S.ptOver U p
  path (q : S.pt) (y : S.ptOver U q) : S.FPath p q
  here : path p x = .refl p
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
public def Web.Frames (w : Web p) (ha : a.Lisse) :=
  ∀ i, a.Good (fun q y => (w.path q y).tr ha i)
theorem Web.frames_of_test (w : Web p) (ha : a.Lisse)
    (hw : ∀ j, ha.model.test.sheets.Good (fun q y => (w.path q y).test ha.model.test j)) :
    w.Frames ha :=
  fun i => ha.model.from_map (hw (ha.model.equiv p i))
theorem frame (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) : ∃ w : Web p, w.Frames ha := by
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem frame_pair (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) (hb : b.Lisse) :
    ∃ w : Web p, w.Frames ha ∧ w.Frames hb := by
  classical
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test, hb.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp)),
    Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem Web.Frames.local_move {w : Web p} {ha : a.Lisse} (hw : w.Frames ha)
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) :
    ∃ (V : S.Obj) (z : S.ptOver V p) (f : V ⟶ w.U) (g : V ⟶ U),
      S.map g p z = y ∧ S.map f p z = w.x ∧
      ∀ q t, (w.path q (S.map f q t)).tr ha (s p y) = s q (S.map g q t) := by
  obtain ⟨V, z, f, g, hz, hz'⟩ := S.refine_pair w.x y
  obtain ⟨W, v, i, rfl, hi⟩ := a.local_eq ((hw (s p y)).res f) (hs.res g) z
    (by simp [hz, hz', w.here])
  exact ⟨W, v, (i ≫ f), (i ≫ g), by simpa, by simpa, by simpa⟩
theorem map_of_tr (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p}
    (hf : ∀ p q (k : S.FPath p q) i, k.tr hb (f p i) = f q (k.tr ha i)) :
    a.Map b f :=
  fun _ s hs => b.locality fun p y => by
    obtain ⟨w, wa, wb⟩ := frame_pair h p ha hb
    obtain ⟨V, z, g, l, hz, -, e⟩ := wa.local_move hs y
    exact ⟨V, z, l, hz, ((wb (f p (s p y))).res g).congr fun q t => by rw [hf, e]⟩
theorem exists_map (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    (f : A p → B p) (hf : ∀ k : S.FPath p p, ∀ i, k.tr hb (f i) = f (k.tr ha i)) :
    ∃ g : ∀ p, A p → B p, a.Map b g ∧ g p = f := by
  let k := fun q => (nonempty h p q).some
  let g q v := (k q).tr hb (f (((k q).tr ha).symm v))
  have e (q) (l : S.FPath p q) (i) : g q (l.tr ha i) = l.tr hb (f i) := by
    apply ((k q).tr hb).symm.injective
    simpa [g] using (hf (l.trans (k q).symm) i).symm
  refine ⟨g, map_of_tr h ha hb fun q r l v => ?_,
    funext fun i => by simpa using e p (.refl _) i⟩
  obtain ⟨i, rfl⟩ := ((k q).tr ha).surjective v
  rw [e]
  simpa using (e r ((k q).trans l) i).symm
theorem map_unique (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) (hfg : f p = g p) :
    f = g := by
  funext q v
  obtain ⟨k⟩ := nonempty h p q
  obtain ⟨i, rfl⟩ := (k.tr ha).surjective v
  rw [← k.tr_map ha hb hf, hfg, k.tr_map ha hb hg]
theorem global_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {s : ∀ p, A p} (hs : ∀ p q (k : S.FPath p q), k.tr ha (s p) = s q) :
    a.Global s :=
  (map_of_tr h (lisse_const S Unit) ha (f := fun p _ => s p)
    (fun p q k _ => hs p q k)).global (global_const S ())
theorem global_of_fixed (h : S.Preconnected) (ha : a.Lisse)
    (v : A p) (hv : ∀ k : S.FPath p p, k.tr ha v = v) :
    ∃ s, a.Global s ∧ s p = v := by
  obtain ⟨_, hm, he⟩ := exists_map (p := p) h (lisse_const S Unit) ha (fun _ => v) (fun k _ => hv k)
  exact ⟨_, hm.global (global_const S ()), congr_fun he ()⟩
public def action (ha : a.Lisse) (p : S.pt) : S.FPath p p →* Equiv.Perm (A p) where
  toFun k := k.tr ha
  map_one' := tr_refl p ha
  map_mul' k l := tr_trans l k ha
theorem locallyConstant_action (ha : a.Lisse) (p : S.pt) : IsLocallyConstant (action ha p) :=
  locallyConstant_tr ha
theorem nhds_basis {U : Set (S.FPath p q)} (k : S.FPath p q) (hU : U ∈ 𝓝 k) :
    ∃ (t : FTest S) (v : t.obj p), ∀ l : S.FPath p q,
      l.tr t.lisse v = k.tr t.lisse v → l ∈ U := by
  obtain ⟨V, hv, ho, hk⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hw⟩ := isOpen_pi_iff.mp hw k.test hk
  let J := Σ t : I, t.val.obj p
  let d := fun j : J => j.1.val
  let c := pi fun j => (d j).sheets
  have hc : c.Lisse := Lisse.pi fun j => (d j).lisse
  let v := fun j : J => j.2
  refine ⟨hc.model.test, hc.model.equiv p v, fun l hl => hv (hw fun t ht => ?_)⟩
  rw [tr_map l hc _ hc.model.to_map, tr_map k hc _ hc.model.to_map] at hl
  have e := (hc.model.equiv q).injective hl
  suffices l.test t = k.test t from this.symm ▸ (hu t ht).2
  rw [tr_pi l (fun j => (d j).lisse), tr_pi k (fun j => (d j).lisse)] at e
  ext i : 1
  simpa [d, v, tr_test] using congr_fun e ⟨⟨t, ht⟩, i⟩
theorem near_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i))
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) (hy : P p (s p y)) :
    Near y (fun q z => P q (s q z)) := by
  obtain ⟨w, hw⟩ := frame h p ha
  obtain ⟨V, v, f, g, ev, -, hh⟩ := hw.local_move hs y
  exact ⟨V, v, g, ev,
    fun q z => by dsimp; exact (hh q z) ▸ hP p q (w.path q _) _ hy⟩
theorem exists_lisse_sub (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i)) :
    ∃ b : Sheets (fun p => Subtype (P p)), b.Lisse ∧ b.Map a (fun _ => Subtype.val) := by
  have ho : a.Open P := fun _ _ hs _ => near_of_tr h ha hP hs
  have iff (p q) (k : S.FPath p q) (i) : P p i ↔ P q (k.tr ha i) :=
    ⟨hP p q k i, fun hi => by simpa using hP q p k.symm _ hi⟩
  have := ha.finite
  refine ⟨ho.sub, ⟨fun p => ?_, fun _ => inferInstance⟩, ho.map_val⟩
  obtain ⟨w, hw⟩ := frame h p ha
  exact ⟨w.U, w.x, fun q y => ((w.path q y).tr ha).subtypeEquiv (iff p q _),
    fun i => hw i.val⟩
theorem exists_lisse_quotient (h : S.Preconnected) (ha : a.Lisse)
    (f : ∀ p, A p → B p) (hf : ∀ p, Function.Surjective (f p))
    (tr' : ∀ {p q}, S.FPath p q → B p ≃ B q)
    (he : ∀ p q (k : S.FPath p q) i, f q (k.tr ha i) = tr' k (f p i)) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, a.Map b f ∧
      ∀ p q (k : S.FPath p q), k.tr hb = tr' k := by
  have hop : a.KernelPairOpen f := fun _ _ _ hs ht _ y hy =>
    near_of_tr h (ha.prod ha) (P := fun p z => f p z.1 = f p z.2) (by
      intro p q k i hi
      rw [tr_prod k ha ha]
      change f q (k.tr ha _) = f q (k.tr ha _)
      rw [he, he, hi]) (hs.pair ht) y hy
  let b := a.quotient f hop hf
  have hm : a.Map b f := map_quotient hop hf
  have := ha.finite
  have hb : b.Lisse := by
    refine ⟨fun p => ?_, fun q => Finite.of_surjective _ (hf q)⟩
    obtain ⟨w, hw⟩ := frame h p ha
    refine ⟨w.U, w.x, fun q y => tr' (w.path q y), fun i => ?_⟩
    obtain ⟨v, rfl⟩ := hf p i
    exact (hm (hw v)).congr fun q y => he ..
  exact ⟨b, hb, hm, fun p q k => by
    ext v
    obtain ⟨i, rfl⟩ := hf p v
    rw [tr_map k ha hb hm, he]⟩
theorem realize_tr (h : S.Preconnected) (p : S.pt) [Finite (B p)]
    (tr' : ∀ {q r}, S.FPath q r → B q ≃ B r)
    (hid : ∀ q, tr' (.refl q) = .refl _)
    (ht : ∀ q r s (k : S.FPath q r) (l : S.FPath r s),
      tr' (k.trans l) = (tr' k).trans (tr' l))
    (hc : IsLocallyConstant fun k : S.FPath p p => tr' k) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, ∀ q r (k : S.FPath q r), k.tr hb = tr' k := by
  obtain ⟨t, v, hv⟩ := nhds_basis (.refl p) ((hc {Equiv.refl _}).mem_nhds (hid p))
  have key (q) (k l : S.FPath p q) (e : k.tr t.lisse v = l.tr t.lisse v) :
      tr' k = tr' l := by
    have e' : tr' (k.trans l.symm) = Equiv.refl _ := hv _ (by simp [e])
    calc tr' k
        _ = tr' ((k.trans l.symm).trans l) := by simp [trans_assoc]
        _ = tr' l := by rw [ht, e', Equiv.refl_trans]
  let P q (i : t.obj q) := ∃ k : S.FPath p q, k.tr t.lisse v = i
  obtain ⟨o, ho, hm⟩ := exists_lisse_sub h t.lisse (P := P) (by
    rintro q r l i ⟨k, rfl⟩
    exact ⟨k.trans l, by simp⟩)
  choose k hk using (fun q (i : Subtype (P q)) => show ∃ _, _ from i.property)
  let f q (z : Subtype (P q) × B p) := tr' (k q z.1) z.2
  have hf (q) : Function.Surjective (f q) := by
    obtain ⟨l⟩ := nonempty h p q
    let i : Subtype (P q) := ⟨_, l, rfl⟩
    exact fun b => ⟨(i, _), (tr' (k q i)).apply_symm_apply b⟩
  obtain ⟨b, hb, -, e⟩ := exists_lisse_quotient h (ho.prod (lisse_const S (B p))) f hf tr' (by
    intro q r l z
    rw [tr_prod l ho (lisse_const S (B p)), tr_const]
    have : tr' (k r (l.tr ho z.1)) = tr' ((k q z.1).trans l) :=
      key r _ _ (by rw [hk, tr_trans, Equiv.trans_apply, hk]; exact (l.tr_map ho _ hm _).symm)
    rw [ht] at this
    exact DFunLike.congr_fun this z.2)
  exact ⟨b, hb, e⟩
theorem realize (h : S.Preconnected) {I : Type*} [Finite I]
    (act : S.FPath p p →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ b : Sheets (fun _ : S.pt => I), ∃ hb : b.Lisse, ∀ k : S.FPath p p, k.tr hb = act k := by
  let r q := (nonempty h p q).some
  let l q := (r p).symm.trans (r q)
  let close {q s} (k : S.FPath q s) := (l q).trans (k.trans (l s).symm)
  have ce (k : S.FPath p p) : close k = k := by simp [close, l]; exact trans_refl k
  obtain ⟨b, hb, e⟩ := realize_tr h p (B := fun _ => I) (fun k => act (close k))
    (fun q => by simp [close]; exact map_one act)
    (fun q r s k g => by
      have : close (k.trans g) = close g * close k := by
        simp only [mul_def, close, trans_assoc]
        rw [← trans_assoc (l r).symm, symm_trans, refl_trans]
      rw [this, map_mul]; rfl)
    (by simpa only [ce])
  exact ⟨b, hb, fun k => by rw [e, ce]⟩
theorem mem_closure_of_fixed (h : S.Preconnected) (H : Subgroup (S.FPath p p)) (k : S.FPath p p)
    (hk : ∀ (A : S.pt → Type) (a : Sheets A) (ha : a.Lisse) (v : A p),
      (∀ g ∈ H, g.tr ha v = v) → k.tr ha v = v) :
    k ∈ closure (H : Set (S.FPath p p)) := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨t, v, hv⟩ := nhds_basis k hU
  let orbit (i : t.obj p) := ∃ l ∈ H, l.tr t.lisse v = i
  let act : S.FPath p p →* Equiv.Perm (t.obj p → Prop) :=
    { toFun := fun g => Equiv.arrowCongr (g.tr t.lisse) (.refl _)
      map_one' := by rw [one_def, tr_refl]; rfl
      map_mul' := by intros; rw [mul_def, tr_trans]; rfl }
  obtain ⟨b, hb, he⟩ := realize h act ((locallyConstant_tr t.lisse).comp
    fun e => Equiv.arrowCongr e (.refl _))
  have iff (g : S.FPath p p) :
      g.tr hb orbit = orbit ↔ ∀ i, orbit i ↔ orbit (g.tr t.lisse i) := by
    rw [he, funext_iff, ← (g.tr t.lisse).forall_congr_right]
    simp [act]
  have inv (g) (hg : g ∈ H) (i) (hi : orbit i) : orbit (tr g t.lisse i) := by
    obtain ⟨l, hl, rfl⟩ := hi
    exact ⟨g * l, H.mul_mem hg hl, by simp [mul_def]⟩
  have e := hk _ b hb orbit (fun g hg => (iff _).mpr fun i =>
    ⟨inv g hg i, fun hi => by simpa [inv_def] using inv _ (H.inv_mem hg) _ hi⟩)
  obtain ⟨g, hg, he⟩ := ((iff _).mp e v).mp ⟨1, H.one_mem, by simp [one_def]⟩
  exact ⟨g, hv g he, hg⟩
end FPath
end Site
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverSite ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}
public structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X
public structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom
namespace OverChart
public structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : (left ≫ V.hom) = U.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} {x y : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V} : Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} x) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} y) → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext_iff.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} {x y : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V} : Eq.{1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} x) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} y) := by cases x; cases y; simp
public instance : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨(f.left ≫ g.left), by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl
@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    ((f ≫ g)).left = (f.left ≫ g.left) := rfl
theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h
@[simp] theorem _simp_43aa_w_1.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} (self : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} self) (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} V)) (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} U) := @_root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w.{_su0}
@[simp] theorem Hom.w_assoc.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} (self : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V) {Z : C} (h : Quiver.Hom.{0, _su0} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} V) h)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} U) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w]
end OverChart
namespace OverPoint
public abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, (p.hom ≫ f)⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.push_idx.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} (p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X) (f : Quiver.Hom.{0, _su0} X Y), Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.OverPoint.idx.{_su0} (OAI.NumberTheory.Transcendence.OverPoint.push.{_su0} p f)) (OAI.NumberTheory.Transcendence.OverPoint.idx.{_su0} p) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.push_hom.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} (p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X) (f : Quiver.Hom.{0, _su0} X Y), Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} (OAI.NumberTheory.Transcendence.OverPoint.push.{_su0} p f)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} p) f) := by intros; rfl
@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]
@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push ((f ≫ g)) = (p.push f).push g := by
  simp [push]
public structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : (hom ≫ f) = p.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext_iff.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} {x y : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f} : Eq.{1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} x) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} {x y : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f} : Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} x) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} y) → Eq.{1} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_43aa_fac_2.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} (self : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} self) f) (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} p) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac.{_su0}
@[simp] theorem Lift.fac_assoc.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} (self : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f) {Z_1 : C} (h : Quiver.Hom.{0, _su0} X Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0, _su0} f h)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} p) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac]
public def Lift.res {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom) (f : U ⟶ V) :
    p.Lift V.hom :=
  ⟨(x.hom ≫ f.left), by simp⟩
end OverPoint
variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]
theorem OverPoint.refineEqual {U V : OverChart P X} (f g : U ⟶ V) {p : OverPoint Z X}
    (x : p.Lift U.hom) (h : x.res f = x.res g) :
    ∃ (W : OverChart P X) (z : p.Lift W.hom) (i : W ⟶ U),
      z.res i = x ∧ (i ≫ f) = (i ≫ g) := by
  let d : _ ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd : P d := by
    apply P.of_postcomp (W' := P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d, pullback.lift_fst] using P.id_mem V.left
  let a := pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W : OverChart P X :=
    ⟨_, (pullback.fst a d ≫ U.hom),
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i : W ⟶ U := ⟨pullback.fst a d, rfl⟩
  have hx : (x.hom ≫ a) = (((x.hom ≫ f.left)) ≫ d) := by
    apply pullback.hom_ext
    · simp [a,d, pullback.lift_fst]
    · simp [a,d, pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W, ⟨pullback.lift _ _ hx,
    by simp [W, pullback.lift_fst_assoc]⟩, i, OverPoint.Lift.ext (pullback.lift_fst ..), OverChart.ext _ _ ?_⟩
  change (pullback.fst a d ≫ f.left) = (_ ≫ g.left)
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.snd _ _))
public abbrev OverSite (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z : ι → C) (X : C) : Site where
  Obj := OverChart P X
  pt := OverPoint Z X
  ptOver U p := p.Lift U.hom
  map f _ x := x.res f
  map_id _ _ := OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _ := OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p := ⟨⟨X, 𝟙 _, P.id_mem _⟩, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y := by
    let W : OverChart P X :=
      ⟨_, (pullback.fst U.hom V.hom ≫ U.hom),
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W, ⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm), by simp [W, pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst .., rfl⟩, ⟨pullback.snd .., pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..), OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h := OverPoint.refineEqual f g x h
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverPoint ===
section
section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.OverPoint
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}
variable (x : OverPoint A X)
theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ (x.hom ≫ f) = (x.hom ≫ g) := by
  simp [push]
public abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩
namespace Lift
variable {x} {f : Y ⟶ X} (t : x.Lift f)
public abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩
@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac
@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl
@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl
public def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change (g ≫ f) = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩
public def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl
lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq
public instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩
public def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) : x.Lift i where
  hom := (t.hom ≫ g)
  fac := by rw [Category.assoc, w, t.fac]
@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).hom = (t.hom ≫ g) := rfl
@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).up = t.up.push g := rfl
variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}
public def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := (t.hom ≫ i)
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]
@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = (t.hom ≫ i) := rfl
@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl
lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩
public def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)
@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl
end Lift
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Site ===
section
section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
public structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]
public noncomputable instance _inst_cf0b_field_1 : (self : OAI.NumberTheory.Transcendence.EtField) → Field.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.field
public noncomputable instance _inst_cf0b_closed_2 : ∀ (self : OAI.NumberTheory.Transcendence.EtField), IsAlgClosed.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.closed
public abbrev EtField.sp (k : EtField) := Sp k.carrier
public abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X
end OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence
namespace AlgebraicGeometry.Scheme
public abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X
public abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩
public abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X
public instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory
public abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩
end AlgebraicGeometry.Scheme
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
public instance (U : X.EtChart) : Etale U.hom := U.prop
public instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale ((f.left ≫ V.hom)) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom
namespace OverPoint
variable (x : X.GeomPt)
public abbrev Ω := x.idx.carrier
public abbrev pt : X.pt x.Ω := ⟨x.hom⟩
public def center : X := x.hom default
@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl
@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)
public def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    (Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x)⟩
@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)
lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩
@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up
section
variable (f : Y ⟶ X) [Etale f]
lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩
lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩
end
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : (f ≫ p) = (g ≫ p)) :
    IsPullback (equalizer.ι f g) ((equalizer.ι f g ≫ f))
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc]; erw [pullback.lift_fst, pullback.diagonal_fst]; simp
    · simp only [Category.assoc]; erw [pullback.lift_snd, pullback.diagonal_snd]; simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : (a ≫ f) = b := by
      have hw := congrArg (· ≫ pullback.fst p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at hw
      exact hw
    have e' : (a ≫ g) = b := by
      have hw := congrArg (· ≫ pullback.snd p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at hw
      exact hw
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩
lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : (f ≫ p) = (g ≫ p)) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance
lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩
lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : (f ≫ p) = (g ≫ p)) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)
end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverMap ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}
namespace OverChart
section
variable (P X)
public abbrev toOver : OverChart P X ⥤ P.Over ⊤ X where
  obj U := MorphismProperty.Over.mk _ U.hom U.prop
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl
public abbrev ofOver : P.Over ⊤ X ⥤ OverChart P X where
  obj U := ⟨U.left, U.hom, U.prop⟩
  map f := ⟨f.left, MorphismProperty.Over.w f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
theorem to_of : toOver P X ⋙ ofOver P X = 𝟭 _ := rfl
theorem of_to : ofOver P X ⋙ toOver P X = 𝟭 _ := rfl
public def equivalence : OverChart P X ≌ P.Over ⊤ X where
  functor := toOver P X
  inverse := ofOver P X
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp U := Category.comp_id (𝟙 ((toOver P X).obj U))
end
public abbrev unit (P : MorphismProperty C) [P.ContainsIdentities] (X : C) : OverChart P X :=
  ⟨X, 𝟙 X, P.id_mem _⟩
public abbrev toUnit [P.ContainsIdentities] (U : OverChart P X) : U ⟶ unit P X :=
  ⟨U.hom, Category.comp_id _⟩
public abbrev join [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    OverChart P X :=
  ⟨V.left, (V.hom ≫ U.hom), P.comp_mem _ _ V.prop U.prop⟩
public abbrev joinHom [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom, rfl⟩
theorem Hom.prop [P.HasOfPostcompProperty P] {U V : OverChart P X} (f : U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)
section
variable [HasPullbacks C] [P.IsStableUnderBaseChange]
public abbrev pull (U : OverChart P Y) (f : X ⟶ Y) : OverChart P X :=
  ⟨_, pullback.snd U.hom f, MorphismProperty.pullback_snd _ _ U.prop⟩
public abbrev fst (U : OverChart P Y) (f : X ⟶ Y) : (U.pull f).left ⟶ U.left :=
  pullback.fst _ _
theorem isPullback (U : OverChart P Y) (f : X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _
end
theorem factor {U U' : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g : U.left ⟶ V.left} {g' : U'.left ⟶ V.left}
    (h : IsPullback g U.hom V.hom f) (h' : CommSq g' U'.hom V.hom f) :
    ∃ i : U' ⟶ U, (i.left ≫ g) = g' :=
  ⟨⟨h.lift _ _ h'.w, h.lift_snd ..⟩, h.lift_fst ..⟩
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem refine_square_equal {U : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g g' : U.left ⟶ V.left} (h : CommSq g U.hom V.hom f) (h' : CommSq g' U.hom V.hom f)
    {p : OverPoint Z X} (x : p.Lift U.hom) (he : (x.hom ≫ g) = (x.hom ≫ g')) :
    ∃ (W : OverChart P X) (y : p.Lift W.hom) (i : W ⟶ U),
      y.res i = x ∧ (i.left ≫ g) = (i.left ≫ g') := by
  obtain ⟨j, rfl⟩ := factor (V.isPullback f) h
  obtain ⟨j', rfl⟩ := factor (V.isPullback f) h'
  obtain ⟨W, y, i, hy, hi⟩ := OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W, y, i, hy, by simp [← Category.assoc, ← comp_left, hi]⟩
end OverChart
namespace OverPoint.Lift
theorem cast_up {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} (x : p.Lift f) :
    (h ▸ x : q.Lift f).up = x.up := by
  cases h; rfl
@[simp] theorem res_up {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom)
    (i : U ⟶ V) : (x.res i).up = x.up.push i.left := rfl
theorem eq_cast {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} {x : p.Lift f} {y : q.Lift f}
    (hu : y.up = x.up) :
    y = h ▸ x := by
  cases h; exact up_injective hu
end OverPoint.Lift
namespace OverSite
open OverPoint
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem site_map {U V : OverChart P X} (i : U ⟶ V) (p : OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i := rfl
public def squareBasis (Z : ι → C) (f : X ⟶ Y) (V : OverChart P Y) :
    Sheets.Basis (S := OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s := ∃ (g : U.left ⟶ V.left) (w : CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs := by
    obtain ⟨g, w, rfl⟩ := hs
    exact ⟨(i.left ≫ g), ⟨by rw [Category.assoc, w.w, i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y := by
    let h := V.isPullback f
    obtain ⟨x, hx⟩ := (Lift.map_bijective h).surjective y
    exact ⟨V.pull f, x, _, ⟨_, h.toCommSq, rfl⟩, hx⟩
  local_eq hs ht _ x he := by
    obtain ⟨g, w, rfl⟩ := hs
    obtain ⟨g', w', rfl⟩ := ht
    obtain ⟨W, y, i, hy, hi⟩ := OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W, y, i, hy, fun q z => Lift.ext <| show CategoryStruct.comp (CategoryStruct.comp _ _) _ = CategoryStruct.comp (CategoryStruct.comp _ _) _ by
      rw [Category.assoc, Category.assoc, hi]⟩
variable (P Z) in
public abbrev map (f : X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p := p.push f
  overS V := (squareBasis Z f V).generate
  map {V W} i := by
    apply (squareBasis Z f V).map
    rintro U s ⟨g, w, rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨(g ≫ i.left), ⟨by rw [Category.assoc, i.w, w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
@[simp] theorem map_pt (f : X ⟶ Y) (p : OverPoint Z X) :
    map P Z f p = p.push f := rfl
variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}
theorem square_good (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Good (U := U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_, w, rfl⟩
public def square (Z : ι → C) (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Sec U :=
  Sheets.mkSec _ _ (square_good w)
@[simp] theorem square_app (w : CommSq g U.hom V.hom f) (p : OverPoint Z X)
    (x : p.Lift U.hom) :
    square Z w p x = x.map w := rfl
theorem triangle_global (g : X ⟶ V.left) (w : (g ≫ V.hom) = f) :
    ((map P Z f).overS V).Global (fun p => ⟨(p.hom ≫ g), by simp [w]⟩) := by
  intro U
  have w' : CommSq ((U.hom ≫ g)) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)
public def taut (Z : ι → C) (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)
theorem from_over {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃g : U.left ⟶ V.left⦄ (w : CommSq g U.hom V.hom f),
      a.Good (U := U) (fun p x => m p (x.map w))) :
    ((map P Z f).overS V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_, w, rfl⟩; exact h w)
theorem from_pull {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {B : OverPoint Z Y → Type*} {b : Sheets (S := OverSite P Z Y) B}
    {m : ∀ p : OverPoint Z X, B (p.push f) → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃V : OverChart P Y⦄ ⦃g : U.left ⟶ V.left⦄
      (w : CommSq g U.hom V.hom f) (s : b.Sec V),
      a.Good (U := U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s
variable (P Z)
@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X) := by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w : CommSq (𝟙 _) U.hom U.hom (𝟙 _) := ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)
theorem map_comp {T : C} (f : X ⟶ Y) (g : Y ⟶ T) :
    map P Z ((f ≫ g)) = (map P Z g).comp (map P Z f) := by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb := V.isPullback g
  obtain ⟨k, rfl, hk⟩ := pb.exists_lift h ((U.hom ≫ f)) (by rw [w.w, Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map, Lift.up_map, Lift.up_map, push_comp]
variable {P Z}
theorem from_over_pullback {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : IsPullback g U.hom V.hom f)
    (hm : a.Good (U := U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).overS V).Map a m := by
  apply from_over
  intro U' g' w
  obtain ⟨i, rfl⟩ := OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))
end OverSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.GermMap ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', (k ≫ i), by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩
lemma Geom.from_pull_enough_germs {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ p (t : A (f p)), ∃ (U : T.Obj) (x : T.ptOver U (f p)) (s : T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m := by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U, x, s, e, hs, hm⟩ := h p t
  obtain ⟨V, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  exact ⟨V, y, _, e, f.pull_good hu hs, hm hu⟩
lemma Geom.from_pull_generate {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    (a : Sheets.Basis A) {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ {U : T.Obj} (s : T.Fam A U), a.Basic s →
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m := by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U, x, s, hs, e⟩ := a.exists_basic t
  exact ⟨_, x, s, e, a.good hs, h s hs⟩
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace OverPoint
public abbrev ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (Sp R).GeomPt := .of (Sp.map t)
public def rv (x : (Sp R).GeomPt) : R →+* x.Ω := Sp.pre x.hom
variable (x : (Sp R).GeomPt)
@[simp] theorem map_rv : Sp.map x.rv = x.hom := Sp.map_pre _
@[simp] theorem rv_ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (ofRing t).rv = t := Sp.pre_map t
theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]
public def ps : PrimeSpectrum R := x.center
theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl
theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective
end OverPoint
open OverPoint
theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)
namespace EtSite
theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)
theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial
open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]
end EtSite
namespace Sheets
theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩
end Sheets
namespace OverPoint
variable [Algebra R S]
public def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)
end OverPoint
variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
namespace Sol
variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}
theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩
public def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective
@[simp]
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩
end Sol
namespace EtSite
variable [Algebra R S]
theorem etale_iff : Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap
variable [Algebra.Etale R S]
public abbrev affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S, Sp.map (algebraMap R S), etale_iff.mpr inferInstance⟩
variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
public def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change (Sp.map f.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩
theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this
theorem sp_etale : Etale (Sp.map (algebraMap R S)) := (affine R S).prop
noncomputable local instance _linst_f303_sp_etale_1 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol
end EtSite
namespace Sheets
open EtSite
noncomputable local instance _linst_f303_sp_etale_2 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]
public def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))
variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}
theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)
open scoped Classical in
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y
variable [∀ i, Algebra.Etale R (D i)]
theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm
theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]
public structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)
variable {J : Type*}
public instance : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩
public def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)
public def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩
public def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])
private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre ((i ≫ U.hom))).toAlgebra
    have w : (i ≫ U.hom) = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale ((i ≫ U.hom))))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩
theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩
theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩
variable [Module.FaithfullyFlat R S]
theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)
theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩
end Sheets
namespace EtSite
public def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)
variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]
theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good
theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩
theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)
end EtSite
namespace EtSite
variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}
public def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl
public def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)
public def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi
public def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))
theorem ofSplit_apply [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S))
    (u : Sol σ S) (i : I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i) := rfl
variable [Algebra.Etale R A] [Algebra.Etale R S]
public def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse
end EtSite
namespace EtSite
variable [Algebra R S]
theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAI.NumberTheory.Transcendence.OverPoint.liftSol _ (y.taut _))
private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open AlgebraicGeometry TensorProduct EtSite
open scoped Classical
variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
namespace Descend
open Algebra.TensorProduct (includeLeft includeRight)
public structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft : D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight : D →ₐ[R] D ⊗[R] D))) then 1 else 0
  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * ((includeLeft : D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight : D →ₐ[R] D ⊗[R] D)) z
variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}
theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res ((includeLeft : D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight : D →ₐ[R] D ⊗[R] D))) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)), g.comp ((includeRight : D →ₐ[R] D ⊗[R] D)), ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (if_neg h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft : D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight : D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]
namespace Witness
public noncomputable instance _inst_f303_ring_3.{_su0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _su0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_su0} τ) → CommRing.{0} (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_su0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.ring.{_su0}
public noncomputable instance _inst_f303_algebra_4.{_su0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _su0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_su0} τ) → Algebra.{0, 0} R (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_su0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.algebra.{_su0}
variable (W : Witness τ)
public abbrev B := W.p.equalizer W.q
public def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E
theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _
theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d := by apply Sol.ext; intro _; simp [v]
  have h₂ : v.comp ((includeRight : D →ₐ[R] D ⊗[R] D)) = u.comp includeRight := by apply Sol.ext; intro _; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v
public def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val
theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective
theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by apply Sol.ext; intro _; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by apply Sol.ext; intro _; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]
public def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..
theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | zero => simp
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'
variable {I : Type} [Finite I]
public def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))
omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl
variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))
include hd
omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, if_pos hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp
omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by apply Sol.ext; intro _; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by apply Sol.ext; intro _; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]
theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]
omit hd
theorem _root_.OAI.NumberTheory.Transcendence.Sol.exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by apply Sol.ext; intro _; simp [w], by apply Sol.ext; intro _; simp [w]⟩
theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, if_pos h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this
end Witness
variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]
theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b
end Descend
theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha : a.Lisse) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨S, _, _, _, _, n, ⟨f⟩⟩ := ha.affine_frame
  obtain ⟨τ, hτ, e⟩ := AffGood.glue (D := fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)
end OAI.NumberTheory.Transcendence.Sheets
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Cx.Basic ===
section
open CategoryTheory
universe u v w u'
namespace OAI.NumberTheory.Transcendence
public structure Cx where
  E : ℤ → AddCommGrpCat.{u}
  d {i j} (h : i + 1 = j) : E i →+ E j
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0

public structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  f (i : ℤ) : X.E i →+ Y.E i
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)

namespace Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
namespace Hom
lemma f_injective : Function.Injective (f : (Cx.Hom (X) (Y)) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {f g : Cx.Hom (X) (Y)} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))
public def id (X : Cx) : Cx.Hom (X) (X) where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl
public def comp (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) : Cx.Hom (X) (Z) where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp [Cx.Hom.comm]
@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl
@[simp] lemma id_comp (f : Cx.Hom (X) (Y)) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : Cx.Hom (X) (Y)) : f.comp (id X) = f := rfl
lemma comp_assoc (h : Cx.Hom (Z) (W)) (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
public instance : Zero (Cx.Hom (X) (Y)) := ⟨⟨0, fun _ _ => by simp⟩⟩
public instance : Add (Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f + g.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
public instance : Neg (Cx.Hom (X) (Y)) := ⟨fun f => ⟨-f.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
public instance : Sub (Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f - g.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
public instance : SMul ℕ (Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
public instance : SMul ℤ (Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
public instance : AddCommGroup (Cx.Hom (X) (Y)) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_f (i : ℤ) : (0 : Cx.Hom (X) (Y)).f i = 0 := rfl
@[simp] lemma add_f (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : Cx.Hom (X) (Y)) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : Cx.Hom (X) (Y)) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : Cx.Hom (X) (Y)) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma comp_zero (g : Cx.Hom (Y) (Z)) : g.comp (0 : Cx.Hom (X) (Y)) = 0 := Hom.ext fun _ _ => by simp
@[simp] lemma zero_comp (f : Cx.Hom (X) (Y)) : (0 : Cx.Hom (Y) (Z)).comp f = 0 := Hom.ext fun _ _ => by simp
lemma add_comp (g h : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) :
    (g + h).comp f = g.comp f + h.comp f := Hom.ext fun _ _ => by simp
lemma comp_add (g : Cx.Hom (Y) (Z)) (f h : Cx.Hom (X) (Y)) :
    g.comp (f + h) = g.comp f + g.comp h := Hom.ext fun _ _ => by simp
end Hom
public instance : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
public instance : Preadditive Cx where
  homGroup _ _ := Hom.instAddCommGroup
  add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f
@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl
lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.CategoryStruct.comp f g = Hom.comp g f := rfl
section
variable {Y : Cx.{u}}

lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
end
variable {i j k : ℤ}
public def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
public def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x
lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl
lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl
lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx
lemma Bdry.exists_d_eq {x : X.E j} (hx : X.Bdry x) (h : i + 1 = j) : ∃ y, X.d h y = x :=
  (bdry_iff h x).mp hx
lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..
@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..
public def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
public def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range
@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl
section
variable {x y : X.E i}
@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem
@[simp] lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
@[simp] lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
@[simp] lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
@[simp] lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n
@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem
lemma Bdry.add (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x + y) := (X.boundaries i).add_mem hx hy
lemma Bdry.sub (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x - y) := (X.boundaries i).sub_mem hx hy
lemma Bdry.neg (hx : X.Bdry x) : X.Bdry (-x) := (X.boundaries i).neg_mem hx
lemma Bdry.zsmul (hx : X.Bdry x) (n : ℤ) : X.Bdry (n • x) := (X.boundaries i).zsmul_mem hx n
@[simp] lemma Cycle.map (hx : X.Cycle x) (f : Cx.Hom (X) (Y)) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]
lemma Bdry.map (hx : X.Bdry x) (f : Cx.Hom (X) (Y)) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..
end
end Cx
end OAI.NumberTheory.Transcendence
end
noncomputable section
open CategoryTheory
universe u v w u'
namespace OAI.NumberTheory.Transcendence.Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}
namespace HCore
public def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)
local instance grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance

public def map (f : Cx.Hom (X) (Y)) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)
lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl
public def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }
public def group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat
end HCore
public def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)
public def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _
public def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0
lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dif_pos hx]
@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]
lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩
lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _
@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero
@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)
section
variable {x y : X.E i}
@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩
@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩
lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]
end
section
variable {A : Type*} [AddCommGroup A]
public def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)
@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl
lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx
end

namespace Hom
public def H (f : Cx.Hom (X) (Y)) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i
@[simp] lemma H_cl (f : Cx.Hom (X) (Y)) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl
@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma comp_H (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma zero_H (i : ℤ) : (0 : Cx.Hom (X) (Y)).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma add_H (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]
public def HAdd (X : Cx) (Y : Cx) (i : ℤ) : (Cx.Hom (X) (Y)) →+ (X.H i →+ Y.H i) where
  toFun f := f.H i
  map_zero' := zero_H i
  map_add' f g := add_H f g i
@[simp] lemma HAdd_apply (i : ℤ) (f : Cx.Hom (X) (Y)) : HAdd X Y i f = f.H i := by
  unfold HAdd; rfl
@[simp] lemma sub_H (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f - g).H i = f.H i - g.H i :=
  map_sub (HAdd X Y i) f g
@[simp] lemma neg_H (f : Cx.Hom (X) (Y)) (i : ℤ) : (-f).H i = -f.H i :=
  map_neg (HAdd X Y i) f
end Hom
section
variable {Y Z : Cx.{u}}
@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i
@[simp] lemma sub_H (f g : X ⟶ Y) (i : ℤ) : (f - g).H i = f.H i - g.H i := Hom.sub_H f g i
@[simp] lemma neg_H (f : X ⟶ Y) (i : ℤ) : (-f).H i = -f.H i := Hom.neg_H f i
end
public def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)
public def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)
public def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b
public def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)
lemma exact_iff : Subsingleton (X.H i) ↔ ∀ x : X.E i, X.Cycle x → X.Bdry x := by
  constructor
  · intro _ x hx
    exact (cl_eq_zero hx).mp (Subsingleton.elim _ _)
  · intro h
    suffices hz : ∀ a : X.H i, a = 0 from
      ⟨fun a b => (hz a).trans (hz b).symm⟩
    intro a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    exact (cl_eq_zero hx).mpr (h x hx)
public instance [Subsingleton (X.E i)] : Subsingleton (X.H i) := by
  rw [exact_iff]
  intro x _
  rw [Subsingleton.elim x 0]
  exact bdry_zero
namespace Hom
public def Qiso (f : Cx.Hom (X) (Y)) : Prop := ∀ i, Function.Bijective (f.H i)
@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id
lemma Qiso.comp {f : Cx.Hom (X) (Y)} {g : Cx.Hom (Y) (Z)} (hg : g.Qiso) (hf : f.Qiso) :
    (g.comp f).Qiso := by
  intro i; rw [comp_H]; exact (hg i).comp (hf i)
lemma Qiso.cancel_left {f : Cx.Hom (X) (Y)} {g : Cx.Hom (Y) (Z)} (hg : g.Qiso)
    (hc : (g.comp f).Qiso) : f.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff' (hg i) _).mp hc
lemma Qiso.cancel_right {f : Cx.Hom (X) (Y)} {g : Cx.Hom (Y) (Z)} (hf : f.Qiso)
    (hc : (g.comp f).Qiso) : g.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff _ (hf i)).mp hc
lemma H_inj_iff (f : Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Injective (f.H i) ↔
    ∀ x, X.Cycle x → Y.Bdry (f.f i x) → X.Bdry x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx hfx
    rw [← cl_eq_zero hx]
    apply h
    rw [H_cl _ hx]
    exact (cl_eq_zero (hx.map _)).mpr hfx
  · intro h a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_zero hx, cl_eq_zero (hx.map _)]
    exact h x hx
lemma H_surj_iff (f : Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Surjective (f.H i) ↔
    ∀ y, Y.Cycle y → ∃ x, X.Cycle x ∧ Y.Bdry (f.f i x - y) := by
  constructor
  · intro h y hy
    obtain ⟨a, ha⟩ := h (Y.cl y)
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy] at ha
    exact ⟨x, hx, ha⟩
  · intro h b
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    obtain ⟨x, hx, he⟩ := h y hy
    refine ⟨X.cl x, ?_⟩
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy]
    exact he
lemma qiso_of_bijective (f : Cx.Hom (X) (Y)) (h : ∀ i, Function.Bijective (f.f i)) : f.Qiso := by
  intro i
  constructor
  · rw [H_inj_iff]
    rintro x _ ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (h _).2 z
    exact ⟨w, (h _).1 ((f.comm _ w).symm.trans hz)⟩
  · rw [H_surj_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := (h _).2 y
    refine ⟨x, ?_, by simp⟩
    exact (h _).1 (by rw [← f.comm, hy.d_zero, map_zero])
end Hom
end OAI.NumberTheory.Transcendence.Cx
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.CxSh ===
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}
public structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)
public instance _inst_CxSh_additive {S : Site.{u}} (A : CxSh.{u,v} S) (i : ℤ) : (A.sheets i).Additive := A.additive i

namespace CxSh
public def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩
public def d (A : CxSh S) {i j} (h : i+1=j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩
public structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : Cx.Hom (A.stalk p) (B.stalk p)
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)
namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
public def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
 lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)
public def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩
public def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩
@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl
@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl
@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
public instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩
public instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩
public instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩
public instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩
public instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩
public instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩
public instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl
public def Qiso (f : A.Hom B) : Prop := ∀ p, (f.app p).Qiso
end Hom
end CxSh
public def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)
public def Geom.pullCxHom (f : Geom S T) {A : CxSh T} {B : CxSh T} (u : A.Hom B) :
    (f.pullCx A).Hom (f.pullCx B) where
  app p := u.app (f p)
  map i := f.pull_map (u.map i)
namespace CxSh
public structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : Cx.Hom (A.stalk (base p)) (B.stalk p)
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)
public def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i
namespace Arrow
variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}
lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl
lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl
public def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩
public def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩
public def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow
public def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)
lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl
lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl
@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (Geom.comp_id _) fun _ => .refl _
@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (Geom.id_comp _) fun _ => .refl _
lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (Geom.comp_assoc ..).symm fun _ => .refl _
end Arrow
lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _
public def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)
end CxSh
namespace Sh
public structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app
namespace Piece
variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}
public def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩
public def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)
public def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩
public def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩
public def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)
public def chart {U : T.Obj} (i : V.sheets.Hom (f.overS U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩
public def trans (i : Piece f U V) (j : Piece g V W) : Piece (f.comp g) U W :=
  ⟨fun p x => i.app _ (j.app p x), by rw [Geom.pull_comp]; exact (g.pull_map i.map).comp j.map⟩
public def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)
public def post (i : Piece f U V) {U' : Sh T} (k : U.Hom U') : Piece f U' V :=
  ofMap ((f.pullHom k).comp i.hom)
public def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩
 lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl
end Piece
end Sh
namespace CxSh
variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}
public def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    Cx.Hom (A.sectionCx U) (A.stalk p) where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl
lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))
lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s
public def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩
namespace Arrow
public def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    Cx.Hom (A.sectionCx U) (B.sectionCx V) where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _
lemma eval_onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) :
    (B.sectionEval V p x).comp (u.onSection k) =
    (u.app p).comp (A.sectionEval U _ (k.app p x)) :=
  Cx.Hom.ext fun _ _ => rfl
lemma eval_onSection_f (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) (i s) :
    (B.sectionEval V p x).f i ((u.onSection k).f i s) =
    (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s) := rfl
lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl
lemma comp_onSection {W : Sh R} {C : CxSh R}
    (v : B.Arrow C) (u : A.Arrow B) (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onSection (k.trans l) = (v.onSection l).comp (u.onSection k) := rfl
lemma onSection_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onSection k = u'.onSection k' := by
  subst u'
  obtain rfl : k = k' := Sh.Piece.ext fun p x => h' p rfl x
  rfl
end Arrow
public def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
    Cx.Hom (A.sectionCx U) (A.sectionCx V):=
  (Arrow.id A).onSection (.ofHom i)
lemma res_comp (A : CxSh T) {U : Sh T} {V : Sh T} {W : Sh T}
    (i : V.Hom U) (j : W.Hom V) :
    A.res (i.comp j) = (A.res j).comp (A.res i) := rfl
lemma eval_res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) (p : T.pt) (x : V p) (j s) :
    (A.sectionEval V p x).f j ((A.res i).f j s) =
    (A.sectionEval U p (i p x)).f j s := rfl
namespace Hom
variable {C : CxSh T}
public def onSection (f : A.Hom C) (U : Sh T) : Cx.Hom (A.sectionCx U) (C.sectionCx U):=
  f.arrow.onSection (.id _)
lemma id_onSection (U : Sh T) : (id A).onSection U = .id _ := rfl
lemma comp_onSection {D : CxSh T} (g : C.Hom D) (f : A.Hom C) (U : Sh T) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl
lemma eval_onSection (f : A.Hom C) (U : Sh T) (p : T.pt) (x : U p) (j s) :
    (C.sectionEval U p x).f j ((f.onSection U).f j s) =
    (f.app p).f j ((A.sectionEval U p x).f j s) := rfl
end Hom
public abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)
public noncomputable def presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl
public def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _
public def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)
end CxSh
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Diagram ===
section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence
universe u v
public structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)
variable {J I : Type*} [Category* J] [Category* I]
namespace Sites


public structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
namespace Map
lemma ext {α β : S.Map T} (h : ∀ i, α.app i = β.app i) : α = β := by cases α; cases β; cases (funext h); rfl
public def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp [Sites.map_id]
public def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]
@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl
@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := ext fun i => by simp
@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := ext fun i => by simp
lemma comp_assoc (γ : R.Map Q) (β : T.Map R) (α : S.Map T) :
    (γ.comp β).comp α = γ.comp (β.comp α) := ext fun i => Geom.comp_assoc ..
end Map
public def pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]
lemma pre_obj (S : Sites J) (F : I ⥤ J) (i) : (S.pre F).obj i = S.obj (F.obj i) := rfl
lemma pre_map (S : Sites J) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (S.pre F).map f = S.map (F.map f) := rfl
public def Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Map.pre_app (α : S.Map T) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
public def preMap (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) : (S.pre F).Map (S.pre G) where
  app i := S.map (η.app i)
  naturality f := by dsimp [pre_map]; exact (S.map_comp (η.app _) (G.map f)).symm.trans ((congrArg S.map (η.naturality f).symm).trans (S.map_comp (F.map f) (η.app _)))
lemma preMap_app (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (S.preMap η).app i = S.map (η.app i) := rfl
@[simp] lemma preMap_id (S : Sites J) (F : I ⥤ J) :
    S.preMap (𝟙 F) = .id _ := Map.ext fun i => S.map_id _
lemma preMap_comp (S : Sites J) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    S.preMap (η ≫ θ) = (S.preMap θ).comp (S.preMap η) := Map.ext fun i => S.map_comp _ _
end Sites
open CxSh.Arrow (ofHom)
public structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))
namespace Coeffs
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
public def atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    Cx.Hom ((A.obj j).stalk (S.map f p)) ((A.obj i).stalk p):=
  (A.move f).app p
public def map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map
lemma map_base (A : Coeffs S) {i j} (f : i ⟶ j) :
    (A.map f).base = S.map f := rfl
lemma map_app (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.map f).app p = A.atPt f p := rfl
@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i
lemma map_comp (A : Coeffs S) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    A.map (f ≫ g) = (A.map f).comp (A.map g) :=
  A.move_comp ..

public structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)
namespace Arrow
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}
lemma ext {α β : A.Arrow B} (h : ∀ i, α.app i = β.app i) : α = β := by cases α; cases β; cases (funext h); rfl
public def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm
lemma base_app (α : A.Arrow B) (i) : α.base.app i = (α.app i).base := rfl
public def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp
public def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_base : (id A).base = .id _ := rfl
@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl
@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := ext fun i => by simp
@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := ext fun i => by simp
lemma comp_assoc (γ : C.Arrow D) (β : B.Arrow C) (α : A.Arrow B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := ext fun i => CxSh.Arrow.comp_assoc ..
end Arrow
public structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)
namespace Hom
variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl
 lemma ext {α β : A.Hom B} (h : ∀ i, α.app i = β.app i) : α = β :=
  app_injective (funext h)
lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)
public def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f
@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl
@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl
public def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl
public def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl
@[simp] lemma comp_arrow (β : B.Hom C) (α : A.Hom B) :
    (β.comp α).arrow = β.arrow.comp α.arrow := Arrow.ext fun i => CxSh.Hom.comp_arrow ..
@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl
lemma comp_assoc (γ : C.Hom D) (β : B.Hom C) (α : A.Hom B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl
lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)
public instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩
public instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
public instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
public instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
public instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
public instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
public instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
public def Qiso (α : A.Hom B) : Prop := ∀ i, (α.app i).Qiso
end Hom
public def pre (A : Coeffs S) (F : I ⥤ J) : Coeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move f := A.move (F.map f)
  move_id i := by
    change A.map (F.map (𝟙 i)) = .id _
    rw [F.map_id, A.map_id]
  move_comp f g := by
    change A.map (F.map (f ≫ g)) = _
    rw [F.map_comp]; exact A.map_comp ..
lemma pre_obj (A : Coeffs S) (F : I ⥤ J) (i) : (A.pre F).obj i = A.obj (F.obj i) := rfl
lemma pre_map (A : Coeffs S) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (A.pre F).map f = A.map (F.map f) := rfl
public def Arrow.pre {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (A.pre F).Arrow (B.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Arrow.pre_app {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Arrow.pre_base {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (α.pre F).base = α.base.pre F := rfl
public def Hom.pre {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (A.pre F).Hom (B.pre F) where
  app i := α.app (F.obj i)
  commute f := α.commute (F.map f)
lemma Hom.pre_app {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Hom.pre_arrow {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (α.pre F).arrow = α.arrow.pre F := rfl
public def preMap (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.pre G).Arrow (A.pre F) where
  app i := A.map (η.app i)
  naturality f := by dsimp [pre_map]; exact (A.map_comp (F.map f) (η.app _)).symm.trans ((congrArg A.map (η.naturality f)).trans (A.map_comp (η.app _) (G.map f)))
lemma preMap_app (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.map (η.app i) := rfl
@[simp] lemma preMap_base (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).base = S.preMap η := rfl
@[simp] lemma preMap_id (A : Coeffs S) (F : I ⥤ J) :
    A.preMap (𝟙 F) = .id _ := Arrow.ext fun i => A.map_id _
lemma preMap_comp (A : Coeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    A.preMap (η ≫ θ) = (A.preMap η).comp (A.preMap θ) := Arrow.ext fun i => A.map_comp ..
lemma Arrow.pre_naturality {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B)
    {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).comp (α.pre G) = (α.pre F).comp (A.preMap η) := Arrow.ext fun i => α.naturality _
public def const (S : Sites J) (X : Cx) : Coeffs S where
  obj i := .const (S.obj i) X
  move f := (CxSh.Arrow.const (S.map f) (.id X)).hom
  move_id i := CxSh.Arrow.ext (S.map_id i) fun _ => .refl _
  move_comp f g := CxSh.Arrow.ext (S.map_comp f g) fun _ => .refl _
lemma const_obj (S : Sites J) (X : Cx) (i) :
    (const S X).obj i = .const (S.obj i) X := rfl
lemma const_map (S : Sites J) (X : Cx) {i j} (f : i ⟶ j) :
    (const S X).map f = .const (S.map f) (.id _) := rfl
public def Arrow.const (g : T.Map S) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (const S X).Arrow (const T Y) where
  app i := .const (g.app i) u
  naturality f := CxSh.Arrow.ext (g.naturality f).symm fun _ => .refl _
@[simp] lemma Arrow.const_base (g : T.Map S) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (Arrow.const g u).base = g := rfl
lemma Arrow.const_app (g : T.Map S) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) (i) :
    (Arrow.const g u).app i = .const (g.app i) u := rfl
@[simp] lemma Arrow.const_id (S : Sites J) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl
lemma Arrow.const_comp (g : T.Map S) (h : R.Map T)
    {X : Cx} {Y : Cx} {Z : Cx} (u : Cx.Hom (X) (Y)) (v : Cx.Hom (Y) (Z)) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl
public def Hom.const (S : Sites J) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (const S X).Hom (const S Y) where
  app _ := ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩
  commute _ _ := rfl
@[simp] lemma Hom.const_arrow (S : Sites J) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl
@[simp] lemma Hom.const_id (S : Sites J) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl
lemma Hom.const_comp (S : Sites J) {X : Cx} {Y : Cx} {Z : Cx}
    (v : Cx.Hom (Y) (Z)) (u : Cx.Hom (X) (Y)) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl
end Coeffs
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Map ===
section
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
namespace EtSite
public abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f
@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  OverSite.map_id _ _
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map ((f ≫ g)) = (map g).comp (map f) :=
  OverSite.map_comp _ _ f g
@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl
end EtSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Strict ===
section
section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]
lemma spMap_inj {S : Type} [CommRing S] : Function.Injective (Sp.map (A := R) (B := S)) :=
  Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : (s ≫ f) = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)
lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : (s ≫ f) = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (((g ≫ f)) ≫ s) = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]
public structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, (s ≫ f) = 𝟙 _ ∧ s a = y
namespace IsStrictCenter
variable {a : X} (ha : IsStrictCenter a)
include ha
lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩
lemma eq_top (U : X.Opens) (h : a ∈ U) : U = ⊤ := by
  have := ha.isIso U.ι ⟨⟨a, h⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := U.ι.surjective x
  exact t.property
lemma specializes (x : X) : x ⤳ a := by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s, hs⟩ : X.Opens)
  rw [ha.eq_top ⟨s, hs⟩ h]
  trivial
lemma isClosed : IsClosed ({a} : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq
lemma hom_ext {u v : X ⟶ Y} (f : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h : (u ≫ f) = (v ≫ f)) {T : Scheme.{0}} (p : T ⟶ X)
    (hp : a ∈ Set.range p) (h' : (p ≫ u) = (p ≫ v)) :
    u = v := by
  obtain ⟨t, ht⟩ := hp
  have := OverPoint.isOpenImmersion_equalizer f h
  have := ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)
lemma eq_of_center {u v : X ⟶ Y} (f : Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu : (u ≫ f) = 𝟙 _) (hv : (v ≫ f) = 𝟙 _) (h : u a = v a) :
    u = v := by
  have := isOpenImmersion_of_section f v hv
  have H := ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a, h.symm⟩
  have w : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm
variable {K : Type} [Field K]
lemma section_with (f : Y ⟶ X) [Etale f] (p : Sp K ⟶ Y) (hp : f (p default) = a) :
    ∃ s : X ⟶ Y, (s ≫ f) = 𝟙 _ ∧ (((p ≫ f)) ≫ s) = p := by
  obtain ⟨s, h₁, h₂⟩ := ha.section_through f _ hp
  have := isOpenImmersion_of_section f s h₁
  refine ⟨s, h₁, section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a, h₂⟩
lemma exists_lift (f : Y ⟶ Z) [Etale f] (g : X ⟶ Z)
    (p : Sp K ⟶ Y) (q : Sp K ⟶ X) (hq : q default = a)
    (h : (p ≫ f) = (q ≫ g)) :
    ∃ l : X ⟶ Y, (l ≫ f) = g ∧ (q ≫ l) = p := by
  let t := pullback.lift p q h
  have ht : (t ≫ pullback.snd f g) = q := pullback.lift_snd ..
  obtain ⟨s, h₁, h₂⟩ := ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply, ht, hq])
  refine ⟨(s ≫ pullback.fst _ _), ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, ← ht, h₂]
    exact pullback.lift_fst ..
lemma of_iso (e : X ⟶ Y) [IsIso e] : IsStrictCenter (e a) := by
  constructor
  intro Z f _ z hz
  obtain ⟨s, h₁, h₂⟩ := ha.section_through ((f ≫ inv e)) z
    (by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  refine ⟨(inv e ≫ s), ?_, ?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, h₂]
end IsStrictCenter
namespace Hensel
variable [HenselianLocalRing R]
open IsLocalRing
lemma affine_smooth_section {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ Sp A) (h : (p ≫ f) = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ Sp A, (s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p := by
  obtain ⟨f, rfl⟩ : ∃ f', Sp.map f' = f := ⟨_, Sp.map_pre _⟩
  obtain ⟨p, rfl⟩ : ∃ p', Sp.map p' = p := ⟨_, Sp.map_pre _⟩
  let := f.toAlgebra
  have : Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g, hg⟩ := smooth_lift (R := R) (A := R)
    { p with commutes' := DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)
lemma smooth_section (f : X ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ X) (h : (p ≫ f) = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ X, (s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p := by
  obtain ⟨A, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := p default) (U := ⊤) trivial
  have w : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s, hs₁, hs₂⟩ := affine_smooth_section ((j ≫ f)) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc, h])
  exact ⟨(s ≫ j), by rw [Category.assoc, hs₁], by
    rw [← Category.assoc, hs₂, IsOpenImmersion.lift_fac]⟩
lemma exists_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (p : Sp (ResidueField R) ⟶ X)
    (h : (p ≫ f) = (Sp.map (residue R) ≫ g)) :
    ∃ l : Sp R ⟶ X, (l ≫ f) = g ∧ (Sp.map (residue R) ≫ l) = p := by
  obtain ⟨s, h₁, h₂⟩ := smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨(s ≫ pullback.fst _ _), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp], by
    rw [← Category.assoc, h₂, pullback.lift_fst]⟩
end Hensel
lemma spMap_field_closed [IsLocalRing R] {K : Type} [Field K] (f : R →+* K)
    [IsLocalHom f] (x : Sp K) :
    Sp.map f x = closedPoint R := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f
lemma isStrictCenter_closedPoint (R : Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X := Sp R) (closedPoint R) where
  section_through f _ y hy := by
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s, h₁, h₂⟩ := Hensel.smooth_section f p hp₁
    exact ⟨s, h₁, by rw [← h₂, Scheme.Hom.comp_apply, spMap_field_closed] at hp₂; exact hp₂⟩
lemma isStrictCenter_field {K : Type} [Field K] [IsSepClosed K] (a : Sp K) :
    IsStrictCenter a := by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _
open Polynomial
open scoped Polynomial
namespace StrictHenselian
lemma of_lift_simple [IsLocalRing R] {K : Type*} [Field K] [IsSepClosed K]
    (v : R →+* K) [IsLocalHom v]
    (h : ∀ p : R[X], p.Monic → ∀ a : K, p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0 → ∃ r : R, p.IsRoot r ∧ v r = a) :
    StrictHenselian R := by
  let f := ResidueField.lift v
  have he : f.comp (residue R) = v := by ext; simp [f]
  have he₁ (p : R[X]) (a : ResidueField R) : p.eval₂ v (f a) = f (aeval a p) := by
    rw [← he, aeval_def, ResidueField.algebraMap_eq]
    rw [← eval₂_map, eval₂_at_apply, Polynomial.eval_map]
  have : HenselianLocalRing R := by
    apply ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r, hr, hr'⟩ := h p hp (f a) (by rw [he₁, ha, map_zero])
      (by rw [he₁, _root_.map_ne_zero]; exact ha')
    exact ⟨r, hr, f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha' : p.derivative.eval₂ f a ≠ 0 := by
    have := IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha, h0] at this
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map, he] at ha ha'
  obtain ⟨r, hr, -⟩ := h q hq a ha ha'
  exact ⟨residue R r, by rw [Polynomial.eval_map, eval₂_at_apply, hr, map_zero]⟩
end StrictHenselian
namespace Hensel
variable {A : Type} [CommRing A] {K : Type} [Field K]
public def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g
namespace EtaleLifting
variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)
lemma of_scheme
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ Sp A) [Etale f]
      (g : Sp K ⟶ Y), (g ≫ f) = (Sp.map v ≫ Sp.map i) →
        ∃ u : Sp R ⟶ Y, (u ≫ f) = Sp.map i ∧ (Sp.map v ≫ u) = g) :
    EtaleLifting i v := by
  intro B _ f hf g he
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u, h₁, h₂⟩ := h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp, he, Sp.map_comp])
  exact ⟨Sp.pre u, spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₁]),
    spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₂])⟩
include h
lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u
lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact (P.hasMap_X.map f).1
end EtaleLifting
end Hensel
lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)
lemma StrictHenselian.of_approx {K : Type} [Field K] [IsSepClosed K]
    (v : R →+* K)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type) (_ : CommRing A) (i : A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R := by
  have : IsLocalHom v := by
    constructor
    intro x
    obtain ⟨A, _, i, hi, hx⟩ := h _ (Set.finite_singleton x)
    obtain ⟨a, rfl⟩ := hx (Set.mem_singleton x)
    exact hi.isUnit a
  have := isLocalRing_of_local v
  refine ⟨inferInstance, of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A, _, i, hi, hr⟩ := h _ (p.support.finite_toSet.image p.coeff)
  have hl : p ∈ lifts i := by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans hn.symm⟩
    · exact hr ⟨n, mem_support_iff.mpr hn, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'
lemma strict_of_center {a : Sp R} (ha : IsStrictCenter a) :
    StrictHenselian R := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R, inferInstance, RingHom.id _, Hensel.EtaleLifting.of_scheme ?_, fun r _ => ⟨r, rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg
lemma IsStrictCenter.unique {a b : X} (ha : IsStrictCenter a) (hb : IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq
theorem isStrictCenter_iff (a : X) :
    IsStrictCenter a ↔ ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (e : Sp R ≅ X), e.hom (closedPoint R) = a := by
  constructor
  · intro ha
    obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := a) (U := ⊤) trivial
    have := ha.isIso j hj
    have := strict_of_center (ha.of_iso (inv j))
    exact ⟨R, _, this, asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R, _, _, e, rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Basis ===
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}}
public structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (trans h₂ ≫ trans h₁) = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : (trans h ≫ map i) = map j
  pt_trans {i j : Idx} (h : i ≤ j) : ((pt j).hom ≫ trans h) = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, (g ≫ f) = trans h ∧ ((pt j).hom ≫ g) = t.hom
namespace AffineBasis
public noncomputable instance _inst_2dc2_order_1 : {X : AlgebraicGeometry.Scheme.{0}} → {x : X.GeomPt} → (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) → Preorder.{0} self.Idx := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.order
public noncomputable instance _inst_2dc2_directed_2 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x), IsDirectedOrder.{0} self.Idx := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.directed
public noncomputable instance _inst_2dc2_nonempty_3 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x), Nonempty.{1} self.Idx := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.nonempty
public noncomputable instance _inst_2dc2_cr_4 : {X : AlgebraicGeometry.Scheme.{0}} → {x : X.GeomPt} → (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.cr
public noncomputable instance _inst_2dc2_et_5 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.et
@[simp] theorem _simp_trans_id {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) (i : self.Idx) : self.trans (le_refl i) = 𝟙 _ := self.trans_id i
@[simp] theorem _simp_trans_comp {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j k : self.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) : (self.trans h₂ ≫ self.trans h₁) = self.trans (h₁.trans h₂) := self.trans_comp h₁ h₂
@[simp] theorem trans_comp_assoc {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j k : self.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) {Z : AlgebraicGeometry.Scheme.{0}} (h : AlgebraicGeometry.Sp (self.ring i) ⟶ Z) : (self.trans h₂ ≫ ((self.trans h₁ ≫ h))) = (self.trans (h₁.trans h₂) ≫ h) := by rw [← CategoryTheory.Category.assoc, self.trans_comp h₁ h₂]
@[simp] theorem _simp_2dc2_trans_map_8 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) (self.map i)) (self.map j) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.trans_map
@[simp] theorem trans_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.map i) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.map j) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.trans_map]
@[simp] theorem _simp_2dc2_pt_trans_9 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt j)) (self.trans h)) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt i)) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.pt_trans
@[simp] theorem pt_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} (self.ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt j)) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt i)) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.pt_trans]
variable {x : X.GeomPt} (B : x.AffineBasis)
lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, (g ≫ f) = B.map i ∧ ((B.pt i).hom ≫ g) = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, (g ≫ pullback.snd _ _), ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..
end AffineBasis
public structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ (g ≫ f) = map i ∧ y ∈ Set.range g
public noncomputable instance _inst_2dc2_cr_10 : {X : AlgebraicGeometry.Scheme.{0}} → (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.cr
public noncomputable instance _inst_2dc2_et_11 : ∀ {X : AlgebraicGeometry.Scheme.{0}} (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.et
public instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk ((g ≫ f))
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := CategoryTheory.Functor.map_isIso (CategoryTheory.Over.forget X) h.hom
  refine ⟨i, (l ≫ g), inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩
namespace SmallAtlas
variable (A : SmallAtlas X) (x : X.GeomPt)
public structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)
namespace Nbhd
variable {A x}
public abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
public abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i
public structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : (left ≫ N.map) = M.map
  fac : (M.pt.hom ≫ left) = N.pt.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N} : Eq.{1} x_1.left y.left → Eq.{1} x_1 y := by cases x_1; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext_iff {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N} : Eq.{1} x_1 y ↔ Eq.{1} x_1.left y.left := by cases x_1; cases y; simp
@[simp] theorem _simp_2dc2_w_12 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left N.map) M.map := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w
@[simp] theorem Hom.w_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left (CategoryTheory.CategoryStruct.comp.{0, 1} N.map h)) (CategoryTheory.CategoryStruct.comp.{0, 1} M.map h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w]
@[simp] theorem _simp_2dc2_fac_13 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) self.left) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac
@[simp] theorem Hom.fac_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} N.sp Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) (CategoryTheory.CategoryStruct.comp.{0, 1} self.left h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac]
public instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨(f.left ≫ g.left), by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
variable (A)
private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, (g ≫ f) = N.map ∧ (N.pt.hom ≫ g) = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩
variable {A}
private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      (g ≫ f) = u.left ∧ (M.pt.hom ≫ g) = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := (f ≫ N.map))
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨(g ≫ f), by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac
public instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨(g ≫ pullback.snd _ _), ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change (a.left ≫ u.left) = (a.left ≫ v.left)
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]
private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, (v ≫ f) = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F ((F.map p ≫ g ≫ f)) (F.map q)
  exact ⟨k, (t ≫ q), (F.map t ≫ F.map p ≫ g), by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩
open Opposite
variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, (q.left ≫ g), ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]
end Nbhd
end SmallAtlas
public instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x
public def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global ===
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    ((f ≫ g)).appTop z = f.appTop (g.appTop z) := rfl
lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl
namespace Sp
@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
public def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))
lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl
lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = (X.toSpecΓ ≫ map f) := rfl
@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl
@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]
@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]
lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj ((f ≫ g)) r = f.appTop (adj g r) := rfl
@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj ((f ≫ map g)) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]
end Sp
namespace Scheme.pt
public def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl
lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl
@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']
lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]
lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
public def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl
@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl
@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    ((f ≫ g)).unitMap u = f.unitMap (g.unitMap u) := rfl
end Scheme.Hom
namespace Scheme.pt
public def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl
@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl
end Scheme.pt
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Loc ===
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y Z : Scheme.{0}} (x : X.GeomPt)
section
public abbrev Idx := x.basis.Idx
public abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)
public def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)
@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _
lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)
lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])
end
private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)
public def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)
section
public def O : Type := x.locRing
public instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)
public abbrev loc := Sp x.O
end
public def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i
section
@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm
lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩
lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩
lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩
public def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)
@[simp]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    (x.proj j ≫ x.basis.trans h) = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))
lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), (p j ≫ x.basis.trans e) = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, (f ≫ x.proj i) = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]
lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, (f ≫ x.proj i) = (g ≫ x.proj i)) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]
public def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  (x.proj i ≫ x.basis.map i)
@[simp]
lemma proj_map (i : x.Idx) :
    (x.proj i ≫ x.basis.map i) = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = (x.proj j ≫ x.basis.map j)
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]
lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, (Sp.map v ≫ x.proj i) = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩
public def val : x.O →+* x.Ω := x.val_exists.choose
lemma val_proj (i : x.Idx) : (Sp.map x.val ≫ x.proj i) = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i
lemma val_locMap : (Sp.map x.val ≫ x.locMap) = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]
public def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩
public abbrev locPt : x.loc.GeomPt := x.locLift.up
lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl
@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up
@[simp]
lemma locPt_locMap : (x.locPt.hom ≫ x.locMap) = x.hom := x.val_locMap
@[simp]
lemma locPt_proj (i : x.Idx) : (x.locPt.hom ≫ x.proj i) = (x.basis.pt i).hom := x.val_proj i
lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = (Sp.map x.val ≫ x.proj i) at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨(x.proj j ≫ g), by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩
private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩
public instance : StrictHenselian x.O := x.strict_aux.2
public instance : IsLocalHom x.val := x.strict_aux.1
@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _
lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _
end
end OAI.NumberTheory.Transcendence.OverPoint
section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]
public class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : (a ≫ f) = (p ≫ g)) :
    ∃ l : T ⟶ X, (l ≫ f) = g ∧ (p ≫ l) = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : (u ≫ f) = (v ≫ f)) (e : (p ≫ u) = (p ≫ v)) : u = v
namespace StrictUniqueLift
lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : (a ≫ f) = (p ≫ g)) :
    ∃ l : T ⟶ X, (l ≫ f) = g ∧ (p ≫ l) = a := existsLift p h g a w
lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : (u ≫ f) = (v ≫ f)) (e : (p ≫ u) = (p ≫ v)) : u = v := homExt p h w e
public instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e
public instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift ((f ≫ g)) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k ((a ≫ f)) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]
lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift ((f ≫ g))] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift ((f ≫ g)) p h ((k ≫ g)) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext ((f ≫ g)) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e
lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h ((k ≫ g)) ((a ≫ i))
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w
end StrictUniqueLift
namespace OverPoint
variable (x : X.GeomPt)
public instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g ((a ≫ x.proj i)) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : (m ≫ x.hom) = (p ≫ g)) :
    ∃ l : T ⟶ x.loc, (l ≫ x.locMap) = g ∧ (p ≫ l) = (m ≫ x.locPt.hom) :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])
lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : (u ≫ x.locMap) = (v ≫ x.locMap)) (e : (p ≫ u) = (p ≫ v)) :
    u = v := StrictUniqueLift.ext _ p h w e
lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]
lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : (u ≫ f) = (v ≫ f)) (e : (x.locPt.hom ≫ u) = (x.locPt.hom ≫ v)) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e
namespace Lift
variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
lemma span_exists : ∃ l : x.loc ⟶ Y, (l ≫ f) = x.locMap ∧ (x.locPt.hom ≫ l) = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def span : x.loc ⟶ Y := t.span_exists.choose
@[simp] lemma span_fac : (t.span ≫ f) = x.locMap :=
  t.span_exists.choose_spec.1
@[simp] lemma span_fac_assoc {W : Scheme.{0}} (h : X ⟶ W) : (t.span ≫ ((f ≫ h))) = (x.locMap ≫ h) := by rw [← Category.assoc, t.span_fac]
@[simp] lemma locPt_span : (x.locPt.hom ≫ t.span) = t.hom :=
  t.span_exists.choose_spec.2
@[simp] lemma locPt_span_assoc {W : Scheme.{0}} (h : Y ⟶ W) : (x.locPt.hom ≫ ((t.span ≫ h))) = (t.hom ≫ h) := by rw [← Category.assoc, t.locPt_span]
lemma eq_span (u : x.loc ⟶ Y) (w : (u ≫ f) = x.locMap)
    (e : (x.locPt.hom ≫ u) = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : (g ≫ f') = f) :
    (t.post g w).span = (t.span ≫ g) := by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc, t.locPt_span]; rfl)
lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩
public instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift ((t.span ≫ f)) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f
end Lift
@[simp]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = (t.span ≫ i.left) := t.span_post i.left i.w
@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm
@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm
variable (f : X ⟶ Y)
lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    (l ≫ (x.push f).locMap) = (x.locMap ≫ f) ∧
    (x.locPt.hom ≫ l) = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose
@[simp]
lemma mapLoc_locMap :
    (x.mapLoc f ≫ (x.push f).locMap) = (x.locMap ≫ f) :=
  (x.mapLoc_exists f).choose_spec.1
@[simp]
lemma locPt_mapLoc :
    (x.locPt.hom ≫ x.mapLoc f) = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2
@[simp] lemma locPt_mapLoc_assoc {W : Scheme.{0}} (h : (x.push f).loc ⟶ W) : (x.locPt.hom ≫ ((x.mapLoc f ≫ h))) = ((x.push f).locPt.hom ≫ h) := by rw [← Category.assoc, x.locPt_mapLoc f]
@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)
public def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f
@[simp]
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    (x.mapLocTo f y h ≫ y.locMap) = (x.locMap ≫ f) := by
  subst y; exact mapLoc_locMap ..
@[simp] lemma mapLocTo_locMap_assoc (y : Y.GeomPt) (h : x.push f = y) {W : Scheme.{0}} (u : Y ⟶ W) :
    (x.mapLocTo f y h ≫ ((y.locMap ≫ u))) = (x.locMap ≫ ((f ≫ u))) := by
  rw [← Category.assoc, x.mapLocTo_locMap f y h, Category.assoc]
@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..
lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl
@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))
lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    (x.mapLocTo f y h ≫ y.mapLocTo g z k) =
      x.mapLocTo ((f ≫ g)) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by rw [Category.assoc, mapLocTo_locMap, mapLocTo_locMap_assoc, mapLocTo_locMap])
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc ((f ≫ g)) = (x.mapLoc f ≫ (x.push f).mapLoc g) :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm
lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id
lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    (x.mapLoc f ≫ (t.map w).span) = (t.span ≫ i) := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc, Lift.locPt_span, Lift.locPt_span_assoc, Lift.hom_map]
section
variable [StrictUniqueLift f]
@[simp]
lemma mapLoc_span : (x.mapLoc f ≫ (x.taut f).span) = x.locMap :=
  x.ext_loc f (by rw [Category.assoc, Lift.span_fac, mapLoc_locMap]) (by rw [← Category.assoc, x.locPt_mapLoc, Lift.locPt_span]; exact x.locPt_locMap.symm)
public instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by rw [Lift.locPt_span]; exact x.locPt_locMap)
  exact ⟨g,
    x.ext_loc x.locMap (by rw [Category.assoc, h₁, mapLoc_span, Category.id_comp]) (by rw [← Category.assoc, x.locPt_mapLoc, h₂, Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂, x.locPt_mapLoc, Category.comp_id])⟩
public instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance
end
variable {x f}
namespace Lift
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
public abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up
@[simp]
lemma down_span : (t.down ≫ t.span) = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f
omit [StrictUniqueLift f] in
@[simp]
lemma locPt_down : (t.up.locPt.hom ≫ t.down) = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f
end Lift
variable (x f)
public def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)
@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _
@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a
public instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)
lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))
lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO ((f ≫ g)) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      (x.mapLoc f ≫ (x.push f).mapLoc g) := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO ((f ≫ g))).trans ((x.mapLoc_comp f g).trans h.symm))
lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩
lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _
public def locPoint : X.pt x.O := ⟨x.locMap⟩
@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt
lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)
public def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint
public instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance
lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..
lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl
public def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ
lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl
lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..
lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl
lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap
lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]
lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
end OverPoint
end OAI.NumberTheory.Transcendence
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.locPt_locMap_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} (OAI.NumberTheory.Transcendence.OverPoint.locPt x)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.locPt_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.down (CategoryTheory.CategoryStruct.comp.{0, 1} t.span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.up.{1} t).locMap h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.push.{1} x f).locMap h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {i j : OAI.NumberTheory.Transcendence.OverPoint.Idx x} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x j) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_comp_assoc {X Y Z : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt) (h : x.push f = y) (k : y.push g = z) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h_1 : z.loc ⟶ Z_1) : (x.mapLocTo f y h ≫ ((y.mapLocTo g z k ≫ h_1))) = (x.mapLocTo ((f ≫ g)) z (by subst y z; rfl) ≫ h_1) := by rw [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_comp]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.taut.{1} x f).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : OAI.NumberTheory.Transcendence.OverPoint.Idx x) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).map i) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.locPt_proj_assoc {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : x.Idx) {Z : AlgebraicGeometry.Scheme.{0}} (h : AlgebraicGeometry.Sp (x.basis.ring i) ⟶ Z) : (x.locPt.hom ≫ ((x.proj i ≫ h))) = ((x.basis.pt i).hom ≫ h) := by rw [← CategoryTheory.Category.assoc, x.locPt_proj i]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.locPt_down_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.loc x) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.up.{1} t).locPt) (CategoryTheory.CategoryStruct.comp.{0, 1} t.down h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} (OAI.NumberTheory.Transcendence.OverPoint.locPt x)) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.locPt_down]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_map_assoc : ∀ {X Y Z T : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {i : Quiver.Hom.{0, 1} Z T} {u : Quiver.Hom.{0, 1} Z X} {v : Quiver.Hom.{0, 1} T Y} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift u] [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift v] (w : CategoryTheory.CommSq.{0, 1} i u v f) (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x u) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} T Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.map.{1} t w).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} i h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.span_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_res_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {U V : X.EtChart} (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x (OAI.NumberTheory.Transcendence.OverChart.hom.{1} U)) (i : Quiver.Hom.{0, 1} U V) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.left.{1} V) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.res.{1} t i).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{1} i) h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.span_res]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post_assoc : ∀ {X Y Z : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) (g : Quiver.Hom.{0, 1} Y Z) {f' : Quiver.Hom.{0, 1} Z X} [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift f'] (w : Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} g f') f) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Z Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.post.{1} t g w).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} g h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post]; try rw [CategoryTheory.Category.assoc]
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.LocFlat ===
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}} (x : X.GeomPt)
public instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale ((x.basis.trans h ≫ x.basis.map i)) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)
lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this
private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk
lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]
public instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)
public instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance
lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)
lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective
lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]
lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)
lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs
lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, (x.locMap ≫ f) = (x.locMap ≫ g)) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x
lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk
section
variable (f : Y ⟶ X) [StrictUniqueLift f]
lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := (p.hom ≫ pullback.fst f x.hom)
  let b := (p.hom ≫ pullback.snd f x.hom)
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp
lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩
end
lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Defs ===
section
namespace OAI.NumberTheory.Transcendence
universe u v w
variable {S : Site}
public structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)
public instance _inst_RingSh_commRing {S : Site.{u}} (R : RingSh.{u,v} S) (p : S.pt) : CommRing (R.stalk p) := R.instCommRing p

public instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩
public structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)
public instance _inst_ModSh_addCommGroup {S : Site.{u}} {R : RingSh.{u,v} S} (M : ModSh.{u,v,w} R) (p : S.pt) : AddCommGroup (M.stalk p) := M.instAddCommGroup p
public instance _inst_ModSh_module {S : Site.{u}} {R : RingSh.{u,v} S} (M : ModSh.{u,v,w} R) (p : S.pt) : Module (R.stalk p) (M.stalk p) := M.instModule p

public instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩
namespace RingSh
variable (R : RingSh S)
public abbrev Fam := S.Fam R
public abbrev Raw := ∀ p, R p
public abbrev Good {U : S.Obj} := R.sheets.Good (U := U)
public instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg
public abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul
end RingSh
variable {R : RingSh S}
namespace ModSh
variable (M : ModSh R)
public abbrev Fam := S.Fam M
public abbrev Raw := ∀ p, M p
public abbrev Good {U : S.Obj} := M.sheets.Good (U := U)
public instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg
public abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance
public abbrev toSh : Sh S := ⟨_, M.sheets⟩
end ModSh
public abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
public abbrev RingSh.toSh (R : RingSh S) := R.self.toSh
public structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
public structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
namespace RingSh.Hom
variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}
lemma ext {f g : M.Hom N} (h : ∀ p x, f.stalk p x = g.stalk p x) : f = g := by cases f; cases g; congr 1; funext p; exact RingHom.ext (h p)
public instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩
public def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl
public def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := ext fun _ _ => rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := ext fun _ _ => rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := ext fun _ _ => rfl
public abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
public abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
public def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end RingSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}
lemma ext {f g : M.Hom N} (h : ∀ p x, f.stalk p x = g.stalk p x) : f = g := by cases f; cases g; congr 1; funext p; exact LinearMap.ext (h p)
public instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩
public def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl
public def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := ext fun _ _ => rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := ext fun _ _ => rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := ext fun _ _ => rfl
public abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
public abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
public def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end ModSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R}
public def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)
public instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩
public instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩
public instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩
public instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩
public instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩
public instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩
public instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun f g h ↦ by cases f; cases g; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl
public def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl
end ModSh.Hom
public structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
public structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
public structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)
public instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩
public instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩
public instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Sections ===
section
namespace OAI.NumberTheory.Transcendence
variable {S : Site}
variable {D : S.pt → Type*} {d : Sheets D}
namespace Sheets
variable {A : S.pt → Type*} {B : S.pt → Type*}
public class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))
public class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))
public instance [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩
variable {a : Sheets A} {b : Sheets B} {U : S.Obj}
section
variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]
lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'
lemma Global.smul {s : ∀ p, A p} {t : ∀ p, B p}
    (h : a.Global s) (h' : b.Global t) : b.Global (s • t) :=
  fun V ↦ hs.smul (h V) (h' V)
public instance : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩
@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl
end
section
variable [∀ p, One (A p)] [∀ p, Mul (A p)]
lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one
lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U
variable [hm : a.HasMul]
lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'
lemma Global.mul {s t} (h : a.Global s) (h' : a.Global t) : a.Global (s * t) :=
  fun V ↦ hm.mul (h V) (h' V)
public instance : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩
public instance : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩
@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl
@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl
end
section
variable [∀ p, CommRing (A p)]
lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h
public instance [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩
lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n
lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n
@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl
variable [a.Additive] [a.HasMul]
public instance : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
public instance : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩
public instance : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl
@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl
variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]
public instance : Module (d.Hom a) (d.Hom b) where
  one_smul f := Sheets.Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)
end
end Sheets
variable {R : RingSh S}
public instance (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul
public instance (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul
public abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
public abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
public abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections
public abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
public abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
public abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections
variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory
namespace RingSh
variable (R)
public def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x
public def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)
variable {R} {T : RingSh S}
public def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_one (f _))
  map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero (f _))
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (f _) _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_mul (f _) _ _)
public def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _
public def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _
end RingSh
namespace ModSh
variable (M : ModSh R)
public def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x
public def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)
variable {M} {N : ModSh R}
public def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (f _) _ _)
  map_smul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_smul (f _) _ _)
public def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _
public def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _
end ModSh
namespace RingSh
variable (M : RingSh S)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : RingSh S}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end RingSh
namespace ModSh
variable (M : ModSh R)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : ModSh R}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end ModSh
public instance (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _
public instance (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _
public def RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul
public def ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'
namespace RingSh.Equiv
variable {M : RingSh S} {N : RingSh S} {P : RingSh S}
public def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl
public def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl
public def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
public def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
public noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := RingEquiv.ofBijective (f p) (h p)
  good := f.good
public def overS (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
public abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃+* N.Sec U :=
  f.overS _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.overS d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.overS d).symm s p x = (f p).symm (s p x) := rfl
end RingSh.Equiv
namespace ModSh.Equiv
variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
public def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl
public def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl
public def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
public def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
public noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good
public def overS (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
public abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃ₗ[R.Sec U] N.Sec U :=
  f.overS _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.overS d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.overS d).symm s p x = (f p).symm (s p x) := rfl
end ModSh.Equiv
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Map ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X : Site} {Y : Site} {Z : Site}
namespace Geom
variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}
theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul
theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul
public def pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'
public def pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'
end Geom
variable {f : Geom X Y} {g : Geom Y Z}

public structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)
variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

public structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)
namespace RingSh.Map
public instance : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩
variable (φ : Map f S R)
public abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good
public abbrev ofHom (h : (f.pullRing S).Hom R) : Map f S R where
  stalk := h
  good := h.good
public def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)
lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl
public def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p
lemma stalk'_rfl (p : X.pt) : φ.stalk' p _ rfl = φ p := rfl
lemma rawMap_apply' (s : S.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    φ.rawMap s p = φ.stalk' p q h (s q) := by
  subst q; rfl
lemma ext {φ ψ : Map f S R} (h : ∀ p v, φ.stalk p v = ψ.stalk p v) : φ = ψ := by cases φ; cases ψ; congr 1; funext p; exact RingHom.ext (h p)
lemma ext_raw {φ ψ : Map f S R} (h : ∀ s, φ.rawMap s = ψ.rawMap s) : φ = ψ := by
  classical
  apply ext; intro p v
  let s := Function.update (0 : S.Raw) (f p) v
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
public def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good
lemma comp_stalk (ψ : Map g T S) (p : X.pt) :
    φ.comp ψ p = (φ p).comp (ψ (f p)) := rfl
@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl
public def castBase {f' : Geom X Y} (e : f = f') : Map f' S R := e ▸ φ
@[simp] lemma castBase_rawMap {f' : Geom X Y} (e : f = f') :
    (φ.castBase e).rawMap = φ.rawMap := by
  subst f'; rfl
public def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
public def toId {T : RingSh X} (h : Map (Geom.id X) T R) : T.Hom R where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
public def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)
@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl
public def pull (f : Geom X Y) (S : RingSh Y) : Map f S (f.pullRing S) :=
  ofHom (Hom.id _)
end RingSh.Map
variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}
namespace ModSh.Map
public instance : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩
variable (u : Map φ N M)
public def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _
lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl
public def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) :
    N q →ₛₗ[φ.stalk' p q h] M p := by
  subst q; exact u p
lemma stalk'_rfl (p : X.pt) : u.stalk' p _ rfl = u p := rfl
lemma rawMap_apply' (s : N.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    u.rawMap s p = u.stalk' p q h (s q) := by
  subst q; rfl
lemma ext {u v : Map φ N M} (h : ∀ p w, u.stalk p w = v.stalk p w) : u = v := by cases u; cases v; congr 1; funext p; exact LinearMap.ext (h p)
lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  apply ext; intro p w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
public def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good
lemma comp_stalk_apply (v : Map ψ P N) (p : X.pt) (s : P (g (f p))) :
    u.comp v p s = u p (v (f p) s) := rfl
@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl
public def castBase {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) : Map φ' N M := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact u
@[simp] lemma castBase_rawMap_apply {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) (s : N.Raw) :
    (u.castBase φ' e h).rawMap s = u.rawMap s := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl
public def compAs (v : Map ψ P N) {g' : Geom X Z} (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) :
    Map χ P M :=
  (u.comp v).castBase χ e h
@[simp] lemma compAs_rawMap_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) (s : P.Raw) :
    (u.compAs v χ e h).rawMap s = u.rawMap (v.rawMap s) :=
  (u.comp v).castBase_rawMap_apply χ e h s
lemma stalk'_eq_of_rawMap {f' : Geom X Y} {φ' : RingSh.Map f' S R}
    (u' : Map φ' N M) (h : ∀ s, u.rawMap s = u'.rawMap s)
    (p : X.pt) (q : Y.pt) (e : f p = q) (e' : f' p = q) (s : N q) :
    u.stalk' p q e s = u'.stalk' p q e' s := by
  classical
  let t := Function.update (0 : N.Raw) q s
  have H := congrFun (h t) p
  rw [u.rawMap_apply' _ _ _ e, u'.rawMap_apply' _ _ _ e'] at H
  simpa only [t, Function.update_self] using H
lemma comp_stalk'_apply (v : Map ψ P N) (p : X.pt) (q : Y.pt) (r : Z.pt)
    (e : f p = q) (e' : g q = r) (s : P r) :
    (u.comp v).stalk' p r ((congrArg g e).trans e') s =
      u.stalk' p q e (v.stalk' q r e' s) := by
  subst q r; rfl
lemma compAs_stalk'_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s))
    (p : X.pt) (q : Y.pt) (r : Z.pt) (e₁ : f p = q) (e₂ : g q = r) (s : P r) :
    (u.compAs v χ e h).stalk' p r (by rw [← e, Geom.comp_pt, e₁, e₂]) s =
      u.stalk' p q e₁ (v.stalk' q r e₂ s) := by
  rw [← u.comp_stalk'_apply]
  exact stalk'_eq_of_rawMap _ _ (u.compAs_rawMap_apply v χ e h) _ _ _ _ _
public def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)
public def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good
@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl
public def pull (f : Geom X Y) (N : ModSh S) :
    Map (RingSh.Map.pull f S) N (f.pullMod N) where
  stalk p := (LinearMap.id : N (f p) →ₗ[S (f p)] N (f p))
  good := Sheets.Map.id _
variable {M' : ModSh R}
public def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
public def toId (h : Map (RingSh.Map.id R) M M') : M.Hom M' where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
public def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)
@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl
end ModSh.Map
section Sections
variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}
namespace RingSh.Map
variable (φ)
public def overS (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (φ _) _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_mul (φ _) _ _)
  map_one' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_one (φ _))
  map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero (φ _))
public def sections : S.Sections →+* R.Sections :=
  φ.overS {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.overS h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl
end RingSh.Map
namespace ModSh.Map
variable (u : Map φ N M)
public def overS (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.overS h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (u _) _ _)
  map_smul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => LinearMap.map_smulₛₗ (u _) _ _)
public def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.overS (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.overS h s p x = u p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl
end ModSh.Map
variable {U : X.Obj} {V : Y.Obj}
public abbrev RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.overS V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.overS {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
public abbrev ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.overS V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.overS {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.overS V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.overS V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl
end Sections
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.EtO ===
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
open OverPoint
variable {X Y Z : Scheme.{0}}
namespace EtSite
variable {U V W : X.EtChart} {ι : Type*}
lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), (a ≫ f i) = (b ≫ f j) →
      (a.left ≫ g i) = (b.left ≫ g j)) :
    ∃ l : U.left ⟶ Y, ∀ i, ((f i).left ≫ l) = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : (p ≫ (f i).left) = (q ≫ (f j).left) := pullback.condition
  have e : (p ≫ g i) = (q ≫ g j) := hg i j (.of ((p ≫ (V i).hom))) ⟨p, rfl⟩
    ⟨q, show (q ≫ (V j).hom) = (p ≫ (V i).hom) by
      simpa [(f i).w, (f j).w] using congrArg (fun x => CategoryStruct.comp x U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (fun x => CategoryStruct.comp (pullback.lift a b h) x) e
lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), (t.span ≫ a) = (t.span ≫ b)) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]
lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = (v.span ≫ g)) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = (t.span ≫ g) := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = (i.2.span ≫ l)
  rw [← hu i, hg, span_res, Category.assoc, hl]
lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : (g ≫ V.hom) = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]
public def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl
variable {D : Y.EtChart} {f : X ⟶ Y}
lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).overS D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨(i.left ≫ D.fst f), ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]
lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).overS D).Global s ↔ ∃ g : X ⟶ D.left, (g ≫ D.hom) = f ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩
lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, (g ≫ V.hom) = 𝟙 X ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨(U.hom ≫ g), by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace EtSite
public abbrev spMap (σ : R →+* S) := map (Sp.map σ)
variable {σ : R →+* S} [Algebra R A]
public def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm
@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl
noncomputable local instance _linst_fe69_sp_etale_1 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem triangle (s : Sol σ A) :
    (Sp.map s.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)
theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : (g ≫ Sp.map (algebraMap R A)) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩
theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = (x.hom ≫ Sp.map s.toRingHom) := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]
variable [Algebra.Etale R A]
theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he
theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..
theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩
variable [Algebra R B]
public def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y
theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))
theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩
omit [Algebra.Etale R A] in
public def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩
theorem global_evalSelf : (sol R R).Global evalSelf := by
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩
theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf
end EtSite
namespace EtSite
variable [Algebra R A]
public def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)
@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl
theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this
variable [Algebra R S]
public def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)
@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl
theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))
end EtSite
namespace Geom
variable {S T : Site}
public def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _
theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath
end Geom
public abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y
namespace Site.FPath
open EtSite
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
public def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol
theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol
@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol
@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol
@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol
theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)
theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf
theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s
variable [ConnectedSpace (PrimeSpectrum S)]
theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s
theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s
end Site.FPath
namespace EtSite
open Site
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}
theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _
theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y
theorem realize {I : Type*} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩
theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)
theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]
  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩
theorem mem_closure (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]
theorem dense (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]
variable [ConnectedSpace (PrimeSpectrum S)]
theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩
variable [Algebra R S]
theorem send_surjective (R : Type) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [IsIntegrallyClosedIn R S] (y : (Sp S).GeomPt) :
    Function.Surjective ((spMap (algebraMap R S)).sendLoop y) := by
  intro k
  let H := (spMap (algebraMap R S)).sendLoop y
  change k ∈ Set.range H
  apply (isCompact_range ((spMap (algebraMap R S)).continuous_sendLoop y)).isClosed.closure_subset
  refine dense ((spMap (algebraMap R S)).sendLoop y).range ?_ k
  intro A _ _ _ _ s h
  obtain ⟨t, rfl⟩ := pull_fixed (σ := algebraMap R S) y s fun g => h _ ⟨g, rfl⟩
  let := t.toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r => (t.commutes r).symm
  refine ⟨IsIntegralClosure.lift R R S, Sol.ext fun a => ?_⟩
  change (y.push (Sp.map (algebraMap R S))).rv (IsIntegralClosure.lift R R S a) = y.rv (t a)
  rw [rv_push, RingHom.comp_apply, IsIntegralClosure.algebraMap_lift]
  rfl
private theorem factor {G H I : Type*} [Group G] [Group H] [Group I]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hc : Continuous f) (hs : Function.Surjective f)
    (g : G →* I) (hg : IsLocallyConstant g) (hk : f.ker ≤ g.ker) :
    ∃ h : H →* I, IsLocallyConstant h ∧ ∀ x, h (f x) = g x := by
  let h := f.liftOfSurjective hs ⟨g, hk⟩
  have hf : h.comp f = g := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨h, fun s => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.mp ?_,
    DFunLike.congr_fun hf⟩
  change IsOpen ((h.comp f) ⁻¹' s)
  rw [hf]
  exact hg s
theorem descend [IsIntegrallyClosedIn R S] (y : (EtSite (Sp S)).pt)
    (C : Type) [CommRing C] [Algebra S C] [Algebra.Etale S C] [Module.Finite S C]
    (h : ∀ g : EtPath y y,
      (spMap (algebraMap R S)).sendPath g = 1 → g.trSol (A := C) = .refl _) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B),
      Nonempty (S ⊗[R] B ≃ₐ[S] C) := by
  have l : (sol S C).Lisse := lisse_sol
  have := l.finite y
  obtain ⟨act, hc, ha⟩ := factor _ (Geom.continuous_sendLoop ..)
    (send_surjective R y) _ (FPath.locallyConstant_action l y) (fun g hg => h g hg)
  obtain ⟨B, _, _, _, _, e, he⟩ := realize act hc
  let e' := e.trans (tensor R B y).symm
  have eq (g : EtPath y y) (s) : g.trSol (e' s) = e' (g.trSol s) := by
    apply (tensor R B y).injective
    rw [← g.trSol_tensor]
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply, he]
    rw [show (spMap _).sendPath g = (spMap _).sendLoop y g from rfl, ha]
    rfl
  obtain ⟨m, _⟩ := full_iso e' eq
  exact ⟨B, _, _, inferInstance, inferInstance, ⟨m⟩⟩
end EtSite
namespace EtSite
open scoped Classical
open Site
variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s
  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]
end EtSite
public structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R} : Eq.{1} x.n y.n → Eq.{1} x.t y.t → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext_iff {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R} : Eq.{1} x y ↔ Eq.{1} x.n y.n ∧ Eq.{1} x.t y.t := by cases x; cases y; simp
namespace EtRoot
open Polynomial EtSite
theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm
variable (P : EtRoot R)
public def poly : R[X] := X ^ P.n - C P.t
theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne
theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit
public abbrev Alg := AdjoinRoot P.poly
public instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable
public instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis
public def root : P.Alg := AdjoinRoot.root P.poly
theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h
public def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩
@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..
public def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)
public abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}
public def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩
variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}
public def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))
@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]
theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))
public def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root
theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩
variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}
theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl
theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)
theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩
theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])
theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])
theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp
variable (P) {x' y' : (EtSite (Sp S)).pt}
theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩
theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩
end EtRoot
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Cover ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
variable {k : Type} [Field k]
variable (k) in
theorem exists_root_cover [CharZero k] (n : ℕ) [NeZero n] :
    ∃ (A : Cover (line k)) (r : A), r ^ n = A.t ∧
      ∃ q : Sol (RingHom.id k) A, q r = 1 := by
  have hn : IsUnit (n : R k) := by
    rw [← map_natCast (algebraMap k (R k))]
    exact (NeZero.ne (n : k)).isUnit.map _
  let p : EtRoot (R k) := ⟨n, NeZero.ne _, t k, isUnit_t k, hn⟩
  let A := Cover.ofRing (line k) p.Alg
  refine ⟨A, p.root, p.root_pow, ?_⟩
  have hu : (1 : k) ^ p.n = (base k).toRingHom p.t := by simp [p]
  let q := p.lift (base k).toRingHom 1 hu
  refine ⟨⟨q.toRingHom, ?_⟩, p.lift_root _ _ hu⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k) A]
  exact (q.commutes _).trans ((base k).commutes a)
open Complex
theorem root_transport [CurveTopo] {ι : k →+* ℂ} {x y : Sol ι (R k)}
    (γ : Path x y) (n : ℕ) [NeZero n] (f : unitInterval → ℂ)
    (hc : Continuous f) (hf : ∀ s, f s ^ n = γ s (t k)) :
    f 1 = f 0 * exp (regularWord (.mk γ) [ω k] / n) := by
  have h (s) : f s ≠ 0 := by
    intro e
    exact val_ne_zero _ ((hf s).symm.trans (by rw [e, zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_, hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (s) : exp (g s) = f s := congrArg Subtype.val (congrFun hg s)
  have L := single_pole_log _ () (γ.map (poleEquiv (puncture k) ι).continuous)
    (fun s => n * g s) (by fun_prop) (by
      intro s
      rw [exp_sub, exp_nat_mul, exp_nat_mul, e, e, hf, hf]
      simp [poleEquiv_apply])
  have w : regularWord (.mk γ) [ω k] = n * g 1 - n * g 0 := by
    rw [regularWord_ω]
    exact L
  rw [w, ← mul_sub, mul_div_cancel_left₀ _ (NeZero.ne _), exp_sub, e, e,
    mul_div_cancel₀ _ (h _)]
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ModCyc ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
open scoped Real
public def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }
public def tateRoot (n : ℕ) : qbar := tateChar n 1
@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl
theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dif_neg (NeZero.ne n)]
  rfl
theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]
theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1
theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)
theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]
theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1
theorem tateChar_intCast (n : ℕ) (a : ℤ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_zsmul_eq_zpow a 1
@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)
@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _
@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp
@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _
theorem exists_tateChar {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    ∃ a : ZMod n, tateChar n a = z := by
  obtain ⟨i, _, rfl⟩ := (isPrimitiveRoot_tateRoot n).eq_pow_of_pow_eq_one hz
  exact ⟨_, tateChar_natCast n i⟩
theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)
theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]
public def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)
theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dif_neg (NeZero.ne n)]
  rfl
theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property
theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)
theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]
theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
variable (F L : Type*) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
theorem pow_factorial_fixed [CharZero L] (σ : Gal(L/ℚ)) (x : F) :
    (σ ^ (Module.finrank ℚ F).factorial) (algebraMap F L x) = algebraMap F L x := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let ρ : Gal(L/ℚ) →* Equiv.Perm (F →ₐ[ℚ] L) :=
    { toFun := AlgEquiv.arrowCongr 1
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  have h : ρ (σ ^ (Module.finrank ℚ F).factorial) = 1 := by
    rw [map_pow, ← AlgHom.card ℚ F L, ← Fintype.card_perm]
    apply pow_card_eq_one
  exact congrArg (fun f => f (IsScalarTower.toAlgHom ℚ F L) x) h
theorem cyclotomic {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) :
    ∃ σ : Gal(L/F), ∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ (Module.finrank ℚ F).factorial) := by
  have : CharZero L := Algebra.charZero_of_charZero F L
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ L := IsAlgClosure.ofAlgebraic ℚ F L
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have h : IsConjRoot ℚ (ζ ^ c) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
      Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime c hc) hn]
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  refine ⟨{ (σ ^ (Module.finrank ℚ F).factorial).toRingEquiv with
    commutes' := pow_factorial_fixed F L σ }, fun z hz => ?_⟩
  change (σ ^ (Module.finrank ℚ F).factorial) z = _
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  suffices ∀ d : ℕ, (σ ^ d) ζ = ζ ^ (c ^ d) from by
    rw [map_pow, this, pow_right_comm]
  intro d
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]
private lemma central_factor (d : ℕ) (hd : 0 < d) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∃ c r : ℕ, c.Coprime n ∧ c ^ d * r ≡ r + B [MOD n] := by
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2 ^ d from
    Nat.le_self_pow hd.ne' _)
  obtain ⟨C, hC⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 3 ^ d from
    Nat.le_self_pow hd.ne' _)
  refine ⟨(1+A)*(2+C), by positivity, fun n hn => ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have co := hm.coprime_two_left.pow_left k
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder co 3 2
  obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder co (1+A) (2+C)
  refine ⟨c, r, ?_, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, ?_⟩⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hc.gcd_eq]
      exact Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
    · rw [Nat.Coprime, hc'.gcd_eq]
      exact hm.coprime_two_left
  · apply ((hc.pow d).mul hr).trans
    convert hr.symm.add_right ((1+A)*(2+C)) using 1
    rw [hC]; ring
  · apply ((hc'.pow d).mul hr').trans
    convert hr'.symm.add_right ((1+A)*(2+C)) using 1
    rw [hA]; ring
private lemma descend_power :
    ∃ B > 0, ∀ (n : ℕ), 0 < n → ∀ (y : L) (a : F), y ≠ 0 → y ^ n = algebraMap F L a →
      (∀ σ τ : Gal(L/F), τ (σ y) = σ (τ y)) → ∃ x : F, x ^ n = a ^ B := by
  let d := (Module.finrank ℚ F).factorial
  obtain ⟨B, hB, h⟩ := central_factor d (Nat.factorial_pos _)
  refine ⟨B, hB, fun n hn y a hy ya hcomm => ?_⟩
  obtain ⟨c, r, hc, hcr⟩ := h n hn
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  have hy' : ∀ τ : Gal(L/F), (τ y) ^ n = y ^ n := fun τ => by
    rw [← map_pow, ya, τ.commutes]
  have fixed : y ^ (r+B) / (σ y) ^ r ∈ Set.range (algebraMap F L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hz : (τ y / y) ^ n = 1 := by
      rw [div_pow, hy', div_self (pow_ne_zero _ hy)]
    have ratio : (τ y / y) ^ (r+B) = (σ (τ y) / σ y) ^ r := by
      rw [← map_div₀, hσ _ hz, ← pow_mul, pow_eq_pow_mod _ hz,
        pow_eq_pow_mod (_ * r) hz, show c ^ d * r % n = (r+B) % n from hcr]
    rw [map_div₀, map_pow, map_pow, hcomm]
    rw [div_pow, div_pow] at ratio
    rw [div_eq_div_iff (by simp [hy]) (by simp [hy])] at ratio ⊢
    exact ratio.trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := fixed
  refine ⟨x, (algebraMap F L).injective ?_⟩
  rw [map_pow, hx, div_pow, map_pow, ← ya, pow_right_comm y, pow_right_comm (σ y), hy',
    pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
open Height
variable {F} {ι : Type*} [Fintype ι]
private lemma denominator (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) (B : ℕ) (hB : 0 < B) :
    ∃ D > 0, ∀ (x : F) (n : ℕ), 0 < n → ∀ e : ι → ℕ, (∀ i, e i < n) →
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * D := by
  have one_x (x : F) : ∃ d > 0, ∀ n : ℕ, 0 < n → ∀ e : ι → ℕ,
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * d := by
    by_cases h : ∃ d > 0, ∃ e : ι → ℕ, x ^ d = (∏ i, a i ^ e i) ^ B
    · obtain ⟨d, hd, f, hf⟩ := h
      refine ⟨d, hd, fun n _ e he i => ⟨f i, ?_⟩⟩
      have hz : (fun j => (↑(e j * B * d) : ℤ) - ↑(f j * B * n)) = 0 := by
        apply hi
        simp only [zpow_sub₀ (ha _), zpow_natCast, pow_mul, Finset.prod_div_distrib,
          Finset.prod_pow]
        have hne : (∏ j, a j ^ f j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
        rw [← he, pow_right_comm x, hf, div_self (pow_ne_zero _ (pow_ne_zero _ hne))]
      have hz' := Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun hz i))
      rw [mul_right_comm (e i), mul_right_comm (f i)] at hz'
      rw [mul_right_cancel₀ hB.ne' hz', mul_comm]
    · exact ⟨1, Nat.zero_lt_one, fun n hn e he => (h ⟨n, hn, e, he⟩).elim⟩
  choose d hd hd' using one_x
  let C : ℝ := B * ∑ i, logHeight₁ (a i)
  have fin := NumberField.finite_setOfPred_logHeight₁_le F C
  refine ⟨∏ x ∈ fin.toFinset, d x, Finset.prod_pos fun x _ => hd x,
    fun x n hn e he eq i => ?_⟩
  refine (hd' x n hn e eq i).trans
    (mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (a := x) ?_))
  rw [fin.mem_toFinset]
  change logHeight₁ x ≤ B * ∑ i, logHeight₁ (a i)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← logHeight₁_pow, eq, logHeight₁_pow, mul_left_comm (n:ℝ), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (logHeight₁_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [logHeight₁_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (he j).le) (zero_le_logHeight₁ _)
private lemma root_character [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
    (φ : (ι → rootsOfUnity n L) →* L) :
    ∃ e : ι → ℕ, (∀ i, e i < n) ∧ ∀ y, φ y = ∏ i, ((y i).val : L) ^ e i := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  let z := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have zn : z ^ n = 1 :=
    rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z n).trans hζ.pow_eq_one)
  have hn (i : ι) : φ (Pi.mulSingle i z) ^ n = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, zn, Pi.mulSingle_one, map_one]
  choose e he he' using fun i => hζ.eq_pow_of_pow_eq_one (hn i)
  refine ⟨e, he, fun y => ?_⟩
  calc
    _ = φ (∏ i : ι, Pi.mulSingle i (y i)) := by
      congr 1
      funext i
      rw [Finset.prod_apply, Finset.prod_pi_mulSingle, if_pos (Finset.mem_univ _)]
    _ = _ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (y i).2)
      have h : z ^ k = y i :=
        rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z k).trans hk)
      rw [← h, Pi.mulSingle_pow, map_pow, ← he', rootsOfUnity.coe_pow, pow_right_comm]
      rfl
private def rootFix (F L : Type*) [Field F] [Field L] [Algebra F L] : Subgroup Gal(L/F) where
  carrier := {σ | ∀ n : ℕ, 0 < n → ∀ z : L, z ^ n = 1 → σ z = z}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' {σ τ} h k n hn z hz := by rw [AlgEquiv.mul_apply, k n hn z hz, h n hn z hz]
  inv_mem' {σ} h n hn z hz := σ.symm_apply_eq.mpr (h n hn z hz).symm
omit [NumberField F] [IsAlgClosure F L] in
private lemma rootFix_commute (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
    (σ τ : Gal(L/F)) : τ (σ y) = σ (τ y) := by
  have hm : (σ * τ).symm * (τ * σ) ∈ rootFix F L := by
    intro n hn z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, σ z = z ^ a :=
      map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq z hz)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, τ z = z ^ b :=
      map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq z hz)
    rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]
  exact (σ * τ).symm_apply_eq.mp (h ⟨_, hm⟩)
omit [NumberField F] [IsAlgClosure F L] [Fintype ι] in
private lemma kummer_hom (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
    (hb' : ∀ i, b i ^ n = algebraMap F L (a i)) :
    ∃ κ : rootFix F L →* (ι → rootsOfUnity n L),
      ∀ σ i, ((κ σ i).val : L) = σ.val (b i) / b i := by
  have h (σ : rootFix F L) (i : ι) : (σ.val (b i) / b i) ^ n = 1 := by
    have hfix : (σ.val (b i)) ^ n = b i ^ n := by rw [← map_pow, hb', σ.val.commutes]
    rw [div_pow, hfix, div_self (pow_ne_zero _ (hb _))]
  refine ⟨{ toFun := fun σ i => rootsOfUnity.mkOfPowEq _ (h σ i)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · exact funext fun i => rootsOfUnity.coe_injective (div_self (hb i))
  · intro σ τ
    funext i
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val (b i)) / b i = (σ.val (b i) / b i) * (τ.val (b i) / b i)
    rw [mul_comm, ← σ.property n (NeZero.pos n) _ (h τ i), map_div₀,
      div_mul_div_cancel₀ (by simp [hb])]
theorem kummer (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : L, z ^ m = 1 → σ z = z) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := Algebra.charZero_of_charZero F L
  obtain ⟨B, hB, hdesc⟩ := descend_power F L
  obtain ⟨D, hD, hden⟩ := denominator a ha hi B hB
  refine ⟨D, hD, fun n hn b hb y hy => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom L a b hb0 hb
  let v : ι → rootsOfUnity n L := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff L _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character L ((Units.coeHom L).comp φ)
  change ∀ z, (φ z : L) = ∏ i, ((z i).val : L) ^ e i at he'
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = algebraMap F L (∏ i, a i ^ e i) := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb, map_pow]
  have fixed (σ : rootFix F L) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx⟩ := hdesc n hn u _ hu hun (rootFix_commute L u fixed)
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ := hden x n hn e he hx i
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]
omit [NumberField F] [IsAlgClosure F L] in
private lemma pow_fix_roots (a : ι → F) {d : ℕ} (hd : 0 < d) :
    ∃ m > 0, ∀ (σ : Gal(L/F)) (i : ι) (x : L),
      x ^ d = algebraMap F L (a i) → (σ ^ m) x = x := by
  classical
  let s : Set L := {x | ∃ i, x ^ d = algebraMap F L (a i)}
  have fs : s.Finite := by
    simp only [s, Set.ofPred_exists]
    refine Set.finite_iUnion fun i => ?_
    apply (Polynomial.nthRoots d (algebraMap F L (a i))).toFinset.finite_toSet.subset
    intro x hx
    simpa [Polynomial.mem_nthRoots hd] using hx
  have : Finite s := fs
  have inv (σ : Gal(L/F)) (x : L) : x ∈ s ↔ σ.toEquiv x ∈ s := by
    refine exists_congr fun i => ?_
    change _ ↔ σ x ^ d = _
    rw [← map_pow]
    exact σ.injective.eq_iff.symm.trans (by rw [σ.commutes])
  let ρ : Gal(L/F) →* Equiv.Perm s :=
    { toFun := fun σ => σ.toEquiv.subtypeEquiv (inv σ)
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  let m := Nat.card (Equiv.Perm s)
  refine ⟨m, Nat.card_pos, fun σ i x h => ?_⟩
  have e : ρ (σ ^ m) = 1 := (map_pow _ _ _).trans pow_card_eq_one'
  exact congrArg (fun p : Equiv.Perm s => (p ⟨x, i, h⟩).val) e
theorem joint (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∃ E > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) → ∀ c : ℕ, c.Coprime n →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ E)) := by
  obtain ⟨D, hD, h⟩ := kummer L a ha hi
  obtain ⟨m, hm, hm'⟩ := pow_fix_roots L a hD
  let d := (Module.finrank ℚ F).factorial
  refine ⟨D, hD, d*m, Nat.mul_pos (Nat.factorial_pos _) hm,
    fun n hn b hb y hy c hc => ?_⟩
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  let τ := σ ^ m
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (b i) hD
  have bx (i : ι) : b i ≠ 0 := by
    intro he
    simpa [he, zero_pow hn.ne', ha] using (hb i).symm
  have hy' (i : ι) : (x i / τ (x i) * y i) ^ n = 1 := by
    have hxn : (x i ^ n) ^ D = algebraMap F L (a i) := by rw [pow_right_comm, hx, hb]
    have h0 : x i ^ n ≠ 0 := by
      intro he
      simpa [he, zero_pow hD.ne', ha] using hxn.symm
    rw [mul_pow, hy, mul_one, div_pow, ← map_pow, show τ (x i ^ n) = _ from hm' σ i _ hxn,
      div_self h0]
  obtain ⟨ρ, hρ, hρ'⟩ := h n hn (fun i => τ (b i))
    (fun i => by rw [← map_pow, hb, τ.commutes]) _ hy'
  refine ⟨ρ * τ, fun i => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.mul_apply, hρ, mul_pow, div_pow, ← map_pow, hx, ← mul_assoc,
      mul_div_cancel₀ _ (by simp [bx])]
  · rw [AlgEquiv.mul_apply, hρ' n hn _ (by rw [← map_pow, hz, map_one]), pow_mul]
    suffices ∀ t : ℕ, (σ ^ t) z = z ^ ((c ^ d) ^ t) from this _
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ z hz, map_pow, ih, ← pow_mul, pow_succ]
end OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.LogData ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i
namespace LogData
@[simp] theorem _simp_3355_exp_ell_1.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (self : OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.{_su0} K I) (i : I), Eq.{1} (Complex.exp (OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.ell.{_su0} self i)) ↑(OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha.{_su0} self i) := @_root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.exp_ell.{_su0}
variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)
theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property
@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)
@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)
public def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩
theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl
@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)
@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]
theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp
theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩
public def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose
@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dif_pos rfl
theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dif_neg h]
  exact (L.exists_kum n σ i).choose_spec
theorem kum_eq_iff {n : ℕ} [NeZero n] (σ : GK K) (i : I) (a : ZMod n) :
    L.kum n σ i = a ↔ (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  rw [gal_root, mul_right_inj' (L.root_ne_zero n i), (injective_tateChar n).eq_iff]
@[simp] theorem kum_one (n : ℕ) : L.kum n 1 = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  exact funext fun i => (L.kum_eq_iff 1 i _).mpr (by simp)
theorem kum_mul (n : ℕ) (σ τ : GK K) :
    L.kum n (σ * τ) = L.kum n σ + (modCyc n σ).val • L.kum n τ := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff, Subgroup.coe_mul, AlgEquiv.mul_apply, gal_root, map_mul, gal_root,
      gal_tateChar, mul_assoc, Pi.add_apply, AddChar.map_add_eq_mul]
  rfl
theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]
theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))
public def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp
variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl
variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl
variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])
variable (I) in
@[simp] theorem zero_kum (n : ℕ) (σ : GK K) : (zero K I).kum n σ = 0 := by
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff]
  simp
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  have : IsAlgClosure (qPart K) qbar := ⟨inferInstance, inferInstance⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl
end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end


namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H4_R1

open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Exponential

def H1 : Prop :=
  CurveTopo → Perfect → FreeLine → ProGalois → (∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    (L : OAI.NumberTheory.Transcendence.PadicLogarithms.LogData K ι) (i : ι),
    (L.alpha i = 1 → L.ell i = 0) →
    ∃ F : OAI.NumberTheory.Transcendence.Curves.PathFrame K (OAI.NumberTheory.Transcendence.Curves.GM.R K) Unit,
      F.x = OAI.NumberTheory.Transcendence.Curves.GM.base K ∧
      F.yc (OAI.NumberTheory.Transcendence.Curves.GM.t K) = L.alpha i ∧
      F.ω = OAI.NumberTheory.Transcendence.Curves.GM.forms K ∧
      (F.vertex 1).P = (OAI.NumberTheory.Transcendence.Curves.GM.matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : OAI.NumberTheory.Transcendence.GK K),
        (Matrix.GeneralLinearGroup.map (OAI.NumberTheory.Transcendence.ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv
            !![(OAI.NumberTheory.Transcendence.modCyc n σ).val, L.kum n σ i; 0, 1])

def H2 : Prop :=
  (∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    (L : OAI.NumberTheory.Transcendence.PadicLogarithms.LogData K ι) (i : ι),
    (L.alpha i = 1 → L.ell i = 0) →
    ∃ F : OAI.NumberTheory.Transcendence.Curves.PathFrame K (OAI.NumberTheory.Transcendence.Curves.GM.R K) Unit,
      F.x = OAI.NumberTheory.Transcendence.Curves.GM.base K ∧
      F.yc (OAI.NumberTheory.Transcendence.Curves.GM.t K) = L.alpha i ∧
      F.ω = OAI.NumberTheory.Transcendence.Curves.GM.forms K ∧
      (F.vertex 1).P = (OAI.NumberTheory.Transcendence.Curves.GM.matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : OAI.NumberTheory.Transcendence.GK K),
        (Matrix.GeneralLinearGroup.map (OAI.NumberTheory.Transcendence.ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv
            !![(OAI.NumberTheory.Transcendence.modCyc n σ).val, L.kum n σ i; 0, 1]) →
  CurveTopo → Perfect → FreeLine → ProGalois → PathCharacterObstruction → Kummer.Obstruction

theorem main : H1 → H2 → OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1.H4 :=
  fun h1 h2 hCT hP hFL hPG hPCO => h2 (h1 hCT hP hFL hPG) hCT hP hFL hPG hPCO

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H4_R1
