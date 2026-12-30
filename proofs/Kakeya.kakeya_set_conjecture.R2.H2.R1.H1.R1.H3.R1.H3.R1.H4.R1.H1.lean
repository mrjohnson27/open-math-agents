import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
/- 下列兼容引理由 Mathlib d13f23b7 中的相应引理改写。Apache-2.0。 -/
section
open Function Module Set
open scoped Manifold ContDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
lemma HasCompactSupport.exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)


variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [CompleteSpace 𝕜]
theorem contDiffWithinAt_clm_apply {f : D → E →L[𝕜] F} {s : Set D} {x : D} [FiniteDimensional 𝕜 E] :
    ContDiffWithinAt 𝕜 n f s x ↔ ∀ y, ContDiffWithinAt 𝕜 n (fun x ↦ f x y) s x := by
  refine ⟨fun h y => h.clm_apply contDiffWithinAt_const, fun h => ?_⟩
  let d := finrank 𝕜 E
  have hd : d = finrank 𝕜 (Fin d → 𝕜) := (finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.comp_contDiffWithinAt (contDiffWithinAt_pi.mpr fun i ↦ h _)

end
section
open Function Set
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ∞}
theorem exists_contDiff_support_eq_eq_one_iff {s t : Set E} (hs : IsOpen s) (ht : IsClosed t)
    (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, E)) (n := n) hs ht h
end
section
open Matrix
lemma Matrix.IsHermitian.star_dotProduct_mulVec_comm {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (x y : n → ℂ) :
    star (star x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
lemma Matrix.IsSymm.dotProduct_mulVec_comm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {x y : n → ℝ} :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
end
@[simp] lemma smooth1 : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth2 : (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth3 : (3 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth4 : (4 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (4 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth5 : (5 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (5 : ℕ∞) ≤ ⊤ from le_top)
open scoped Quaternion
open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
@[simp] lemma smoothFinite (q : ℕ) : (q : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (show (q : ℕ∞) ≤ ⊤ from le_top)

section
noncomputable section
namespace KAB
open _root_.MeasureTheory Measure
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem q3M {u : E → ℝ} (hu : ContDiff ℝ 1 u) (d : E) :
    Continuous (fun x ↦ fderiv ℝ u x d) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
end KAB
end
end
section
namespace KAC
open Matrix
def q2k (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
theorem qh3 (p q : Quaternion ℝ) :
    q2k (p + q) = q2k p + q2k q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k] <;> ring
theorem qh4 : q2k 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem qoX : q2k 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem qoY (p q : Quaternion ℝ) :
    q2k (p * q) = q2k p * q2k q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q2k, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
def qoZ : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := q2k
  map_zero' := qh4
  map_one' := qoX
  map_add' := qh3
  map_mul' := qoY
theorem qwn (q : Quaternion ℝ) :
    q2k (star q) = (q2k q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem qMd : Function.Injective q2k := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hr := congrArg Complex.re h00
  have hi := congrArg Complex.im h00
  have hj := congrArg Complex.re h01
  have hk := congrArg Complex.im h01
  exact Quaternion.ext p q hr hi hj hk
def q8 {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  fun i j => q2k (A i.1 j.1) i.2 j.2
theorem q5Y {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    q8 (A + B) = q8 A + q8 B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qh3 (A i j) (B i j))
theorem qdQ {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    q8 Aᴴ = (q8 A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qwn (A j i))
theorem qwo {m n : Type*} :
    Function.Injective (q8 : Matrix m n (Quaternion ℝ) → _) := by
  intro A B h
  funext i j
  apply qMd
  ext a b
  exact congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ => M (i, a) (j, b)) h
theorem q7c {m n p : Type*} [Fintype n]
    (A : Matrix m n (Quaternion ℝ)) (B : Matrix n p (Quaternion ℝ)) :
    q8 (A * B) = q8 A * q8 B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change qoZ (∑ k, A i k * B k j) a b =
    ∑ k : n × Fin 2, q2k (A i k.1) a k.2 * q2k (B k.1 j) k.2 b
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl
theorem qdR {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (q8 A).IsHermitian := by
  rw [Matrix.IsHermitian, ← qdQ, hA]
def q6W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def q86 (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  q2k q * q6W
theorem qMe (q : Quaternion ℝ) :
    q86 (star q) = -(q86 q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q86, q2k, q6W, Matrix.mul_apply,
      Fin.sum_univ_two]
def q3W {n : Type*} (A : Matrix n n (Quaternion ℝ)) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  fun i j => q86 (A i.1 j.1) i.2 j.2
noncomputable def q3G (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))
noncomputable def qa (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (q3G n (q3W A)).re
theorem qp0 (c : ℝ) (q : Quaternion ℝ) :
    q86 (c • q) = (c : ℂ) • q86 q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q86, q2k, q6W, Matrix.mul_apply,
      Fin.sum_univ_two]
def qMg {I : Type*} [Fintype I] (M : Matrix I I ℂ) :
    MultilinearMap ℂ (fun _ : Fin 2 => I → ℂ) ℂ :=
  MultilinearMap.mk' (fun v => v 0 ⬝ᵥ (M *ᵥ v 1))
    (by
      intro v i x y
      fin_cases i <;>
        simp [Function.update, add_dotProduct, dotProduct_add, Matrix.mulVec_add])
    (by
      intro v i c x
      fin_cases i <;>
        simp [Function.update, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul])
def qwp (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n × Fin 2 => (Fin n × Fin 2) → ℂ) ℂ :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compMultilinearMap
    (fun _ => qMg M)).domDomCongr (Equiv.sigmaEquivProd (Fin n) (Fin 2)))
theorem qMh (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    qwp n M v = ∏ i : Fin n, v (i, 0) ⬝ᵥ (M *ᵥ v (i, 1)) := by
  rfl
noncomputable def qkv (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ • (qwp n M).alternatization
theorem qwq (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    qkv n M v =
      q3G n (of fun i j => v i ⬝ᵥ (M *ᵥ v j)) := by
  simp only [qkv, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    qMh, q3G, of_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
theorem qMi (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    qkv n M (Pi.basisFun ℂ (Fin n × Fin 2)) = q3G n M := by
  rw [qwq]
  congr 1
  ext i j
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
theorem qMj (n : ℕ)
    (M B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q3G n (B * M * Bᵀ) = B.det * q3G n M := by
  have hb : (of fun i j => B i ⬝ᵥ (M *ᵥ B j)) = B * M * Bᵀ := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ht := (qkv n M).eq_smul_basis_det
    (Pi.basisFun ℂ (Fin n × Fin 2))
  have he := congrArg (fun f : AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) =>
    f (fun i j => B i j)) ht
  rw [AlternatingMap.smul_apply, qMi, Pi.basisFun_det_apply,
    qwq, hb] at he
  change q3G n (B * M * Bᵀ) = q3G n M * B.det at he
  exact he.trans (mul_comm _ _)
def q87 (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  of fun i j => if i.1 = j.1 then q6W i.2 j.2 else 0
theorem qkw (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q8 A * q87 n = q3W A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, q8, q87,
    q3W, q86, mul_ite]
theorem qwr (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q87 n * (q8 A)ᵀ = q8 Aᴴ * q87 n := by
  rw [qkw]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, q87, of_apply,
    Matrix.transpose_apply, q8, q3W, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (q6W * (q2k (A j i))ᵀ) a b =
    q86 (star (A j i)) a b
  rw [qMe, q86, Matrix.transpose_mul]
  have hj : (q6W)ᵀ = -q6W := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q6W]
  rw [hj, Matrix.neg_mul, neg_neg]
theorem qMk (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q3W (B * A * Bᴴ) =
      q8 B * q3W A * (q8 B)ᵀ := by
  rw [← qkw, q7c, q7c]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← qwr]
  rw [← qkw n A]
  simp only [Matrix.mul_assoc]
theorem qMl (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q3G n (q3W (B * A * Bᴴ)) =
      (q8 B).det * q3G n (q3W A) := by
  rw [qMk, qMj]
theorem qMm (n : ℕ) : (q87 n).det = 1 := by
  have hk : q87 n =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) q6W := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [q87, Matrix.one_apply, ite_mul]
  rw [hk]
  change (Matrix.kroneckerMap (fun x y : ℂ => x * y)
    (1 : Matrix (Fin n) (Fin n) ℂ) q6W).det = 1
  have hd := Matrix.det_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) q6W
  have hj : q6W.det = 1 := by norm_num [q6W, Matrix.det_fin_two]
  simpa only [Matrix.det_one, hj, one_pow, mul_one] using hd
theorem qws (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q8 A).det.im = 0 := by
  have h := congrArg Matrix.det (qwr n A)
  rw [Matrix.det_mul, Matrix.det_mul, qdQ, Matrix.det_conjTranspose,
    Matrix.det_transpose, qMm, one_mul, mul_one] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith
theorem qdS (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qa n (B * A * Bᴴ) = (q8 B).det.re * qa n A := by
  unfold qa
  rw [qMl, Complex.mul_re, qws,
    zero_mul, sub_zero]
end KAC
end
section
namespace KAC
open Matrix
theorem qp3 {I : Type*} (A B : Matrix I I (Quaternion ℝ)) :
    q3W (A + B) = q3W A + q3W B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ((q2k (A i j + B i j)) * q6W) a b = _
  rw [qh3, Matrix.add_mul]
  rfl
theorem qp4 {I : Type*} (A : Matrix I I (Quaternion ℝ)) (s : ℝ) :
    q3W (s • A) = (s : ℂ) • q3W A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qp0 s (A i j))
end KAC
end
section
namespace KAC
open Matrix
noncomputable def q6i (n : ℕ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
        N (σ (i, 0)) (σ (i, 1))
theorem qMt (n : ℕ)
    (M : ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => q3G n (M s)) (q6i n (M t) N) t := by
  unfold q3G q6i
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => h (σ (i, 0)) (σ (i, 1))))
theorem qMu (n : ℕ)
    (M N P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q6i n M (N + P) =
      q6i n M N + q6i n M P := by
  simp [q6i, mul_add, Finset.sum_add_distrib]
theorem qMv (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q6i n M (c • N) = c * q6i n M N := by
  have hg (a : ℂ) (f g : Fin n → ℂ) :
      a * (∑ i, f i * (c * g i)) = c * (a * ∑ i, f i * g i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [q6i, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact hg _ _ _
def qMx (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := q86 q a b
  map_add' p q := by
    unfold q86
    rw [qh3, Matrix.add_mul]
    rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (qp0 s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
noncomputable def qkx (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (qMx a b).toContinuousLinearMap
noncomputable def qr (n : ℕ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (q6i n (q3W A) (q3W D)).re
theorem qbj (n : ℕ)
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    HasDerivAt (fun s => qa n (A s)) (qr n (A t) D) t := by
  have hsk : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => q3W (A s) i j) (q3W D i j) t := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact (qkx a b).hasFDerivAt.comp_hasDerivAt t (h i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (qMt n (fun s => q3W (A s)) (q3W D) t hsk)
theorem qdT (n : ℕ)
    (A D E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qr n A (D + E) = qr n A D + qr n A E := by
  simp only [qr, qp3, qMu, Complex.add_re]
theorem q99 (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qr n A (c • D) = c * qr n A D := by
  simp only [qr, qp4, qMv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
end KAC
end
section
namespace KAC
open Matrix
def q8w (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => τ) * Equiv.prodCongrRight ρ
theorem qMz (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) (i : Fin n) (a : Fin 2) :
    q8w n τ ρ (i, a) = (τ i, ρ i a) := by
  rfl
theorem qMA (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (q8w n τ ρ) = ∏ i, Equiv.Perm.sign (ρ i) := by
  rw [q8w, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]
theorem qMB (n : ℕ) : Function.Injective
    (fun p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)) =>
      q8w n p.1 p.2) := by
  intro ⟨τ, ρ⟩ ⟨τ', ρ'⟩ h
  have ht : τ = τ' := by
    apply Equiv.ext
    intro i
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, 0)).1) h
  have hr : ρ = ρ' := by
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, a)).2) h
  exact Prod.ext ht hr
def qh6 (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2)) : Prop :=
  ∀ i : Fin n, (σ (i, 0)).1 = (σ (i, 1)).1
theorem qMC (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : qh6 n (q8w n τ ρ) := by
  intro i
  rfl
theorem qMD (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2))
    (hσ : qh6 n σ) :
    ∃ (τ : Equiv.Perm (Fin n)) (ρ : Fin n → Equiv.Perm (Fin 2)),
      q8w n τ ρ = σ := by
  have hf (i : Fin n) (a : Fin 2) : (σ (i, a)).1 = (σ (i, 0)).1 := by
    fin_cases a
    · rfl
    · exact (hσ i).symm
  have hinj (i : Fin n) : Function.Injective (fun a : Fin 2 => (σ (i, a)).2) := by
    intro a b hab
    have he : σ (i, a) = σ (i, b) := Prod.ext ((hf i a).trans (hf i b).symm) hab
    exact congrArg Prod.snd (σ.injective he)
  let ρ : Fin n → Equiv.Perm (Fin 2) := fun i =>
    Equiv.ofBijective (fun a : Fin 2 => (σ (i, a)).2) ((Finite.injective_iff_bijective).mp (hinj i))
  have hτ : Function.Injective (fun i : Fin n => (σ (i, 0)).1) := by
    intro i j hij
    obtain ⟨b, hb⟩ := (ρ j).surjective ((σ (i, 0)).2)
    have he : σ (i, 0) = σ (j, b) := Prod.ext (hij.trans (hf j b).symm) hb.symm
    exact congrArg Prod.fst (σ.injective he)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n => (σ (i, 0)).1) ((Finite.injective_iff_bijective).mp hτ)
  refine ⟨τ, ρ, ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  apply Prod.ext
  · exact (hf i a).symm
  · rfl
theorem qME (ρ : Equiv.Perm (Fin 2)) :
    q6W (ρ 0) (ρ 1) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hu : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs, Fintype.card_perm]
  have hm : ρ ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [hu]
    exact Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;>
    simp [q6W, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
theorem qMF (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    ((Equiv.Perm.sign (q8w n τ ρ) : ℤ) : ℂ) *
      (∏ i : Fin n, q87 n
        (q8w n τ ρ (i, 0)) (q8w n τ ρ (i, 1))) = 1 := by
  simp only [qMz, q87, of_apply, ite_true,
    qME, qMA, Units.coe_prod, Int.cast_prod]
  rw [← Finset.prod_mul_distrib]
  have hunit (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  simp [hunit]
theorem qMG (n : ℕ) : q3G n (q87 n) = 1 := by
  classical
  let term (σ : Equiv.Perm (Fin n × Fin 2)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin n, q87 n (σ (i, 0)) (σ (i, 1))
  have hz (σ : Equiv.Perm (Fin n × Fin 2)) (hσ : ¬ qh6 n σ) : term σ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [q87, hi]
  have hsum : (∑ σ, term σ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)),
        term (q8w n p.1 p.2) := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (qh6 n), term σ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hσ
        apply hz
        simpa using hσ
      _ = _ := by
        symm
        refine Finset.sum_bij (fun p _ => q8w n p.1 p.2) ?_ ?_ ?_ ?_
        · intro p _
          simp [qMC]
        · intro p _ q _ hpq
          exact qMB n hpq
        · intro σ hσ
          have hp : qh6 n σ := (Finset.mem_filter.mp hσ).2
          obtain ⟨τ, ρ, h⟩ := qMD n σ hp
          exact ⟨(τ, ρ), Finset.mem_univ _, h⟩
        · intro p _
          rfl
  unfold q3G
  change (2 ^ n * (n.factorial : ℂ))⁻¹ * (∑ σ, term σ) = 1
  rw [hsum]
  have hterm (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2))) :
      term (q8w n p.1 p.2) = 1 := qMF n p.1 p.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
  norm_num only [Nat.factorial_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
theorem q5Z (n : ℕ) :
    q8 (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [q8, Matrix.one_apply, qoX]
  · simp [q8, hij, qh4]
theorem qh7 (n : ℕ) :
    qa n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  unfold qa
  rw [← qkw, q5Z, Matrix.one_mul,
    qMG]
  rfl
end KAC
end
section
namespace KAC
open Matrix
noncomputable def qky {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i
theorem qMI {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) (qky (M t) N) t := by
  simp only [Matrix.det_apply', qky]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h (σ i) i))
theorem qMJ {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) : qky 1 N = N.trace := by
  classical
  have hex (σ : Equiv.Perm I) (hσ : σ ≠ 1) (i : I) :
      ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra h
    push Not at h
    apply hσ
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      · exact σ.injective (h (σ i) hi)
    · exact h j hj
  unfold qky
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace, Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := hex σ hσ i
    have hp : (∏ l ∈ Finset.univ.erase i, (1 : Matrix I I ℂ) (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      simp [hj]
    rw [hp, zero_mul]
  · simp
theorem qwv {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ) (hM : M t = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) N.trace t := by
  have hd := qMI M N t h
  rw [hM, qMJ] at hd
  exact hd
theorem qww {I J K : Type*} [Fintype J]
    (A : ℝ → Matrix I J (Quaternion ℝ)) (B : ℝ → Matrix J K (Quaternion ℝ))
    (D : Matrix I J (Quaternion ℝ)) (E : Matrix J K (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun s => B s j k) (E j k) t) :
    ∀ i k, HasDerivAt (fun s => (A s * B s) i k)
      ((D * B t + A t * E) i k) t := by
  intro i k
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hB j k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using! h
def qwx : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' s q := by
    ext <;> simp
noncomputable def qkz : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  qwx.toContinuousLinearMap
theorem qMK {I J : Type*}
    (A : ℝ → Matrix I J (Quaternion ℝ)) (D : Matrix I J (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    ∀ j i, HasDerivAt (fun s => (A s)ᴴ j i) (Dᴴ j i) t := by
  intro j i
  exact qkz.hasFDerivAt.comp_hasDerivAt t (hA i j)
theorem qwy (s : ℝ) (q : Quaternion ℝ) :
    q2k (s • q) = s • q2k q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem q49 {I J : Type*} (s : ℝ) (A : Matrix I J (Quaternion ℝ)) :
    q8 (s • A) = s • q8 A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qwy s (A i j))
theorem q9a (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q8 A).trace.re = 2 * ∑ i : Fin n, (A i i).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, q8, q2k,
    Finset.mul_sum, two_mul]
theorem qp6 (n : ℕ)
    (A E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qr n A (E * A + A * Eᴴ) =
      (q8 E).trace.re * qa n A := by
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s => 1 + s • E
  have hB0 : B 0 = 1 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0 := by
    intro i j
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j +
      s • E i j) (E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (E i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j) using 1
    simp
  have hBA : ∀ i j, HasDerivAt (fun s => (B s * A) i j) ((E * A) i j) 0 := by
    have h := qww B (fun _ => A) E 0 0 hB
      (fun i j => hasDerivAt_const 0 (A i j))
    simpa only [hB0, Matrix.mul_zero, add_zero] using h
  have hF : ∀ i j, HasDerivAt (fun s => (B s * A * (B s)ᴴ) i j)
      ((E * A + A * Eᴴ) i j) 0 := by
    have h := qww (fun s => B s * A) (fun s => (B s)ᴴ)
      (E * A) Eᴴ 0 hBA (qMK B E 0 hB)
    simpa only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h
  have hm := qbj n (fun s => B s * A * (B s)ᴴ) (E * A + A * Eᴴ) 0 hF
  simp only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hm
  have hCB (s : ℝ) : q8 (B s) = 1 + s • q8 E := by
    dsimp only [B]
    rw [q5Y, q5Z, q49]
  have hC : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => q8 (B s) i j) (q8 E i j) 0 := by
    intro i j
    simp only [hCB]
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j +
      s • q8 E i j) (q8 E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (q8 E i j)).const_add
      ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j) using 1
    simp
  have hd := qwv (fun s => q8 (B s)) (q8 E) 0
    (by rw [hB0, q5Z]) hC
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (qa n A)
  have hf : (fun s => qa n (B s * A * (B s)ᴴ)) =
      fun s => (q8 (B s)).det.re * qa n A := by
    funext s
    exact qdS n A (B s)
  rw [hf] at hm
  exact hm.unique hr
theorem qcm {I J : Type*}
    (s : ℝ) (A : Matrix I J (Quaternion ℝ)) : (s • A)ᴴ = s • Aᴴ := by
  apply Matrix.ext
  intro i j
  exact qwx.map_smul s (A j i)
theorem qwz (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (∑ i, ((A * B) i i).re) = ∑ i, ((B * A) i i).re := by
  have h := congrArg Complex.re (Matrix.trace_mul_comm (q8 A) (q8 B))
  rw [← q7c, ← q7c, q9a, q9a] at h
  linarith
theorem qf7 (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAC : A * C = 1) (hCA : C * A = 1) :
    qr n A D = qa n A * ∑ i, ((C * D) i i).re := by
  have hAe : Aᴴ = A := hA
  have hDe : Dᴴ = D := hD
  have hCe : Cᴴ = C := by
    have hleft : Cᴴ * A = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hAe] using
        congrArg Matrix.conjTranspose hAC
    calc
      Cᴴ = Cᴴ * (A * C) := by rw [hAC, Matrix.mul_one]
      _ = (Cᴴ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  let E : Matrix (Fin n) (Fin n) (Quaternion ℝ) := (1 / 2 : ℝ) • (D * C)
  have hEL : E * A = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hCA, Matrix.mul_one]
  have hER : A * Eᴴ = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [qcm, Matrix.conjTranspose_mul, hCe, hDe,
      Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hE : E * A + A * Eᴴ = D := by
    rw [hEL, hER, ← add_smul]
    norm_num
  have htrace : (q8 E).trace.re = ∑ i, ((C * D) i i).re := by
    rw [q9a]
    calc
      2 * ∑ i : Fin n, (E i i).re = 2 * ∑ i : Fin n, (1 / 2 : ℝ) * ((D * C) i i).re := rfl
      _ = ∑ i : Fin n, ((D * C) i i).re := by rw [← Finset.mul_sum]; ring
      _ = _ := qwz n D C
  have h := qp6 n A E
  rw [hE, htrace] at h
  exact h.trans (mul_comm _ _)
end KAC
end
section
namespace KAC
open Matrix
open scoped MatrixOrder ComplexOrder
theorem q51 {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (q8 A).IsHermitian) : A.IsHermitian := by
  apply qwo
  rw [qdQ]
  exact hA
end KAC
end
section
namespace KAI
open scoped Matrix
noncomputable section
abbrev Q := Quaternion ℝ
def qW {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
def q3 : Fin 4 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
theorem qh8 {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    (qW e H).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, qW, star_sum,
    Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [hH.apply]
theorem qbk {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) :
    qW e (A + B) = qW e A + qW e B := by
  apply Matrix.ext
  intro a b
  simp [qW, add_smul, Finset.sum_add_distrib]
theorem q9b {m s : Type*} [Fintype s] (e : s → Q)
    (A : Matrix (m × s) (m × s) ℝ) (c : ℝ) :
    qW e (c • A) = c • qW e A := by
  apply Matrix.ext
  intro a b
  simp [qW, Finset.smul_sum, mul_smul]
def q1v {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re
end
end KAI
end
section
noncomputable section
namespace KAG
open KAI
open scoped Matrix
abbrev q0 (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
def qd {m s : ℕ} (i : Fin m × Fin s) : q0 m s :=
  EuclideanSpace.single i 1
def qT {m s : ℕ} (f : q0 m s → ℝ) (x : q0 m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (qd i)) (qd j)
def q4 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : q0 m s → ℝ) (x : q0 m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  KAI.qW e (qT f x)
theorem qMZ {m s : ℕ} {f g : q0 m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : q0 m s) :
    qT (fun y ↦ f y + c • g y) x = qT f x + c • qT g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  apply Matrix.ext
  intro i j
  simp only [qT]
  rw [hD, hD₂]
  simp only [qT, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
theorem q5J {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : q0 m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : q0 m s) :
    q4 e (fun y ↦ f y + c • g y) x =
      q4 e f x + c • q4 e g x := by
  simp only [q4, qMZ hf hg, KAI.qbk, KAI.q9b]
theorem qbl {m s : ℕ} {f : q0 m s → ℝ}
    {x : q0 m s} (hf : ContDiffAt ℝ 2 f x) :
    (qT f x).IsSymm := by
  apply Matrix.ext
  intro i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (qd j) (qd i)
theorem q4r {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 m s → ℝ} {x : q0 m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (q4 e f x).IsHermitian :=
  KAI.qh8 e _ (qbl hf)
end KAG
end
end
section
noncomputable section
namespace KAG
open KAI
open scoped Matrix MatrixOrder
def qC {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j
end KAG
end
end
section
noncomputable section
namespace KAC
open scoped MatrixOrder ComplexOrder
open Matrix KAG KAI
def q7y {n : ℕ} (z : Fin n → Quaternion ℝ) : Fin n × Fin 2 → ℂ :=
  fun i ↦ q2k (z i.1) i.2 0
def qac {n : ℕ} (v : Fin n × Fin 2 → ℂ) : Fin n → Quaternion ℝ :=
  fun i ↦ ⟨(v (i, 0)).re, (v (i, 0)).im, -(v (i, 1)).re, (v (i, 1)).im⟩
@[simp] theorem qpc {n : ℕ} (v : Fin n × Fin 2 → ℂ) :
    q7y (qac v) = v := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [q7y, qac, q2k]
@[simp] theorem qN4 {n : ℕ} (z : Fin n → Quaternion ℝ) :
    qac (q7y z) = z := by
  funext i
  ext <;> simp [q7y, qac, q2k]
@[simp] theorem qN5 (n : ℕ) : q7y (0 : Fin n → Quaternion ℝ) = 0 := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [q7y, q2k]
@[simp] theorem qN6 (n : ℕ) :
    qac (0 : Fin n × Fin 2 → ℂ) = 0 := by
  funext i
  ext <;> simp [qac]
theorem qN7 (n : ℕ) :
    Function.Injective (q7y (n := n)) :=
  Function.LeftInverse.injective qN4
theorem qN8 (n : ℕ) :
    Function.Injective (qac (n := n)) :=
  Function.LeftInverse.injective qpc
theorem qN9 (p q r : Quaternion ℝ) :
    q2k (star p * q * r) 0 0 =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star (q2k p a 0) * q2k q a b * q2k r b 0 := by
  rw [qoY, qoY, qwn]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem qNa {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    star (q7y z) ⬝ᵥ q8 A *ᵥ q7y z =
      q2k (KAG.qC A z) 0 0 := by
  change _ = qoZ (∑ i, ∑ j, star (z i) * A i j * z j) 0 0
  simp only [map_sum, Matrix.sum_apply]
  change _ = ∑ i, ∑ j, q2k (star (z i) * A i j * z j) 0 0
  simp only [qN9]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    q7y, q8, Pi.star_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem qkG {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    (star (q7y z) ⬝ᵥ q8 A *ᵥ q7y z).re =
      (KAG.qC A z).re := by
  rw [qNa]
  rfl
theorem qwI {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have h := congrArg Complex.im (hA.star_dotProduct_mulVec_comm v v)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith
theorem qad {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (q8 A).PosDef ↔ ∀ z ≠ 0, 0 < (KAG.qC A z).re := by
  constructor
  · intro h z hz
    have hcz : q7y z ≠ 0 := by
      intro heq
      exact hz ((qN7 n) (heq.trans (qN5 n).symm))
    have hq := h.dotProduct_mulVec_pos hcz
    have hre := (Complex.pos_iff.mp hq).1
    simpa only [qkG] using hre
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (qdR hA) ?_
    intro v hv
    have hqv : qac v ≠ 0 := by
      intro heq
      exact hv ((qN8 n) (heq.trans (qN6 n).symm))
    apply Complex.pos_iff.mpr
    constructor
    · have hz := h (qac v) hqv
      rwa [← qkG, qpc] at hz
    · exact (qwI (qdR hA) v).symm
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix KAG
open scoped MatrixOrder ComplexOrder
def qh9 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (Fin n → Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' := by
    intro c z
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
theorem qfa {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    KAG.qC A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [KAG.qC, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]
theorem qNb {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (KAG.qC A z).re) : Function.Injective A.mulVec := by
  change Function.Injective (qh9 A)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  have hp := hpos z hne
  have hz' : A *ᵥ z = 0 := hz
  rw [qfa, hz'] at hp
  simp at hp
theorem qNc {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (KAG.qC A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 := by
  have hi := qNb A hpos
  have hs : Function.Surjective (qh9 A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  have hAC : A * C = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv (Pi.single j 1)) i
    change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
    change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨C, hAC, ?_⟩
  have he : A * (C * A) = A * 1 := by rw [← Matrix.mul_assoc, hAC, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  apply congrFun (hi (a₁ := fun k ↦ (C * A) k j) (a₂ := fun k ↦ (1 : Matrix _ _ _) k j) ?_) i
  funext k
  exact congrFun (congrFun he k) j
theorem qae {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (q8 A).PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 :=
  qNc A
    ((qad (q51 hA.isHermitian)).mp hA)
end KAC
end
end
section
namespace KAC
open Set
theorem qNd {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (c t * f t) t)
    (h0 : 0 < f 0) : 0 < f 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    let g : ℝ → ℝ := fun s ↦ f (t - s)
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hg : ContinuousOn g (Icc 0 t) :=
      hfc.comp (continuous_const.sub continuous_id).continuousOn hmem
    have hg' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt g (-(c (t - s) * f (t - s))) (Ici s) s := by
      intro s hs
      have hd := (hf (t - s) (hmem s ⟨hs.1, hs.2.le⟩)).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert! hd.hasDerivWithinAt using 1
      simp
    have hb : ∀ s ∈ Ico 0 t, ‖-(c (t - s) * f (t - s))‖ ≤ C * ‖g s‖ := by
      intro s hs
      simpa only [norm_neg, norm_mul, g] using
        mul_le_mul_of_nonneg_right (hC (t - s) (hmem s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg (f (t - s)))
    have hzall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hg'
      (show g 0 = 0 by simpa [g] using hz) hb
    have hz0 := hzall t ⟨ht.1, le_rfl⟩
    simp only [g, sub_self] at hz0
    linarith
  by_contra hn
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hfc
    (show 0 ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hn, h0.le⟩)
  exact hne t ht hft
end KAC
end
section
noncomputable section
namespace KAC
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem qwJ {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    q8 (A - B) = q8 A - q8 B := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
    (qoZ.map_sub (A i j) (B i j))
theorem qha {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : D.IsHermitian) :
    qr n A D = qa n A *
      (((q8 A)⁻¹ * q8 D).trace.re / 2) := by
  obtain ⟨C, hAC, hCA⟩ := qae A hA
  have hi : (q8 A)⁻¹ = q8 C := by
    apply Matrix.inv_eq_right_inv
    rw [← q7c, hAC, q5Z]
  rw [qf7 n A D C (q51 hA.isHermitian)
    hD hAC hCA, hi, ← q7c, q9a]
  ring
theorem qwK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix ι ι ℂ) + t • A).PosDef := by
  by_cases he : t = 1
  · simpa [he] using hA
  · exact (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 he))).add_posSemidef
      (hA.posSemidef.smul ht.1)
theorem qNe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := hA.det_pos.ne'
  simpa only [Ring.inverse_eq_inv'] using!
    (continuousAt_id.inv₀ hd : ContinuousAt (fun z : ℂ ↦ z⁻¹) A.det)
theorem q58 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (q8 A).PosDef) :
    0 < qa n A := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (q51 hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : q8 (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • q8 A := by
    simp only [B, D, q5Y, q49, qwJ, q5Z,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (q8 (B t)).PosDef := by
    rw [hBform]
    exact qwK hA ht
  have hBcont : Continuous (fun t ↦ q8 (B t)) := by
    simp_rw [hBform]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let c : ℝ → ℝ := fun t ↦ (((q8 (B t))⁻¹ * q8 D).trace.re / 2)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hi : ContinuousAt (fun s : ℝ ↦ (q8 (B s))⁻¹) t :=
      (qNe (hBpos t ht)).comp
        (f := fun s : ℝ ↦ q8 (B s)) hBcont.continuousAt
    have htrace : ContinuousAt (fun s : ℝ ↦
        ((q8 (B s))⁻¹ * q8 D).trace) t := by
      exact continuous_id.matrix_trace.continuousAt.comp
        (f := fun s : ℝ ↦ (q8 (B s))⁻¹ * q8 D) (hi.mul continuousAt_const)
    have hr : ContinuousAt (fun s : ℝ ↦
        ((q8 (B s))⁻¹ * q8 D).trace.re) t :=
      Complex.continuous_re.continuousAt.comp
        (f := fun s : ℝ ↦ ((q8 (B s))⁻¹ * q8 D).trace) htrace
    exact (hr.div_const 2).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ qa n (B s)) (c t * qa n (B t)) t := by
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ B s i j) (D i j) t := by
      convert! (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (D i j)) using 1
      simp
    convert! qbj n B D t hentry using 1
    rw [qha (B t) D (hBpos t ht) hD]
    exact mul_comm _ _
  have hp := qNd hc hder
    (show 0 < qa n (B 0) by simp [B, qh7])
  simpa [B, D] using hp
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem qph {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ q3W A i j) := by
  exact (qkx i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))
theorem q9d (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ qr n p.1 p.2) := by
  unfold qr q6i
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (qph (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (qph (σ (i, 0)) (σ (i, 1))).comp continuous_snd
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix KAG KAI
open scoped MatrixOrder ComplexOrder
def qfc (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  ⟨L 1, L ⟨0, 1, 0, 0⟩, L ⟨0, 0, 1, 0⟩, L ⟨0, 0, 0, 1⟩⟩
theorem qNh (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (qfc L) * q).re = L q := by
  let i : Quaternion ℝ := ⟨0,1,0,0⟩
  let j : Quaternion ℝ := ⟨0,0,1,0⟩
  let k : Quaternion ℝ := ⟨0,0,0,1⟩
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • i + q.imJ • j + q.imK • k := by
    apply Quaternion.ext <;> simp <;> simp [i,j,k]
  have hL : L q = q.re * L 1 + q.imI * L i + q.imJ * L j + q.imK * L k := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  dsimp [qfc, i, j, k]
  ring
def qwN {n : ℕ} (i j : Fin n) :
    Quaternion ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun := Matrix.single i j
  map_add' := Matrix.single_add i j
  map_smul' := fun c q ↦ (Matrix.smul_single c i j q).symm
def qbm (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := qr n A
  map_add' := qdT n A
  map_smul' := fun c D ↦ q99 n c A D
def q9e (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j ↦ star (qfc ((qbm n A).comp
    (qwN j i)))
def q1n {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ := A.trace.re
theorem q8y {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem qkH {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (A * B) = q1n (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [q8y] using qwz n A B
theorem qwO {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n Aᴴ = q1n A := by
  simp [q1n, Matrix.trace_conjTranspose]
theorem qkI {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (A + B) = q1n A + q1n B := by simp [q1n]
theorem qkJ {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (c • A) = c * q1n A := by simp [q1n]
theorem qNi (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (q9e n A * D) = qr n A D := by
  change (∑ i, (q9e n A * D) i i).re = qbm n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, q8y, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact qNh ((qbm n A).comp (qwN i j))
    (D i j)
def q18 (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (q9e n A + (q9e n A)ᴴ)
theorem qNj {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : q1n (Cᴴ * D) = q1n (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    q1n (Cᴴ * D) = q1n (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = q1n (D * C) := qwO _
    _ = q1n (C * D) := qkH _ _
theorem q8z (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : q1n (q18 n A * D) = qr n A D := by
  rw [q18, Matrix.smul_mul, Matrix.add_mul, qkJ, qkI,
    qNj _ _ hD, qNi]
  ring
theorem qhb (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring
end KAC
end
end
section
noncomputable section
namespace KAB
open Matrix KAI KAG KAC
open scoped Matrix.Norms.Elementwise
theorem qNk (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, KAC.qhb]
  rw [mul_assoc]
theorem qNl {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    KAC.q1n (A * KAI.qW e H) =
      ∑ p, ∑ q, KAI.q1v e A p q * H q p := by
  simp only [KAC.q1n, Matrix.trace, Matrix.diag, Matrix.mul_apply, KAI.qW,
    Finset.mul_sum, mul_smul_comm, KAC.q8y, Quaternion.re_smul,
    KAI.q1v, Fintype.sum_prod_type, qNk]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]
theorem qhc {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    KAC.q1n (A * KAI.qW e H) =
      ∑ p, ∑ q, KAI.q1v e A p q * H p q := by
  rw [qNl]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]
def qNm {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := fun A ↦ KAI.q1v e A p q
  map_add' A B := by simp [KAI.q1v, mul_add, add_mul]
  map_smul' c A := by simp [KAI.q1v]
def qhd {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (qNm e p q).toContinuousLinearMap
end KAB
end
end
section
noncomputable section
namespace KAI
open scoped Matrix
variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def qNs (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := qW e
  map_add' := qbk e
  map_smul' c A := q9b e A c
end KAI
end
end
section
noncomputable section
namespace KAI
open KAG
open scoped Matrix Matrix.Norms.Elementwise
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
theorem qkM (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp
end General
end KAI
end
end
section
noncomputable section
namespace KAI
open scoped Matrix Matrix.Norms.Elementwise
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def q2w (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (qNs e).toContinuousLinearMap
end KAI
end
end
section
noncomputable section
namespace KAC
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
theorem qx6 {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ q3W A i j) := by
  exact (qkx i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)
theorem qhg (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (qa n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    q3G n (q3W A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold q3G
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact qx6 k (σ (i, 0)) (σ (i, 1))
theorem qhh (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ qr n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    q6i n (q3W A) (q3W D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold q6i
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact qx6 k (σ (j, 0)) (σ (j, 1))
theorem qNH (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    qfc L = L 1 • (1 : Quaternion ℝ) +
      L ⟨0, 1, 0, 0⟩ • (show Quaternion ℝ from ⟨0, 1, 0, 0⟩) +
      L ⟨0, 0, 1, 0⟩ • (show Quaternion ℝ from ⟨0, 0, 1, 0⟩) +
      L ⟨0, 0, 0, 1⟩ • (show Quaternion ℝ from ⟨0, 0, 0, 1⟩) := by
  let i : Quaternion ℝ := ⟨0,1,0,0⟩
  let j : Quaternion ℝ := ⟨0,0,1,0⟩
  let k : Quaternion ℝ := ⟨0,0,0,1⟩
  have hq (q : Quaternion ℝ) : q = q.re • (1 : Quaternion ℝ) + q.imI • i + q.imJ • j + q.imK • k := by
    apply Quaternion.ext <;> simp <;> simp [i,j,k]
  exact hq (qfc L)
theorem qx7 (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (q9e n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [q9e, qNH]
  apply qkz.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    qr n A (single j i 1) • (1 : Quaternion ℝ) +
      qr n A (single j i ⟨0, 1, 0, 0⟩) • (show Quaternion ℝ from ⟨0, 1, 0, 0⟩) +
      qr n A (single j i ⟨0, 0, 1, 0⟩) • (show Quaternion ℝ from ⟨0, 0, 1, 0⟩) +
      qr n A (single j i ⟨0, 0, 0, 1⟩) • (show Quaternion ℝ from ⟨0, 0, 0, 1⟩))
  exact (((qhh n k _).smul contDiff_const).add
    ((qhh n k _).smul contDiff_const) |>.add
    ((qhh n k _).smul contDiff_const)).add
    ((qhh n k _).smul contDiff_const)
theorem qcp (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (q18 n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (q9e n A i j + star (q9e n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (qx7 n k) i)) j
  have h₂ := qkz.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (qx7 n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)
end KAC
end
end
section
noncomputable section
namespace KAB
open Matrix _root_.MeasureTheory KAI KAG KAC
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem q9g {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAG.q0 n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (KAG.q4 e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (KAG.qT ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (KAI.q2w e).contDiff.comp hH
end KAB
end
end
section
open Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAG
open KAI KAC
def qM {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAC.qr n (A x) (q4 KAI.q3 f x)
end KAG
end
end
section
noncomputable section
namespace KAG
open KAI KAC
theorem qxl {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (qT f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold qT
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const
theorem q7e {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (q4 e f) := by
  have hH := qxl hf
  unfold q4 KAI.qW
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const
end KAG
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAG
open KAI KAC
section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qe (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v
theorem q29 {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (qe f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const
theorem q4N {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    qe (qe f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold qe
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp
theorem qkU {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    qe (qe f w) v x =
      qe (qe f v) w x := by
  rw [q4N hf, q4N hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem qpz {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    qe (qe (qe f j) i) v x =
      qe (qe (qe f v) j) i x := by
  have hj : ContDiff ℝ 2 (qe f j) := q29 hf (by norm_num) j
  rw [qkU hj]
  have heq : qe (qe f j) v =
      qe (qe f v) j := by
    funext y
    exact qkU (hf.of_le (by norm_num)) v j y
  rw [heq]
theorem qO8 {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (qe f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
end Directional
theorem qxr {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : q0 n s) (i j : Fin n × Fin s) :
    qT f x i j = qe
      (qe f (qd j)) (qd i) x :=
  (q4N hf _ _ _).symm
theorem qO9 {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : q0 n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ qT f (x + a • v) i j)
      (qT (qe f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (qe f (qd j)) :=
    q29 hf (by norm_num) _
  have hji : ContDiff ℝ 1 (qe (qe f (qd j)) (qd i)) :=
    q29 hj (by norm_num) _
  have hpath := qO8 (hji.differentiable (by norm_num)) x v t
  rw [qpz hf] at hpath
  have hv : ContDiff ℝ 2 (qe f v) := q29 hf (by norm_num) v
  simpa only [qxr (hf.of_le (by norm_num)), qxr hv] using hpath
theorem qkV {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : q0 n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ q4 e f (x + a • v) i j)
      (q4 e (qe f v) (x + t • v) i j) t := by
  unfold q4 KAI.qW
  convert (preTransparency := .instances) HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (qO9 hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  funext a
  simp only [Finset.sum_apply]
theorem qOa {n : ℕ} {f : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : q0 n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ KAC.qa n (q4 KAI.q3 f (x + a • v)))
      (qM (q4 KAI.q3 f) (qe f v) (x + t • v)) t :=
  KAC.qbj n _ _ t (qkV KAI.q3 hf x v t)
theorem qff {n : ℕ} {f F : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : q0 n 4} (v : q0 n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ KAC.qa n (q4 KAI.q3 f y)) =ᶠ[𝓝 x] F) :
    qM (q4 KAI.q3 f) (qe f v) x =
      qe F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (qOa hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, qe] using hD.unique hFD
end KAG
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qfg (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w, g w < 0 := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  by_cases hn : g w < 0
  · exact ⟨w, hn⟩
  · refine ⟨-w, ?_⟩
    simp only [map_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
end KAG
end
end
section
open scoped Matrix
noncomputable section
namespace KAG
abbrev Q := Quaternion ℝ
end KAG
end
end
section
noncomputable section
namespace KAG
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q1s (f : E → ℝ) (e : E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  fderiv ℝ f x (e + A x)
theorem qdZ {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (q1s f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)
theorem qpL {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    qe (q1s f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold qe q1s
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
theorem qpM {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (q1s f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (q1s f e A) := qdZ hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : qe (q1s f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact qpL hf2 e A w y
  rw [← q4N hXf v w x, hfirst]
  unfold qe
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]
theorem ql3 {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (qe f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : q1s f e 0 = qe f e := by
    funext y
    simp [q1s, qe]
  have h := qpM hf e 0 v w x
  rw [heq] at h
  simpa using h
end Calculus
end KAG
end
end
section
noncomputable section
namespace KAB
open Set Matrix _root_.MeasureTheory KAI KAG KAC
open scoped ContDiff Matrix.Norms.Elementwise
theorem qqM {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAG.q0 n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (KAG.q4 e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (KAG.qT ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (KAI.q2w e).contDiff.comp hH
end KAB
end
end
section
open Set Module
open scoped Topology
noncomputable section
namespace KAG
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q6 {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x
end KAG
end
end
section
open Set Module
noncomputable section
namespace KAG
open KAI
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem q6.comp {W X : Type*} {f : E → W} (hf : q6 e b f)
    (g : W → X) : q6 e b (fun x ↦ g (f x)) := by
  intro x l
  exact congrArg g (hf x l)
omit [Fintype ι] in
theorem q6.add {f g : E → ℝ} (hf : q6 e b f)
    (hg : q6 e b g) : q6 e b (fun x ↦ f x + g x) := by
  intro x l
  exact congrArg₂ (· + ·) (hf x l) (hg x l)
omit [Fintype ι] in
theorem q6.smul {f : E → ℝ} (hf : q6 e b f) (c : ℝ) :
    q6 e b (fun x ↦ c • f x) := hf.comp (fun y ↦ c • y)
theorem q3j (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm
omit [Fintype ι] in
theorem q6.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : q6 e b f) : q6 e b (_root_.fderiv ℝ f) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have htranslate : (fun z ↦ f (t + z)) = f := by
    funext z
    rw [show t + z = e.symm ((e z).1 + (l : P), (e z).2) from
      (q3j e z (l : P)).symm]
    exact hf z l
  rw [q3j]
  change _root_.fderiv ℝ f (t + x) = _root_.fderiv ℝ f x
  calc
    _ = _root_.fderiv ℝ (fun z ↦ f (t + z)) x := (fderiv_comp_add_left t).symm
    _ = _ := by rw [htranslate]
omit [Fintype ι] in
theorem q6.q4 {n s : ℕ}
    {e : q0 n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : q0 n s → ℝ} (hf : q6 e b f)
    (slots : Fin s → Quaternion ℝ) :
    q6 e b (KAG.q4 slots f) := by
  intro x l
  unfold KAG.q4 KAG.qT
  rw [hf.fderiv.fderiv x l]
end KAG
end
end
section
open Set InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem q8Q {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
theorem q8d {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    q8Q hf, q8Q hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def qp (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qZF {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]
omit [FiniteDimensional ℝ E] in
theorem qrI {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (qZF b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qcY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → E →L[ℝ] E) {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : qp A f x = qp A g x := by
  have hgrad : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact congrArg ((toDual ℝ E).symm) (hy.fderiv_eq (𝕜 := ℝ))
  simp only [qp, hgrad.fderiv_eq (𝕜 := ℝ)]
end KAD
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
abbrev q5U (X : Type*) := {p : X × X // p.1 ≠ p.2}
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
def qs7 (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (q5U X →ᵇ F)) where
  carrier := {p | ∀ q : q5U X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr q
    change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
      (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
    rw [smul_add, hp q, hr q]
    abel
  smul_mem' := by
    intro c p hp q
    change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
      c • p.1 q.val.1 - c • p.1 q.val.2
    rw [smul_comm, hp q, smul_sub]
abbrev q1 (α : ℝ) : Type _ := ↥(qs7 X F α)
variable {X F}
def qeu (x : X) : (X →ᵇ F) →L[ℝ] F :=
  BoundedContinuousFunction.evalCLM ℝ x
theorem qq3965 (α : ℝ) :
    IsClosed (qs7 X F α : Set ((X →ᵇ F) × (q5U X →ᵇ F))) := by
  change IsClosed {p : (X →ᵇ F) × (q5U X →ᵇ F) | ∀ q : q5U X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    (((qeu q).continuous.comp continuous_snd).const_smul _)
    (((qeu q.val.1).continuous.comp continuous_fst).sub
      ((qeu q.val.2).continuous.comp continuous_fst))
instance {α : ℝ} [CompleteSpace F] : CompleteSpace (q1 X F α) :=
  (qq3965 (X := X) (F := F) α).isComplete.completeSpace_coe
namespace q1
variable {α : ℝ}
def value (f : q1 X F α) : X →ᵇ F := f.val.1
theorem qiD (f : q1 X F α) : ‖q1.value f‖ ≤ ‖f‖ :=
  le_max_left _ _
theorem q1r (f : q1 X F α) (x : X) : ‖q1.value f x‖ ≤ ‖f‖ :=
  ((q1.value f).norm_coe_le_norm x).trans (q1.qiD f)
theorem norm_sub_le (f : q1 X F α) (x y : X) :
    ‖q1.value f x - q1.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : q5U X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)
end q1
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
def q1i (α : ℝ) (f : X → F) (q : q5U X) : F :=
  ((dist q.val.1 q.val.2) ^ α)⁻¹ • (f q.val.1 - f q.val.2)
theorem q6O {α : ℝ} (hα : 0 ≤ α) {f : X → F}
    (hf : Continuous f) : Continuous (q1i α f) := by
  have hd : Continuous (fun q : q5U X ↦ dist q.val.1 q.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hw : Continuous (fun q : q5U X ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹) :=
    ((Real.continuous_rpow_const hα).comp hd).inv₀
      (fun q ↦ (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne')
  exact hw.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))
theorem q8i {α C : ℝ} {f : X → F}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) (q : q5U X) :
    ‖q1i α f q‖ ≤ C := by
  have hw : 0 < (dist q.val.1 q.val.2) ^ α :=
    Real.rpow_pos_of_pos (dist_pos.mpr q.property) α
  unfold q1i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ ((dist q.val.1 q.val.2) ^ α)⁻¹ * (C * (dist q.val.1 q.val.2) ^ α) :=
      mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr hw.le)
    _ = C := by field_simp
namespace q1
def ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : q1 X F α := by
  let q : q5U X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (q1i α f) (q6O hα f.continuous) C
    (q8i hf)
  refine ⟨(f, q), ?_⟩
  intro p
  change (dist p.val.1 p.val.2) ^ α •
      (((dist p.val.1 p.val.2) ^ α)⁻¹ • (f p.val.1 - f p.val.2)) = _
  rw [smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property) α).ne', one_smul]
theorem q5g {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    ‖q1.ofBounded hα f hf‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖BoundedContinuousFunction.ofNormedAddCommGroup
    (q1i α f) (q6O hα f.continuous) C
    (q8i hf)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC
    (q8i hf)
theorem q2D {α : ℝ} : Function.Injective (q1.value (X := X) (F := F) (α := α)) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · exact hfg
  · apply BoundedContinuousFunction.ext
    intro q
    have heval (x) : f.val.1 x = g.val.1 x := congrArg (fun h : X →ᵇ F ↦ h x) hfg
    have h : (dist q.val.1 q.val.2) ^ α • f.val.2 q =
        (dist q.val.1 q.val.2) ^ α • g.val.2 q := by
      rw [f.property q, g.property q, heval, heval]
    have hw : (dist q.val.1 q.val.2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne'
    have hi := congrArg (fun z : F ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi
end q1
end KAJ
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
@[simp] theorem qq5952 : q1.value (0 : q1 X F α) = 0 := rfl
@[simp] theorem qfV (f g : q1 X F α) : q1.value (f + g) = q1.value f + q1.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : q1 X F α) : q1.value (c • f) = c • q1.value f := rfl
def qq3966 : q1 X F α →ₗ[ℝ] (X →ᵇ F) where
  toFun := q1.value
  map_add' := q1.qfV
  map_smul' := q1.value_smul
def q4H : q1 X F α →L[ℝ] (X →ᵇ F) :=
  (q1.qq3966 (X := X) (F := F) (α := α)).mkContinuous 1 (by
    intro f
    change ‖q1.value f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using q1.qiD f)
@[simp] theorem qq5953 (f : q1 X F α) : q1.q4H f = q1.value f := rfl
end KAJ.q1
end
end
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI
local instance qq5954 {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
def qiG {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := KAI.qW e
  map_add' := KAI.qbk e
  map_smul' c A := KAI.q9b e A c
def qd3 {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := qiG e
  cont := (qiG e).continuous_of_finiteDimensional
end KAG
end
end
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAG
open KAI KAC
def q5y {E Y : Type*} [Zero Y] {K : Set E} (f : K → Y) (x : E) : Y := by
  classical
  exact if hx : x ∈ K then f ⟨x, hx⟩ else 0
theorem qiJ {E Y : Type*} [Zero Y] {K : Set E}
    (f : K → Y) {x : E} (hx : x ∈ K) : q5y f x = f ⟨x, hx⟩ := by
  simp only [q5y, dif_pos hx]
theorem qsd {E Y : Type*} [UniformSpace Y] [Zero Y]
    {K : Set E} {u : ℕ → E → Y} {v : K → Y}
    (h : TendstoUniformly (fun k (x : K) ↦ u k x) v atTop) :
    TendstoUniformlyOn u (q5y v) atTop K := by
  intro U hU
  filter_upwards [h U hU] with k hk
  intro x hx
  simpa only [qiJ v hx] using hk ⟨x, hx⟩
end KAG
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
open KAG
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qc {K : Set E} (f : K →ᵇ F) : E → F := KAG.q5y (fun x ↦ f x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem q1b {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    qc f x = f ⟨x, hx⟩ := KAG.qiJ _ hx
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qCr {K : Set E} :
    qc (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAG.q5y, hx]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qfW {K : Set E} (f g : K →ᵇ F) :
    qc (f + g) = qc f + qc g := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAG.q5y, hx]
omit [NormedSpace ℝ E] in
theorem qCs {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    qc (c • f) = c • qc f := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAG.q5y, hx]
def qse {Ω K : Set E} (hΩK : Ω ⊆ K) :
    Submodule ℝ ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  carrier := {p | ∀ x (hx : x ∈ Ω),
    HasFDerivAt (qc p.1) (p.2 ⟨x, hΩK hx⟩) x}
  zero_mem' := by
    intro x hx
    change HasFDerivAt (qc (0 : K →ᵇ F)) 0 x
    rw [qCr]
    exact hasFDerivAt_const (0 : F) x
  add_mem' := by
    intro p q hp hq x hx
    change HasFDerivAt (qc (p.1 + q.1))
      (p.2 ⟨x, hΩK hx⟩ + q.2 ⟨x, hΩK hx⟩) x
    rw [qfW]
    exact (hp x hx).add (hq x hx)
  smul_mem' := by
    intro c p hp x hx
    change HasFDerivAt (qc (c • p.1)) (c • p.2 ⟨x, hΩK hx⟩) x
    rw [qCs]
    exact (hp x hx).const_smul c
theorem qCt {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) :
    IsClosed (qse (F := F) hΩK : Set ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)))) := by
  let : MetricSpace (K →ᵇ F) := BoundedContinuousFunction.instMetricSpace
  let : MetricSpace (K →ᵇ (E →L[ℝ] F)) := BoundedContinuousFunction.instMetricSpace
  apply IsSeqClosed.isClosed
  intro p q hp hq
  have hf : TendstoUniformly (fun k x ↦ (p k).1 x) q.1 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto q).comp hq)
  have hD : TendstoUniformly (fun k x ↦ (p k).2 x) q.2 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto q).comp hq)
  have hf' : TendstoUniformly (fun k (x : K) ↦ qc (p k).1 x)
      (fun x ↦ q.1 x) atTop := by
    have heq : (fun k (x : K) ↦ qc (p k).1 x) =
        fun k (x : K) ↦ (p k).1 x := by
      funext k x
      exact q1b _ x.property
    rw [heq]
    exact hf
  have hD' : TendstoUniformly (fun k (x : K) ↦ qc (p k).2 x)
      (fun x ↦ q.2 x) atTop := by
    have heq : (fun k (x : K) ↦ qc (p k).2 x) =
        fun k (x : K) ↦ (p k).2 x := by
      funext k x
      exact q1b _ x.property
    rw [heq]
    exact hD
  have hflim : TendstoUniformlyOn (fun k ↦ qc (p k).1)
      (qc q.1) atTop Ω := (KAG.qsd hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ qc (p k).2)
      (qc q.2) atTop Ω :=
    ((KAG.qsd hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [q1b _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [q1b _ (hΩK hx)] at hh
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq5955 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5956 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5957 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5958 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
abbrev qiK (K : Set E) (α : ℝ) :=
  (K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)) × q1 K (E →L[ℝ] E →L[ℝ] F) α
def qCu (K : Set E) (α : ℝ) :
    qiK (F := F) K α →L[ℝ] ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst
def qCv (K : Set E) (α : ℝ) :
    qiK (F := F) K α →L[ℝ]
      ((K →ᵇ (E →L[ℝ] F)) × (K →ᵇ (E →L[ℝ] E →L[ℝ] F))) where
  toFun p := (p.2.1, KAJ.q1.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (KAJ.q1.q4H.continuous.comp continuous_snd.snd)
def qsf {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    Submodule ℝ (qiK (F := F) K α) :=
  (qse (F := F) hΩK).comap (qCu K α).toLinearMap ⊓
  (qse (F := E →L[ℝ] F) hΩK).comap (qCv K α).toLinearMap
abbrev q2 {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(qsf (F := F) hΩK α)
instance qq5959 {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (q2 (F := F) hΩK α) := inferInstance
instance qq5960 {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (q2 (F := F) hΩK α) := inferInstance
theorem qCw {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) :
    IsClosed (qsf (F := F) hΩK α : Set (qiK (F := F) K α)) := by
  exact ((qCt (F := F) hΩ hΩK).preimage
    (qCu K α).continuous).inter
    ((qCt (F := E →L[ℝ] F) hΩ hΩK).preimage
      (qCv K α).continuous)
instance {Ω K : Set E} [Fact (IsOpen Ω)] (hΩK : Ω ⊆ K) (α : ℝ) [CompleteSpace F] :
    CompleteSpace (q2 (F := F) hΩK α) := by
  let : CompleteSpace (E →L[ℝ] F) := inferInstance
  let : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : CompleteSpace (K →ᵇ F) := inferInstance
  let : CompleteSpace (K →ᵇ (E →L[ℝ] F)) := inferInstance
  let : CompleteSpace (q1 K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace ((K →ᵇ (E →L[ℝ] F)) ×
      q1 K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace (qiK (F := F) K α) := inferInstance
  exact (qCw (F := F) Fact.out hΩK α).isComplete.completeSpace_coe
namespace q2
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
def value (f : q2 (F := F) hΩK α) : K →ᵇ F := f.val.1
def qs (f : q2 (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
def qt (f : q2 (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  KAJ.q1.value f.val.2.2
theorem qCx (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.qs f))
      (q2.qt f ⟨x, hΩK hx⟩) x := f.property.2 x hx
theorem q1r (f : q2 (F := F) hΩK α) : ‖q2.value f‖ ≤ ‖f‖ := le_max_left _ _
theorem q74 (f : q2 (F := F) hΩK α) :
    ‖q2.qs f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)
theorem qbK (f : q2 (F := F) hΩK α) (x y : K) :
    ‖q2.qt f x - q2.qt f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := KAJ.q1.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))
end q2
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem q3T {K : Set E} (f : K →ᵇ F) :
    ContinuousOn (qc f) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun x : K ↦ qc f x) = fun x ↦ f x := by
    funext x
    exact q1b f x.property
  change Continuous (fun x : K ↦ qc f x)
  rw [heq]
  exact f.continuous
namespace q2
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem qd5 (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.qs f))
      (qc (F := E →L[ℝ] E →L[ℝ] F) (q2.qt f) x) x := by
  rw [q1b _ (hΩK hx)]
  exact q2.qCx f hx
end q2
end KAJ
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
theorem q4S {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : q1 X F α)
    (hv : ∀ x, ‖q1.value f x‖ ≤ C)
    (hh : ∀ x y, ‖q1.value f x - q1.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = q1.ofBounded hα (q1.value f) hh := q1.q2D rfl
  have hb := q1.q5g hα (q1.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end KAJ.q1
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ
namespace q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq5964 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5965 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5966 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5967 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
@[simp] theorem qbM (f g : q2 (F := F) hΩK α) :
    q2.value (f - g) = q2.value f - q2.value g := rfl
@[simp] theorem qq5968 (f g : q2 (F := F) hΩK α) :
    q2.qs (f - g) = q2.qs f - q2.qs g := rfl
@[simp] theorem qq5969 (f g : q2 (F := F) hΩK α) :
    q2.qt (f - g) = q2.qt f - q2.qt g := rfl
theorem q4S (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : q2 (F := F) hΩK α)
    (h₀ : ∀ x, ‖q2.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖q2.qs f x‖ ≤ C)
    (h₂ : ∀ x, ‖q2.qt f x‖ ≤ C)
    (hh : ∀ x y, ‖q2.qt f x - q2.qt f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := KAJ.q1.q4S hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)
end q2
end KAJ
end
end
section
open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq5970 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5971 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5972 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5973 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
def q4H : q2 (F := F) hΩK α →L[ℝ] (K →ᵇ F) where
  toFun := q2.value
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val
def qsg : Submodule ℝ (q2 (F := F) hΩK α) where
  carrier := {f | ∀ x : K, x.val ∉ Ω → q2.value f x = 0}
  zero_mem' := by
    change ∀ x : K, x.val ∉ Ω → q2.value (0 : q2 (F := F) hΩK α) x = 0
    intro x hx
    rfl
  add_mem' := by
    intro f g hf hg x hx
    change q2.value f x + q2.value g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • q2.value f x = 0
    rw [hf x hx, smul_zero]
theorem qCB :
    IsClosed (q2.qsg (F := F) (hΩK := hΩK) (α := α) : Set (q2 (F := F) hΩK α)) := by
  change IsClosed {f : q2 (F := F) hΩK α | ∀ x : K, x.val ∉ Ω → q2.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    (q2.q4H (F := F) (hΩK := hΩK) (α := α)).continuous) continuous_const
abbrev qq4007 (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(q2.qsg (F := F) (hΩK := hΩK) (α := α))
instance [Fact (IsOpen Ω)] [CompleteSpace F] :
    CompleteSpace (q2.qq4007 (F := F) hΩK α) :=
  (q2.qCB (F := F) (hΩK := hΩK) (α := α)).isComplete.completeSpace_coe
end KAJ.q2
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
local instance qq5974 : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance qq5975 : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
def qsh (a : q1 X (F →L[ℝ] G) α) (f : q1 X F α) : X →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ q1.value a x (q1.value f x))
    ((q1.value a).continuous.clm_apply (q1.value f).continuous) (‖a‖ * ‖f‖)
    (fun x ↦ ((q1.value a x).le_opNorm (q1.value f x)).trans
      (mul_le_mul (q1.q1r a x) (q1.q1r f x)
        (norm_nonneg _) (norm_nonneg _)))
theorem qCC (a : q1 X (F →L[ℝ] G) α) (f : q1 X F α) (x y : X) :
    ‖q1.qsh a f x - q1.qsh a f y‖ ≤ (2 * ‖a‖ * ‖f‖) * (dist x y) ^ α := by
  have heq : q1.value a x (q1.value f x) - q1.value a y (q1.value f y) =
      (q1.value a x - q1.value a y) (q1.value f x) + q1.value a y (q1.value f x - q1.value f y) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖q1.value a x (q1.value f x) - q1.value a y (q1.value f y)‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖(q1.value a x - q1.value a y) (q1.value f x)‖ +
        ‖q1.value a y (q1.value f x - q1.value f y)‖ := norm_add_le _ _
    _ ≤ ‖q1.value a x - q1.value a y‖ * ‖q1.value f x‖ +
        ‖q1.value a y‖ * ‖q1.value f x - q1.value f y‖ :=
      add_le_add ((q1.value a x - q1.value a y).le_opNorm _) ((q1.value a y).le_opNorm _)
    _ ≤ (‖a‖ * (dist x y) ^ α) * ‖f‖ + ‖a‖ * (‖f‖ * (dist x y) ^ α) := by
      apply add_le_add
      · exact mul_le_mul (q1.norm_sub_le a x y) (q1.q1r f x)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      · exact mul_le_mul (q1.q1r a y) (q1.norm_sub_le f x y)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring
def action (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α) (f : q1 X F α) :
    q1 X G α := q1.ofBounded hα (q1.qsh a f) (q1.qCC a f)
@[simp] theorem qCD (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α)
    (f : q1 X F α) (x : X) : q1.value (q1.action hα a f) x = q1.value a x (q1.value f x) := rfl
theorem q4T (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α)
    (f : q1 X F α) : ‖q1.action hα a f‖ ≤ 2 * ‖a‖ * ‖f‖ := by
  apply q1.q4S hα (by positivity)
  · intro x
    change ‖q1.value a x (q1.value f x)‖ ≤ _
    calc
      _ ≤ ‖q1.value a x‖ * ‖q1.value f x‖ := (q1.value a x).le_opNorm _
      _ ≤ ‖a‖ * ‖f‖ := mul_le_mul (q1.q1r a x) (q1.q1r f x)
        (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg f, mul_nonneg (norm_nonneg a) (norm_nonneg f)]
  · exact q1.qCC a f
def qCE (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α) :
    q1 X F α →ₗ[ℝ] q1 X G α where
  toFun := q1.action hα a
  map_add' f g := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change q1.value a x (q1.value f x + q1.value g x) = q1.value a x (q1.value f x) + q1.value a x (q1.value g x)
    exact map_add _ _ _
  map_smul' c f := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change q1.value a x (c • q1.value f x) = c • q1.value a x (q1.value f x)
    exact map_smul _ _ _
def qCF (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α) :
    q1 X F α →L[ℝ] q1 X G α :=
  (q1.qCE hα a).mkContinuous (2 * ‖a‖) (q1.q4T hα a)
@[simp] theorem qq5976 (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α)
    (f : q1 X F α) (x : X) : q1.value (q1.qCF hα a f) x = q1.value a x (q1.value f x) := rfl
end KAJ.q1
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q2
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq5977 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5978 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5979 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5980 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5981 :
    NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
local instance qq5982 :
    NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
def q2w : q2 (F := F) hΩK α →L[ℝ] q1 K (E →L[ℝ] E →L[ℝ] F) α where
  toFun f := f.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.snd.comp continuous_subtype_val
theorem qaJ (f : q2 (F := F) hΩK α) :
    ‖q2.q2w f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)
def qq4008 (hα : 0 ≤ α)
    (a : q1 K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α) :
    q2 (F := F) hΩK α →L[ℝ] q1 K G α :=
  (KAJ.q1.qCF hα a).comp q2.q2w
@[simp] theorem qq5983 (hα : 0 ≤ α)
    (a : q1 K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : q2 (F := F) hΩK α) (x : K) :
    KAJ.q1.value (q2.qq4008 hα a f) x = KAJ.q1.value a x (q2.qt f x) := rfl
end KAJ.q2
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
def map (L : F →L[ℝ] G) (f : q1 X F α) : q1 X G α := by
  refine ⟨(L.compLeftContinuousBounded X f.val.1,
    L.compLeftContinuousBounded (q5U X) f.val.2), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • L (f.val.2 q) =
    L (f.val.1 q.val.1) - L (f.val.1 q.val.2)
  rw [← map_smul, f.property q, map_sub]
@[simp] theorem qCG (L : F →L[ℝ] G) (f : q1 X F α) (x : X) :
    q1.value (q1.map L f) x = L (q1.value f x) := rfl
theorem norm_map_le (L : F →L[ℝ] G) (f : q1 X F α) : ‖q1.map L f‖ ≤ ‖L‖ * ‖f‖ := by
  change max ‖L.compLeftContinuousBounded X f.val.1‖
    ‖L.compLeftContinuousBounded (q5U X) f.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (q1.q1r f x) (norm_nonneg L))
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro q
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (norm_nonneg L))
def qq4009 (L : F →L[ℝ] G) : q1 X F α →ₗ[ℝ] q1 X G α where
  toFun := q1.map L
  map_add' f g := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    exact map_add L _ _
  map_smul' c f := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    exact map_smul L _ _
def mapCLM (L : F →L[ℝ] G) : q1 X F α →L[ℝ] q1 X G α :=
  (q1.qq4009 L).mkContinuous ‖L‖ (q1.norm_map_le L)
@[simp] theorem qq5984 (L : F →L[ℝ] G) (f : q1 X F α) (x : X) :
    q1.value (q1.mapCLM L f) x = L (q1.value f x) := rfl
end KAJ.q1
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI KAJ
def qq4010 {m s : ℕ} :
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) →ₗ[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toFun D := fun i j ↦ D (qd i) (qd j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def qq4011 {m s : ℕ} :
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toLinearMap := qq4010
  cont := by
    change Continuous (fun D : q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ ↦
      fun i j ↦ D (qd i) (qd j))
    fun_prop
def q1P {m s : ℕ} (e : Fin s → Q) :
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m) (Fin m) Q :=
  (qd3 e).comp qq4011
end KAG
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
open KAG
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
omit [NormedSpace ℝ E] in
theorem qDE (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ qc f x) := by
  by_cases hx : x ∈ K
  · simp only [q1b _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ qc f x) = fun _ ↦ 0 := by
      funext f
      simp [qc, KAG.q5y, hx]
    rw [heq]
    exact continuous_const
def qsM (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := {f | KAG.q6 e b (qc f)}
  zero_mem' := by
    change KAG.q6 e b (qc (0 : K →ᵇ ℝ))
    rw [qCr]
    intro x l
    rfl
  add_mem' := by
    intro f g hf hg
    change KAG.q6 e b (qc (f + g))
    rw [qfW]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change KAG.q6 e b (qc (c • f))
    rw [qCs]
    exact hf.smul c
omit [Fintype ι] in
theorem qsN (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (qsM (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    qc f (e.symm ((e x).1 + (l : P), (e x).2)) = qc f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (qDE _) (qDE x)
def q7N (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (q1 K ℝ α) :=
  (qsM e b).comap KAJ.q1.q4H.toLinearMap
omit [Fintype ι] in
theorem qq4175 (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (q7N (K := K) (α := α) e b : Set (q1 K ℝ α)) :=
  (qsN e b).preimage KAJ.q1.q4H.continuous
abbrev q2L (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(q7N (K := K) (α := α) e b)
instance (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (q2L (K := K) (α := α) e b) :=
  (qq4175 (K := K) (α := α) e b).isComplete.completeSpace_coe
namespace q2
def q2a (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule ℝ (q2 (F := ℝ) hΩK α) :=
  q2.qsg ⊓ (qsM e b).comap q2.q4H.toLinearMap
omit [Fintype ι] in
theorem qDF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (q2.q2a (hΩK := hΩK) (α := α) e b : Set (q2 (F := ℝ) hΩK α)) :=
  q2.qCB.inter ((qsN e b).preimage q2.q4H.continuous)
abbrev qn (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(q2.q2a (hΩK := hΩK) (α := α) e b)
instance [Fact (IsOpen Ω)] (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (q2.qn (hΩK := hΩK) (α := α) e b) :=
  (q2.qDF (hΩK := hΩK) (α := α) e b).isComplete.completeSpace_coe
end q2
end KAJ
end
end
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace KAE
theorem q9K {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp
end KAE
end
end
section
open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
variable {X F G : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
theorem qdg {f : F → G} (hf : ContDiff ℝ 1 f)
    (hα : 0 ≤ α) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : q1 X F α, ‖a‖ ≤ R →
      ∃ b : q1 X G α,
        (∀ x, q1.value b x = f (q1.value a x)) ∧ ‖b‖ ≤ C * (1 + ‖a‖) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C : ℝ := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) L.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a ha
  have haR (x : X) : q1.value a x ∈ closedBall (0 : F) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (q1.q1r a x).trans ha
  let v : X →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (q1.value a x)) (hf.continuous.comp (q1.value a).continuous) (max M 0)
    (fun x ↦ (hM _ (haR x)).trans (le_max_left _ _))
  have hv (x y : X) : ‖v x - v y‖ ≤ ((L : ℝ) * ‖a‖) * (dist x y) ^ α := by
    calc
      ‖v x - v y‖ = dist (f (q1.value a x)) (f (q1.value a y)) := (dist_eq_norm _ _).symm
      _ ≤ L * dist (q1.value a x) (q1.value a y) := hL.dist_le_mul _ (haR x) _ (haR y)
      _ ≤ L * (‖a‖ * (dist x y) ^ α) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (q1.norm_sub_le a x y) L.coe_nonneg
      _ = _ := by ring
  let b : q1 X G α := q1.ofBounded hα v hv
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  apply q1.q4S hα (mul_nonneg hC (by positivity))
  · intro x
    have hx : ‖q1.value b x‖ ≤ max M 0 := (hM _ (haR x)).trans (le_max_left _ _)
    have hMC : max M 0 ≤ C := le_add_of_nonneg_right L.coe_nonneg
    exact hx.trans (hMC.trans (le_mul_of_one_le_right hC (by linarith [norm_nonneg a])))
  · intro x y
    have hLC : (L : ℝ) ≤ C := le_add_of_nonneg_left (le_max_right _ _)
    have hnorm : (L : ℝ) * ‖a‖ ≤ C * (1 + ‖a‖) :=
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
    exact (hv x y).trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))
end KAJ.q1
end
end
section
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace KAG
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qdh
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end KAG
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace KAJ.q1
variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}
local instance qq5997 : NormedAddCommGroup (G →L[ℝ] H) := inferInstance
local instance qq5998 : NormedSpace ℝ (G →L[ℝ] H) := inferInstance
def bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) : q1 X H α :=
  q1.action hα (q1.map L f) g
@[simp] theorem qEe (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) (x : X) :
    q1.value (q1.bilinear hα L f g) x = L (q1.value f x) (q1.value g x) := rfl
theorem qmJ (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) :
    ‖q1.bilinear hα L f g‖ ≤ (2 * ‖L‖) * ‖f‖ * ‖g‖ := by
  calc
    _ ≤ 2 * ‖q1.map L f‖ * ‖g‖ := q1.q4T hα _ _
    _ ≤ 2 * (‖L‖ * ‖f‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q1.norm_map_le L f) (by norm_num))
        (norm_nonneg g)
    _ = _ := by ring
def qq4284 (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    q1 X F α →ₗ[ℝ] q1 X G α →ₗ[ℝ] q1 X H α where
  toFun f := q1.qCE hα (q1.map L f)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change L (q1.value f x + q1.value g x) (q1.value h x) =
      L (q1.value f x) (q1.value h x) + L (q1.value g x) (q1.value h x)
    rw [map_add]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change L (c • q1.value f x) (q1.value h x) = c • L (q1.value f x) (q1.value h x)
    rw [map_smul]
    rfl
def qj7 (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    q1 X F α →L[ℝ] q1 X G α →L[ℝ] q1 X H α :=
  (q1.qq4284 hα L).mkContinuous₂ (2 * ‖L‖) (q1.qmJ hα L)
@[simp] theorem qq5999 (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) (x : X) :
    q1.value (q1.qj7 hα L f g) x = L (q1.value f x) (q1.value g x) := rfl
end KAJ.q1
end
end
section
open Set Filter
open scoped Topology ComplexOrder
noncomputable section
namespace KAG
open KAI KAC
theorem qEC {E : Type*} [TopologicalSpace E]
    {r : E → ℝ} (hr : Continuous r) {x : E} (hx : r x < 0) :
    x ∈ interior {y | r y ≤ 0} := by
  apply mem_interior.mpr
  exact ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, isOpen_lt hr continuous_const, hx⟩
theorem qt6 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    {x | r x ≤ 0} ⊆ closure (interior {x | r x ≤ 0}) := by
  intro x hx
  by_cases hz : r x = 0
  · obtain ⟨v, hv⟩ := qfg (fderiv ℝ r x) (hreg x hz)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by
      simpa using hr.differentiable (by norm_num) x
    have hslope : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ r x v)) := by
      simpa [hz, div_eq_inv_mul] using
        (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
    have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior {x | r x ≤ 0} := by
      filter_upwards [hslope.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht htp
      apply qEC hr.continuous
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    exact mem_closure_of_tendsto hpoint hnear
  · exact subset_closure (qEC hr.continuous (lt_of_le_of_ne hx hz))
theorem qdl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r f g : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ interior {x | r x ≤ 0}, f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  exact closure_minimal heq (isClosed_eq hf hg) (qt6 hr hreg hx)
end KAG
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAG
theorem q8Y {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {x : E}
    (hx : x ∈ interior {y | r y ≤ 0}) : r x < 0 := by
  have hle : r x ≤ 0 := interior_subset (s := {y | r y ≤ 0}) hx
  by_contra hn
  have hz : r x = 0 := le_antisymm hle (le_of_not_gt hn)
  have hmax : IsLocalMax r x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hz] using hy
  exact hreg x hz hmax.fderiv_eq_zero
end KAG
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def q46 (H : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E (T.comp H).toLinearMap
  map_add' T U := by
    change LinearMap.trace ℝ E
      (T.toLinearMap.comp H.toLinearMap + U.toLinearMap.comp H.toLinearMap) = _
    exact map_add _ _ _
  map_smul' c T := by
    change LinearMap.trace ℝ E (c • T.toLinearMap.comp H.toLinearMap) = _
    exact map_smul _ _ _
theorem qmR (H : E →L[ℝ] E) (u v : E) :
    q46 H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]
def q6v {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))
omit [FiniteDimensional ℝ E] in
theorem qEE {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (q6v b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (q6v b L x) y =
    inner ℝ x (q6v b L y)
  simp only [q6v, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring
theorem qjg {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    q46 H (q6v b L) = L H := by
  conv_rhs => rw [qrI b H]
  simp only [q6v, map_sum, map_smul, map_add,
    qmR, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring
theorem qEF {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (q6v b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := qjg b L (rankOne ℝ v v) hr
  have hc : q46 (rankOne ℝ v v) (q6v b L) =
      q46 (q6v b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((q6v b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (q6v b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, qmR] at h
  exact h
end KAD
end
end
section
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace KAG
open KAI KAC KAD
def qaU {n s : ℕ} :
    (q0 n s →L[ℝ] q0 n s) →ₗ[ℝ]
      Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ where
  toFun H i j := inner ℝ (H (qd i)) (qd j)
  map_add' H K := by
    ext i j
    change inner ℝ ((H + K) (qd i)) (qd j) =
      inner ℝ (H (qd i)) (qd j) +
        inner ℝ (K (qd i)) (qd j)
    simp only [add_apply, inner_add_left]
  map_smul' c H := by
    ext i j
    change inner ℝ ((c • H) (qd i)) (qd j) =
      c * inner ℝ (H (qd i)) (qd j)
    simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
theorem qjh {n s : ℕ}
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f) (x : q0 n s) :
    qaU (fderiv ℝ (gradient f) x) = qT f x := by
  ext i j
  exact KAD.q8Q hf x (qd i) (qd j)
end KAG
end
end
section
open Set Module
noncomputable section
namespace KAG
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q1a (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x
theorem q7n {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) (t : ℝ) :
    ContDiff ℝ 2 (q1a F₀ F₁ t) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
end KAG
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI KAC
theorem qq4401 {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : q0 n s → ℝ} (hψ : ContDiff ℝ 4 ψ) :
    ContDiff ℝ 2 (q4 e ψ) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hH : ContDiff ℝ 2 (qT ψ) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (qd3 e).contDiff.comp hH
def q7o {n : ℕ} (B₀ r : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAC.qa n (q4 KAI.q3 (fun y ↦ B₀ y + r y) x)
theorem qmZ {n : ℕ} {B₀ r : q0 n 4 → ℝ}
    (hB : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) {x : q0 n 4}
    (hbase : (KAC.q8 (q4 KAI.q3 B₀ x)).PosSemidef)
    (hconvex : (KAC.q8 (q4 KAI.q3 r x)).PosDef) :
    0 < q7o B₀ r x := by
  apply KAC.q58
  have hadd := q5J KAI.q3 hB hr (1 : ℝ) x
  simp only [one_smul] at hadd
  rw [hadd, KAC.q5Y]
  exact Matrix.PosDef.posSemidef_add hbase hconvex
theorem qth {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {B₀ r : q0 n 4 → ℝ}
    (hB : q6 e lat B₀) (hr : q6 e lat r) :
    q6 e lat (q7o B₀ r) :=
  ((hB.add hr).q4 KAI.q3).comp (KAC.qa n)
end KAG
end
end
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace KAG
open KAI KAC
structure qR {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : q0 n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : q0 n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : q6 e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (KAC.q8 (q4 KAI.q3 (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    KAC.qa n (q4 KAI.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x
end KAG
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def qP (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)
theorem qFc (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (qP T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm
end KAD
end
end
section
noncomputable section
namespace KAD
open Filter
open scoped Topology
theorem q8Z
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem q6w {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] in
theorem qjm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    q8Z L.contDiff.contDiffAt hg v w
theorem qeI {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [q6w hcomp,
    ContinuousLinearMap.adjoint_inner_left, q6w hu,
    q6w hlin,
    qjm _ hg]
  exact q8Z hu hg v w
theorem qq4436 (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    qp A (fun y => u (g y)) x =
      qp (fun _ => qP (fderiv ℝ g x) (A x)) u (g x) +
      qp A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold qp
  rw [qeI hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qq4437 {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
theorem qto (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [q6w hk, qjm L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (qq4437 x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qn7 (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]
theorem qn8 {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply qn7
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he
theorem qq4439 (D J A : E →L[ℝ] E) :
    qP D (qP J A) =
      qP (D.comp J) A := by
  ext v
  simp [qP, ContinuousLinearMap.adjoint_comp]
theorem qq4440 (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    qP D (qP J A) = A := by
  rw [qq4439, hDJ]
  simp [qP, ContinuousLinearMap.adjoint_id]
theorem qFf (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    qp (fun z => qP (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    qp A u (F y) +
      qp (fun z => qP (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [qq4436 _ hu hF]
  rw [qq4440 _ _ _
    (qn8 hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl
end KAD
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace KAE
def q1j {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
end KAE
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI KAE
theorem q7O {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← KAE.q9K _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    KAE.q9K _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]
def q9O {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
@[simp] theorem qq6035 {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : EuclideanSpace ℝ I) :
    q9O e.symm (q9O e x) = x := by
  have he : q9O e.symm = (q9O e).symm := by
    exact (LinearIsometryEquiv.piLpCongrLeft_symm e).symm
  rw [he, LinearIsometryEquiv.symm_apply_apply]
@[simp] theorem qq4457 {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I) (c : ℝ) :
    q9O e (EuclideanSpace.single i c) = EuclideanSpace.single (e i) c :=
  EuclideanSpace.piLpCongrLeft_single e i c
def q3f {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
end KAG
end
end
section
noncomputable section
open scoped BoundedContinuousFunction
namespace KAE
open KAJ
variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
def qq4460 (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : KAJ.q1 Y F α) : KAJ.q1 X F α :=
  KAJ.q1.ofBounded hα ((KAJ.q1.value f).compContinuous ⟨g, hg.continuous⟩)
    (fun x y => by
      change ‖KAJ.q1.value f (g x) - KAJ.q1.value f (g y)‖ ≤ ‖f‖ * (dist x y) ^ α
      rw [← hg.dist_eq x y]
      exact KAJ.q1.norm_sub_le f (g x) (g y))
def qdn (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g) :
    KAJ.q1 Y F α →L[ℝ] KAJ.q1 X F α :=
  LinearMap.mkContinuous {
    toFun := qq4460 hα g hg
    map_add' := by
      intro f f'
      apply KAJ.q1.q2D
      ext x
      rfl
    map_smul' := by
      intro c f
      apply KAJ.q1.q2D
      ext x
      rfl } 1 (by
    intro f
    simp only [one_mul]
    apply KAJ.q1.q4S hα (norm_nonneg f)
    · intro x
      exact KAJ.q1.q1r f (g x)
    · intro x y
      change ‖KAJ.q1.value f (g x) - KAJ.q1.value f (g y)‖ ≤ _
      simpa only [hg.dist_eq] using KAJ.q1.norm_sub_le f (g x) (g y))
@[simp] theorem qq6040 (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : KAJ.q1 Y F α) (x : X) :
    KAJ.q1.value (qdn hα g hg f) x = KAJ.q1.value f (g x) := rfl
theorem qgf (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : KAJ.q1 Y F α) : ‖qdn hα g hg f‖ ≤ ‖f‖ := by
  apply KAJ.q1.q4S hα (norm_nonneg f)
  · intro x
    exact KAJ.q1.q1r f (g x)
  · intro x y
    change ‖KAJ.q1.value f (g x) - KAJ.q1.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using KAJ.q1.norm_sub_le f (g x) (g y)
end KAE
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace KAE
theorem qtv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
end KAE
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace KAE
open KAJ
def qFr (m : ℕ) (α R : ℝ) :
    Submodule ℝ (KAJ.q1 (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → KAJ.q1.value f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]
abbrev q5i (m : ℕ) (α R : ℝ) := ↥(qFr m α R)
instance qq6045 (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (q5i m α R) := inferInstance
instance qq6046 (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (q5i m α R) := inferInstance
theorem qq4461 (m : ℕ) (α R : ℝ) :
    IsClosed (qFr m α R : Set (KAJ.q1 (EuclideanSpace ℝ (Fin m)) ℝ α)) := by
  change IsClosed {f : KAJ.q1 (EuclideanSpace ℝ (Fin m)) ℝ α |
    ∀ x, x ∉ closedBall 0 R → KAJ.q1.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_eq ((KAJ.qeu x).continuous.comp KAJ.q1.q4H.continuous) continuous_const
instance (m : ℕ) (α R : ℝ) : CompleteSpace (q5i m α R) :=
  (qq4461 m α R).isComplete.completeSpace_coe
namespace q5i
variable {m : ℕ} {α R : ℝ}
def value (f : q5i m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  KAJ.q1.value f.val
theorem continuous (f : q5i m α R) : Continuous (q5i.value f) :=
  (KAJ.q1.value f.val).continuous
theorem q1r (f : q5i m α R) (x) : |q5i.value f x| ≤ ‖f‖ :=
  KAJ.q1.q1r f.val x
@[simp] theorem qfV (f g : q5i m α R) : q5i.value (f + g) = q5i.value f + q5i.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : q5i m α R) : q5i.value (c • f) = c • q5i.value f := rfl
end q5i
abbrev qaY (m : ℕ) (α : ℝ) :=
  KAJ.q2 (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α
instance qq6047 (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (qaY m α) := inferInstance
instance qq6048 (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (qaY m α) := inferInstance
end KAE
end
end
section
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace KAE
open KAJ
abbrev q8l (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
instance qq6049 (m : ℕ) : NormedAddCommGroup (q8l m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
instance qq6050 (m : ℕ) : NormedSpace ℝ (q8l m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
instance qq6051 (m : ℕ) :
    NormedAddCommGroup (q8l m →L[ℝ] ℝ) := inferInstance
instance qq6052 (m : ℕ) :
    NormedSpace ℝ (q8l m →L[ℝ] ℝ) := inferInstance
end KAE
end
end
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace KAH
variable {m : ℕ}
abbrev q5 (m : ℕ) := Fin (m + 1) → ℝ
abbrev qb (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
def ql (u : q5 m → ℝ) (x : q5 m) : qb m :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ u x (Pi.single i 1))
@[simp] theorem q8m (u : q5 m → ℝ) (x : q5 m)
    (i : Fin (m + 1)) : ql u x i = fderiv ℝ u x (Pi.single i 1) := rfl
theorem q1L {u : q5 m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (ql u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ KAB.q3M hu (Pi.single i 1))
end KAH
end
end
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace KAA
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
open KAH
variable {m : ℕ}
theorem q4W {u : KAH.q5 m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (KAH.ql u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (KAH.q5 m →L[ℝ] ℝ) → KAH.qb m :=
    fun L ↦ WithLp.toLp 2 (fun i ↦ L (Pi.single i 1))
  have ht : T 0 = 0 := by ext i; simp [T]
  exact hd.comp_left ht
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ}
abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (KAH.q5 m)) ×
    Lp (KAH.qb m) 2 (volume : Measure (KAH.q5 m))
def q1B (u : KAH.q5 m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : H1Pair m :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hs).toLp u,
    ((KAH.q1L (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (q4W hs)).toLp (KAH.ql u)⟩
def q7p (Ω : Set (KAH.q5 m)) : Set (H1Pair m) :=
  {p | ∃ (u : KAH.q5 m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ q1B u hu hs = p}
def H1Zero (Ω : Set (KAH.q5 m)) : Set (H1Pair m) := closure (q7p Ω)
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace KAA
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)
def qz (Ω : Set X) (v : X) (u g : X → E) : Prop :=
  ∀ φ : X → E, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)
omit [BorelSpace X] [SecondCountableTopology X] in
theorem qz.q4x
    {Ω : Set X} {v : X} {u g u' g' : X → E}
    (hg : qz μ Ω v u g)
    (hu : ∀ᵐ x ∂μ, x ∈ Ω → u x = u' x)
    (hh : ∀ᵐ x ∂μ, x ∈ Ω → g x = g' x) :
    qz μ Ω v u' g' := by
  intro φ hφ hs hsub
  have hl : (∫ x, inner ℝ (g x) (φ x) ∂μ) = ∫ x, inner ℝ (g' x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hr : (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) =
      ∫ x, inner ℝ (u' x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hd : fderiv ℝ φ x = 0 := by
        by_contra hd
        exact hxs ((support_fderiv_subset ℝ) hd)
      simp [hd]
  rw [← hl, ← hr]
  exact hg φ hφ hs hsub
variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace KAA
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
omit [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace E] in
theorem q7R (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (u : Lp E 2 μ) {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (u x) (φ x)) μ := by
  have hp : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hs
  apply (L2.integrable_inner (𝕜 := ℝ) u (hp.toLp φ)).congr
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace KAA
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]
omit [SecondCountableTopology X] [CompleteSpace E] in
theorem qz.add_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : qz μ Ω v u g)
    (hw : qz μ Ω v w z) :
    qz μ Ω v (u + w : Lp E 2 μ) (g + z : Lp E 2 μ) := by
  have hraw : qz μ Ω v
      (fun x ↦ u x + w x) (fun x ↦ g x + z x) := by
    intro φ hφ hs hsub
    have hD : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDs := hs.fderiv_apply ℝ v
    have hi1 := q7R μ g hφ.continuous hs
    have hi2 := q7R μ z hφ.continuous hs
    have hi3 := q7R μ u hD hDs
    have hi4 := q7R μ w hD hDs
    simp_rw [inner_add_left]
    rw [integral_add hi1 hi2, integral_add hi3 hi4, hu φ hφ hs hsub, hw φ hφ hs hsub]
    ring
  apply KAA.qz.q4x μ hraw
  · filter_upwards [Lp.coeFn_add u w] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_add g z] with x hx
    exact fun _ ↦ hx.symm
omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
theorem qz.qq4555 (Ω : Set X) (v : X) :
    qz μ Ω v (0 : Lp E 2 μ) (0 : Lp E 2 μ) := by
  have hz : qz μ Ω v (fun _ : X ↦ (0 : E)) (fun _ ↦ 0) := by
    intro φ hφ hs hsub
    simp
  apply KAA.qz.q4x μ hz
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace KAA
open KAH
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def q1m (Ω : Set (KAH.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAH.q5 m)) → Prop
  | 0, _ => True
  | k + 1, u => ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAH.q5 m)),
      qz volume Ω (Pi.single i 1) u g ∧ q1m Ω k g
def q90 (Ω : Set (KAH.q5 m)) : ℕ → H1Pair m → Prop
  | 0, _ => True
  | k + 1, p => ∀ i : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      qz volume Ω (Pi.single i 1) p.1 q.1 ∧
      qz volume Ω (Pi.single i 1) p.2 q.2 ∧ q90 Ω k q
omit [CompleteSpace E] in
theorem q1m.add {Ω : Set (KAH.q5 m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (KAH.q5 m))}
    (hu : q1m Ω k u) (hw : q1m Ω k w) :
    q1m Ω k (u + w) := by
  induction k generalizing u w with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    obtain ⟨z, he, hz⟩ := hw i
    exact ⟨g + z, hd.add_Lp volume he, ih hg hz⟩
omit [CompleteSpace E] in
theorem q1m.zero (Ω : Set (KAH.q5 m)) (k : ℕ) :
    q1m Ω k (0 : Lp E 2 (volume : Measure (KAH.q5 m))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    intro i
    exact ⟨0, KAA.qz.qq4555 volume Ω (Pi.single i 1), ih⟩
theorem q90.value {Ω : Set (KAH.q5 m)} {k : ℕ} {p : H1Pair m}
    (hp : q90 Ω k p) : q1m Ω k p.1 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, hdv, -, hr⟩ := hp i
    exact ⟨q.1, hdv, ih hr⟩
end KAA
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q4m (f : KAH.q5 m → E) (i : Fin (m + 1)) : KAH.q5 m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)
def q6y : List (Fin (m + 1)) →
    (KAH.q5 m → E) → KAH.q5 m → E
  | [], f => f
  | i :: α, f => q4m (q6y α f) i
theorem qjF {f : KAH.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin (m + 1)) : ContDiff ℝ ∞ (q4m f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
theorem qnw {f : KAH.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (α : List (Fin (m + 1))) :
    ContDiff ℝ ∞ (q6y α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact qjF ih i
def q3p (f : KAH.q5 m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖q6y α f x‖ ≤ C
theorem qq4604 {f g : KAH.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : List (Fin (m + 1))) :
    q6y α (f + g) =
      q6y α f + q6y α g := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [q6y, ih]
    funext x
    exact congrArg (fun L ↦ L (Pi.single i 1))
      (((qnw hf α).differentiable (by simp) x).hasFDerivAt.add
        ((qnw hg α).differentiable (by simp) x).hasFDerivAt).fderiv
theorem q3p.add {f g : KAH.q5 m → E}
    (hf : q3p f) (hg : q3p g) : q3p (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  obtain ⟨D, hD⟩ := hg.2 α
  refine ⟨C + D, ?_⟩
  intro x
  rw [qq4604 hf.1 hg.1]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q7r (K : Set (KAH.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAH.q5 m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAH.q5 m)),
        qz volume univ (Pi.single i 1) u g ∧
          q7r K k g
omit [CompleteSpace E] in
theorem q7r.support {K : Set (KAH.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAH.q5 m))} (hu : q7r K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem q7r.add {K : Set (KAH.q5 m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (KAH.q5 m))}
    (hu : q7r K k u) (hv : q7r K k v) :
    q7r K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace KAA
open KAH
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q1X (Ω : Set (KAH.q5 m)) (k : ℕ)
    (u : KAH.q5 m → E) : Prop :=
  ∃ U : Lp E 2 (volume : Measure (KAH.q5 m)),
    (∀ᵐ x ∂volume, x ∈ Ω → u x = U x) ∧ q1m Ω k U
omit [CompleteSpace E] in
theorem q1X.add {Ω : Set (KAH.q5 m)} {k : ℕ}
    {u v : KAH.q5 m → E} (hu : q1X Ω k u)
    (hv : q1X Ω k v) : q1X Ω k (fun x => u x + v x) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨V, hV, hs⟩ := hv
  refine ⟨U + V, ?_, hr.add hs⟩
  filter_upwards [hU, hV, Lp.coeFn_add U V] with x hx hy hz
  exact fun hxs => by rw [hx hxs, hy hxs, hz]; rfl
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q7s (Ω K : Set (KAH.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAH.q5 m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAH.q5 m)),
        qz volume Ω (Pi.single i 1) u g ∧
          q7s Ω K k g
omit [CompleteSpace E] in
theorem q7s.support {Ω K : Set (KAH.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAH.q5 m))} (hu : q7s Ω K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem q7s.add {Ω K : Set (KAH.q5 m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (KAH.q5 m))}
    (hu : q7s Ω K k u) (hv : q7s Ω K k v) :
    q7s Ω K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩
end KAA
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ
theorem qq4786 {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith
namespace q1
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem qHq (f : q1 X F α) :
    ∀ x y, ‖q1.value f x - q1.value f y‖ ≤
      Real.sqrt (2 * ‖q1.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply qq4786 (q1.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (q1.value f).norm_coe_le_norm x
    have hy := (q1.value f).norm_coe_le_norm y
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  · exact q1.norm_sub_le f
def q2u (hα : 0 ≤ α) (f : q1 X F α) : q1 X F (α / 2) :=
  q1.ofBounded (by positivity) (q1.value f) (q1.qHq f)
@[simp] theorem qu6 (hα : 0 ≤ α) (f : q1 X F α) :
    q1.value (q1.q2u hα f) = q1.value f := rfl
theorem qHr (hα : 0 ≤ α) (f : q1 X F α) :
    ‖q1.q2u hα f‖ ≤ max ‖q1.value f‖ (Real.sqrt (2 * ‖q1.value f‖ * ‖f‖)) :=
  q1.q5g (by positivity) _ (Real.sqrt_nonneg _) (q1.qHq f)
theorem qeP (hα : 0 ≤ α) (f : q1 X F α) :
    ‖q1.q2u hα f‖ ≤ 2 * ‖f‖ := by
  apply (q1.qHr hα f).trans
  apply max_le
  · linarith [q1.qiD f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [q1.qiD f, norm_nonneg f]
end q1
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
def q2u (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2 (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, KAJ.q1.q2u hα u.val.2.2), u.property⟩
@[simp] theorem qu6 (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2.value (q2.q2u hα u) = q2.value u := rfl
@[simp] theorem qHu (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2.qs (q2.q2u hα u) = q2.qs u := rfl
@[simp] theorem qu7 (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2.qt (q2.q2u hα u) = q2.qt u := rfl
theorem qeP (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    ‖q2.q2u hα u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖KAJ.q1.q2u hα u.val.2.2‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact (q2.q1r u).trans (by linarith [norm_nonneg u])
  · exact (q2.q74 u).trans (by linarith [norm_nonneg u])
  · exact (KAJ.q1.qeP hα u.val.2.2).trans
      (mul_le_mul_of_nonneg_left (q2.qaJ u) (by norm_num))
end KAJ.q2
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace KAD
theorem qq4793
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 3 f (g x)) (hg : ContDiffAt ℝ 3 g x) (q v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x q v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)
        (fderiv ℝ g x q) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ (fderiv ℝ g) x q v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x v) (fderiv ℝ (fderiv ℝ g) x q w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x q) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x q v w) := by
  have hfd : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf₁ : ContDiffAt ℝ 2 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have ha := (hf₂.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd.hasFDerivAt
  have hb := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hc := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd.hasFDerivAt
  have he := ((hg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hright := ((ha.clm_apply hb).clm_apply hc).add (hd.clm_apply he)
  have hfg : ContDiffAt ℝ 3 (fun y => f (g y)) x := hf.comp x hg
  have hfg₁ : ContDiffAt ℝ 2 (fderiv ℝ (fun y => f (g y))) x :=
    hfg.fderiv_right (by norm_num)
  have hfg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hfg₁.fderiv_right (by norm_num)
  have hleft := ((hfg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fun z => f (g z))) y v w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ g) y v w)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))]
      with y hgy hfy
    exact q8Z (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hval := congrArg (fun L => L q) hder
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, zero_add,
    add_zero, add_assoc, add_left_comm, add_comm] using hval
end KAD
end
end
section
noncomputable section
namespace KAD
open KAG InnerProductSpace
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def qh (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
theorem q3q {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (qh u T) :=
  (hu.fderiv_right hmn).clm_apply hT
theorem qu8 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    KAG.qe (qh u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold KAG.qe qh
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl
theorem qgq {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (qh u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (qh u T) := q3q hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : KAG.qe (qh u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (qu8 hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← KAG.q4N hf v w x, hfirst]
  unfold KAG.qe
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]
end Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def qjN (A : E → E →L[ℝ] E) (P : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ P) x (A x (stdOrthonormalBasis ℝ E i))
    (stdOrthonormalBasis ℝ E i)
theorem qq4795 (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    qp A (fun y => L (P y)) x = L (qjN A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [qjN, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, q6w hLP, qjm L hP]
def q5W (A : E → E →L[ℝ] E) (G P : E → E) (y : E) : E :=
  fderiv ℝ P (G y) (qjN
    (fun z => qP (fderiv ℝ P (G z)) (A (G z))) G y)
theorem qu9
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    qp (fun z => qP (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = qp A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (q5W A G P y) := by
  rw [qFf A hP hG hu hinv,
    qq4795 _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, q5W]
  have hJ := qn8 hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (qjN
    (fun z => qP (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm
end KAD
end
end
section
noncomputable section
namespace KAD
open KAJ InnerProductSpace
variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
def q1M (A : KAJ.q1 X (E →L[ℝ] F) α) (v : E) : KAJ.q1 X F α :=
  KAJ.q1.map (ContinuousLinearMap.apply ℝ F v) A
omit [FiniteDimensional ℝ E] in
@[simp] theorem qjO (A : KAJ.q1 X (E →L[ℝ] F) α) (v : E) (x : X) :
    KAJ.q1.value (q1M A v) x = KAJ.q1.value A x v := rfl
omit [FiniteDimensional ℝ E] in
theorem q3U (A : KAJ.q1 X (E →L[ℝ] F) α) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖q1M A v‖ ≤ ‖A‖ := by
  have hb : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L])
  exact (KAJ.q1.norm_map_le _ A).trans (by nlinarith [norm_nonneg A])
section Commutator
local instance qq6059 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6060 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6061 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6062 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6063 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq6064 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq6065 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6066 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
end Commutator
end KAD
end
end
section
noncomputable section
namespace KAD
open KAJ
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance qq6067 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6068 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6069 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6070 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6071 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6072 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6073 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq6074 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq6075 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6076 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6077 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6078 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
def qHw (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w : E) : KAJ.q1 X ℝ α :=
  KAJ.q1.action hα (KAJ.q1.action hα (KAJ.q1.action hα T
    (q1M J q)) (q1M J v)) (q1M J w) +
  KAJ.q1.action hα (KAJ.q1.action hα H (q1M (q1M K q) v))
    (q1M J w) +
  KAJ.q1.action hα (KAJ.q1.action hα H (q1M J v))
    (q1M (q1M K q) w) +
  KAJ.q1.action hα (KAJ.q1.action hα H (q1M J q))
    (q1M (q1M K v) w) +
  KAJ.q1.action hα D (q1M (q1M (q1M L q) v) w)
omit [FiniteDimensional ℝ E] in
theorem qq4800 (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {q v w : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖qHw hα D H T J K L q v w‖ ≤
      8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖ := by
  have hpair (a b : KAJ.q1 X E α) :
      ‖KAJ.q1.action hα (KAJ.q1.action hα H a) b‖ ≤ 4*‖H‖*‖a‖*‖b‖ := by
    apply (KAJ.q1.q4T hα _ _).trans
    calc
      _ ≤ 2*(2*‖H‖*‖a‖)*‖b‖ := by
        gcongr
        exact KAJ.q1.q4T hα H a
      _ = _ := by ring
  have htriple (a b c : KAJ.q1 X E α) :
      ‖KAJ.q1.action hα (KAJ.q1.action hα (KAJ.q1.action hα T a) b) c‖ ≤
        8*‖T‖*‖a‖*‖b‖*‖c‖ := by
    apply (KAJ.q1.q4T hα _ _).trans
    calc
      _ ≤ 2*(2*(2*‖T‖*‖a‖)*‖b‖)*‖c‖ := by
        gcongr
        apply (KAJ.q1.q4T hα _ _).trans
        gcongr
        exact KAJ.q1.q4T hα T a
      _ = _ := by ring
  have hKn (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖q1M (q1M K a) b‖ ≤ ‖K‖ :=
    (q3U _ hb).trans (q3U _ ha)
  let a := KAJ.q1.action hα (KAJ.q1.action hα (KAJ.q1.action hα T
    (q1M J q)) (q1M J v)) (q1M J w)
  let b := KAJ.q1.action hα (KAJ.q1.action hα H (q1M (q1M K q) v))
    (q1M J w)
  let c := KAJ.q1.action hα (KAJ.q1.action hα H (q1M J v))
    (q1M (q1M K q) w)
  let d := KAJ.q1.action hα (KAJ.q1.action hα H (q1M J q))
    (q1M (q1M K v) w)
  let e := KAJ.q1.action hα D (q1M (q1M (q1M L q) v) w)
  have ha : ‖a‖ ≤ 8*‖T‖*‖J‖^3 := by
    apply (htriple _ _ _).trans
    calc
      _ ≤ 8*‖T‖*‖J‖*‖J‖*‖J‖ := by
        gcongr
        · exact q3U _ hq
        · exact q3U _ hv
        · exact q3U _ hw
      _ = _ := by ring
  have hb : ‖b‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    gcongr
    · exact hKn q v hq hv
    · exact q3U _ hw
  have hc : ‖c‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact q3U _ hv
        · exact hKn q w hq hw
      _ = _ := by ring
  have hd : ‖d‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact q3U _ hq
        · exact hKn v w hv hw
      _ = _ := by ring
  have he : ‖e‖ ≤ 2*‖D‖*‖L‖ := by
    apply (KAJ.q1.q4T hα _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (q3U _ hw).trans
      ((q3U _ hv).trans (q3U _ hq))
  change ‖a+b+c+d+e‖ ≤ _
  linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d,
    norm_add_le (a+b+c+d) e]
end KAD
end
end
section
noncomputable section
open Set
namespace KAD
open KAG
theorem qdz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) (v w e x : E) :
    fderiv ℝ (fderiv ℝ (KAG.qe u e)) x v w =
      fderiv ℝ (fderiv ℝ (KAG.qe u v)) x w e := by
  have h := KAG.qpz hu v w e x
  rw [KAG.q4N (KAG.q29 hu (m := 2) (by norm_num) e),
    KAG.q4N (KAG.q29 hu (m := 2) (by norm_num) v)] at h
  exact h
variable {I : Type*} [Fintype I] [DecidableEq I]
def q9X (u : EuclideanSpace ℝ I → ℝ) (k i j : I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  if i = k then
    fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single j 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  else
    fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
theorem qq4801 {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (k i j : I) (x : EuclideanSpace ℝ I) :
    fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = q9X u k i j x := by
  by_cases hi : i = k
  · subst i
    simp only [q9X]
    exact (qdz hu (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) x).symm
  · simp only [q9X, if_neg hi]
    exact qdz hu _ _ _ _
omit [Fintype I] in
theorem qnH (k i j : I) (h : (i, j) ≠ (k, k)) :
    (if i = k then j else i) ≠ k := by
  split_ifs with hi
  · intro hj
    exact h (Prod.ext hi hj)
  · exact hi
theorem qq4802 {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (k : I) (x : EuclideanSpace ℝ I) (R : ℝ) (hA : A x k k ≠ 0)
    (heq : KAG.q3f A
      (KAG.qe u (EuclideanSpace.single k 1)) x = R) :
    fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
      (R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * q9X u k p.1 p.2 x) / A x k k := by
  let H := fun p : I × I => A x p.1 p.2 *
    fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
  have hs : (∑ p : I × I, H p) = R := by
    simpa only [H, Fintype.sum_prod_type, KAG.q3f] using heq
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (I × I)) H
    (Finset.mem_univ (k, k))
  have hknown : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k), H p) =
      ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * q9X u k p.1 p.2 x := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [H, qq4801 hu]
  rw [hs, hknown] at hsplit
  apply (eq_div_iff hA).mpr
  dsimp only [H] at hsplit
  nlinarith
end KAD
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAG
open KAI KAC KAD KAJ
def qub {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (q0 n 4 →L[ℝ] q0 n 4) →ₗ[ℝ] ℝ :=
  (KAC.qbm n A).comp
    ((qiG KAI.q3).comp qaU)
def q1c {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q0 n 4 →L[ℝ] q0 n 4 :=
  KAD.q6v (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (qub A)
theorem qnI {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (q1c A).toLinearMap.IsSymmetric := KAD.qEE _ _
theorem qb6 (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (q1c (n := n)) := by
  unfold q1c KAD.q6v
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (KAC.qr n A
      (KAI.qW KAI.q3 (qaU
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((KAC.qhh n k _).div_const 2).smul contDiff_const
theorem quc {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    {f : q0 n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : q0 n 4) :
    KAD.qp (fun y ↦ q1c (A y)) f x = qM A f x := by
  change KAD.q46 (fderiv ℝ (gradient f) x)
    (KAD.q6v _ (qub (A x))) = _
  rw [KAD.qjg _ _ _ (KAD.q8d hf x)]
  change KAC.qr n (A x)
    (KAI.qW KAI.q3 (qaU (fderiv ℝ (gradient f) x))) = _
  rw [qjh hf]
  rfl
end KAG
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction MatrixOrder ComplexOrder
namespace KAJ.q1
variable {X : Type*} [MetricSpace X] {α : ℝ}
theorem qud (hα : 0 ≤ α) (f : q1 X ℝ α)
    {μ : ℝ} (hμ : 0 < μ) (hf : ∀ x, μ ≤ q1.value f x) :
    ∃ g : q1 X ℝ α, (∀ x, q1.value g x = (q1.value f x)⁻¹) ∧
      ‖g‖ ≤ μ⁻¹ + (μ*μ)⁻¹ * ‖f‖ := by
  have hp (x : X) : 0 < q1.value f x := hμ.trans_le (hf x)
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (q1.value f x)⁻¹)
    ((q1.value f).continuous.inv₀ (fun x => (hp x).ne')) μ⁻¹ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x))]
      exact inv_anti₀ hμ (hf x))
  have hg : ∀ x y, ‖g x-g y‖ ≤ ((μ*μ)⁻¹ * ‖f‖) * (dist x y)^α := by
    intro x y
    have hxy : 0 < q1.value f x * q1.value f y := mul_pos (hp x) (hp y)
    have hprod : μ*μ ≤ q1.value f x * q1.value f y := mul_le_mul (hf x) (hf y) hμ.le (hp x).le
    have hi : (q1.value f x)⁻¹-(q1.value f y)⁻¹ =
        (q1.value f y-q1.value f x)/(q1.value f x*q1.value f y) := by
      field_simp [(hp x).ne', (hp y).ne']
    change ‖(q1.value f x)⁻¹-(q1.value f y)⁻¹‖ ≤ _
    rw [hi, norm_div, Real.norm_of_nonneg hxy.le, norm_sub_rev]
    calc
      _ ≤ (‖f‖*(dist x y)^α)/(μ*μ) :=
        div_le_div₀ (by positivity) (q1.norm_sub_le f x y) (mul_pos hμ hμ) hprod
      _ = _ := by ring
  refine ⟨q1.ofBounded hα g hg, fun x => rfl, ?_⟩
  have hgn : ‖g‖ ≤ μ⁻¹ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (inv_nonneg.mpr hμ.le) _
  apply (q1.q5g hα g (by positivity) hg).trans
  exact max_le ((hgn.trans (le_add_of_nonneg_right (by positivity))))
    (le_add_of_nonneg_left (by positivity))
end KAJ.q1
namespace KAG
open KAI KAC KAD KAJ
local instance qq6079 (n : ℕ) :
    NormedAddCommGroup (KAG.q0 n 4 →L[ℝ] KAG.q0 n 4) := inferInstance
local instance qq6080 (n : ℕ) :
    NormedSpace ℝ (KAG.q0 n 4 →L[ℝ] KAG.q0 n 4) := inferInstance
local instance qq6081 (n : ℕ) :
    NormedAddCommGroup ((KAG.q0 n 4 →L[ℝ] KAG.q0 n 4) →L[ℝ]
      (KAG.q0 n 4 →L[ℝ] KAG.q0 n 4)) := inferInstance
local instance qq6082 (n : ℕ) :
    NormedSpace ℝ ((KAG.q0 n 4 →L[ℝ] KAG.q0 n 4) →L[ℝ]
      (KAG.q0 n 4 →L[ℝ] KAG.q0 n 4)) := inferInstance
end KAG
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ KAG
variable {X : Type*} [MetricSpace X] {α : ℝ}
def qnJ (hα : 0 ≤ α) (f g : KAJ.q1 X ℝ α) : KAJ.q1 X ℝ α :=
  KAJ.q1.bilinear hα (ContinuousLinearMap.lsmul ℝ ℝ) f g
@[simp] theorem qq4807 (hα : 0 ≤ α) (f g : KAJ.q1 X ℝ α) (x : X) :
    KAJ.q1.value (qnJ hα f g) x = KAJ.q1.value f x * KAJ.q1.value g x := rfl
theorem qHA (hα : 0 ≤ α) (f g : KAJ.q1 X ℝ α) :
    ‖qnJ hα f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  apply (KAJ.q1.qmJ hα (ContinuousLinearMap.lsmul ℝ ℝ) f g).trans
  gcongr
  simp
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem qHB
    {S : Set (EuclideanSpace ℝ I)} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A T : I × I → KAJ.q1 S ℝ α) (R : KAJ.q1 S ℝ α)
    (hA : ∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2)
    (hT : ∀ p, p ≠ (k,k) → ∀ x : S,
      KAJ.q1.value (T p) x = q9X u k p.1 p.2 x)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, KAG.q3f a
      (KAG.qe u (EuclideanSpace.single k 1)) x = KAJ.q1.value R x) :
    ∃ H : KAJ.q1 S ℝ α,
      (∀ x : S, KAJ.q1.value H x =
        fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∧
      ‖H‖ ≤ 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
        (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖) := by
  obtain ⟨aI, haI, hnI⟩ := KAJ.q1.qud hα (A (k,k)) hμ
    (fun x => by rw [hA]; exact hpos x)
  let U := R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), qnJ hα (A p) (T p)
  have hU : ‖U‖ ≤ ‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => qHA hα (A p) (T p)))
  refine ⟨qnJ hα aI U, ?_, ?_⟩
  · intro x
    have hneq : a x k k ≠ 0 := (hμ.trans_le (hpos x)).ne'
    rw [qq4807, haI, hA, qq4802 hu a k x _ hneq (heq x)]
    have hUv : KAJ.q1.value U x = KAJ.q1.value R x -
        ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k),
          a x p.1 p.2 * q9X u k p.1 p.2 x := by
      change KAJ.q1.q4H U x = _
      simp only [U, map_sub, map_sum, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg₂ (fun a b : ℝ => a*b) (hA p x) (hT p (Finset.mem_erase.mp hp).1 x)
    rw [hUv]
    ring
  · exact (qHA hα aI U).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hnI (by norm_num)) hU (norm_nonneg _)
        (by positivity))
end KAD
end
end
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace KAE
open KAJ
def qeQ {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
@[simp] theorem qq6087 {m : ℕ} (i j : Fin m) (A : Matrix (Fin m) (Fin m) ℝ) :
    qeQ i j A = A i j := rfl
end KAE
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance qq6090 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6091 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6092 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6093 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6094 : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance qq6095 : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance qq6096 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance qq6097 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem qgt (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]
end KAJ
end
end
section
open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace KAG
open KAI KAC KAB KAD
def q1d {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  KAI.q1v KAI.q3 (KAC.q18 n A)
theorem qjP {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    {w : q0 n 4 → ℝ} {x : q0 n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    q3f (fun y ↦ q1d (A y)) w x =
      qM A w x := by
  change (∑ p, ∑ q, KAI.q1v KAI.q3 (KAC.q18 n (A x)) p q *
    qT w x p q) = _
  rw [← KAB.qhc _ KAI.q3 _ (qbl hw)]
  exact KAC.q8z n (A x) _ (q4r KAI.q3 hw)
end KAG
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAG
open KAI KAC KAB KAJ
theorem qdB (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (q1d (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (KAB.qhd KAI.q3 p q).contDiff.comp (KAC.qcp n k)
end KAG
end
end
section
noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace KAF
open KAI KAG
local instance qq6098 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6099 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6100 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6101 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6102 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6103 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qgu {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have he : L x = ∑ i, inner ℝ (b i) x • L (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul]
  rw [he]
  calc
    _ ≤ ∑ i, ‖inner ℝ (b i) x • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) x
    _ = _ := by rw [← Finset.mul_sum]; ring
theorem q95 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (KAG.qe u v)) x := by
  ext i j
  have he : KAG.qe (KAG.qe u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact KAG.q4N (hu.of_le (by norm_num)) i j y
  have ht := KAG.qpz hu v i j x
  rw [he, KAG.q4N (KAG.q29 hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [KAI.qkM hu.contDiffAt v i j] at ht
end KAF
end
end
section
noncomputable section
open Set
namespace KAD
open KAG KAF
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6104 : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6105 : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6106 : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6107 : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem qnL
    (T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ)
    {M : ℝ}
    (h : ∀ i j k, |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)| ≤ M) :
    ‖T‖ ≤ (Fintype.card I : ℝ)^3 * M := by
  calc
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ := by
      simpa only [EuclideanSpace.basisFun_apply] using
        KAF.qgu (EuclideanSpace.basisFun I ℝ) T
    _ ≤ ∑ _i : I, ∑ _j : I, ∑ _k : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := KAF.qgu (EuclideanSpace.basisFun I ℝ) (T (EuclideanSpace.single i 1))
      simp only [EuclideanSpace.basisFun_apply] at h₁
      apply h₁.trans
      apply Finset.sum_le_sum
      intro j _
      have h₂ := KAF.qgu (EuclideanSpace.basisFun I ℝ)
        (T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      simp only [EuclideanSpace.basisFun_apply] at h₂
      apply h₂.trans
      apply Finset.sum_le_sum
      intro k _
      simpa only [EuclideanSpace.basisFun_apply, Real.norm_eq_abs] using h i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
theorem qq4824
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x y : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) y‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
        fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) y
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
      (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x -
      fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) y
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply qnL
  intro i a b
  simp only [sub_apply, KAF.q95 u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [qdz hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm,
          qdz hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) y |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [qdz hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x,
        qdz hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) y]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)
theorem qq4825
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply qnL
  intro i a b
  simp only [KAF.q95 u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [qdz hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [qdz hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)
end KAD
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAD
open KAJ
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6108 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6109 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6110 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6111 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6112 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6113 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6114 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6115 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6116 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6117 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6118 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6119 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
theorem qq4826 {S : Set (EuclideanSpace ℝ I)} {α C : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (t : S → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → KAJ.q1 S ℝ α)
    (hRn : ∀ i j k, ‖R i j k‖ ≤ C)
    (hRv : ∀ i j k (x : S), KAJ.q1.value (R i j k) x =
      t x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :
    ∃ P : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x, KAJ.q1.value P x = t x) ∧ ‖P‖ ≤ (Fintype.card I : ℝ)^3*C := by
  let N := (Fintype.card I : ℝ)^3*C
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply qnL
    intro i j k
    rw [← hRv i j k x, ← Real.norm_eq_abs]
    exact (KAJ.q1.q1r _ _).trans (hRn i j k)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^3*(C*dist x y^α) := by
        apply qnL
        intro i j k
        simp only [sub_apply]
        rw [← hRv i j k x, ← hRv i j k y, ← Real.norm_eq_abs]
        exact (KAJ.q1.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k) (Real.rpow_nonneg dist_nonneg α))
      _ = N*dist x y^α := by dsimp only [N]; ring
  let P : S →ᵇ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨KAJ.q1.ofBounded hα P hh, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα P hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN hn) le_rfl)
theorem qq4827 {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ 8*c*d^3 + 12*b*e*d + 2*a*f := by positivity
theorem qHF {d D H T J K L A B R S : ℝ}
    (hd : 0 ≤ d) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hD : D ≤ A*R) (hH : H ≤ B*R) (hT : T ≤ B*S) :
    d*(8*T*J^3+12*H*K*J+2*D*L) ≤
      (d*(8*B*J^3+12*B*K*J+2*A*L)+1)*(R+S) := by
  calc
    _ ≤ d*(8*(B*(R+S))*J^3+12*(B*(R+S))*K*J+2*(A*(R+S))*L) := by
      gcongr
      · exact hT.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      · exact hH.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      · exact hD.trans (mul_le_mul_of_nonneg_left (by linarith) hA)
    _ ≤ _ := by nlinarith
omit [DecidableEq I] in
theorem qHG {u : (EuclideanSpace ℝ I) → ℝ} {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)}
    (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  exact h₂.continuous_fderiv one_ne_zero
def qug {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) : KAJ.q1 S ℝ α :=
  qHw (X := S) (E := (EuclideanSpace ℝ I)) hα D H T J K L
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
theorem qq4828 {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) :
    ‖qug hα D H T J K L i j k‖ ≤
      8*‖T‖*‖J‖^3+12*‖H‖*‖K‖*‖J‖+2*‖D‖*‖L‖ :=
  qq4800 (X := S) (E := (EuclideanSpace ℝ I)) hα D H T J K L
    (by simp) (by simp) (by simp)
theorem qq4829 {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) (x : S) :
    KAJ.q1.value (qug hα D H T J K L i j k) x =
      KAJ.q1.value T x (KAJ.q1.value J x (EuclideanSpace.single i 1))
        (KAJ.q1.value J x (EuclideanSpace.single j 1)) (KAJ.q1.value J x (EuclideanSpace.single k 1)) +
      KAJ.q1.value H x (KAJ.q1.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (KAJ.q1.value J x (EuclideanSpace.single k 1)) +
      KAJ.q1.value H x (KAJ.q1.value J x (EuclideanSpace.single j 1))
        (KAJ.q1.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) +
      KAJ.q1.value H x (KAJ.q1.value J x (EuclideanSpace.single i 1))
        (KAJ.q1.value K x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) +
      KAJ.q1.value D x (KAJ.q1.value L x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) := rfl
theorem qq4830 {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (t : S → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) (ht : Continuous t)
    (D : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (heq : ∀ (x : S) (q v w : (EuclideanSpace ℝ I)), t x q v w =
      KAJ.q1.value T x (KAJ.q1.value J x q) (KAJ.q1.value J x v) (KAJ.q1.value J x w) +
      KAJ.q1.value H x (KAJ.q1.value K x q v) (KAJ.q1.value J x w) +
      KAJ.q1.value H x (KAJ.q1.value J x v) (KAJ.q1.value K x q w) +
      KAJ.q1.value H x (KAJ.q1.value J x q) (KAJ.q1.value K x v w) +
      KAJ.q1.value D x (KAJ.q1.value L x q v w)) :
    ∃ P : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : S, KAJ.q1.value P x = t x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  let C := 8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖
  have hC : 0 ≤ C := qq4827
    (norm_nonneg D) (norm_nonneg H) (norm_nonneg T) (norm_nonneg J) (norm_nonneg K) (norm_nonneg L)
  let R : I → I → I → KAJ.q1 S ℝ α := qug hα D H T J K L
  have hRn (i j k : I) : ‖R i j k‖ ≤ C :=
    qq4828 hα D H T J K L i j k
  have hRv (i j k : I) (x : S) : KAJ.q1.value (R i j k) x =
      t x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
    exact (qq4829 hα D H T J K L i j k x).trans
      (heq x _ _ _).symm
  exact qq4826 (I := I) hα hC t ht R hRn hRv
theorem qHH {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : (EuclideanSpace ℝ I) → ℝ} {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G)
    (D : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (hD : ∀ x : S, KAJ.q1.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, KAJ.q1.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hJ : ∀ x : S, KAJ.q1.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, KAJ.q1.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, KAJ.q1.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) :
    ∃ P : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : S, KAJ.q1.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  apply qq4830 hα _
    ((qHG hu hG).comp continuous_subtype_val) D H T J K L
  intro x q v w
  rw [hD, hH, hT, hJ, hK, hL]
  exact qq4793 hu.contDiffAt hG.contDiffAt q v w
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4831 {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ y ∈ S, HasFDerivAt f (D y) y) {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt f (D x) (closure S) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hS
    (fun y hy => (hf y hy).mono subset_closure)
  apply ((hD x hx).mono subset_closure).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).fderiv.symm
end KAD
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6120 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6121 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
end KAJ.q2
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6122 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6123 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6124 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6125 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qHI (U : q2 (F := F) hΩK α) :
    ‖q2.qt U‖ ≤ ‖U‖ :=
  (KAJ.q1.qiD _).trans ((le_max_right _ _).trans (le_max_right _ _))
set_option maxHeartbeats 2400000 in
theorem qq4832 (U : q2 (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt (fun y => qc (q2.qs U) (G y))
      ((qc (q2.qt U) (G x)).comp (fderiv ℝ G x))
      (closure S) x := by
  apply KAD.qq4831 hS hconv
    ((q3T (q2.qs U)).comp
      hG.continuous.continuousOn hGK)
    (D := fun y => (qc (q2.qt U) (G y)).comp (fderiv ℝ G y))
  · exact ((q3T (q2.qt U)).comp
      hG.continuous.continuousOn hGK).clm_comp (hG.continuous_fderiv one_ne_zero).continuousOn
  · intro y hy
    exact (U.qd5 (hGΩ hy)).comp y
      (hG.differentiable one_ne_zero y).hasFDerivAt
  · exact hx
theorem qHJ (U : q2 (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (_ : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    {x y : E} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ‖q2.qs U ⟨G x, hGK hx⟩ - q2.qs U ⟨G y, hGK hy⟩‖ ≤
      L * ‖U‖ * ‖x-y‖ := by
  have hb : ∀ z ∈ closure S,
      ‖(qc (q2.qt U) (G z)).comp (fderiv ℝ G z)‖ ≤ L * ‖U‖ := by
    intro z hz
    rw [q1b _ (hGK hz)]
    calc
      _ ≤ ‖q2.qt U ⟨G z, hGK hz⟩‖ * ‖fderiv ℝ G z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * L := mul_le_mul
        (((q2.qt U).norm_coe_le_norm _).trans U.qHI)
        (hDG z hz) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hh := hconv.closure.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => U.qq4832 hS hconv hG hGK hGΩ hz) hb hy hx
  simpa only [q1b _ (hGK hx),
    q1b _ (hGK hy)] using hh
theorem quh (U : q2 (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1) :
    ∃ D : q1 (closure S) (E →L[ℝ] F) α,
      (∀ x, KAJ.q1.value D x = q2.qs U ⟨G x, hGK x.property⟩) ∧
      ‖D‖ ≤ max 1 L * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => q2.qs U ⟨G x, hGK x.property⟩)
      ((q2.qs U).continuous.comp
        ((hG.continuous.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((q2.qs U).norm_coe_le_norm _).trans U.q74)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L*‖U‖)*(dist x y)^α := by
    intro x y
    have hd : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam _ x.property _ y.property) hα1
    exact (U.qHJ hS hconv hG hGK hGΩ hL hDG x.property y.property).trans
      (by simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_left hd (show 0 ≤ L*‖U‖ by positivity))
  refine ⟨KAJ.q1.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (KAJ.q1.q5g hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])
theorem qui (U : q2 (F := F) hΩK α)
    {G : E → E} (hG : Continuous G) (hGK : MapsTo G (closure S) K)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖)
    (hα : 0 ≤ α) :
    ∃ H : q1 (closure S) (E →L[ℝ] E →L[ℝ] F) α,
      (∀ x, KAJ.q1.value H x = q2.qt U ⟨G x, hGK x.property⟩) ∧
      ‖H‖ ≤ max 1 (L^α) * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => q2.qt U ⟨G x, hGK x.property⟩)
      ((q2.qt U).continuous.comp
        ((hG.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((q2.qt U).norm_coe_le_norm _).trans U.qHI)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L^α*‖U‖)*(dist x y)^α := by
    intro x y
    have hh := U.qbK ⟨G x, hGK x.property⟩ ⟨G y, hGK y.property⟩
    calc
      _ ≤ ‖U‖ * ‖G x-G y‖^α := by
        change ‖q2.qt U _ - q2.qt U _‖ ≤ _
        simpa only [Subtype.dist_eq, dist_eq_norm] using hh
      _ ≤ ‖U‖ * (L*‖(x:E)-(y:E)‖)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hLip _ x.property _ y.property) hα) (norm_nonneg _)
      _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _), Subtype.dist_eq, dist_eq_norm]; ring
  refine ⟨KAJ.q1.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (KAJ.q1.q5g hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])
end KAJ.q2
end
end
section
noncomputable section
open scoped BoundedContinuousFunction
namespace KAJ
variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
theorem qdC (hα : 0 ≤ α)
    (f : q1 Y F α) (g : X → Y) (hg : Continuous g)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, dist (g x) (g y) ≤ L*dist x y) :
    ∃ P : q1 X F α,
      (∀ x, KAJ.q1.value P x = KAJ.q1.value f (g x)) ∧
      ‖P‖ ≤ max 1 (L^α)*‖f‖ := by
  let b : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => KAJ.q1.value f (g x)) ((KAJ.q1.value f).continuous.comp hg)
    ‖f‖ (fun x => KAJ.q1.q1r f (g x))
  have hh (x y : X) : ‖b x-b y‖ ≤ (L^α*‖f‖)*dist x y^α := by
    calc
      _ ≤ ‖f‖*dist (g x) (g y)^α := KAJ.q1.norm_sub_le f (g x) (g y)
      _ ≤ ‖f‖*(L*dist x y)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hLip x y) hα) (norm_nonneg f)
      _ = _ := by rw [Real.mul_rpow hL dist_nonneg]; ring
  refine ⟨KAJ.q1.ofBounded hα b hh, fun _ => rfl, ?_⟩
  apply (KAJ.q1.q5g hα b (by positivity) hh).trans
  have hbn : ‖b‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg f) _
  exact (max_le_max hbn le_rfl).trans_eq
    (by rw [max_mul_of_nonneg _ _ (norm_nonneg f), one_mul])
end KAJ
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qdD {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : q1 S F α, ∀ x : S, KAJ.q1.value P x = f x := by
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let M := max 0 (max M₀ M₁)
  have hM : 0 ≤ M := le_max_left _ _
  have h₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) M
    (fun x => (hM₀ x x.property).trans h₀)
  have hh (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    have hl : ‖f x-f y‖ ≤ M*‖(x:E)-(y:E)‖ :=
      hSc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
        (fun z hz => (hM₁ z hz).trans h₁) y.property x.property
    have hp : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x x.property y y.property) hα1
    exact hl.trans (by simpa only [Subtype.dist_eq, dist_eq_norm] using
      mul_le_mul_of_nonneg_left hp hM)
  exact ⟨KAJ.q1.ofBounded hα b hh, fun _ => rfl⟩
end KAJ
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6126 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6127 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6128 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6129 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6130 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6131 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6132 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6133 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6134 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6135 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6136 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6137 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
omit [DecidableEq I] in
theorem qq4833 {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    (hSc : Convex ℝ S) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (K : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (L : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α),
      (∀ x : S, KAJ.q1.value J x = fderiv ℝ G x) ∧
      (∀ x : S, KAJ.q1.value K x = fderiv ℝ (fderiv ℝ G) x) ∧
      (∀ x : S, KAJ.q1.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) := h₂.fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ := KAJ.qdD hS hSc hdiam _
    (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K, hK⟩ := KAJ.qdD hS hSc hdiam _
    (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L, hL⟩ := KAJ.qdD hS hSc hdiam _ h₃ hα hα1
  exact ⟨J, K, L, hJ, hK, hL⟩
omit [DecidableEq I] in
theorem qq4834
    {Ω K S : Set (EuclideanSpace ℝ I)} {hΩK : Ω ⊆ K} {α M : ℝ}
    (U : KAJ.q2 (F := ℝ) hΩK α) (hS : IsOpen S) (hSc : Convex ℝ S)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hM : 0 ≤ M) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ M)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ M*‖x-y‖)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (u : (EuclideanSpace ℝ I) → ℝ)
    (hU₁ : ∀ x : K, KAJ.q2.qs U x = fderiv ℝ u x)
    (hU₂ : ∀ x : K, KAJ.q2.qt U x = fderiv ℝ (fderiv ℝ u) x)
    (T : KAJ.q1 K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hT : ∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) :
    ∃ (D : KAJ.q1 (closure S) ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (H : KAJ.q1 (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (T' : KAJ.q1 (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ x : closure S, KAJ.q1.value D x = fderiv ℝ u (G x)) ∧
      (∀ x : closure S, KAJ.q1.value H x = fderiv ℝ (fderiv ℝ u) (G x)) ∧
      (∀ x : closure S, KAJ.q1.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x)) ∧
      ‖D‖ ≤ max 1 M*‖U‖ ∧ ‖H‖ ≤ max 1 (M^α)*‖U‖ ∧ ‖T'‖ ≤ max 1 (M^α)*‖T‖ := by
  obtain ⟨D, hD, hDn⟩ := U.quh hS hSc hG hGK hGΩ hM hDG hα hα1 hdiam
  obtain ⟨H, hH, hHn⟩ := U.qui hG.continuous hGK hM hLip hα
  let g : closure S → K := fun x => ⟨G x, hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hgLip (x y : closure S) : dist (g x) (g y) ≤ M*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using hLip x x.property y y.property
  obtain ⟨T', hT', hTn⟩ := KAJ.qdC hα T g hg hM hgLip
  exact ⟨D, H, T', fun x => (hD x).trans (hU₁ _), fun x => (hH x).trans (hU₂ _),
    fun x => (hT' x).trans (hT _), hDn, hHn, hTn⟩
theorem qq4835
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : KAJ.q2 (F := ℝ) hΩK α, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      (∀ x : K, KAJ.q2.qs U x = fderiv ℝ u x) →
      (∀ x : K, KAJ.q2.qt U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : KAJ.q1 K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ P : KAJ.q1 (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, KAJ.q1.value P x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
        ‖P‖ ≤ C*(‖U‖+‖T‖) := by
  obtain ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩ := qq4833
    hcompact hSc.closure hdiam hG hα hα1
  obtain ⟨M₀, hM₀⟩ := hcompact.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let M := max 1 M₀
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans (le_max_right _ _)
  have hLip (x) (hx : x ∈ closure S) (y) (hy : y ∈ closure S) :
      ‖G x-G y‖ ≤ M*‖x-y‖ := hSc.closure.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hG.differentiable (by norm_num) z) hDG hy hx
  let A := max 1 M
  let B := max 1 (M^α)
  let C := (Fintype.card I : ℝ)^3*(8*B*‖J‖^3+12*B*‖J₂‖*‖J‖+2*A*‖J₃‖)+1
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro U u hu hU₁ hU₂ T hT
  obtain ⟨D, H, T', hD, hH, hT', hDn, hHn, hTn⟩ := qq4834
    U hS hSc (hG.of_le (by norm_num)) hGK hGΩ hM hDG hLip hα hα1 hdiam u hU₁ hU₂ T hT
  obtain ⟨P, hP, hPn⟩ := qHH hα hu (hG.of_le (by norm_num))
    D H T' J J₂ J₃ hD hH hT' hJ hJ₂ hJ₃
  refine ⟨P, hP, hPn.trans ?_⟩
  exact qHF (by positivity) (norm_nonneg J) (norm_nonneg J₂)
    (norm_nonneg J₃) hA hB (norm_nonneg U) (norm_nonneg T) hDn hHn hTn
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace KAG KAI KAC
open scoped Matrix ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def q28 (Q H : E →L[ℝ] E) : E →L[ℝ] E := Q.adjoint.comp (H.comp Q)
theorem qjQ (Q H : E →L[ℝ] E) :
    ‖q28 Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith
theorem qnM (Q H K : E →L[ℝ] E) :
    q28 Q (H - K) = q28 Q H - q28 Q K := by
  ext x; simp [q28]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAG KAI KAC
open scoped Topology
def qgv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ (qh u T) (F z) (fderiv ℝ F z v)
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem quj {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact q8Q hf x v w
theorem q96 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← quj hf x v]
  exact ((toDual ℝ E).norm_map _).symm
theorem q9Z {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← quj hf x v, ← quj hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem qb7 {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
end Norms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq6138 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6139 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6140 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6141 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qHS (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw
def q3r (u : E → ℝ) (G : E → E) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient (fun y => fderiv ℝ u (G z) (G y))) z
theorem qq4847 {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (q3r u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [q3r, q6w hL.contDiffAt,
    qjm _ hG.contDiffAt]
theorem quk {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖q3r u G z - q3r u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply qHS _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, qq4847 hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
omit [FiniteDimensional ℝ E] in
theorem qul {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := qb7 (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qum (J K A : E →L[ℝ] E) :
    ‖q28 J A - q28 K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : q28 J A - q28 K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)
end KAD
end
end
section
noncomputable section
namespace KAD
open Filter Set InnerProductSpace KAG KAI KAC
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qnN {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (T : E → E) : qh (fun x => f x - g x) T =
      fun x => qh f T x - qh g T x := by
  funext x
  unfold qh
  rw [show fderiv ℝ (fun x => f x - g x) x = fderiv ℝ f x - fderiv ℝ g x from
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def q26 (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e
omit [FiniteDimensional ℝ E] in
theorem qjR {F P : E → E}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (e : E) :
    ContDiff ℝ 2 (q26 F P e) := by
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (hDF.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
omit [FiniteDimensional ℝ E] in
theorem qnO {F P : E → E} {u : E → ℝ}
    (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (e z : E)
    (hinv : P (F z) = z) :
    qh u (q26 F P e) (F z) =
      fderiv ℝ (fun y => u (F y)) z e := by
  rw [show fderiv ℝ (fun y => u (F y)) z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) from
      ((hu (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv]
  simp only [qh, q26, hinv, ContinuousLinearMap.comp_apply]
omit [FiniteDimensional ℝ E] in
theorem qnP {F P : E → E} {u : E → ℝ}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (e v z : E) (hinv : (fun y => P (F y)) =ᶠ[𝓝 z] id) :
    qgv u (q26 F P e) F v z =
      fderiv ℝ (fderiv ℝ (fun y => u (F y))) z v e := by
  have hT := qjR hF hP e
  have hW : ContDiff ℝ 2 (qh u (q26 F P e)) :=
    q3q hu hT (by norm_num)
  have hcomp : (fun y => qh u (q26 F P e) (F y)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (fun q => u (F q)) y e) := by
    filter_upwards [hinv] with y hy
    exact qnO (hF.differentiable (by norm_num))
      (hu.differentiable (by norm_num)) e y hy
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  have hl : fderiv ℝ (fun y => qh u (q26 F P e) (F y)) z =
      (fderiv ℝ (qh u (q26 F P e)) (F z)).comp (fderiv ℝ F z) :=
    ((hW.differentiable (by norm_num) (F z)).hasFDerivAt.comp z
      (hF.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hUF : ContDiff ℝ 3 (fun y => u (F y)) := hu.comp hF
  have hDUF : ContDiff ℝ 2 (fderiv ℝ (fun y => u (F y))) := hUF.fderiv_right (by norm_num)
  have hr := ((hDUF.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const e z)).fderiv
  rw [hl, hr] at hder
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hder
  simpa [qgv] using hh
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAG KAI KAC
open scoped Topology Matrix ComplexOrder
theorem qnQ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖qP T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [q28, qP, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using qjQ T.adjoint A
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem quq (J K A B : E →L[ℝ] E) :
    ‖qP J A - qP K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : qP J A - qP K B =
      q28 J.adjoint (A-B) +
        (q28 J.adjoint B - q28 K.adjoint B) := by
    rw [qnM]
    simp only [q28, qP, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := qjQ J.adjoint (A-B)
  have h2 := qum J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
theorem qq4859
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖qP (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖qP (J x) (A (G x)) -
        qP (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (qnQ _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := quq _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq6142 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6143 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6144 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6145 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq4860
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖q3r u G z - q3r u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← q96 hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (qul y).trans (hG3 y hy)) hS hz' hz
  apply (quk (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((qb7 z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith
theorem qI6
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖q3r u G z‖ ≤ L*N := by
  exact (qto _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))
end KAD
end
end
section
open Set
open scoped Topology
noncomputable section
namespace KAG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6146 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6147 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6148 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6149 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
structure q3E (u : E → ℝ) (S : Set E) (α N : ℝ) : Prop where
  value : ∀ x ∈ S, ‖u x‖ ≤ N
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N
  qbM : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ N*‖x-y‖^α
  first_sub : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ N*‖x-y‖^α
  second_sub : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ N*‖x-y‖^α
end KAG
end
end
section
open Set InnerProductSpace
noncomputable section
namespace KAG
open KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4861
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ KAD.qP (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (KAD.qb7 z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (KAD.qnQ _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := KAD.quq _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+KAD.q3r u G x := by
    simpa only [B,J,A,KAD.qP,ContinuousLinearMap.adjoint_adjoint,
      KAD.q3r] using KAD.qeI hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := KAD.qI6 (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+KAD.q3r u G x)-(B y+KAD.q3r u G y) =
        (B x-B y)+(KAD.q3r u G x-KAD.q3r u G y) := by abel
    rw [hid]
    have hc := KAD.qq4860 hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))
end KAG
end
end
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace KAG
open KAD KAJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq6150 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6151 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6152 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6153 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qnR
    (η : E → ℝ) (hη : ContDiff ℝ 3 η) {S : Set E} (hS : IsCompact S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ q3E η S α A := by
  obtain ⟨A₀,hA₀,ha₀,hh₀⟩ := qdh η (hη.of_le (by norm_num)) hS hα hα1
  have hD : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨A₁,hA₁,ha₁,hh₁⟩ := qdh (fderiv ℝ η)
    (hD.of_le (by norm_num)) hS hα hα1
  obtain ⟨A₂,hA₂,ha₂,hh₂⟩ := qdh (fderiv ℝ (fderiv ℝ η))
    (hD.fderiv_right (by norm_num)) hS hα hα1
  refine ⟨A₀+A₁+A₂,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ (ha₀ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₁ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₂ x hx).trans (by linarith)
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₀
    exact (hh₀ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₁
    exact (hh₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₂
    exact (hh₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
theorem qur {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith
omit [FiniteDimensional ℝ E] in
theorem qIa {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))
def qnS (L D α : ℝ) : ℝ :=
  1+L+(L^2+L)+(L^2*L^α+(3*L^2+L)*D)+L*D+(L^2+L)*D
theorem qq4862 {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < qnS L D α := by unfold qnS; positivity
theorem qq4863
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    q3E (fun x ↦ u (G x)) S α (qnS L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B]; positivity
  have hb₀ : 1 ≤ B := by dsimp [B]; nlinarith
  have hb₁ : L ≤ B := by dsimp [B]; nlinarith
  have hb₂ : T ≤ B := by dsimp [B]; nlinarith
  have hbH : H ≤ B := by dsimp [B]; nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B]; nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B]; nlinarith
  obtain ⟨hvn,hvh⟩ := qq4861 hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    qIa hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← KAD.q96 hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← KAD.q9Z hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))
theorem qnT
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : KAJ.q2 (F := ℝ) hΩK α,
      (∀ x : K, KAJ.q2.value U x = u x) →
      (∀ x : K, KAJ.q2.qs U x = fderiv ℝ u x) →
      (∀ x : K, KAJ.q2.qt U x = fderiv ℝ (fderiv ℝ u) x) →
      q3E (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L]; linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply qur (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨qnS L D α,qq4862 hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply qq4863 hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((KAJ.q2.value U).norm_coe_le_norm _).trans (KAJ.q2.q1r U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((KAJ.q2.qs U).norm_coe_le_norm _).trans (KAJ.q2.q74 U)
  · intro x hx
    rw [KAD.q96 hu,← hU₂ ⟨G x,himage hx⟩]
    exact (KAJ.q1.q1r (KAJ.q2.q2w U) _).trans (KAJ.q2.qaJ U)
  · intro x hx y hy
    rw [KAD.q9Z hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      KAJ.q2.qbK U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3
end KAG
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] in
theorem qgx {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : q1 S F α, (∀ x : S, KAJ.q1.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨KAJ.q1.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
theorem qc2 [ProperSpace E] {S : Set E}
    (hS : IsCompact S) (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : q1 S F α, ∀ x : S, KAJ.q1.value P x = f x := by
  obtain ⟨C, hC, hn, hh⟩ := KAG.qdh f hf hS hα hα1
  obtain ⟨P, hP, _⟩ := qgx hα hC.le f hf.continuous.continuousOn hn
    (fun x hx y hy => by simpa only [dist_eq_norm] using hh x hx y hy)
  exact ⟨P, hP⟩
local instance qq6154 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6155 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6156 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6157 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qIb {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hb : KAG.q3E u S α M) :
    ∃ (D : q1 S (E →L[ℝ] ℝ) α) (H : q1 S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, KAJ.q1.value D x = fderiv ℝ u x) ∧
      (∀ x : S, KAJ.q1.value H x = fderiv ℝ (fderiv ℝ u) x) ∧
      ‖D‖ ≤ M ∧ ‖H‖ ≤ M := by
  obtain ⟨D, hD, hDn⟩ := qgx hα hM (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)).continuousOn hb.first hb.first_sub
  have h₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  obtain ⟨H, hH, hHn⟩ := qgx hα hM (fderiv ℝ (fderiv ℝ u))
    (h₁.continuous_fderiv one_ne_zero).continuousOn hb.second hb.second_sub
  exact ⟨D, H, hD, hH, hDn, hHn⟩
end KAJ
end
end
section
noncomputable section
namespace KAD
open KAJ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6158 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6159 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6160 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6161 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6162 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6163 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qIc [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : KAJ.q1 K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  exact KAJ.qc2 hK _ h₃ hα hα1
theorem qus {u v : E → ℝ} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  have hu₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have h₁ : fderiv ℝ (fun y => u y-v y) = fun y => fderiv ℝ u y-fderiv ℝ v y := by
    funext y
    exact fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  have h₂ : fderiv ℝ (fun y => fderiv ℝ u y-fderiv ℝ v y) =
      fun y => fderiv ℝ (fderiv ℝ u) y-fderiv ℝ (fderiv ℝ v) y := by
    funext y
    exact fderiv_sub (hu₁.differentiable (by norm_num) y) (hv₁.differentiable (by norm_num) y)
  rw [h₁, h₂]
  exact fderiv_sub (hu₂.differentiable one_ne_zero x) (hv₂.differentiable one_ne_zero x)
theorem qq4864 {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : KAJ.q1 K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hB : ∀ x : K, KAJ.q1.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    (∀ x : K, KAJ.q1.value (T-B) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x) ∧ ‖T-B‖ ≤ ‖T‖+‖B‖ := by
  refine ⟨?_, norm_sub_le T B⟩
  intro x
  change KAJ.q1.value T x-KAJ.q1.value B x = _
  rw [hT, hB, qus hu hv]
theorem qq4865 {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : KAJ.q1 K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hB : ∀ x : K, KAJ.q1.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    ∃ P : KAJ.q1 K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, KAJ.q1.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x) ∧
      ‖P‖ ≤ ‖T‖+‖B‖ :=
  ⟨T-B, qq4864 hu hv T B hT hB⟩
theorem qut {C q R S p : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hp : p ≤ C*(R+S)) :
    p+q ≤ (C+q+1)*(1+R+S) := by
  nlinarith
end KAD
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6164 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6165 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6166 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6167 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6168 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6169 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
theorem qId
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : KAJ.q2 (F := ℝ) hΩK α, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      (∀ x : K, KAJ.q2.qs U x = fderiv ℝ u x) →
      (∀ x : K, KAJ.q2.qt U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : KAJ.q1 K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ P : KAJ.q1 (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, KAJ.q1.value P x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) x) ∧
        ‖P‖ ≤ C*(1+‖U‖+‖T‖) := by
  obtain ⟨C₀, hC₀, hchart⟩ := qq4835 hΩK hS hSc
    hcompact hdiam hG hGK hGΩ hα hα1
  have hb : ContDiff ℝ 4 (fun y => B₀ (G y)) := hB₀.comp hG
  obtain ⟨Q, hQ⟩ := qIc hcompact _ hb hα hα1
  refine ⟨C₀+‖Q‖+1, by positivity, ?_⟩
  intro U u hu hU₁ hU₂ T hT
  obtain ⟨P, hP, hPn⟩ := hchart U u hu hU₁ hU₂ T hT
  obtain ⟨V, hv, hn⟩ := qq4865
    (hu.comp (hG.of_le (by norm_num))) (hb.of_le (by norm_num)) P Q hP hQ
  exact ⟨V, hv, hn.trans (qut hC₀.le
    (norm_nonneg Q) (norm_nonneg U) (norm_nonneg T) hPn)⟩
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def q5D (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : E :=
  ∑ i, D (A (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)
theorem qnV (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖q5D D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp; ring
theorem qq4888 (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    q5D D A - q5D H B = q5D D (A-B) + q5D (D-H) B := by
  simp only [q5D, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel
theorem qq4889 (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖q5D D A - q5D H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [qq4888]
  exact (norm_add_le _ _).trans (add_le_add (qnV _ _) (qnV _ _))
theorem qq4890
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (q5D D A) - K (q5D H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (q5D D A) - K (q5D H B) =
      J (q5D D A - q5D H B) + (J-K) (q5D H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (qq4889 D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (qnV H B) (norm_nonneg _))
theorem qq4891
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (q5D (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (q5D (D x) (A x)) - J y (q5D (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (qnV (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        qq4890 _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem quv
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖qP (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖qP (fderiv ℝ P (G x)) (A (G x)) -
          qP (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := qq4859 A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq6216 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6217 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem qIf
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖q5W A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖q5W A G P x - q5W A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := quv G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C]; nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => qP (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := qq4891 J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (q5D (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (q5D (H x) (B x)) - J y (q5D (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)
end KAD
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAD
open KAJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq6218 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq6219 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq6220 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6221 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qIg {S : Set E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : S → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ H : KAJ.q1 S F α, (∀ x, KAJ.q1.value H x = f x) ∧ ‖H‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  refine ⟨KAJ.q1.ofBounded hα b hh, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα b hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl)
theorem quw
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E)
      (a : KAJ.q1 K (E →L[ℝ] E) α),
      (∀ x : K, KAJ.q1.value a x = A x) →
      ∃ (B : KAJ.q1 S (E →L[ℝ] E) α) (V : KAJ.q1 S E α),
        ‖B‖ ≤ C*‖a‖ ∧ ‖V‖ ≤ C*‖a‖ ∧
        (∀ x : S, KAJ.q1.value B x =
          qP (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x : S, KAJ.q1.value V x = q5W A G P x) := by
  obtain ⟨C₁,hC₁,hprincipal⟩ := quv G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂,hC₂,hdrift⟩ := qIf G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A a ha
  have hn (x) (hx : x ∈ S) : ‖A (G x)‖ ≤ ‖a‖ := by
    rw [← ha ⟨G x,hGK hx⟩]; exact KAJ.q1.q1r a _
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖A (G x)-A (G y)‖ ≤ ‖a‖*‖G x-G y‖^α := by
    rw [← ha ⟨G x,hGK hx⟩, ← ha ⟨G y,hGK hy⟩]
    simpa only [Subtype.dist_eq, dist_eq_norm] using KAJ.q1.norm_sub_le a ⟨G x,hGK hx⟩ ⟨G y,hGK hy⟩
  obtain ⟨hBn,hBh⟩ := hprincipal A ‖a‖ (norm_nonneg a) hn hh
  obtain ⟨hVn,hVh⟩ := hdrift A ‖a‖ (norm_nonneg a) hn hh
  let J : S → E →L[ℝ] E := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp
    (hG.continuous.comp continuous_subtype_val)
  have hAg : Continuous (fun x : S => A (G x)) := by
    have hi : Continuous (fun x : S => (⟨G x,hGK x.property⟩ : K)) := by fun_prop
    exact ((KAJ.q1.value a).continuous.comp hi).congr
      (fun x => ha ⟨G x,hGK x.property⟩)
  have hB : Continuous (fun x : S => qP (J x) (A (G x))) :=
    hJ.clm_comp (hAg.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ))
  have hH : Continuous (fun x : S => fderiv ℝ (fderiv ℝ G) x) :=
    (((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous).comp continuous_subtype_val
  have hV : Continuous (fun x : S => q5W A G P x) := by
    apply hJ.clm_apply
    apply continuous_finsetSum
    intro i _
    exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
  obtain ⟨B,hBval,hBnorm⟩ := qIg hα (mul_nonneg hC₁.le (norm_nonneg a))
    _ hB (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨V,hVval,hVnorm⟩ := qIg hα (mul_nonneg hC₂.le (norm_nonneg a))
    _ hV (fun x => hVn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hVh x x.property y y.property)
  exact ⟨B,V,hBnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    hVnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)),hBval,hVval⟩
end KAD
end
end
section
open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace KAG
open KAJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq6230 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6231 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6232 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6233 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6234 : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance qq6235 : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance qq6236 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance qq6237 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem qux (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd
theorem qIi (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (KAJ.qgt e A B h)
  apply KAJ.qgt e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm
theorem quz (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply qIi e
  intro v w
  exact q7O u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
theorem qIk (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ =
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply qIi e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (q7O u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (q7O u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)
end KAG
end
end
section
open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace KAG
open KAD
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
def q1y (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) : E →L[ℝ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
@[simp] theorem qc3 (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v : E) :
    q1y e A v = e.symm (A (e v)) := rfl
theorem qIl (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖q1y e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [qc3, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)
@[simp] theorem qq4899 (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    q1y e.symm (q1y e A) = A := by
  ext v
  simp only [qc3, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]
@[simp] theorem qc4 (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖q1y e A‖ = ‖A‖ := by
  apply le_antisymm (qIl e A)
  simpa only [qq4899] using qIl e.symm (q1y e A)
@[simp] theorem quA (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    q1y e (A - B) = q1y e A - q1y e B := by
  ext v
  simp only [qc3, sub_apply, map_sub]
theorem qc5 (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (q1y e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [qc3, LinearIsometryEquiv.apply_symm_apply]
theorem qgy (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (q1y e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (q1y e A v) w = inner ℝ v (q1y e A w)
  have hr : inner ℝ v (q1y e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [qc3, LinearIsometryEquiv.apply_symm_apply]
  rw [qc5, hr]
  exact hA (e v) (e w)
section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem qq4901 (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      q1y e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [qc5]
  rw [KAD.q6w (hu.comp e.contDiff).contDiffAt,
    KAD.q6w hu.contDiffAt]
  exact q7O u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem qIn (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (q1y e A).comp (q1y e B) = q1y e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, qc3,
    LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem qq4902 (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (q1y e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _
theorem qnW (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    KAD.qp (fun y ↦ q1y e (A (e y))) (u ∘ e) x =
      KAD.qp A u (e x) := by
  unfold KAD.qp
  rw [qq4901 e u hu, qIn,
    qq4902]
end FiniteDimensional
end KAG
end
end
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAE
open KAG KAI KAJ KAC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem qgz {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : Differentiable ℝ u) (v : E) :
    KAG.qe (u ∘ e) v = (KAG.qe u (e v)) ∘ e := by
  funext x
  exact KAG.qux e u hu x v
end KAE
end
end
section
noncomputable section
open Set Metric
namespace KAD
open KAJ KAG KAE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local instance qq6250 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6251 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6252 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6253 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qIp (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y => f y-g y)) x =
      fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ g) x := by
  have hd : fderiv ℝ (fun y => f y-g y) = fun y => fderiv ℝ f y-fderiv ℝ g y := by
    funext y
    exact fderiv_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [hd]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
end KAD
end
end
section
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace KAF
open KAI KAG KAD
theorem qq4911
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A G : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (A.comp G).toLinearMap =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (G (b i)) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (G (b i))) = _
  have hs : inner ℝ (A (b i)) (G (b i)) = inner ℝ (b i) (A (G (b i))) :=
    hA (b i) (G (b i))
  rw [← hs]
  have hh := b.sum_inner_mul_inner (A (b i)) (G (b i))
  simpa only [real_inner_comm (b _) (G (b i))] using hh.symm
end KAF
end
end
section
open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAE
variable {m : ℕ}
local instance qq6254 : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance qq6255 : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
def q3F : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A i j := inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  map_add' A B := by
    ext i j
    exact inner_add_left _ _ _
  map_smul' c A := by
    ext i j
    exact real_inner_smul_left _ _ _
theorem qnX
    (A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric) :
    KAD.qp A u x =
      q1j (fun y => q3F (A y)) u x := by
  rw [KAD.qp, KAF.qq4911
    (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold q1j
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  rw [KAD.q8Q hu]
  rfl
end KAE
end
end
section
open InnerProductSpace Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAJ
variable {m : ℕ}
local instance qq6256 : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance qq6257 : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance qq6258 :
    NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem qnY (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) :
    ‖q3F A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  change ‖inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)‖ ≤ ‖A‖
  calc
    _ ≤ ‖A (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j 1 : (EuclideanSpace ℝ (Fin m)))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa using A.le_opNorm (EuclideanSpace.single i 1)
def qdH : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  q3F.mkContinuous 1 (fun A => by simpa using qnY A)
theorem qIs : ‖(qdH (m := m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖q3F A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using qnY A
end KAE
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qIu (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (qP J A v) ∧
      inner ℝ v (qP J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [qFc]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))
end KAD
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6269 : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6270 : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6271 : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6272 : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem qq4925
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → KAJ.q1 S ℝ α) (R : KAJ.q1 S ℝ α)
    (B : I → KAJ.q1 S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (B i) x =
      fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, KAG.q3f a
      (KAG.qe u (EuclideanSpace.single k 1)) x = KAJ.q1.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∀ x y : S,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        (Fintype.card I : ℝ)^3 * (M+N) * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
  classical
  dsimp only
  let T (p : I × I) : KAJ.q1 S ℝ α :=
    q1M (q1M (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hT (p) (hp : p ≠ (k,k)) (x : S) :
      KAJ.q1.value (T p) x = q9X u k p.1 p.2 x := by
    have hi := qnH k p.1 p.2 hp
    simp only [T, qjO, hB _ hi, q9X]
    split_ifs <;> rfl
  have hTn (p) (hp : p ≠ (k,k)) : ‖T p‖ ≤ M := by
    apply (q3U _ (by simp)).trans
    apply (q3U _ (by simp)).trans
    exact hBn _ (qnH k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := qHB hα hu k a A T R hA hT hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hTn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  intro x y
  have ht (i) (hi : i ≠ k) :
      ‖fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) y‖ ≤
        M * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hB i hi x, ← hB i hi y]
    exact (KAJ.q1.norm_sub_le (B i) x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right (hBn i hi) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hn : |fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
      fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤
      N * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hH x, ← hH y, ← Real.norm_eq_abs]
    exact (KAJ.q1.norm_sub_le H x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right hHn' (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hh := qq4824 hu k x y
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _)) ht hn
  convert (preTransparency := .instances) hh using 1 ; ring
end KAD
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6273 : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6274 : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6275 : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance qq6276 : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem qq4926
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → KAJ.q1 S ℝ α) (R : KAJ.q1 S ℝ α)
    (B : I → KAJ.q1 S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (B i) x =
      fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, KAG.q3f a
      (KAG.qe u (EuclideanSpace.single k 1)) x = KAJ.q1.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∃ T : KAJ.q1 S
        (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
      (∀ x : S, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖T‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  classical
  dsimp only
  let P (p : I × I) : KAJ.q1 S ℝ α :=
    q1M (q1M (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hP (p) (hp : p ≠ (k,k)) (x : S) :
      KAJ.q1.value (P p) x = q9X u k p.1 p.2 x := by
    have hi := qnH k p.1 p.2 hp
    simp only [P, qjO, hB _ hi, q9X]
    split_ifs <;> rfl
  have hPn (p) (hp : p ≠ (k,k)) : ‖P p‖ ≤ M := by
    apply (q3U _ (by simp)).trans
    apply (q3U _ (by simp)).trans
    exact hBn _ (qnH k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := qHB hα hu k a A P R hA hP hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hPn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  let C := (Fintype.card I : ℝ)^3 * (M+N)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C := by
    apply qq4825 hu k x hM hN
    · intro i hi
      rw [← hB i hi x]
      exact (KAJ.q1.q1r _ _).trans (hBn i hi)
    · rw [← hH x, ← Real.norm_eq_abs]
      exact (KAJ.q1.q1r _ _).trans hHn'
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm, C, N] using
      qq4925 hα hu k a A R B hA hB hM hμ hBn hpos heq x y
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) := by
    have hd₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have hd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
      hd₁.fderiv_right (by norm_num)
    exact (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let T : S →ᵇ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ]
      EuclideanSpace ℝ I →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hb
  refine ⟨KAJ.q1.ofBounded hα T hh, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα T hC hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC hb) le_rfl)
theorem qq4927
    {α : ℝ} (hα : 0 ≤ α)
    {μ N : ℝ} (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I))
      (u : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 3 u → ∀ k : I,
      ∀ (a : EuclideanSpace ℝ I → Matrix I I ℝ)
        (A : I × I → KAJ.q1 S ℝ α) (R : KAJ.q1 S ℝ α)
        (B : I → KAJ.q1 S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α),
      (∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (B i) x =
        fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖B i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, KAG.q3f a
        (KAG.qe u (EuclideanSpace.single k 1)) x = KAJ.q1.value R x) →
      ∃ T : KAJ.q1 S
          (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
        (∀ x : S, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(M+Q) := by
  classical
  let d : ℝ := Fintype.card I
  let P := 2*(μ⁻¹+(μ*μ)⁻¹*N)
  let C := 1+d^3*(1+P*(1+2*d^2*N))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨T, hT, hTn⟩ := qq4926
    hα hu k a A R B hA hB hM hμ hBn hpos heq
  refine ⟨T, hT, hTn.trans ?_⟩
  have hs : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*‖A p‖*M) ≤
      d^2*(2*N*M) := by
    calc
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*N*M := by
        apply Finset.sum_le_sum
        intro p hp
        gcongr
        exact hAn p
      _ ≤ ∑ _p : I × I, 2*N*M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = d^2*(2*N*M) := by simp [d, pow_two]
  have hp : 2*(μ⁻¹+(μ*μ)⁻¹*‖A (k,k)‖) ≤ P := by
    dsimp only [P]
    gcongr
    exact hAn (k,k)
  calc
    _ ≤ d^3*(M+P*(Q+d^2*(2*N*M))) := by
      change d^3 * _ ≤ _
      gcongr
    _ ≤ C*(M+Q) := by
      dsimp only [C]
      nlinarith [mul_nonneg (pow_nonneg hd 3) hQ,
        mul_nonneg (pow_nonneg hd 3) (mul_nonneg hP hM),
        mul_nonneg (pow_nonneg hd 3)
          (mul_nonneg hP (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*d^2) hN) hQ))]
end KAD
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace KAD
open KAJ KAE KAG
local instance qq6281 {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq6282 {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq6283 {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq6284 {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem qIx {X : Type*} [MetricSpace X] {m : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (A : KAJ.q1 X (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    ‖KAJ.q1.mapCLM (KAE.qeQ i j) A‖ ≤ ‖A‖ := by
  apply KAJ.q1.q4S hα (norm_nonneg A)
  · intro x
    change ‖KAJ.q1.value A x i j‖ ≤ ‖A‖
    exact ((norm_le_pi_norm (KAJ.q1.value A x i) j).trans
      (norm_le_pi_norm (KAJ.q1.value A x) i)).trans (KAJ.q1.q1r A x)
  · intro x y
    change ‖(KAJ.q1.value A x-KAJ.q1.value A y) i j‖ ≤ _
    exact ((norm_le_pi_norm ((KAJ.q1.value A x-KAJ.q1.value A y) i) j).trans
      (norm_le_pi_norm (KAJ.q1.value A x-KAJ.q1.value A y) i)).trans
        (KAJ.q1.norm_sub_le A x y)
end KAD
end
end
section
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6328 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6329 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6330 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6331 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6332 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6333 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
structure q5E (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)
namespace q5E
variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}
def value (a : q5E ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
end q5E
end KAE
end
end
section
noncomputable section
open Set
namespace KAE
open KAG KAF KAJ
local instance qq6449 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6450 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6451 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6452 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6453 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6454 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem qq5074 (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v w z, ‖T v w z‖ ≤ C*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro v
  apply (T v).opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro w
  exact (T v w).opNorm_le_bound (by positivity) (h v w)
theorem qv4 (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply qq5074 T (norm_nonneg _)
  intro v w z
  rw [h]
  calc
    _ ≤ ‖U (e v) (e w)‖*‖e z‖ := (U (e v) (e w)).le_opNorm (e z)
    _ ≤ (‖U (e v)‖*‖e w‖)*‖e z‖ :=
      mul_le_mul_of_nonneg_right ((U (e v)).le_opNorm (e w)) (norm_nonneg _)
    _ ≤ ((‖U‖*‖e v‖)*‖e w‖)*‖e z‖ := by
      gcongr
      exact U.le_opNorm (e v)
    _ = _ := by simp only [e.norm_map]
theorem qv5 (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x) (e v) (e w) (e z) := by
  rw [KAF.q95 _ (hu.comp e.contDiff),
    qgz e u (hu.differentiable (by norm_num)) v]
  have hh := KAG.q7O _
    (KAG.q29 hu (by norm_num) (e v))
    e.toContinuousLinearEquiv.toContinuousLinearMap x w z
  simpa only [KAF.q95 u hu] using! hh
end KAE
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ KAG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq6467 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6468 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6469 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6470 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qv8 {F : Type*} [SeminormedAddCommGroup F] (a b c d : F) :
    ‖(a-b)-(c-d)‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [show (a-b)-(c-d) = (a-c)-(b-d) by abel]
  exact norm_sub_le _ _
omit [FiniteDimensional ℝ E] in
theorem qq5076 {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {S : Set E} {α A B : ℝ} (hfb : KAG.q3E f S α A)
    (hgb : KAG.q3E g S α B) :
    KAG.q3E (fun x => f x-g x) S α (A+B) := by
  have hd x : fderiv ℝ (fun y => f y-g y) x = fderiv ℝ f x-fderiv ℝ g x :=
    fderiv_sub (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _)
  have hd₂ x := qIp f g hf hg x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (norm_sub_le _ _).trans (add_le_add (hfb.value x hx) (hgb.value x hx))
  · intro x hx
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.first x hx) (hgb.first x hx))
  · intro x hx
    rw [hd₂]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.second x hx) (hgb.second x hx))
  · intro x hx y hy
    exact (qv8 _ _ _ _).trans
      ((add_le_add (hfb.qbM x hx y hy) (hgb.qbM x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd,hd]
    exact (qv8 _ _ _ _).trans
      ((add_le_add (hfb.first_sub x hx y hy) (hgb.first_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd₂,hd₂]
    exact (qv8 _ _ _ _).trans
      ((add_le_add (hfb.second_sub x hx y hy) (hgb.second_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
omit [FiniteDimensional ℝ E] in
theorem qJz {f : E → ℝ} {S : Set E} {α A B : ℝ}
    (h : KAG.q3E f S α A) (hAB : A ≤ B) : KAG.q3E f S α B := by
  refine ⟨fun x hx => (h.value x hx).trans hAB,
    fun x hx => (h.first x hx).trans hAB, fun x hx => (h.second x hx).trans hAB,?_,?_,?_⟩
  · intro x hx y hy
    exact (h.qbM x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.first_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.second_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
theorem qJA
    (G : E → E) (hG : ContDiff ℝ 3 G) (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : KAJ.q2 (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, KAJ.q2.value U x = u x) →
      (∀ x : K, KAJ.q2.qs U x = fderiv ℝ u x) →
      (∀ x : K, KAJ.q2.qt U x = fderiv ℝ (fderiv ℝ u) x) →
      KAG.q3E ((fun x => u x-B₀ x) ∘ G) S α V := by
  obtain ⟨C,hC,hjet⟩ := KAG.qnT G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := KAG.qnR (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2
  apply qJz (qq5076
    (hu.comp (hG.of_le (by norm_num))) ((hB₀.comp hG).of_le (by norm_num))
    (hjet u hu U hU0 hU1 hU2) hbackground)
  exact add_le_add (mul_le_mul_of_nonneg_left hUn hC.le) le_rfl
end KAD
end
end
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace KAE
open KAG KAI KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6490 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6491 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6492 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6493 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
structure qY (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  normBound : ℝ
  normBound_pos : 0 < normBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  densityBound : ℝ
  densityBound_nonneg : 0 ≤ densityBound
  jets : KAG.qR e lat r B₀ F₀ F₁ → KAJ.q2 (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), KAJ.q2.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), KAJ.q2.qs (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), KAJ.q2.qt (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : KAG.qR e lat r B₀ F₀ F₁) (x : (KAG.q0 n 4)), r x < 0 → ∀ v : (KAG.q0 n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (KAG.q1a F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (KAG.q1a F₀ F₁ t) x-fderiv ℝ (KAG.q1a F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent
end KAE
end
end
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace KAE
open KAG KAI KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qY.qve
    {e : (KAG.q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (s : KAG.qR e lat r B₀ F₀ F₁)
    (x : (KAG.q0 n 4)) (hx : r x ≤ 0) (v : (KAG.q0 n 4)) :
    d.lower*‖v‖^2 ≤ inner ℝ v (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ≤ d.upper*‖v‖^2 := by
  let f := fun x : (KAG.q0 n 4) => inner ℝ v
    (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v)
  have hcA : Continuous (fun x : (KAG.q0 n 4) => KAG.q1c
      (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x)) :=
    (KAG.qb6 n 1).continuous.comp
      (KAG.q7e KAI.q3 ((hB₀.add s.smooth).of_le (by norm_num)))
  have hcf : Continuous f := continuous_const.inner (hcA.clm_apply continuous_const)
  have hi : interior {x | r x ≤ 0} ⊆ {x | d.lower*‖v‖^2 ≤ f x ∧ f x ≤ d.upper*‖v‖^2} := by
    intro y hy
    exact d.coefficient_bounds s y (KAG.q8Y hreg hy) v
  exact closure_minimal hi ((isClosed_le continuous_const hcf).inter (isClosed_le hcf continuous_const))
    (KAG.qt6 hr hreg hx)
end KAE
end
end
section
open Set Metric Module
noncomputable section
namespace KAE
open KAG KAI KAJ
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6566 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6567 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6568 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6569 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6570 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6571 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
def qeW
    {e : (KAG.q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK) : Prop :=
    ∃ M > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            M*dist x y^d.exponent)
theorem qY.qJM
    (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : qeW d) :
    ∃ M > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            M*dist x y^d.exponent) := hb
end KAE
end
end
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAE
open KAG KAI KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6618 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6619 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6620 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6621 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6622 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6623 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qY.qJQ
    (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAE.qeW d)] (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : KAG.q6 e lat r)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    qeW d := htp.out
theorem qY.qJR
    (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAE.qeW d)] (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : KAG.q6 e lat r) (hBper : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^d.exponent) := by
  exact d.qJM e lat hK hn hr.continuous hB₀ hF₀ hF₁
    hrper hBper hbounded (d.qJQ e lat hK hn hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)
end KAE
end
end
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace KAG
open KAI KAJ KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6666 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6667 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6668 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6669 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6670 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6671 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qvj {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : KAJ.q1 X F α, (∀ x, KAJ.q1.value U x=f x) ∧ ‖U‖ ≤ M := by
  let v : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  let U := KAJ.q1.ofBounded hα v hh
  refine ⟨U, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα v hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
end KAG
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAD
open KAG KAI KAF KAJ
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
local instance qq6672 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6673 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6674 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6675 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6676 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6677 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6678 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6679 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def q36 (S : Set E) (α : ℝ) (u : E → ℝ) (M : ℝ) : Prop :=
  ∃ Q : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : S, KAJ.q1.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
    ‖Q‖ ≤ M
theorem q36.mono {S : Set E} {α : ℝ} {u : E → ℝ} {M N : ℝ}
    (h : q36 S α u M) (hMN : M ≤ N) : q36 S α u N := by
  obtain ⟨Q,hQ,hQn⟩ := h
  exact ⟨Q,hQ,hQn.trans hMN⟩
theorem qvk
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u v))) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y v) =
      fderiv ℝ (fderiv ℝ (KAG.qe u v)) := by
    funext y
    exact KAF.q95 u (hu.of_le (by norm_num)) y v
  have hd := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_clm_apply ((h₃.differentiable (by norm_num)) x) (differentiableAt_const v)] at hd
  have hc : fderiv ℝ (fun _ : E => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hc, ContinuousLinearMap.comp_zero, zero_add] at hd
  ext w a b
  have hs := ((h₂.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq v w
  have hvw := congrArg (fun L => L w a b) hd
  exact (congrArg (fun L => L a b) hs).trans hvw
theorem fourth_norm_le_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (x : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b i)))) x‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x (b i)‖ :=
      KAF.qgu b _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => by
      simpa only [qvk u hu] using h i)
    _ = _ := by simp
theorem fourth_difference_le_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (x y : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b i)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b i)))) y‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y) (b i)‖ := KAF.qgu b _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => by
      simpa only [sub_apply, qvk u hu] using h i)
    _ = _ := by simp
theorem exists_fourth_holder_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ i (x : S), KAJ.q1.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b i)))) x)
    {M : ℝ} (hM : 0 ≤ M) (hTn : ∀ i, ‖T i‖ ≤ M) :
    ∃ Q : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, KAJ.q1.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
      ‖Q‖ ≤ (Fintype.card I : ℝ)*M := by
  have hn (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x‖ ≤
      (Fintype.card I : ℝ)*M := by
    apply fourth_norm_le_of_directional_thirds b u hu x M
    intro i
    rw [← hT i x]
    exact (KAJ.q1.q1r _ _).trans (hTn i)
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y‖ ≤
          ((Fintype.card I : ℝ)*M)*dist x y^α := by
    have he := fourth_difference_le_of_directional_thirds b u hu x y (M*dist x y^α) (by
      intro i
      rw [← hT i x, ← hT i y]
      exact (KAJ.q1.norm_sub_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (hTn i) (Real.rpow_nonneg dist_nonneg _)))
    simpa only [mul_assoc] using he
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) :=
    (h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let Q₀ : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc ((Fintype.card I : ℝ)*M) hn
  have hN : 0 ≤ (Fintype.card I : ℝ)*M := mul_nonneg (Nat.cast_nonneg _) hM
  refine ⟨KAJ.q1.ofBounded hα Q₀ hh, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα Q₀ hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc hN hn) le_rfl)
theorem exists_fourth_holder_of_tangential_thirds [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) (k : I) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Tk : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b i)))) x)
    (hTk : ∀ x : S, KAJ.q1.value Tk x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b k)))) x)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hTn : ∀ i, i ≠ k → ‖T i‖ ≤ M) (hTkn : ‖Tk‖ ≤ N) :
    ∃ Q : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, KAJ.q1.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
      ‖Q‖ ≤ (Fintype.card I : ℝ)*(M+N) := by
  let U (i : I) := if i = k then Tk else T i
  have hU (i : I) (x : S) : KAJ.q1.value (U i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (b i)))) x := by
    by_cases hi : i = k
    · subst i
      simpa only [U, if_pos rfl] using hTk x
    · simpa only [U, if_neg hi] using hT i hi x
  have hUn (i : I) : ‖U i‖ ≤ M+N := by
    by_cases hi : i = k
    · simpa only [U, if_pos hi] using hTkn.trans (le_add_of_nonneg_left hM)
    · simpa only [U, if_neg hi] using (hTn i hi).trans (le_add_of_nonneg_right hN)
  exact exists_fourth_holder_of_directional_thirds b hα u hu U hU
    (add_nonneg hM hN) hUn
end KAD
end
end
section
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace KAG
open KAI KAJ KAE KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance flG1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance flS1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
local instance flG2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flG3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flG4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
theorem qq5209 {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : KAJ.q1 X F (α/2), (∀ x, KAJ.q1.value U x=f x) ∧ ‖U‖ ≤ 2*M := by
  obtain ⟨U,eU,hU⟩ := qvj hα hM f hf hb hh
  exact ⟨KAJ.q1.q2u hα U,eU,
    (KAJ.q1.qeP hα U).trans
      (mul_le_mul_of_nonneg_left hU (by norm_num))⟩
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAG
open KAI KAJ KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathTriple1_0 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pathTriple1_1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pathTriple2_0 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pathTriple2_1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pathTriple3_0 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pathTriple3_1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem _root_.KAE.qY.qJW
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAE.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ a : qR e lat r B₀ F₀ F₁,
      ∃ T : KAJ.q1 {x | r x ≤ 0} ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) (d.exponent/2),
        (∀ x, KAJ.q1.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M := by
  obtain ⟨R,hR,hthird⟩ := d.qJR e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  refine ⟨2*R,mul_pos (by norm_num) hR,?_⟩
  intro a
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add a.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  exact qq5209 d.exponent_pos.le hR.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird a).1 x x.property)
    (fun x y => (hthird a).2 x x.property y y.property)
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAG
open KAI KAC
theorem qoC {n : ℕ}
    {B₀ r : q0 n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (q7o B₀ r) := by
  exact (KAC.qhg n ∞).comp
    (KAB.qqM KAI.q3 (hB₀.add hr))
end KAG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAF
open KAJ KAE
def qvV {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]
    (α : ℝ) (f : X → F) (x₀ : X) : Prop :=
  ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
    ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α
local instance qq7010 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq7011 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq7012 (m : ℕ) : NormedAddCommGroup (KAE.q8l m) := inferInstance
local instance qq7013 (m : ℕ) : NormedSpace ℝ (KAE.q8l m) := inferInstance
local instance qq7014 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
local instance qq7015 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
end KAF
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAF
open KAE KAJ KAG
theorem qvV.congr {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {α : ℝ} {f g : E → F} {x₀ : E}
    (hf : qvV α f x₀) (hfg : f =ᶠ[𝓝 x₀] g) :
    qvV α g x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp hfg
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  rw [← he (lt_of_lt_of_le hx' (min_le_right _ _)),
    ← he (lt_of_lt_of_le hy' (min_le_right _ _))]
  exact hh x (lt_of_lt_of_le hx' (min_le_left _ _)) y
    (lt_of_lt_of_le hy' (min_le_left _ _))
end KAF
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAC KAB
local instance qq7016 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7017 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7018 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7019 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private theorem qKW {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (a : I → E → ℝ) (v x : E)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    qe (fun y => ∑ i, a i y) v x =
      ∑ i, qe (a i) v x := by
  unfold qe
  have he : (fun y => ∑ i, a i y) = ∑ i, a i := by
    funext y
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [Finset.sum_apply, sum_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) (fderiv_sum (u := Finset.univ) (fun i _ => ha i))
private theorem qq5441 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → ℝ) (v x : E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    qe (fun y => a y * b y) v x =
      a x * qe b v x + qe a v x * b x := by
  unfold qe
  change (fderiv ℝ (a * b) x) v = _
  rw [fderiv_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
theorem qq5442 {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (v x : EuclideanSpace ℝ I) :
    qe (q3f A u) v x =
      q3f A (qe u v) x +
      q3f
        (fun y i j => qe (fun z => A z i j) v y) u x := by
  have hentry (i j : I) : ContDiff ℝ 1 (fun y => A y i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hA i)) j
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hh (i j : I) : ContDiff ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    (hH.clm_apply contDiff_const).clm_apply contDiff_const
  unfold q3f
  rw [qKW _ v x (fun i =>
    (ContDiff.sum (fun j _ => (hentry i j).mul (hh i j))).differentiable one_ne_zero x)]
  simp_rw [qKW _ v x (fun j =>
    ((hentry _ j).mul (hh _ j)).differentiable one_ne_zero x)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [qq5441 _ _ v x ((hentry i j).differentiable one_ne_zero x)
    ((hh i j).differentiable one_ne_zero x)]
  congr 1
  congr 1
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x v = _
  rw [KAI.qkM hu.contDiffAt,
    KAF.q95 u hu]
end KAG
end
end
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAD KAC KAB
local instance qq7020 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7021 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7022 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7023 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
def qa5 (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j *
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ T x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ T x (EuclideanSpace.single i 1)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
theorem qKX (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : EuclideanSpace ℝ I) :
    q3f A (KAD.qh u T) x =
      q3f A (qe u (T x)) x +
        qa5 A u T x := by
  unfold q3f qa5
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [KAD.qgq hu hT, ql3 hu]
  ring
def qcf (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  qa5 A u T x -
    q3f (fun y i j => KAD.qh (fun z => A z i j) T y) u x
theorem qq5443 (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u f : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : EuclideanSpace ℝ I) (heq : q3f A u =ᶠ[𝓝 x] f) :
    q3f A (KAD.qh u T) x =
      KAD.qh f T x + qcf A u T x := by
  have hd := congrArg (fun L : EuclideanSpace ℝ I →L[ℝ] ℝ => L (T x))
    (heq.fderiv_eq (𝕜 := ℝ))
  change qe (q3f A u) (T x) x = _ at hd
  rw [qq5442 A u hA hu] at hd
  have hc := qKX A u T hu hT x
  have ht : q3f
      (fun y i j => qe (fun z => A z i j) (T x) y) u x =
      q3f
        (fun y i j => KAD.qh (fun z => A z i j) T y) u x := rfl
  rw [ht] at hd
  unfold qcf
  change _ = KAD.qh f T x at hd
  linarith
theorem qKY {k : WithTop ℕ∞}
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (hA : ContDiff ℝ k A)
    (hDu : ContDiff ℝ k (fderiv ℝ u)) (hHu : ContDiff ℝ k (fderiv ℝ (fderiv ℝ u)))
    (hDT : ContDiff ℝ k (fderiv ℝ T)) (hHT : ContDiff ℝ k (fderiv ℝ (fderiv ℝ T))) :
    ContDiff ℝ k (qa5 A u T) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    (((hHu.clm_apply contDiff_const).clm_apply (hDT.clm_apply contDiff_const)).add
      ((hHu.clm_apply contDiff_const).clm_apply (hDT.clm_apply contDiff_const)) |>.add
        (hDu.clm_apply ((hHT.clm_apply contDiff_const).clm_apply contDiff_const)))
theorem qq5444
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (hA : ContDiff ℝ 2 A)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 3 T) :
    ContDiff ℝ 1 (qcf A u T) := by
  have hDu : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hHu : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
  have hDT : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hHT : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hDT.fderiv_right (by norm_num)
  apply (qKY A u T (hA.of_le (by norm_num))
    (hDu.of_le (by norm_num)) hHu (hDT.of_le (by norm_num)) hHT).sub
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (KAD.q3q (contDiff_pi.mp (contDiff_pi.mp hA i) j)
    (hT.of_le (by norm_num)) (by norm_num)).mul
      ((hHu.clm_apply contDiff_const).clm_apply contDiff_const)
end Indexed
def qgO {n : ℕ} (u f : q0 n 4 → ℝ)
    (T : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  KAD.qh f T x +
    qa5 (fun y => q1d (q4 KAI.q3 u y)) u T x
theorem qq5445 {n : ℕ} (u f : q0 n 4 → ℝ)
    (T : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : q0 n 4) (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => KAC.qa n (q4 KAI.q3 u y)) =ᶠ[𝓝 x] f) :
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh u T) x = qgO u f T x := by
  rw [qKX _ u T hu hT x]
  unfold qgO
  congr 1
  rw [qjP _
    (q29 hu (m := 2) (by norm_num) (T x)).contDiffAt]
  exact qff hu (T x) hf heq
def qdM {n : ℕ} (u f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  KAD.qh (qgO u f T) S x +
    qcf (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh u T) S x
theorem qq5446 {n : ℕ} (u f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 4 u) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hf : ContDiff ℝ 1 f) (x : q0 n 4)
    (heq : (fun y => KAC.qa n (q4 KAI.q3 u y)) =ᶠ[𝓝 x] f) :
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh (KAD.qh u T) S) x = qdM u f T S x := by
  apply qq5443
    (fun y => q1d (q4 KAI.q3 u y)) (KAD.qh u T)
    (qgO u f T) S
    ((qdB n 1).comp
      (KAB.q9g KAI.q3 (hu.of_le (by norm_num))))
    (KAD.q3q hu hT (by norm_num)) hS x
  filter_upwards [heq.eventuallyEq_nhds] with y hy
  exact qq5445 u f T (hu.of_le (by norm_num))
    (hT.of_le (by norm_num)) y (hf.differentiable one_ne_zero y) hy
theorem qq5447 {n : ℕ} (u f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (qdM u f T S) := by
  have hA : ContDiff ℝ 2 (fun y => q1d (q4 KAI.q3 u y)) :=
    (qdB n 2).comp (qq4401 KAI.q3 hu)
  have hDu : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hHu : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
  have hDT : ContDiff ℝ 3 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hHT : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ T)) := hDT.fderiv_right (by norm_num)
  have hfirst : ContDiff ℝ 2 (qgO u f T) :=
    (KAD.q3q hf (hT.of_le (by norm_num)) (by norm_num)).add
      (qKY _ u T hA (hDu.of_le (by norm_num)) hHu
        (hDT.of_le (by norm_num)) hHT)
  exact (KAD.q3q hfirst (hS.of_le (by norm_num)) (by norm_num)).add
    (qq5444 _ (KAD.qh u T) S hA
      (KAD.q3q hu (hT.of_le (by norm_num)) (by norm_num)) hS)
end KAG
end
end
section
noncomputable section
open Set Module Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAD KAC KAJ
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem q6.qh {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u : E → ℝ} {T : E → E} (hu : q6 e b u) (hT : q6 e b T) :
    q6 e b (KAD.qh u T) := by
  intro x l
  unfold KAD.qh
  rw [hu.fderiv x l, hT x l]
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
  {e : EuclideanSpace ℝ I ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end Indexed
section Moore
variable {n : ℕ} {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end Moore
end KAG
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAD KAC KAJ
local instance qq7123 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7124 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7125 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7126 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5491 {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u v : EuclideanSpace ℝ I → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ I) :
    q3f A (fun y => u y - v y) x =
      q3f A u x - q3f A v x := by
  unfold q3f
  rw [KAE.qtv u v hu hv x]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem qq5492 {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (q3f A u) := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    ((hH.clm_apply contDiff_const).clm_apply contDiff_const)
def q82 {n : ℕ} (u B f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  qdM u f T S x -
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh (KAD.qh B T) S) x
theorem qL7 {n : ℕ} (u B f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 4 B)
    (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S) (hf : ContDiff ℝ 1 f)
    (x : q0 n 4)
    (heq : (fun y => KAC.qa n (q4 KAI.q3 u y)) =ᶠ[𝓝 x] f) :
    qM (q4 KAI.q3 u)
      (KAD.qh (KAD.qh (fun y => u y - B y) T) S) x =
        q82 u B f T S x := by
  have huT : ContDiff ℝ 3 (KAD.qh u T) := KAD.q3q hu hT (by norm_num)
  have hBT : ContDiff ℝ 3 (KAD.qh B T) := KAD.q3q hB hT (by norm_num)
  have huTS : ContDiff ℝ 2 (KAD.qh (KAD.qh u T) S) :=
    KAD.q3q huT hS (by norm_num)
  have hBTS : ContDiff ℝ 2 (KAD.qh (KAD.qh B T) S) :=
    KAD.q3q hBT hS (by norm_num)
  rw [KAD.qnN (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    KAD.qnN (huT.differentiable (by norm_num)) (hBT.differentiable (by norm_num)),
    ← qjP _ (huTS.sub hBTS).contDiffAt,
    qq5491 _ _ _ huTS hBTS x,
    qq5446 u f T S hu hT hS hf x heq]
  rfl
theorem qq5493 {n : ℕ} (u B f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 5 B) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (q82 u B f T S) := by
  have hBT : ContDiff ℝ 4 (KAD.qh B T) := KAD.q3q hB hT (by norm_num)
  have hBTS : ContDiff ℝ 3 (KAD.qh (KAD.qh B T) S) :=
    KAD.q3q hBT hS (by norm_num)
  exact (qq5447 u f T S hu hf hT hS).sub
    (qq5492 _ _ ((qdB _ 1).comp
      (KAB.q9g KAI.q3 (hu.of_le (by norm_num)))) hBTS)
variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAG
open KAI KAJ KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def BackgroundBound {e : q0 n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : q0 n 4 → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ T S : q0 n 4 → q0 n 4, ContDiff ℝ 4 T → ContDiff ℝ 4 S →
    q6 e lat T → q6 e lat S →
    ∃ C > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, KAJ.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C
theorem _root_.KAE.qY.qL8
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [hbg : Fact (KAG.BackgroundBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S) :
    ∃ C > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, KAJ.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := hbg.out T S hT hS hTp hSp
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace KAG
open KAI KAJ KAE KAC KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
def TangentBound {e : q0 n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : q0 n 4 → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ T S : q0 n 4 → q0 n 4, ContDiff ℝ 4 T → ContDiff ℝ 4 S →
    q6 e lat T → q6 e lat S →
    (∀ x, r x=0 → fderiv ℝ r x (T x)=0) →
    (∀ x, r x=0 → fderiv ℝ r x (S x)=0) →
    ∃ M > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ KAJ.q2.q2a e lat ∧
        (∀ x : {x | r x ≤ 0}, KAD.qh (KAD.qh s.u T) S x = KAJ.q2.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (KAD.qh (KAD.qh s.u T) S) x = KAJ.q2.qs U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u T) S)) x =
            KAJ.q2.qt U x)
theorem _root_.KAE.qY.qLb
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [htan : Fact (KAG.TangentBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 (n+1) 4) → (q0 (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ∃ M > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ KAJ.q2.q2a e lat ∧
        (∀ x : {x | r x ≤ 0}, KAD.qh (KAD.qh s.u T) S x = KAJ.q2.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (KAD.qh (KAD.qh s.u T) S) x = KAJ.q2.qs U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u T) S)) x =
            KAJ.q2.qt U x) := htan.out T S hT hS hTp hSp hTtan hStan
end KAG
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAD KAE KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq7185 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7186 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7187 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7188 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7189 :
    NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance qq7190 :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
private theorem qq5529
    (A : (q0 n 4) → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : Continuous A)
    (q : (q0 n 4) → ℝ) (hq : ContDiff ℝ 2 q) : Continuous (qM A q) := by
  have hHq : Continuous (q4 KAI.q3 q) :=
    q7e KAI.q3 hq
  have hc := (KAC.q9d n).comp (hA.prodMk hHq)
  change Continuous (fun x => KAC.qr n (A x) (q4 KAI.q3 q x))
  exact hc
private theorem qR.qq5530
    {e : (q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (q0 n 4) → ℝ}
    (s : qR e lat r B₀ F₀ F₁)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T W : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {x : (q0 n 4)} (hx : r x < 0) :
    qM (q4 KAI.q3 (fun y => B₀ y+s.u y))
      (KAD.qh (KAD.qh s.u T) W) x =
    q82 (fun y => B₀ y+s.u y) B₀
      (q1a F₀ F₁ s.t) T W x := by
  have hsource := qL7 (fun y => B₀ y+s.u y) B₀
    (q1a F₀ F₁ s.t) T W (hB₀.add s.smooth) hB₀ hT hW
    ((q7n hF₀ hF₁ s.t).of_le (by norm_num)) x (by
      filter_upwards [(isOpen_lt hr continuous_const).mem_nhds hx] with y hy
      exact s.equation y hy)
  have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
  rw [hsub] at hsource
  exact hsource
theorem qR.qq5531
    {e : (q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (q0 n 4) → ℝ}
    (s : qR e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 5 B₀) (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (T W : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 4 T) (hW : ContDiff ℝ 3 W) :
    ∀ x, r x ≤ 0 →
      KAD.qp
        (fun y => q1c (q4 KAI.q3 (fun z => B₀ z+s.u z) y))
        (KAD.qh (KAD.qh s.u T) W) x =
      q82 (fun y => B₀ y+s.u y) B₀
        (q1a F₀ F₁ s.t) T W x := by
  let ψ := fun y => B₀ y+s.u y
  let q := KAD.qh (KAD.qh s.u T) W
  have hψ : ContDiff ℝ 4 ψ := (hB₀.of_le (by norm_num)).add s.smooth
  have hq₁ : ContDiff ℝ 3 (KAD.qh s.u T) :=
    KAD.q3q s.smooth (hT.of_le (by norm_num)) (by norm_num)
  have hq : ContDiff ℝ 2 q :=
    KAD.q3q hq₁ (hW.of_le (by norm_num)) (by norm_num)
  have hleft : Continuous (qM (q4 KAI.q3 ψ) q) :=
    qq5529 _
      (q7e KAI.q3 (hψ.of_le (by norm_num))) q hq
  have hright : Continuous (q82 ψ B₀
      (q1a F₀ F₁ s.t) T W) :=
    (qq5493 ψ B₀ _ T W hψ hB₀
      ((hF₀.const_smul (1-s.t)).add (hF₁.const_smul s.t)) hT hW).continuous
  have heq : ∀ x, r x ≤ 0 →
      qM (q4 KAI.q3 ψ) q x =
        q82 ψ B₀ (q1a F₀ F₁ s.t) T W x := by
    apply qdl hr hreg hleft hright
    intro x hx
    exact s.qq5530 hr.continuous (hB₀.of_le (by norm_num))
      (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T W
      (hT.of_le (by norm_num)) (hW.of_le (by norm_num))
      (q8Y hreg hx)
  intro x hx
  exact (quc _ hq x).trans (heq x hx)
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace KAE
open KAG KAI KAJ KAD KAC
variable {n : ℕ} {P V ι I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [Fintype I]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance qq7191 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7192 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7193 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7194 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem qY.qq5532
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htan : Fact (KAG.TangentBound d)]
    [hbg : Fact (KAG.BackgroundBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (KAG.q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T : I → (KAG.q0 (n+1) 4) → (KAG.q0 (n+1) 4)) (hT : ∀ i, ContDiff ℝ 4 (T i))
    (hTp : ∀ i, KAG.q6 e lat (T i)) (k : I)
    (htan : ∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0) :
    ∃ M > 0, ∃ Q > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧
        (∀ x, KAJ.q2.value U x = KAD.qh (KAD.qh s.u (T i)) (T j) x) ∧
        (∀ x, KAJ.q2.qs U x =
          fderiv ℝ (KAD.qh (KAD.qh s.u (T i)) (T j)) x) ∧
        (∀ x, KAJ.q2.qt U x =
          fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u (T i)) (T j))) x)) ∧
      ∃ R : I → KAJ.q1 {x | r x ≤ 0} ℝ (d.exponent/2),
        (∀ i, ‖R i‖ ≤ Q) ∧
        (∀ i (x : {x | r x ≤ 0}), KAJ.q1.value (R i) x =
          KAD.qp (fun y => KAG.q1c
            (KAG.q4 KAI.q3 (fun z => B₀ z+s.u z) y))
            (KAD.qh (KAD.qh s.u (T i)) (T k)) x) := by
  classical
  let J := {ij : I × I // ij.1 ≠ k ∧ ij.2 ≠ k}
  have hex (ij : J) := d.qLb e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ (T ij.val.1) (T ij.val.2)
    (hT _) (hT _) (hTp _) (hTp _) (htan _ ij.property.1) (htan _ ij.property.2)
  choose M hM hjets using hex
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  have hrex (i : I) := d.qL8 (by omega) e lat hK
    hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
    (T i) (T k) (hT i) (hT k) (hTp i) (hTp k)
  choose Q hQ hsource using hrex
  let M₀ := (∑ ij, M ij)+1
  let Q₀ := (∑ i, Q i)+1
  have hM₀ : 0 < M₀ := by
    have hs : 0 ≤ ∑ ij, M ij := Finset.sum_nonneg (fun ij _ => (hM ij).le)
    dsimp [M₀]; linarith
  have hQ₀ : 0 < Q₀ := by
    have hs : 0 ≤ ∑ i, Q i := Finset.sum_nonneg (fun i _ => (hQ i).le)
    dsimp [Q₀]; linarith
  have hMM (ij : J) : M ij ≤ M₀ := by
    have hs : M ij ≤ ∑ j, M j :=
      Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ ij)
    dsimp [M₀]; linarith
  have hQQ (i : I) : Q i ≤ Q₀ := by
    have hs : Q i ≤ ∑ j, Q j :=
      Finset.single_le_sum (fun j _ => (hQ j).le) (Finset.mem_univ i)
    dsimp [Q₀]; linarith
  refine ⟨M₀,hM₀,Q₀,hQ₀,?_⟩
  intro s
  constructor
  · intro i hi j hj
    let ij : J := ⟨(i,j),hi,hj⟩
    obtain ⟨U,hUn,_,hU,hU₁,hU₂⟩ := hjets ij s
    exact ⟨U,hUn.trans (hMM ij),fun x => (hU x).symm,
      fun x => (hU₁ x).symm,fun x => (hU₂ x).symm⟩
  · choose F hF hFn using (fun i => hsource i s)
    refine ⟨fun i => (F i).val,fun i => (hFn i).trans (hQQ i),?_⟩
    intro i x
    exact (hF i x).trans (s.qq5531
      (hr.of_le (by simp)) hreg hB₀ hF₀ hF₁ (T i) (T k)
      (hT i) ((hT k).of_le (by norm_num)) x x.property).symm
end KAE
end
end
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise
namespace KAE
open KAG KAI KAJ
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq7195 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7196 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7197 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7198 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7199 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4)) := inferInstance
local instance qq7200 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4)) := inferInstance
theorem qY.qq5533
    {e : (KAG.q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK) :
    ∃ N > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      ∃ A : KAJ.q1 {x | r x ≤ 0} ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4)) (d.exponent/2),
        (∀ x, KAJ.q1.value A x =
          KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x)) ∧ ‖A‖ ≤ N := by
  have hg : ContDiff ℝ 1 (fun H : (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ =>
      KAG.q1c (KAG.q1P KAI.q3 H)) :=
    (KAG.qb6 n 1).comp (KAG.q1P (m := n) KAI.q3).contDiff
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hd : 0 ≤ d.normBound := d.normBound_pos.le
  have hR : 0 ≤ 2*d.normBound := by positivity
  obtain ⟨C,hC,hcomp⟩ := KAJ.q1.qdg
    (X := {x | r x ≤ 0}) hg hα hR
  refine ⟨C*(1+2*d.normBound)+1,by positivity,?_⟩
  intro s
  let J := KAJ.q2.q2u d.exponent_pos.le (d.jets s)
  let U := KAJ.q2.q2w J
  have hUn : ‖U‖ ≤ 2*d.normBound :=
    (KAJ.q2.qaJ J).trans
      ((KAJ.q2.qeP d.exponent_pos.le (d.jets s)).trans
        (mul_le_mul_of_nonneg_left (d.jet_norm s) (by norm_num)))
  obtain ⟨A,hA,hAn⟩ := hcomp U hUn
  refine ⟨A,?_,?_⟩
  · intro x
    rw [hA]
    change KAG.q1c (KAG.q1P KAI.q3 (KAJ.q2.qt J x)) = _
    rw [KAJ.q2.qu7,d.jet_second]
    rfl
  · calc
      ‖A‖ ≤ C*(1+‖U‖) := hAn
      _ ≤ C*(1+2*d.normBound) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hUn) hC
      _ ≤ C*(1+2*d.normBound)+1 := by linarith
end KAE
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ KAG
variable {I A : Type*} [Fintype I] [DecidableEq I]
local instance qq7201 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7202 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7203 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7204 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7205 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7206 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
theorem qq5534
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (B : (EuclideanSpace ℝ I) → ℝ) (hB : ContDiff ℝ 4 B)
    {α R₂ R₃ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (u : A → (EuclideanSpace ℝ I) → ℝ) (hu : ∀ a, ContDiff ℝ 3 (u a))
    (U : A → KAJ.q2 (F := ℝ) hΩK α) (hUn : ∀ a, ‖U a‖ ≤ R₂)
    (hU₀ : ∀ a (x : K), KAJ.q2.value (U a) x = u a x)
    (hU₁ : ∀ a (x : K), KAJ.q2.qs (U a) x = fderiv ℝ (u a) x)
    (hU₂ : ∀ a (x : K), KAJ.q2.qt (U a) x = fderiv ℝ (fderiv ℝ (u a)) x)
    (T : A → KAJ.q1 K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hTn : ∀ a, ‖T a‖ ≤ R₃)
    (hT : ∀ a (x : K), KAJ.q1.value (T a) x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u a))) x) :
    ∃ N > 0, ∀ a,
      KAG.q3E (fun z => u a (G z)-B (G z)) (closure S) α N ∧
      ∃ D : KAJ.q1 (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, KAJ.q1.value D x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => u a (G z)-B (G z)))) x) ∧ ‖D‖ ≤ N := by
  obtain ⟨V,hV,hlower⟩ := qJA G
    (hG.of_le (by norm_num)) B (hB.of_le (by norm_num)) hcompact hSc.closure hGK
    (hΩK := hΩK) hα hα1 hR₂
  obtain ⟨C,hC,hchart⟩ := qId hΩK hS hSc
    hcompact hdiam hG hGK hGΩ B hB hα hα1
  let N := V+C*(1+R₂+R₃)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hVN : V ≤ N := by
    have ht : 0 ≤ C*(1+R₂+R₃) := by positivity
    dsimp [N]; linarith
  have hCN : C*(1+R₂+R₃) ≤ N := by dsimp [N]; linarith
  refine ⟨N,hN,?_⟩
  intro a
  have hlo := hlower (u a) ((hu a).of_le (by norm_num)) (U a) (hUn a)
    (hU₀ a) (hU₁ a) (hU₂ a)
  refine ⟨qJz hlo hVN,?_⟩
  obtain ⟨D,hD,hDn⟩ := hchart (U a) (u a) (hu a) (hU₁ a) (hU₂ a) (T a) (hT a)
  refine ⟨D,hD,hDn.trans (le_trans ?_ hCN)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hUn a)) (hTn a)) hC.le
end KAD
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAE
open KAG KAI KAJ KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance jetTriple1_0 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jetTriple1_1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jetTriple2_0 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jetTriple2_1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jetTriple3_0 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jetTriple3_1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qY.qLe
    (hn : 1 ≤ n) (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAE.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (G : (KAG.q0 n 4) → (KAG.q0 n 4)) (hG : ContDiff ℝ 4 G)
    {S : Set (KAG.q0 n 4)} (hS : IsOpen S) (hSc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0}) :
    ∃ N > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      KAG.q3E (s.u ∘ G) (closure S) (d.exponent/2) N ∧
      ∃ D : KAJ.q1 (closure S) ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) (d.exponent/2),
        (∀ x : closure S, KAJ.q1.value D x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (s.u ∘ G))) x) ∧ ‖D‖ ≤ N := by
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  have hd : 0 < d.normBound := d.normBound_pos
  obtain ⟨R,hR,hthird⟩ := d.qJW hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  choose T hT hTn using hthird
  let U := fun s => KAJ.q2.q2u d.exponent_pos.le (d.jets s)
  have hUn (s) : ‖U s‖ ≤ 2*d.normBound :=
    (KAJ.q2.qeP d.exponent_pos.le (d.jets s)).trans
      (mul_le_mul_of_nonneg_left (d.jet_norm s) (by norm_num))
  have hU₀ s : ∀ x, KAJ.q2.value (U s) x = B₀ x+s.u x := by
    simpa only [U,KAJ.q2.qu6] using d.jet_value s
  have hU₁ s : ∀ x, KAJ.q2.qs (U s) x = fderiv ℝ (fun y => B₀ y+s.u y) x := by
    simpa only [U,KAJ.q2.qHu] using d.jet_first s
  have hU₂ s : ∀ x, KAJ.q2.qt (U s) x =
      fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x := by
    simpa only [U,KAJ.q2.qu7] using d.jet_second s
  obtain ⟨N,hN,hout⟩ := KAD.qq5534 hΩK hS hSc hcompact hdiam
    hG hGK hGΩ B₀ hB₀ hα hα1 (by positivity : 0 ≤ 2*d.normBound) hR.le
    (fun s : KAG.qR e lat r B₀ F₀ F₁ => fun y => B₀ y+s.u y)
    (fun s => (hB₀.add s.smooth).of_le (by norm_num)) U hUn hU₀ hU₁ hU₂ T hTn hT
  refine ⟨N,hN,?_⟩
  intro s
  have hsub : (fun z => (B₀ (G z)+s.u (G z))-B₀ (G z)) = s.u ∘ G := by
    funext z; dsimp only [Function.comp_apply]; ring
  simpa only [hsub] using hout s
end KAE
end
end
section
open Set
noncomputable section
namespace KAD
open KAG KAI KAF KAJ
private abbrev fourthJetHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (KAJ.q1 X Y α) :=
  inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthJetFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetFourthGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetFourthSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetNorm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :=
  fourthJetHolderNorm _ _ α
theorem exists_uniform_normal_third_holder
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → KAJ.q1 S ℝ α)
        (R : KAJ.q1 S ℝ α) (T : I → KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (T i) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖T i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, KAG.q3f a
        (KAG.qe (KAG.qe u (EuclideanSpace.single k 1))
          (EuclideanSpace.single k 1)) x = KAJ.q1.value R x) →
      ∃ W : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, KAJ.q1.value W x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single k 1)))) x) ∧
            ‖W‖ ≤ C*(M+Q) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := qq4927 (I := I) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  let B (i : I) := q1M (T i) (EuclideanSpace.single k 1)
  have hB (i : I) (hi : i ≠ k) (x : S) : KAJ.q1.value (B i) x =
      fderiv ℝ (fderiv ℝ (KAG.qe
        (KAG.qe u (EuclideanSpace.single k 1)) (EuclideanSpace.single i 1))) x := by
    dsimp only [B]
    rw [qjO, hT i hi x,
      KAF.q95 _ (KAG.q29 hu (by norm_num) _)]
    have hc : KAG.qe (KAG.qe u (EuclideanSpace.single i 1))
        (EuclideanSpace.single k 1) =
        KAG.qe (KAG.qe u (EuclideanSpace.single k 1))
          (EuclideanSpace.single i 1) := by
      funext y
      exact KAG.qkU (hu.of_le (by norm_num)) _ _ y
    rw [hc]
  have hBn (i : I) (hi : i ≠ k) : ‖B i‖ ≤ M :=
    (q3U _ (by simp)).trans (hTn i hi)
  obtain ⟨Tn,hTnval,hTnnorm⟩ := hrecover S (KAG.qe u (EuclideanSpace.single k 1))
    (KAG.q29 hu (by norm_num) _) k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  exact ⟨Tn,hTnval,hTnnorm⟩
theorem exists_uniform_fourth_holder
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → KAJ.q1 S ℝ α)
        (R : KAJ.q1 S ℝ α) (T : I → KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (T i) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖T i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, KAG.q3f a
        (KAG.qe (KAG.qe u (EuclideanSpace.single k 1))
          (EuclideanSpace.single k 1)) x = KAJ.q1.value R x) →
      q36 S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_normal_third_holder (I := I) hα hμ hN
  let d : ℝ := Fintype.card I
  refine ⟨1+d*(1+C), by dsimp only [d]; positivity, ?_⟩
  intro S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  obtain ⟨Tn,hTnval,hTnnorm⟩ := hrecover S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  have hT' : ∀ i, i ≠ k → ∀ x : S, KAJ.q1.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.basisFun I ℝ i)))) x := by
    simpa only [EuclideanSpace.basisFun_apply] using hT
  have hTnval' : ∀ x : S, KAJ.q1.value Tn x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.basisFun I ℝ k)))) x := by
    simpa only [EuclideanSpace.basisFun_apply] using hTnval
  have hb : q36 S α u (d*(M+C*(M+Q))) :=
    exists_fourth_holder_of_tangential_thirds
    (EuclideanSpace.basisFun I ℝ) k hα u hu T Tn hT' hTnval'
    hM (mul_nonneg hC.le (add_nonneg hM hQ)) hTn hTnnorm
  apply hb.mono
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  nlinarith [mul_nonneg hd hQ]
end KAD
end
end
section
open Set
noncomputable section
namespace KAD
open KAG KAJ
private abbrev fourthTanHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (KAJ.q1 X Y α) :=
  inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthTanFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanFourthGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanFourthSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanNorm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :=
  fourthTanHolderNorm _ _ α
theorem exists_uniform_fourth_holder_of_double_tangential
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → KAJ.q1 S ℝ α)
        (R : I → KAJ.q1 S ℝ α)
        (B : I × I → KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), KAJ.q1.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, KAJ.q1.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (KAG.qe
          (KAG.qe u (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ a x k k) →
      (∀ i (x : S), KAG.q3f a
        (KAG.qe (KAG.qe u (EuclideanSpace.single i 1))
          (EuclideanSpace.single k 1)) x = KAJ.q1.value (R i) x) →
      q36 S α u (C*(M+Q)) := by
  classical
  obtain ⟨C₃,hC₃,hthird⟩ := qq4927 (I := I) hα hμ hN
  obtain ⟨C₄,hC₄,hfourth⟩ := exists_uniform_fourth_holder (I := I) hα hμ hN
  refine ⟨C₄*(C₃+1), mul_pos hC₄ (by linarith), ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  have hbound : 0 ≤ C₃*(M+Q) := mul_nonneg hC₃.le (add_nonneg hM hQ)
  have hex (i : I) : ∃ T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (i ≠ k → ∀ x : S, KAJ.q1.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (KAG.qe u (EuclideanSpace.single i 1)))) x) ∧
      ‖T‖ ≤ C₃*(M+Q) := by
    by_cases hi : i = k
    · exact ⟨0, fun h => (h hi).elim, by simpa only [norm_zero] using hbound⟩
    · obtain ⟨T,hT,hTn⟩ := hthird S (KAG.qe u (EuclideanSpace.single i 1))
        (KAG.q29 hu (by norm_num) _) k a A (R i) (fun j => B (i,j))
        hA hAn (hB i hi) M Q hM hQ (hBn i hi) (hRn i) hpos (heq i)
      exact ⟨T, fun _ => hT, hTn⟩
  choose T hT hTn using hex
  have hW := hfourth S u hu k a A (R k) T hA hAn hT
    (C₃*(M+Q)) Q hbound hQ (fun i _ => hTn i) (hRn k) hpos (heq k)
  apply hW.mono
  have hinner : C₃*(M+Q)+Q ≤ (C₃+1)*(M+Q) := by nlinarith
  calc
    C₄*(C₃*(M+Q)+Q) ≤ C₄*((C₃+1)*(M+Q)) := mul_le_mul_of_nonneg_left hinner hC₄.le
    _ = (C₄*(C₃+1))*(M+Q) := by ring
end KAD
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace KAD
open KAJ KAG KAE
variable {m : ℕ}
local instance qq7207 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7208 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7209 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7210 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7211 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) := inferInstance
local instance qq7212 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) := inferInstance
theorem qq5535
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (A : KAJ.q1 S ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) α)
        (R : Fin m → KAJ.q1 S ℝ α)
        (B : Fin m × Fin m → KAJ.q1 S ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
      (∀ x : S, KAJ.q1.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, KAJ.q1.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (KAG.qe
          (KAG.qe u (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)) →
      (∀ i (x : S), qp a
        (KAG.qe (KAG.qe u (EuclideanSpace.single i 1))
          (EuclideanSpace.single k 1)) x = KAJ.q1.value (R i) x) →
      q36 S α u (C*(M+Q)) := by
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_fourth_holder_of_double_tangential
    (I := Fin m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  let AM := KAJ.q1.mapCLM KAE.qdH A
  have hAM : ‖AM‖ ≤ N := by
    apply (KAJ.q1.norm_map_le KAE.qdH A).trans
    exact (mul_le_mul_of_nonneg_right KAE.qIs
      (norm_nonneg A)).trans (by simpa only [one_mul] using hAn)
  let AC (p : Fin m × Fin m) := KAJ.q1.mapCLM (KAE.qeQ p.1 p.2) AM
  have hAC (p : Fin m × Fin m) : ‖AC p‖ ≤ N :=
    (qIx hα AM p.1 p.2).trans hAM
  have hACval (p : Fin m × Fin m) (x : S) : KAJ.q1.value (AC p) x =
      KAE.q3F (a x) p.1 p.2 := by
    change KAE.q3F (KAJ.q1.value A x) p.1 p.2 = _
    rw [hA]
  apply hrecover S u hu k (fun y => KAE.q3F (a y)) AC R B
    hACval hAC hB M Q hM hQ hBn hRn hpos
  intro i x
  have hq : ContDiff ℝ 2 (KAG.qe
      (KAG.qe u (EuclideanSpace.single i 1)) (EuclideanSpace.single k 1)) :=
    KAG.q29
      (KAG.q29 hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _
  exact (KAE.qnX a _ hq x (hsym x)).symm.trans (heq i x)
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAK
open KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qq5537
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] KAD.q26 G P v)
    (hS : S =ᶠ[𝓝 (G z)] KAD.q26 G P w) :
    KAD.qh (KAD.qh u T) S (G z) =
      fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z w v := by
  have he : KAD.qh u T =ᶠ[𝓝 (G z)]
      KAD.qh u (KAD.q26 G P v) := by
    filter_upwards [hT] with y hy
    simp only [KAD.qh, hy]
  change fderiv ℝ (KAD.qh u T) (G z) (S (G z)) = _
  rw [he.fderiv_eq, hS.eq_of_nhds]
  simpa only [KAD.qgv, KAD.q26, hinv.eq_of_nhds, id_eq] using
    KAD.qnP hG hP hu v w z hinv
omit [FiniteDimensional ℝ E] in
theorem qLg
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] KAD.q26 G P v)
    (hS : S =ᶠ[𝓝 (G z)] KAD.q26 G P w) :
    (fun y ↦ KAD.qh (KAD.qh u T) S (G y)) =ᶠ[𝓝 z]
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun x ↦ u (G x))) y w v) := by
  have hTn := (hG.continuous.tendsto z).eventually hT.eventuallyEq_nhds
  have hSn := (hG.continuous.tendsto z).eventually hS.eventuallyEq_nhds
  filter_upwards [hinv.eventuallyEq_nhds, hTn, hSn] with y hy hTy hSy
  exact qq5537 hG hP hu v w y hy hTy hSy
end KAK
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAJ KAG KAK
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq7213 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7214 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7215 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7216 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7217 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7218 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qq5538 {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (v w x h : E) :
    fderiv ℝ (KAG.qe (KAG.qe u v) w) x h =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x h w v := by
  have he : KAG.qe (KAG.qe u v) w =
      fun y => fderiv ℝ (fderiv ℝ u) y w v := by
    funext y
    exact KAG.q4N (hu.of_le (by norm_num)) w v y
  rw [he]
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h2 := h1.clm_apply (hasFDerivAt_const v x)
  rw [h2.fderiv]
  simp
variable {X : Type*} [MetricSpace X] {α : ℝ}
def qLh (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : KAJ.q1 X E α) (v w : E) : KAJ.q1 X ℝ α :=
  q1M (q1M (KAJ.q1.action hα D V) w) v
omit [FiniteDimensional ℝ E] in
theorem qq5539 (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : KAJ.q1 X E α) {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖qLh hα D V v w‖ ≤ 2*‖D‖*‖V‖ := by
  exact (q3U _ hv).trans
    ((q3U _ hw).trans (KAJ.q1.q4T hα D V))
theorem qq5540
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 2 G)
    (hP : ContDiff ℝ 1 P) {q f : E → ℝ} (hq : ContDiff ℝ 2 q)
    (hf : ContDiff ℝ 3 f) {S : Set E} (hα : 0 ≤ α)
    (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S, (q ∘ G) =ᶠ[𝓝 x]
      KAG.qe (KAG.qe f v) w)
    (F : KAJ.q1 S ℝ α)
    (D : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : KAJ.q1 S E α)
    (hF : ∀ x : S, KAJ.q1.value F x = qp A q (G x))
    (hD : ∀ x : S, KAJ.q1.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)
    (hV : ∀ x : S, KAJ.q1.value V x = q5W A G P x) :
    ∃ R : KAJ.q1 S ℝ α,
      (∀ x : S, qp
        (fun y => qP (fderiv ℝ P (G y)) (A (G y)))
        (KAG.qe (KAG.qe f v) w) x = KAJ.q1.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  refine ⟨F + qLh hα D V v w, ?_, ?_⟩
  · intro x
    have hg := heq x x.property
    rw [← qcY _ hg]
    have ht := qu9 A
      (hP.differentiable (by norm_num) (G x)) hG.contDiffAt hq.contDiffAt
      (hinv x x.property)
    change qp _ (fun y => q (G y)) x = _
    rw [ht]
    change qp A q (G x) + fderiv ℝ (q ∘ G) x
      (q5W A G P x) = _
    rw [hg.fderiv_eq, qq5538 hf]
    change _ = KAJ.q1.value F x + KAJ.q1.value D x (KAJ.q1.value V x) w v
    rw [hF,hD,hV]
  · exact (norm_add_le _ _).trans (add_le_add le_rfl
      (qq5539 hα D V hv hw))
theorem qq5541
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G)
    (hP : ContDiff ℝ 3 P) {u : E → ℝ} (hu : ContDiff ℝ 4 u)
    {T W : E → E} (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {S : Set E} (hα : 0 ≤ α) (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hTg : ∀ x ∈ S, T =ᶠ[𝓝 (G x)] q26 G P v)
    (hWg : ∀ x ∈ S, W =ᶠ[𝓝 (G x)] q26 G P w)
    (F : KAJ.q1 S ℝ α)
    (D : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : KAJ.q1 S E α)
    (hF : ∀ x : S, KAJ.q1.value F x =
      qp A (qh (qh u T) W) (G x))
    (hD : ∀ x : S, KAJ.q1.value D x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x)
    (hV : ∀ x : S, KAJ.q1.value V x = q5W A G P x) :
    ∃ R : KAJ.q1 S ℝ α,
      (∀ x : S, qp
        (fun y => qP (fderiv ℝ P (G y)) (A (G y)))
        (KAG.qe (KAG.qe (u ∘ G) v) w) x = KAJ.q1.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  have hq : ContDiff ℝ 2 (qh (qh u T) W) :=
    q3q (q3q hu hT (by norm_num)) hW (by norm_num)
  apply qq5540 A (hG.of_le (by norm_num)) (hP.of_le (by norm_num))
    hq ((hu.comp hG).of_le (by norm_num)) hα v w hv hw hinv ?_ F D V hF hD hV
  intro x hx
  have he := KAK.qLg (hG.of_le (by norm_num)) hP
    (hu.of_le (by norm_num)) v w x (hinv x hx) (hTg x hx) (hWg x hx)
  filter_upwards [he] with y hy
  change qh (qh u T) W (G y) = _
  rw [KAG.q4N ((hu.comp hG).of_le (by norm_num))]
  exact hy
end KAD
end
end
section
noncomputable section
open Set
namespace KAE
open KAG KAD KAJ
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem qLi (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (v w : E) :
    KAG.qe (KAG.qe (u ∘ e) v) w =
      (KAG.qe (KAG.qe u (e v)) (e w)) ∘ e := by
  rw [qgz e u (hu.differentiable (by norm_num)),
    qgz e (KAG.qe u (e v))
      ((KAG.q29 hu (m := 1) (by norm_num) _).differentiable (by norm_num))]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem qq5542 (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (v w : E) (R : KAJ.q1 S ℝ α)
    (heq : ∀ x : S, KAD.qp A
      (KAG.qe (KAG.qe u (e v)) (e w)) x = KAJ.q1.value R x) :
    ∃ Q : KAJ.q1 (e ⁻¹' S) ℝ α, ‖Q‖ ≤ ‖R‖ ∧
      ∀ x : e ⁻¹' S, KAD.qp (fun y => KAG.q1y e (A (e y)))
        (KAG.qe (KAG.qe (u ∘ e) v) w) x = KAJ.q1.value Q x := by
  let g : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simpa only [g,Subtype.dist_eq] using e.isometry.dist_eq (x : E) (y : E)
  refine ⟨qdn hα g hg R, qgf hα g hg R, ?_⟩
  intro x
  rw [qLi e u (hu.of_le (by norm_num)),
    KAG.qnW e A _
      (KAG.q29
        (KAG.q29 hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _)]
  exact heq (g x)
local instance qq7219 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7220 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7221 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7222 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7223 : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance qq7224 : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance qq7225 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance qq7226 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem qq5543 (e : E ≃ₗᵢ[ℝ] F)
    (q : F → ℝ) (hq : ContDiff ℝ 2 q) {S : Set F} {α : ℝ} (hα : 0 ≤ α)
    (B : KAJ.q1 S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, KAJ.q1.value B x = fderiv ℝ (fderiv ℝ q) x) :
    ∃ H : KAJ.q1 (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' S, KAJ.q1.value H x = fderiv ℝ (fderiv ℝ (q ∘ e)) x) ∧ ‖H‖ ≤ ‖B‖ := by
  have hq' : ContDiff ℝ 1 (fderiv ℝ (q ∘ e)) :=
    (hq.comp e.contDiff).fderiv_right (by norm_num)
  apply KAJ.qgx hα (norm_nonneg B) _
    (hq'.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [KAG.quz e q hq, ← hB ⟨e x,hx⟩]
    exact KAJ.q1.q1r B _
  · intro x hx y hy
    rw [KAG.qIk e q hq, ← hB ⟨e x,hx⟩, ← hB ⟨e y,hy⟩]
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using
      KAJ.q1.norm_sub_le B ⟨e x,hx⟩ ⟨e y,hy⟩
end KAE
end
end
section
noncomputable section
namespace KAE
open KAG KAD
local instance qq7227 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7228 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7229 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7230 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7231 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7232 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7233 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7234 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem qLj (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply T.opNorm_le_bound (norm_nonneg U)
  intro q
  calc
    ‖T q‖ ≤ ‖U (e q)‖ := qv4 e (T q) (U (e q)) (h q)
    _ ≤ ‖U‖*‖e q‖ := U.le_opNorm (e q)
    _ = ‖U‖*‖q‖ := by rw [e.norm_map]
theorem qLk (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (qLj e T U h)
  apply qLj e.symm U T
  intro q v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (h (e.symm q) (e.symm v) (e.symm w) (e.symm z)).symm
theorem qLl (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x q v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x) (e q) (e v) (e w) (e z) := by
  rw [KAD.qvk _ (hu.comp e.contDiff),
    qgz e u (hu.differentiable (by norm_num)) q]
  rw [qv5 e _ (KAG.q29 hu (by norm_num) (e q))]
  rw [KAD.qvk u hu]
theorem qq5544 (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)‖ :=
  qLk e _ _ (qLl e u hu x)
theorem qq5545 (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e y)‖ := by
  apply qLk e
  intro q v w z
  simp only [sub_apply,qLl e u hu]
end KAE
end
end
section
noncomputable section
open Set
namespace KAE
open KAG KAJ KAD
local instance qq7235 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7236 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7237 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7238 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7239 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7240 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7241 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7242 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem qq5546 (e : E ≃ₗᵢ[ℝ] F) {K : Set F} {α M : ℝ}
    (hα : 0 ≤ α) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    (h : KAD.q36 K α u M) :
    KAD.q36 (e ⁻¹' K) α (u ∘ e) M := by
  obtain ⟨T,hT,hTn⟩ := h
  have hM : 0 ≤ M := (norm_nonneg T).trans hTn
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ (u ∘ e)) := (hu.comp e.contDiff).fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u ∘ e))) := hu₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) := hu₂.fderiv_right (by norm_num)
  apply KAJ.qgx hα hM _
    (hu₃.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [qq5544 e u hu,← hT ⟨e x,hx⟩]
    exact (KAJ.q1.q1r T _).trans hTn
  · intro x hx y hy
    rw [qq5545 e u hu,← hT ⟨e x,hx⟩,← hT ⟨e y,hy⟩]
    have hh := (KAJ.q1.norm_sub_le T ⟨e x,hx⟩ ⟨e y,hy⟩).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using hh
end KAE
end
end
section
noncomputable section
open Set
namespace KAD
open KAG KAJ KAE
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem qq5547 (e : E ≃ₗᵢ[ℝ] F)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (a : F → F →L[ℝ] F)
    (A : KAJ.q1 S (F →L[ℝ] F) α)
    (hA : ∀ x : S, KAJ.q1.value A x = a x) :
    ∃ B : KAJ.q1 (e ⁻¹' S) (E →L[ℝ] E) α, ‖B‖ ≤ ‖A‖ ∧
      ∀ x : e ⁻¹' S, KAJ.q1.value B x = KAG.q1y e (a (e x)) := by
  let ι : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : (e ⁻¹' S) → E →L[ℝ] E := fun x => KAG.q1y e (KAJ.q1.value A (ι x))
  have hf : Continuous f :=
    continuous_const.clm_comp (((KAJ.q1.value A).continuous.comp hι).clm_comp continuous_const)
  have hn (x : e ⁻¹' S) : ‖f x‖ ≤ ‖A‖ := by
    change ‖KAG.q1y e (KAJ.q1.value A (ι x))‖ ≤ _
    rw [KAG.qc4]
    exact KAJ.q1.q1r A _
  have hh (x y : e ⁻¹' S) : ‖f x-f y‖ ≤ ‖A‖*dist x y^α := by
    change ‖KAG.q1y e _-KAG.q1y e _‖ ≤ _
    rw [← KAG.quA,KAG.qc4]
    simpa only [ι,Subtype.dist_eq,e.isometry.dist_eq] using KAJ.q1.norm_sub_le A (ι x) (ι y)
  let v := BoundedContinuousFunction.ofNormedAddCommGroup f hf ‖A‖ hn
  refine ⟨KAJ.q1.ofBounded hα v hh,?_,?_⟩
  · apply (KAJ.q1.q5g hα v (norm_nonneg A) hh).trans
    exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf (norm_nonneg A) hn) le_rfl
  · intro x
    change KAG.q1y e (KAJ.q1.value A (ι x)) = _
    rw [hA]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem qq5548 (e : E ≃ₗᵢ[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 4 u) (v w : E) {S : Set F} {α : ℝ}
    (hα : 0 ≤ α) (B : KAJ.q1 S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, KAJ.q1.value B x =
      fderiv ℝ (fderiv ℝ (KAG.qe (KAG.qe u (e v)) (e w))) x) :
    ∃ H : KAJ.q1 (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ ‖B‖ ∧
      ∀ x : e ⁻¹' S, KAJ.q1.value H x =
        fderiv ℝ (fderiv ℝ (KAG.qe (KAG.qe (u ∘ e) v) w)) x := by
  have hq : ContDiff ℝ 2 (KAG.qe (KAG.qe u (e v)) (e w)) :=
    KAG.q29
      (KAG.q29 hu (m := 3) (by norm_num) _) (by norm_num) _
  obtain ⟨H,hH,hHn⟩ := KAE.qq5543 e _ hq hα B hB
  refine ⟨H,hHn,?_⟩
  intro x
  rw [KAE.qLi e u (hu.of_le (by norm_num))]
  exact hH x
variable {m : ℕ}
theorem qq5549
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set E) (u : E → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : E → E →L[ℝ] E) (A : KAJ.q1 S (E →L[ℝ] E) α)
        (R : Fin m → KAJ.q1 S ℝ α)
        (B : Fin m × Fin m → KAJ.q1 S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, KAJ.q1.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, KAJ.q1.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (KAG.qe
          (KAG.qe u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single j 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (e (EuclideanSpace.single k 1)))
        (e (EuclideanSpace.single k 1))) →
      (∀ i (x : S), qp a
        (KAG.qe (KAG.qe u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single k 1))) x = KAJ.q1.value (R i) x) →
      q36 S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := qq5535 (m := m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨A',hA'n,hA'⟩ := qq5547 e hα a A hA
  have hRex (i : Fin m) := KAE.qq5542 e a u hu hα
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (R i) (heq i)
  choose R' hR'n hR' using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : KAJ.q1 (e ⁻¹' S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α, ‖H‖ ≤ M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : e ⁻¹' S, KAJ.q1.value H x =
          fderiv ℝ (fderiv ℝ (KAG.qe
            (KAG.qe (u ∘ e) (EuclideanSpace.single p.1 1))
            (EuclideanSpace.single p.2 1))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨H,hHn,hH⟩ := qq5548 e u hu
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) hα (B p)
      (hB p.1 hi p.2 hj)
    exact ⟨H,hHn.trans (hBn p.1 hi p.2 hj),fun _ _ => hH⟩
  choose B' hB'n hB' using hBex
  have hflat := hrecover (e ⁻¹' S) (u ∘ e) (hu.comp e.contDiff) k
    (fun y => KAG.q1y e (a (e y))) A' R' B' hA' (hA'n.trans hAn)
    (fun x => KAG.qgy e _ (hsym ⟨e x,x.property⟩))
    (fun i hi j hj => hB' (i,j) hi hj) M Q hM hQ
    (fun i _ j _ => hB'n (i,j)) (fun i => (hR'n i).trans (hRn i))
    (fun x => by rw [KAG.qc5]; exact hpos ⟨e x,x.property⟩) hR'
  have hphys := KAE.qq5546 e.symm hα (u ∘ e) (hu.comp e.contDiff) hflat
  have hset : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  have hfun : (u ∘ e) ∘ e.symm = u := by funext x; simp
  rw [hset,hfun] at hphys
  exact hphys
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAG KAJ KAK
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq7243 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7244 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7245 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7246 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5550
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (u : E → ℝ) (T W : E → E),
      ContDiff ℝ 4 u → ContDiff ℝ 3 T → ContDiff ℝ 2 W →
      ∀ v w : E,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ S, T =ᶠ[𝓝 (G z)] q26 G P v) →
      (∀ z ∈ S, W =ᶠ[𝓝 (G z)] q26 G P w) →
      ∀ U : KAJ.q2 (F := ℝ) hΩK α,
      (∀ x : K, KAJ.q2.value U x = qh (qh u T) W x) →
      (∀ x : K, KAJ.q2.qs U x = fderiv ℝ (qh (qh u T) W) x) →
      (∀ x : K, KAJ.q2.qt U x =
        fderiv ℝ (fderiv ℝ (qh (qh u T) W)) x) →
      ∃ H : KAJ.q1 S (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x : S, KAJ.q1.value H x =
          fderiv ℝ (fderiv ℝ (KAG.qe (KAG.qe (u ∘ G) v) w)) x) ∧
        ‖H‖ ≤ C*‖U‖ := by
  obtain ⟨C,hC,hchart⟩ := KAG.qnT G hG hS hSc hGK
    (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro u T W hu hT hW v w hinv hTg hWg U hU₀ hU₁ hU₂
  let q := qh (qh u T) W
  have hq₁ : ContDiff ℝ 3 (qh u T) := q3q hu hT (by norm_num)
  have hq : ContDiff ℝ 2 q := q3q hq₁ hW (by norm_num)
  have hb := hchart q hq U hU₀ hU₁ hU₂
  obtain ⟨D,H,_,hH,_,hHn⟩ := KAJ.qIb hα (mul_nonneg hC.le (norm_nonneg U))
    (q ∘ G) (hq.comp (hG.of_le (by norm_num))) hb
  refine ⟨H,?_,hHn⟩
  intro x
  have he := KAK.qLg hG hP (hu.of_le (by norm_num)) v w (x : E)
    (hinv x x.property) (hTg x x.property) (hWg x x.property)
  have huG : ContDiff ℝ 2 (u ∘ G) := (hu.of_le (by norm_num)).comp (hG.of_le (by norm_num))
  have he' : (q ∘ G) =ᶠ[𝓝 (x : E)] KAG.qe (KAG.qe (u ∘ G) v) w := by
    filter_upwards [he] with y hy
    change qh (qh u T) W (G y) = _
    rw [KAG.q4N huG]
    exact hy
  exact (hH x).trans he'.fderiv.fderiv_eq
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAG KAJ KAE KAK
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local instance qq7247 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7248 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7249 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7250 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7251 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7252 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5551 (J A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (qP J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _
theorem qq5552
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α μ N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] q26 G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (Ac : KAJ.q1 S (E →L[ℝ] E) α),
      (∀ x : S, KAJ.q1.value Ac x =
        qP (fderiv ℝ P (G x)) (A (G x))) → ‖Ac‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x : S, μ ≤ inner ℝ
        (qP (fderiv ℝ P (G x)) (A (G x))
          (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1))) →
      ∀ (D : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α) (V : KAJ.q1 S E α),
      (∀ x : S, KAJ.q1.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      (∀ x : S, KAJ.q1.value V x = q5W A G P x) →
      ∀ M Q : ℝ, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : KAJ.q2 (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, KAJ.q2.value U x = qh (qh u (T i)) (T j) x) ∧
        (∀ x : K, KAJ.q2.qs U x =
          fderiv ℝ (qh (qh u (T i)) (T j)) x) ∧
        (∀ x : K, KAJ.q2.qt U x =
          fderiv ℝ (fderiv ℝ (qh (qh u (T i)) (T j))) x)) →
      ∀ F : Fin m → KAJ.q1 S ℝ α,
      (∀ i, ‖F i‖ ≤ Q) →
      (∀ i (x : S), KAJ.q1.value (F i) x =
        qp A (qh (qh u (T i)) (T k)) (G x)) →
      q36 S α (u ∘ G) (C*(M+Q+2*‖D‖*‖V‖)) := by
  classical
  obtain ⟨Ct,hCt,hchart⟩ := qq5550
    (hG.of_le (by norm_num)) hP hS hSc hGK (hΩK := hΩK) hα hα1
  obtain ⟨Cr,hCr,hrecover⟩ := qq5549 e hα hμ hN
  refine ⟨Cr*(Ct+1),mul_pos hCr (by linarith),?_⟩
  intro u hu T hT k hinv hTg A Ac hAc hAcn hsym hpos D V hD hV M Q hM hQ hjets F hFn hF
  have hv (i : Fin m) : ‖e (EuclideanSpace.single i 1)‖ ≤ 1 := by simp
  have hRex (i : Fin m) := qq5541 A hG hP hu
    (hT i) ((hT k).of_le (by norm_num)) hα
    (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single k 1)) (hv i) (hv k)
    hinv (hTg i) (hTg k) (F i) D V (hF i) hD hV
  choose R hR hRn using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : KAJ.q1 S (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ Ct*M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : S, KAJ.q1.value H x =
          fderiv ℝ (fderiv ℝ (KAG.qe
            (KAG.qe (u ∘ G) (e (EuclideanSpace.single p.1 1)))
            (e (EuclideanSpace.single p.2 1)))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨U,hUn,hU₀,hU₁,hU₂⟩ := hjets p.1 hi p.2 hj
    obtain ⟨H,hH,hHn⟩ := hchart u (T p.1) (T p.2) hu (hT p.1)
      ((hT p.2).of_le (by norm_num))
      (e (EuclideanSpace.single p.1 1)) (e (EuclideanSpace.single p.2 1))
      hinv (hTg p.1) (hTg p.2) U hU₀ hU₁ hU₂
    exact ⟨H,hHn.trans (mul_le_mul_of_nonneg_left hUn hCt.le),fun _ _ => hH⟩
  choose B hBn hB using hBex
  have hQ' : 0 ≤ Q+2*‖D‖*‖V‖ := by positivity
  have hbound := hrecover S (u ∘ G) (hu.comp hG) k
    (fun y => qP (fderiv ℝ P (G y)) (A (G y)))
    Ac R B hAc hAcn
    (fun x => qq5551 _ _ (hsym (G x) (hGK x.property)))
    (fun i hi j hj => hB (i,j) hi hj) (Ct*M) (Q+2*‖D‖*‖V‖)
    (mul_nonneg hCt.le hM) hQ' (fun i _ j _ => hBn (i,j))
    (fun i => (hRn i).trans (add_le_add (hFn i) le_rfl)) hpos hR
  apply hbound.mono
  calc
    Cr*(Ct*M+(Q+2*‖D‖*‖V‖)) ≤ Cr*((Ct+1)*(M+Q+2*‖D‖*‖V‖)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCt.le hQ']
    _ = Cr*(Ct+1)*(M+Q+2*‖D‖*‖V‖) := by ring
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAG KAJ KAE KAK
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ E] in
theorem qq5553
    (G : E → E) (hG : ContDiff ℝ 1 G) {S K : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) (hGK : MapsTo G S K)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ U : KAJ.q1 K F α, ∃ V : KAJ.q1 S F α,
      (∀ x : S, KAJ.q1.value V x = KAJ.q1.value U ⟨G x,hGK x.property⟩) ∧
      ‖V‖ ≤ C*‖U‖ := by
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 R
  have hL : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  let g : S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hLip (x y : S) : dist (g x) (g y) ≤ L*dist x y := by
    have he := hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z)
      (fun z hz => (hR z hz).trans (le_max_right 1 R)) y.property x.property
    simpa only [g,Subtype.dist_eq,dist_eq_norm] using he
  refine ⟨max 1 (L^α),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U
  exact KAJ.qdC hα U g hg hL hLip
variable {m : ℕ}
local instance qq7253 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7254 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7255 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7256 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7257 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7258 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5554
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {α ell Λ N : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] q26 G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (a : KAJ.q1 K (E →L[ℝ] E) α),
      (∀ x : K, KAJ.q1.value a x = A x) → ‖a‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∀ D : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, KAJ.q1.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      ∀ M Q L : ℝ, 0 ≤ M → 0 ≤ Q → 0 ≤ L → ‖D‖ ≤ L →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : KAJ.q2 (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, KAJ.q2.value U x = qh (qh u (T i)) (T j) x) ∧
        (∀ x : K, KAJ.q2.qs U x =
          fderiv ℝ (qh (qh u (T i)) (T j)) x) ∧
        (∀ x : K, KAJ.q2.qt U x =
          fderiv ℝ (fderiv ℝ (qh (qh u (T i)) (T j))) x)) →
      ∀ R : Fin m → KAJ.q1 K ℝ α, (∀ i, ‖R i‖ ≤ Q) →
      (∀ i (x : K), KAJ.q1.value (R i) x =
        qp A (qh (qh u (T i)) (T k)) x) →
      q36 S α (u ∘ G) (C*(M+Q+L)) := by
  obtain ⟨Cc,hCc,hcoeff⟩ := quw G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hS hSc hGK hdiam hα hα1
  obtain ⟨Cp,hCp,hpull⟩ := qq5553 (F := ℝ) G
    (hG.of_le (by norm_num)) hS hSc hGK hα
  obtain ⟨J₀,hJ₀⟩ := hS.exists_bound_of_continuousOn
    ((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn
  obtain ⟨D₀,hD₀⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv (by norm_num)).continuousOn
  let B := max 1 (max J₀ D₀)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hJ z (hz : z ∈ S) : ‖fderiv ℝ P (G z)‖ ≤ B :=
    (hJ₀ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDG z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ B :=
    (hD₀ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμ : 0 < ell/B^2 := div_pos hell (sq_pos_of_pos hB)
  obtain ⟨Cr,hCr,hchart⟩ := qq5552 e hG hP hS hSc hGK
    (hΩK := hΩK) hα hα1 hμ (mul_nonneg hCc.le hN)
  refine ⟨Cr*(1+Cp+2*Cc*N),mul_pos hCr (by positivity),?_⟩
  intro u hu T hT k hTg A a ha han hsym hlo hhi D hD M Q L hM hQ hL hDn hjets R hRn hR
  obtain ⟨Ac,V,hAcn,hVn,hAc,hV⟩ := hcoeff A a ha
  have hnormal (x : S) : ell/B^2 ≤ inner ℝ
      (qP (fderiv ℝ P (G x)) (A (G x))
        (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1)) := by
    have hi : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E :=
      qn7 _ _ (qn8
        (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
        (hinv x x.property))
    have he := (qIu _ _ _ hi hB
      (hJ x x.property) (hDG x x.property) hell.le hΛ
      (hlo (G x) (hGK x.property)) (hhi (G x) (hGK x.property))
      (e (EuclideanSpace.single k 1))).1
    rw [real_inner_comm]
    simpa only [e.norm_map,PiLp.norm_single,norm_one,one_pow,mul_one] using he
  have hRex (i : Fin m) := hpull (R i)
  choose R' hR' hR'n using hRex
  have hb := hchart u hu T hT k hinv hTg A Ac hAc
    (hAcn.trans (mul_le_mul_of_nonneg_left han hCc.le)) hsym hnormal
    D V hD hV M (Cp*Q) hM (mul_nonneg hCp.le hQ) hjets R'
    (fun i => (hR'n i).trans (mul_le_mul_of_nonneg_left (hRn i) hCp.le))
    (fun i x => (hR' i x).trans (hR i ⟨G x,hGK x.property⟩))
  have hVbound : ‖V‖ ≤ Cc*N := hVn.trans (mul_le_mul_of_nonneg_left han hCc.le)
  have hCN : 0 ≤ 2*Cc*N := by positivity
  apply hb.mono
  calc
    Cr*(M+Cp*Q+2*‖D‖*‖V‖) ≤ Cr*(M+Cp*Q+(2*Cc*N)*L) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left hDn (by norm_num : (0:ℝ) ≤ 2))
        hVbound (norm_nonneg V) (by positivity : 0 ≤ 2*L)
      nlinarith
    _ ≤ Cr*((1+Cp+2*Cc*N)*(M+Q+L)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCp.le hM,mul_nonneg hCN hM,
        mul_nonneg hCN hQ,mul_nonneg hCp.le hL]
    _ = Cr*(1+Cp+2*Cc*N)*(M+Q+L) := by ring
end KAD
end
end
section
noncomputable section
open Set Filter Module
open scoped ContDiff Topology ComplexOrder
namespace KAE
open KAG KAI KAJ KAD KAC KAK
variable {n m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance qq7259 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7260 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7261 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7262 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7263 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7264 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7265 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4)) := inferInstance
local instance qq7266 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4)) := inferInstance
theorem qY.qq5555
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htan : Fact (KAG.TangentBound d)]
    [hbg : Fact (KAG.BackgroundBound d)]
    [htp : Fact (KAE.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (KAG.q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (KAG.q0 (n+1) 4)) (k : Fin m)
    (G Q : (KAG.q0 (n+1) 4) → (KAG.q0 (n+1) 4)) (hG : ContDiff ℝ 4 G) (hQ : ContDiff ℝ 3 Q)
    {S D : Set (KAG.q0 (n+1) 4)} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hD : IsCompact D) (hDc : Convex ℝ D) (hDS : D ⊆ closure S)
    (hinv : ∀ z ∈ D, (fun y => Q (G y)) =ᶠ[𝓝 z] id)
    (T : Fin m → (KAG.q0 (n+1) 4) → (KAG.q0 (n+1) 4)) (hT : ∀ i, ContDiff ℝ 4 (T i))
    (hTp : ∀ i, KAG.q6 e lat (T i))
    (htan : ∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0)
    (hTg : ∀ i z, z ∈ D →
      T i =ᶠ[𝓝 (G z)] KAD.q26 G Q (e₀ (EuclideanSpace.single i 1))) :
    ∃ C > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      KAD.q36 D (d.exponent/2) (s.u ∘ G) C := by
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  obtain ⟨L,hL,hlower⟩ := d.qLe (by omega) e lat hK hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ G hG hS hSc hcompact hdiam hGK hGΩ
  obtain ⟨M,hM,R,hR,hframe⟩ := d.qq5532 e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T hT hTp k htan
  obtain ⟨N,hN,hcoeff⟩ := d.qq5533
  obtain ⟨C,hC,hchart⟩ := KAD.qq5554 e₀ hG hQ hD hDc
    (fun x hx => hGK (hDS hx)) (hΩK := hΩK)
    (fun x hx y hy => hdiam x (hDS hx) y (hDS hy)) hinv hα hα1
    d.lower_pos d.upper_nonneg hN.le
  refine ⟨C*(M+R+L),mul_pos hC (by positivity),?_⟩
  intro s
  obtain ⟨_,Ds,hDs,hDsn⟩ := hlower s
  let g : D → closure S := fun x => ⟨x,hDS x.property⟩
  have hg : Isometry g := fun x y => rfl
  let D' := qdn hα g hg Ds
  have hD'n : ‖D'‖ ≤ L := (qgf hα g hg Ds).trans hDsn
  have hD' (x : D) : KAJ.q1.value D' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (s.u ∘ G))) x := hDs (g x)
  obtain ⟨A,hA,hAn⟩ := hcoeff s
  obtain ⟨hjets,Fs,hFsn,hFs⟩ := hframe s
  exact hchart s.u s.smooth T (fun i => (hT i).of_le (by norm_num)) k hTg
    (fun y => KAG.q1c (KAG.q4 KAI.q3 (fun z => B₀ z+s.u z) y))
    A hA hAn (fun _ _ => KAG.qnI _)
    (fun x hx v => (d.qve (hr.of_le (by simp)) hreg
      (hB₀.of_le (by norm_num)) s x hx v).1)
    (fun x hx v => (d.qve (hr.of_le (by simp)) hreg
      (hB₀.of_le (by norm_num)) s x hx v).2)
    D' hD' M R L hM.le hR.le hL.le hD'n hjets Fs hFsn hFs
end KAE
end
end

open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1 OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

open KAG KAJ KAC KAI KAE KAD OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open Filter Set
open scoped Topology ContDiff ComplexOrder ENNReal
private theorem chartChoose {A : Prop} {P : ℝ → Prop} (h : A → ∃ C, P C) :
    ∃ C, ENNReal.ofReal C < ⊤ ∧ (A → P C) := by
  by_cases ha : A
  · obtain ⟨C,hC⟩ := h ha
    exact ⟨C, ENNReal.ofReal_lt_top, fun _ => hC⟩
  exact ⟨0, ENNReal.ofReal_lt_top, fun a => (ha a).elim⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro m hm
  obtain _ | n := m
  · omega
  dsimp only
  intro P V ι _ _ _ _ _ _ _ e lat K hK r hr hrp hbounded hreg hrpos hx B₀ F hB₀ hF hBp hFp hbase hdet hpos α ha ha1 hprior hthird hforce htang
  letI : FiniteDimensional ℝ P := lat.finiteDimensional_of_finite
  letI : Nonempty {x | r x ≤ 0} := hx
  have hne := Set.nonempty_coe_sort.mp hx
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x h => (show r x < 0 from h).le
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hrpos hbase hdet
  have hF₀ := qoC hB₀ hr
  have hp₀ := qth e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < q7o B₀ r x := fun x hx =>
    qmZ (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  obtain ⟨C,_,hC,l,h,k,hl,hh,hk,hden,hdens,H⟩ :=
    ((priorConstant (n+1) e lat r B₀ F α).exists.choose_spec ⊤).mp hprior
  dsimp only at H hden hdens
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at H hden hdens
  have hj (s : qR e lat r B₀ (q7o B₀ r) F) :
      ∃ U : q2 (F := ℝ) hΩD α, ‖U‖ ≤ C ∧
        (∀ x : {x | r x ≤ 0}, q2.value U x = B₀ x + s.u x) ∧
        (∀ x : {x | r x ≤ 0}, q2.qs U x = fderiv ℝ (B₀+s.u) x) ∧
        (∀ x : {x | r x ≤ 0}, q2.qt U x = fderiv ℝ (fderiv ℝ (B₀+s.u)) x) := by
    obtain ⟨a,b,c,p,hb,hg,hd,h₀,h₁,h₂⟩ :=
      (H s.t s.parameter s.u ⟨s.smooth,s.periodic,s.zero,s.positive,s.equation⟩).2
    let U : q2 (F := ℝ) hΩD α :=
      ⟨(a,b,⟨(c,p),hg⟩),
        (show _ ∧ _ from ⟨fun x hx => (hd ⟨x,hΩD hx⟩ hx).1,fun x hx => (hd ⟨x,hΩD hx⟩ hx).2⟩)⟩
    exact ⟨U,hb,h₀,h₁,h₂⟩
  choose j hj using hj
  let d : KAE.qY e lat r B₀ (q7o B₀ r) F hΩD := {
    exponent := α, exponent_pos := ha, exponent_lt_one := ha1
    normBound := C, normBound_pos := hC
    lower := l, lower_pos := hl
    upper := h, upper_nonneg := hh
    densityBound := k, densityBound_nonneg := hk
    jets := j
    jet_norm := fun s => (hj s).1
    jet_value := fun s => (hj s).2.1
    jet_first := fun s => (hj s).2.2.1
    jet_second := fun s => (hj s).2.2.2
    coefficient_bounds := by
      intro s x hx v
      rw [q1c, qEF]
      exact (H s.t s.parameter s.u ⟨s.smooth,s.periodic,s.zero,s.positive,s.equation⟩).1 x hx v
    density_norm := hden
    density_holder := hdens }
  obtain ⟨R₃,_,hR₃,hb₃⟩ :=
    ((thirdConstant (n+1) e lat r B₀ F α).exists.choose_spec ⊤).mp hthird
  dsimp only at hb₃
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hb₃
  letI : Fact (qeW d) := ⟨by
    refine ⟨R₃,hR₃,?_⟩
    intro s
    exact hb₃ s.t s.parameter s.u ⟨s.smooth,s.periodic,s.zero,s.positive,s.equation⟩⟩
  letI : Fact (BackgroundBound d) := ⟨by
    intro T S hT hS hTp hSp
    obtain ⟨R,_,hR,hb⟩ := ((forcingConstant (n+1) e lat r B₀ F α T S).exists.choose_spec ⊤).mp
      (hforce T S hT hS hTp hSp)
    refine ⟨R,hR,?_⟩
    intro sol
    obtain ⟨f,g,hp,hd,hf,hn⟩ := hb sol.t sol.parameter sol.u
      ⟨sol.smooth,sol.periodic,sol.zero,sol.positive,sol.equation⟩
    exact ⟨⟨⟨(f,g),hd⟩,hp⟩,hf,hn⟩⟩
  letI : Fact (TangentBound d) := ⟨by
    intro T S hT hS hTp hSp htT htS
    obtain ⟨R,_,hR,hb⟩ := ((tangentConstant (n+1) e lat r B₀ F α T S).exists.choose_spec ⊤).mp
      (htang T S hT hS hTp hSp htT htS)
    dsimp only at hb
    simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hb
    refine ⟨R,hR,?_⟩
    intro sol
    obtain ⟨a,b,c,p,hn,hg,hd,hz,hp,h₀,h₁,h₂⟩ := hb sol.t sol.parameter sol.u
      ⟨sol.smooth,sol.periodic,sol.zero,sol.positive,sol.equation⟩
    let V : q2 (F := ℝ) hΩD (α/2) :=
      ⟨(a,b,⟨(c,p),hg⟩),
       (show _ ∧ _ from ⟨fun x hx => (hd ⟨x,hΩD hx⟩ hx).1,fun x hx => (hd ⟨x,hΩD hx⟩ hx).2⟩)⟩
    exact ⟨V,hn,(show _ ∧ _ from ⟨hz,hp⟩),h₀,h₁,h₂⟩⟩
  intro g A
  apply ((chartConstant (n+1) e lat r B₀ F α g A).exists.choose_spec ⊤).mpr
  apply chartChoose
  rintro ⟨l,e₀,k,Q,U,Y,hg,hQ,hU,hUc,hcomp,hdiam,hgK,hgΩ,hA,hAc,hAS,hinv,hY,hYp,htan,hYg⟩
  obtain ⟨M,hM,hbound⟩ := d.qq5555 e lat hK hr (hB₀.of_le (by simp))
    (hF₀.of_le (by simp)) (hF.of_le (by simp)) hrp hBp hp₀ hFp hbounded hreg hrpos hpos₀ hpos
    e₀ k g Q hg hQ hU hUc hcomp hdiam hgK hgΩ hA hAc hAS hinv Y hY hYp htan hYg
  dsimp only
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1]
  refine ⟨M,hM,?_⟩
  rintro t ht u ⟨hu,hup,hz,hpo,he⟩
  obtain ⟨Q',hQ',hQn⟩ := hbound ⟨t,ht,u,hu,hup,hz,hpo,he⟩
  exact ⟨Q'.val.1,Q'.val.2,Q'.property,hQ',hQn⟩
