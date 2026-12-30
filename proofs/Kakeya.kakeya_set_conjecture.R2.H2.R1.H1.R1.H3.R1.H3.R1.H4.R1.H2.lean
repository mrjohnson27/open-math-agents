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
open Matrix KAG KAI
open scoped MatrixOrder ComplexOrder
def qbm (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := qr n A
  map_add' := qdT n A
  map_smul' := fun c D ↦ q99 n c A D
end KAC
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
end KAC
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
end Directional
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
open Filter Set
open scoped Topology
noncomputable section
namespace KAG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qfh (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := qfg g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne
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
noncomputable section
namespace KAB
open Set Filter
open scoped Topology Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qax {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {k : ℕ∞} :
    ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0)) := by
  have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun x hx hk => hx (hKU hk))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hK.isClosed hd (n := k)
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    exact hf0.filter_mono (nhds_le_nhdsSet hx)
omit [FiniteDimensional ℝ E] in
theorem qea {U : Set E} (hU : IsOpen U) {k : ℕ∞}
    {χ : E → ℝ} (hχ : ContDiff ℝ k χ)
    (hzero : ∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0))
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [hy, zero_smul]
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
def q2A (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)
def q6 {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x
theorem q6.representative {W : Type*} {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : E → W} (hf : q6 e b f) (x : E) :
    f (q2A e b x) = f x := by
  simpa only [q2A, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    using hf x (-ZSpan.floor b (e x).1)
def q1S (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}
theorem q3Y (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r) :
    IsCompact (q1S e b C r) := by
  apply IsCompact.inter_right _ (isClosed_le hr continuous_const)
  exact (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
theorem q4F (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} {r : E → ℝ} (hr : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) {x : E} (hx : r x ≤ 0) :
    q2A e b x ∈ q1S e b C r := by
  constructor
  · refine ⟨(ZSpan.fract b (e x).1, (e x).2), ⟨?_, hbounded x hx⟩, rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e x).1)
  · change r (q2A e b x) ≤ 0
    rw [hr.representative]
    exact hx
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
open Set Module Metric
noncomputable section
namespace KAG
theorem qez {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, q6 e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = q2A e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← q3j]
      simp only [l, q2A, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ q1S e b K r := by
      rw [hrep]
      exact q4F e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [q3j, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [q3j, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (q1S e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist
end KAG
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
end KAG
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI KAC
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
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q8k (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w
theorem qtl (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    q8k r x g w x = 0 := by simp [q8k]
theorem qtm (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (q8k r x g w y) = r y - r x := by
  simp only [q8k, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring
theorem qn5 {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (q8k r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)
theorem qtn {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (q8k r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (q8k r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h
end KAD
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem qFb
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by simp)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by simp) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by simp) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := KAB.qax
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := KAB.qea isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def qP (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qFd (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp
end KAD
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4434 {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*inner ℝ v z := by
  let g := fderiv ℝ r x
  obtain ⟨v,c₀,hv,hc₀,hnormal⟩ := qFd g hg
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (KAG.qfh g hg) 1
  let P₀ := q8k r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := qn5 hr x g w
  have hP₀x : P₀ x = 0 := qtl r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ E) x :=
    qtn (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀,R,W,hG₀,hR,hW,hWb,hxW,hG₀0,hG₀W,hP₀W,hPG,hGP⟩ :=
    qFb P₀ hP₀ x hP₀x hdP₀
  have hGU : ∀ᶠ y in 𝓝 (0:E), G₀ y ∈ U :=
    hG₀.continuous.continuousAt.tendsto.eventually (hU.mem_nhds (by simpa only [hG₀0] using hxU))
  have hgood : ∀ᶠ y in 𝓝 (0:E), y ∈ ball 0 R ∧ G₀ y ∈ U :=
    Filter.Eventually.and (ball_mem_nhds (0:E) hR) hGU
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε/8
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let G : E → E := fun z => G₀ (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • P₀ y
  have hscaled z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) ε := by
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    dsimp only [ρ]
    nlinarith
  have hin z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) R := (hεgood (hscaled z hz)).1
  refine ⟨v,ρ*c₀,G,P,hv,mul_pos hρ hc₀,
    hG₀.comp (contDiff_const.smul contDiff_id),contDiff_const.smul hP₀,?_,?_⟩
  · simpa only [G,smul_zero] using hG₀0
  · intro z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨(hεgood (hscaled z (by linarith))).2,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:E) 4 by
        simpa only [mem_ball,dist_zero_right] using (show ‖z‖ < 4 by linarith))] with y hy
      have hyn : ‖y‖ ≤ 4 := (show ‖y‖ < 4 by simpa only [mem_ball,dist_zero_right] using hy).le
      change ρ⁻¹ • P₀ (G₀ (ρ • y)) = y
      rw [hPG _ (hin y hyn),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    · have he := qtm r x g w hw (G₀ (ρ • z))
      change g (P₀ (G₀ (ρ • z))) = r (G z)-r x at he
      rw [hPG _ (hin z (by linarith)),map_smul,hnormal] at he
      change ρ * (-c₀ * inner ℝ v z) = _ at he
      rw [← he]
      ring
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
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qjn {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qjo {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, qn7 (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩
end KAD
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace KAD
theorem qFl {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C := by
  obtain ⟨A,hA,hAjet⟩ := qjn (hf.of_le (by norm_num)) hK
  have hc : Continuous (iteratedFDeriv ℝ 4 f) := continuous_iff_continuousAt.mpr
    (fun x => hf.contDiffAt.continuousAt_iteratedFDeriv (by norm_num))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hAjet x hx
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
    (hB x hx).trans (le_max_right _ _)⟩
theorem qn9 {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 4 G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 P (G z)‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v,c,G₀,P₀,hv,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    qq4434 hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e-v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ ∞ P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁,hC₁,hB₁⟩ := qFl (hG.of_le (by simp))
    (isCompact_closedBall (0:E) 2)
  obtain ⟨C₂,hC₂,hB₂⟩ := qFl (hP.of_le (by simp))
    ((isCompact_closedBall (0:E) 2).image hG.continuous)
  refine ⟨c,max C₁ C₂,G,P,hc,hC₁.trans (le_max_left _ _),hG,hP,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · intro z hz
    have hzQ : Q z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall,dist_zero_right,Q.norm_map] using hz
    have hch := hchart (Q z) hzQ
    have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
      have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
      filter_upwards [hh] with y hy
      change Q.symm (P₀ (G₀ (Q y))) = y
      change P₀ (G₀ (Q y)) = Q y at hy
      rw [hy,Q.symm_apply_apply]
    have hnormal : inner ℝ v (Q z) = z k := by
      rw [← hQ,Q.inner_map_map]
      change inner ℝ (EuclideanSpace.single k (1:ℝ)) z = z k
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB₁ z hz
    obtain ⟨hP₁,hP₂,hP₃,hP₄⟩ := hB₂ (G z) ⟨z,hz,rfl⟩
    exact ⟨hch.1,hinv,hch.2.2.trans (congrArg (fun t : ℝ => -c*t) hnormal),
      h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
      hP₁.trans (le_max_right _ _),h₄.trans (le_max_left _ _),hP₂.trans (le_max_right _ _),
      hP₃.trans (le_max_right _ _),hP₄.trans (le_max_right _ _)⟩
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qtr {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := qjo hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qbT {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      qtr (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2
end KAD
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace KAK
open KAG
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q4J (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp
omit [FiniteDimensional ℝ E] in
theorem qeJ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖q4J e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖q4J e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (q4J e b z)‖ := by
      simp [q4J]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn
end KAK
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI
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
def q4V (n : ℕ) :
    q0 n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  q9O finProdFinEquiv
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
end Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def q26 (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e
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
open Set Filter
open scoped Topology
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6170 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6171 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6172 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6173 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6174 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6175 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6176 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6177 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6178 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6179 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6180 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq6181 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
omit [DecidableEq I] in
theorem qq4868 {S K : Set (EuclideanSpace ℝ I)} {α L N M : ℝ}
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (p : S → K) (hp : Continuous p) (hpl : ∀ x y, dist (p x) (p y) ≤ L*dist x y)
    (v : (EuclideanSpace ℝ I) → ℝ) (hv : ContDiff ℝ 3 v) (hvb : KAG.q3E v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ M*‖x-y‖^α) :
    ∃ (D : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (H : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (T : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ x : S, KAJ.q1.value D x = fderiv ℝ v (p x)) ∧
      (∀ x : S, KAJ.q1.value H x = fderiv ℝ (fderiv ℝ v) (p x)) ∧
      (∀ x : S, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (p x)) ∧
      ‖D‖ ≤ max 1 (L^α)*N ∧ ‖H‖ ≤ max 1 (L^α)*N ∧ ‖T‖ ≤ max 1 (L^α)*M := by
  obtain ⟨D, H, hD, hH, hDn, hHn⟩ := KAJ.qIb hα hN v (hv.of_le (by norm_num)) hvb
  have hvc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) :=
    qHG hv (contDiff_id : ContDiff ℝ 3 (id : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)))
  obtain ⟨T, hT, hTn⟩ := KAJ.qgx hα hM _ hvc.continuousOn hvn hvh
  obtain ⟨D', hD', hD'n⟩ := KAJ.qdC hα D p hp hL hpl
  obtain ⟨H', hH', hH'n⟩ := KAJ.qdC hα H p hp hL hpl
  obtain ⟨T', hT', hT'n⟩ := KAJ.qdC hα T p hp hL hpl
  have hB : 0 ≤ max 1 (L^α) := le_trans (by norm_num) (le_max_left _ _)
  exact ⟨D', H', T', fun x => (hD' x).trans (hD _), fun x => (hH' x).trans (hH _),
    fun x => (hT' x).trans (hT _),
    hD'n.trans (mul_le_mul_of_nonneg_left hDn hB),
    hH'n.trans (mul_le_mul_of_nonneg_left hHn hB),
    hT'n.trans (mul_le_mul_of_nonneg_left hTn hB)⟩
end KAD
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6188 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6189 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6190 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6191 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6192 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6193 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem quu {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∃ V : Set (EuclideanSpace ℝ I), IsOpen V ∧ a ∈ V ∧ closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      MapsTo P (closedBall a R ∩ {x | r x ≤ 0}) (ball 0 δ ∩ {z | 0 ≤ ℓ z}) := by
  obtain ⟨_, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    qbT hP hG hG0 hinv (lt_min hδ zero_lt_one)
  refine ⟨R, hR, V, hV, haV, hRV, hleft, ?_⟩
  intro x hx
  have hxV := hRV hx.1
  have hsmall := hPV hxV
  have hb : P x ∈ closedBall 0 2 := by
    apply ball_subset_closedBall
    exact ball_subset_ball (by exact (min_le_right δ 1).trans (by norm_num)) hsmall
  have heq : r x = -c*ℓ (P x) := by
    simpa only [hleft x hxV, hra, sub_zero] using hlevel (P x) hb
  refine ⟨ball_subset_ball (min_le_left δ 1) hsmall, ?_⟩
  have hrx : r x ≤ 0 := hx.2
  change 0 ≤ ℓ (P x)
  rw [heq] at hrx
  nlinarith
end KAD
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
open Set Metric InnerProductSpace
namespace KAD
open KAJ KAE
variable {m : ℕ}
def q3K (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}
theorem quC (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (q3K k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le continuous_const (by fun_prop))
end KAD
end
end
section
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def qa1 (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] ℝ :=
  (ℓ x * s x) • ℓ + ((ℓ x) ^ 2 / 2) • D x
def q7X (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (s x) • ℓ.smulRight ℓ + (ℓ x) • ((D x).smulRight ℓ + ℓ.smulRight (D x)) +
    ((ℓ x) ^ 2 / 2) • DD x
@[simp] theorem qq4986 (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    qa1 ℓ s D x = 0 := by simp [qa1, hx]
@[simp] theorem qIZ (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 0) :
    q7X ℓ s D DD x = (s x) • ℓ.smulRight ℓ := by
  ext v w
  simp [q7X, hx]
end KAE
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
def first (a : q5E ℓ α) := qa1 ℓ a.s a.D
def second (a : q5E ℓ α) := q7X ℓ a.s a.D a.DD
end q5E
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
open Set Filter Metric
open scoped Topology ContDiff
namespace KAD
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem qoe (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E) (hg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G P : E → E), 0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧
      G 0 = a ∧ ∀ z ∈ closedBall 0 2,
        (fun y => P (G y)) =ᶠ[𝓝 z] id ∧ r (G z)-r a = -c*(e.symm z) k := by
  have hd : fderiv ℝ (r ∘ e) (e.symm a) =
      (fderiv ℝ r a).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h := ((hr.differentiable (by simp) (e (e.symm a))).hasFDerivAt.comp
      (e.symm a) e.toContinuousLinearEquiv.hasFDerivAt).fderiv
    simpa only [e.apply_symm_apply] using h
  have hne : fderiv ℝ (r ∘ e) (e.symm a) ≠ 0 := by
    intro hz
    apply hg
    ext v
    have heq := congrArg (fun L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ => L (e.symm v)) hz
    rw [hd] at heq
    change (fderiv ℝ r a) (e (e.symm v)) = 0 at heq
    change (fderiv ℝ r a) v = 0
    simpa only [e.apply_symm_apply] using heq
  obtain ⟨c, _, G₀, P₀, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    qn9 k (hr.comp e.contDiff) (e.symm a) hne
      isOpen_univ (mem_univ _)
  let G : E → E := fun z => e (G₀ (e.symm z))
  let P : E → E := fun z => e (P₀ (e.symm z))
  refine ⟨c, G, P, hc, e.contDiff.comp (hG₀.comp e.symm.contDiff),
    e.contDiff.comp (hP₀.comp e.symm.contDiff), ?_, ?_⟩
  · simp only [G, map_zero, hGzero, e.apply_symm_apply]
  · intro z hz
    have hb : e.symm z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hz
    have hch := hchart (e.symm z) hb
    constructor
    · have h := hch.2.1.comp_tendsto (e.symm.continuous.tendsto z)
      filter_upwards [h] with y hy
      change e (P₀ (e.symm (e (G₀ (e.symm y))))) = y
      change P₀ (G₀ (e.symm y)) = e.symm y at hy
      rw [e.symm_apply_apply, hy, e.apply_symm_apply]
    · simpa only [G, Function.comp_apply, e.apply_symm_apply] using hch.2.2.1
end KAD
end
end
section
noncomputable section
open Set Metric
namespace KAD
variable {m : ℕ}
def qc8 (k : Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
  ball 0 (1/2) ∩ {x | 0 < x k}
theorem qq5083 (k : Fin m) :
    IsOpen (qc8 k) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
theorem qq5084 (k : Fin m) :
    Convex ℝ (qc8 k) := by
  apply (convex_ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2)).inter
  intro x hx y hy a b ha hb hab
  change 0 < a*x k+b*y k
  have hp : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with h | h
    · right
      linarith
    · exact Or.inl h
  rcases hp with hp | hp
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hp hy)
theorem qq5085 (k : Fin m) :
    closure (qc8 k) = q3K k 0 (1/2) := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      exact ⟨ball_subset_closedBall hx.1, (show 0 < x k from hx.2).le⟩
    · exact (quC k 0 (1/2)).isClosed
  · intro x hx
    have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxk : 0 ≤ x k := hx.2
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := min (ε/2) (1/2)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have ht1 : t ≤ (1/2 : ℝ) := min_le_right _ _
    have hte : t ≤ ε/2 := min_le_left _ _
    have ht0 : 0 ≤ 1-t := by linarith
    let q : (EuclideanSpace ℝ (Fin m)) := (1/4 : ℝ) • EuclideanSpace.single k (1 : ℝ)
    have hq : ‖q‖ = (1/4 : ℝ) := by simp [q, norm_smul]
    have hqk : q k = (1/4 : ℝ) := by simp [q]
    let y : (EuclideanSpace ℝ (Fin m)) := (1-t) • x+t • q
    have hynorm : ‖y‖ < (1/2 : ℝ) := by
      calc
        ‖y‖ ≤ ‖(1-t) • x‖+‖t • q‖ := norm_add_le _ _
        _ = (1-t)*‖x‖+t*(1/4) := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos ht, hq]
        _ ≤ (1-t)*(1/2)+t*(1/4) := by gcongr
        _ < 1/2 := by linarith
    have hyk : 0 < y k := by
      change 0 < (1-t)*x k+t*q k
      rw [hqk]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hxk) (mul_pos ht (by norm_num))
    have hdiff : y-x = t • (q-x) := by dsimp only [y]; module
    have hdist : dist x y < ε := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t*‖q-x‖ ≤ t*(‖q‖+‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
        _ ≤ t*((1/4)+(1/2)) := by rw [hq]; gcongr
        _ < ε := by linarith
    exact ⟨y, ⟨by simpa only [mem_ball, dist_zero_right] using hynorm, hyk⟩, hdist⟩
section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def q57 (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) : Set E :=
  e.symm ⁻¹' qc8 k
theorem qof (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsOpen (q57 e k) :=
  (qq5083 k).preimage e.symm.continuous
theorem qv9 (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    Convex ℝ (q57 e k) := by
  intro x hx y hy a b ha hb hab
  change e.symm (a • x+b • y) ∈ qc8 k
  rw [map_add, map_smul, map_smul]
  exact qq5084 k hx hy ha hb hab
theorem qdK (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closure (q57 e k) = e.symm ⁻¹' q3K k 0 (1/2) := by
  have h := e.symm.toHomeomorph.preimage_closure (qc8 k)
  change e.symm ⁻¹' closure (qc8 k) =
    closure (e.symm ⁻¹' qc8 k) at h
  rw [q57, ← h, qq5085]
theorem qva (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsCompact (closure (q57 e k)) := by
  rw [qdK]
  have heq : e.symm ⁻¹' q3K k 0 (1/2) =
      e '' q3K k 0 (1/2) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hy
  rw [heq]
  exact (quC k 0 (1/2)).image e.continuous
theorem qvb (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    ∀ x ∈ closure (q57 e k),
      ∀ y ∈ closure (q57 e k), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  rw [qdK] at hx hy
  have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hx.1
  have hynorm : ‖y‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hy.1
  exact (norm_sub_le x y).trans (by linarith)
end Isometry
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
namespace KAD
open Set Metric
theorem qog
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D]; linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D]; linarith
  refine ⟨D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)
end KAD
end
end
section
open Set Metric Module
noncomputable section
namespace KAG
open KAJ
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
omit [NormedSpace ℝ F] in
theorem qoh
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : q6 e b g) {M : ℝ}
    (hn : ∀ x, x ∈ cthickening 1 (q1S e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M) : ∀ x, r x ≤ 0 → ‖g x‖ ≤ M := by
  intro x hx
  let y := q2A e b x
  have hy : y ∈ q1S e b K r :=
    q4F e b hr hbounded hx
  have hb : closedBall y 1 ⊆ cthickening 1 (q1S e b K r) :=
    (closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hy))
  have hys : y ∈ cthickening 1 (q1S e b K r) ∩ {x | r x ≤ 0} :=
    ⟨hb (by simp), hy.2⟩
  have h := hn y hys
  simpa only [y, hg.representative] using h
end KAG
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
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAK
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]
def q5F (L : T →+ E) (f : E → F) (x : E) : F :=
  ∑' z, f (x + L z)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qKl (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ f (x + L z))) := by
  obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) (subset_tsupport _ hy)
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith
theorem qq5334 (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} {q : ℕ∞} (hf : ContDiff ℝ q f) (hc : HasCompactSupport f) :
    ContDiff ℝ q (q5F L f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hfin⟩ := qKl L hL hc x
  have heq : q5F L f =ᶠ[𝓝 x]
      (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hf.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qKm (L : T →+ E) (f : E → F) (k : T) (x : E) :
    q5F L f (x + L k) = q5F L f x := by
  classical
  simpa only [q5F, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qq5335 (L : T →+ E) (f : E → F) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → f (x + L z) = 0) :
    q5F L f x = f x := by
  classical
  unfold q5F
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp
omit [NormedSpace ℝ E] in
theorem qq5336 (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) (A : F →L[ℝ] ℝ) (x : E)
    (hz : ∀ z : T, A (f (x + L z)) = 0) : A (q5F L f x) = 0 := by
  classical
  have hs := (qKl L hL hc).point_finite x
  have heq : q5F L f x = ∑ z ∈ hs.toFinset, f (x + L z) := by
    apply tsum_eq_sum
    intro z hz
    by_contra hn
    exact hz (hs.mem_toFinset.mpr hn)
  rw [heq, map_sum]
  simp only [hz, Finset.sum_const_zero]
omit [NormedSpace ℝ E] in
theorem qk7 (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)
end KAK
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
namespace KAD
open KAJ
variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance actionsFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance actionsFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance actionsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
def holderAction₂ (hα : 0 ≤ α) (A : KAJ.q1 X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : KAJ.q1 X E α) : KAJ.q1 X F α :=
  KAJ.q1.action hα (KAJ.q1.action hα A a) b
def holderAction₃ (hα : 0 ≤ α) (A : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : KAJ.q1 X E α) : KAJ.q1 X F α :=
  KAJ.q1.action hα (holderAction₂ hα A a b) c
def holderAction₄ (hα : 0 ≤ α) (A : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : KAJ.q1 X E α) : KAJ.q1 X F α :=
  KAJ.q1.action hα (holderAction₃ hα A a b c) d
theorem holderAction_bound (hα : 0 ≤ α) (A : KAJ.q1 X (E →L[ℝ] F) α)
    (a : KAJ.q1 X E α) {R N : ℝ} (hR : 0 ≤ R) (_ : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) : ‖KAJ.q1.action hα A a‖ ≤ 2*R*N := by
  exact (KAJ.q1.q4T hα A a).trans (by gcongr)
theorem holderAction₂_bound (hα : 0 ≤ α) (A : KAJ.q1 X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : KAJ.q1 X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
    ‖holderAction₂ hα A a b‖ ≤ (2*N)^2*R := by
  apply (holderAction_bound hα _ b (by positivity) hN
    (holderAction_bound hα A a hR hN hA ha) hb).trans
  exact le_of_eq (by ring)
theorem holderAction₃_bound (hα : 0 ≤ α) (A : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : KAJ.q1 X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
    ‖holderAction₃ hα A a b c‖ ≤ (2*N)^3*R := by
  apply (holderAction_bound hα _ c (by positivity) hN
    (holderAction₂_bound hα A a b hR hN hA ha hb) hc).trans
  exact le_of_eq (by ring)
theorem holderAction₄_bound (hα : 0 ≤ α)
    (A : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : KAJ.q1 X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
    ‖holderAction₄ hα A a b c d‖ ≤ (2*N)^4*R := by
  apply (holderAction_bound hα _ d (by positivity) hN
    (holderAction₃_bound hα A a b c hR hN hA ha hb hc) hd).trans
  exact le_of_eq (by ring)
theorem holder_action_power_mono {N R : ℝ} (hN : 1 ≤ N) (hR : 0 ≤ R)
    {k : ℕ} (hk : k ≤ 4) : (2*N)^k*R ≤ (2*N)^4*R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 2*N) hk) hR
end KAD
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace KAD
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance fourthChainFFirstGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance fourthChainFFirstSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance fourthChainFSecondGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFSecondSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFThirdGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFThirdSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainGFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance fourthChainGFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance fourthChainGSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainCFirstGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance fourthChainCFirstSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance fourthChainCSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
def fourthChainValue
    (f1 : F →L[ℝ] G)
    (f2 : F →L[ℝ] F →L[ℝ] G)
    (f3 : F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (f4 : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (g1 : E →L[ℝ] F)
    (g2 : E →L[ℝ] E →L[ℝ] F)
    (g3 : E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (g4 : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (q v w z : E) : G :=
      f4 (g1 q) (g1 v) (g1 w) (g1 z) +
      f3 (g2 q v) (g1 w) (g1 z) +
      f3 (g1 v) (g2 q w) (g1 z) +
      f3 (g1 v) (g1 w) (g2 q z) +
      f3 (g1 q) (g2 v w) (g1 z) +
      f2 (g3 q v w) (g1 z) +
      f2 (g2 v w) (g2 q z) +
      f3 (g1 q) (g1 w) (g2 v z) +
      f2 (g2 q w) (g2 v z) +
      f2 (g1 w) (g3 q v z) +
      f3 (g1 q) (g1 v) (g2 w z) +
      f2 (g2 q v) (g2 w z) +
      f2 (g1 v) (g3 q w z) +
      f2 (g1 q) (g3 v w z) +
      f1 (g4 q v w z)
def thirdChainFunction (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)
private def thirdChainTerm1 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)
private theorem thirdChainTerm1_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm1 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm1 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := ((hF₃.clm_apply (hG₁ v)).clm_apply (hG₁ w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm1, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm2 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)
private theorem thirdChainTerm2_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm2 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm2 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₂ v w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm2, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm3 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)
private theorem thirdChainTerm3_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm3 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm3 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ w)).clm_apply (hG₂ v z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm3, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm4 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)
private theorem thirdChainTerm4_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm4 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm4 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ v)).clm_apply (hG₂ w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm4, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm5 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)
private theorem thirdChainTerm5_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm5 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm5 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) v w z) +
        (fderiv ℝ f (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := hF₁.clm_apply (hG₃ v w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm5, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
theorem fderiv_thirdChainFunction {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (thirdChainFunction f g v w z) x q = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  obtain ⟨h1, d1⟩ := thirdChainTerm1_derivative hf hg v w z
  obtain ⟨h2, d2⟩ := thirdChainTerm2_derivative hf hg v w z
  obtain ⟨h3, d3⟩ := thirdChainTerm3_derivative hf hg v w z
  obtain ⟨h4, d4⟩ := thirdChainTerm4_derivative hf hg v w z
  obtain ⟨h5, d5⟩ := thirdChainTerm5_derivative hf hg v w z
  change fderiv ℝ (thirdChainTerm1 f g v w z + thirdChainTerm2 f g v w z +
    thirdChainTerm3 f g v w z + thirdChainTerm4 f g v w z + thirdChainTerm5 f g v w z) x q = _
  rw [fderiv_add (((h1.add h2).add h3).add h4) h5, fderiv_add ((h1.add h2).add h3) h4,
    fderiv_add (h1.add h2) h3, fderiv_add h1 h2]
  simp only [add_apply, d1, d2, d3, d4, d5, fourthChainValue]
  abel
theorem fourth_fderiv_comp {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  have hc₁ : ContDiffAt ℝ 3 (fderiv ℝ (fun y => f (g y))) x :=
    (hf.comp x hg).fderiv_right (by norm_num)
  have hc₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hc₁.fderiv_right (by norm_num)
  have hc₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x :=
    hc₂.fderiv_right (by norm_num)
  have hleft := (((hc₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) =ᶠ[𝓝 x]
      (fun y =>
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact qq4793 (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w z
  have hleftval := congrArg (fun L => L q) hleft.fderiv
  have hleftid : fderiv ℝ
      (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) x q =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      add_apply, zero_apply, map_zero, zero_add, add_zero] using hleftval
  rw [← hleftid]
  exact (congrArg (fun L : E →L[ℝ] G => L q) (heq.fderiv_eq (𝕜 := ℝ))).trans
    (fderiv_thirdChainFunction hf hg q v w z)
end KAD
end
end
section
noncomputable section
namespace KAD
open KAJ
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance fourthComposeScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeField1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthComposeField1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthComposeField2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
def holderFourthComposeTerms (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (i : Fin 15) : KAJ.q1 X ℝ α :=
  match i.val with
  | 0 => holderAction₄ hα Q (q1M (J) q) (q1M (J) v) (q1M (J) w) (q1M (J) z)
  | 1 => holderAction₃ hα T (q1M (q1M (K) q) v) (q1M (J) w) (q1M (J) z)
  | 2 => holderAction₃ hα T (q1M (J) v) (q1M (q1M (K) q) w) (q1M (J) z)
  | 3 => holderAction₃ hα T (q1M (J) v) (q1M (J) w) (q1M (q1M (K) q) z)
  | 4 => holderAction₃ hα T (q1M (J) q) (q1M (q1M (K) v) w) (q1M (J) z)
  | 5 => holderAction₂ hα H (q1M (q1M (q1M (L) q) v) w) (q1M (J) z)
  | 6 => holderAction₂ hα H (q1M (q1M (K) v) w) (q1M (q1M (K) q) z)
  | 7 => holderAction₃ hα T (q1M (J) q) (q1M (J) w) (q1M (q1M (K) v) z)
  | 8 => holderAction₂ hα H (q1M (q1M (K) q) w) (q1M (q1M (K) v) z)
  | 9 => holderAction₂ hα H (q1M (J) w) (q1M (q1M (q1M (L) q) v) z)
  | 10 => holderAction₃ hα T (q1M (J) q) (q1M (J) v) (q1M (q1M (K) w) z)
  | 11 => holderAction₂ hα H (q1M (q1M (K) q) v) (q1M (q1M (K) w) z)
  | 12 => holderAction₂ hα H (q1M (J) v) (q1M (q1M (q1M (L) q) w) z)
  | 13 => holderAction₂ hα H (q1M (J) q) (q1M (q1M (q1M (L) v) w) z)
  | _ => KAJ.q1.action hα D (q1M (q1M (q1M (q1M (V) q) v) w) z)
def holderFourthComposeComponent (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) : KAJ.q1 X ℝ α :=
  ∑ i : Fin 15, holderFourthComposeTerms hα D H T Q J K L V q v w z i
omit [FiniteDimensional ℝ E] in
theorem holderFourthComposeTerms_bound (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (i : Fin 15) :
    ‖holderFourthComposeTerms hα D H T Q J K L V q v w z i‖ ≤ (2*N)^4*R := by
  have hN₀ : 0 ≤ N := le_trans zero_le_one hN
  have hj (a : E) (ha : ‖a‖ ≤ 1) : ‖q1M J a‖ ≤ N :=
    (q3U J ha).trans hJ
  have hk (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖q1M (q1M K a) b‖ ≤ N :=
    (q3U _ hb).trans ((q3U K ha).trans hK)
  have hl (a b c : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
      ‖q1M (q1M (q1M L a) b) c‖ ≤ N :=
    (q3U _ hc).trans
      ((q3U _ hb).trans ((q3U L ha).trans hL))
  have hvv (a b c d : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ‖q1M (q1M (q1M (q1M V a) b) c) d‖ ≤ N :=
    (q3U _ hd).trans ((q3U _ hc).trans
      ((q3U _ hb).trans ((q3U V ha).trans hV)))
  have h1 (a : KAJ.q1 X E α) (ha : ‖a‖ ≤ N) :
      ‖KAJ.q1.action hα D a‖ ≤ (2*N)^4*R := by
    calc
      _ ≤ 2*R*N := holderAction_bound hα D a hR hN₀ hD ha
      _ = (2*N)^1*R := by ring
      _ ≤ _ := holder_action_power_mono hN hR (by norm_num)
  have h2 (a b : KAJ.q1 X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
      ‖holderAction₂ hα H a b‖ ≤ (2*N)^4*R :=
    (holderAction₂_bound hα H a b hR hN₀ hH ha hb).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h3 (a b c : KAJ.q1 X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
      ‖holderAction₃ hα T a b c‖ ≤ (2*N)^4*R :=
    (holderAction₃_bound hα T a b c hR hN₀ hT ha hb hc).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h4 (a b c d : KAJ.q1 X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
      ‖holderAction₄ hα Q a b c d‖ ≤ (2*N)^4*R :=
    holderAction₄_bound hα Q a b c d hR hN₀ hQ ha hb hc hd
  fin_cases i
  · exact h4 _ _ _ _ (hj q hq) (hj v hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hk q v hq hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hk q w hq hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hj w hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hk v w hv hw) (hj z hz)
  · exact h2 _ _ (hl q v w hq hv hw) (hj z hz)
  · exact h2 _ _ (hk v w hv hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hj w hw) (hk v z hv hz)
  · exact h2 _ _ (hk q w hq hw) (hk v z hv hz)
  · exact h2 _ _ (hj w hw) (hl q v z hq hv hz)
  · exact h3 _ _ _ (hj q hq) (hj v hv) (hk w z hw hz)
  · exact h2 _ _ (hk q v hq hv) (hk w z hw hz)
  · exact h2 _ _ (hj v hv) (hl q w z hq hw hz)
  · exact h2 _ _ (hj q hq) (hl v w z hv hw hz)
  · exact h1 _ (hvv q v w z hq hv hw hz)
omit [FiniteDimensional ℝ E] in
theorem holderFourthComposeComponent_bound (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖holderFourthComposeComponent hα D H T Q J K L V q v w z‖ ≤ 15*((2*N)^4*R) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 15, (2*N)^4*R := Finset.sum_le_sum (fun i _ =>
      holderFourthComposeTerms_bound hα D H T Q J K L V hR hN hD hH hT hQ hJ hK hL hV hq hv hw hz i)
    _ = _ := by simp
omit [FiniteDimensional ℝ E] in
theorem value_holderFourthComposeComponent (hα : 0 ≤ α)
    (D : KAJ.q1 X (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 X (E →L[ℝ] E) α)
    (K : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (x : X) :
    KAJ.q1.value (holderFourthComposeComponent hα D H T Q J K L V q v w z) x =
      fourthChainValue (KAJ.q1.value D x) (KAJ.q1.value H x) (KAJ.q1.value T x)
        (KAJ.q1.value Q x) (KAJ.q1.value J x) (KAJ.q1.value K x)
        (KAJ.q1.value L x) (KAJ.q1.value V x) q v w z := by
  change KAJ.q1.q4H (holderFourthComposeComponent hα D H T Q J K L V q v w z) x = _
  simp [holderFourthComposeComponent, holderFourthComposeTerms, Fin.sum_univ_succ,
    KAJ.q1.qfV, holderAction₂, holderAction₃, holderAction₄, fourthChainValue, add_assoc]
end KAD
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAD
open KAJ
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
local instance qq6986 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6987 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6988 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6989 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6990 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6991 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6992 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6993 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qoD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] F) (M : ℝ)
    (h : ∀ i, ‖A (b i)‖ ≤ M) : ‖A‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖A (b i)‖ := KAF.qgu b A
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp
omit [FiniteDimensional ℝ E] in
theorem qKV
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (M : ℝ)
    (h : ∀ i j k l, ‖A (b i) (b j) (b k) (b l)‖ ≤ M) :
    ‖A‖ ≤ (Fintype.card I : ℝ)^4*M := by
  calc
    _ ≤ (Fintype.card I : ℝ)*((Fintype.card I : ℝ)*((Fintype.card I : ℝ)*((Fintype.card I : ℝ)*M))) :=
      qoD b A _ (fun i =>
        qoD b (A (b i)) _ (fun j =>
          qoD b (A (b i) (b j)) _ (fun k =>
            qoD b (A (b i) (b j) (b k)) M (h i j k))))
    _ = _ := by ring
omit [FiniteDimensional ℝ E] in
theorem qq5433
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (t : S → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → I → KAJ.q1 S ℝ α)
    (hRn : ∀ i j k l, ‖R i j k l‖ ≤ C)
    (hRv : ∀ i j k l (x : S), KAJ.q1.value (R i j k l) x = t x (b i) (b j) (b k) (b l)) :
    ∃ Q : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x, KAJ.q1.value Q x = t x) ∧ ‖Q‖ ≤ (Fintype.card I : ℝ)^4*C := by
  let N := (Fintype.card I : ℝ)^4*C
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply qKV b
    intro i j k l
    rw [← hRv i j k l x]
    exact (KAJ.q1.q1r _ _).trans (hRn i j k l)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^4*(C*dist x y^α) := by
        apply qKV b
        intro i j k l
        simp only [sub_apply]
        rw [← hRv i j k l x, ← hRv i j k l y]
        exact (KAJ.q1.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k l) (Real.rpow_nonneg dist_nonneg _))
      _ = N*dist x y^α := by dsimp only [N]; ring
  let Q₀ : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨KAJ.q1.ofBounded hα Q₀ hh, fun _ => rfl, ?_⟩
  exact (KAJ.q1.q5g hα Q₀ hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le ht hN hn) le_rfl)
local instance qq6994 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq6995 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq6996 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6997 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6998 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6999 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7000 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7001 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem exists_composed_fourth_holder
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 4 u) (hG : ContDiff ℝ 4 G)
    (D : KAJ.q1 S (E →L[ℝ] ℝ) α)
    (H : KAJ.q1 S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : KAJ.q1 S (E →L[ℝ] E) α)
    (K : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E) α)
    (L : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hD : ∀ x : S, KAJ.q1.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, KAJ.q1.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hQ : ∀ x : S, KAJ.q1.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (G x))
    (hJ : ∀ x : S, KAJ.q1.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, KAJ.q1.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, KAJ.q1.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)
    (hV : ∀ x : S, KAJ.q1.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) x)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hDn : ‖D‖ ≤ R) (hHn : ‖H‖ ≤ R) (hTn : ‖T‖ ≤ R) (hQn : ‖Q‖ ≤ R)
    (hJn : ‖J‖ ≤ N) (hKn : ‖K‖ ≤ N) (hLn : ‖L‖ ≤ N) (hVn : ‖V‖ ≤ N) :
    q36 S α (fun y => u (G y)) ((Fintype.card I : ℝ)^4*(15*((2*N)^4*R))) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) :=
    h₂.fderiv_right (by norm_num)
  apply qq5433 b hα (by positivity) _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderFourthComposeComponent hα D H T Q J K L V (b i) (b j) (b k) (b l))
  · intro i j k l
    exact holderFourthComposeComponent_bound hα D H T Q J K L V hR hN
      hDn hHn hTn hQn hJn hKn hLn hVn
      (b.norm_eq_one i).le (b.norm_eq_one j).le (b.norm_eq_one k).le (b.norm_eq_one l).le
  · intro i j k l x
    rw [value_holderFourthComposeComponent, hD, hH, hT, hQ, hJ, hK, hL, hV]
    exact (fourth_fderiv_comp hu.contDiffAt hG.contDiffAt (b i) (b j) (b k) (b l)).symm
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAG KAJ KAE
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
local instance qq7002 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7003 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7004 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7005 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7006 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7007 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7008 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7009 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def qvS (K : Set E) (α : ℝ) (u : E → ℝ)
    (T W : E → E) (M : ℝ) : Prop :=
  ∃ H : KAJ.q1 K (E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : K, KAJ.q1.value H x =
      fderiv ℝ (fderiv ℝ (qh (qh u T) W)) x) ∧ ‖H‖ ≤ M
omit [FiniteDimensional ℝ E] in
theorem qq5434
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ} {u : E → ℝ} {T W : E → E}
    (U : KAJ.q2 (F := ℝ) hΩK α) (hUn : ‖U‖ ≤ M)
    (hU : ∀ x : K, KAJ.q2.qt U x =
      fderiv ℝ (fderiv ℝ (qh (qh u T) W)) x) :
    qvS K α u T W M := by
  refine ⟨U.val.2.2,hU,?_⟩
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans hUn
omit [FiniteDimensional ℝ E] in
theorem qq5435 {u : E → ℝ} {T W : E → E} {v w x : E}
    (hT : T =ᶠ[𝓝 x] fun _ => v) (hW : W =ᶠ[𝓝 x] fun _ => w) :
    qh (qh u T) W =ᶠ[𝓝 x]
      KAG.qe (KAG.qe u v) w := by
  have he : qh u T =ᶠ[𝓝 x] KAG.qe u v := by
    filter_upwards [hT] with y hy
    change fderiv ℝ u y (T y) = fderiv ℝ u y v
    rw [hy]
  filter_upwards [he.eventuallyEq_nhds,hW] with y hy hw
  change fderiv ℝ (qh u T) y (W y) =
    fderiv ℝ (KAG.qe u v) y w
  rw [hy.fderiv_eq,hw]
omit [FiniteDimensional ℝ E] in
theorem qq5436
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (B : I × I → KAJ.q1 S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ i j (x : S), KAJ.q1.value (B (i,j)) x =
      fderiv ℝ (fderiv ℝ (KAG.qe (KAG.qe u (b i)) (b j))) x)
    (hBn : ∀ p, ‖B p‖ ≤ M) :
    q36 S α u ((Fintype.card I : ℝ)^4*M) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  apply qq5433 b hα hM _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => q1M (q1M (B (i,j)) (b k)) (b l))
  · intro i j k l
    exact (q3U _ (b.norm_eq_one l).le).trans
      ((q3U _ (b.norm_eq_one k).le).trans (hBn (i,j)))
  · intro i j k l x
    rw [qjO,qjO,hB,Function.comp_apply,
      qvk u hu,
      KAF.q95 _
        (KAG.q29 hu (by norm_num) _)]
omit [FiniteDimensional ℝ E] in
theorem qq5437
    (b : OrthonormalBasis I ℝ E) {K S : Set E} (hSK : S ⊆ K) {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → E → E)
    (hT : ∀ i (x : S), T i =ᶠ[𝓝 (x : E)] fun _ => b i)
    (hB : ∀ i j, qvS K α u (T i) (T j) M) :
    q36 S α u ((Fintype.card I : ℝ)^4*M) := by
  classical
  have hh (p : I × I) := hB p.1 p.2
  choose B hBv hBn using hh
  let ι : S → K := fun x => ⟨x,hSK x.property⟩
  have hι : Isometry ι := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rfl
  let B' (p : I × I) := KAE.qdn hα ι hι (B p)
  apply qq5436 b hα hM u hu B'
  · intro i j x
    change KAJ.q1.value (B (i,j)) (ι x) = _
    rw [hBv]
    exact (qq5435 (hT i x) (hT j x)).fderiv.fderiv_eq
  · intro p
    exact (KAE.qgf hα ι hι (B p)).trans (hBn p)
end KAD
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAK
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]
theorem qq5438
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : ∀ x ∈ S, ∀ z : T, x + L z ∈ S)
    (A : E → F →L[ℝ] ℝ) (hAp : ∀ x z, A (x + L z) = A x)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hAf : ∀ x ∈ U ∩ S, A x (f x) = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ (∀ x ∈ S, A x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  obtain ⟨d, hd, hgap⟩ := qk7 L hLi hL
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a ha
  let R : ℝ := min (ε/2) (d/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRd : R ≤ d/4 := min_le_right _ _
  let b : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  let φ : E → F := fun x ↦ b x • f x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.smul hf
  have hφzero (x : E) (hx : R ≤ dist x a) : φ x = 0 := by
    simp only [φ, b.zero_of_le_dist hx, zero_smul]
  have hφc : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_closedBall a R)
    intro x hx
    exact hφzero x (le_of_not_ge hx)
  have hφA (x : E) (hx : x ∈ S) : A x (φ x) = 0 := by
    by_cases hdist : dist x a < R
    · have hxU : x ∈ U := hεU (hdist.trans hRε)
      simp only [φ, map_smul, hAf x ⟨hxU, hx⟩, smul_zero]
    · rw [hφzero x (le_of_not_gt hdist), map_zero]
  refine ⟨q5F L φ, qq5334 L hL hφ hφc,
    fun x z ↦ qKm L φ z x, ?_, ball a (R/2), isOpen_ball,
    mem_ball_self (by positivity), ?_, ?_⟩
  · intro x hx
    apply qq5336 L hL hφc (A x) x
    intro z
    rw [← hAp x z]
    exact hφA (x + L z) (hS x hx z)
  · intro x hx
    apply hεU
    change dist x a < ε
    have hxR : dist x a < R/2 := hx
    linarith
  · intro x hx
    have hself : φ x = f x := by
      change b x • f x = f x
      rw [b.one_of_mem_closedBall (show dist x a ≤ R/2 from le_of_lt hx), one_smul]
    rw [← hself]
    apply qq5335
    intro z hz
    apply hφzero
    have htriangle : ‖L z‖ ≤ dist (x + L z) a + dist x a := by
      have ht := dist_triangle (x + L z) a x
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_sub_rev] using ht
    have hzlower := hgap z hz
    have hxR : dist x a < R/2 := hx
    linarith
variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qvT
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (hrp : KAG.q6 e lat r)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → E) (hf : ContDiff ℝ ∞ f)
    (htan : ∀ x ∈ U, r x = 0 → fderiv ℝ r x (f x) = 0) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ KAG.q6 e lat g ∧
      (∀ x, r x = 0 → fderiv ℝ r x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  let L := q4J e lat
  have hshift (x : E) (z : Submodule.span ℤ (Set.range lat)) :
      x + L z = e.symm ((e x).1 + (z : P), (e x).2) := by
    change x + e.symm ((z : P), 0) = _
    simpa only [add_comm] using (KAG.q3j e x (z : P)).symm
  have hLi : Function.Injective L := by
    intro z w h
    apply Subtype.ext
    have he := congrArg (fun x : E ↦ (e x).1) h
    simpa only [L, q4J, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply] using he
  obtain ⟨g, hg, hgp, hgt, hlocal⟩ := qq5438 L hLi
    (qeJ e lat) {x | r x = 0}
    (by
      intro x hx z
      change r (x + L z) = 0
      rw [hshift, hrp x z]
      exact hx)
    (fderiv ℝ r) (by intro x z; rw [hshift]; exact hrp.fderiv x z)
    hU ha f hf (fun x hx ↦ htan x hx.1 hx.2)
  refine ⟨g, hg, ?_, hgt, hlocal⟩
  intro x z
  rw [← hshift]
  exact hgp x z
end KAK
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAK
open KAG
variable {E I P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5439
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {r : E → ℝ}
    (hr : Continuous r) (hrp : KAG.q6 e lat r) {a : E} (ha : r a < 0)
    (v : I → E) :
    ∃ ρ > 0, ∃ T : I → E → E,
      closedBall a ρ ⊆ {x | r x < 0} ∧
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, KAG.q6 e lat (T i)) ∧
      (∀ i x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i x, x ∈ closedBall a ρ → T i =ᶠ[𝓝 x] fun _ => v i) := by
  classical
  have hU : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  have hex (i : I) := qvT e lat r hrp hU ha
    (fun _ => v i) contDiff_const (by
      intro x hx hz
      have hneg : r x < 0 := hx
      exact (ne_of_lt hneg hz).elim)
  choose T hT hTp hTtan O hO haO hOU hTO using hex
  let W := {x | r x < 0} ∩ ⋂ i, O i
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite hO)
  have haW : a ∈ W := ⟨ha,mem_iInter.mpr haO⟩
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW a haW
  have hball : closedBall a (δ/2) ⊆ W := by
    intro x hx
    exact hδW (lt_of_le_of_lt hx (half_lt_self hδ))
  refine ⟨δ/2,half_pos hδ,T,fun x hx => (hball hx).1,hT,hTp,hTtan,?_⟩
  intro i x hx
  have hxi : x ∈ O i := mem_iInter.mp (hball hx).2 i
  filter_upwards [(hO i).mem_nhds hxi] with y hy
  exact hTO i hy
end KAK
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAG
open KAD KAK
variable {E P V ι Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def qvU (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (α : ℝ) (u : Z → E → ℝ) : Prop :=
  ∀ T W : E → E, ContDiff ℝ ∞ T → ContDiff ℝ ∞ W →
    q6 e lat T → q6 e lat W →
    (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    ∃ M > 0, ∀ z, KAD.qvS {x | r x ≤ 0} α (u z) T W M
theorem qvU.qq5440
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r : E → ℝ} {α : ℝ}
    {u : Z → E → ℝ} (h : qvU e lat r α u)
    (hr : Continuous r) (hrp : q6 e lat r)
    (hα : 0 ≤ α) (hu : ∀ z, ContDiff ℝ 4 (u z)) {a : E} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ z,
      KAD.q36 (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z) C := by
  classical
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ρ,hρ,T,hball,hT,hTp,hTtan,hTg⟩ :=
    KAK.qq5439 e lat hr hrp ha (fun i => b i)
  have hb (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :=
    h (T p.1) (T p.2) (hT p.1) (hT p.2) (hTp p.1) (hTp p.2) (hTtan p.1) (hTtan p.2)
  choose M hM hMb using hb
  let N := (∑ p, M p)+1
  have hsum : 0 ≤ ∑ p, M p := Finset.sum_nonneg (fun p _ => (hM p).le)
  have hN : 0 ≤ N := by dsimp [N]; linarith
  have hMN (p) : M p ≤ N := by
    have hle : M p ≤ ∑ q, M q :=
      Finset.single_le_sum (fun q _ => (hM q).le) (Finset.mem_univ p)
    dsimp [N]
    linarith
  let C := (Module.finrank ℝ E : ℝ)^4*N+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro z
  have hlocal : KAD.q36 (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
      ((Module.finrank ℝ E : ℝ)^4*N) := by
    suffices H : KAD.q36 (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ)^4*N) by
      simpa only [Fintype.card_fin] using H
    apply KAD.qq5437 b
      (K := {x | r x ≤ 0}) (S := closedBall a ρ ∩ {x | r x ≤ 0})
      (fun x hx => hx.2) hα hN (u z) (hu z) T
    · intro i x
      exact hTg i x x.property.1
    · intro i j
      obtain ⟨B,hB,hBn⟩ := hMb (i,j) z
      exact ⟨B,hB,hBn.trans (hMN (i,j))⟩
  exact hlocal.mono (by dsimp [C]; linarith)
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
namespace KAD
open KAJ
private theorem qq5525 {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (T B : KAJ.q1 X F α) (hT : ‖T‖ ≤ M) :
    ∃ Q : KAJ.q1 X F α, (∀ x, KAJ.q1.value Q x = KAJ.q1.value T x+KAJ.q1.value B x) ∧
      ‖Q‖ ≤ M+‖B‖ :=
  ⟨T+B,fun _ => rfl,(norm_add_le T B).trans (add_le_add hT le_rfl)⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance qq7177 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7178 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7179 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7180 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7181 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7182 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7183 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7184 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qLc [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 5 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : KAJ.q1 K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, KAJ.q1.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u)))) :=
    h₃.fderiv_right (by norm_num)
  exact KAJ.qc2 hK _ h₄ hα hα1
theorem qq5526 {u v : E → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y)))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 3 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := hu₂.fderiv_right (by norm_num)
  have hv₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) := hv₂.fderiv_right (by norm_num)
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) =
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y := by
    funext y
    exact qus (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) y
  rw [heq]
  exact fderiv_sub (hu₃.differentiable one_ne_zero x) (hv₃.differentiable one_ne_zero x)
theorem qLd {K : Set E} {α M : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hT : q36 K α (fun y => u y-v y) M)
    (B : KAJ.q1 K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ x : K, KAJ.q1.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x) :
    q36 K α u (M+‖B‖) := by
  obtain ⟨T,hT,hTn⟩ := hT
  obtain ⟨Q,hQ,hQn⟩ := qq5525 T B hTn
  refine ⟨Q,?_,hQn⟩
  intro x
  rw [hQ,hT,hB,qq5526 hu hv]
  exact sub_add_cancel _ _
end KAD
end
end
section
noncomputable section
open Set Module Metric
open scoped ContDiff ComplexOrder
namespace KAE
open KAG KAI KAJ KAD KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
theorem qY.qq5527
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htan : Fact (KAG.TangentBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (KAG.q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    KAG.qvU e lat r (d.exponent/2)
      (fun s : KAG.qR e lat r B₀ F₀ F₁ => s.u) := by
  intro T W hT hW hTp hWp hTtan hWtan
  obtain ⟨M,hM,hjets⟩ := d.qLb e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T W
    (hT.of_le (by simp)) (hW.of_le (by simp)) hTp hWp hTtan hWtan
  refine ⟨M,hM,?_⟩
  intro s
  obtain ⟨U,hUn,_,_,_,hU₂⟩ := hjets s
  exact KAD.qq5434 U hUn (fun x => (hU₂ x).symm)
theorem qY.qq5528
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htan : Fact (KAG.TangentBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (KAG.q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : (KAG.q0 (n+1) 4)} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      KAD.q36 (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  have hfields := d.qq5527 e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hbound⟩ := hfields.qq5440 hr.continuous hrp hα
    (fun s => s.smooth) ha
  have hc : IsCompact (closedBall a ρ ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a ρ).inter_right (isClosed_le hr.continuous continuous_const)
  obtain ⟨B,hB⟩ := KAD.qLc hc B₀ hB₀ hα hα1
  refine ⟨ρ,hρ,C+‖B‖,add_pos_of_pos_of_nonneg hC (norm_nonneg B),?_⟩
  intro s
  have heq : (fun y => (B₀ y+s.u y)-B₀ y) = s.u := by funext y; ring
  have hsub : KAD.q36 (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
      (fun y => (B₀ y+s.u y)-B₀ y) C := by
    rw [heq]
    exact hbound s
  exact KAD.qLd ((hB₀.of_le (by norm_num)).add s.smooth)
    (hB₀.of_le (by norm_num)) hsub B hB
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
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAK
open KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qLf {G P : E → E}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P) (v : E) :
    ContDiff ℝ ∞ (KAD.q26 G P v) := by
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  exact (hDG.comp hP).clm_apply contDiff_const
omit [FiniteDimensional ℝ E] in
theorem qq5536
    {G P : E → E} {r : E → ℝ} (hG : Differentiable ℝ G) (hr : Differentiable ℝ r)
    {U W : Set E} (hW : IsOpen W) (hmap : MapsTo P U W)
    (hinv : ∀ x ∈ U, G (P x) = x)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hlevel : ∀ z ∈ W, r (G z) = c + ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∀ x ∈ U, fderiv ℝ r x (KAD.q26 G P v x) = 0 := by
  intro x hx
  have hlocal : (fun z ↦ r (G z)) =ᶠ[𝓝 (P x)] (fun z ↦ c + ℓ z) := by
    filter_upwards [hW.mem_nhds (hmap hx)] with z hz
    exact hlevel z hz
  have hleft : HasFDerivAt (fun z ↦ r (G z))
      ((fderiv ℝ r (G (P x))).comp (fderiv ℝ G (P x))) (P x) :=
    (hr (G (P x))).hasFDerivAt.comp (P x) (hG (P x)).hasFDerivAt
  have hright : HasFDerivAt (fun z ↦ c + ℓ z) ℓ (P x) := by
    exact ℓ.hasFDerivAt.const_add c
  have hd : (fderiv ℝ r (G (P x))).comp (fderiv ℝ G (P x)) = ℓ :=
    hleft.fderiv.symm.trans (hlocal.fderiv_eq.trans hright.fderiv)
  have he := congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hd
  simpa only [ContinuousLinearMap.comp_apply, hinv x hx, KAD.q26, hv] using he
variable {m : ℕ} {P₀ V₀ ι : Type*}
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [Fintype ι]
end KAK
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
def FourthChartBound {e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (KAG.q0 (n+1) 4)) (k : Fin m)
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
      T i =ᶠ[𝓝 (G z)] KAD.q26 G Q (e₀ (EuclideanSpace.single i 1))),
    ∃ C > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      KAD.q36 D (d.exponent/2) (s.u ∘ G) C
theorem qY.qq5555
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [hchart : Fact (KAE.FourthChartBound d)]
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
      KAD.q36 D (d.exponent/2) (s.u ∘ G) C := hchart.out e₀ k G Q hG hQ hS hSc hcompact hdiam hGK hGΩ hD hDc hDS hinv T hT hTp htan hTg
end KAE
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAK
open KAD KAG
variable {E I P₀ V₀ ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [Fintype ι]
theorem qq5556
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀)
    (a : E) (f : E → E) (hf : ContDiff ℝ ∞ f) :
    ∃ T : E → E, ContDiff ℝ ∞ T ∧ KAG.q6 e lat T ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T f O := by
  obtain ⟨T,hT,hTp,_,O,hO,haO,_,heq⟩ :=
    qvT e lat (fun _ => (-1 : ℝ))
      (fun _ _ => rfl) isOpen_univ (mem_univ a) f hf (by
        intro x hx hz
        norm_num at hz)
  exact ⟨T,hT,hTp,O,hO,haO,heq⟩
theorem qq5557
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : KAG.q6 e lat r)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a) (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∃ T : E → E, ContDiff ℝ ∞ T ∧ KAG.q6 e lat T ∧
      (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T (KAD.q26 G P v) O := by
  obtain ⟨_,R,hR,U,hU,haU,hRU,hGP,hPU⟩ :=
    KAD.qbT (hP.of_le (by simp)) (hG.of_le (by simp))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  have ht := qq5536
    (hG.differentiable (by simp)) (hr.differentiable (by simp)) isOpen_ball hPU hGP
    ℓ (r a) (by
      intro z hz
      have hz2 : z ∈ closedBall (0 : E) 2 :=
        ball_subset_closedBall ((ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num)) hz)
      have he := hlevel z hz2
      linarith) v hv
  obtain ⟨T,hT,hTp,hTtan,O,hO,haO,_,heq⟩ :=
    qvT e lat r hrp hU haU
      (KAD.q26 G P v) (qLf hG hP v)
      (fun x hx _ => ht x hx)
  exact ⟨T,hT,hTp,hTtan,O,hO,haO,heq⟩
theorem qq5558
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : KAG.q6 e lat r)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a) (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z)
    (k : I) (v : I → E) (hv : ∀ i, i ≠ k → ℓ (v i) = 0) :
    ∃ δ > 0, δ < 1 ∧ ∃ T : I → E → E,
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, KAG.q6 e lat (T i)) ∧
      (∀ i, i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i z, z ∈ closedBall 0 δ →
        T i =ᶠ[𝓝 (G z)] KAD.q26 G P (v i)) := by
  classical
  have hex (i : I) : ∃ T : E → E, ContDiff ℝ ∞ T ∧ KAG.q6 e lat T ∧
      (i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T (KAD.q26 G P (v i)) O := by
    by_cases hik : i = k
    · obtain ⟨T,hT,hTp,O,hO,haO,heq⟩ := qq5556 e lat a
        (KAD.q26 G P (v i)) (qLf hG hP (v i))
      exact ⟨T,hT,hTp,fun h => (h hik).elim,O,hO,haO,heq⟩
    · obtain ⟨T,hT,hTp,hTtan,O,hO,haO,heq⟩ :=
        qq5557 e lat hr hrp hG hP hG0 hinv
          ℓ hlevel (v i) (hv i hik)
      exact ⟨T,hT,hTp,fun _ => hTtan,O,hO,haO,heq⟩
  choose T hT hTp hTtan O hO haO hTO using hex
  let W := G ⁻¹' (⋂ i, O i)
  have hW : IsOpen W := (isOpen_iInter_of_finite hO).preimage hG.continuous
  have h0W : (0 : E) ∈ W := by
    change G 0 ∈ ⋂ i, O i
    rw [hG0]
    exact mem_iInter.mpr haO
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ,hδ,hδ1,T,hT,hTp,hTtan,?_⟩
  intro i z hz
  have hzW : z ∈ W := hεW (lt_of_le_of_lt hz hδε)
  have hzi : G z ∈ O i := mem_iInter.mp hzW i
  filter_upwards [(hO i).mem_nhds hzi] with y hy
  exact hTO i hy
end KAK
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance qq7267 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq7268 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq7269 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7270 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7271 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7272 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7273 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7274 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem qq5559 {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : KAJ.q1 S (E →L[ℝ] E) α)
      (K : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E) α)
      (L : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, KAJ.q1.value J x = fderiv ℝ P x) ∧
      (∀ x : S, KAJ.q1.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, KAJ.q1.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, KAJ.q1.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P)))) := h₃.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := KAJ.qc2 hS _ (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K,hK⟩ := KAJ.qc2 hS _ (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L,hL⟩ := KAJ.qc2 hS _ (h₃.of_le (by norm_num)) hα hα1
  obtain ⟨V,hV⟩ := KAJ.qc2 hS _ h₄ hα hα1
  exact ⟨J,K,L,V,hJ,hK,hL,hV⟩
end KAD
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ KAG
private abbrev fourthPullHolderNorm (X F : Type*) [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) : Norm (KAJ.q1 X F α) := inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthPull1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPullMap1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap4Norm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) := fourthPullHolderNorm _ _ α
omit [DecidableEq I] in
theorem exists_fourth_holder_of_chart_jets
    {S K : Set (EuclideanSpace ℝ I)} {α A L : ℝ} (hα : 0 ≤ α) (hA : 1 ≤ A) (hL : 0 ≤ L)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) (hPK : MapsTo P S K)
    (hpl : ∀ x y : S, dist (P x) (P y) ≤ L*dist x y)
    (J : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₂ : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₃ : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₄ : KAJ.q1 S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (hJ : ∀ x : S, KAJ.q1.value J x = fderiv ℝ P x)
    (hJ₂ : ∀ x : S, KAJ.q1.value J₂ x = fderiv ℝ (fderiv ℝ P) x)
    (hJ₃ : ∀ x : S, KAJ.q1.value J₃ x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x)
    (hJ₄ : ∀ x : S, KAJ.q1.value J₄ x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x)
    (hJn : ‖J‖ ≤ A) (hJ₂n : ‖J₂‖ ≤ A) (hJ₃n : ‖J₃‖ ≤ A) (hJ₄n : ‖J₄‖ ≤ A)
    (v : (EuclideanSpace ℝ I) → ℝ) (hv : ContDiff ℝ 4 v) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hvb : KAG.q3E v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ N*‖x-y‖^α)
    (hvfour : q36 K α v M) :
    q36 S α (fun y => v (P y))
      ((Fintype.card I : ℝ)^4*(15*((2*A)^4*(max 1 (L^α)*(N+M))))) := by
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let p : S → K := fun x => ⟨P x,hPK x.property⟩
  have hp : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨D',H',T',hD',hH',hT',hD'n,hH'n,hT'n⟩ :=
    qq4868 hα hL hN hN p hp hpl v (hv.of_le (by norm_num)) hvb hvn hvh
  obtain ⟨Q,hQ,hQn⟩ := hvfour
  obtain ⟨Q',hQ',hQ'n⟩ := KAJ.qdC hα Q p hp hL hpl
  have hNlarge : B*N ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM) hB
  have hMlarge : B*M ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) hB
  have hqval (x : S) : KAJ.q1.value Q' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) (P x) := (hQ' x).trans (hQ (p x))
  have hqnorm : ‖Q'‖ ≤ B*(N+M) :=
    hQ'n.trans ((mul_le_mul_of_nonneg_left hQn hB).trans hMlarge)
  exact exists_composed_fourth_holder (EuclideanSpace.basisFun I ℝ) hα hv hP
    D' H' T' Q' J J₂ J₃ J₄ hD' hH' hT' hqval hJ hJ₂ hJ₃ hJ₄
    (mul_nonneg hB (add_nonneg hN hM)) hA
    (hD'n.trans hNlarge) (hH'n.trans hNlarge) (hT'n.trans hNlarge) hqnorm hJn hJ₂n hJ₃n hJ₄n
end KAD
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance qq7275 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq7276 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq7277 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7278 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7279 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7280 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7281 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq7282 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem qq5560 {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ (J : KAJ.q1 S (E →L[ℝ] E) α)
      (K : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E) α)
      (L : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : KAJ.q1 S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, KAJ.q1.value J x = fderiv ℝ P x) ∧
      (∀ x : S, KAJ.q1.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, KAJ.q1.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, KAJ.q1.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) ∧
      ‖J‖ ≤ A ∧ ‖K‖ ≤ A ∧ ‖L‖ ≤ A ∧ ‖V‖ ≤ A := by
  obtain ⟨J,K,L,V,hJ,hK,hL,hV⟩ := qq5559 hS hP hα hα1
  let A := 1+‖J‖+‖K‖+‖L‖+‖V‖
  have hA : 1 ≤ A := by dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L,norm_nonneg V]
  refine ⟨A,hA,J,K,L,V,hJ,hK,hL,hV,?_,?_,?_,?_⟩
  · dsimp only [A]; linarith [norm_nonneg K,norm_nonneg L,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg L,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L]
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq7283 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7284 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7285 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7286 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7287 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7288 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7289 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7290 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7291 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7292 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7293 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7294 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7295 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7296 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7297 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7298 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
omit [DecidableEq I] in
theorem qq5561 {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 4 v →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] u) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → KAG.q3E v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      q36 K α v M → q36 S α u (C*(N+M)) := by
  obtain ⟨A,hA,J,J₂,J₃,J₄,hJ,hJ₂,hJ₃,hJ₄,hJn,hJ₂n,hJ₃n,hJ₄n⟩ :=
    qq5560 hS hP hα hα1
  obtain ⟨L,hL,_,hLip⟩ := KAG.qdh P (hP.of_le (by norm_num))
    hS (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := (Fintype.card I : ℝ)^4*15*(2*A)^4*B+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro K hPK v u hv heq N M hN hM hvb hvn hvh hvfour
  have hpl (x y : S) : dist (P x) (P y) ≤ L*dist x y := by
    simpa only [Subtype.dist_eq,dist_eq_norm,Real.rpow_one] using hLip x x.property y y.property
  have hc := exists_fourth_holder_of_chart_jets hα hA hL.le (hP.of_le (by norm_num))
    hPK hpl J J₂ J₃ J₄ hJ hJ₂ hJ₃ hJ₄
    hJn hJ₂n hJ₃n hJ₄n
    v hv hN hM hvb hvn hvh hvfour
  have hc' : q36 S α (fun y => v (P y)) (C*(N+M)) := hc.mono (by
    calc
      _ = (C-1)*(N+M) := by dsimp only [C]; ring
      _ ≤ C*(N+M) := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hN hM))
  obtain ⟨U,hU,hUn⟩ := hc'
  refine ⟨U,?_,hUn⟩
  intro x
  exact (hU x).trans ((((heq x x.property).fderiv.fderiv).fderiv).fderiv_eq)
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq7299 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7300 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7301 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7302 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7303 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7304 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7305 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7306 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem qq5562 {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 5 P) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 5 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ,
      ContDiff ℝ 4 v → ContDiff ℝ 4 u →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] (fun y => u y-B₀ y)) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → KAG.q3E v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      q36 K α v M → q36 S α u (C*(1+N+M)) := by
  obtain ⟨C₀,hC₀,hreturn⟩ := qq5561 hS hP hα hα1
  obtain ⟨Q,hQ⟩ := qLc hS B₀ hB₀ hα hα1
  refine ⟨C₀+‖Q‖+1,by positivity,?_⟩
  intro K hPK v u hv hu heq N M hN hM hvb hvn hvh hvfour
  have hreturned := hreturn K hPK v (fun y => u y-B₀ y) hv heq N M hN hM hvb hvn hvh hvfour
  exact (qLd hu (hB₀.of_le (by norm_num)) hreturned Q hQ).mono
    (qut hC₀.le (norm_nonneg Q) hN hM le_rfl)
end KAD
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace KAD
open KAJ KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq7307 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7308 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7309 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7310 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7311 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7312 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem qq5563 {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c) (hr : Continuous r)
    (hP : ContDiff ℝ 5 P) (hG : ContDiff ℝ 5 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 5 B₀)
    {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ R > 0, ∃ C > 0, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 4 u →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      KAG.q3E (fun z => u (G z)-B₀ (G z))
        (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α N →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z‖ ≤ N) →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z}, ∀ w ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) w‖ ≤ N*‖z-w‖^α) →
      q36 (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α (fun z => u (G z)-B₀ (G z)) M →
      q36 (closedBall a R ∩ {x | r x ≤ 0}) α u (C*(1+N+M)) := by
  obtain ⟨R,hR,V,hV,_,hRV,hleft,hmaps⟩ := quu hc
    (hP.of_le (by norm_num)) (hG.of_le (by norm_num)) hG0 hinv hlevel hra hδ
  have hcompact : IsCompact (closedBall a R ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a R).inter_right (isClosed_le hr continuous_const)
  obtain ⟨C,hC,hreturn⟩ := qq5562 hcompact hP B₀ hB₀ hα hα1
  refine ⟨R,hR,C,hC,?_⟩
  intro u hu N M hN hM hb hn hh hf
  have heq (x) (hx : x ∈ closedBall a R ∩ {x | r x ≤ 0}) :
      (fun y => u (G (P y))-B₀ (G (P y))) =ᶠ[𝓝 x] (fun y => u y-B₀ y) := by
    filter_upwards [hV.mem_nhds (hRV hx.1)] with y hy
    rw [hleft y hy]
  exact hreturn _ hmaps _ u
    ((hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num)))
    hu heq N M hN hM hb hn hh hf
end KAD
end
end
section
noncomputable section
open Set
namespace KAD
open KAJ KAE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance qq7313 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7314 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7315 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7316 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7317 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7318 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7319 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7320 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem q36.restrict {S K : Set E} {α M : ℝ} {u : E → ℝ}
    (h : q36 K α u M) (hSK : S ⊆ K) (hα : 0 ≤ α) :
    q36 S α u M := by
  obtain ⟨T,hT,hTn⟩ := h
  let g : S → K := fun x => ⟨x,hSK x.property⟩
  have hg : Isometry g := fun x y => rfl
  exact ⟨KAE.qdn hα g hg T,fun x => hT (g x),
    (KAE.qgf hα g hg T).trans hTn⟩
end KAD
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAK
open KAG KAD
variable {E P V ι : Type*} {m : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5564
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (e₀ : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : KAG.q6 e lat r)
    (a : E) (hreg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G Q : E → E) (δ : ℝ) (T : Fin m → E → E),
      0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Q ∧ G 0 = a ∧
      (∀ z ∈ closedBall 0 2,
        ((fun y => Q (G y)) =ᶠ[𝓝 z] id) ∧ r (G z)-r a = -c*(e₀.symm z) k) ∧
      0 < δ ∧ (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, KAG.q6 e lat (T i)) ∧
      (∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0) ∧
      (∀ i z, z ∈ closedBall 0 δ →
        T i =ᶠ[𝓝 (G z)] KAD.q26 G Q (e₀ (EuclideanSpace.single i 1))) := by
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    KAD.qoe e₀ k hr a hreg
  have h0 : (0 : E) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  let ℓ : E →L[ℝ] ℝ := (-c) •
    ((EuclideanSpace.proj k).comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z := fun z hz => (hchart z hz).2
  have hv (i : Fin m) (hi : i ≠ k) : ℓ (e₀ (EuclideanSpace.single i 1)) = 0 := by
    simp [ℓ,Ne.symm hi]
  obtain ⟨δ,hδ,_,T,hT,hTp,htan,hTg⟩ := qq5558 e lat hr hrp
    hG hQ hG0 (hchart 0 h0).1 ℓ hlevel k (fun i => e₀ (EuclideanSpace.single i 1)) hv
  exact ⟨c,G,Q,δ,T,hc,hG,hQ,hG0,hchart,hδ,hT,hTp,htan,hTg⟩
omit [FiniteDimensional ℝ E] in
theorem qq5565 (e₀ : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} {a : E} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : E → E)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (KAD.q57 e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (KAD.q57 e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (KAD.q57 e₀ k) {x | r x < 0} := by
  have hclosed (z : E) (hz : z ∈ closure (KAD.q57 e₀ k)) :
      e₀.symm z ∈ KAD.q3K k 0 (1/2) := by
    rw [KAD.qdK] at hz
    exact hz
  have hball (z : E) (hz : z ∈ closure (KAD.q57 e₀ k)) :
      z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall,dist_zero_right,e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall,dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz,?_,?_⟩
  · intro z hz
    have he := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra,sub_zero] at he
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have he := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra,sub_zero] at he
    nlinarith
end KAK
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped ContDiff Topology ComplexOrder
namespace KAE
open KAG KAI KAJ KAD KAC KAK
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance qq7321 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7322 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7323 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7324 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7325 : NormedAddCommGroup ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7326 : NormedSpace ℝ ((KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] (KAG.q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem qY.qq5566
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [hchart : Fact (KAE.FourthChartBound d)]
    [htp : Fact (KAE.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (KAG.q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : (KAG.q0 (n+1) 4)} (hra : r a = 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      KAD.q36 (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  classical
  let e₀ : (EuclideanSpace ℝ (Fin ((n+1)*4))) ≃ₗᵢ[ℝ] (KAG.q0 (n+1) 4) := (KAG.q4V (n+1)).symm
  let k : Fin ((n+1)*4) := ⟨0,by omega⟩
  obtain ⟨c,G,Q,δ,T,hc,hG,hQ,hG0,hchart,hδ,hT,hTp,htan,hTg⟩ :=
    KAK.qq5564 e lat e₀ k hr hrp a (hreg a hra)
  have h0 : (0 : (KAG.q0 (n+1) 4)) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  let S := KAD.q57 e₀ k
  let D := closure S ∩ closedBall 0 δ
  have hSC : IsCompact (closure S) := KAD.qva e₀ k
  have hSc : Convex ℝ S := KAD.qv9 e₀ k
  obtain ⟨hball,hGK,hGΩ⟩ := KAK.qq5565 e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨M,hM,hfourth⟩ := d.qq5555 e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ e₀ k G Q
    (hG.of_le (by simp)) (hQ.of_le (by simp)) (KAD.qof e₀ k)
    hSc hSC (KAD.qvb e₀ k) hGK hGΩ
    (hSC.inter_right isClosed_closedBall) (hSc.closure.inter (convex_closedBall 0 δ))
    (fun _ hx => hx.1) (fun z hz => (hchart z (hball hz.1)).1)
    T (fun i => (hT i).of_le (by simp)) hTp htan (fun i z hz => hTg i z hz.2)
  have hne : {x | r x ≤ 0}.Nonempty := ⟨a,hra.le⟩
  obtain ⟨L,hL,hlower⟩ := d.qLe (by omega) e lat hK hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ G (hG.of_le (by simp))
    (KAD.qof e₀ k) hSc hSC (KAD.qvb e₀ k) hGK hGΩ
  let ε := min δ (1/2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  let A := ball (0 : (KAG.q0 (n+1) 4)) ε ∩ {z | 0 ≤ (e₀.symm z) k}
  have hAS : A ⊆ closure S := by
    intro z hz
    rw [KAD.qdK]
    refine ⟨?_,hz.2⟩
    have hzε : ‖z‖ < ε := by simpa only [mem_ball,dist_zero_right] using hz.1
    simpa only [mem_closedBall,dist_zero_right,e₀.symm.norm_map] using
      hzε.le.trans (min_le_right δ (1/2))
  have hAD : A ⊆ D := by
    intro z hz
    exact ⟨hAS hz,closedBall_subset_closedBall (min_le_left δ (1/2))
      (ball_subset_closedBall hz.1)⟩
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := KAD.qq5563 hc hr.continuous
    (hQ.of_le (by simp)) (hG.of_le (by simp)) hG0 (hchart 0 h0).1
    (fun z hz => (hchart z hz).2) hra B₀ hB₀ hα hα1 hε
  refine ⟨ρ,hρ,C*(1+L+M),mul_pos hC (by positivity),?_⟩
  intro s
  obtain ⟨hlo,Ds,hDs,hDsn⟩ := hlower s
  have heq : (fun z => (B₀ (G z)+s.u (G z))-B₀ (G z)) = s.u ∘ G := by
    funext z; dsimp only [Function.comp_apply]; ring
  apply hreturn _ ((hB₀.of_le (by norm_num)).add s.smooth) L M hL.le hM.le
  · rw [heq]
    exact ⟨fun x hx => hlo.value x (hAS hx),fun x hx => hlo.first x (hAS hx),
      fun x hx => hlo.second x (hAS hx),fun x hx y hy => hlo.qbM x (hAS hx) y (hAS hy),
      fun x hx y hy => hlo.first_sub x (hAS hx) y (hAS hy),
      fun x hx y hy => hlo.second_sub x (hAS hx) y (hAS hy)⟩
  · rw [heq]
    intro z hz
    rw [← hDs ⟨z,hAS hz⟩]
    exact (KAJ.q1.q1r Ds _).trans hDsn
  · rw [heq]
    intro z hz w hw
    rw [← hDs ⟨z,hAS hz⟩,← hDs ⟨w,hAS hw⟩]
    exact (KAJ.q1.norm_sub_le Ds _ _).trans (by
      simpa only [Subtype.dist_eq,dist_eq_norm] using
        mul_le_mul_of_nonneg_right hDsn (Real.rpow_nonneg (dist_nonneg (x := (⟨z,hAS hz⟩ : closure S))
          (y := ⟨w,hAS hw⟩)) (d.exponent/2)))
  · rw [heq]
    exact (hfourth s).restrict hAD hα
end KAE
end
end
section
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace KAG
open KAJ
variable {E P V F ι A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem qq5567
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : A → E → F) (hg : ∀ a, Continuous (g a)) (hgp : ∀ a, q6 e b (g a))
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C > 0,
      ∀ a y, y ∈ closedBall x δ → r y ≤ 0 →
        ‖g a y‖ ≤ C ∧ ∀ z, z ∈ closedBall x δ → r z ≤ 0 →
          ‖g a y-g a z‖ ≤ C*dist y z^α) :
    ∃ M > 0, ∀ a, ∃ T : KAJ.q1 {x | r x ≤ 0} F α,
      (∀ x : {x | r x ≤ 0}, KAJ.q1.value T x = g a x) ∧ ‖T‖ ≤ M := by
  let S := cthickening 1 (q1S e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (q3Y e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ x ∈ S, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ a y, y ∈ S → dist y x ≤ δ →
        ‖g a y‖ ≤ C*1 ∧ ∀ z, z ∈ S → dist z x ≤ δ →
          ‖g a y-g a z‖ ≤ C*1*dist y z^α := by
    intro x hx
    obtain ⟨δ,hδ,C,hC,hloc⟩ := hlocal x hx.2
    refine ⟨δ,C,hδ,hC,?_⟩
    intro a y hy hyx
    obtain ⟨hn,hh⟩ := hloc a y hyx hy.2
    refine ⟨by simpa only [mul_one] using hn,?_⟩
    intro z hz hzx
    simpa only [mul_one] using hh z hzx hz.2
  obtain ⟨C,hC,hn,hh⟩ := KAD.qog hS
    g (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hα hloc
  have hnorm (a) : ∀ x, r x ≤ 0 → ‖g a x‖ ≤ C :=
    qoh e b hrp hbounded (g a) (hgp a)
      (fun x hx => by simpa only [mul_one] using hn a x hx)
  have hholder := qez e b hrp hbounded g hgp hα.le hC.le hC.le
    hnorm (fun a x hx y hy => by simpa only [mul_one] using hh a x hx y hy)
  refine ⟨3*C,by positivity,?_⟩
  intro a
  let g₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => g a x) ((hg a).comp continuous_subtype_val) C (fun x => hnorm a x x.property)
  have hg₀ : ∀ x y, ‖g₀ x-g₀ y‖ ≤ (C+2*C)*dist x y^α :=
    fun x y => hholder a x x.property y y.property
  let T := KAJ.q1.ofBounded hα.le g₀ hg₀
  refine ⟨T,fun _ => rfl,?_⟩
  apply KAJ.q1.q4S hα.le (by positivity)
  · intro x
    exact (hnorm a x x.property).trans (by linarith)
  · intro x y
    change ‖g₀ x-g₀ y‖ ≤ 3*C*dist x y^α
    calc
      _ ≤ (C+2*C)*dist x y^α := hg₀ x y
      _ = _ := by ring
end KAG
end
end
section
open Set Metric Module
noncomputable section
namespace KAG
open KAJ KAD
variable {E P V ι A : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq7327 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7328 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7329 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7330 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7331 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7332 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7333 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7334 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5568
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : A → E → ℝ) (hu : ∀ a, ContDiff ℝ 4 (u a)) (hup : ∀ a, q6 e b (u a))
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C > 0, ∀ a,
      KAD.q36 (closedBall x δ ∩ {y | r y ≤ 0}) α (u a) C) :
    ∃ M > 0, ∀ a, KAD.q36 {x | r x ≤ 0} α (u a) M := by
  let g (a : A) := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u a))))
  have hg (a : A) : Continuous (g a) := by
    have h₁ : ContDiff ℝ 3 (fderiv ℝ (u a)) := (hu a).fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u a))) := h₁.fderiv_right (by norm_num)
    have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u a)))) := h₂.fderiv_right (by norm_num)
    exact h₃.continuous_fderiv one_ne_zero
  have hgp (a : A) : q6 e b (g a) := (hup a).fderiv.fderiv.fderiv.fderiv
  apply qq5567 e b hK hr hrp hbounded g hg hgp hα
  intro x hx
  obtain ⟨δ,hδ,C,hC,hlocal⟩ := hlocal x hx
  refine ⟨δ,hδ,C,hC,?_⟩
  intro a y hy hry
  obtain ⟨T,hT,hTn⟩ := hlocal a
  have hv (z) (hz : z ∈ closedBall x δ ∩ {y | r y ≤ 0}) :
      KAJ.q1.value T ⟨z,hz⟩ = g a z := hT _
  constructor
  · rw [← hv y ⟨hy,hry⟩]
    exact (KAJ.q1.q1r T _).trans hTn
  · intro z hz hrz
    rw [← hv y ⟨hy,hry⟩,← hv z ⟨hz,hrz⟩]
    exact (KAJ.q1.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace KAE
open KAG KAI KAD KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
theorem qY.qq5569
    (e : (KAG.q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [hchart : Fact (KAE.FourthChartBound d)]
    [htan : Fact (KAG.TangentBound d)]
    [htp : Fact (KAE.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (KAG.q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      KAD.q36 {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+s.u y) C := by
  apply KAG.qq5568 e lat hK hr.continuous hrp hbounded
    (fun s : KAG.qR e lat r B₀ F₀ F₁ => fun y => B₀ y+s.u y)
    (fun s => (hB₀.of_le (by norm_num)).add s.smooth)
    (fun s => hBp.add s.periodic) (half_pos d.exponent_pos)
  intro x hx
  rcases eq_or_lt_of_le hx with hboundary | hinterior
  · exact d.qq5566 e lat hK hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁
      hbounded hreg hrpos hpos₀ hpos₁ hboundary
  · exact d.qq5528 e lat hK hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁
      hbounded hreg hrpos hpos₀ hpos₁ hinterior
end KAE
end
end

open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1 OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

open KAG KAJ KAC KAI KAE KAD OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open Filter Set
open scoped Topology ContDiff ComplexOrder ENNReal
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro m hm
  obtain _ | n := m
  · omega
  dsimp only
  intro P V ι _ _ _ _ _ _ _ e lat K hK r hr hrp hbounded hreg hrpos hx B₀ F hB₀ hF hBp hFp hbase hdet hpos α ha ha1 hprior hthird htang hchart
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
  letI : Fact (FourthChartBound d) := ⟨by
    intro l e₀ k g Q hg hQ U A hU hUc hcomp hdiam hgK hgΩ hA hAc hAS hinv Y hY hYp htan hYg
    obtain ⟨C,_,hc⟩ := ((chartConstant (n+1) e lat r B₀ F α g A).exists.choose_spec ⊤).mp (hchart g A)
    obtain ⟨hC,hb⟩ := hc ⟨l,e₀,k,Q,U,Y,hg,hQ,hU,hUc,hcomp,hdiam,hgK,hgΩ,hA,hAc,hAS,hinv,hY,hYp,htan,hYg⟩
    dsimp only at hb
    simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hb
    refine ⟨C,hC,?_⟩
    intro sol
    obtain ⟨a,b,p,ha,hb⟩ := hb sol.t sol.parameter sol.u ⟨sol.smooth,sol.periodic,sol.zero,sol.positive,sol.equation⟩
    exact ⟨⟨(a,b),p⟩,ha,hb⟩⟩
  obtain ⟨M,hM,hbound⟩ := d.qq5569 e lat hK hr (hB₀.of_le (by simp))
    (hF₀.of_le (by simp)) (hF.of_le (by simp)) hrp hBp hp₀ hFp hbounded hreg hrpos hpos₀ hpos
  apply ((fourthConstant (n+1) e lat r B₀ F α).exists.choose_spec ⊤).mpr
  dsimp only
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1]
  refine ⟨M, ENNReal.ofReal_lt_top, hM, ?_⟩
  rintro t ht u ⟨hu,hup,hz,hpo,he⟩
  obtain ⟨Q,hQ,hQn⟩ := hbound ⟨t,ht,u,hu,hup,hz,hpo,he⟩
  exact ⟨Q.val.1,Q.val.2,Q.property,hQ,hQn⟩
