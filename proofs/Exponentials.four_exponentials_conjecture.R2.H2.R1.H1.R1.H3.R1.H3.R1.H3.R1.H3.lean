import OMAReductions.R_Exponentials_four_exponentials_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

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

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Finset Matrix Polynomial
open MatrixApprox
variable {ι R K : Type*} {n : ℕ}
section Vander
variable [CommSemiring R] (z : ι → R)
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)
theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl
theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _
end Vander
theorem vander_eq_rectVandermonde [CommRing R] (n : ℕ) (z : ι → R) :
    vander n z = rectVandermonde z 1 n := by
  ext; simp [vander_apply, rectVandermonde_apply]
theorem vander_eq_vandermonde [CommRing R] (z : Fin n → R) :
    vander n z = vandermonde z := rfl
section Interp
variable [Field K] [Fintype ι] {z : ι → K}
open Classical in
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j
theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!
theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)
theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]
theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i
def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
    Coord ι (Fin n) K where
  mat := vander n z
  inv := lagrange n z
  mat_inv := vander_mul_lagrange_of_le hc.le hz
  inv_mat := lagrange_mul_vander_of_le hc.ge hz
end Interp
theorem vandermonde_inv_eq_lagrange [Field K] {z : Fin n → K}
    (hz : Function.Injective z) : (vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)
section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub
private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this
private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k
theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _
theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _
open Real (exp)
theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)
end Abv
open Real (exp)
section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}
theorem small_vander (hh : 0 ≤ h) (hv : ∀ i, ‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z) := by
  intro i j
  rw [vander_apply, norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)
structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖
theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this
theorem Tame.mono (hz : Tame h z) {h' : ℝ} (le : h ≤ h') : Tame h' z where
  nonneg := hz.nonneg.trans le
  norm_le i := (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij := (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)
theorem Tame.small_vander (hz : Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le
variable [Fintype ι]
theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]
theorem Tame.small_coord (hz : Tame h z) (hc : Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)) := by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_), hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)
theorem small_vandermonde_inv {z : Fin n → K} (hz : Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹ := by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2
end Norm
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Readout.Decoder ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe MatrixApprox
def send {m U : ℕ} {I : Type} (a : I → Fin m) (x : I → Fin U) : I → Fin (U + m) :=
  fun i => ⟨(x i).val + (a i).val, Nat.add_lt_add (x i).isLt (a i).isLt⟩
variable (B : Board)
abbrev plan (U : Type) [Fintype U] [Nonempty U] : Braid.Shape where
  A := B.PayloadA
  B := B.PayloadB
  U := U
  X := B.RailA
  Y := B.RailB
  R := B.Ia → Fin (B.U + B.m)
  V := B.Ib → Fin (B.U + B.m)
  sendA := send
  sendB := send
theorem plan_valid (hv : B.Valid) (U : Type) [Fintype U] [Nonempty U] :
    (plan B U).Valid B.s B.n := by
  have hs : (1:ℝ) ≤ B.s := by exact_mod_cast NeZero.one_le
  have hU : (0:ℝ) < B.U := Nat.cast_pos.mpr (NeZero.pos _)
  have ret (I : Type) [Finite I] (hI : Nat.card I ≤ Nat.card B.Ia + Nat.card B.Ib) :
      logCard (I → Fin (B.U + B.m)) ≤ logCard (I → Fin B.U) + (B.s : ℝ)^(-30 : ℤ) := by
    rw [← sub_le_iff_le_add', logCard_fun, logCard_fun, ← mul_sub,
      logCard_fin, logCard_fin, Nat.cast_add, ← Real.log_div (by positivity) hU.ne']
    refine le_trans ?_ (hv.m_tiny.trans (zpow_le_zpow_right₀ hs (by decide)))
    rw [mul_div_assoc]
    have h := Real.log_le_sub_one_of_pos (show 0 < ((B.U:ℝ)+B.m)/B.U by positivity)
    rw [add_div, div_self hU.ne', add_sub_cancel_left] at h
    rw [add_div, div_self hU.ne']
    exact mul_le_mul_of_nonneg (by exact_mod_cast hI) h (by positivity) (by positivity)
  refine ⟨?_, hv.log_N, ?_, ?_, ?_⟩
  · exact (pow_le_pow_right₀ hs (by decide : 30 ≤ 100000000)).trans hv.N_s
  · change _ ≤ 10 * B.N
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) hv.N_pos.le)
    simp only [Board.RailA, Board.RailB, Board.N, Board.payloadA, Board.payloadB,
      Board.PayloadA, Board.PayloadB, logCard_fun, logCard_fin, ← add_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.log_U (by positivity)
  · exact ret _ (Nat.le_add_right ..)
  · exact ret _ (Nat.le_add_left ..)
abbrev Idle (L Aux : Type) := (B.Ia → L) × (B.Ib → L) × Aux
section Labels
variable {B} {L Aux : Type} [Fintype L] [Nonempty L] [Fintype Aux] [Nonempty Aux]
def encode (e : ZMod B.n ≃ Fin B.m × L) :
    Slots B Aux ≃ (plan B (Idle B L Aux)).Msg where
  toFun s :=
    (fun j => (e (s.1 j)).1, fun j => (e (s.2.1 j)).1,
      fun j => (e (s.1 j)).2, fun j => (e (s.2.1 j)).2, s.2.2)
  invFun o :=
    (fun j => e.symm (o.1 j, o.2.2.1 j),
      fun j => e.symm (o.2.1 j, o.2.2.2.1 j), o.2.2.2.2)
  left_inv := by intro; simp
  right_inv := by intro; simp
end Labels
open Real (exp)
section Block
variable {m U : ℕ} {I : Type} [Fintype I]
def normCost (k : I → Fin m) : ℝ := ∑ i, ((k i).val:ℝ)^2
def cross (k : I → Fin m) (x : I → Fin U) : ℝ :=
  ∑ i, 2 * ((k i).val : ℝ) * (x i).val
def cap (m U : ℕ) : ℝ := (m:ℝ)^2 + 2 * m * U
theorem normCost_nonneg (k : I → Fin m) : 0 ≤ normCost k := by unfold normCost; positivity
theorem costs_le (k : I → Fin m) (x : I → Fin U) :
    normCost k + cross k x ≤ Nat.card I * cap m U := by
  rw [normCost, cross, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ((k i).val:ℝ) ≤ m := by exact_mod_cast (k i).isLt.le
  have : ((x i).val:ℝ) ≤ U := by exact_mod_cast (x i).isLt.le
  unfold cap
  gcongr
def gap (a k : I → Fin m) : ℝ :=
  ∑ i, (((a i).val : ℝ) - (k i).val)^2
theorem gap_nonneg (a k : I → Fin m) : 0 ≤ gap a k := by unfold gap; positivity
theorem gap_ge {a k : I → Fin m} (h : a ≠ k) : 1 ≤ gap a k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  unfold gap
  apply le_trans _ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rcases lt_or_gt_of_ne hi with h|h
  · have : ((a i).val:ℝ)+1 ≤ (k i).val := by exact_mod_cast (show (a i).val+1 ≤ _ from h)
    nlinarith
  · have : ((k i).val:ℝ)+1 ≤ (a i).val := by exact_mod_cast (show (k i).val+1 ≤ _ from h)
    nlinarith
theorem cost_identity {a k : I → Fin m} {x x' : I → Fin U} (h : send a x = send k x') :
    normCost a + cross k x - (normCost k + cross k x') = gap a k := by
  simp only [normCost, cross, gap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ((x i).val:ℝ) + (a i).val = (x' i).val + (k i).val := by
    exact_mod_cast (congrArg Fin.val (congrFun h i))
  linear_combination 2 * ((k i).val:ℝ) * he
omit [Fintype I] in
theorem send_injective (a : I → Fin m) : Function.Injective (send (U := U) a) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h i)))
def center (t : ℝ) (a : I → Fin m) : ℂ := exp (-t * normCost a)
theorem norm_center (t : ℝ) (a : I → Fin m) :
    ‖center t a‖ = exp (-t * normCost a) :=
  Complex.norm_of_nonneg (Real.exp_pos _).le
end Block
def totalCap : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cap B.m B.U
section Two
variable {B} {U : Type} [Fintype U] [Nonempty U] {t : ℝ}
def normProfile (t : ℝ) (φ : (Braid.Shape.Msg (plan B U)) → B.RailA → B.RailB → ℂ) : Prop :=
  ∀ o x y, ‖φ o x y‖ = exp (-t * (cross o.1 x + cross o.2.1 y))
def endpoint (t : ℝ) (φ : (Braid.Shape.Msg (plan B U)) → B.RailA → B.RailB → ℂ)
    (o : (Braid.Shape.Msg (plan B U))) (x : B.RailA) (y : B.RailB) : ℂ :=
  (center t o.1 * center t o.2.1 * φ o x y)⁻¹
variable {φ : (plan B U).Msg → B.RailA → B.RailB → ℂ}
theorem norm_endpoint (h : normProfile t φ) (o : (Braid.Shape.Msg (plan B U))) x y :
    ‖endpoint t φ o x y‖ =
      exp (t * (normCost o.1 + cross o.1 x + (normCost o.2.1 + cross o.2.1 y))) := by
  rw [endpoint, norm_inv, norm_mul, norm_mul, norm_center, norm_center, h,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
  congr 1; ring
theorem prefactor_le (ht : 0 ≤ t) (h : normProfile t φ)
    (a : B.PayloadA) (b : B.PayloadB) (o : (Braid.Shape.Msg (plan B U))) x y :
    ‖center t a * center t b * endpoint t φ o x y‖ ≤ exp (t * totalCap B) := by
  rw [norm_mul, norm_mul, norm_center, norm_center, norm_endpoint h,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  refine (add_le_of_nonpos_left (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (normCost_nonneg a))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (normCost_nonneg b)))).trans ?_
  rw [totalCap, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (costs_le ..) (costs_le ..)) ht
open scoped Classical in
theorem decoder (ht : 0 ≤ t) (h : normProfile t φ)
    (a : B.PayloadA) (b : B.PayloadB) (o o' : (Braid.Shape.Msg (plan B U))) x x' y y'
    (hx : send a x = send o'.1 x') (hy : send b y = send o'.2.1 y') :
    ‖center t a * center t b * endpoint t φ o' x' y' *
        (if o = o' then φ o' x y else 0) -
      (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ exp (-t) := by
  by_cases hno : o ≠ o'
  · simpa [hno] using (Real.exp_pos (-t)).le
  push Not at hno
  subst o'
  rw [if_pos rfl]
  split
  · next hall =>
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hall
      rw [endpoint, mul_right_comm, mul_inv_cancel₀, sub_self, norm_zero]
      · exact (Real.exp_pos _).le
      rw [← norm_ne_zero_iff, norm_mul, norm_mul, norm_center, norm_center, h]
      positivity
  · next hn =>
      have hgap : 1 ≤ gap a o.1 + gap b o.2.1 := by
        by_cases ha : a = o.1
        · by_cases hb : b = o.2.1
          · subst a b
            exact False.elim (hn ⟨rfl, send_injective _ hx, send_injective _ hy, rfl, rfl⟩)
          exact (gap_ge hb).trans (le_add_of_nonneg_left (gap_nonneg ..))
        exact (gap_ge ha).trans (le_add_of_nonneg_right (gap_nonneg ..))
      rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_center, norm_center, norm_endpoint h, h,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      rw [← cost_identity hx, ← cost_identity hy] at hgap
      linarith only [mul_le_mul_of_nonneg_left hgap ht]
end Two
section Pair
variable {S W X Y : Type} [Fintype S] [Fintype W] {r h : ℝ}
open Matrix
private theorem repair (gL gR : Coord W S ℂ)
    {A : Matrix S S ℂ} {A₀ : Matrix W W ℂ}
    (hA : Near r h (gL.change gR A) A₀) :
    ∃ A', LowRank r (A' - A) ∧ Near 0 h A₀ (gL.change gR A') := by
  classical
  obtain ⟨Z, e, d⟩ := hA.symm.corrected
  refine ⟨gL.inv * Z * gR.mat, ?_, ?_⟩
  · have h' := (d.mul_left gL.inv).mul_right gR.mat
    rwa [Matrix.mul_sub, Matrix.sub_mul, Coord.change, ← Matrix.mul_assoc gL.inv,
      ← Matrix.mul_assoc gL.inv, gL.inv_mat, Matrix.one_mul,
      Matrix.mul_assoc A, gR.inv_mat, Matrix.mul_one] at h'
  · rw [Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gL.mat_inv, Matrix.one_mul,
      Matrix.mul_assoc, gR.mat_inv, Matrix.mul_one]
    exact e.near
private theorem pair_read
    {ga : X → Matrix S S ℂ} {gb : Y → Matrix S S ℂ}
    {a : X → Matrix W W ℂ} {b : Y → Matrix W W ℂ}
    (hh : h ≤ 0)
    (ha : ∀ x, MatSmall 0 (a x)) (hb : ∀ y, MatSmall 0 (b y))
    (g₀ g₁ g₂ : Coord W S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x)) (a x))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y)) (b y)) :
    ∃ (A : X → Matrix S S ℂ) (C : Y → Matrix S S ℂ),
      (∀ x, LowRank r (A x - ga x)) ∧
      (∀ y, LowRank r (C y - gb y)) ∧
      ∀ x y, MatSmall (h + logCard W + 2)
        (g₂.mat * C y * A x * g₀.inv - b y * a x) := by
  classical
  choose A ra ea using fun x => repair _ _ (hga x)
  choose C rc ec using fun y => repair _ _ (hgb y)
  refine ⟨A, C, ra, rc, fun x y => ?_⟩
  have h' := ((ec y).mul (ea x) (hb y) (ha x)).symm
  rw [add_zero, add_zero, zero_add, max_eq_left (show h + h ≤ h by linarith),
    max_self, Coord.change, Coord.change] at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ g₁.inv,
    g₁.inv_mat, Matrix.mul_one] at h'
  rw [logCard_eq_log_fintype_card]
  exact h'.small
end Pair
section Reach
variable {B} {U : Type} [Fintype U] [Nonempty U] {t : ℝ}
variable {S W : Type} [Fintype S] [Fintype W] [DecidableEq W] {r h H : ℝ}
open Matrix
private theorem retarget {p : Prop} {d d' : Decidable p} {x : ℂ} {c : ℝ}
    (h : ‖x - @ite ℂ p d 1 0‖ ≤ c) : ‖x - @ite ℂ p d' 1 0‖ ≤ c :=
  Subsingleton.elim d d' ▸ h
omit [Fintype W] in
private theorem diagonal_bound {I : Type} [Fintype I] {k : W → I → Fin B.m}
    (ht : 0 ≤ t) {amp : (I → Fin B.U) → W → ℂ}
    (ha : ∀ x w, ‖amp x w‖ = exp (-t * cross (k w) x))
    (x : I → Fin B.U) : MatSmall 0 (diagonal (amp x)) := by
  apply MatSmall.diagonal
  intro w
  rw [ha, Real.exp_le_exp]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
  unfold cross
  positivity
private theorem reach_aux (ht : 0 ≤ t) (hh : h ≤ 0)
    (hprec : -t + 1 ≤ H)
    (herr : t * totalCap B + (h + logCard W + 2) + 1 ≤ H)
    {ga : B.RailA → Matrix S S ℂ} {gb : B.RailB → Matrix S S ℂ}
    (e : W ≃ (plan B U).Msg)
    {a : B.RailA → W → ℂ} {b : B.RailB → W → ℂ}
    (ha : ∀ x w, ‖a x w‖ = exp (-t * cross (e w).1 x))
    (hb : ∀ y w, ‖b y w‖ = exp (-t * cross (e w).2.1 y))
    (g₀ g₁ g₂ : Coord W S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x)) (diagonal (a x)))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y)) (diagonal (b y))) :
    (plan B U).Reach r H ga gb := by
  classical
  obtain ⟨A, C, ra, rc, err⟩ := pair_read hh (diagonal_bound ht ha)
    (diagonal_bound ht hb) _ _ _ hga hgb
  let φ (o : (plan B U).Msg) (x : B.RailA) (y : B.RailB) :=
    b y (e.symm o) * a x (e.symm o)
  have profile : normProfile t φ := by
    intro o x y
    dsimp [φ]
    rw [ norm_mul, ha, hb, Equiv.apply_symm_apply, mul_add, Real.exp_add, mul_comm]
  refine ⟨A, C, ra, rc, center t, center t, endpoint t φ,
    g₀.inv.submatrix id e.symm, g₂.mat.submatrix e.symm id, ?_⟩
  intro o o' x x' y y' k l hx hy
  have herr' := err x y (e.symm o') (e.symm o)
  have entry :
      (diagonal (b y) * diagonal (a x)) (e.symm o') (e.symm o) =
        if o = o' then φ o' x y else 0 := by
    rw [diagonal_mul_diagonal, diagonal_apply]
    split
    · rename_i he
      rw [if_pos (e.symm.injective he).symm]
    · rename_i he
      rw [if_neg (fun hc => he (congrArg _ hc.symm))]
  rw [Matrix.sub_apply, entry] at herr'
  have bound := norm_add_le_exp
    (norm_mul_le_exp (prefactor_le ht profile k l o' x' y') herr')
    (decoder ht profile k l o o' _ _ _ _ hx hy)
  rw [mul_sub, ← add_sub_assoc, sub_add_cancel] at bound
  have hfinal := bound.trans (Real.exp_le_exp.mpr (show _ ≤ H by
    rw [← max_add_add_right]
    exact max_le herr hprec))
  exact retarget hfinal
end Reach
section Final
variable {B} {L Aux S : Type} [Fintype L] [Nonempty L]
  [Fintype Aux] [Nonempty Aux] [DecidableEq Aux] [Fintype S]
open Matrix
theorem reach (e : ZMod B.n ≃ Fin B.m × L)
    {b : ZMod B.n → ℂ} {t h r H : ℝ}
    (hb : ∀ z, ‖b z‖ = exp (-t * (2 * (e z).1.val)))
    (ht : 0 ≤ t) (hh : h ≤ 0)
    (hprec : -t + 1 ≤ H)
    (herr : t * totalCap B + (h + logCard (Slots B Aux) + 2) + 1 ≤ H)
    {ga : B.RailA → Matrix S S ℂ} {gb : B.RailB → Matrix S S ℂ}
    (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x))
      (diagonal (fun i => ∏ j, b (i.1 j) ^ (x j).val)))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y))
      (diagonal (fun i => ∏ j, b (i.2.1 j) ^ (y j).val))) :
    (plan B (Idle B L Aux)).Reach r H ga gb := by
  refine reach_aux ht hh hprec herr (encode e) ?_ ?_ _ _ _ hga hgb
  all_goals
    intro x w
    rw [norm_prod, cross, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, hb, ← Real.exp_nat_mul, mul_comm, mul_assoc]
    rfl
end Final
open Grid
variable {ι : Type}
theorem exists_tame [Finite ι] {a : ι → ℂ}
    (hi : Function.Injective a) (ha : ∀ z, ‖a z‖ = 1) : ∃ h, Tame h a := by
  obtain ⟨h, hh⟩ := (Set.finite_range (fun p : ι × ι => -Real.log ‖a p.1 - a p.2‖)).bddAbove
  refine ⟨max h 0, le_max_right _ _, fun z => ?_, fun z z' hne => ?_⟩
  · rw [ha]
    exact Real.one_le_exp (le_max_right _ _)
  · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hne))
    rw [← Real.le_log_iff_exp_le hp]
    exact neg_le.mpr ((hh (Set.mem_range_self (z, z'))).trans (le_max_left _ _))
private theorem sep_radial {r s : ℝ} {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * ‖x - y‖ ≤ exp 1 * ‖r * x - s * y‖ := by
  have hr' := Complex.norm_of_nonneg hr
  have hs' := Complex.norm_of_nonneg hs
  rw [← hr', ← norm_mul, mul_sub]
  rw [hr']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s * y) _).trans ?_
  have hh := abs_norm_sub_norm_le ((r:ℂ) * x) (s * y)
  rw [norm_mul, norm_mul, hr', hs', hx, hy, mul_one, mul_one] at hh
  rw [← sub_mul, norm_mul, hy, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]
  exact (add_le_add_right hh _).trans (by
    rw [← two_mul]
    gcongr
    exact (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1))
theorem choose_nodes {a : ι → ℂ} {h t : ℝ} {m : ℕ}
    (ha : ∀ z, ‖a z‖ = 1) (htm : Tame h a) (ht : 0 ≤ t) (k : ι → Fin m) :
    ∃ b : ι → ℂ, Tame (h + 1 + t * (2 * m)) b ∧
      ∀ z, ‖b z‖ = exp (-t * (2 * (k z).val)) := by
  let e z := -t * (2 * (k z).val)
  let b z := (exp (e z) : ℂ) * a z
  have hb z : ‖b z‖ = exp (e z) := by
    dsimp [b]
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ha, mul_one]
  have hh := htm.nonneg
  refine ⟨b, ⟨by positivity, fun z => ?_, fun z z' hne => ?_⟩, hb⟩
  · rw [hb, Real.exp_le_exp]
    refine le_trans (b := 0) ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)
  · rw [← mul_le_mul_iff_right₀ (Real.exp_pos 1)]
    refine le_trans ?_ (sep_radial (ha z) (ha z') (Real.exp_pos (e z)).le
      (Real.exp_pos (e z')).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (htm.sep _ _ hne) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp [e]
    have : ((k z).val:ℝ) ≤ m := by exact_mod_cast (k z).isLt.le
    linarith only [mul_le_mul_of_nonneg_left this ht]
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Readout.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open MatrixApprox Matrix
section
variable {K Z : Type*} [Field K] [Fintype Z] [DecidableEq Z] {n : ℕ} {z w : Z → K}
lemma shift_vander (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (k : ℕ) (i j : Fin n) (h : k + j.val < n) :
    let V := vanderCoord hc hz
    V.symm.change V.symm (diagonal fun s => z s ^ k) i j =
      (1 : Matrix (Fin n) (Fin n) K) i ⟨k + j.val, h⟩ := by
  intro V
  rw [← V.inv_mat, Coord.change, Matrix.mul_assoc, Coord.symm_mat,
    Coord.symm_inv, Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) ?_
  rw [diagonal_mul]
  exact (pow_add (z s) k j.val).symm
theorem rank_deform (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (hw : Function.Injective w) (k : ℕ) :
    let G := (vanderCoord hc hw).comp (vanderCoord hc hz).symm
    LowRank k (G.change G (diagonal fun s => z s ^ k) - diagonal fun s => w s ^ k) := by
  let V := vanderCoord hc hz
  let W := vanderCoord hc hw
  have hr : LowRank k
      (V.symm.change V.symm (diagonal fun s => z s ^ k) -
        W.symm.change W.symm (diagonal fun s => w s ^ k)) := by
    refine (LowRank.of_cols (fun j => n ≤ k + j.val) ?_).mono ?_
    · intro i j h
      rw [Matrix.sub_apply, shift_vander hc hz k i j (lt_of_not_ge h),
        shift_vander hc hw k i j (lt_of_not_ge h), sub_self]
    · rw [Nat.cast_le]
      let f (j : {j : Fin n // n ≤ k + j.val}) : Fin k := ⟨n - (j.1.val + 1), by omega⟩
      have hf : Function.Injective f := by
        intro i j e
        simp [f] at e
        exact Subtype.ext (Fin.ext (by omega))
      simpa using Fintype.card_le_of_injective f hf
  have hr' := hr.change W W
  rw [Coord.change_sub, W.change_symm_change, ← Coord.comp_change] at hr'
  exact hr'
end
section
variable {I X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
def Move (r h : ℝ) (a b : I → X → ℂ) : Prop :=
  ∃ G : Coord X X ℂ, G.Small h ∧
    ∀ i, LowRank (r * Fintype.card X) (G.change G (diagonal (a i)) - diagonal (b i))
variable {r r' h h' : ℝ} {a b : I → X → ℂ} {a' b' : I → Y → ℂ}
lemma Move.refl (a : I → X → ℂ) : Move 0 0 a a := by
  refine ⟨.refl .., Coord.refl_small, fun _ => ?_⟩
  rw [Coord.refl_change, sub_self, zero_mul]
  exact LowRank.zero
lemma Move.mono (H : Move r h a b) (hr : r ≤ r') (hh : h ≤ h') :
    Move r' h' a b := by
  obtain ⟨G, hg, he⟩ := H
  exact ⟨G, hg.mono hh, fun i => (he i).mono (by gcongr)⟩
lemma Move.prod (H : Move r h a b) (H' : Move r' h' a' b') :
    Move (r + r') (h + h')
      (fun i (p : X × Y) => a i p.1 * a' i p.2)
      (fun i p => b i p.1 * b' i p.2) := by
  obtain ⟨G, hg, he⟩ := H
  obtain ⟨G', hg', he'⟩ := H'
  refine ⟨G.kronecker G', hg.kronecker hg', fun i => ?_⟩
  rw [← diagonal_kronecker_diagonal, ← diagonal_kronecker_diagonal, Coord.kronecker_change]
  refine ((he i).kronecker_sub_kronecker (he' i)).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by ring)
lemma Move.pi {J : Type*} [Fintype J] [DecidableEq J] {u v : J → I → X → ℂ}
    (H : ∀ j, Move r h (u j) (v j)) :
    Move (Nat.card J * r) (Nat.card J * h)
      (fun i (p : J → X) => ∏ j, u j i (p j)) (fun i p => ∏ j, v j i (p j)) := by
  choose G hg he using H
  refine ⟨Coord.piKronecker G, ?_, fun i => ?_⟩
  · simpa [Nat.card_eq_fintype_card] using Coord.piKronecker_small hg
  · beta_reduce
    rw [← show piKVec (fun j => u j i) = fun p => ∏ j, u j i (p j) from rfl,
      ← show piKVec (fun j => v j i) = fun p => ∏ j, v j i (p j) from rfl,
      ← piKronecker_diagonal, ← piKronecker_diagonal, Coord.piKronecker_change]
    simpa [Nat.card_eq_fintype_card] using piKronecker_lowRank_rel (fun j => he j i)
def cost (n : ℕ) (h h' : ℝ) : ℝ :=
  n * (2 * h' + 1) + n * (2 * h + 1) + Real.log n
lemma Move.power [Nonempty X] {z w : X → ℂ} {n U : ℕ}
    (hc : Fintype.card X = n) (hz : Tame h z) (hw : Tame h' w) (k : I → Fin U) :
    Move ((U : ℝ) / n) (cost n h h')
      (fun i s => z s ^ (k i).val) (fun i s => w s ^ (k i).val) := by
  refine ⟨_, ?_, fun i => (rank_deform hc hz.injective hw.injective (k i).val).mono ?_⟩
  · simpa [cost] using (hw.small_coord hc).comp (hz.small_coord hc).symm
  · rw [← hc, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast (k i).isLt.le
end
end OAI.NumberTheory.Transcendence.Grid
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe Grid MatrixApprox Matrix
section
variable (B : Board) {Aux : Type}
private def phases (a : ZMod B.n → ℂ) (i : B.RailA × B.RailB) (s : Slots B Aux) : ℂ :=
  (∏ j, a (s.1 j) ^ (i.1 j).val) * ∏ j, a (s.2.1 j) ^ (i.2 j).val
private def price (h h' : ℝ) : ℝ :=
  (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cost B.n h h'
private theorem phases_move [Fintype Aux] [DecidableEq Aux] (hv : B.Valid)
    {a b : ZMod B.n → ℂ} {h h' : ℝ} (ha : Tame h a) (hb : Tame h' b) :
    Move ((B.s : ℝ) ^ (-3000000 : ℤ)) (price B h h')
      (phases (Aux := Aux) B a) (phases B b) := by
  have m := (Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.1 j)).prod
      ((Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.2 j)).prod
        (Move.refl fun _ (_ : Aux) => 1))
  simp only [mul_one, add_zero, ← add_mul] at m
  exact m.mono (by rw [← mul_div_assoc]; exact hv.U_tiny) le_rfl
private theorem phases_a (a : ZMod B.n → ℂ) (x : B.RailA) :
    phases (Aux := Aux) B a (x, 0) = fun i => ∏ j, a (i.1 j) ^ (x j).val := by
  funext i
  simp [phases]
private theorem phases_b (a : ZMod B.n → ℂ) (y : B.RailB) :
    phases (Aux := Aux) B a (0, y) = fun i => ∏ j, a (i.2.1 j) ^ (y j).val := by
  funext i
  simp [phases]
private theorem rank_room {s : ℝ} (hs : 2 ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    s ^ (-2000000 : ℤ) * c + s ^ (-3000000 : ℤ) * c ≤ s ^ (-1000000 : ℤ) * c := by
  have hs1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  calc
    _ ≤ s ^ (-2000000 : ℤ) + s ^ (-2000000 : ℤ) :=
      add_le_add le_rfl (zpow_le_zpow_right₀ hs1 (by decide))
    _ ≤ s ^ (-1999999 : ℤ) := by
      rw [← mul_two, show (-1999999 : ℤ) = -2000000 + 1 by decide, zpow_add_one₀ hs0.ne']
      exact mul_le_mul_of_nonneg_left hs (zpow_nonneg hs0.le _)
    _ ≤ _ := zpow_le_zpow_right₀ hs1 (by decide)
open Filter
private def T (D : ℝ) : ℝ := D ^ (0.1 : ℝ) + 1
private def fee (h D : ℝ) : ℝ := price B h (h + 1 + T D * (2 * B.m))
private def error (h D : ℝ) : ℝ :=
  2 * fee B h D - D ^ (0.9 : ℝ) + 2 * T D
private theorem absorb (K c : ℝ) :
    ∀ᶠ D : ℝ in atTop, K * T D + c ≤ D ^ (0.9 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.8)).eventually
      (eventually_ge_atTop (K + |K + c|))] with D hD h
  have h1 : 1 ≤ D ^ (0.1 : ℝ) := Real.one_le_rpow hD (by norm_num)
  unfold T
  rw [show (0.9:ℝ) = 0.8 + 0.1 by norm_num, Real.rpow_add (zero_lt_one.trans_le hD)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans h1))
  linarith [(le_abs_self (K+c)).trans (le_mul_of_one_le_right (abs_nonneg _) h1)]
private theorem room (h : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      0 ≤ T D ∧ D ^ (0.0001 : ℝ) ≤ T D ∧ error B h D ≤ 0 ∧
      T D * totalCap B + (error B h D + T D + 2) + 1 ≤ -(D ^ (0.1 : ℝ)) := by
  let K : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * B.n * 4 * B.m
  let c := price B h (h + 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    absorb (totalCap B + 2 * K + 4) (2 * c + 2)] with D hD hb
  have he : fee B h D = K * T D + c := by
    unfold fee K c price cost
    ring
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : 0 ≤ D ^ (0.1 : ℝ) := by positivity
  have ht : 0 ≤ T D := by unfold T; positivity
  refine ⟨ht, (Real.rpow_le_rpow_of_exponent_le hD ?_).trans
    (le_add_of_nonneg_right zero_le_one), ?_⟩
  · norm_num
  · have hn : 0 ≤ T D * totalCap B := by unfold totalCap cap; positivity
    unfold error
    rw [he]
    unfold T at *
    constructor <;> linarith
private theorem retarget_final
    {S W : Type} [Fintype S] [Fintype W] {D h : ℝ}
    (hv : B.Valid) (hsize : logCard W ≤ T D)
    {G : Coord W W ℂ} (hg : G.Small (fee B h D))
    {M : Matrix S S ℂ} {g g' : Coord W S ℂ} {A A' : Matrix W W ℂ}
    (hp : Near ((B.s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-(D ^ (0.9 : ℝ))) (g.change g' M) A)
    (hm : LowRank ((B.s : ℝ) ^ (-3000000 : ℤ) * Fintype.card W) (G.change G A - A')) :
    Near ((B.s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (error B h D)
      ((G.comp g).change (G.comp g') M) A' := by
  rw [Coord.comp_change]
  refine ((hp.change hg hg).trans_lowRank hm).mono ?_ ?_
  · rw [g.card, Nat.card_eq_fintype_card]
    exact rank_room (by exact_mod_cast hv.s_low) (Nat.cast_nonneg _)
  · rw [logCard, Nat.card_eq_fintype_card] at hsize
    unfold error
    linarith only [hsize]
end
open Filter
theorem assemblyStepReadout (hnb : Braid.NoBraid) : NoApprox := by
  filter_upwards [hnb] with s hs
  intro B eq hv a hi ha
  subst s
  obtain ⟨h, htame⟩ := exists_tame hi ha
  obtain ⟨ℓ, hℓ⟩ := hv.m_dvd
  have : NeZero ℓ := ⟨fun h0 => NeZero.ne B.n (by simpa [h0] using hℓ)⟩
  let e : ZMod B.n ≃ Fin B.m × Fin ℓ := Fintype.equivOfCardEq (by
    simpa [ZMod.card] using hℓ)
  filter_upwards [hs, room B h] with D hn ⟨ht, hd, he, hp⟩
  intro S _ _ hsize A C hA hC href
  obtain ⟨Aux, _, _, g₀, g₁, g₂, px, py⟩ := href
  have hc : Nat.card (Slots B Aux) = Nat.card S := by
    simpa [Nat.card_eq_fintype_card] using g₀.card
  have : Nonempty Aux := by
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp ((g₀.card).symm ▸ (Fintype.card_pos (α := S)) :
      0 < Fintype.card (Slots B Aux))
    exact ⟨u.2.2⟩
  refine hn B.n _ (plan_valid B hv (Idle B (Fin ℓ) Aux)) S
    (hc.symm.trans (Nat.card_congr (encode e))) hsize A C hA hC ?_
  obtain ⟨b, hb, hb'⟩ := choose_nodes ha htame ht (fun z => (e z).1)
  obtain ⟨G, hg, hm⟩ := phases_move B (Aux := Aux) hv htame hb
  have hw : logCard (Slots B Aux) ≤ T D := by
    rw [logCard, hc]
    exact hsize.trans hd
  refine reach e hb' ht he (by unfold T; linarith only) (le_trans (by gcongr) hp)
    (G.comp g₀) (G.comp g₁) (G.comp g₂) (fun x => ?_) (fun y => ?_)
  · apply retarget_final B hv hw hg (px x)
    simpa only [phases_a] using hm (x, 0)
  · apply retarget_final B hv hw hg (py y)
    simpa only [phases_b] using hm (0, y)
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end


theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
