import OMAStatements.S_mo_288206

namespace Mo288206

open Filter MeasureTheory ProbabilityTheory Matrix OMA.S_mo_288206
open scoped BigOperators Topology RealInnerProductSpace MatrixOrder

lemma projectedLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → EuclideanSpace ℝ (Block n)}
    (hZ : Measurable Z) [IsGaussian (μ.map Z)] :
    μ.map Z = multivariateGaussian (meanVector μ Z) (covMatrix μ Z) := by
  let b := (EuclideanSpace.basisFun (Block n) ℝ).toBasis
  have hb (i : Block n) (x : EuclideanSpace ℝ (Block n)) : ⟪b i, x⟫ = x i := by
    simp [b, PiLp.inner_apply]
  have hc (i j : Block n) :
      covarianceBilin (μ.map Z) (b i) (b j) = covMatrix μ Z i j := by
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    simp only [hb]
    apply covariance_map_fun _ _ hZ.aemeasurable
    all_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  have he : LinearMap.toMatrix₂ b b (covarianceBilin (μ.map Z)).toBilinForm =
      covMatrix μ Z := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    exact hc i j
  have hs : (covMatrix μ Z).PosSemidef := by
    rw [← he]
    exact (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b).mp
      (LinearMap.BilinForm.isPosSemidef_iff.mp isPosSemidef_covarianceBilin)
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    ext i
    change (EuclideanSpace.proj i) (∫ x, x ∂(μ.map Z)) = ∫ ω, Z ω i ∂μ
    rw [← ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
    exact integral_map hZ.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply, hc]
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    simp only [hb, covariance_eval_multivariateGaussian hs]

lemma gaussianLaplace (a : ℝ) (ha : 0 ≤ a) :
    (∫ r : ℝ, Real.exp (-(a * r ^ 2) / 2) ∂gaussianReal 0 1) = (Real.sqrt (1 + a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
    ← Real.exp_add]
  have he (r : ℝ) : -r ^ 2 / 2 + -(a * r ^ 2) / 2 = -((1 + a) / 2) * r ^ 2 := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have hp : Real.pi / ((1 + a) / 2) = (2 * Real.pi) / (1 + a) := by
    rw [div_div_eq_mul_div, mul_comm Real.pi]
  rw [hp, Real.sqrt_div (by positivity)]
  field_simp

lemma centeredPhaseIntegral {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y, productPhase t (∑ i, x i * y i) ∂multivariateGaussian 0 B) =
      (Real.exp (-(t ^ 2 * (x ⬝ᵥ B *ᵥ x)) / 2) : ℂ) := by
  have he (y : EuclideanSpace ℝ (Fin n)) : ⟪y, t • x⟫ = t * ∑ i, x i * y i := by
    rw [real_inner_smul_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h := charFun_multivariateGaussian (μ := 0) hB (t • x)
  rw [charFun_apply] at h
  simp_rw [he] at h
  rw [show (t • x).ofLp = t • x.ofLp from rfl, mulVec_smul, smul_dotProduct,
    dotProduct_smul] at h
  unfold productPhase
  rw [h, Complex.ofReal_exp]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, smul_eq_mul]
  push_cast
  ring_nf

lemma centeredProdIntegral {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef)
    (t : ℝ) :
    (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      productPhase t (∑ i, z.1 i * z.2 i) ∂((multivariateGaussian 0 A).prod
        (multivariateGaussian 0 B))) =
    Complex.ofReal (∫ x, Real.exp (-(t ^ 2 * (x ⬝ᵥ B *ᵥ x)) / 2) ∂multivariateGaussian 0 A) := by
  rw [integral_prod]
  · simp_rw [centeredPhaseIntegral B hB t]
    exact integral_complex_ofReal
  · apply (integrable_const (1 : ℝ)).mono'
    · unfold productPhase
      fun_prop
    · exact ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le

theorem det_one_add_spectral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : (1 + M).det = ∏ i, (1 + hM.eigenvalues i) := by
  let U := Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
  have hd : M = U (diagonal hM.eigenvalues) := hM.spectral_theorem
  have hs : 1 + M = U (diagonal fun i => 1 + hM.eigenvalues i) := by
    rw [← diagonal_add (fun _ : Fin n => (1 : ℝ)) hM.eigenvalues, diagonal_one,
      map_add, map_one, ← hd]
  rw [hs, Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, one_mul, det_diagonal]

theorem eigenbasis_quadratic {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (r : Fin n → ℝ) :
    let u := ∑ i, r i • hM.eigenvectorBasis i
    u ⬝ᵥ M.mulVec u = ∑ i, hM.eigenvalues i * r i ^ 2 := by
  let b := hM.eigenvectorBasis
  let u := ∑ i, r i • b i
  have hev (i : Fin n) : M.toEuclideanLin (b i) = hM.eigenvalues i • b i := by
    exact PiLp.ext fun j => congrFun (hM.mulVec_eigenvectorBasis i) j
  change u ⬝ᵥ M.mulVec u = _
  calc
    _ = ⟪M.toEuclideanLin u, u⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    _ = _ := by
      change ⟪M.toEuclideanLin (∑ i, r i • b i), u⟫ = _
      rw [map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_smul, hev, real_inner_smul_left, u, b.orthonormal.inner_right_fintype]
      ring

theorem spectral_gaussian_integral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    (∫ u : EuclideanSpace ℝ (Fin n), Real.exp (-(u ⬝ᵥ M.mulVec u) / 2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) = (Real.sqrt (1 + M).det)⁻¹ := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hM.1.eigenvectorBasis, integral_map]
  · simp_rw [eigenbasis_quadratic, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
    rw [integral_fintype_prod_eq_prod
      (f := fun i r => Real.exp (-(hM.1.eigenvalues i * r ^ 2) / 2))]
    simp_rw [gaussianLaplace _ (hM.eigenvalues_nonneg _)]
    rw [det_one_add_spectral hM.1,
      Real.sqrt_prod _ (fun i _ => by linarith [hM.eigenvalues_nonneg i]),
      Finset.prod_inv_distrib]
  · exact Measurable.aemeasurable (by fun_prop)
  · simp only [dotProduct, mulVec]
    fun_prop

lemma measurableSignedCopy : Measurable signedCopy := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
    measurable_fst measurable_fst.neg

lemma signedCopyLaw : standardPair.map signedCopy = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply measurableSignedCopy hs, standardPair,
    Measure.prod_apply_symm (measurableSignedCopy hs)]
  have h (y : ℝ) :
      gaussianReal 0 1 ((fun x => (x, y)) ⁻¹' (signedCopy ⁻¹' s)) = gaussianReal 0 1 s := by
    by_cases hy : 0 ≤ y
    · simp [Set.preimage, signedCopy, hy]
    · change gaussianReal 0 1 {x | (if 0 ≤ y then x else -x) ∈ s} = _
      simp only [if_neg hy]
      change gaussianReal 0 1 ((fun x : ℝ => -x) ⁻¹' s) = _
      rw [← Measure.map_apply measurable_neg hs, gaussianReal_map_neg, neg_zero]
  simp [h]

lemma signedHalfIntegral :
    (∫ y : ℝ, (if 0 ≤ y then (1 : ℝ) else -1) ∂gaussianReal 0 1) = 0 := by
  let f := fun y : ℝ => if 0 ≤ y then (1 : ℝ) else -1
  have hf : Measurable f := Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const
  have hs : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have hi : (∫ y, f (-y) ∂gaussianReal 0 1) = ∫ y, f y ∂gaussianReal 0 1 := by
    rw [← integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable, hs]
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have ha : (fun y => f (-y)) =ᵐ[gaussianReal 0 1] fun y => -f y := by
    filter_upwards [(gaussianReal 0 1).ae_ne 0] with y hy
    rcases lt_or_gt_of_ne hy with h | h <;> simp [f, h.le, h.not_ge]
  rw [integral_congr_ae ha, integral_neg] at hi
  change (∫ y, f y ∂gaussianReal 0 1) = 0
  linarith

lemma standardSecondMoment : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

lemma standardFourthMoment : (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  let f := fun x : ℝ => Real.exp (x ^ 2 / 2)
  have hf (x : ℝ) : HasDerivAt f (x * f x) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).exp using 1 <;> simp [f]
    ring
  have h1 : deriv f = fun x => x * f x := funext fun x => (hf x).deriv
  have h2 : deriv (fun x => x * f x) = fun x => (1 + x ^ 2) * f x := by
    funext x
    calc
      _ = 1 * f x + id x * (x * f x) := ((hasDerivAt_id x).mul (hf x)).deriv
      _ = _ := by simp only [id_eq]; ring
  have h3 : deriv (fun x => (1 + x ^ 2) * f x) = fun x => (3 * x + x ^ 3) * f x := by
    funext x
    calc
      _ = 2 * id x ^ (2 - 1) * 1 * f x + (1 + id x ^ 2) * (x * f x) :=
        ((((hasDerivAt_id x).pow 2).const_add 1).mul (hf x)).deriv
      _ = _ := by simp only [id_eq]; ring
  have h4 : deriv (fun x => (3 * x + x ^ 3) * f x) 0 = 3 := by
    calc
      _ = (3 * 1 + 3 * (0 : ℝ) ^ (3 - 1) * 1) * f 0 +
          (3 * 0 + 0 ^ 3) * (0 * f 0) :=
        ((((hasDerivAt_id (0 : ℝ)).const_mul 3).add
          ((hasDerivAt_id (0 : ℝ)).pow 3)).mul (hf 0)).deriv
      _ = _ := by norm_num [f]
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  change _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  change iteratedDeriv 4 f 0 = 3
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3, h4]

end Mo288206

open Filter MeasureTheory ProbabilityTheory Matrix OMA.S_mo_288206
open scoped BigOperators Topology RealInnerProductSpace MatrixOrder
open Mo288206 in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_288206.main := by
  refine ⟨?_,?_,?_⟩
  · intro Ω _ μ _ X Y hm hs hg
    intro G
    have hj (n : ℕ) : Measurable (jointCoordinates X Y n) := by
      apply (MeasurableEquiv.toLp 2 (Block n → ℝ)).measurable.comp
      refine measurable_pi_lambda _ fun i => ?_
      cases i with
      | inl i => exact (hm i.val).1
      | inr i => exact (hm i.val).2
    have hl (n : ℕ) : μ.map (jointCoordinates X Y n) = G n := by
      have := hg n
      exact projectedLaw (hj n)
    have hp (n : ℕ) : Continuous (pairedSum (n := n)) := by
      unfold pairedSum
      fun_prop
    constructor
    · intro n
      rw [← hl, Measure.map_map (hp n).measurable (hj n)]
      rfl
    · intro t
      have hphase : Continuous (productPhase t) := by
        unfold productPhase
        fun_prop
      have he (n : ℕ) :
          (∫ z, productPhase t (pairedSum z) ∂(G n)) =
          ∫ ω, productPhase t (pairedSum (jointCoordinates X Y n ω)) ∂μ := by
        rw [← hl]
        apply integral_map (hj n).aemeasurable ((hphase.comp (hp n)).aestronglyMeasurable)
      simp_rw [he]
      apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      · intro n
        exact ((hphase.comp (hp n)).measurable.comp (hj n)).aestronglyMeasurable
      · exact integrable_const 1
      · intro n
        exact Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le
      · filter_upwards [hs] with ω hω
        have hxy : Summable (fun i => X i ω * Y i ω) := by
          apply Summable.of_norm_bounded (hω.1.add hω.2)
          intro i
          change |X i ω * Y i ω| ≤ X i ω ^ 2 + Y i ω ^ 2
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (X i ω + Y i ω), sq_nonneg (X i ω - Y i ω),
            sq_nonneg (X i ω), sq_nonneg (Y i ω)]
        apply hphase.continuousAt.tendsto.comp
        change Tendsto (fun n => ∑ i : Fin n, X i.val ω * Y i.val ω) _ _
        simpa only [Fin.sum_univ_eq_sum_range (fun i => X i ω * Y i ω)] using
          hxy.hasSum.tendsto_sum_nat
  · intro n A B hA hB t
    let C := CFC.sqrt A
    have hC : Cᴴ = C := (CFC.sqrt_nonneg A).posSemidef.isHermitian
    have hT : Cᵀ = C := by simpa only [conjTranspose_eq_transpose_of_trivial] using hC
    have hCA : C * C = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
    let M := t ^ 2 • (C * B * C)
    have hM : M.PosSemidef := by
      simpa only [M, hC] using (hB.conjTranspose_mul_mul_same C).smul (sq_nonneg t)
    have hd : (1 + M).det = (1 + t ^ 2 • (A * B)).det := by
      dsimp only [M]
      rw [← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc, hCA]
    rw [centeredProdIntegral A B hB t]
    unfold centeredIndependentCF
    rw [← Complex.ofReal_inv, ← hd, ← spectral_gaussian_integral hM]
    apply congrArg Complex.ofReal
    rw [multivariateGaussian, integral_map (by fun_prop)]
    · apply integral_congr_ae
      filter_upwards with u
      simp only [zero_add, ofLp_toEuclideanCLM]
      change Real.exp (-(t ^ 2 * ((C *ᵥ u.ofLp) ⬝ᵥ B *ᵥ (C *ᵥ u.ofLp))) / 2) = _
      rw [show u.ofLp ⬝ᵥ M *ᵥ u.ofLp =
        t ^ 2 * ((C *ᵥ u.ofLp) ⬝ᵥ B *ᵥ (C *ᵥ u.ofLp)) by
          simp only [M, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec]
          nth_rw 1 [← hT]
          rw [dotProduct_transpose_mulVec, dotProduct_comm]]
    · change AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-(t ^ 2 * (x ⬝ᵥ B *ᵥ x)) / 2)) _
      simp_rw [← inner_toEuclideanCLM]
      fun_prop
  · refine ⟨signedCopyLaw, ?_, ?_, ?_, ?_⟩
    · have hmean : (∫ w, signedCopy w ∂standardPair) = 0 := by
        have h := integral_map (μ := standardPair) measurableSignedCopy.aemeasurable
          (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
        rw [signedCopyLaw, integral_id_gaussianReal] at h
        exact h.symm
      have hfst : (∫ w, w.1 ∂standardPair) = (0 : ℝ) := by
        simpa [standardPair] using
          (integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x => x))
      rw [covariance, hmean, hfst]
      simp only [sub_zero]
      have he (w : ℝ × ℝ) : w.1 * signedCopy w =
          w.1 ^ 2 * (if 0 ≤ w.2 then 1 else -1) := by
        unfold signedCopy
        split <;> ring
      simp only [he, standardPair]
      rw [integral_prod_mul (fun x : ℝ => x ^ 2) (fun y : ℝ => if 0 ≤ y then 1 else -1),
        signedHalfIntegral, mul_zero]
    · exact covariance_fst_snd_prod (X := id) (Y := id)
        (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
    · have he (w : ℝ × ℝ) : (w.1 * signedCopy w) ^ 2 = w.1 ^ 4 := by
        unfold signedCopy
        split <;> ring
      simp only [he, standardPair]
      rw [integral_fun_fst (fun x : ℝ => x ^ 4), standardFourthMoment]
      simp
    · simp only [mul_pow, standardPair]
      rw [integral_prod_mul (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2), standardSecondMoment, mul_one]
