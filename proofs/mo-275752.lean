import OMAStatements.S_mo_275752

-- Source: https://mathoverflow.net/questions/275752
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/155f268d7286aa4e9e993b764c62586e53c7dfff/proofs/mo-275752.lean
-- Background: Vandenberghe and Boyd, Semidefinite Programming, §1.

open Matrix Filter
open scoped Topology

open OMA.S_mo_275752

private theorem hypograph {n : ℕ} (C : Covariance n) (hc : C.PosDef) (m : Missing n) (t : ℝ) :
    (maskLMI C m t).PosSemidef ↔ t ≤ maskRisk C m := by
  have hA : (observedBlock C m).PosDef := hc.submatrix Subtype.val_injective
  letI : Invertible (observedBlock C m) := hA.isUnit.invertible
  rw [maskLMI, PosDef.fromBlocks₁₁ _ _ hA]
  have heq : diagonal (fun _ : Unit ↦ missingTotal C m - t) -
      (crossColumn C m)ᴴ * (observedBlock C m)⁻¹ * crossColumn C m =
      diagonal (fun _ : Unit ↦ maskRisk C m - t) := by
    ext i j
    cases i; cases j
    simp [maskRisk]
    ring
  rw [heq, posSemidef_diagonal_iff]
  simp [sub_nonneg]

private theorem identity_mask {n : ℕ} (m : Missing n) :
    maskRisk (1 : Covariance n) m = m.card := by
  have hC : crossColumn (1 : Covariance n) m = 0 := by
    ext i u
    simp [crossColumn, Matrix.one_apply, Finset.sum_ite_eq, i.property]
  have hD : missingTotal (1 : Covariance n) m = m.card := by
    simp [missingTotal, Matrix.one_apply, Finset.sum_ite_eq]
  simp [maskRisk, hC, hD]

private theorem affine_LMI {n : ℕ} (C D : Covariance n) (m : Missing n) (α β t u : ℝ) :
    maskLMI (α • C + β • D) m (α*t+β*u) = α • maskLMI C m t + β • maskLMI D m u := by
  have hTotal : missingTotal (α • C + β • D) m =
      α * missingTotal C m + β * missingTotal D m := by
    simp only [missingTotal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  ext i j
  cases i <;> cases j <;>
    simp [maskLMI, observedBlock, crossColumn, hTotal, Finset.sum_add_distrib, Finset.mul_sum,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;> ring

private theorem regularize {n : ℕ} (law : Missing n → ℝ) (hLaw : ∀ m, 0 ≤ law m)
    (C : Covariance n) (t : Missing n → ℝ) (hC : feasible C t)
    (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
    let D := (1-ε) • C + ε • (1 : Covariance n)
    D.PosDef ∧ isCorrelation D ∧
      (1-ε) * expectation law t + ε * expectation law (fun m ↦ m.card) ≤ risk law D := by
  dsimp only
  let D := (1-ε) • C + ε • (1 : Covariance n)
  have hA : 0 ≤ 1-ε := by linarith
  have hd : D.PosDef := Matrix.PosDef.posSemidef_add (hC.1.smul hA) (Matrix.PosDef.one.smul he)
  have hdiag : isCorrelation D := by
    intro i
    simp [D, Matrix.smul_apply, smul_eq_mul, hC.2.1 i]
  refine ⟨hd,hdiag,?_⟩
  have hh (m : Missing n) : (1-ε)*t m + ε*m.card ≤ maskRisk D m := by
    apply (hypograph D hd m _).mp
    unfold D
    rw [affine_LMI]
    exact ((hC.2.2 m).smul hA).add
      (((hypograph 1 Matrix.PosDef.one m _).mpr (identity_mask m).ge).smul he.le)
  unfold risk expectation
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m hm
  nlinarith only [mul_le_mul_of_nonneg_left (hh m) (hLaw m)]

private theorem upper_equivalence {n : ℕ} (law : Missing n → ℝ) (hw : ∀ m, 0 ≤ law m) (U : ℝ) :
    (∀ C : Covariance n, C.PosDef → isCorrelation C → risk law C ≤ U) ↔
    (∀ (C : Covariance n) (t : Missing n → ℝ), feasible C t → expectation law t ≤ U) := by
  constructor
  · intro h C t hf
    -- Take the limit directly through positive regularization parameters.
    let g (ε : ℝ) := (1-ε) * expectation law t + ε * expectation law (fun m ↦ m.card)
    have hL : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (show Continuous g by unfold g; fun_prop).continuousWithinAt
    rw [← show g 0 = expectation law t by simp [g]]
    apply le_of_tendsto hL
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε he
    obtain ⟨hP,hD,hR⟩ := regularize law hw C t hf ε he.1 he.2
    exact hR.trans (h _ hP hD)
  · intro h C hC hd
    exact h C (maskRisk C) ⟨hC.posSemidef, hd, fun m ↦ (hypograph C hC m _).mpr le_rfl⟩

private theorem empty_mask {n : ℕ} (C : Covariance n) : maskRisk C ∅ = 0 := by
  have hb : crossColumn C ∅ = 0 := by ext i u; simp [crossColumn]
  simp [maskRisk, missingTotal, hb]

private theorem univ_mask {n : ℕ} (C : Covariance n) :
    maskRisk C Finset.univ = ∑ i, ∑ j, C i j := by
  have hb : crossColumn C Finset.univ = 0 := by
    ext i u
    exact (i.property (Finset.mem_univ _)).elim
  simp [maskRisk, missingTotal, hb]

private theorem single_mask (C : Covariance 2) (hC : isCorrelation C) (i j : Fin 2)
    (hij : i ≠ j) : maskRisk C {i} = 1 - (C j i)^2 := by
  have hOne : ∀ k : Observed ({i} : Missing 2), k.val = j := by
    intro k
    have hk : k.val ≠ i := by simpa using k.property
    omega
  let j' : Observed ({i} : Missing 2) := ⟨j, by simpa using hij.symm⟩
  have huni : ∀ k : Observed ({i} : Missing 2), k = j' := fun k ↦ Subtype.ext (hOne k)
  letI : Unique (Observed ({i} : Missing 2)) := ⟨⟨j'⟩, huni⟩
  have hOb : observedBlock C {i} = 1 := by
    ext a b
    rw [huni a, huni b]
    simpa [observedBlock, j'] using hC j
  rw [maskRisk, hOb, inv_one, Matrix.mul_one]
  simp [missingTotal, crossColumn, Matrix.mul_apply, hOne, hC i, pow_two]

private theorem all_masks : (Finset.univ : Finset (Missing 2)) =
    {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by decide

private theorem mask_sum (f : Missing 2 → ℝ) :
    ∑ m, f m = f ∅ + (f {0} + (f {1} + f Finset.univ)) := by
  rw [all_masks]
  have d0 : (∅ : Missing 2) ∉ ({{0}, {1}, Finset.univ} : Finset (Missing 2)) := by decide
  have d1 : ({0} : Missing 2) ∉ ({{1}, Finset.univ} : Finset (Missing 2)) := by decide
  have d2 : ({1} : Missing 2) ∉ ({Finset.univ} : Finset (Missing 2)) := by decide
  rw [Finset.sum_insert d0, Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_singleton]

private theorem singleton_ne_univ (i : Fin 2) : ({i} : Missing 2) ≠ Finset.univ := by
  fin_cases i <;> decide

private theorem law_sums :
    (∑ m, together m = 1) ∧ (∑ m, apart m = 1) ∧
    ∀ i, marginal together i = marginal apart i := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [mask_sum]
    norm_num [together, singleton_ne_univ]
  · rw [mask_sum]
    norm_num [apart]
  · fin_cases i <;> norm_num [marginal, mask_sum, together, apart, singleton_ne_univ]

private theorem symm_entry {C : Covariance 2} (hp : C.PosDef) : C 1 0 = C 0 1 := by
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hp.isHermitian (0 : Fin 2)) (1 : Fin 2)

private theorem two_risks (C : Covariance 2) (hp : C.PosDef) (hd : isCorrelation C) :
    risk together C = 1 + C 0 1 ∧ risk apart C = 1 - (C 0 1)^2 := by
  constructor <;> unfold risk expectation <;> rw [mask_sum] <;>
    norm_num [together, apart, singleton_ne_univ, empty_mask, univ_mask, Fin.sum_univ_two, hd 0, hd 1, symm_entry hp,
      single_mask C hd 0 1 (by decide), single_mask C hd 1 0 (by decide)] <;> ring

private def twoCorrelation (r : ℝ) : Covariance 2 :=
  Matrix.of (fun i j ↦ if i = j then 1 else r)

private theorem twoDiag (r : ℝ) : isCorrelation (twoCorrelation r) := by
  intro i
  simp [twoCorrelation]

private theorem twoPos (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : (twoCorrelation r).PosDef := by
  let v : Fin 2 → ℝ := fun _ => 1
  have h : twoCorrelation r = r • vecMulVec v (star v) + (1-r) • (1 : Covariance 2) := by
    ext i j
    by_cases he : i = j <;>
      simp [twoCorrelation, vecMulVec_apply, v, Matrix.one_apply, he, Matrix.smul_apply, smul_eq_mul] <;> ring
  rw [h]
  exact Matrix.PosDef.posSemidef_add ((posSemidef_vecMulVec_self_star v).smul hr)
    (Matrix.PosDef.one.smul (sub_pos.mpr hr1))

private theorem correlation_entry_lt (C : Covariance 2) (hp : C.PosDef)
    (hd : isCorrelation C) : C 0 1 < 1 := by
  have hx : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have H := congrFun h (0 : Fin 2)
    norm_num at H
  have hq := hp.dotProduct_mulVec_pos hx
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd 0, hd 1, symm_entry hp] at hq
  linarith

private theorem scale_optimum :
    IsLUB {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk together C} 2 ∧
    IsGreatest {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk apart C} 1 := by
  have hr0 : (twoCorrelation 0).PosDef := twoPos 0 le_rfl (by norm_num)
  have hzero : (twoCorrelation 0) 0 1 = 0 := by norm_num [twoCorrelation]
  constructor
  · constructor
    · rintro _ ⟨C,hC,hd,rfl⟩
      rw [(two_risks C hC hd).1]
      linarith [correlation_entry_lt C hC hd]
    · intro U hU
      have hbase : 1 ≤ U := hU ⟨_, hr0, twoDiag 0, by
        rw [(two_risks _ hr0 (twoDiag 0)).1, hzero, add_zero]⟩
      by_contra! hcut
      have hr : (twoCorrelation (U/2)).PosDef := twoPos _ (by linarith) (by linarith)
      have hbound := hU ⟨_, hr, twoDiag (U/2), rfl⟩
      rw [(two_risks _ hr (twoDiag (U/2))).1] at hbound
      norm_num [twoCorrelation] at hbound
      linarith
  · constructor
    · exact ⟨_, hr0, twoDiag 0, by rw [(two_risks _ hr0 (twoDiag 0)).2, hzero]; norm_num⟩
    · rintro _ ⟨C,hC,hd,rfl⟩
      rw [(two_risks C hC hd).2]
      nlinarith [sq_nonneg (C 0 1)]

theorem OMA.solution : type_of% @OMA.S_mo_275752.main := by
  intro n
  exact ⟨hypograph, regularize, upper_equivalence, empty_mask, law_sums.1, law_sums.2.1,
    law_sums.2.2, two_risks, scale_optimum.1, scale_optimum.2⟩
