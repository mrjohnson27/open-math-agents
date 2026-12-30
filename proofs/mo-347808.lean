import OMAStatements.S_mo_347808

open MeasureTheory OMA.S_mo_347808
open scoped ENNReal

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem OMA.intC347808 {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (F : α → ℝ) (hF : Continuous F) :
    Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- The integral for an even mixture of two probability measures. -/
theorem OMA.mix347808 {α : Type*} [MeasurableSpace α] (a b : Measure α) (F : α → ℝ)
    (ha : Integrable F a) (hb : Integrable F b) :
    ∫ x, F x ∂((2⁻¹ : ℝ≥0∞) • a + (2⁻¹ : ℝ≥0∞) • b) = ((∫ x, F x ∂a) + ∫ x, F x ∂b) / 2 := by
  rw [integral_add_measure (ha.smul_measure (by simp)) (hb.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure]
  simp
  ring

/-- The uniform law on the segment `{0} × [0, 1]`. -/
noncomputable def OMA.lam347808 : Measure (unitInterval × unitInterval) :=
  Measure.map (fun t : ℝ => ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t))
    (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def OMA.mu347808 : Measure (unitInterval × unitInterval) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : unitInterval), (1 : unitInterval))
    + (2⁻¹ : ℝ≥0∞) • OMA.lam347808

noncomputable def OMA.nu347808 : Measure (unitInterval × unitInterval) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((0 : unitInterval), (0 : unitInterval))
    + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : unitInterval), (0 : unitInterval))

theorem OMA.phiMeas347808 :
    Measurable (fun t : ℝ => ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
  (continuous_const.prodMk continuous_projIcc).measurable

theorem OMA.lamProb347808 : IsProbabilityMeasure OMA.lam347808 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map OMA.phiMeas347808.aemeasurable

theorem OMA.muProb347808 : IsProbabilityMeasure OMA.mu347808 := by
  have := OMA.lamProb347808
  refine ⟨?_⟩
  simp [OMA.mu347808, ENNReal.inv_two_add_inv_two]

theorem OMA.nuProb347808 : IsProbabilityMeasure OMA.nu347808 := by
  refine ⟨?_⟩
  simp [OMA.nu347808, ENNReal.inv_two_add_inv_two]

theorem OMA.intLam347808 (F : unitInterval × unitInterval → ℝ) (hF : Continuous F) :
    ∫ p, F p ∂OMA.lam347808
      = ∫ t in Set.Icc (0 : ℝ) 1, F ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t) :=
  integral_map OMA.phiMeas347808.aemeasurable hF.aestronglyMeasurable

theorem OMA.intMu347808 (F : unitInterval × unitInterval → ℝ) (hF : Continuous F) :
    ∫ p, F p ∂OMA.mu347808 = (F (1, 1)
      + ∫ t in Set.Icc (0 : ℝ) 1, F ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t)) / 2 := by
  have := OMA.lamProb347808
  rw [OMA.mu347808, OMA.mix347808 _ _ F (OMA.intC347808 _ F hF) (OMA.intC347808 _ F hF),
    integral_dirac, OMA.intLam347808 F hF]

theorem OMA.intNu347808 (F : unitInterval × unitInterval → ℝ) (hF : Continuous F) :
    ∫ p, F p ∂OMA.nu347808 = (F (0, 0) + F (1, 0)) / 2 := by
  rw [OMA.nu347808, OMA.mix347808 _ _ F (OMA.intC347808 _ F hF) (OMA.intC347808 _ F hF),
    integral_dirac, integral_dirac]

/-- The value of a triple for the two measures above. -/
theorem OMA.pay347808 (f g h : C(unitInterval × unitInterval, ℝ)) :
    payoff OMA.mu347808 OMA.nu347808 f g h
      = (f (1, 1) + ∫ t in Set.Icc (0 : ℝ) 1, f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)) / 2
        + (g (0, 0) + g (1, 0)) / 2
        + ((h (1, 0) + h (1, 1)) / 2 + ∫ t in Set.Icc (0 : ℝ) 1,
            (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
              + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2) / 2 := by
  have := OMA.muProb347808
  have := OMA.nuProb347808
  have hprod : ∫ z : (unitInterval × unitInterval) × (unitInterval × unitInterval),
      h (z.1.2, z.2.1) ∂(OMA.mu347808.prod OMA.nu347808)
      = ∫ p, (h (p.2, 0) + h (p.2, 1)) / 2 ∂OMA.mu347808 := by
    rw [integral_prod _ (OMA.intC347808 _ _ (by fun_prop))]
    exact integral_congr_ae (ae_of_all _ fun p =>
      OMA.intNu347808 (fun q => h (p.2, q.1)) (by fun_prop))
  unfold payoff
  rw [hprod, OMA.intMu347808 f f.continuous, OMA.intNu347808 g g.continuous,
    OMA.intMu347808 (fun p => (h (p.2, 0) + h (p.2, 1)) / 2) (by fun_prop)]

/-- The cost `|x_1 - x_3|`. -/
def OMA.cc347808 : C((unitInterval × unitInterval) × (unitInterval × unitInterval), ℝ) :=
  ⟨fun z => |(z.1.1 : ℝ) - (z.2.1 : ℝ)|, by fun_prop⟩

def OMA.ff347808 (m : ℕ) : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p => -|(p.1 : ℝ) - (p.2 : ℝ) ^ m|, by fun_prop⟩

def OMA.hh347808 (m : ℕ) : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p => |(p.1 : ℝ) ^ m - (p.2 : ℝ)|, by fun_prop⟩

theorem OMA.feas347808 (m : ℕ) :
    feasible OMA.cc347808 (OMA.ff347808 m) 0 (OMA.hh347808 m) := by
  intro p q
  show -|(p.1 : ℝ) - (p.2 : ℝ) ^ m| + 0 + |(p.2 : ℝ) ^ m - (q.1 : ℝ)| ≤ |(p.1 : ℝ) - (q.1 : ℝ)|
  have h1 := abs_sub_le ((p.2 : ℝ) ^ m) (p.1 : ℝ) (q.1 : ℝ)
  have h2 := abs_sub_comm (p.1 : ℝ) ((p.2 : ℝ) ^ m)
  linarith

-- Average the atom and the horizontal segment before integrating. A continuous
-- maximizer would saturate the pointwise bound even at the shared endpoint.
open OMA
set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_mo_347808.main := by
  intro hall
  have := muProb347808
  have := nuProb347808
  obtain ⟨f, g, h, hc, hm⟩ :=
    hall unitInterval isCompact_Icc cc347808 mu347808 nu347808
  let u := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hu : Continuous u := continuous_projIcc
  let R (f g h : C(unitInterval × unitInterval, ℝ)) (t : ℝ) :=
    (f (1,1) + g (0,0) + g (1,0) + (h (1,0)+h (1,1))/2 +
       f (0,u t) + (h (u t,0)+h (u t,1))/2)/2
  have pay (f g h : C(unitInterval × unitInterval, ℝ)) :
      payoff mu347808 nu347808 f g h = ∫ t in (0:ℝ)..1, R f g h t := by
    rw [pay347808, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have a : Continuous (fun t => f (0,u t)) := by fun_prop
    have b : Continuous (fun t => (h (u t,0)+h (u t,1))/2) := by fun_prop
    have ia := a.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := volume)
    have ib := b.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := volume)
    unfold R
    conv_rhs => rw [integral_div]
    have ic : IntegrableOn (fun t => f (1,1) + g (0,0) + g (1,0) +
        (h (1,0)+h (1,1))/2 + f (0,u t)) (Set.Icc 0 1) volume :=
      (integrable_const _).add ia
    rw [integral_add ic ib,
      integral_add (integrable_const _) ia, setIntegral_const]
    simp [u]
    ring
  have h0 (t : unitInterval) := hc (0,t) (0,0)
  have h1 (t : unitInterval) := hc (0,t) (1,0)
  have h2 := hc (1,1) (0,0)
  have h3 := hc (1,1) (1,0)
  simp [cc347808] at h2 h3
  have ht : (∫ t in (0:ℝ)..1, R f g h t) < ∫ _ in (0:ℝ)..1, (1/2:ℝ) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (by unfold R; fun_prop) continuousOn_const
    · intro t _
      unfold R
      have a := h0 (u t)
      have b := h1 (u t)
      simp [cc347808] at a b
      linarith
    · refine ⟨1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
      have e : u 1 = 1 := Set.projIcc_right _
      simp only [R,e]
      have a := h0 1
      simp [cc347808] at a
      linarith
  simp at ht
  obtain ⟨m, hsmall⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
  have hmax := hm _ _ _ (feas347808 m)
  rw [pay,pay] at hmax
  have eq : (∫ t in (0:ℝ)..1, R (ff347808 m) 0 (hh347808 m) t) =
      ∫ t in (0:ℝ)..1, (1 - t^m)/2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hu' : u t = ⟨t,ht⟩ := Set.projIcc_of_mem zero_le_one ht
    have hh : |t^m-1| = 1-t^m := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2))]
    simp [R,hu',ff347808,hh347808,abs_of_nonneg (pow_nonneg ht.1 m),hh]
    ring
  rw [eq,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (intervalIntegrable_const)
      ((continuous_pow m).intervalIntegrable _ _),integral_pow] at hmax
  simp at hmax hsmall
  linarith
