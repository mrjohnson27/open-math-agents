import OMAReductions.R_arxiv_1807_04860_R1

/-! Amplification of a fixed chance of success by comparison on separated thirds. -/

namespace OMA.R_arxiv_1807_04860_R1_H3_R1

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1807_04860
open scoped ENNReal

/-- A single level with failure probability bounded away from one. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (g : Bool × ℕ → Ω → ℝ), iIndepFun g (volume : Measure Ω) →
    (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) →
  let fieldAt := fun (T : ℝ) (ω : Ω) (h : ℝ) =>
    ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      (g (false,p) ω * Real.cos (h * Real.log p) +
        g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let miss := fun (T K : ℝ) =>
    {ω | sSup (fieldAt T ω '' Set.Icc (0 : ℝ) 1) - m T < -K}
  ∃ q K L : ℝ, 0 < q ∧ q < 1 ∧ ∀ T ≥ L, volume.real (miss T K) ≤ q

/-- Compare simultaneous failure on the outer thirds with two independent
copies on the full interval. The level shift may depend on the error. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (g : Bool × ℕ → Ω → ℝ), iIndepFun g (volume : Measure Ω) →
    (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) →
  let fieldAt := fun (T : ℝ) (ω : Ω) (h : ℝ) =>
    ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      (g (false,p) ω * Real.cos (h * Real.log p) +
        g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let miss := fun (T K : ℝ) =>
    {ω | sSup (fieldAt T ω '' Set.Icc (0 : ℝ) 1) - m T < -K}
  ∀ δ : ℝ, 0 < δ → ∃ D L : ℝ, ∀ T ≥ L, ∀ K : ℝ,
    volume.real {ω | ∀ h ∈ Set.Icc (0 : ℝ) (1/3) ∪ Set.Icc (2/3 : ℝ) 1,
      fieldAt T ω h - m T < -(K + D)} ≤ (volume.real (miss T K)) ^ 2 + δ

theorem main : H1 → H2 → OMA.R_arxiv_1807_04860_R1.H3 := by
  intro seed compare Ω _ _ g hi hl
  dsimp only
  intro ε hε
  let fieldAt := fun (T : ℝ) (ω : Ω) (h : ℝ) =>
    ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      (g (false,p) ω * Real.cos (h * Real.log p) +
        g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let miss := fun (T K : ℝ) =>
    {ω | sSup (fieldAt T ω '' Set.Icc (0 : ℝ) 1) - m T < -K}
  obtain ⟨q, K, L, hq, hq1, start⟩ := seed Ω g hi hl
  let r := (1 + q) / 2
  have qr : q < r := by unfold r; linarith
  have r1 : r < 1 := by unfold r; linarith
  have r0 := hq.trans qr
  have improve (n : ℕ) : ∃ A B : ℝ, ∀ T ≥ B, volume.real (miss T A) ≤ q * r ^ n := by
    induction n with
    | zero => exact ⟨K, L, by simpa only [pow_zero, mul_one] using start⟩
    | succ n ih =>
      obtain ⟨A, B, prev⟩ := ih
      let b := q * r ^ n
      have bp : 0 < b := by unfold b; positivity
      have bq : b ≤ q := mul_le_of_le_one_right hq.le (pow_le_one₀ r0.le r1.le)
      have gap := mul_pos bp (sub_pos.mpr (bq.trans_lt qr))
      obtain ⟨D, C, hc⟩ := compare Ω g hi hl _ gap
      refine ⟨A + D, max B C, ?_⟩
      intro T ht
      have hp : volume.real (miss T A) ≤ b := prev T ((le_max_left _ _).trans ht)
      have sq := pow_le_pow_left₀ (measureReal_nonneg : 0 ≤ volume.real (miss T A)) hp 2
      have hbound := hc T ((le_max_right _ _).trans ht) A
      refine (measureReal_mono ?_).trans (hbound.trans ?_)
      · intro ω hw h hh
        have mem : h ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hh with ⟨u,v⟩ | ⟨u,v⟩ <;> constructor <;> linarith
        have cont : Continuous (fieldAt T ω) := by unfold fieldAt; fun_prop
        have le := le_csSup (isCompact_Icc.image cont).bddAbove (Set.mem_image_of_mem _ mem)
        exact lt_of_le_of_lt (sub_le_sub_right le _) hw
      · rw [pow_succ r n, ← mul_assoc q]
        change volume.real (miss T A) ^ 2 + b * (r - b) ≤ b * r
        nlinarith only [sq]
  by_cases top : ε = ⊤
  · exact ⟨K, L, fun _ _ => top ▸ le_top⟩
  have ep := ENNReal.toReal_pos hε.ne' top
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ep r1
  obtain ⟨A, B, hb⟩ := improve n
  refine ⟨A, B, ?_⟩
  intro T ht
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) top).mp
  exact (hb T ht).trans ((mul_le_of_le_one_left (pow_nonneg r0.le n) hq1.le).trans hn.le)

end OMA.R_arxiv_1807_04860_R1_H3_R1
