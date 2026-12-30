import OMAStatements.S_mo_504128_c2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace OMA.R_mo_504128_c2_R1

open Finset Filter OMA.S_mo_504128_c2
open scoped ArithmeticFunction Topology

/-- A twisted Chebyshev estimate only above a power of the logarithm.
For fixed m, expansion in Dirichlet characters and GRH give the stronger
bound O_m(√t log²(2qt)) once q > m is odd and squarefree. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ R : Finset ℕ, R.Nonempty →
    (∀ r ∈ R, r < m ∧ Nat.Coprime r m) →
    ∀ᶠ q in (atTop ⊓ principal {q : ℕ | Odd q ∧ Squarefree q}),
    ∀ x : ℕ, q ≤ x^3 → ∀ t : ℕ, t ≤ x →
      (1 + Real.log x)^8 ≤ (t : ℝ) + 1 →
      |∑ n ∈ greenIntegers m R t, (jacobiSym (n : ℤ) q : ℝ) * Λ n| *
        (1 + Real.log x) ≤ (t : ℝ)

/-- This much thinner lower bound than the asymptotic for the green set
already follows by counting products of five primes in a single allowed class. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ R : Finset ℕ, R.Nonempty →
    (∀ r ∈ R, r < m ∧ Nat.Coprime r m) →
    ∀ᶠ x : ℕ in atTop, (x : ℝ) * (1 + Real.log ((1 + Real.log x)^8))^3 ≤
      ((greenIntegers m R x).card : ℝ) * Real.log x

/-- Finite transfer estimate. Only the long inner sums need cancellation. -/
def H3 : Prop :=
  ∀ (x : ℕ) (y : ℝ) (A : Finset ℕ) (a P : ℕ → ℝ),
    1 ≤ x → 1 + Real.log x ≤ y → A ⊆ Icc 1 x → (∀ n ∈ A, |a n| ≤ 1) →
    (∑ n ∈ A, a n * Real.log n) = (∑ k ∈ A, a k * P (x / k)) →
    (∀ t : ℕ, t ≤ x → |P t| ≤ (t : ℝ) * Real.log t) →
    (∀ t : ℕ, t ≤ x → y ≤ (t : ℝ) + 1 → |P t| * (1 + Real.log x) ≤ t) →
    |∑ n ∈ A, a n| * Real.log x ≤ 4 * x * (1 + Real.log y)^2

/-- Exact logarithmic convolution, with no coprimality assumption on n and q. -/
def H4 : Prop :=
  ∀ (m : ℕ) (R : Finset ℕ) (q x : ℕ),
    (∑ n ∈ greenIntegers m R x, (jacobiSym (n : ℤ) q : ℝ) * Real.log n) =
    ∑ k ∈ greenIntegers m R x, (jacobiSym (k : ℤ) q : ℝ) *
      ∑ d ∈ greenIntegers m R (x / k), (jacobiSym (d : ℤ) q : ℝ) * Λ d

theorem jacobi_abs (q n : ℕ) : |(jacobiSym (n : ℤ) q : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy (n : ℤ) q with h|h|h <;> simp [h]

private theorem chebyshev_trivial (m : ℕ) (R : Finset ℕ) (q t : ℕ) :
    |∑ n ∈ greenIntegers m R t, (jacobiSym (n : ℤ) q : ℝ) * Λ n| ≤
      (t : ℝ) * Real.log t := by
  have ht : 0 ≤ Real.log t := Real.log_natCast_nonneg _
  have hc := card_le_card (show greenIntegers m R t ⊆ Icc 1 t from filter_subset _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ greenIntegers m R t, Real.log t := by
      apply sum_le_sum
      intro n hn
      have h := mem_Icc.mp (mem_filter.mp hn).1
      have hp : 0 < n := h.1
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (jacobi_abs q n)).trans
        (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
          (Nat.cast_le.mpr h.2)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ht

private theorem cutoff {F : Filter ℕ} (hf : F ≤ atTop) (N : ℕ → ℕ)
    (h : Tendsto (fun q => (N q : ℝ) / Real.sqrt q) F (𝓝 1)) :
    Tendsto N F atTop ∧ ∀ᶠ q in F, q ≤ (N q)^3 := by
  have hu : Tendsto (fun q : ℕ => Real.sqrt q) F atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).mono_left hf
  have hle : ∀ᶠ q : ℕ in F, Real.sqrt q * (1/2) ≤ (N q : ℝ) := by
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)),
      hu.eventually (eventually_gt_atTop 0)] with q hq hp
    rw [mul_comm]
    exact ((lt_div_iff₀ hp).mp hq).le
  have hreal : Tendsto (fun q => (N q : ℝ)) F atTop :=
    tendsto_atTop_mono' F hle (hu.atTop_mul_const (by norm_num))
  have hn : Tendsto N F atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hreal.eventually (eventually_ge_atTop (b : ℝ))] with q hq
    exact Nat.cast_le.mp hq
  refine ⟨hn, ?_⟩
  filter_upwards [hle, hreal.eventually (eventually_ge_atTop 4)] with q hq hp
  have hs : Real.sqrt q ≤ (2:ℝ) * N q := by linarith
  have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (by positivity)] at hs2
  have hr : (q : ℝ) ≤ (N q : ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (N q : ℝ))]
  exact_mod_cast hr

private theorem transfer_ratio {a b x L z : ℝ} (hx : 0 < x) (hl : 0 < L) (hz : 0 < z)
    (ha : |a| * L ≤ 4 * x * z^2) (hb : x * z^3 ≤ b * L) :
    |a / b| ≤ 4 / z := by
  have bp : 0 < b := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hb) hl.le
  rw [abs_div, abs_of_pos bp, div_le_div_iff₀ bp hz]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ = |a| * L * z := by ring
    _ ≤ 4 * x * z^2 * z := mul_le_mul_of_nonneg_right ha hz.le
    _ = 4 * (x * z^3) := by ring
    _ ≤ 4 * (b * L) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_504128_c2.main := by
  intro hp hg hb hi m hm R hr hcop F N hN
  obtain ⟨hn,hq⟩ := cutoff (F := F) inf_le_left N hN
  let y : ℕ → ℝ := fun x => (1 + Real.log x)^8
  have hx : Tendsto (fun q => Real.log (N q)) F atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hy : ∀ x : ℕ, 1 + Real.log x ≤ y x := by
    intro x
    exact le_self_pow₀ (by linarith [Real.log_natCast_nonneg x]) (by decide : 8 ≠ 0)
  have hy' : Tendsto (fun q => y (N q)) F atTop := by
    apply tendsto_atTop_mono _ hx
    intro q
    linarith [hy (N q)]
  have hz : Tendsto (fun q => 1 + Real.log (y (N q))) F atTop :=
    tendsto_atTop_mono (fun q => le_add_of_nonneg_left (by norm_num))
      (Real.tendsto_log_atTop.comp hy')
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun q => abs_nonneg _) ?_
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hz)
  filter_upwards [hp m hm R hr hcop, hn.eventually (hg m hm R hr hcop),
    hn.eventually (eventually_gt_atTop 1), hq] with q hpq hgq hxq hqx
  have hl : 0 < Real.log (N q) := Real.log_pos (by exact_mod_cast hxq)
  have hzq : 0 < 1 + Real.log (y (N q)) := by
    have h := Real.log_nonneg (show 1 ≤ y (N q) by linarith [hy (N q)])
    linarith
  have hj := hb (N q) (y (N q)) (greenIntegers m R (N q))
    (fun n => (jacobiSym (n : ℤ) q : ℝ))
    (fun t => ∑ n ∈ greenIntegers m R t, (jacobiSym (n : ℤ) q : ℝ) * Λ n)
    hxq.le (hy _) (filter_subset _ _) (fun n _ => jacobi_abs q n) (hi m R q (N q))
    (fun t _ => chebyshev_trivial m R q t) (hpq (N q) hqx)
  exact transfer_ratio (by exact_mod_cast (show 0 < N q by omega)) hl hzq hj hgq

end OMA.R_mo_504128_c2_R1
