import OMAReductions.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1
import Mathlib


/-!
# A lower bound for the digamma function from the convexity of log gamma

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Log-convexity gives the one-unit secant bound. Move it back from x+n
by the functional equation, using the one-term logarithm series to
recover the half-unit shift.
-/

open Set Filter Topology

namespace GammaCut

lemma safe {x : ℝ} (hx : 0 < x) (m : ℕ) : (x:ℂ) ≠ -m := by
  intro e
  have h := congrArg Complex.re e
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma digamma_real {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (Complex.digamma (x:ℂ)).re x := by
  have h : HasDerivAt Real.Gamma (deriv Complex.Gamma (x:ℂ)).re x := by
    simpa only [Complex.Gamma_ofReal,Complex.ofReal_re] using
      ((Complex.differentiableAt_Gamma x (safe hx)).hasDerivAt.real_of_complex)
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal,Complex.div_ofReal_re]
  exact h.log (Real.Gamma_pos_of_pos hx).ne'

lemma secant {x : ℝ} (hx : 1 < x) :
    Real.log (x-1) ≤ (Complex.digamma (x:ℂ)).re := by
  have ha : 0 < x-1 := by linarith
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt
    (mem_Ioi.mpr ha) (mem_Ioi.mpr (show 0 < x by linarith))
    (by linarith) (digamma_real (by linarith))
  rw [slope_def_field, Function.comp_apply, Function.comp_apply,
    show x-(x-1) = 1 by ring, div_one] at h
  have hg : Real.Gamma x = (x-1)*Real.Gamma (x-1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one ha.ne'
  rw [hg, Real.log_mul ha.ne' (Real.Gamma_pos_of_pos ha).ne', add_sub_cancel_right] at h
  exact h

lemma midpoint {x : ℝ} (hx : 1/2 < x) :
    x⁻¹ ≤ Real.log (x+1-1/2) - Real.log (x-1/2) := by
  have h0 : 0 < x := by linarith
  have h1 : 1/(2*x) < 1 := by rw [div_lt_iff₀ (by positivity)];linarith
  have h := Real.sum_range_le_log_div (by positivity) h1 1
  rw [show (1 + 1/(2*x))/(1 - 1/(2*x)) = (x+1-1/2)/(x-1/2) by
    have h2 : 0 < x-1/2 := by linarith
    have h3 : 0 < 1-1/(2*x) := by linarith
    field_simp
    ring, Real.log_div (by linarith) (by linarith)] at h
  norm_num at h
  have e : x⁻¹ = 2 * (2*x)⁻¹ := by field_simp
  linarith

lemma step {x : ℝ} (hx : 1/2 < x) :
    (Complex.digamma ((x+1:ℝ):ℂ)).re - Real.log (x+1-1/2) ≤
      (Complex.digamma (x:ℂ)).re - Real.log (x-1/2) := by
  rw [Complex.ofReal_add, Complex.ofReal_one,
    Complex.digamma_apply_add_one _ (safe (by linarith : 0 < x)),
    Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re]
  linarith [midpoint hx]

theorem digamma_lower {x : ℝ} (hx : 1/2 < x) :
    Real.log (x-1/2) ≤ (Complex.digamma (x:ℂ)).re := by
  let D (y : ℝ) := (Complex.digamma (y:ℂ)).re - Real.log (y-1/2)
  have dec (n : ℕ) : D (x+n) ≤ D x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1/2 < x+n)).trans ih
  by_contra! h
  have hD : 0 < -D x := by unfold D; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/2)/(-D x)+1)
  have hpos : 0 < (1/2)/(-D x) := by positivity
  let y : ℝ := x+n
  have hy : 1 < y := by unfold y; linarith
  have ht : (1/2)/(-D x) < y-1 := by unfold y;linarith
  have hu : (y-1/2)/(y-1) - 1 < -D x := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hD] at ht
    linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (y-1/2)/(y-1) from
    div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at hlog
  have ha : D y ≤ D x := dec n
  have hb : Real.log (y-1) - Real.log (y-1/2) ≤ D y :=
    sub_le_sub_right (secant hy) _
  linarith

end GammaCut


/-!
# The Euler product contribution on the real axis

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Use the von Mangoldt expansion and an absolutely convergent comparison.
-/

namespace EulerSide
open DirichletCharacter ArithmeticFunction

lemma pow_norm (n m : ℕ) :
    ‖((↑(n+2:ℕ):ℂ) ^ (2*(m:ℂ)+3/2))‖ =
      ((n:ℝ)+2)^(2*m+1) * Real.sqrt ((n:ℝ)+2) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  rw [show (2*(m:ℂ)+3/2).re = (↑(2*m+1:ℕ):ℝ)+1/2 by
    norm_num [Complex.div_re,Complex.normSq_apply];ring]
  rw [Real.rpow_add (by positivity),Real.rpow_natCast,← Real.sqrt_eq_rpow]
  norm_num

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

lemma estimate (m : ℕ) (hm : 1 ≤ m) :
    let s : ℂ := 2*(m:ℂ)+3/2;
    -(∑' n : ℕ, Real.log ((n:ℝ)+2) /
      (((n:ℝ)+2)^(2*m+1) * Real.sqrt ((n:ℝ)+2))) ≤
      (deriv (LFunction χ) s / LFunction χ s).re := by
  let s : ℂ := 2*(m:ℂ)+3/2
  have hs : 1 < s.re := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    norm_num [s,Complex.div_re,Complex.normSq_apply]
    linarith
  let a := (fun n : ℕ => χ (n : ZMod N)) * (fun n : ℕ => (vonMangoldt n : ℂ))
  let b := LSeries.logMul 1
  have ha : Summable (LSeries.term a s) := χ.LSeriesSummable_twist_vonMangoldt hs
  have hb : Summable (LSeries.term b s) :=
    LSeriesSummable_logMul_of_lt_re (f := 1) (s := s)
      (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)
  let g (n : ℕ) := Real.log ((n:ℝ)+2) /
    (((n:ℝ)+2)^(2*m+1) * Real.sqrt ((n:ℝ)+2))
  have hg : Summable g := by
    refine ((summable_nat_add_iff 2).mpr hb.norm).congr fun n => ?_
    rw [LSeries.term_of_ne_zero (by omega), norm_div, pow_norm]
    have e : (↑(n+2:ℕ):ℂ) = ((↑(n+2:ℕ):ℝ):ℂ) := by simp
    unfold b LSeries.logMul g
    rw [Pi.one_apply,mul_one,e,← Complex.ofReal_log (by positivity),Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]))]
    norm_num
  have hterm (n : ℕ) : ‖LSeries.term a s (n+2)‖ ≤ g n := by
    rw [LSeries.term_of_ne_zero (by omega),norm_div,pow_norm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold a
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    refine (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans ?_
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (vonMangoldt_le_log (n := n+2))
  have hs0 : LSeries.term a s 0 = 0 := by simp [LSeries.term_def]
  have hs1 : LSeries.term a s 1 = 0 := by simp [a]
  have e : (∑' n, LSeries.term a s (n+2)) =
      -(deriv (LFunction χ) s / LFunction χ s) := by
    have h := ha.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ,Finset.sum_range_one,hs0,hs1,zero_add,zero_add] at h
    rw [h,χ.deriv_LFunction_eq_deriv_LSeries hs,χ.LFunction_eq_LSeries hs,← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hl := (summable_nat_add_iff 2).mpr ha
  have hu := (norm_tsum_le_tsum_norm hl.norm).trans (hl.norm.tsum_le_tsum hterm hg)
  rw [e] at hu
  have hi := (Complex.re_le_norm _).trans hu
  rw [Complex.neg_re,neg_le] at hi
  exact hi

end EulerSide


/-!
# Separating the three analytic factors of a conductor-normalized completion
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-/
namespace EulerSide
open DirichletCharacter Filter Topology

theorem completed_formula {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (even : χ.Even)
    (t : ℝ) (ht : 1 < t) :
    let F := fun z : ℂ => (N:ℂ) ^ (z/2) * completedLFunction χ z
    (deriv F (t:ℂ) / F (t:ℂ)).re =
      (Real.log (N:ℝ) - Real.log Real.pi + (Complex.digamma ((t/2:ℝ):ℂ)).re)/2 +
      (deriv (LFunction χ) (t:ℂ) / LFunction χ (t:ℂ)).re := by
  let s : ℂ := t
  let F := fun z : ℂ => (N:ℂ) ^ (z/2) * completedLFunction χ z
  let A := fun z : ℂ => (N:ℂ) ^ (z/2)
  let B := fun z : ℂ => (Real.pi:ℂ) ^ (-z/2)
  let G := fun z : ℂ => Complex.Gamma (z/2)
  let Y := fun z : ℂ => G z * LFunction χ z
  let Z := fun z : ℂ => A z * B z * Y z
  have hnear : F =ᶠ[𝓝 s] Z := by
    have hi : 0 < s.re := by change 0 < t; linarith
    filter_upwards [Complex.continuous_re.continuousAt (lt_mem_nhds hi)] with z hz
    have hz' : 0 < z.re := hz
    have h0 : z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hz'; exact lt_irrefl _ hz'
    have h := χ.LFunction_eq_completed_div_gammaFactor z (Or.inl h0)
    rw [even.gammaFactor_def] at h
    have he := (eq_div_iff (Complex.Gammaℝ_ne_zero_of_re_pos hz')).mp h
    rw [Complex.Gammaℝ_def] at he
    unfold F Z A B Y G
    rw [← he]
    ring
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have ha : A s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
  have hb : B s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  have hs : 1 < s.re := ht
  have hs1 : s ≠ 1 := by intro e; rw [e,Complex.one_re] at hs;exact lt_irrefl _ hs
  have sl : s/2 = ((t/2:ℝ):ℂ) := by simp [s]
  have sh : ∀ n : ℕ, s/2 ≠ -n := by
    rw [sl]
    exact GammaCut.safe (by linarith)
  have hg : G s ≠ 0 := Complex.Gamma_ne_zero sh
  have hl := χ.LFunction_ne_zero_of_one_le_re (Or.inr hs1) hs.le
  have ea : HasDerivAt A (A s * Complex.log N * (1/2)) s :=
    ((hasDerivAt_id' s).div_const (2:ℂ)).const_cpow (Or.inl hn)
  have eb : HasDerivAt B (B s * Complex.log Real.pi * (-1/2)) s :=
    ((hasDerivAt_id' s).neg.div_const (2:ℂ)).const_cpow (Or.inl hp)
  have eg : HasDerivAt G (deriv Complex.Gamma (s/2) * (1/2)) s :=
    (Complex.differentiableAt_Gamma _ sh).hasDerivAt.comp s ((hasDerivAt_id' s).div_const (2:ℂ))
  have el := χ.differentiableAt_LFunction s (Or.inl hs1)
  have dA : logDeriv A s = Complex.log N / 2 := by
    rw [logDeriv_apply,ea.deriv]
    field_simp
  have dB : logDeriv B s = -Complex.log Real.pi / 2 := by
    rw [logDeriv_apply,eb.deriv]
    field_simp
  have dG : logDeriv G s = Complex.digamma (s/2) / 2 := by
    rw [logDeriv_apply,eg.deriv,Complex.digamma_def,logDeriv_apply]
    change deriv Complex.Gamma (s/2)*(1/2)/Complex.Gamma (s/2) = _
    ring
  have formula : deriv F s / F s =
      (((Real.log (N:ℝ) - Real.log Real.pi : ℝ):ℂ) + Complex.digamma ((t/2:ℝ):ℂ))/2 +
        deriv (LFunction χ) s / LFunction χ s := by
    rw [hnear.deriv_eq,hnear.eq_of_nhds]
    change logDeriv Z s = _
    rw [show logDeriv Z s =
        logDeriv (fun z => A z * B z) s + logDeriv Y s from
        logDeriv_mul s (mul_ne_zero ha hb) (mul_ne_zero hg hl)
          (ea.differentiableAt.mul eb.differentiableAt) (eg.differentiableAt.mul el)]
    rw [logDeriv_mul s ha hb ea.differentiableAt eb.differentiableAt,
        show logDeriv Y s = logDeriv G s + logDeriv (LFunction χ) s from
          logDeriv_mul s hg hl eg.differentiableAt el,
        dA,dB,dG,sl,logDeriv_apply,
        Complex.ofReal_sub,Complex.ofReal_log (by positivity),
        Complex.ofReal_log Real.pi_pos.le,Complex.ofReal_natCast]
    ring
  have h := congrArg Complex.re formula
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re] at h
  exact h

end EulerSide

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro N _ χ _ _ _ heven m hm
  let t : ℝ := 2*(m:ℝ)+3/2
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 < t := by unfold t; linarith
  have formula := EulerSide.completed_formula χ heven t hs
  have hcast : (t:ℂ) = 2*(m:ℂ)+3/2 := by unfold t;push_cast;rfl
  rw [hcast] at formula
  have dig := GammaCut.digamma_lower (x := t/2) (by linarith)
  rw [show t/2-1/2 = (m:ℝ)+1/4 by unfold t;ring] at dig
  have L := EulerSide.estimate χ m hm
  dsimp only at formula L ⊢
  rw [formula,Real.log_div (by positivity) Real.pi_pos.ne',
    Real.log_mul (by positivity) (by positivity)]
  linarith only [dig,L]
