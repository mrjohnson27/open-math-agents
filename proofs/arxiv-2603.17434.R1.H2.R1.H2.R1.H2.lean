import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R1

-- Step arxiv-2603.17434.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2603.17434.R1.H2.R1.H2.R1
-- Credit: @Aranduil
-- H2 := (∀ u m : ℕ, 2 ≤ u → 5 ≤ m → ∀ z : ℤ,     second (2 * (u : ℤ)) ((m : ℤ) + 1) + second (2 * (u : ℤ)) m ≠ z ^ 2) ∧   (∀ u m : ℕ, 2 ≤ u → 3 ≤ m → ∀ z : ℤ, second ((2 * (u : ℤ)) ^ 2 - 2) m ≠ z ^ 2)

/-! Two square obstructions at even bases. The right block is handled
by a triple-index reduction to even indices, then descent in two real
embeddings. For the transformed base use the analogous Lucas norm
argument with its weaker index bound. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a34df97583fa7e826679eb59586d1d94e2107535/proofs/arxiv-2603.17434.R1.H2.R1.H2.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @BAIPIAOKER

/-!
Write S₀=1, S₁=x, S_{j+2}=x S_{j+1}−S_j. Use the weighted matching
polynomial for a path with edge energy 1, as in the forest formula of
Synthetic Arithmetic Cohomology I. An unmatched endpoint contributes its
width and using the incident edge contributes −1. Thus S_j is the path
value with uniform width x. Changing one endpoint to x−1 or x+1 gives
the two blocks below. We prove the gluing identity directly and use only
the polynomial part of the formula, without assuming cohomological data.

For odd x we test the left block at successive dyadic companion traces.
For even x we use the right block. The descent follows the idea behind
Ljunggren, Lemma 1 (English translation in arXiv:2209.09637). See also
Hai and Walsh, Acta Arith. 145 (2010), Theorem 1.1, for the even-base case.
Here both real embeddings are tracked explicitly, avoiding a unit group
classification. Tensoring the two reciprocal eigenvalue pairs gives the
trace identity in SpectralPair.folded. The local obstruction then follows
from doubling in the quadratic integer ring, without factorial expansions.
-/

open Polynomial Polynomial.Chebyshev
namespace PathBlocks
noncomputable section

def s (x j : ℤ) := (S ℤ j).eval x
def left (x j : ℤ) := s x j - s x (j - 1)
def right (x j : ℤ) := s x j + s x (j - 1)

lemma step (x j : ℤ) : s x (j+1) = x*s x j - s x (j-1) := by
  simp [s, S_add_one]

lemma cas (x j : ℤ) : s x j ^ 2 + s x (j-1) ^ 2 - x * s x j * s x (j-1) = 1 := by
  have h := congrArg (Polynomial.eval x) (S_sq_add_S_sq ℤ (j-1))
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_pow, eval_one, sub_add_cancel] at h
  unfold s
  linear_combination h

lemma grow {x : ℤ} (hx : 3 ≤ x) (j : ℕ) :
    0 ≤ s x (j-1) ∧ s x (j-1) < s x j := by
  induction j with
  | zero => norm_num [s, S_neg_one]
  | succ j ih =>
    push_cast
    rw [add_sub_cancel_right, step]
    constructor
    · omega
    · nlinarith

lemma glue (x : ℤ) (j : ℤ) (k : ℕ) :
    s x (j+k) = s x j * s x k - s x (j-1) * s x (k-1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [s, S_neg_one]
  | one =>
    rw [Nat.cast_one, step]
    simp [s]
    ring
  | more k ha hb =>
    push_cast at hb ⊢
    rw [show j + ((k:ℤ)+2) = (j + (k+1)) + 1 by ring, step,
        show j + ((k:ℤ)+1) - 1 = j+k by ring, hb, ha,
        show (k:ℤ)+2-1 = k+1 by ring,
        show (k:ℤ)+2 = k+1+1 by ring, step x ((k:ℤ)+1), add_sub_cancel_right,
        step x (k:ℤ)]
    ring

-- Adapted from @bigdegenenergy, the sibling reduction R1.H2.R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e48000b301649224c360e59965a3ba1b27ceefff/reductions/arxiv-2603.17434.R1.H2.R2.lean
lemma split {a b r : ℤ} (hb : 0 ≤ b) (hc : IsCoprime a b) (he : a*b = r^2) :
    IsSquare b := by
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hn
  have hcopN := (Int.isCoprime_iff_nat_coprime.mp hc).symm
  have hunit : IsUnit (gcd b.natAbs a.natAbs) := by
    rw [gcd_eq_nat_gcd, hcopN.gcd_eq_one]
    exact isUnit_one
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow hunit
    (by simpa only [mul_comm] using hn : b.natAbs * a.natAbs = r.natAbs ^ 2)
  refine ⟨(t : ℤ), ?_⟩
  rw [← pow_two, ← Int.natAbs_of_nonneg hb, ht, Nat.cast_pow]

end
end PathBlocks

-- The triple-index reduction for an even base.
namespace PathBlocks

open Polynomial.Chebyshev

private theorem right_zero_reduce (x : ℤ) : right x 0 = 1 := by
  norm_num [right, s, S_neg_one]

private theorem right_one_reduce (x : ℤ) : right x 1 = x + 1 := by
  norm_num [right, s]

private theorem right_step_reduce (x j : ℤ) :
    right x (j + 1) = x * right x j - right x (j - 1) := by
  unfold right
  rw [add_sub_cancel_right]
  have hp := step x j
  have hm := step x (j - 1)
  rw [sub_add_cancel] at hm
  linear_combination hp + hm

private theorem right_mod_two_reduce {x : ℤ} (hx : x ≡ 0 [ZMOD 2]) (j : ℕ) :
    right x j ≡ 1 [ZMOD 2] := by
  have hpair (i : ℕ) :
      (right x i ≡ 1 [ZMOD 2]) ∧ (right x ((i : ℤ) + 1) ≡ 1 [ZMOD 2]) := by
    induction i with
    | zero =>
      constructor
      · simp [right_zero_reduce]
      · simpa [right_one_reduce] using hx.add (Int.ModEq.refl (1 : ℤ))
    | succ i ih =>
      push_cast
      refine ⟨ih.2, ?_⟩
      rw [right_step_reduce, add_sub_cancel_right]
      have hm : x * right x ((i : ℤ) + 1) - right x i ≡ -1 [ZMOD 2] := by
        simpa using (hx.mul ih.2).sub ih.1
      exact hm.trans (by decide)
  exact (hpair j).1

private theorem right_mod_four_reduce {x : ℤ} (hx : x ≡ 2 [ZMOD 4]) (j : ℕ) :
    right x j ≡ 2 * (j : ℤ) + 1 [ZMOD 4] := by
  have hpair (i : ℕ) :
      (right x i ≡ 2 * (i : ℤ) + 1 [ZMOD 4]) ∧
      (right x ((i : ℤ) + 1) ≡ 2 * (i : ℤ) + 3 [ZMOD 4]) := by
    induction i with
    | zero =>
      constructor
      · simp [right_zero_reduce]
      · simpa [right_one_reduce] using hx.add (Int.ModEq.refl (1 : ℤ))
    | succ i ih =>
      push_cast
      constructor
      · convert ih.2 using 1; ring
      · rw [right_step_reduce, add_sub_cancel_right]
        convert (hx.mul ih.2).sub ih.1 using 1; ring
  exact (hpair j).1

private theorem not_square_mod_four_reduce {z : ℤ} (hz : z ≡ 3 [ZMOD 4]) :
    ¬ IsSquare z := by
  rintro ⟨v, hv⟩
  change z % 4 = (3 : ℤ) % 4 at hz
  rw [hv, Int.mul_emod] at hz
  have hr : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> norm_num [h] at hz

private theorem no_neg_one_divisor_reduce {d z : ℤ} (hd : 0 < d) (h4 : d % 4 = 3)
    (hdiv : d ∣ z ^ 2 + 1) : False := by
  let n := d.natAbs
  have hn : (n : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have hn4 : n % 4 = 3 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, hn]
    exact h4
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hm : z ^ 2 ≡ -1 [ZMOD (n : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rwa [hn, show -1 - z ^ 2 = -(z ^ 2 + 1) by ring, dvd_neg]
  have hj : jacobiSym (z ^ 2) n = -1 := by
    rw [jacobiSym.mod_left' hm, jacobiSym.at_neg_one hodd,
      ZMod.χ₄_nat_three_mod_four hn4]
  rw [jacobiSym.pow_left] at hj
  nlinarith only [sq_nonneg (jacobiSym z n), hj]

private theorem s_stride_three_reduce (x j : ℤ) :
    s x (j + 3) = (x ^ 2 - 1) * s x (j + 1) - x * s x j := by
  have hp := step x (j + 2)
  have hm := step x (j + 1)
  rw [show j + 2 + 1 = j + 3 by ring, show j + 2 - 1 = j + 1 by ring] at hp
  rw [show j + 1 + 1 = j + 2 by ring, add_sub_cancel_right] at hm
  linear_combination hp + x * hm

private theorem left_stride_three_reduce (x j : ℤ) :
    left x (j + 3) = (x ^ 2 - 1) * left x (j + 1) - x * left x j := by
  unfold left
  rw [show j + 3 - 1 = (j - 1) + 3 by ring,
    s_stride_three_reduce x j, s_stride_three_reduce x (j - 1)]
  simp only [add_sub_cancel_right, sub_add_cancel]
  ring

private theorem left_dvd_three_reduce (x : ℤ) (j : ℕ) :
    x - 1 ∣ left x (3 * (j : ℤ) + 1) := by
  induction j with
  | zero => norm_num [left, s]
  | succ j ih =>
    rw [show 3 * (j.succ : ℤ) + 1 = (3 * (j : ℤ) + 1) + 3 by push_cast; ring,
      left_stride_three_reduce]
    have hd : x - 1 ∣ x ^ 2 - 1 := ⟨x + 1, by ring⟩
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right ih _)

private theorem s_dvd_three_reduce (x : ℤ) (j : ℕ) :
    x ^ 2 - 1 ∣ s x (3 * (j : ℤ) + 2) := by
  induction j with
  | zero => norm_num [s, S_two]
  | succ j ih =>
    rw [show 3 * (j.succ : ℤ) + 2 = (3 * (j : ℤ) + 2) + 3 by push_cast; ring,
      s_stride_three_reduce]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private theorem s_double_reduce (x : ℤ) (j : ℕ) :
    s x (2 * (j : ℤ)) = s x j ^ 2 - s x ((j : ℤ) - 1) ^ 2 ∧
    s x (2 * (j : ℤ) + 1) = x * s x j ^ 2 - 2 * s x j * s x ((j : ℤ) - 1) := by
  have ha := glue x (j : ℤ) j
  have hb := glue x ((j : ℤ) + 1) j
  rw [show (j : ℤ) + j = 2 * (j : ℤ) by ring] at ha
  rw [show (j : ℤ) + 1 + j = 2 * (j : ℤ) + 1 by ring,
    add_sub_cancel_right, step x (j : ℤ)] at hb
  constructor
  · linear_combination ha
  · linear_combination hb

private theorem right_add_one_reduce (x : ℤ) (j : ℕ) :
    right x (2 * (j : ℤ) + 1) + 1 = (x + 2) * s x j * left x j := by
  obtain ⟨ha, hb⟩ := s_double_reduce x j
  unfold right left
  rw [add_sub_cancel_right, ha, hb]
  linear_combination -(cas x j)

private theorem right_triple_reduce (x : ℤ) (j : ℕ) :
    right x (3 * (j : ℤ) + 1) = right x j * ((x - 2) * right x j ^ 2 + 3) := by
  obtain ⟨ha, hb⟩ := s_double_reduce x j
  have hc : s x (2 * (j : ℤ) - 1) = 2 * s x j * s x ((j : ℤ) - 1) -
      x * s x ((j : ℤ) - 1) ^ 2 := by
    have hg := step x (2 * (j : ℤ))
    rw [hb, ha] at hg
    linear_combination hg
  have he := glue x (2 * (j : ℤ) + 1) j
  rw [show 2 * (j : ℤ) + 1 + j = 3 * (j : ℤ) + 1 by ring,
    add_sub_cancel_right, ha, hb] at he
  have hf := glue x (2 * (j : ℤ)) j
  rw [show 2 * (j : ℤ) + j = 3 * (j : ℤ) by ring, ha, hc] at hf
  unfold right
  rw [add_sub_cancel_right, he, hf]
  linear_combination 3 * (s x j + s x ((j : ℤ) - 1)) * cas x j

private theorem right_square_index_three_reduce {x z : ℤ} (hx : 4 ≤ x)
    (hx4 : x % 4 = 0) (t : ℕ) (hz : right x (2 * (t : ℤ) + 1) = z ^ 2) :
    t % 3 = 0 := by
  have he := right_add_one_reduce x t
  rw [hz] at he
  let k := t / 3
  by_contra h
  have ht : t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with ht | ht
  · have htk : (t : ℤ) = 3 * (k : ℤ) + 1 := by
      exact_mod_cast (show t = 3 * k + 1 by dsimp [k]; omega)
    have hd : x - 1 ∣ z ^ 2 + 1 := by
      rw [he, htk]
      exact dvd_mul_of_dvd_right (left_dvd_three_reduce x k) _
    exact no_neg_one_divisor_reduce (by omega) (by omega) hd
  · have htk : (t : ℤ) = 3 * (k : ℤ) + 2 := by
      exact_mod_cast (show t = 3 * k + 2 by dsimp [k]; omega)
    have hd : x ^ 2 - 1 ∣ z ^ 2 + 1 := by
      rw [he, htk]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (s_dvd_three_reduce x k) (x + 2)) _
    have hp : (x ^ 2 - 1) % 4 = 3 := by
      have hh : x ^ 2 % 4 = 0 := by
        rw [pow_two, Int.mul_emod, hx4]; decide
      rw [Int.sub_emod, hh]; decide
    exact no_neg_one_divisor_reduce (by nlinarith) hp hd

private theorem coprime_three_reduce (a : ℤ) (h : ¬ (3 : ℤ) ∣ a) :
    IsCoprime a (3 : ℤ) := by
  have hh : a % 3 ≠ 0 := fun h0 => h ⟨a / 3, by omega⟩
  have hr : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hr with hr | hr
  · exact ⟨1, -(a / 3), by omega⟩
  · exact ⟨-1, a / 3 + 1, by omega⟩

theorem reduce {x : ℤ} (hx : 4 ≤ x) (hxe : Even x)
    (h : ∀ u : ℕ, 0 < u → ¬ IsSquare (right x (2 * (u : ℤ))))
    (t : ℕ) (ht : 0 < t) : ¬ IsSquare (right x (2 * (t : ℤ) + 1)) := by
  intro hsq
  have hxe' := Int.even_iff.mp hxe
  have hx4 : x % 4 = 0 ∨ x % 4 = 2 := by omega
  rcases hx4 with hx4 | hx4
  · obtain ⟨z, hz⟩ := hsq
    rw [← pow_two] at hz
    have ht3 := right_square_index_three_reduce hx hx4 t hz
    let u := t / 3
    have hu : 0 < u := by dsimp [u]; omega
    have htu : (t : ℤ) = 3 * (u : ℤ) := by
      exact_mod_cast (show t = 3 * u by dsimp [u]; omega)
    let j : ℕ := 2 * u
    have hj : (j : ℤ) = 2 * (u : ℤ) := by simp [j]
    have hindex : 2 * (t : ℤ) + 1 = 3 * (j : ℤ) + 1 := by rw [htu, hj]; ring
    let A := right x j
    let Q := (x - 2) * A ^ 2 + 3
    have he : A * Q = z ^ 2 := by
      rw [hindex, right_triple_reduce] at hz
      exact hz
    have hApos : 0 ≤ A := by
      have hs := grow (by omega : 3 ≤ x) j
      dsimp [A, right]
      omega
    have hQpos : 0 ≤ Q :=
      add_nonneg (mul_nonneg (by omega) (sq_nonneg A)) (by decide)
    have hAodd : Odd A := Int.odd_iff.mpr (right_mod_two_reduce (by exact hxe') j)
    have hA4 : A ^ 2 ≡ 1 [ZMOD 4] := by
      change A ^ 2 % 4 = (1 : ℤ) % 4
      rw [Int.sq_mod_four_eq_one_of_odd hAodd]; decide
    have hx0 : x ≡ 0 [ZMOD 4] := by exact hx4
    have hQ4 : Q ≡ 1 [ZMOD 4] := by
      have hm := ((hx0.sub (Int.ModEq.refl (2 : ℤ))).mul hA4).add
        (Int.ModEq.refl (3 : ℤ))
      exact hm.trans (by decide)
    by_cases hdiv : (3 : ℤ) ∣ A
    · obtain ⟨a, ha⟩ := hdiv
      let q := 3 * (x - 2) * a ^ 2 + 1
      have hq : Q = 3 * q := by dsimp [Q, q]; rw [ha]; ring
      have hzd : (3 : ℤ) ^ 2 ∣ z ^ 2 := ⟨a * q, by rw [← he, ha, hq]; ring⟩
      obtain ⟨r, hr⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hzd
      have hmul : a * q = r ^ 2 := by
        rw [ha, hq, hr] at he
        nlinarith only [he]
      have hc : IsCoprime a q := ⟨-3 * (x - 2) * a, 1, by dsimp [q]; ring⟩
      have hsq := split (by omega : 0 ≤ q) hc hmul
      have hm := (Int.ModEq.refl (n := 4) (3 : ℤ)).mul hQ4
      rw [hq, show 3 * (3 * q) = 9 * q by ring] at hm
      have h9 : (9 : ℤ) ≡ 1 [ZMOD 4] := by decide
      have hq4 : q ≡ 3 [ZMOD 4] := by
        simpa only [one_mul, mul_one] using ((h9.mul (Int.ModEq.refl q)).symm.trans hm)
      exact not_square_mod_four_reduce hq4 hsq
    · obtain ⟨a, b, hab⟩ := coprime_three_reduce A hdiv
      have hc : IsCoprime Q A := by
        refine ⟨b, a - b * (x - 2) * A, ?_⟩
        dsimp [Q]
        linear_combination hab
      have hsq := split hApos hc (by rw [mul_comm, he])
      exact h u hu (by simpa only [A, hj] using hsq)
  · have hx2 : x ≡ 2 [ZMOD 4] := by exact hx4
    have hm := right_mod_four_reduce hx2 (2 * t + 1)
    push_cast at hm
    have hr : 2 * (2 * (t : ℤ) + 1) + 1 ≡ 3 [ZMOD 4] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-(t : ℤ), by ring⟩
    exact not_square_mod_four_reduce (hm.trans hr) hsq

end PathBlocks

noncomputable section
open Polynomial.Chebyshev
namespace BothPlaces

-- Paired values i + j e and i + j f with the same integer coefficients.
def P (e f u v : ℝ) := ∃ i j : ℤ, u = i + j*e ∧ v = i + j*f

variable {e f u v w t : ℝ}
lemma P.const (e f : ℝ) (i : ℤ) : P e f i i := ⟨i,0,by simp⟩
lemma P.base (e f : ℝ) : P e f e f := ⟨0,1,by simp⟩
lemma P.one (e f : ℝ) : P e f 1 1 := by simpa using P.const e f 1
lemma P.two (e f : ℝ) : P e f 2 2 := by simpa using P.const e f 2
lemma P.sub (h : P e f u v) (k : P e f w t) : P e f (u-w) (v-t) := by
  rcases h with ⟨a,b,rfl,rfl⟩
  rcases k with ⟨c,d,rfl,rfl⟩
  exact ⟨a-c,b-d,by push_cast; ring,by push_cast; ring⟩

structure Places (x : ℤ) (e f : ℝ) : Prop where
  trace : e + f = x
  norm : e * f = 1
  big : 7/2 ≤ e
  small : f < 1/2
  pos : 0 < f

variable {x : ℤ}

lemma P.mul (h : P e f u v) (hp : Places x e f) (k : P e f w t) :
    P e f (u*w) (v*t) := by
  rcases h with ⟨a,b,rfl,rfl⟩
  rcases k with ⟨c,d,rfl,rfl⟩
  refine ⟨a*c-b*d, a*d+b*c+x*b*d, ?_, ?_⟩
  · push_cast
    rw [← hp.trace]
    linear_combination -(b:ℝ)*d*hp.norm
  · push_cast
    rw [← hp.trace]
    linear_combination -(b:ℝ)*d*hp.norm

lemma P.pow (h : P e f u v) (hp : Places x e f) (n : ℕ) : P e f (u^n) (v^n) := by
  induction n with
  | zero => simpa using P.one e f
  | succ j hj => rw [pow_succ, pow_succ]; exact hj.mul hp h

lemma P.rigid (h : P e f u v) (hi : |u-v| < e-f) : ∃ i : ℤ, u=i ∧ v=i := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  rw [show (i:ℝ)+j*e-(i+j*f) = j*(e-f) by ring, abs_mul] at hi
  have hp : 0 < e-f := lt_of_le_of_lt (by positivity) hi
  rw [abs_of_pos hp] at hi
  have hlt : |(j:ℝ)| < 1 := (mul_lt_mul_iff_left₀ hp).mp (by simpa using hi)
  have : |j| < 1 := by exact_mod_cast hlt
  have hz : j=0 := by rw [abs_lt] at this; omega
  exact ⟨i,by simp [hz]⟩

def tr (z : ℝ) (r : ℕ) := (T ℝ r).eval z

lemma tr_rec (z : ℝ) (r : ℕ) : tr z (r+2) = 2*z*tr z (r+1) - tr z r := by
  simp [tr, T_add_two]

def D (z : ℝ) := z^2-1
def downA (z a b : ℝ) := z*a-D z*b
def downB (z a b : ℝ) := z*b-a

lemma down_norm {z a b : ℝ} (h : a^2 - D z*b^2 = 1) :
    downA z a b ^ 2 - D z * downB z a b ^ 2 = 1 := by
  unfold downA downB D
  unfold D at h
  linear_combination h

lemma drop {z a b : ℝ} (hz : 2 ≤ z) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : a^2 - D z*b^2 = 1) :
    1 ≤ downA z a b ∧ 0 ≤ downB z a b ∧ downA z a b ≤ a-1 := by
  have hd : 0 ≤ D z := by unfold D; nlinarith
  have hba : a ≤ z*b := by
    have hle : a^2 ≤ (z*b)^2 := by unfold D at hh; nlinarith [sq_nonneg (b-1)]
    exact le_of_sq_le_sq hle (by positivity)
  have hza : 1+D z*b ≤ z*a := by
    apply le_of_sq_le_sq _ (by positivity)
    have h0 := mul_nonneg hd (sq_nonneg (b-1))
    unfold D at h0 hh ⊢
    have h1 : z^2*(a^2-(z^2-1)*b^2-1) = 0 := by rw [hh]; ring
    linarith only [show (z*a)^2 - (1+(z^2-1)*b)^2 =
      (z^2-1)*(b-1)^2 + z^2*(a^2-(z^2-1)*b^2-1) by ring, h0,h1]
  unfold downA downB
  refine ⟨by linarith, by linarith, ?_⟩
  unfold D
  nlinarith [mul_nonneg (show 0 ≤ z-1 by linarith) (sub_nonneg.mpr hba),
    mul_nonneg (show 0 ≤ z-2 by linarith) (show 0 ≤ b by linarith)]

def Fits (z a b : ℝ) (r : ℕ) :=
  tr z r = a ∧ tr z (r+1) = z*a+D z*b

lemma up {z a b : ℝ} {r : ℕ} (h : Fits z (downA z a b) (downB z a b) r) :
    Fits z a b (r+1) := by
  rcases h with ⟨h0,h1⟩
  have h2 : tr z (r+1) = a := by rw [h1]; unfold downA downB D; ring
  refine ⟨h2, ?_⟩
  rw [show r+1+1=r+2 by rfl, tr_rec, h0, h2]
  unfold downA
  ring

-- Bounding the conjugate coefficient rules out a nonzero step of size below one.
lemma floor_case (hp : Places x e f) {a b c d : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hl : b < 1)
    (pa : P e f a c) (pb : P e f b d)
    (h : a^2-D (2*e-1)*b^2=1) (k : c^2-D (2*f-1)*d^2=1) :
    a=1 ∧ b=0 ∧ c=1 ∧ d=0 := by
  have he := hp.big
  have hf := hp.small
  have hd : |d| < e-2 := by
    have hds : 2*d^2 ≤ e := by
      have h₁ : e*c^2 + 4*(1-f)*d^2 = e := by
        unfold D at k
        linear_combination e*k + 4*(f-1)*d^2*hp.norm
      nlinarith [mul_nonneg (show 0 ≤ e by linarith) (sq_nonneg c),
        mul_nonneg (show 0 ≤ 2-4*f by linarith) (sq_nonneg d)]
    apply (sq_lt_sq₀ (abs_nonneg _) (show 0 ≤ e-2 by linarith)).mp
    rw [sq_abs]
    nlinarith
  obtain ⟨i,hi,hi'⟩ := pb.rigid (by rw [abs_lt] at hd ⊢; constructor <;> linarith)
  have h0 : (0:ℤ) ≤ i := by exact_mod_cast (show (0:ℝ) ≤ i by linarith)
  have h1 : i < 1 := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
  have hiz : i=0 := by omega
  simp [hiz] at hi hi'
  rw [hi] at h
  rw [hi'] at k
  have ha1 : a = 1 := by nlinarith
  have hc : c=1 ∨ c= -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    nlinarith
  obtain ⟨j,hj,hj'⟩ := pa.rigid (by rw [abs_lt]; rcases hc with hc|hc <;> constructor <;> linarith)
  exact ⟨ha1,hi,by linarith,hi'⟩

lemma descend (hp : Places x e f) (n : ℕ) {a b c d : ℝ}
    (hn : a < n) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (pa : P e f a c) (pb : P e f b d)
    (h : a^2-D (2*e-1)*b^2=1) (k : c^2-D (2*f-1)*d^2=1) :
    ∃ r : ℕ, Fits (2*e-1) a b r ∧ Fits (2*f-1) c d r := by
  induction n generalizing a b c d with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    rcases lt_or_ge b 1 with hl | hl
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := floor_case hp ha hb hl pa pb h k
      exact ⟨0,by simp [Fits,tr]⟩
    obtain ⟨ha',hb',hdec⟩ := drop (by linarith [hp.big] : 2 ≤ 2*e-1) ha hl h
    have pz := ((P.two e f).mul hp (P.base e f)).sub (P.one e f)
    have pD := (pz.pow hp 2).sub (P.one e f)
    have pa' := (pz.mul hp pa).sub (pD.mul hp pb)
    have pb' := (pz.mul hp pb).sub pa
    obtain ⟨r,h₁,h₂⟩ := ih (by push_cast at hn; linarith : downA (2*e-1) a b < n)
      ha' hb' pa' pb' (down_norm h) (down_norm k)
    exact ⟨r+1,up h₁,up h₂⟩

end BothPlaces
end

noncomputable section
open Polynomial.Chebyshev
open scoped ComplexConjugate

namespace SpectralPair
def ct (z : ℂ) (n : ℕ) := (T ℂ n).eval z

lemma recC (z : ℂ) (n : ℕ) :
    ct z (n+2) = 2*z*ct z (n+1)-ct z n := by simp [ct,T_add_two]

lemma parametrise (z : ℂ) : ∃ p q : ℂ, p*q=1 ∧ p+q=2*z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-1) (by decide : 0 < 2)
  exact ⟨z+u,z-u,by linear_combination -hu,by ring⟩

lemma eigen {p q z : ℂ} (hn : p*q=1) (hz : p+q=2*z) (n : ℕ) :
    2*ct z n = p^n+q^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ct]; ring
  | one => simp [ct,hz]
  | more n hi hj =>
    rw [recC]
    have ha : p^(n+1)*q = p^n := by rw [pow_succ,mul_assoc,hn,mul_one]
    have hb : q^(n+1)*p = q^n := by rw [pow_succ,mul_assoc,mul_comm q p,hn,mul_one]
    rw [show p^(n+2)=p^(n+1)*p by ring, show q^(n+2)=q^(n+1)*q by ring]
    linear_combination 2*z*hj - hi - (p^(n+1)+q^(n+1))*hz + ha + hb

-- Group the four product eigenvalues into two reciprocal pairs.
lemma tensor {a b z w : ℂ} (hs : a+b=2*z*w) (hp : a*b=z^2+w^2-1) (n : ℕ) :
    ct a n + ct b n = 2*ct z n*ct w n := by
  obtain ⟨p,q,hp₀,hz⟩ := parametrise z
  obtain ⟨u,v,hu₀,hw⟩ := parametrise w
  let c := (p*u+q*v)/2
  let d := (p*v+q*u)/2
  have hcd : c+d=a+b := by
    dsimp [c,d]
    rw [hs]
    linear_combination w*hz + (p+q)/2*hw
  have hmul : c*d=a*b := by
    dsimp [c,d]
    rw [hp]
    linear_combination ((u^2+v^2-2)/4)*hp₀ + ((p^2+q^2-2)/4)*hu₀ +
      ((p+q+2*z)/4)*hz + ((u+v+2*w)/4)*hw
  have htr : ct c n + ct d n = 2*ct z n*ct w n := by
    have hc := eigen (show p*u*(q*v)=1 by rw [mul_mul_mul_comm,hp₀,hu₀,one_mul])
      (show p*u+q*v=2*c by dsimp [c]; ring) n
    have hd := eigen (show p*v*(q*u)=1 by rw [mul_mul_mul_comm,hp₀,mul_comm v u,hu₀,one_mul])
      (show p*v+q*u=2*d by dsimp [d]; ring) n
    simp only [mul_pow] at hc hd
    have he := congrArg₂ (· * ·) (eigen hp₀ hz n) (eigen hu₀ hw n)
    linear_combination (hc+hd-he)/2
  have hcase : (c-a)*(c-b)=0 := by linear_combination c*hcd - hmul
  rcases mul_eq_zero.mp hcase with h | h
  · rw [sub_eq_zero.mp h,show d=b by linear_combination hcd-h] at htr
    exact htr
  · rw [sub_eq_zero.mp h,show d=a by linear_combination hcd-h,add_comm] at htr
    exact htr

lemma twice (z : ℂ) (r : ℕ) : ct (2*z^2-1) r = 2*ct z r ^ 2 - 1 := by
  have h := congrArg (Polynomial.eval z) (T_mul_T ℂ (r:ℤ) (r:ℤ))
  rw [show (r:ℤ)+r = (r:ℤ)*2 by ring, T_mul, T_two] at h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, sub_self, T_zero] at h
  unfold ct
  linear_combination -h

lemma folded {a b z w : ℂ} (hs : a+b=2*z*w) (hp : a*b=z^2+w^2-1) (r : ℕ) :
    (ct z r+ct w r)^2 = (ct a r+1)*(ct b r+1) := by
  have hu : 2*z^2-1+(2*w^2-1) = 2*a*b := by linear_combination -2*hp
  have hv : (2*z^2-1)*(2*w^2-1) = a^2+b^2-1 := by
    linear_combination -(a+b+2*z*w)*hs + 2*hp
  have hh := tensor hu hv r
  rw [twice,twice] at hh
  linear_combination hh/2 - tensor hs hp r

lemma conj_ct (z : ℂ) (n : ℕ) : ct (conj z) n = conj (ct z n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ct]
  | one => simp [ct]
  | more n h₀ h₁ => rw [recC,recC z,h₀,h₁]; simp [map_ofNat]

lemma real_ct (t : ℝ) (n : ℕ) : ct t n = ↑((T ℝ n).eval t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ct]
  | one => simp [ct]
  | more n h₀ h₁ => rw [recC,h₀,h₁]; simp [T_add_two]

lemma link {e f y : ℝ} (hef : e*f=1) (hy : y^2=e+f-2) (r : ℕ) :
    (2*(ct (1+Complex.I*y) r).re)^2 =
    ((T ℝ r).eval (2*e-1)+1)*((T ℝ r).eval (2*f-1)+1) := by
  let z : ℂ := 1+Complex.I*y
  have hefc : (e:ℂ)*f=1 := by exact_mod_cast hef
  have hyc : (y:ℂ)^2=e+(f:ℂ)-2 := by exact_mod_cast hy
  have hs : ((2*e-1:ℝ):ℂ) + ((2*f-1:ℝ):ℂ) = 2*z*conj z := by
    simp [z]
    linear_combination 2*(y:ℂ)^2*Complex.I_sq - 2*hyc
  have hp : ((2*e-1:ℝ):ℂ) * ((2*f-1:ℝ):ℂ) = z^2 + (conj z)^2-1 := by
    simp [z]
    linear_combination 4*hefc - 2*(y:ℂ)^2*Complex.I_sq + 2*hyc
  have h := folded hs hp r
  rw [conj_ct,Complex.add_conj,real_ct,real_ct] at h
  exact_mod_cast h

end SpectralPair
end

open Polynomial.Chebyshev

private noncomputable abbrev traceT {R : Type*} [CommRing R] (x : R) (n : ℤ) : R :=
  (T R n).eval x

private noncomputable abbrev traceU {R : Type*} [CommRing R] (x : R) (n : ℤ) : R :=
  (U R n).eval x

private theorem traceT_rec {R : Type*} [CommRing R] (x : R) (n : ℤ) :
    traceT x (n + 2) = 2 * x * traceT x (n + 1) - traceT x n := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    using congrArg (fun p : Polynomial R => p.eval x) (T_add_two R n)

private theorem traceU_rec {R : Type*} [CommRing R] (x : R) (n : ℤ) :
    traceU x (n + 2) = 2 * x * traceU x (n + 1) - traceU x n := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    using congrArg (fun p : Polynomial R => p.eval x) (U_add_two R n)

private def traceShift {R : Type*} [CommRing R] (f : ℤ → R) (a : ℤ) (c : R) (n : ℤ) : R :=
  f (a + n) + c * f (a - n)

/-- A linear combination of the two shifts obeys the same recurrence in its index. -/
private theorem trace_shift {R : Type*} [CommRing R] (x : R) (f : ℤ → R)
    (hf : ∀ j, f (j + 2) = 2 * x * f (j + 1) - f j) (a : ℤ) (c : R) (n : ℕ) :
    traceShift f a c n = traceShift f a c 0 * traceT x n +
      (traceShift f a c 1 - traceShift f a c 0 * x) * traceU x ((n : ℤ) - 1) := by
  let L := traceShift f a c
  change L n = L 0 * traceT x n + (L 1 - L 0 * x) * traceU x ((n : ℤ) - 1)
  have hL (k : ℤ) : L (k + 2) = 2 * x * L (k + 1) - L k := by
    have hp := hf (a + k)
    have hm := hf (a - (k + 2))
    rw [show a - (k + 2) + 2 = a - k by omega,
      show a - (k + 2) + 1 = a - (k + 1) by omega] at hm
    dsimp only [L, traceShift]
    rw [show a + (k + 2) = a + k + 2 by omega, show a + (k + 1) = a + k + 1 by omega]
    linear_combination hp + c * hm
  induction n using Nat.twoStepInduction with
  | zero => norm_num [traceT, traceU]
  | one => norm_num [traceT, traceU]
  | more n h₀ h₁ =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₁ ⊢
      rw [hL, traceT_rec, show (n : ℤ) + 2 - 1 = (n : ℤ) - 1 + 2 by omega,
        traceU_rec, show (n : ℤ) - 1 + 1 = (n : ℤ) + 1 - 1 by omega, h₁, h₀]
      ring

private theorem trace_t_diff {R : Type*} [CommRing R] (x : R) (a : ℤ) (n : ℕ) :
    traceT x (a + n) - traceT x (a - n) =
      2 * (x ^ 2 - 1) * traceU x (a - 1) * traceU x ((n : ℤ) - 1) := by
  have hdiff : traceT x (a + 1) - traceT x (a - 1) = 2 * (x ^ 2 - 1) * traceU x (a - 1) := by
    have hrec : traceT x (a - 1) = 2 * x * traceT x a - traceT x (a + 1) := by
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat] using congrArg (fun p : Polynomial R => p.eval x) (T_sub_one R a)
    have hlink : traceT x (a + 1) = x * traceT x a - (1 - x ^ 2) * traceU x (a - 1) := by
      have h := congrArg (fun p : Polynomial R => p.eval x) (T_eq_X_mul_T_sub_pol_U R (a - 1))
      rw [show a - 1 + 2 = a + 1 by omega, sub_add_cancel] at h
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_pow] using h
    linear_combination 2 * hlink - hrec
  have h := trace_shift x (traceT x) (traceT_rec x) a (-1) n
  simpa only [traceShift, neg_one_mul, ← sub_eq_add_neg, add_zero, sub_zero, sub_self,
    zero_mul, zero_add, hdiff] using h

private theorem trace_u_double {R : Type*} [CommRing R] (x : R) (a : ℕ) :
    traceU x (2 * (a : ℤ) + 1) = 2 * traceT x ((a : ℤ) + 1) * traceU x a := by
  have h := trace_shift x (traceU x) (traceU_rec x) (a : ℤ) 1 (a + 1)
  simp only [traceShift, one_mul, Nat.cast_add, Nat.cast_one, add_zero, sub_zero] at h
  rw [show (a : ℤ) + ((a : ℤ) + 1) = 2 * (a : ℤ) + 1 by omega,
    show (a : ℤ) - ((a : ℤ) + 1) = -1 by omega, add_sub_cancel_right] at h
  have hzero : traceU x (-1) = 0 := by simp [traceU]
  rw [hzero, add_zero] at h
  have hrec : traceU x ((a : ℤ) + 1) = 2 * x * traceU x a - traceU x ((a : ℤ) - 1) := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat] using congrArg (fun p : Polynomial R => p.eval x) (U_add_one R (a : ℤ))
  linear_combination h + traceU x a * hrec

private theorem traceT_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (n : ℤ) : f (traceT x n) = traceT (f x) n := by
  unfold traceT
  rw [← map_T f n, Polynomial.eval_map_apply]

private theorem traceU_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (n : ℤ) : f (traceU x n) = traceU (f x) n := by
  unfold traceU
  rw [← map_U f n, Polynomial.eval_map_apply]

-- Removing the powers of two from U by doubling leaves odd real parts.
private theorem trace_int_diff {N : ℤ} (he : Even N) (r : ℕ) (hr : 1 < r) :
    ∃ k : ℤ, k ≠ 0 ∧ (traceT (⟨1, 1⟩ : Zsqrtd (-N)) r).re - 1 = 2 * N * k := by
  let z : Zsqrtd (-N) := ⟨1, 1⟩
  change ∃ k : ℤ, k ≠ 0 ∧ (traceT z r).re - 1 = 2 * N * k
  -- Reduction modulo 2 takes the real coordinate and sends z to 1.
  have hcastN : (N : ZMod 2) = 0 := he.intCast_zmod_two
  let red : Zsqrtd (-N) →+* ZMod 2 := Zsqrtd.lift ⟨0, by simp [hcastN]⟩
  have red_apply (v : Zsqrtd (-N)) : red v = (v.re : ZMod 2) := by simp [red]
  have red_z : red z = 1 := by simpa [z] using red_apply z
  have hT (j : ℤ) : red (traceT z j) = 1 := by
    rw [traceT_map, red_z]
    exact T_eval_one (ZMod 2) j
  have hU (j : ℕ) : ∃ e : ℕ, ∃ v : Zsqrtd (-N), red v = 1 ∧
      traceU z j = (2 : Zsqrtd (-N)) ^ e * v := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j % 2 = 0
      · refine ⟨0, traceU z j, ?_, by simp⟩
        rw [traceU_map, red_z]
        have hzero : (((j : ℤ) : ZMod 2)) = 0 :=
          ZMod.intCast_eq_zero_iff_even.mpr (Int.even_iff.mpr (by omega))
        simpa only [Int.cast_add, Int.cast_one, hzero, zero_add] using U_eval_one (ZMod 2) (j : ℤ)
      · have hj' : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) + 1 := by omega
        obtain ⟨e, v, hv, heq⟩ := ih (j / 2) (by omega)
        refine ⟨e + 1, traceT z (((j / 2 : ℕ) : ℤ) + 1) * v, ?_, ?_⟩
        · rw [map_mul, hT, hv, one_mul]
        · rw [hj', trace_u_double, heq, pow_succ]
          ring
  -- Use the symmetric shift around half the index in both parity cases.
  let m := r / 2
  have hm : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by
    have : 1 ≤ m := by dsimp [m]; omega
    omega
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℕ, (traceT z r).re - 1 =
      (2 * (z ^ 2 - 1) * traceU z p * traceU z q).re := by
    by_cases hp : r % 2 = 0
    · have h := trace_t_diff z (m : ℤ) m
      rw [show (m : ℤ) + (m : ℤ) = (r : ℤ) by dsimp [m]; omega, sub_self, hm] at h
      refine ⟨m - 1, m - 1, ?_⟩
      simpa [traceT] using congrArg Zsqrtd.re h
    · have h := trace_t_diff z ((m : ℤ) + 1) m
      rw [show (m : ℤ) + 1 + (m : ℤ) = (r : ℤ) by dsimp [m]; omega,
        show (m : ℤ) + 1 - (m : ℤ) = 1 by omega, add_sub_cancel_right, hm] at h
      refine ⟨m, m - 1, ?_⟩
      simpa [traceT, z] using congrArg Zsqrtd.re h
  obtain ⟨e, a, ha, hea⟩ := hU p
  obtain ⟨f, b, hb, heb⟩ := hU q
  let w := a * b
  have hred : red w = 1 := by simp [w, ha, hb]
  have hw : Odd (w.re + 2 * w.im) := by
    have hodd : Odd w.re := ZMod.intCast_eq_one_iff_odd.mp ((red_apply w).symm.trans hred)
    obtain ⟨l, hl⟩ := hodd
    exact ⟨l + w.im, by omega⟩
  have hwne : w.re + 2 * w.im ≠ 0 := by
    intro h
    rw [h] at hw
    exact Int.not_odd_zero hw
  have hscaled : 2 * (z ^ 2 - 1) * traceU z p * traceU z q =
      (((2 : ℤ) ^ (e + f) * 2 : ℤ) : Zsqrtd (-N)) * ((z ^ 2 - 1) * w) := by
    simp only [hea, heb, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add, w]
    ring
  have hcoeff : ((z ^ 2 - 1) * w).re = -N * (w.re + 2 * w.im) := by
    simp [z, pow_two]
    ring
  rw [hscaled, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at hpq
  simp only [mul_zero, zero_mul, add_zero, hcoeff] at hpq
  let k : ℤ := -((2 : ℤ) ^ (e + f) * (w.re + 2 * w.im))
  refine ⟨k, ?_, ?_⟩
  · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hwne)
  · rw [hpq]
    dsimp only [k]
    ring

theorem trace_ne {N : ℤ} (hn : 1 < N) (he : Even N) (r : ℕ) (hr : 1 < r) :
    ((Polynomial.Chebyshev.T ℂ (r : ℤ)).eval (1 + Complex.I * (Real.sqrt (N : ℝ) : ℂ))).re ^ 2 ≠ 1 := by
  let z : Zsqrtd (-N) := ⟨1, 1⟩
  let s := Real.sqrt (N : ℝ)
  let β : ℂ := Complex.I * (s : ℂ)
  have hN0 : 0 ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hs : s * s = (N : ℝ) := Real.mul_self_sqrt hN0
  have hβ : β * β = ((-N : ℤ) : ℂ) := by
    calc
      β * β = Complex.I * Complex.I * ((s : ℂ) * (s : ℂ)) := by
        dsimp only [β]
        ring
      _ = ((-N : ℤ) : ℂ) := by
        rw [Complex.I_mul_I, ← Complex.ofReal_mul, hs, Int.cast_neg, Complex.ofReal_intCast,
          neg_one_mul]
  let toComplex : Zsqrtd (-N) →+* ℂ := Zsqrtd.lift ⟨β, hβ⟩
  have hzmap : toComplex z = 1 + Complex.I * (Real.sqrt (N : ℝ) : ℂ) := by
    simp [toComplex, z, β, s]
  have hmap (v : Zsqrtd (-N)) : (toComplex v).re = (v.re : ℝ) := by
    simp [toComplex, β, Complex.mul_re]
  change (traceT (1 + Complex.I * (Real.sqrt (N : ℝ) : ℂ)) r).re ^ 2 ≠ 1
  rw [← hzmap, ← traceT_map, hmap]
  intro hsquare
  have hi : (traceT z r).re ^ 2 = 1 := by exact_mod_cast hsquare
  obtain ⟨k, hk, hdiff⟩ := trace_int_diff he r hr
  change (traceT z r).re - 1 = 2 * N * k at hdiff
  have hprod : ((traceT z r).re - 1) * ((traceT z r).re + 1) = 0 := by
    linear_combination hi
  rcases mul_eq_zero.mp hprod with h | h
  · exact mul_ne_zero (by omega : (2 * N : ℤ) ≠ 0) hk (hdiff.symm.trans h)
  · have hnk : N * k = -1 := by
      rw [mul_assoc] at hdiff
      omega
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · have hbound := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ N by omega)
      rw [mul_neg_one] at hbound
      omega
    · have hbound := mul_pos (show 0 < N by omega) hpos
      omega

noncomputable section
namespace BothPlaces
open PathBlocks
variable {x : ℤ} {e f : ℝ}

lemma places_exist (hx : 4 ≤ x) : ∃ e f, Places x e f := by
  have hx' : (4:ℝ) ≤ x := by exact_mod_cast hx
  let y := Real.sqrt ((x:ℝ)^2-4)
  have hy : y^2=(x:ℝ)^2-4 := Real.sq_sqrt (by nlinarith)
  have hpos : 0 ≤ y := Real.sqrt_nonneg _
  have hl : (x:ℝ)-1 < y := by nlinarith
  have hu : y < x := by nlinarith
  exact ⟨((x:ℝ)+y)/2, ((x:ℝ)-y)/2, by constructor <;> nlinarith⟩

lemma eval_side (ht : e+f=x) (hn : e*f=1) (m : ℕ) :
    (s x m : ℝ)-f*s x (m-1) = e^m := by
  induction m with
  | zero => norm_num [s, Polynomial.Chebyshev.S_neg_one]
  | succ m hm =>
    rw [Nat.cast_succ,add_sub_cancel_right,step]
    push_cast
    rw [pow_succ, ← hm, ← ht]
    linear_combination (s x (m-1) : ℝ)*hn

lemma eval_right (ht : e+f=x) (hn : e*f=1) (j : ℕ) :
    (e-1)*e^j*(right x j : ℝ) = e^(2*j+1)-1 := by
  have h₁ := eval_side ht hn j
  have h₂ := eval_side (show f+e=x by rw [add_comm,ht]) (show f*e=1 by rw [mul_comm,hn]) j
  have h₃ : e^j*f^j = 1 := by rw [← mul_pow,hn,one_pow]
  unfold right
  push_cast
  rw [pow_succ,pow_mul',pow_two]
  linear_combination e^j*e*h₁ - e^j*h₂ + e^j*(s x (j-1) : ℝ)*hn - h₃

lemma pell (ht : e+f=x) (hn : e*f=1) {z : ℤ} {t : ℕ}
    (hz : right x (2*(t:ℤ)) = z^2) :
    (2*e^(4*t+1)-1)^2 - D (2*e-1) * ((z:ℝ)*e^(3*t))^2 = 1 := by
  have h := eval_right ht hn (2*t)
  rw [show 2*(2*t)+1=4*t+1 by omega] at h
  rw [show ((2*t:ℕ):ℤ) = 2*(t:ℤ) by push_cast; rfl, hz,Int.cast_pow] at h
  unfold D
  simp only [pow_succ,pow_mul'] at h ⊢
  linear_combination -4*e*(e^t)^4*h

theorem right_even {x : ℤ} (hx : 4 ≤ x) (hxe : Even x) (t : ℕ) (ht : 0 < t) :
    ¬ IsSquare (right x (2*(t:ℤ))) := by
  obtain ⟨e,f,hp⟩ := places_exist hx
  rintro ⟨b,hb⟩
  let z := |b|
  have hz : right x (2*(t:ℤ)) = z^2 := by unfold z; rw [sq_abs,pow_two,hb]
  have hz0 : 0 ≤ (z:ℝ) := by unfold z; positivity
  have he : 1 < e := by linarith [hp.big]
  have hs := pow_lt_pow_right₀ he (show 1 < 4*t+1 by omega)
  rw [pow_one] at hs
  have ha : 1 ≤ 2*e^(4*t+1)-1 := by linarith
  have hb0 : 0 ≤ (z:ℝ)*e^(3*t) := by positivity
  have pa := ((P.two e f).mul hp ((P.base e f).pow hp (4*t+1))).sub (P.one e f)
  have pb := (P.const e f z).mul hp ((P.base e f).pow hp (3*t))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*e^(4*t+1)-1)
  obtain ⟨r,hr,hc⟩ := descend hp n hn ha hb0 pa pb (pell hp.trace hp.norm hz)
    (pell (show f+e=x by rw [add_comm,hp.trace]) (show f*e=1 by rw [mul_comm,hp.norm]) hz)
  have hr' := hr.1
  have hc' := hc.1
  have hr2 : 1 < r := by
    by_contra! h
    interval_cases r <;> simp [tr] at hr' <;> linarith
  let N := x-2
  have hn1 : 1 < N := by unfold N; omega
  have hne : Even N := hxe.sub (by decide : Even (2:ℤ))
  have hy : (Real.sqrt (N:ℝ))^2 = e+f-2 := by
    rw [Real.sq_sqrt (by exact_mod_cast (show 0 ≤ N by omega)),hp.trace]
    simp [N]
  have hl := SpectralPair.link hp.norm hy r
  unfold tr at hr' hc'
  rw [hr',hc'] at hl
  have hprod : e^(4*t+1) * f^(4*t+1) = 1 := by rw [← mul_pow,hp.norm,one_pow]
  apply trace_ne hn1 hne r hr2
  unfold SpectralPair.ct at hl
  linear_combination hl/4 + hprod
end BothPlaces
end

-- In finish the index bound is used only for 1 < d + 1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a34df97583fa7e826679eb59586d1d94e2107535/proofs/arxiv-2603.17434.R1.H2.R2.H4.lean (via LTS Wiki)
-- Credit: @Qwert-ly

namespace LucasExclusion

/- Let u + v = x, uv = 1, a = u², b = v². If S_d(a+b) = z², then
   X = a^(d+1), Y = u^d z solve X² - (a²-1)Y² = 1 in ℤ[u].
   Reducing simultaneously at u and v identifies X with the first
   coefficient of a Pell power. Its norm is 1. The recurrences below
   show that only powers 0 and 1 can have this norm. -/

-- The Pell powers of a + √(a² - 1), recorded as two coefficients.
private def p (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 => (a * (p a n).1 + (a^2-1) * (p a n).2, (p a n).1 + a * (p a n).2)

private theorem pell (a : ℝ) (n : ℕ) :
    (p a n).1 ^ 2 - (a^2-1) * (p a n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    simp only [p]
    linear_combination ih

private theorem padd (a : ℝ) (m n : ℕ) :
    p a (m+n) = ((p a m).1 * (p a n).1 + (a^2-1) * (p a m).2 * (p a n).2,
      (p a m).1 * (p a n).2 + (p a m).2 * (p a n).1) := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    change p a ((m+n)+1) = _
    rw [p, ih]
    simp only [p]
    apply Prod.ext <;> dsimp <;> ring

private theorem psub (a : ℝ) {m n d : ℕ} (h : m = d+n) :
    p a d = ((p a m).1 * (p a n).1 - (a^2-1) * (p a m).2 * (p a n).2,
      (p a m).2 * (p a n).1 - (p a m).1 * (p a n).2) := by
  rw [h, padd]
  apply Prod.ext <;> dsimp
  · linear_combination -(p a d).1 * pell a n
  · linear_combination -(p a d).2 * pell a n

-- Products across the two real embeddings. The cross term has coefficient -D.
private def q (D : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | n+2 => (2 * (q D (n+1)).1 - 2*D * (q D (n+1)).2 - (q D n).1,
      2 * (q D (n+1)).2 + 2 * (q D (n+1)).1 - (q D n).2)

private def A (D : ℤ) (n : ℕ) := (q D n).1
private def B (D : ℤ) (n : ℕ) := (q D n).2

private theorem prod_formula {a b : ℝ} {D : ℤ}
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) {m n d : ℕ} (h : m = d+n) :
    (p a (m+n)).1 * (p b (m+n)).1 + (p a d).1 * (p b d).1 =
      2*((p a m).1 * (p b m).1)*((p a n).1 * (p b n).1) -
      2*D*((p a m).2 * (p b m).2)*((p a n).2 * (p b n).2) ∧
    (p a (m+n)).2 * (p b (m+n)).2 + (p a d).2 * (p b d).2 =
      2*((p a m).2 * (p b m).2)*((p a n).1 * (p b n).1) +
      2*((p a m).1 * (p b m).1)*((p a n).2 * (p b n).2) := by
  rw [padd, padd b, psub a h, psub b h, hD]
  constructor <;> dsimp <;> ring

private theorem q_eval {a b : ℝ} {D : ℤ} (hab : a*b = 1)
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) (n : ℕ) :
    (A D n : ℝ) = (p a n).1 * (p b n).1 ∧
    (B D n : ℝ) = (p a n).2 * (p b n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, B, q, p]
  | one => simp [A, B, q, p, hab]
  | more n h k =>
    have hh := prod_formula hD (show n+1 = n+1 by rfl)
    have h1 (c : ℝ) : p c 1 = (c,1) := by simp [p]
    rw [h1 a, h1 b] at hh
    simp only [hab, mul_one] at hh
    unfold A B at h k ⊢
    simp only [q]
    push_cast
    rw [h.1, h.2, k.1, k.2]
    constructor <;> linarith only [hh.1, hh.2]

private structure Laws (D : ℤ) : Prop where
  dbl : ∀ n, A D (2*n) = 2*(A D n)^2 - 2*D*(B D n)^2 - 1
  snd : ∀ n, B D (2*n) = 4 * A D n * B D n
  adj : ∀ m n, (m = n+1 ∨ n = m+1) →
    A D (m+n) = 2*A D m*A D n - 2*D*B D m*B D n - 1

private theorem laws {a b : ℝ} {D : ℤ} (hab : a*b = 1)
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) : Laws D := by
  have aux (m n d : ℕ) (h : m = d+n) :
      A D (m+n) + A D d = 2*A D m*A D n - 2*D*B D m*B D n ∧
      B D (m+n) + B D d = 2*B D m*A D n + 2*A D m*B D n := by
    have hh := prod_formula hD h
    simp only [fun i => (q_eval hab hD i).1.symm, fun i => (q_eval hab hD i).2.symm] at hh
    exact_mod_cast hh
  have a0 : A D 0 = 1 := rfl
  have a1 : A D 1 = 1 := rfl
  have b0 : B D 0 = 0 := rfl
  constructor
  · intro n
    have hh := (aux n n 0 (by omega)).1
    rw [a0] at hh
    rw [two_mul]
    linarith
  · intro n
    have hh := (aux n n 0 (by omega)).2
    rw [b0] at hh
    rw [two_mul]
    linarith
  · intro m n h
    rcases h with h | h
    · have hh := (aux m n 1 (by omega)).1
      rw [a1] at hh
      linarith
    · have hh := (aux n m 1 (by omega)).1
      rw [a1, add_comm n m] at hh
      linarith

-- Basic congruences from the linear recurrence.
private theorem basic (D : ℤ) (n : ℕ) :
    2*D ∣ A D n - 1 ∧ B D n % 2 = (n : ℤ) % 2 ∧
    (n % 2 = 1 → 4*D ∣ A D n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, B, q]
  | one => simp [A, B, q]
  | more n h k =>
    have hA : A D (n+2) = 2*A D (n+1) - 2*D*B D (n+1) - A D n := by
      simp only [A, B, q]
    have hB : B D (n+2) = 2*B D (n+1) + 2*A D (n+1) - B D n := by
      simp only [A, B, q]
    obtain ⟨u, hu⟩ := h.1
    obtain ⟨v, hv⟩ := k.1
    rw [hA, hB]
    refine ⟨⟨2*v - B D (n+1) - u, ?_⟩, by have := h.2.1; omega, ?_⟩
    · linear_combination 2*hv - hu
    · intro hn
      obtain ⟨w, hw⟩ := h.2.2 (by omega)
      obtain ⟨z, hz⟩ : (2 : ℤ) ∣ B D (n+1) := by have := k.2.1; omega
      refine ⟨v - z - w, ?_⟩
      rw [hz]
      linear_combination 2*hv - hw

-- For n = 2*r*m with m odd and r a power of two, keep the exact
-- power of two in A(n)-1 and in A(2n±1)-1 after removing D.
-- The neighboring odd indices are needed for the next doubling.
private def Sharp (D : ℤ) (n : ℕ) (r : ℤ) : Prop :=
  (∃ k : ℤ, Odd k ∧ A D n = 1 + 2*D*r^2*k) ∧
  (∃ l : ℤ, B D n = 4*r^2*l) ∧
  ∀ j : ℕ, (j = 2*n+1 ∨ 2*n = j+1) →
    ∃ k : ℤ, Odd k ∧ A D j = 1 + 4*D*r*k

private theorem sharp_start {D : ℤ} (L : Laws D) (m : ℕ) (hm : m%2 = 1) :
    Sharp D (2*m) 1 := by
  obtain ⟨u, hu⟩ := (basic D m).2.2 hm
  have hb := (basic D m).2.1
  have ho : Odd (B D m) := Int.odd_iff.mpr (by omega)
  have ha : A D m = 1 + 4*D*u := by omega
  let k := 8*u + 16*D*u^2 - (B D m)^2
  have hk : Odd k := by
    have := Int.odd_iff.mp (ho.pow (n := 2))
    apply Int.odd_iff.mpr
    dsimp [k]
    rw [mul_assoc (16 : ℤ)]
    omega
  have he : A D (2*m) = 1 + 2*D*1^2*k := by
    rw [L.dbl, ha]
    dsimp [k]
    ring
  refine ⟨⟨k, hk, he⟩, ⟨A D m * B D m, by rw [L.snd]; ring⟩, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ : ∃ i : ℕ, (2*m = i+1 ∨ i = 2*m+1) ∧ j = 2*m+i :=
    ⟨j-2*m, by omega, by omega⟩
  obtain ⟨v, hv⟩ := (basic D i).2.2 (by omega)
  have hav : A D i = 1 + 4*D*v := by omega
  refine ⟨k + 2*(v + 2*D*k*v - A D m * B D m * B D i), ?_, ?_⟩
  · have := Int.odd_iff.mp hk
    apply Int.odd_iff.mpr
    omega
  · rw [hji, L.adj _ _ hi, he, hav, L.snd]
    ring

private theorem sharp_step {D r : ℤ} (L : Laws D) (hD : Even D)
    {n : ℕ} (h : Sharp D n r) : Sharp D (2*n) (2*r) := by
  obtain ⟨⟨k, hk, ha⟩, ⟨l, hb⟩, hn⟩ := h
  let t := k + D*r^2*k^2 - 4*r^2*l^2
  have ht : Odd t := by
    obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp hD
    have := Int.odd_iff.mp hk
    apply Int.odd_iff.mpr
    dsimp [t]
    rw [hu, mul_assoc (2 : ℤ), mul_assoc (2 : ℤ), mul_assoc (4 : ℤ)]
    omega
  have he : A D (2*n) = 1 + 2*D*(2*r)^2*t := by
    rw [L.dbl, ha, hb]
    dsimp [t]
    ring
  have hf : B D (2*n) = 4*(2*r)^2*(A D n*l) := by
    rw [L.snd, hb]
    ring
  refine ⟨⟨t, ht, he⟩, ⟨_, hf⟩, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ : ∃ i : ℕ, (2*n = i+1 ∨ i = 2*n+1) ∧ j = 2*n+i :=
    ⟨j-2*n, by omega, by omega⟩
  obtain ⟨v, hv, hav⟩ := hn i (by omega)
  refine ⟨v + 2*(r*t + 4*D*r^2*t*v - 2*r*A D n*l*B D i), ?_, ?_⟩
  · have := Int.odd_iff.mp hv
    apply Int.odd_iff.mpr
    omega
  · rw [hji, L.adj _ _ hi, he, hav, hf]
    ring

private theorem sharp_even {D : ℤ} (L : Laws D) (hD : Even D)
    (m : ℕ) (hm : 0 < m) : ∃ r : ℤ, 0 < r ∧ Sharp D (2*m) r := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp he
      obtain ⟨r, hr, hs⟩ := ih u (by omega) (by omega)
      rw [hu]
      exact ⟨2*r, by omega, sharp_step L hD hs⟩
    · exact ⟨1, by decide, sharp_start L m (Nat.odd_iff.mp ho)⟩

private theorem norm_ne {D : ℤ} (L : Laws D) (hD : Even D) (hd : 0 < D)
    (n : ℕ) (hn : 2 ≤ n) : A D n ≠ 1 := by
  intro h
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
    obtain ⟨r, hr, ⟨k, hk, ha⟩, _⟩ := sharp_even L hD m (by omega)
    have hz : 2*D*r^2*k = 0 := by omega
    have h0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have := Int.odd_iff.mp hk
    omega
  · have := Nat.odd_iff.mp ho
    obtain ⟨m, hm, hj⟩ : ∃ m : ℕ, 0 < m ∧ (n = 2*(2*m)+1 ∨ 2*(2*m) = n+1) :=
      ⟨(n+1)/4, by omega, by omega⟩
    obtain ⟨r, hr, _, _, hs⟩ := sharp_even L hD m hm
    obtain ⟨k, hk, ha⟩ := hs n hj
    have hz : 4*D*r*k = 0 := by omega
    have h0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have := Int.odd_iff.mp hk
    omega

-- Elements of the quadratic order, with both embeddings kept together.
private def Rep (u v X X' : ℝ) : Prop :=
  ∃ m n : ℤ, X = m + n*u ∧ X' = m + n*v

private theorem constRep (u v : ℝ) (m : ℤ) : Rep u v m m :=
  ⟨m, 0, by simp, by simp⟩

private theorem subRep {u v X X' Y Y' : ℝ} (h : Rep u v X X') (k : Rep u v Y Y') :
    Rep u v (X-Y) (X'-Y') := by
  obtain ⟨m, n, rfl, rfl⟩ := h
  obtain ⟨i, j, rfl, rfl⟩ := k
  exact ⟨m-i, n-j, by push_cast; ring, by push_cast; ring⟩

private theorem mulRep {u v X X' Y Y' : ℝ} {x : ℤ} (hs : u+v = x) (hp : u*v = 1)
    (h : Rep u v X X') (k : Rep u v Y Y') : Rep u v (X*Y) (X'*Y') := by
  obtain ⟨m, n, rfl, rfl⟩ := h
  obtain ⟨i, j, rfl, rfl⟩ := k
  refine ⟨m*i - n*j, m*j+n*i+n*j*x, ?_, ?_⟩ <;> push_cast <;> rw [← hs] <;>
    linear_combination -(n : ℝ)*j*hp

private theorem powRep {u v X X' : ℝ} {x : ℤ} (hs : u+v = x) (hp : u*v = 1)
    (h : Rep u v X X') (n : ℕ) : Rep u v (X^n) (X'^n) := by
  induction n with
  | zero => simpa using constRep u v 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mulRep hs hp ih h

private theorem smallRep {u v X X' : ℝ} (hg : 3 ≤ u-v)
    (h : Rep u v X X') (hl : -3 < X-X') (hr : X-X' < 3) :
    ∃ m : ℤ, X = m ∧ X' = m := by
  obtain ⟨m, n, hm, hn⟩ := h
  have hz : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have h1 : (1 : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -n)
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ u-v)]
    · exact h
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ u-v)]
  exact ⟨m, by simpa [hz] using hm, by simpa [hz] using hn⟩

private theorem reduce_step {a X Y : ℝ} (ha : 2 ≤ a) (hx : 0 < X)
    (hy : 1 ≤ Y) (he : X^2 - (a^2-1)*Y^2 = 1) :
    0 < a*X - (a^2-1)*Y ∧ 0 ≤ a*Y-X ∧ a*X - (a^2-1)*Y ≤ X-1 := by
  have hd : 0 < a^2-1 := by nlinarith
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < Y := by linarith
  have h1 : X ≤ a*Y := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [show 1 ≤ Y^2 by nlinarith]
  have h2 : 0 < a*X - (a^2-1)*Y := by
    have hh : (a*X - (a^2-1)*Y)*(a*X + (a^2-1)*Y) = X^2 + (a^2-1) := by
      linear_combination (a^2-1)*he
    exact pos_of_mul_pos_left (by rw [hh]; positivity : 0 < (a*X - (a^2-1)*Y)*(a*X + (a^2-1)*Y))
      (by positivity : 0 ≤ a*X + (a^2-1)*Y)
  refine ⟨h2, sub_nonneg.mpr h1, ?_⟩
  have h3 : 1 ≤ (a+1)*Y-X := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ a-1)]

private theorem reduced_zero {u v a b X X' Y Y' : ℝ} (hg : 3 ≤ u-v) (hb : b^2 ≤ 1/2)
    (rx : Rep u v X X') (ry : Rep u v Y Y') (hx : 0 < X) (hy : 0 ≤ Y)
    (hy1 : Y < 1) (he : X^2 - (a^2-1)*Y^2 = 1)
    (he' : X'^2 - (b^2-1)*Y'^2 = 1) :
    X = 1 ∧ Y = 0 ∧ X' = 1 ∧ Y' = 0 := by
  have hy' : Y'^2 ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg Y'), sq_nonneg X']
  have hy2 : -2 < Y' ∧ Y' < 2 := by constructor <;> nlinarith
  obtain ⟨i, hi, hi'⟩ := smallRep hg ry (by linarith) (by linarith)
  have hi0 : 0 ≤ i := by exact_mod_cast (by linarith : 0 ≤ (i : ℝ))
  have hi1 : i < 1 := by exact_mod_cast (by linarith : (i : ℝ) < 1)
  have yz : Y = 0 := by simpa [show i = 0 by omega] using hi
  have yz' : Y' = 0 := by simpa [show i = 0 by omega] using hi'
  rw [yz] at he
  rw [yz'] at he'
  have xx : X = 1 := by nlinarith
  obtain ⟨j, hj, hj'⟩ := smallRep hg rx (by nlinarith) (by nlinarith)
  exact ⟨xx, yz, by linarith, yz'⟩

private theorem backward {a X Y : ℝ} (h : X^2 - (a^2-1)*Y^2 = 1) :
    (a*X - (a^2-1)*Y)^2 - (a^2-1)*(a*Y-X)^2 = 1 := by
  linear_combination h

private theorem recover {a X Y : ℝ} {n : ℕ}
    (h : p a n = (a*X - (a^2-1)*Y, a*Y-X)) : p a (n+1) = (X,Y) := by
  rw [p, h]
  apply Prod.ext <;> dsimp <;> ring

private theorem descent {u v a b : ℝ} {x : ℤ} (hs : u+v = x) (hp : u*v = 1)
    (hg : 3 ≤ u-v) (ha : 2 ≤ a) (hb : b^2 ≤ 1/2) (ra : Rep u v a b)
    (N : ℕ) {X X' Y Y' : ℝ}
    (rx : Rep u v X X') (ry : Rep u v Y Y') (hx : 0 < X) (hy : 0 ≤ Y)
    (he : X^2 - (a^2-1)*Y^2 = 1) (he' : X'^2 - (b^2-1)*Y'^2 = 1)
    (hN : X < N) : ∃ n, p a n = (X,Y) ∧ p b n = (X',Y') := by
  induction N generalizing X X' Y Y' with
  | zero => simp at hN; linarith
  | succ N ih =>
    rcases lt_or_ge Y 1 with h | h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := reduced_zero hg hb rx ry hx hy h he he'
      exact ⟨0, rfl, rfl⟩
    · obtain ⟨hx1, hy1, hlt⟩ := reduce_step ha hx h he
      have rd : Rep u v (a^2-1) (b^2-1) :=
        subRep (powRep hs hp ra 2) (by simpa using constRep u v 1)
      have rx1 := subRep (mulRep hs hp ra rx) (mulRep hs hp rd ry)
      have ry1 := subRep (mulRep hs hp ra ry) rx
      obtain ⟨n, hn, hn'⟩ := ih rx1 ry1 hx1 hy1 (backward he) (backward he')
        (by push_cast at hN; linarith)
      exact ⟨n+1, recover hn, recover hn'⟩

open Polynomial.Chebyshev

-- Multiplying the Chebyshev recurrence by the appropriate power removes
-- the inverse root from its coefficient.
private theorem lucas {a t : ℝ} (ht : t*a = a^2+1) (d : ℕ) :
    (a^2-1) * a^d * (S ℝ (d : ℤ)).eval t = (a^(d+1))^2 - 1 := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, S_one, Polynomial.eval_X, pow_one]
    linear_combination (a^2-1)*ht
  | more d h k =>
    have hr : (S ℝ ((d+2 : ℕ) : ℤ)).eval t =
        t * (S ℝ ((d+1 : ℕ) : ℤ)).eval t - (S ℝ (d : ℤ)).eval t := by
      push_cast
      rw [S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hr]
    simp only [pow_succ] at h k ⊢
    linear_combination (a^2+1)*k - a^2*h +
      (a^2-1)*a^d*a*(S ℝ ((d+1 : ℕ) : ℤ)).eval t * ht

private theorem square_pell {u t z : ℝ} (ht : t*u^2 = (u^2)^2+1) (d : ℕ)
    (hz : (S ℝ (d : ℤ)).eval t = z^2) :
    ((u^2)^(d+1))^2 - ((u^2)^2-1)*(u^d*z)^2 = 1 := by
  have h := lucas ht d
  rw [hz, pow_right_comm u 2 d] at h
  linear_combination -h

private theorem roots {x : ℤ} (hx : 4 ≤ x) :
    ∃ u v : ℝ, u+v = x ∧ u*v = 1 ∧ 3 ≤ u-v ∧ 2 ≤ u ∧ 0 < v ∧ v ≤ 1/2 := by
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  let w := Real.sqrt ((x : ℝ)^2-4)
  have hw : w^2 = (x : ℝ)^2-4 := Real.sq_sqrt (by nlinarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw3 : 3 ≤ w := by nlinarith
  have hwx : w < x := by nlinarith
  have hw1 : (x : ℝ) - 1 ≤ w := by nlinarith
  exact ⟨(x+w)/2, (x-w)/2, by ring, by nlinarith, by linarith, by linarith,
    by linarith, by linarith⟩

private theorem finish {x : ℤ} (hx : 4 ≤ x) (he : Even x) (d : ℕ) (hd : 1 ≤ d)
    (z : ℤ) (hz : (S ℤ (d : ℤ)).eval (x^2-2) = z*z) : False := by
  obtain ⟨u, v, hs, hp, hg, hu, hv, hv'⟩ := roots hx
  let a := u^2
  let b := v^2
  let t := x^2-2
  let D := t^2-4
  have hab : a*b = 1 := by dsimp [a,b]; rw [← mul_pow, hp, one_pow]
  have ht : (t : ℝ) = a+b := by
    dsimp [t, a, b]
    push_cast
    rw [← hs]
    linear_combination 2*hp
  have hD : (D : ℝ) = -(a^2-1)*(b^2-1) := by
    dsimp [D]
    push_cast
    rw [ht]
    linear_combination (a*b+3)*hab
  have heD : Even D := by
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    dsimp [D, t]
    rw [hk]
    exact ⟨8*k^4 - 8*k^2, by ring⟩
  have hdD : 0 < D := by
    have ht' : 14 ≤ t := by dsimp [t]; nlinarith
    dsimp [D]
    nlinarith
  have hzR : (S ℝ (d : ℤ)).eval (t : ℝ) = ((|z| : ℤ) : ℝ)^2 := by
    have hm := Polynomial.eval_map_apply (f := Int.castRingHom ℝ)
      (p := S ℤ (d : ℤ)) t
    rw [map_S] at hm
    change (S ℝ (d : ℤ)).eval (t : ℝ) = (((S ℤ (d : ℤ)).eval t : ℤ) : ℝ) at hm
    rw [hm, show (S ℤ (d : ℤ)).eval t = z*z from hz]
    push_cast
    rw [sq_abs, sq]
  have ha : 2 ≤ a := by dsimp [a]; nlinarith
  have hb : b^2 ≤ 1/2 := by
    have h : b ≤ 1/4 := by dsimp [b]; nlinarith
    have : 0 ≤ b := sq_nonneg _
    nlinarith
  have ru : Rep u v u v := ⟨0, 1, by simp, by simp⟩
  have ra : Rep u v a b := powRep hs hp ru 2
  have rx := powRep hs hp ra (d+1)
  have ry := mulRep hs hp (powRep hs hp ru d) (constRep u v |z|)
  have h1 := square_pell (u := u) (t := (t : ℝ)) (by
    change (t : ℝ)*a = a^2+1
    rw [ht]
    linarith) d hzR
  have h2 := square_pell (u := v) (t := (t : ℝ)) (by
    change (t : ℝ)*b = b^2+1
    rw [ht]
    linarith) d hzR
  obtain ⟨N, hN⟩ := exists_nat_gt (a^(d+1))
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨n, hn, hn'⟩ := descent hs hp hg ha hb ra N rx ry (by positivity)
    (by positivity) h1 h2 hN
  have hnorm : A D n = 1 := by
    have hh := (q_eval hab hD n).1
    rw [hn, hn'] at hh
    change (A D n : ℝ) = a^(d+1)*b^(d+1) at hh
    rw [← mul_pow, hab, one_pow] at hh
    exact_mod_cast hh
  have hbig : a < a^(d+1) := by
    simpa using (pow_lt_pow_right₀ (by linarith : 1 < a) (by omega : 1 < d+1))
  refine norm_ne (laws hab hD) heD hdD n ?_ hnorm
  by_contra! h
  have hh := congrArg Prod.fst hn
  interval_cases n <;> simp [p] at hh <;> linarith

end LucasExclusion

private theorem no_right {x : ℤ} (hx : 4 ≤ x) (hxe : Even x) (m : ℕ) (hm : 5 ≤ m) :
    ¬ IsSquare ((S ℤ ((m:ℤ)+1)).eval x + (S ℤ (m:ℤ)).eval x) := by
  intro hs
  have hr : IsSquare (PathBlocks.right x ((m:ℤ)+1)) := by
    simpa only [PathBlocks.right, PathBlocks.s, add_sub_cancel_right] using hs
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    rw [show (m:ℤ)+1 = 2*(k:ℤ)+1 by omega] at hr
    exact PathBlocks.reduce hx hxe (BothPlaces.right_even hx hxe) k (by omega) hr
  · obtain ⟨k, hk⟩ := ho
    rw [show (m:ℤ)+1 = 2*((k+1:ℕ):ℤ) by omega] at hr
    exact BothPlaces.right_even hx hxe (k+1) (by omega) hr

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1.H2 := by
  constructor
  · intro u m hu hm z hz
    change (S ℤ ((m:ℤ)+1)).eval (2*(u:ℤ)) + (S ℤ (m:ℤ)).eval (2*(u:ℤ)) = z^2 at hz
    exact no_right (by omega : (4 : ℤ) ≤ 2*u) (even_two_mul _) m hm
      ⟨z, by rw [hz, pow_two]⟩
  · intro u m hu hm z hz
    change (S ℤ (m:ℤ)).eval ((2*(u:ℤ))^2-2) = z^2 at hz
    rw [pow_two z] at hz
    exact LucasExclusion.finish (by omega : (4 : ℤ) ≤ 2*u) (even_two_mul _) m (by omega) z hz
