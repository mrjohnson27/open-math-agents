import OMAReductions.R_arxiv_2603_17434_R1_H2_R2

-- Step arxiv-2603.17434.R1.H2.R2.H2: hypothesis H2 of reduction arxiv-2603.17434.R1.H2.R2
-- Credit: @Aranduil
-- H2 := ∀ (x : ℕ) (i : ℕ), 3 ≤ x → 5 ≤ i → Odd i →     ((x : ℤ)%8 = 2 ∨ (x : ℤ)%8 = 4 ∨ i%4 = 3) → ¬ IsSquare (((S ℤ ((i : ℕ) : ℤ)).eval (x : ℤ) : ℤ) + 1)

-- The following stronger odd-index exclusion is reused from a sibling branch.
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

lemma blocks (x : ℤ) (m : ℕ) :
    s x (2*m+1) + 1 = left x m * right x (m+1) := by
  have he := glue x ((m:ℤ)+1) m
  rw [add_sub_cancel_right, show (m:ℤ)+1+m = 2*m+1 by ring, step x m] at he
  unfold left right
  rw [add_sub_cancel_right, step x m, he]
  linear_combination -(cas x m)

lemma cop (x : ℤ) (m : ℕ) : IsCoprime (left x m) (right x (m+1)) := by
  have h : IsCoprime (left x m) (s x m) := by
    refine ⟨-s x (m-1), s x m + (1-x)*s x (m-1), ?_⟩
    unfold left
    linear_combination cas x m
  have hx : IsCoprime (left x m) x := by
    have hd : x ∣ left x m ^ 2 - 1 := by
      have he : x ∣ s x m * s x (m-1) := by
        clear h
        induction m with
        | zero => simp [s, S_neg_one]
        | succ j ih =>
          push_cast
          rw [add_sub_cancel_right, step]
          obtain ⟨w, hw⟩ := ih
          exact ⟨s x j ^ 2 - w, by linear_combination -hw⟩
      obtain ⟨w, hw⟩ := he
      refine ⟨(x-2)*w, ?_⟩
      unfold left
      linear_combination cas x m + (x-2)*hw
    obtain ⟨w, hw⟩ := hd
    exact ⟨left x m, -w, by linear_combination hw⟩
  obtain ⟨a, b, hab⟩ := hx.mul_right h
  refine ⟨a-b,b,?_⟩
  have hplus : right x (m+1) = left x m + x*s x m := by
    unfold left right
    rw [add_sub_cancel_right, step]
    ring
  rw [hplus]
  linear_combination hab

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

theorem joint {x b : ℤ} (hx : 3 ≤ x) (m : ℕ) (he : s x (2*m+1) = b^2-1) :
    IsSquare (left x m) ∧ IsSquare (right x (m+1)) := by
  have hf := blocks x m
  rw [he, sub_add_cancel] at hf
  have ha := grow hx m
  have hb := grow hx (m+1)
  push_cast at hb
  constructor
  · exact split (by unfold left; omega) (cop x m).symm (by rw [mul_comm, hf])
  · exact split (by unfold right; omega) (cop x m) hf.symm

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

namespace OMA.OddChebyshev

open Polynomial.Chebyshev

def seq (x : ℤ) (n : ℤ) : ℤ := (S ℤ n).eval x

private def companion (x n : ℤ) : ℤ := (C ℤ n).eval x

private def diff (x n : ℤ) : ℤ := seq x n - seq x (n - 1)

private theorem seq_rec (x n : ℤ) :
    seq x (n + 1) = x * seq x n - seq x (n - 1) := by
  simpa [seq] using congrArg (fun p : Polynomial ℤ => p.eval x) (S_add_one ℤ n)

private theorem companion_rec (x n : ℤ) :
    companion x (n + 1) = x * companion x n - companion x (n - 1) := by
  simpa [companion] using congrArg (fun p : Polynomial ℤ => p.eval x) (C_add_one ℤ n)

private theorem seq_pair (x n : ℤ) (j : ℕ) :
    seq x (n + j) + seq x (n - j) = companion x j * seq x n := by
  induction j using Nat.twoStepInduction with
  | zero => simp [companion, two_mul]
  | one =>
    simp only [Nat.cast_one, companion, C_one, Polynomial.eval_X]
    linarith only [seq_rec x n]
  | more j h₀ h₁ =>
    have hp := seq_rec x (n + (j : ℤ) + 1)
    rw [show n + (j : ℤ) + 1 + 1 = n + ((j : ℤ) + 2) by ring,
      add_sub_cancel_right, show n + (j : ℤ) + 1 = n + ((j : ℤ) + 1) by ring] at hp
    have hm := seq_rec x (n - (j : ℤ) - 1)
    rw [sub_add_cancel, show n - (j : ℤ) - 1 = n - ((j : ℤ) + 1) by ring,
      show n - ((j : ℤ) + 1) - 1 = n - ((j : ℤ) + 2) by ring] at hm
    have hc := companion_rec x ((j : ℤ) + 1)
    rw [show (j : ℤ) + 1 + 1 = (j : ℤ) + 2 by ring, add_sub_cancel_right] at hc
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₁ ⊢
    linear_combination hp + hm - seq x n * hc + x * h₁ - h₀

private theorem companion_double (x n : ℤ) :
    companion x (2 * n) = companion x n ^ 2 - 2 := by
  have h := congrArg (fun p : Polynomial ℤ => p.eval x) (C_mul_C ℤ n n)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero,
    Polynomial.eval_ofNat] at h
  rw [show n + n = 2 * n by ring] at h
  change companion x n * companion x n = companion x (2 * n) + 2 at h
  linear_combination -h

private def dyad (x : ℤ) : ℕ → ℤ
  | 0 => x
  | e + 1 => dyad x e ^ 2 - 2

private theorem dyad_as_companion (x : ℤ) (e : ℕ) :
    dyad x e = companion x ((2 ^ e : ℕ) : ℤ) := by
  induction e with
  | zero => simp [dyad, companion]
  | succ e ih =>
    simp only [dyad, ih, pow_succ', Nat.cast_mul, Nat.cast_ofNat, companion_double]

private theorem dyad_bound {x : ℤ} (hx : 3 ≤ x) (e : ℕ) : 3 ≤ dyad x e := by
  induction e with
  | zero => exact hx
  | succ e ih =>
    change 3 ≤ dyad x e ^ 2 - 2
    nlinarith [sq_nonneg (dyad x e - 2)]

private theorem dyad_dvd (x : ℤ) (e : ℕ) : x - 1 ∣ dyad x (e + 1) + 1 := by
  induction e with
  | zero =>
    change x - 1 ∣ x ^ 2 - 2 + 1
    rw [show x ^ 2 - 2 + 1 = (x - 1) * (x + 1) by ring]
    exact dvd_mul_right _ _
  | succ e ih =>
    change x - 1 ∣ dyad x (e + 1) ^ 2 - 2 + 1
    rw [show dyad x (e + 1) ^ 2 - 2 + 1 =
      (dyad x (e + 1) + 1) * (dyad x (e + 1) - 1) by ring]
    exact dvd_mul_of_dvd_left ih _

private theorem dyad_odd {x : ℤ} (hx : Odd x) (e : ℕ) : Odd (dyad x e) := by
  induction e with
  | zero => exact hx
  | succ e ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨2 * u * (u + 1) - 1, ?_⟩
    simp only [dyad, hu]
    ring

-- The odd-square and quadratic-reciprocity arguments are adapted from @bigdegenenergy.
private theorem odd_square_mod_eight {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  have h := Int.odd_iff.mp ha
  have h8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h8 with h | h | h | h <;> norm_num [h]

private theorem dyad_eight {x : ℤ} (hx : Odd x) (e : ℕ) : dyad x (e+1) % 8 = 7 := by
  change (dyad x e ^ 2 - 2) % 8 = 7
  rw [Int.sub_emod, odd_square_mod_eight (dyad_odd hx e)]
  decide

private theorem odd_part (n : ℕ) (hn : 0 < n) : ∃ e t : ℕ, n = 2 ^ e * (2 * t + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp h
      obtain ⟨e, t, h⟩ := ih u (by omega) (by omega)
      exact ⟨e + 1, t, by rw [hu, h, pow_succ]; ring⟩
    · obtain ⟨t, ht⟩ := h
      exact ⟨0, t, by simpa [two_mul] using ht⟩

private theorem jacobi_neg_dvd_add_one {N m : ℕ} (hN : N % 8 = 7) (hm : 0 < m)
    (hd : m ∣ N + 1) : jacobiSym (-(m : ℤ)) N = -1 := by
  have hN4 : N % 4 = 3 := by omega
  have hNo : Odd N := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 N = 1 := by
    rw [jacobiSym.at_two hNo, ZMod.χ₈_nat_eq_if_mod_eight, hN]
    simp [show N % 2 ≠ 0 by omega]
  obtain ⟨e, t, ht⟩ := odd_part m hm
  let q := 2 * t + 1
  change m = 2 ^ e * q at ht
  have hqo : Odd q := ⟨t, by simp [q, two_mul]⟩
  have hq4 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqo)
  have hqd : (q : ℤ) ∣ (N : ℤ) + 1 := by
    exact_mod_cast ((show q ∣ m by rw [ht]; exact dvd_mul_left _ _).trans hd)
  have hmod : (N : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show (-1 : ℤ) - N = -((N : ℤ) + 1) by ring, dvd_neg]
    exact hqd
  have hswap : jacobiSym (N : ℤ) q = jacobiSym (-1) q := jacobiSym.mod_left' hmod
  have hJq : jacobiSym (q : ℤ) N = 1 := by
    rcases hq4 with h1 | h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hNo, hswap,
        jacobiSym.at_neg_one hqo, ZMod.χ₄_nat_one_mod_four h1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hN4, hswap,
        jacobiSym.at_neg_one hqo, ZMod.χ₄_nat_three_mod_four h3]
      decide
  have hJm : jacobiSym (m : ℤ) N = 1 := by
    rw [ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
      jacobiSym.pow_left, htwo, one_pow, one_mul, hJq]
  rw [jacobiSym.neg _ hNo, ZMod.χ₄_nat_three_mod_four hN4, hJm, mul_one]

private theorem negative_divisor_not_square {x : ℤ} (hx : 3 ≤ x) (hxo : Odd x)
    (e : ℕ) {a t : ℤ} (ha : 0 < a) (hd : a ∣ dyad x (e + 1) + 1)
    (hm : t ≡ -a [ZMOD dyad x (e + 1)]) : ¬ IsSquare t := by
  let N := (dyad x (e + 1)).natAbs
  let b := a.natAbs
  have hbound := dyad_bound hx (e + 1)
  have hN : (N : ℤ) = dyad x (e + 1) := Int.natAbs_of_nonneg (by omega)
  have hb : (b : ℤ) = a := Int.natAbs_of_nonneg ha.le
  have hN8 : N % 8 = 7 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, hN]
    exact dyad_eight hxo e
  have hb0 : 0 < b := by exact_mod_cast (show (0 : ℤ) < (b : ℤ) by omega)
  have hbd : b ∣ N + 1 := by
    have h : (b : ℤ) ∣ ((N + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, hb, hN]
      exact hd
    exact_mod_cast h
  have hj := jacobi_neg_dvd_add_one hN8 hb0 hbd
  have hm' : t % (N : ℤ) = (-(b : ℤ)) % (N : ℤ) := by
    rw [hN, hb]
    exact hm
  have hj' : jacobiSym t N = -1 := (jacobiSym.mod_left' hm').trans hj
  intro hs
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj' (hs.map (Int.castRingHom (ZMod N)))

private theorem seq_shift (x : ℤ) (e : ℕ) (n : ℤ) :
    seq x (n + (2 ^ (e + 2) : ℤ)) ≡ -seq x n [ZMOD dyad x (e + 1)] := by
  let d : ℕ := 2 ^ (e + 1)
  have hd : (2 ^ (e + 2) : ℤ) = (d : ℤ) + (d : ℤ) := by
    simp only [d, Nat.cast_pow, Nat.cast_ofNat]
    rw [show e + 2 = (e + 1) + 1 by omega, pow_succ]
    ring
  have hc : companion x (d : ℤ) = dyad x (e + 1) := (dyad_as_companion x (e + 1)).symm
  have h := seq_pair x (n + (d : ℤ)) d
  rw [show n + (d : ℤ) + (d : ℤ) = n + (2 ^ (e + 2) : ℤ) by rw [hd]; ring,
    add_sub_cancel_right, hc] at h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-seq x (n + (d : ℤ)), ?_⟩
  linear_combination -h

private theorem diff_shift (x : ℤ) (e : ℕ) (n : ℤ) :
    diff x (n + (2 ^ (e + 2) : ℤ)) ≡ -diff x n [ZMOD dyad x (e + 1)] := by
  have h := (seq_shift x e n).sub (seq_shift x e (n - 1))
  rw [show -seq x n - -seq x (n - 1) = -(seq x n - seq x (n - 1)) by ring] at h
  simpa only [diff, show n + (2 ^ (e + 2) : ℤ) - 1 = n - 1 + (2 ^ (e + 2) : ℤ) by ring]
    using h

private theorem diff_repeat (x : ℤ) (e : ℕ) (r : ℤ) (k : ℕ) :
    diff x (r + (k : ℤ) * (2 ^ (e + 2) : ℤ)) ≡
      (-1 : ℤ) ^ k * diff x r [ZMOD dyad x (e + 1)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + (k.succ : ℤ) * (2 ^ (e + 2) : ℤ) =
        r + (k : ℤ) * (2 ^ (e + 2) : ℤ) + (2 ^ (e + 2) : ℤ) by push_cast; ring,
      show (-1 : ℤ) ^ k.succ * diff x r = -((-1 : ℤ) ^ k * diff x r) by rw [pow_succ]; ring]
    exact (diff_shift x e _).trans ih.neg

private theorem even_step {x : ℤ} (hx : 3 ≤ x) (hxo : Odd x) (e : ℕ)
    {r : ℤ} {m k : ℕ} (hr : diff x r = 1 ∨ diff x r = x - 1)
    (hk : (m : ℤ) = r + (k : ℤ) * (2 ^ (e + 2) : ℤ))
    (hsq : IsSquare (diff x m)) : Even k := by
  rcases Nat.even_or_odd k with he | ho
  · exact he
  obtain ⟨u, hu⟩ := ho
  have hs : (-1 : ℤ) ^ k = -1 := by
    rw [hu, pow_add, pow_mul]
    norm_num
  have h := diff_repeat x e r k
  rw [← hk, hs, neg_one_mul] at h
  obtain ⟨ha, hd⟩ : 0 < diff x r ∧ diff x r ∣ dyad x (e + 1) + 1 := by
    rcases hr with hr | hr
    · rw [hr]
      exact ⟨by decide, one_dvd _⟩
    · rw [hr]
      exact ⟨by omega, dyad_dvd x e⟩
  exact (negative_divisor_not_square hx hxo e ha hd h hsq).elim

private theorem exclude_offsets {x : ℤ} (hx : 3 ≤ x) (hxo : Odd x)
    {m r s : ℕ} (hm : r < m) (hs : 0 < s)
    (hpos : diff x (r : ℤ) = 1 ∨ diff x (r : ℤ) = x - 1)
    (hneg : diff x (-(s : ℤ)) = 1 ∨ diff x (-(s : ℤ)) = x - 1)
    (hbase : (∃ k : ℕ, m = k * 4 + r) ∨ (∃ k : ℕ, m + s = k * 4))
    (hsq : IsSquare (diff x m)) : False := by
  -- The two index representatives persist modulo each successive power of two.
  have hall (e : ℕ) :
      (∃ k : ℕ, m = k * 2 ^ (e + 2) + r) ∨ (∃ k : ℕ, m + s = k * 2 ^ (e + 2)) := by
    induction e with
    | zero => exact hbase
    | succ e ih =>
      have hpow : (2 : ℕ) ^ (e.succ + 2) = 2 ^ (e + 2) * 2 := by
        rw [show e.succ + 2 = (e + 2) + 1 by omega, pow_succ]
      rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk' : (m : ℤ) = (r : ℤ) + (k : ℤ) * (2 ^ (e + 2) : ℤ) := by
          have hc := congrArg (fun j : ℕ => (j : ℤ)) hk
          push_cast at hc
          linarith only [hc]
        obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp (even_step hx hxo e hpos hk' hsq)
        exact Or.inl ⟨u, by rw [hk, hu, hpow]; ring⟩
      · have hk' : (m : ℤ) = -(s : ℤ) + (k : ℤ) * (2 ^ (e + 2) : ℤ) := by
          have hc := congrArg (fun j : ℕ => (j : ℤ)) hk
          push_cast at hc
          linarith only [hc]
        obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp (even_step hx hxo e hneg hk' hsq)
        exact Or.inr ⟨u, by rw [hk, hu, hpow]; ring⟩
  have hbig : m + s < 2 ^ (m + s + 2) :=
    (m + s).lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rcases hall (m + s) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd : 2 ^ (m + s + 2) ∣ m - r := by
      refine ⟨k, ?_⟩
      have hdiff : m - r = k * 2 ^ (m + s + 2) := by omega
      exact hdiff.trans (mul_comm _ _)
    have := Nat.le_of_dvd (by omega : 0 < m - r) hd
    omega
  · have hd : 2 ^ (m + s + 2) ∣ m + s := ⟨k, hk.trans (mul_comm _ _)⟩
    have := Nat.le_of_dvd (by omega : 0 < m + s) hd
    omega

private theorem offsets_mod_four {m r s k : ℕ} (hm : m = 2 * k + r) (hrs : r + s = 2) :
    (∃ j : ℕ, m = j * 4 + r) ∨ (∃ j : ℕ, m + s = j * 4) := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := even_iff_exists_two_mul.mp he
    exact Or.inl ⟨j, by omega⟩
  · obtain ⟨j, hj⟩ := ho
    exact Or.inr ⟨j + 1, by omega⟩

/-- At odd parameters the first factor of `S (2 * m + 1) + 1` excludes `m ≥ 2`. -/
theorem diff_not_square {x : ℤ} (hx : 3 ≤ x) (hxo : Odd x)
    {m : ℕ} (hm : 2 ≤ m) (hsq : IsSquare (seq x m - seq x ((m : ℤ) - 1))) : False := by
  change IsSquare (diff x m) at hsq
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    have hpos : diff x 0 = 1 := by simp [diff, seq]
    have hneg : diff x (-2) = x - 1 := by
      change (S ℤ (-2)).eval x - (S ℤ ((-2 : ℤ) - 1)).eval x = x - 1
      rw [show (-2 : ℤ) - 1 = -(1 : ℤ) - 2 by norm_num, S_neg_sub_two]
      simp; ring
    refine exclude_offsets hx hxo (r := 0) (s := 2) (by omega) (by decide)
      (Or.inl hpos) (Or.inr hneg) ?_ hsq
    exact offsets_mod_four (by simpa using hk) (by decide)
  · obtain ⟨k, hk⟩ := ho
    have hpos : diff x 1 = x - 1 := by simp [diff, seq]
    have hneg : diff x (-1) = 1 := by
      rw [diff, show (-1 : ℤ) - 1 = -2 by norm_num]
      simp [seq]
    exact exclude_offsets hx hxo (r := 1) (s := 1) (by omega) (by decide)
      (Or.inr hpos) (Or.inl hneg) (offsets_mod_four hk (by decide)) hsq

end OMA.OddChebyshev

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

namespace PathBlocks
lemma exclude_one {x : ℤ} (hx : 3 ≤ x) (hs : IsSquare (right x ((1:ℕ)+1))) : False := by
  have he : right x ((1:ℕ)+1) = x^2+x-1 := by
    norm_num [right, s, Polynomial.Chebyshev.S_two]
    ring
  rw [he] at hs
  obtain ⟨a,ha⟩ := hs
  have heq : |a|^2 = x^2+x-1 := by rw [sq_abs,pow_two,← ha]
  have hl : x < |a| := (sq_lt_sq₀ (by omega) (abs_nonneg _)).mp (by nlinarith)
  have hu : |a| < x+1 := (sq_lt_sq₀ (abs_nonneg _) (by omega)).mp (by nlinarith)
  omega

theorem exclude {x b : ℤ} (hx : 3 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    s x (2*(m:ℤ)+1) ≠ b^2-1 := by
  intro he
  obtain ⟨hL,hR⟩ := joint hx m he
  rcases eq_or_lt_of_le hm with h | h
  · subst m; exact exclude_one hx hR
  rcases Int.even_or_odd x with hxe | hxo
  · have hx4 : 4 ≤ x := by obtain ⟨k,hk⟩ := hxe; omega
    rcases Nat.even_or_odd m with heven | hodd
    · obtain ⟨k,hk⟩ := even_iff_exists_two_mul.mp heven
      rw [show (m:ℤ)+1=2*(k:ℤ)+1 by omega] at hR
      exact reduce hx4 hxe (BothPlaces.right_even hx4 hxe) k (by omega) hR
    · obtain ⟨k,hk⟩ := hodd
      rw [show (m:ℤ)+1=2*((k+1:ℕ):ℤ) by omega] at hR
      exact BothPlaces.right_even hx4 hxe (k+1) (by omega) hR
  · exact OMA.OddChebyshev.diff_not_square hx hxo h hL
end PathBlocks

-- The residue disjunction is unnecessary once all odd indices are covered.
theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R2.H2 := by
  rintro x i hx hi ⟨m, hm⟩ _ ⟨b, hb⟩
  have he : i = 2 * m + 1 := by omega
  rw [he] at hb
  push_cast at hb
  apply PathBlocks.exclude (x := (x : ℤ)) (b := b) (by omega) (m := m) (by omega)
  unfold PathBlocks.s
  rw [pow_two]
  exact eq_sub_of_add_eq hb
