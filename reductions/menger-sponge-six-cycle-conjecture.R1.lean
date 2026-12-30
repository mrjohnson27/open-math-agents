import OMAStatements.S_menger_sponge_six_cycle_conjecture
import Mathlib

-- Reduction menger-sponge-six-cycle-conjecture.R1
-- Credit: @thatoneguy006
-- Source: https://sci-layer.vercel.app/articles/three-fractal-inspired-collatz-maps
/-!
The six-cycle visits a branch of coefficient ≤ 7 four times and a branch
of coefficient > 16 only once. The frequency tests below are deliberately
one-sided and need no common rate. The constant 465 comes from branch 5.
Thanks to @SkylerIreland for the statement and @SirMacke for the warning
about fixed-depth descent on that branch.
-/
namespace OMA.R_menger_sponge_six_cycle_conjecture_R1
open OMA.S_menger_sponge_six_cycle_conjecture Finset

/-- On arbitrarily long prefixes, at most one third of the labels can expand. -/
def H1 : Prop := ∀ n : ℕ, 465 ≤ n → ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧
  3 * (∑ i ∈ range k, if 16 < a ⟨T^[i] n % 20, Nat.mod_lt _ (by decide)⟩
    then 1 else 0) ≤ k

/-- Eventually over one third of the labels have multiplier at most seven. -/
def H2 : Prop := ∀ n : ℕ, 465 ≤ n → ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
  k < 3 * (∑ i ∈ range k, if a ⟨T^[i] n % 20, Nat.mod_lt _ (by decide)⟩ ≤ 7
    then 1 else 0)

-- Split the first-hit table into small independent kernel certificates.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_1 (n : ℕ) (h : 1 ≤ n) (u : n < 30) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[7, 12, 11, 14, 11, 4, 6, 10, 17, 16, 11, 5, 10, 11, 1, 8, 13, 6, 8, 8, 7, 12, 8, 10, 5, 13, 6, 5, 11] : Array ℕ)[j.val]!
      T^[t] (j.val + 1) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-1, by omega⟩
  have e : j.val + 1 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_30 (n : ℕ) (h : 30 ≤ n) (u : n < 59) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[6, 9, 13, 10, 8, 13, 7, 12, 14, 8, 13, 8, 8, 9, 6, 11, 0, 7, 7, 5, 4, 6, 15, 5, 3, 8, 4, 6, 9] : Array ℕ)[j.val]!
      T^[t] (j.val + 30) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-30, by omega⟩
  have e : j.val + 30 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_59 (n : ℕ) (h : 59 ≤ n) (u : n < 88) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[7, 12, 12, 15, 8, 19, 9, 5, 11, 20, 7, 9, 10, 4, 7, 21, 14, 7, 13, 1, 6, 15, 4, 13, 13, 24, 17, 2, 8] : Array ℕ)[j.val]!
      T^[t] (j.val + 59) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-59, by omega⟩
  have e : j.val + 59 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_88 (n : ℕ) (h : 88 ≤ n) (u : n < 117) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[11, 14, 5, 13, 10, 3, 26, 26, 13, 8, 6, 5, 12, 9, 13, 8, 4, 7, 25, 14, 2, 21, 7, 10, 3, 4, 14, 6, 9] : Array ℕ)[j.val]!
      T^[t] (j.val + 88) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-88, by omega⟩
  have e : j.val + 88 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_117 (n : ℕ) (h : 117 ≤ n) (u : n < 146) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[14, 13, 14, 5, 5, 18, 3, 28, 20, 6, 7, 18, 12, 10, 6, 14, 13, 9, 7, 6, 18, 12, 11, 7, 5, 8, 6, 21, 23] : Array ℕ)[j.val]!
      T^[t] (j.val + 117) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-117, by omega⟩
  have e : j.val + 117 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_146 (n : ℕ) (h : 146 ≤ n) (u : n < 175) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[14, 22, 11, 14, 8, 9, 14, 15, 23, 10, 8, 4, 22, 7, 11, 6, 25, 4, 25, 11, 14, 5, 6, 12, 13, 13, 10, 15, 10] : Array ℕ)[j.val]!
      T^[t] (j.val + 146) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-146, by omega⟩
  have e : j.val + 146 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_175 (n : ℕ) (h : 175 ≤ n) (u : n < 204) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[15, 5, 10, 5, 6, 18, 6, 10, 21, 11, 26, 3, 14, 26, 16, 13, 12, 9, 6, 11, 7, 15, 22, 12, 9, 17, 3, 25, 13] : Array ℕ)[j.val]!
      T^[t] (j.val + 175) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-175, by omega⟩
  have e : j.val + 175 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_204 (n : ℕ) (h : 204 ≤ n) (u : n < 233) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[10, 24, 15, 22, 5, 7, 16, 8, 15, 19, 24, 16, 2, 15, 27, 14, 12, 15, 18, 10, 11, 17, 6, 16, 6, 12, 9, 7, 11] : Array ℕ)[j.val]!
      T^[t] (j.val + 204) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-204, by omega⟩
  have e : j.val + 204 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_233 (n : ℕ) (h : 233 ≤ n) (u : n < 262) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[8, 26, 9, 5, 21, 14, 4, 6, 7, 8, 26, 6, 28, 7, 8, 8, 14, 20, 18, 13, 9, 16, 7, 25, 14, 22, 4, 11, 8] : Array ℕ)[j.val]!
      T^[t] (j.val + 233) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-233, by omega⟩
  have e : j.val + 233 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_262 (n : ℕ) (h : 262 ≤ n) (u : n < 291) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[24, 11, 11, 8, 15, 19, 10, 19, 10, 14, 25, 15, 25, 8, 9, 6, 10, 3, 12, 22, 24, 14, 18, 5, 13, 10, 6, 26, 6] : Array ℕ)[j.val]!
      T^[t] (j.val + 262) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-262, by omega⟩
  have e : j.val + 262 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_291 (n : ℕ) (h : 291 ≤ n) (u : n < 320) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[9, 10, 9, 15, 26, 6, 15, 4, 8, 2, 16, 28, 14, 12, 11, 22, 9, 12, 18, 12, 9, 8, 5, 10, 15, 4, 5, 11, 8] : Array ℕ)[j.val]!
      T^[t] (j.val + 291) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-291, by omega⟩
  have e : j.val + 291 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_320 (n : ℕ) (h : 320 ≤ n) (u : n < 349) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[9, 26, 15, 3, 24, 11, 9, 9, 11, 11, 21, 22, 25, 14, 14, 14, 14, 12, 19, 9, 14, 14, 10, 13, 17, 10, 9, 26, 26] : Array ℕ)[j.val]!
      T^[t] (j.val + 320) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-320, by omega⟩
  have e : j.val + 320 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_349 (n : ℕ) (h : 349 ≤ n) (u : n < 378) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[14, 8, 7, 11, 11, 10, 17, 6, 16, 22, 10, 7, 19, 12, 9, 22, 9, 26, 11, 13, 14, 10, 6, 16, 12, 10, 5, 14, 7] : Array ℕ)[j.val]!
      T^[t] (j.val + 349) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-349, by omega⟩
  have e : j.val + 349 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_378 (n : ℕ) (h : 378 ≤ n) (u : n < 407) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[10, 10, 9, 17, 25, 8, 25, 9, 7, 3, 6, 11, 11, 8, 13, 13, 24, 23, 8, 17, 23, 23, 9, 13, 25, 11, 15, 21, 11] : Array ℕ)[j.val]!
      T^[t] (j.val + 378) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-378, by omega⟩
  have e : j.val + 378 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_407 (n : ℕ) (h : 407 ≤ n) (u : n < 436) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[6, 22, 16, 5, 14, 10, 13, 6, 10, 3, 23, 12, 27, 8, 23, 8, 23, 13, 28, 19, 10, 14, 8, 8, 12, 11, 25, 9, 20] : Array ℕ)[j.val]!
      T^[t] (j.val + 407) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-407, by omega⟩
  have e : j.val + 407 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma hits_436 (n : ℕ) (h : 436 ≤ n) (u : n < 465) : ∃ k, T^[k] n = 46 := by
  have hit : ∀ j : Fin 29,
      let t := (#[11, 25, 11, 15, 13, 3, 10, 16, 13, 8, 4, 10, 23, 5, 22, 24, 23, 16, 10, 15, 15, 20, 7, 8, 9, 18, 16, 10, 9] : Array ℕ)[j.val]!
      T^[t] (j.val + 436) = 46 := by decide +kernel
  let j : Fin 29 := ⟨n-436, by omega⟩
  have e : j.val + 436 = n := Nat.sub_add_cancel h
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

lemma low (n : ℕ) (h : 0 < n) (hl : n < 465) : ∃ k : ℕ, T^[k] n = 46 := by
  by_cases h1 : n < 30
  · exact hits_1 n (by omega) h1
  by_cases h30 : n < 59
  · exact hits_30 n (by omega) h30
  by_cases h59 : n < 88
  · exact hits_59 n (by omega) h59
  by_cases h88 : n < 117
  · exact hits_88 n (by omega) h88
  by_cases h117 : n < 146
  · exact hits_117 n (by omega) h117
  by_cases h146 : n < 175
  · exact hits_146 n (by omega) h146
  by_cases h175 : n < 204
  · exact hits_175 n (by omega) h175
  by_cases h204 : n < 233
  · exact hits_204 n (by omega) h204
  by_cases h233 : n < 262
  · exact hits_233 n (by omega) h233
  by_cases h262 : n < 291
  · exact hits_262 n (by omega) h262
  by_cases h291 : n < 320
  · exact hits_291 n (by omega) h291
  by_cases h320 : n < 349
  · exact hits_320 n (by omega) h320
  by_cases h349 : n < 378
  · exact hits_349 n (by omega) h349
  by_cases h378 : n < 407
  · exact hits_378 n (by omega) h378
  by_cases h407 : n < 436
  · exact hits_407 n (by omega) h407
  exact hits_436 n (by omega) hl

lemma bounds (x : ℕ) (hx : 465 ≤ x) :
    0 < T x ∧
    (if a ⟨x % 20, Nat.mod_lt _ (by decide)⟩ ≤ 7 then 2 else 1) * T x ≤
      (if 16 < a ⟨x % 20, Nat.mod_lt _ (by decide)⟩ then 2 else 1) * x := by
  let r : Fin 20 := ⟨x % 20, Nat.mod_lt _ (by decide)⟩
  have formula (j : Fin 20) (q : ℕ) (h : 465 ≤ 20*q+j.val) :
      0 < a j*q + b j ∧
      (if a j ≤ 7 then 2 else 1) * (a j*q + b j) ≤
        (if 16 < a j then 2 else 1) * (20*q+j.val) := by
    fin_cases j <;> norm_num [a, b] at * <;> try omega
    change 465 ≤ 20 * q + 5 at h
    change 39 * q + 33 ≤ 2 * (20 * q + 5)
    omega
  have h : 20 * (x / 20) + r.val = x := Nat.div_add_mod _ _
  have eq := formula r (x / 20) (by rw [h]; exact hx)
  rw [h] at eq
  exact eq

theorem main : H1 → H2 → type_of% @OMA.S_menger_sponge_six_cycle_conjecture.main := by
  classical
  intro upper lower n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < 465
    · exact low n hn small
    have large := le_of_not_gt small
    let X := fun j : ℕ => T^[j] n
    have next (j : ℕ) : X (j+1) = T (X j) := Function.iterate_succ_apply' T j n
    by_cases drop : ∃ j, X j < n
    · let j := Nat.find drop
      have hj : X j < n := Nat.find_spec drop
      have jp : 0 < X j := by
        cases eq : j with
        | zero => exact hn
        | succ i =>
          have less : i < Nat.find drop := show i < j by omega
          have hi : n ≤ X i := le_of_not_gt (Nat.find_min drop less)
          rw [next]
          exact (bounds _ (large.trans hi)).1
      obtain ⟨m, hm⟩ := ih (X j) hj jp
      exact ⟨m+j, by rw [Function.iterate_add_apply]; exact hm⟩
    push Not at drop
    let label := fun i : ℕ => a ⟨X i % 20, Nat.mod_lt _ (by decide)⟩
    let S := fun k => ∑ i ∈ range k, if label i ≤ 7 then 1 else (0 : ℕ)
    let E := fun k => ∑ i ∈ range k, if 16 < label i then 1 else (0 : ℕ)
    have weight (k) : 2 ^ S k * X k ≤ 2 ^ E k * n := by
      induction k with
      | zero => simp [S, E, X]
      | succ k ihk =>
        have one := (bounds (X k) (large.trans (drop k))).2
        have step : 2 ^ (if label k ≤ 7 then 1 else 0 : ℕ) * X (k+1) ≤
            2 ^ (if 16 < label k then 1 else 0 : ℕ) * X k := by
          rw [next]
          simp only [apply_ite (fun t : ℕ => (2 : ℕ) ^ t), pow_one, pow_zero]
          exact one
        have hs : S (k+1) = S k + if label k ≤ 7 then 1 else 0 := sum_range_succ _ k
        have he : E (k+1) = E k + if 16 < label k then 1 else 0 := sum_range_succ _ k
        rw [hs, he, pow_add, pow_add, mul_assoc, mul_assoc]
        apply le_trans (Nat.mul_le_mul_left _ step)
        rw [mul_left_comm, mul_left_comm (2 ^ E k)]
        exact Nat.mul_le_mul_left _ ihk
    obtain ⟨L, hL⟩ := lower n large
    obtain ⟨k, hk, he⟩ := upper n large L
    have hs : k < 3 * S k := hL k hk
    change 3 * E k ≤ k at he
    have lt : (2 : ℕ) ^ E k < 2 ^ S k := pow_lt_pow_right₀ (by decide) (by omega)
    exact False.elim ((not_lt_of_ge (weight k))
      ((Nat.mul_lt_mul_of_pos_right lt hn).trans_le (Nat.mul_le_mul_left _ (drop k))))

end OMA.R_menger_sponge_six_cycle_conjecture_R1
