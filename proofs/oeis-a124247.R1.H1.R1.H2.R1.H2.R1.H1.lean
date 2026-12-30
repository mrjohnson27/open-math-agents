import OMAReductions.R_oeis_a124247_R1_H1_R1_H2_R1_H2_R1

-- Credit: @jdehorty
-- Source: https://oeis.org/A124247 by Farideh Firoozbakht
-- Credit: Sudharsan Rajendiran for the Lean statement, @vmancier and @walterreade for the reductions
-- Credit: @PythonProgrammer77, @bdolan02 and @justinehler for endpoint testing and the product recurrence
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402696
-- Credit: @claudevsmith-coder for the binary power remainder and Fermat check
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413106

/-!
# The lower offset alone excludes the whole interval

On the 322 indices n congruent to 1 modulo 4 with 1290 < n ≤ 2580,
the Number Rosette calculation advances the same central value D = n!!
by multiplying by (n+2)(n+4). A residue of 8 identifies a proper
divisor of D-8. When the divisor entry is zero
we use a failed base-two power test, checked in the kernel.

In fact the lower endpoint alone is composite at every index.
The upper endpoint and the intermediate numbers are never needed.
-/

namespace FactorialOffsets

private def dfDown : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | hi, k + 1, acc => dfDown (hi - 1) k (acc * (2 * hi + 1))

private theorem dfDown_eq (hi k acc : ℕ) (h : k ≤ hi) :
    dfDown hi k acc * Nat.doubleFactorial (2 * (hi - k) + 1) =
      acc * Nat.doubleFactorial (2 * hi + 1) := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    have hih := ih (hi - 1) (acc * (2 * hi + 1)) (by omega)
    have hsub : hi - 1 - k = hi - (k + 1) := by omega
    rw [hsub] at hih
    rw [hih, mul_assoc]
    congr 1
    have hhi : 2 * hi + 1 = (2 * (hi - 1) + 1) + 2 := by omega
    rw [hhi, Nat.doubleFactorial_add_two]

private theorem dfDown_odd {n : ℕ} (ho : n % 2 = 1) :
    dfDown (n / 2) (n / 2) 1 = Nat.doubleFactorial n := by
  have h := dfDown_eq (n / 2) (n / 2) 1 le_rfl
  have hsub : n / 2 - n / 2 = 0 := Nat.sub_self _
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [hsub, heq] at h
  simpa [Nat.doubleFactorial] using h

def go (m e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i+1, acc =>
    match acc ^ 2 * (1 + (e >>> i) % 2) % m with
    | 0 => go m e i 0
    | t+1 => go m e i (t+1)

lemma go_succ (m e i acc : ℕ) :
    go m e (i+1) acc = go m e i (acc ^ 2 * (1 + (e >>> i) % 2) % m) := by
  rw [go]
  split <;> rename_i h <;> rw [h]

lemma go_cast (m e i acc : ℕ) :
    (go m e i acc : ZMod m) = (acc : ZMod m) ^ (2 ^ i) * 2 ^ (e % 2 ^ i) := by
  induction i generalizing acc with
  | zero => simp [go, Nat.mod_one]
  | succ i ih =>
    have hb : ((1 + (e >>> i) % 2 : ℕ) : ZMod m) = 2 ^ ((e >>> i) % 2) := by
      rcases Nat.mod_two_eq_zero_or_one (e >>> i) with h | h <;> rw [h] <;> norm_num
    rw [go_succ, ih, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hb, Nat.mod_pow_succ,
      Nat.shiftRight_eq_div_pow]
    rw [pow_succ' 2 i, pow_add, pow_mul (acc : ZMod m), mul_pow,
      ← pow_mul (2 : ZMod m) (e / 2 ^ i % 2)]
    ring

def ferm (N : ℕ) : Bool :=
  decide (N < 2 ^ 13000) && (go N N 13000 1 % N != 2 % N)

lemma ferm_sound (N : ℕ) (h : ferm N = true) : ¬ N.Prime := by
  intro hp
  unfold ferm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  apply h2
  have : Fact N.Prime := ⟨hp⟩
  have key : ((go N N 13000 1 : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) := by
    rw [go_cast, Nat.mod_eq_of_lt h1, Nat.cast_one, one_pow, one_mul]
    exact (ZMod.pow_card (2 : ZMod N)).trans (by norm_num)
  have := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_natCast] at this


private def fails (m q : ℕ) : Bool :=
  if q = 0 then ferm m else decide (1 < q ∧ q < m ∧ m % q = 0)

private theorem fails_sound {m q : ℕ} (h : fails m q = true) : ¬ m.Prime := by
  unfold fails at h
  split at h
  · exact ferm_sound m h
  · obtain ⟨lo,hi,md⟩ := of_decide_eq_true h
    intro hp
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero md) with h | h <;> omega


private def block : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | q :: qs, n, d =>
    fails (d-8) q && block qs (n+4) ((n+4)*((n+2)*d))

private theorem sound (rows : List ℕ) (a : ℕ)
    (h : block rows a (Nat.doubleFactorial a) = true)
    (j : ℕ) (hj : j < rows.length) :
    ¬ ((a+4*j).doubleFactorial - 8).Prime := by
  induction rows generalizing a j with
  | nil => simp at hj
  | cons q tail ih =>
    rw [block, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [mul_zero, add_zero]
      exact fails_sound h.1
    | succ j =>
      rw [show a + 4 * (j + 1) = a + 4 + 4 * j by omega]
      apply ih (a+4) _ j (by simpa using hj)
      rw [show a+4 = a+2+2 by omega,Nat.doubleFactorial_add_two,Nat.doubleFactorial_add_two]
      exact h.2

def Excludes (l u : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → n < u → n % 4 = 1 → ¬ (n.doubleFactorial - 8).Prime

private theorem cover (l : ℕ) (rows : List ℕ) (mod : l % 4 = 1)
    (h : block rows l (Nat.doubleFactorial l) = true) :
    Excludes l (l+4*rows.length) := by
  intro n hlo hhi hmod
  have a := sound rows l h ((n-l)/4) (by omega)
  rwa [show l + 4 * ((n-l)/4) = n by omega] at a

private theorem join {l m u : ℕ} (a : Excludes l m) (b : Excludes m u) :
    Excludes l u := by
  intro n lo hi h
  rcases lt_or_ge n m with lt|ge
  · exact a n lo lt h
  · exact b n ge hi h

private def row1293 : List ℕ := [0,5503,56101,0,0,0,2473,1669,4969]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1293_1329 : Excludes 1293 1329 :=
  cover 1293 row1293 (by decide) (by
    rw [← dfDown_odd (n:=1293) (by decide)]
    decide +kernel)

private def row1329 : List ℕ := [0,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1329_1345 : Excludes 1329 1345 :=
  cover 1329 row1329 (by decide) (by
    rw [← dfDown_odd (n:=1329) (by decide)]
    decide +kernel)

private def row1345 : List ℕ := [0,29327,82361,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1345_1369 : Excludes 1345 1369 :=
  cover 1345 row1345 (by decide) (by
    rw [← dfDown_odd (n:=1345) (by decide)]
    decide +kernel)

private def row1369 : List ℕ := [0,5323,0,8539,3181,538157,2027,8837,0,15137,2797,0,2731,38593,90481,208129]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1369_1433 : Excludes 1369 1433 :=
  cover 1369 row1369 (by decide) (by
    rw [← dfDown_odd (n:=1369) (by decide)]
    decide +kernel)

private def row1433 : List ℕ := [0,2861,0,73783,0,0,102769]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1433_1461 : Excludes 1433 1461 :=
  cover 1433 row1433 (by decide) (by
    rw [← dfDown_odd (n:=1433) (by decide)]
    decide +kernel)

private def row1461 : List ℕ := [0,798929,0,5939,3919,3469,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1461_1493 : Excludes 1461 1493 :=
  cover 1461 row1461 (by decide) (by
    rw [← dfDown_odd (n:=1461) (by decide)]
    decide +kernel)

private def row1493 : List ℕ := [0,0,38923,147353,1759,0,2441,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1493_1525 : Excludes 1493 1525 :=
  cover 1493 row1493 (by decide) (by
    rw [← dfDown_odd (n:=1493) (by decide)]
    decide +kernel)

private def row1525 : List ℕ := [0,609527,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1525_1545 : Excludes 1525 1545 :=
  cover 1525 row1525 (by decide) (by
    rw [← dfDown_odd (n:=1525) (by decide)]
    decide +kernel)

private def row1545 : List ℕ := [0,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1545_1561 : Excludes 1545 1561 :=
  cover 1545 row1545 (by decide) (by
    rw [← dfDown_odd (n:=1545) (by decide)]
    decide +kernel)

private def row1561 : List ℕ := [0,3797,275741,0,0,9883,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1561_1589 : Excludes 1561 1589 :=
  cover 1561 row1561 (by decide) (by
    rw [← dfDown_odd (n:=1561) (by decide)]
    decide +kernel)

private def row1589 : List ℕ := [0,0,0,473833,27487,289171,2027,2593,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1589_1625 : Excludes 1589 1625 :=
  cover 1589 row1589 (by decide) (by
    rw [← dfDown_odd (n:=1589) (by decide)]
    decide +kernel)

private def row1625 : List ℕ := [0,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1625_1641 : Excludes 1625 1641 :=
  cover 1625 row1625 (by decide) (by
    rw [← dfDown_odd (n:=1625) (by decide)]
    decide +kernel)

private def row1641 : List ℕ := [0,0,6131,421517,138247,0,10859,0,12583]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1641_1677 : Excludes 1641 1677 :=
  cover 1641 row1641 (by decide) (by
    rw [← dfDown_odd (n:=1641) (by decide)]
    decide +kernel)

private def row1677 : List ℕ := [0,0,2099,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1677_1697 : Excludes 1677 1697 :=
  cover 1677 row1677 (by decide) (by
    rw [← dfDown_odd (n:=1677) (by decide)]
    decide +kernel)

private def row1697 : List ℕ := [0,0,165211,0,2609,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1697_1721 : Excludes 1697 1721 :=
  cover 1697 row1697 (by decide) (by
    rw [← dfDown_odd (n:=1697) (by decide)]
    decide +kernel)

private def row1721 : List ℕ := [0,0,128099,58537,0,0,2153,4733,8599,54787,3461,1608437,83417]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1721_1773 : Excludes 1721 1773 :=
  cover 1721 row1721 (by decide) (by
    rw [← dfDown_odd (n:=1721) (by decide)]
    decide +kernel)

private def row1773 : List ℕ := [0,3911,0,2389,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1773_1797 : Excludes 1773 1797 :=
  cover 1773 row1773 (by decide) (by
    rw [← dfDown_odd (n:=1773) (by decide)]
    decide +kernel)

private def row1797 : List ℕ := [0,872621,0,19531,0,210599,309599,5153,178351,24593,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1797_1841 : Excludes 1797 1841 :=
  cover 1797 row1797 (by decide) (by
    rw [← dfDown_odd (n:=1797) (by decide)]
    decide +kernel)

private def row1841 : List ℕ := [0,0,46309,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1841_1861 : Excludes 1841 1861 :=
  cover 1841 row1841 (by decide) (by
    rw [← dfDown_odd (n:=1841) (by decide)]
    decide +kernel)

private def row1861 : List ℕ := [0,24049,0,0,0,55373,44021]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1861_1889 : Excludes 1861 1889 :=
  cover 1861 row1861 (by decide) (by
    rw [← dfDown_odd (n:=1861) (by decide)]
    decide +kernel)

private def row1889 : List ℕ := [0,0,74923,4663,0,1133809,2477,42967,240011,18899,49207,17989,49261,0,906793,63647]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1889_1953 : Excludes 1889 1953 :=
  cover 1889 row1889 (by decide) (by
    rw [← dfDown_odd (n:=1889) (by decide)]
    decide +kernel)

private def row1953 : List ℕ := [404267,0,26723,4931,0,4231,35911,0,312469,42283,3613,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run1953_2001 : Excludes 1953 2001 :=
  cover 1953 row1953 (by decide) (by
    rw [← dfDown_odd (n:=1953) (by decide)]
    decide +kernel)

private def row2001 : List ℕ := [0,0,0,36083,0,2843,27143]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2001_2029 : Excludes 2001 2029 :=
  cover 2001 row2001 (by decide) (by
    rw [← dfDown_odd (n:=2001) (by decide)]
    decide +kernel)

private def row2029 : List ℕ := [0,0,0,1258967,0,3623,19571]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2029_2057 : Excludes 2029 2057 :=
  cover 2029 row2029 (by decide) (by
    rw [← dfDown_odd (n:=2029) (by decide)]
    decide +kernel)

private def row2057 : List ℕ := [0,0,1932869,20563,0,1111067,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2057_2085 : Excludes 2057 2085 :=
  cover 2057 row2057 (by decide) (by
    rw [← dfDown_odd (n:=2057) (by decide)]
    decide +kernel)

private def row2085 : List ℕ := [0,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2085_2101 : Excludes 2085 2101 :=
  cover 2085 row2085 (by decide) (by
    rw [← dfDown_odd (n:=2085) (by decide)]
    decide +kernel)

private def row2101 : List ℕ := [0,0,0,169607,6287,330019,2663,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2101_2133 : Excludes 2101 2133 :=
  cover 2101 row2101 (by decide) (by
    rw [← dfDown_odd (n:=2101) (by decide)]
    decide +kernel)

private def row2133 : List ℕ := [0,92863,0,0,56197,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2133_2157 : Excludes 2133 2157 :=
  cover 2133 row2133 (by decide) (by
    rw [← dfDown_odd (n:=2133) (by decide)]
    decide +kernel)

private def row2157 : List ℕ := [0,0,154423,118687,0,0,306377,21107,36131]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2157_2193 : Excludes 2157 2193 :=
  cover 2157 row2157 (by decide) (by
    rw [← dfDown_odd (n:=2157) (by decide)]
    decide +kernel)

private def row2193 : List ℕ := [0,334231,948887,7789,161503,1317461,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2193_2229 : Excludes 2193 2229 :=
  cover 2193 row2193 (by decide) (by
    rw [← dfDown_odd (n:=2193) (by decide)]
    decide +kernel)

private def row2229 : List ℕ := [0,3203,0,0,0,5437,265451,8311,284803]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2229_2265 : Excludes 2229 2265 :=
  cover 2229 row2229 (by decide) (by
    rw [← dfDown_odd (n:=2229) (by decide)]
    decide +kernel)

private def row2265 : List ℕ := [0,0,0,270619,537497,26647,0,10151,2927]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2265_2301 : Excludes 2265 2301 :=
  cover 2265 row2265 (by decide) (by
    rw [← dfDown_odd (n:=2265) (by decide)]
    decide +kernel)

private def row2301 : List ℕ := [0,184031,12491,21839,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2301_2329 : Excludes 2301 2329 :=
  cover 2301 row2301 (by decide) (by
    rw [← dfDown_odd (n:=2301) (by decide)]
    decide +kernel)

private def row2329 : List ℕ := [0,0,71419,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2329_2349 : Excludes 2329 2349 :=
  cover 2329 row2329 (by decide) (by
    rw [← dfDown_odd (n:=2329) (by decide)]
    decide +kernel)

private def row2349 : List ℕ := [0,0,357083,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2349_2369 : Excludes 2349 2369 :=
  cover 2349 row2349 (by decide) (by
    rw [← dfDown_odd (n:=2349) (by decide)]
    decide +kernel)

private def row2369 : List ℕ := [0,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2369_2385 : Excludes 2369 2385 :=
  cover 2369 row2369 (by decide) (by
    rw [← dfDown_odd (n:=2369) (by decide)]
    decide +kernel)

private def row2385 : List ℕ := [0,0,4973,1488871,13037,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2385_2413 : Excludes 2385 2413 :=
  cover 2385 row2385 (by decide) (by
    rw [← dfDown_odd (n:=2385) (by decide)]
    decide +kernel)

private def row2413 : List ℕ := [0,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2413_2429 : Excludes 2413 2429 :=
  cover 2413 row2413 (by decide) (by
    rw [← dfDown_odd (n:=2413) (by decide)]
    decide +kernel)

private def row2429 : List ℕ := [0,0,3917,0,22621,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2429_2453 : Excludes 2429 2453 :=
  cover 2429 row2429 (by decide) (by
    rw [← dfDown_odd (n:=2429) (by decide)]
    decide +kernel)

private def row2453 : List ℕ := [0,0,6257,0,3677,0,3301,19373,289837]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2453_2489 : Excludes 2453 2489 :=
  cover 2453 row2453 (by decide) (by
    rw [← dfDown_odd (n:=2453) (by decide)]
    decide +kernel)

private def row2489 : List ℕ := [0,0,1307479,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2489_2509 : Excludes 2489 2509 :=
  cover 2489 row2489 (by decide) (by
    rw [← dfDown_odd (n:=2489) (by decide)]
    decide +kernel)

private def row2509 : List ℕ := [0,256579,0,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2509_2529 : Excludes 2509 2529 :=
  cover 2509 row2509 (by decide) (by
    rw [← dfDown_odd (n:=2509) (by decide)]
    decide +kernel)

private def row2529 : List ℕ := [0,0,43177,0,0]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2529_2549 : Excludes 2529 2549 :=
  cover 2529 row2529 (by decide) (by
    rw [← dfDown_odd (n:=2529) (by decide)]
    decide +kernel)

private def row2549 : List ℕ := [0,0,25117,0,0,3217,19603,21563]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem run2549_2581 : Excludes 2549 2581 :=
  cover 2549 row2549 (by decide) (by
    rw [← dfDown_odd (n:=2549) (by decide)]
    decide +kernel)

private theorem run1293_1345 : Excludes 1293 1345 := join run1293_1329 run1329_1345

private theorem run1345_1433 : Excludes 1345 1433 := join run1345_1369 run1369_1433

private theorem run1433_1493 : Excludes 1433 1493 := join run1433_1461 run1461_1493

private theorem run1493_1545 : Excludes 1493 1545 := join run1493_1525 run1525_1545

private theorem run1545_1589 : Excludes 1545 1589 := join run1545_1561 run1561_1589

private theorem run1589_1641 : Excludes 1589 1641 := join run1589_1625 run1625_1641

private theorem run1641_1697 : Excludes 1641 1697 := join run1641_1677 run1677_1697

private theorem run1697_1773 : Excludes 1697 1773 := join run1697_1721 run1721_1773

private theorem run1773_1841 : Excludes 1773 1841 := join run1773_1797 run1797_1841

private theorem run1841_1889 : Excludes 1841 1889 := join run1841_1861 run1861_1889

private theorem run1889_2001 : Excludes 1889 2001 := join run1889_1953 run1953_2001

private theorem run2001_2057 : Excludes 2001 2057 := join run2001_2029 run2029_2057

private theorem run2057_2101 : Excludes 2057 2101 := join run2057_2085 run2085_2101

private theorem run2101_2157 : Excludes 2101 2157 := join run2101_2133 run2133_2157

private theorem run2157_2229 : Excludes 2157 2229 := join run2157_2193 run2193_2229

private theorem run2229_2301 : Excludes 2229 2301 := join run2229_2265 run2265_2301

private theorem run2301_2349 : Excludes 2301 2349 := join run2301_2329 run2329_2349

private theorem run2349_2385 : Excludes 2349 2385 := join run2349_2369 run2369_2385

private theorem run2385_2429 : Excludes 2385 2429 := join run2385_2413 run2413_2429

private theorem run2429_2489 : Excludes 2429 2489 := join run2429_2453 run2453_2489

private theorem run2489_2529 : Excludes 2489 2529 := join run2489_2509 run2509_2529

private theorem run2529_2581 : Excludes 2529 2581 := join run2529_2549 run2549_2581

private theorem run1293_1433 : Excludes 1293 1433 := join run1293_1345 run1345_1433

private theorem run1433_1545 : Excludes 1433 1545 := join run1433_1493 run1493_1545

private theorem run1545_1641 : Excludes 1545 1641 := join run1545_1589 run1589_1641

private theorem run1641_1773 : Excludes 1641 1773 := join run1641_1697 run1697_1773

private theorem run1773_1889 : Excludes 1773 1889 := join run1773_1841 run1841_1889

private theorem run1889_2057 : Excludes 1889 2057 := join run1889_2001 run2001_2057

private theorem run2057_2157 : Excludes 2057 2157 := join run2057_2101 run2101_2157

private theorem run2157_2301 : Excludes 2157 2301 := join run2157_2229 run2229_2301

private theorem run2301_2385 : Excludes 2301 2385 := join run2301_2349 run2349_2385

private theorem run2385_2489 : Excludes 2385 2489 := join run2385_2429 run2429_2489

private theorem run2489_2581 : Excludes 2489 2581 := join run2489_2529 run2529_2581

private theorem run1293_1545 : Excludes 1293 1545 := join run1293_1433 run1433_1545

private theorem run1545_1773 : Excludes 1545 1773 := join run1545_1641 run1641_1773

private theorem run1773_2057 : Excludes 1773 2057 := join run1773_1889 run1889_2057

private theorem run2057_2301 : Excludes 2057 2301 := join run2057_2157 run2157_2301

private theorem run2301_2489 : Excludes 2301 2489 := join run2301_2385 run2385_2489

private theorem run1293_1773 : Excludes 1293 1773 := join run1293_1545 run1545_1773

private theorem run1773_2301 : Excludes 1773 2301 := join run1773_2057 run2057_2301

private theorem run2301_2581 : Excludes 2301 2581 := join run2301_2489 run2489_2581

private theorem run1293_2301 : Excludes 1293 2301 := join run1293_1773 run1773_2301

private theorem run1293_2581 : Excludes 1293 2581 := join run1293_2301 run2301_2581

theorem lower (n : ℕ) (lo : 1290 < n) (hi : n ≤ 2580) (h : n % 4 = 1) :
    ¬ (n.doubleFactorial - 8).Prime :=
  run1293_2581 n (by omega) (by omega) h

end FactorialOffsets

theorem OMA.solution : OMA.R_oeis_a124247_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h p
  exact FactorialOffsets.lower n lo hi h p.1
