import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R3_H2_R1
import Mathlib

/-!
# `M(k) ≤ 2 A(k)` for every `4096 ≤ k < 8192`, evaluated by the kernel

Step `H1` of the reduction `theta-sum-odd-part-positive-for-every-modulus.R3.H2.R1`: for
`4096 ≤ k < 8192`,

    M(k) = ∑ ⌊k / a⌋ over the odd a < k    is at most    2 A(k).

With `first_order_ge` of the reduction `R3` this gives `A(k) ≥ k / 2 > 0` for these `k`
(`A_pos_range`); together with the merged step `R3.H1` the problem itself holds at every modulus
below `8192`.

The method is that of the merged proof of step `R3.H1`
(`proofs/theta-sum-odd-part-positive-for-every-modulus.R3.H1.lean`, by the same author), with wider
lanes. The lemmas below are those of that file with the constants changed.

## The count

`S(h, k) = -∑_{0<j<k} (-1)^⌊(h + k) j / k⌋` (`S_eq_neg_row` of the reduction `R3`) and
`(-1)^m = 1 - 2 (m mod 2)`. The numbers `h + k`, for `h < k` with `h + k` odd, are the odd numbers
`a_t = k + 1 + (k mod 2) + 2 t`, `t < ⌊k/2⌋`, between `k` and `2k`. Hence (`A_count`)

    A(k) = 2 N(k) - ⌊k/2⌋ (k - 1),

where `N(k)` is the number of pairs `(t, j)`, `t < ⌊k/2⌋`, `j < k`, with `⌊a_t j / k⌋` odd
(`Ncount`). The claim is `M(k) + 2 ⌊k/2⌋ (k - 1) ≤ 4 N(k)`.

## All `j` at once

One natural number carries `k` lanes of 56 bits (`pack`), lane `j` holding `a_t j R` with
`R = ⌊2^41 / k⌋ + 1`.

* For `k ≤ 8192` and `x < 2 k²`: `⌊x R / 2^41⌋ = ⌊x / k⌋` (`recip_div`, which needs
  `2 k³ + k² ≤ 2^41`). So bit 41 of lane `j` is the parity of `⌊a_t j / k⌋`. The lanes stay below
  `2^56`, because `a_t j R < 2 k (2^41 + k)`.
* Passing from `a_t` to `a_{t+1}` adds one constant, the number with lanes `2 j R`.
* The bits 41 are cut out with one mask and added to an accumulator. At the end the lanes of the
  accumulator are added by casting out `2^56 - 1` (`pack_modEq`): the total is `2^41 N(k)` with
  `N(k) ≤ k²/2 < 2^56 - 1`.
* `M(k)` is added up in the same loop, one division per step.

So a modulus costs `⌊k/2⌋` steps of three operations on numbers of `56 k` bits (`loop`,
`loop_spec`, `run_spec`). The loop is a bare `Nat.rec` on literals, which the kernel reduces with
its binary arithmetic on natural numbers. `good k` is the check at `k`, and `good_sound` says that
it implies the inequality of the step at `k`; `goodRange c lo` checks `c` consecutive moduli.

## Size

4096 blocks, one for each modulus and each one kernel evaluation; 12,580,864 steps in all.
Local check with Lean 4.33.1 on two cores of a cloud machine: about ten and a half minutes for the
whole file, with a peak of about 2.1 GB of memory besides the mapped Mathlib files.
-/

open Finset

namespace ThetaFinite

/-! ### Packed lanes -/

/-- `pack w f L = ∑_{i<L} f i · 2^(w i)`: the numbers `f 0, …, f (L-1)` in lanes of `w` bits. -/
def pack (w : ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ := ∑ i ∈ range L, f i * 2 ^ (w * i)

lemma pack_succ (w : ℕ) (f : ℕ → ℕ) (L : ℕ) :
    pack w f (L + 1) = pack w f L + f L * 2 ^ (w * L) := by
  unfold pack
  rw [Finset.sum_range_succ]

lemma pack_congr (w : ℕ) {f g : ℕ → ℕ} {L : ℕ} (h : ∀ i, i < L → f i = g i) :
    pack w f L = pack w g L := by
  unfold pack
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

lemma pack_add (w : ℕ) (f g : ℕ → ℕ) (L : ℕ) :
    pack w f L + pack w g L = pack w (fun i => f i + g i) L := by
  unfold pack
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma pack_mul (w : ℕ) (f : ℕ → ℕ) (c L : ℕ) :
    pack w f L * c = pack w (fun i => f i * c) L := by
  unfold pack
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma pack_lt (w : ℕ) (f : ℕ → ℕ) :
    ∀ L : ℕ, (∀ i, i < L → f i < 2 ^ w) → pack w f L < 2 ^ (w * L) := by
  intro L
  induction L with
  | zero => intro _; simp [pack]
  | succ L ih =>
    intro hf
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f L + 1 ≤ 2 ^ w := hf L (Nat.lt_succ_self L)
    have h3 : (f L + 1) * 2 ^ (w * L) ≤ 2 ^ w * 2 ^ (w * L) := Nat.mul_le_mul_right _ h2
    rw [pack_succ, Nat.mul_succ, pow_add]
    calc pack w f L + f L * 2 ^ (w * L)
        < 2 ^ (w * L) + f L * 2 ^ (w * L) := Nat.add_lt_add_right h1 _
      _ = (f L + 1) * 2 ^ (w * L) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * L) := h3
      _ = 2 ^ (w * L) * 2 ^ w := by ring

/-- The bitwise `and` of two numbers acts on the part below `2^n` and on the part above. -/
lemma land_add_mul {n x y X Y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    (x + X * 2 ^ n) &&& (y + Y * 2 ^ n) = (x &&& y) + (X &&& Y) * 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hm : ((x + X * 2 ^ n) &&& (y + Y * 2 ^ n)) % 2 ^ n = x &&& y := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have hd : ((x + X * 2 ^ n) &&& (y + Y * 2 ^ n)) / 2 ^ n = X &&& Y := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.zero_add, Nat.zero_add]
  have h := Nat.mod_add_div ((x + X * 2 ^ n) &&& (y + Y * 2 ^ n)) (2 ^ n)
  rw [hm, hd] at h
  rw [← h]
  ring

lemma pack_land (w : ℕ) (f g : ℕ → ℕ) :
    ∀ L : ℕ, (∀ i, i < L → f i < 2 ^ w) → (∀ i, i < L → g i < 2 ^ w) →
      pack w f L &&& pack w g L = pack w (fun i => f i &&& g i) L := by
  intro L
  induction L with
  | zero => intro _ _; simp [pack]
  | succ L ih =>
    intro hf hg
    have hf' : ∀ i, i < L → f i < 2 ^ w := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hg' : ∀ i, i < L → g i < 2 ^ w := fun i hi => hg i (Nat.lt_succ_of_lt hi)
    rw [pack_succ, pack_succ, pack_succ,
      land_add_mul (pack_lt w f L hf') (pack_lt w g L hg'), ih hf' hg']

/-- The bit `s` of `y`, as a number. -/
lemma and_two_pow_eq (y s : ℕ) : y &&& 2 ^ s = 2 ^ s * (y / 2 ^ s % 2) := by
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hd : (y &&& 2 ^ s) / 2 ^ s = y / 2 ^ s % 2 := by
    rw [Nat.and_div_two_pow, Nat.div_self hpos, Nat.and_one_is_mod]
  have hm : (y &&& 2 ^ s) % 2 ^ s = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have h := Nat.div_add_mod (y &&& 2 ^ s) (2 ^ s)
  rw [hd, hm, Nat.add_zero] at h
  exact h.symm

/-- Casting out: modulo `2^w - 1` a packed number is the sum of its lanes. -/
lemma pack_modEq (w : ℕ) (f : ℕ → ℕ) (L : ℕ) :
    pack w f L ≡ ∑ i ∈ range L, f i [MOD 2 ^ w - 1] := by
  have h1 : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (dvd_refl _)).symm
  induction L with
  | zero => simp [pack, Nat.ModEq]
  | succ L ih =>
    rw [pack_succ, Finset.sum_range_succ]
    have h2 : 2 ^ (w * L) ≡ 1 [MOD 2 ^ w - 1] := by
      rw [pow_mul]
      simpa using h1.pow L
    have h3 : f L * 2 ^ (w * L) ≡ f L * 1 [MOD 2 ^ w - 1] := Nat.ModEq.mul_left _ h2
    rw [mul_one] at h3
    exact ih.add h3

/-- The lanes all equal to `1`: a geometric sum. -/
lemma ones_mul (w L : ℕ) : pack w (fun _ => 1) L * (2 ^ w - 1) + 1 = 2 ^ (w * L) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [hc, Nat.add_sub_cancel]
  induction L with
  | zero => simp [pack]
  | succ L ih =>
    have e : 2 ^ (w * (L + 1)) = 2 ^ (w * L) * (c + 1) := by rw [Nat.mul_succ, pow_add, hc]
    rw [pack_succ, e]
    calc (pack w (fun _ => 1) L + 1 * 2 ^ (w * L)) * c + 1
        = (pack w (fun _ => 1) L * c + 1) + 2 ^ (w * L) * c := by ring
      _ = 2 ^ (w * L) + 2 ^ (w * L) * c := by rw [ih]
      _ = 2 ^ (w * L) * (c + 1) := by ring

/-- The lanes `0, 1, …, L`. -/
lemma iota_mul (w L : ℕ) :
    pack w (fun i => i) (L + 1) * (2 ^ w - 1) + pack w (fun _ => 1) L * 2 ^ w
      = L * 2 ^ (w * (L + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hones := ones_mul w
  rw [hc, Nat.add_sub_cancel] at hones ⊢
  induction L with
  | zero => simp [pack]
  | succ L ih =>
    have e1 : 2 ^ (w * (L + 1)) = 2 ^ (w * L) * (c + 1) := by rw [Nat.mul_succ, pow_add, hc]
    have e2 : 2 ^ (w * (L + 1 + 1)) = 2 ^ (w * L) * (c + 1) * (c + 1) := by
      rw [Nat.mul_succ, pow_add, hc, e1]
    rw [pack_succ w (fun i => i) (L + 1), pack_succ w (fun _ => 1) L, e2]
    rw [e1] at ih ⊢
    have h1 := hones L
    nlinarith [ih, h1]


/-! ### Division by a reciprocal -/

/-- For `x < 2 k²` and `2 k³ + k² ≤ 2^s`: `⌊x (⌊2^s / k⌋ + 1) / 2^s⌋ = ⌊x / k⌋`. -/
lemma recip_div {k s x : ℕ} (hk : 0 < k) (hx : x < 2 * k * k) (hs : 2 * k ^ 3 + k ^ 2 ≤ 2 ^ s) :
    x * (2 ^ s / k + 1) / 2 ^ s = x / k := by
  have h1 : k * (2 ^ s / k) + 2 ^ s % k = 2 ^ s := Nat.div_add_mod (2 ^ s) k
  have h2 : 2 ^ s % k < k := Nat.mod_lt _ hk
  have h3 : k * (x / k) + x % k = x := Nat.div_add_mod x k
  have h4 : x % k < k := Nat.mod_lt _ hk
  have hq2 : x / k < 2 * k := Nat.div_lt_of_lt_mul (by nlinarith)
  obtain ⟨e, he⟩ : ∃ e, e + 2 ^ s % k = k := ⟨k - 2 ^ s % k, by omega⟩
  have hkR : k * (2 ^ s / k + 1) = 2 ^ s + e := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hRbig : 2 * k * k + k ≤ 2 ^ s / k := by
    rw [Nat.le_div_iff_mul_le hk]
    nlinarith [hs]
  apply Nat.div_eq_of_lt_le
  · calc x / k * 2 ^ s ≤ x / k * (k * (2 ^ s / k + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (k * (x / k)) * (2 ^ s / k + 1) := by ring
      _ ≤ x * (2 ^ s / k + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hx' : x * (2 ^ s / k + 1)
        = x / k * 2 ^ s + (x / k * e + x % k * (2 ^ s / k + 1)) := by
      calc x * (2 ^ s / k + 1) = (k * (x / k) + x % k) * (2 ^ s / k + 1) := by rw [h3]
        _ = x / k * (k * (2 ^ s / k + 1)) + x % k * (2 ^ s / k + 1) := by ring
        _ = x / k * (2 ^ s + e) + x % k * (2 ^ s / k + 1) := by rw [hkR]
        _ = _ := by ring
    have hrR : x % k * (2 ^ s / k + 1) + (2 ^ s / k + 1) ≤ 2 ^ s + e := by
      calc x % k * (2 ^ s / k + 1) + (2 ^ s / k + 1) = (x % k + 1) * (2 ^ s / k + 1) := by ring
        _ ≤ k * (2 ^ s / k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ s + e := hkR
    have hqe : x / k * e + e ≤ 2 * k * k := by
      calc x / k * e + e = (x / k + 1) * e := by ring
        _ ≤ (2 * k) * k := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * k * k := by ring
    rw [hx', Nat.add_mul, Nat.one_mul]
    omega

/-! ### The loop -/

/-- `T` steps. `Y` holds the lanes `a j R` for the current odd `a` and is moved to the next `a`
by adding `E`; `acc` collects bit `s` of every lane; `m` collects `⌊k / b⌋` over the odd `b`. -/
noncomputable def loop (MB E k : ℕ) (T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun _ acc _ m => (acc, m))
    (fun _ ih Y acc b m =>
      ih (Nat.add Y E) (Nat.add acc (Nat.land Y MB)) (Nat.add b 2) (Nat.add m (Nat.div k b))) T

lemma loop_zero (MB E k Y acc b m : ℕ) : loop MB E k 0 Y acc b m = (acc, m) := rfl

lemma loop_succ (MB E k T Y acc b m : ℕ) :
    loop MB E k (T + 1) Y acc b m
      = loop MB E k T (Y + E) (acc + (Y &&& MB)) (b + 2) (m + k / b) := rfl

lemma loop_spec (w s k L : ℕ) (hs : s < w) (e : ℕ → ℕ) :
    ∀ (T : ℕ) (y c : ℕ → ℕ) (b m : ℕ),
      (∀ t, t < T → ∀ i, i < L → y i + t * e i < 2 ^ w) →
      loop (pack w (fun _ => 2 ^ s) L) (pack w e L) k T (pack w y L) (pack w c L) b m
        = (pack w (fun i => c i + 2 ^ s * ∑ t ∈ range T, ((y i + t * e i) / 2 ^ s % 2)) L,
           m + ∑ t ∈ range T, k / (b + 2 * t)) := by
  intro T
  induction T with
  | zero =>
    intro y c b m _
    rw [loop_zero]
    simp
  | succ T ih =>
    intro y c b m hyp
    have hy0 : ∀ i, i < L → y i < 2 ^ w := fun i hi => by
      have h := hyp 0 (Nat.succ_pos T) i hi
      simpa using h
    have hmask : ∀ i, i < L → (fun _ : ℕ => 2 ^ s) i < 2 ^ w := fun _ _ =>
      Nat.pow_lt_pow_right (by norm_num) hs
    have hyp' : ∀ t, t < T → ∀ i, i < L → (y i + e i) + t * e i < 2 ^ w := fun t ht i hi => by
      have h := hyp (t + 1) (Nat.succ_lt_succ ht) i hi
      have e1 : y i + (t + 1) * e i = (y i + e i) + t * e i := by ring
      rwa [e1] at h
    have hA : pack w y L &&& pack w (fun _ => 2 ^ s) L
        = pack w (fun i => 2 ^ s * (y i / 2 ^ s % 2)) L := by
      rw [pack_land w y _ L hy0 hmask]
      exact pack_congr w (fun i _ => and_two_pow_eq (y i) s)
    rw [loop_succ, hA, pack_add, pack_add,
      ih (fun i => y i + e i) (fun i => c i + 2 ^ s * (y i / 2 ^ s % 2)) (b + 2) (m + k / b) hyp']
    refine Prod.ext ?_ ?_
    · refine pack_congr w (fun i _ => ?_)
      show c i + 2 ^ s * (y i / 2 ^ s % 2) + 2 ^ s * ∑ t ∈ range T, ((y i + e i + t * e i) / 2 ^ s % 2)
        = c i + 2 ^ s * ∑ t ∈ range (T + 1), ((y i + t * e i) / 2 ^ s % 2)
      rw [Finset.sum_range_succ' (fun t => (y i + t * e i) / 2 ^ s % 2)]
      have e2 : ∀ t, y i + e i + t * e i = y i + (t + 1) * e i := fun t => by ring
      simp only [e2, Nat.zero_mul, Nat.add_zero]
      ring
    · show m + k / b + ∑ t ∈ range T, k / (b + 2 + 2 * t) = m + ∑ t ∈ range (T + 1), k / (b + 2 * t)
      rw [Finset.sum_range_succ' (fun t => k / (b + 2 * t))]
      have e3 : ∀ t, b + 2 + 2 * t = b + 2 * (t + 1) := fun t => by ring
      simp only [e3, Nat.mul_zero, Nat.add_zero]
      ring



/-! ### The computation at one modulus

Lanes of `56` bits; the reciprocal has `41` fractional bits. For `k ≤ 8192` the products
`a j R`, `a < 2k`, `j < k`, `R = ⌊2^41 / k⌋ + 1`, stay below `2^56`, and bit `41` of `a j R` is the
parity of `⌊a j / k⌋`. -/

/-- `k` lanes equal to `1`. -/
def ones (L : ℕ) : ℕ := (2 ^ (56 * L) - 1) / (2 ^ 56 - 1)

lemma ones_eq (L : ℕ) : ones L = pack 56 (fun _ => 1) L := by
  have h := ones_mul 56 L
  unfold ones
  have e : 2 ^ (56 * L) - 1 = pack 56 (fun _ => 1) L * (2 ^ 56 - 1) := by omega
  rw [e, Nat.mul_div_cancel _ (by norm_num)]

/-- The lanes `0, 1, …, k - 1`. -/
def iotaP (k : ℕ) : ℕ := ((k - 1) * 2 ^ (56 * k) - ones (k - 1) * 2 ^ 56) / (2 ^ 56 - 1)

lemma iotaP_eq {k : ℕ} (hk : 1 ≤ k) : iotaP k = pack 56 (fun i => i) k := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  have h := iota_mul 56 L
  unfold iotaP
  rw [Nat.add_sub_cancel, ones_eq]
  have e : L * 2 ^ (56 * (L + 1)) - pack 56 (fun _ => 1) L * 2 ^ 56
      = pack 56 (fun i => i) (L + 1) * (2 ^ 56 - 1) := by omega
  rw [e, Nat.mul_div_cancel _ (by norm_num)]

/-- The computation at the modulus `k`: the packed parity bits and the first-order sum. -/
noncomputable def run (k : ℕ) : ℕ × ℕ :=
  loop (ones k * 2 ^ 41) (iotaP k * (2 * (2 ^ 41 / k + 1))) k (k / 2)
    (iotaP k * ((k + 1 + k % 2) * (2 ^ 41 / k + 1))) 0 1 0

/-- `N(k)`: the number of pairs `(a, j)`, `a = k + 1 + k % 2 + 2 t` odd in `(k, 2k)`, `j < k`,
with `⌊a j / k⌋` odd. -/
def Ncount (k : ℕ) : ℕ :=
  ∑ i ∈ range k, ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)

lemma run_spec {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 8192) :
    run k = (pack 56 (fun i => 2 ^ 41 *
               ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k,
             ∑ t ∈ range (k / 2), k / (1 + 2 * t)) := by
  have hMB : ones k * 2 ^ 41 = pack 56 (fun _ => 2 ^ 41) k := by
    rw [ones_eq, pack_mul]
    exact pack_congr 56 (fun i _ => Nat.one_mul _)
  have hE : iotaP k * (2 * (2 ^ 41 / k + 1)) = pack 56 (fun i => i * (2 * (2 ^ 41 / k + 1))) k := by
    rw [iotaP_eq hk1, pack_mul]
  have hY : iotaP k * ((k + 1 + k % 2) * (2 ^ 41 / k + 1))
      = pack 56 (fun i => i * ((k + 1 + k % 2) * (2 ^ 41 / k + 1))) k := by
    rw [iotaP_eq hk1, pack_mul]
  have h0 : pack 56 (fun _ => 0) k = 0 := by simp [pack]
  have hkR : k * (2 ^ 41 / k + 1) ≤ 2 ^ 41 + k := by
    have h := Nat.mul_div_le (2 ^ 41) k
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbound : ∀ t, t < k / 2 → ∀ i, i < k →
      i * ((k + 1 + k % 2) * (2 ^ 41 / k + 1)) + t * (i * (2 * (2 ^ 41 / k + 1))) < 2 ^ 56 := by
    intro t ht i hi
    have ha : k + 1 + k % 2 + 2 * t ≤ 2 * k := by omega
    calc i * ((k + 1 + k % 2) * (2 ^ 41 / k + 1)) + t * (i * (2 * (2 ^ 41 / k + 1)))
        = (i * (k + 1 + k % 2 + 2 * t)) * (2 ^ 41 / k + 1) := by ring
      _ ≤ (k * (2 * k)) * (2 ^ 41 / k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ha)
      _ = 2 * k * (k * (2 ^ 41 / k + 1)) := by ring
      _ ≤ 2 * k * (2 ^ 41 + k) := Nat.mul_le_mul_left _ hkR
      _ ≤ 2 * 8192 * (2 ^ 41 + 8192) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 56 := by norm_num
  have key := loop_spec 56 41 k k (by norm_num) (fun i => i * (2 * (2 ^ 41 / k + 1))) (k / 2)
    (fun i => i * ((k + 1 + k % 2) * (2 ^ 41 / k + 1))) (fun _ => 0) 1 0 hbound
  rw [h0] at key
  unfold run
  rw [hMB, hE, hY, key]
  refine Prod.ext ?_ ?_
  · refine pack_congr 56 (fun i hi => ?_)
    show 0 + 2 ^ 41 * ∑ t ∈ range (k / 2),
          ((i * ((k + 1 + k % 2) * (2 ^ 41 / k + 1)) + t * (i * (2 * (2 ^ 41 / k + 1)))) / 2 ^ 41 % 2)
        = 2 ^ 41 * ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)
    rw [Nat.zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' := Finset.mem_range.mp ht
    have e1 : i * ((k + 1 + k % 2) * (2 ^ 41 / k + 1)) + t * (i * (2 * (2 ^ 41 / k + 1)))
        = ((k + 1 + k % 2 + 2 * t) * i) * (2 ^ 41 / k + 1) := by ring
    have hx : (k + 1 + k % 2 + 2 * t) * i < 2 * k * k := by
      have ha : k + 1 + k % 2 + 2 * t ≤ 2 * k := by omega
      calc (k + 1 + k % 2 + 2 * t) * i ≤ (2 * k) * i := Nat.mul_le_mul_right i ha
        _ < (2 * k) * k := (Nat.mul_lt_mul_left (by omega : 0 < 2 * k)).mpr hi
    have hs : 2 * k ^ 3 + k ^ 2 ≤ 2 ^ 41 := by
      have h3 : k ^ 3 ≤ 8192 ^ 3 := Nat.pow_le_pow_left hk2 3
      have h2 : k ^ 2 ≤ 8192 ^ 2 := Nat.pow_le_pow_left hk2 2
      calc 2 * k ^ 3 + k ^ 2 ≤ 2 * 8192 ^ 3 + 8192 ^ 2 := by omega
        _ ≤ 2 ^ 41 := by norm_num
    rw [e1, recip_div (by omega) hx hs]
  · show 0 + ∑ t ∈ range (k / 2), k / (1 + 2 * t) = ∑ t ∈ range (k / 2), k / (1 + 2 * t)
    rw [Nat.zero_add]

lemma acc_extract {k : ℕ} (hk2 : k ≤ 8192) :
    pack 56 (fun i => 2 ^ 41 * ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k
        / 2 ^ 41 % (2 ^ 56 - 1) = Ncount k := by
  have e1 : pack 56 (fun i => 2 ^ 41 * ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k
      = pack 56 (fun i => ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k * 2 ^ 41 := by
    rw [pack_mul]
    exact pack_congr 56 (fun i _ => Nat.mul_comm _ _)
  have hle : Ncount k ≤ k * (k / 2) := by
    unfold Ncount
    calc ∑ i ∈ range k, ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)
        ≤ ∑ i ∈ range k, ∑ t ∈ range (k / 2), 1 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t _ => by omega))
      _ = k * (k / 2) := by simp
  have hlt : Ncount k < 2 ^ 56 - 1 := by
    have h1 : k * (k / 2) ≤ 8192 * 8192 := Nat.mul_le_mul hk2 (by omega)
    have h2 : 8192 * 8192 < 2 ^ 56 - 1 := by norm_num
    omega
  have h := pack_modEq 56 (fun i => ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k
  rw [e1, Nat.mul_div_cancel _ (by norm_num)]
  unfold Nat.ModEq at h
  rw [h]
  exact Nat.mod_eq_of_lt hlt

/-! ### The theta sum as a count -/

lemma neg_one_pow_eq (m : ℕ) : (-1 : ℤ) ^ m = 1 - 2 * ((m % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, Nat.even_iff.mp h]
    simp
  · rw [h.neg_one_pow, Nat.odd_iff.mp h]
    norm_num

lemma sum_odd_shift (k : ℕ) (G : ℕ → ℤ) :
    ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)), G h
      = ∑ t ∈ range (k / 2), G (1 + k % 2 + 2 * t) := by
  symm
  refine Finset.sum_nbij' (fun t => 1 + k % 2 + 2 * t) (fun h => (h - 1 - k % 2) / 2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_filter, mem_Ico, Nat.odd_iff]
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at hh
    simp only [mem_range]
    omega
  · intro t ht
    simp only [mem_range] at ht
    show (1 + k % 2 + 2 * t - 1 - k % 2) / 2 = t
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at hh
    show 1 + k % 2 + 2 * ((h - 1 - k % 2) / 2) = h
    omega
  · intro t _
    rfl

lemma sum_odd (k : ℕ) (G : ℕ → ℤ) :
    ∑ a ∈ (Ico 1 k).filter Odd, G a = ∑ t ∈ range (k / 2), G (1 + 2 * t) := by
  symm
  refine Finset.sum_nbij' (fun t => 1 + 2 * t) (fun a => (a - 1) / 2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_filter, mem_Ico, Nat.odd_iff]
    omega
  · intro a ha
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha
    simp only [mem_range]
    omega
  · intro t ht
    show (1 + 2 * t - 1) / 2 = t
    omega
  · intro a ha
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha
    show 1 + 2 * ((a - 1) / 2) = a
    omega
  · intro t _
    rfl



open OMA.S_theta_sum_odd_part_positive_for_every_modulus in
/-- `A(k) = 2 N(k) - ⌊k/2⌋ (k - 1)`, written with the sums of the statement. -/
lemma A_count {k : ℕ} (hk : 1 ≤ k) :
    ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)), ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)
      = 2 * (Ncount k : ℤ) - ((k / 2 : ℕ) : ℤ) * ((k : ℤ) - 1) := by
  have hrow : ∀ h : ℕ, ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)
      = 2 * ((∑ j ∈ range k, ((h + k) * j / k % 2) : ℕ) : ℤ) - ((k : ℤ) - 1) := by
    intro h
    have e := OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.S_eq_neg_row h k hk
    unfold S at e
    rw [e]
    have e2 : ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ ((h + k) * j / k)
        = ((k : ℤ) - 1) - 2 * ((∑ j ∈ Ico 1 k, ((h + k) * j / k % 2) : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun j _ => neg_one_pow_eq ((h + k) * j / k)),
        Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, ← Finset.mul_sum, Nat.cast_sum]
      simp [Nat.cast_sub hk]
    have e3 : ∑ j ∈ range k, ((h + k) * j / k % 2) = ∑ j ∈ Ico 1 k, ((h + k) * j / k % 2) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    rw [e2, e3]
    ring
  have hswap : ∑ t ∈ range (k / 2),
      ((∑ j ∈ range k, ((1 + k % 2 + 2 * t + k) * j / k % 2) : ℕ) : ℤ) = (Ncount k : ℤ) := by
    unfold Ncount
    rw [← Nat.cast_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t _ => ?_))
    rw [show 1 + k % 2 + 2 * t + k = k + 1 + k % 2 + 2 * t by ring]
  rw [Finset.sum_congr rfl (fun h _ => hrow h),
    sum_odd_shift k (fun h => 2 * ((∑ j ∈ range k, ((h + k) * j / k % 2) : ℕ) : ℤ) - ((k : ℤ) - 1)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, hswap]
  simp

lemma M_eq (k : ℕ) : ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ)
    = ((∑ t ∈ range (k / 2), k / (1 + 2 * t) : ℕ) : ℤ) := by
  rw [sum_odd k (fun a => ((k / a : ℕ) : ℤ)), Nat.cast_sum]

/-! ### The check -/

/-- The check at `k`: `M(k) + 2 ⌊k/2⌋ (k - 1) ≤ 4 N(k)`, that is `M(k) ≤ 2 A(k)`. -/
noncomputable def good (k : ℕ) : Bool :=
  Prod.rec (motive := fun _ => Bool)
    (fun acc m => Nat.ble (Nat.add m (Nat.mul 2 (Nat.mul (Nat.div k 2) (Nat.sub k 1))))
      (Nat.mul 4 (Nat.mod (Nat.div acc (2 ^ 41)) (2 ^ 56 - 1)))) (run k)

lemma good_iff (k : ℕ) : good k = true ↔
    (run k).2 + 2 * (k / 2 * (k - 1)) ≤ 4 * ((run k).1 / 2 ^ 41 % (2 ^ 56 - 1)) := by
  unfold good
  rcases run k with ⟨acc, m⟩
  show Nat.ble (m + 2 * (k / 2 * (k - 1))) (4 * (acc / 2 ^ 41 % (2 ^ 56 - 1))) = true ↔ _
  rw [Nat.ble_eq]

lemma good_sound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 8192) (h : good k = true) :
    ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
        ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k) := by
  rw [good_iff, run_spec hk1 hk2, acc_extract hk2] at h
  rw [M_eq, A_count hk1]
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast [Nat.cast_sub hk1] at h' ⊢
  linarith

/-- The check on `c` consecutive moduli from `k` on. -/
noncomputable def goodRange (c : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih k => cond (good k) (ih (Nat.succ k)) false) c

lemma goodRange_succ (c k : ℕ) :
    goodRange (c + 1) k = cond (good k) (goodRange c (k + 1)) false := rfl

lemma goodRange_sound : ∀ (c lo : ℕ), goodRange c lo = true →
    ∀ k, lo ≤ k → k < lo + c → good k = true := by
  intro c
  induction c with
  | zero => intro lo _ k h1 h2; omega
  | succ c ih =>
    intro lo h k h1 h2
    rw [goodRange_succ] at h
    cases hg : good lo with
    | false => rw [hg] at h; exact absurd h (by simp)
    | true =>
      rw [hg] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hg
      · exact ih (lo + 1) h k hlt (by omega)

/-- The inequality of the step at `k`. -/
def Holds (k : ℕ) : Prop :=
  ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
    2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
      ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

/-- A checked block of moduli. -/
lemma block {c lo hi : ℕ} (h : goodRange c lo = true) (e : lo + c = hi) (h1 : 1 ≤ lo)
    (h2 : hi ≤ 8193) : ∀ k, lo ≤ k → k < hi → Holds k := by
  intro k hk1 hk2
  exact good_sound (by omega) (by omega) (goodRange_sound c lo h k hk1 (by omega))

lemma join {a b c : ℕ} (h1 : ∀ k, a ≤ k → k < b → Holds k) (h2 : ∀ k, b ≤ k → k < c → Holds k) :
    ∀ k, a ≤ k → k < c → Holds k := by
  intro k hk1 hk2
  rcases Nat.lt_or_ge k b with h | h
  · exact h1 k hk1 h
  · exact h2 k h hk2

/-- `Holds k` for every `4096 ≤ k < n`. -/
def Upto (n : ℕ) : Prop := ∀ k, 4096 ≤ k → k < n → Holds k

lemma upto_base : Upto 4096 := fun k h1 h2 => absurd h2 (by omega)

/-- One more checked block of moduli. -/
lemma extend {lo hi : ℕ} (c : ℕ) (prev : Upto lo) (h : goodRange c lo = true)
    (e : lo + c = hi := by decide) (h2 : hi ≤ 8193 := by decide) (h1 : 1 ≤ lo := by decide) :
    Upto hi := by
  intro k hk1 hk2
  rcases Nat.lt_or_ge k lo with hlt | hge
  · exact prev k hk1 hlt
  · exact good_sound (by omega) (by omega) (goodRange_sound c lo h k hge (by omega))

/-! ### The blocks

Every modulus `4096 ≤ k < 8192` has a block of its own, evaluated by the kernel: 4096 blocks. The
blocks are definitions of type `PLift (Upto n)` and not theorems, so that Lean handles them one
after another: the kernel keeps the intermediate numbers of a block until the block is done
(about `11 k²` bytes for the modulus `k`), and theorems would be checked side by side. A block
holds a single modulus because, in the timings made for this file, every further modulus of a
block took two to three times as long as the first one. The option before each block raises the
depth to which the kernel may nest its calls: a block nests them once per step, up to `4095`
times here. -/

set_option maxRecDepth 100000 in
def b4097 : PLift (Upto 4097) := ⟨extend 1 upto_base (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4098 : PLift (Upto 4098) := ⟨extend 1 b4097.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4099 : PLift (Upto 4099) := ⟨extend 1 b4098.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4100 : PLift (Upto 4100) := ⟨extend 1 b4099.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4101 : PLift (Upto 4101) := ⟨extend 1 b4100.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4102 : PLift (Upto 4102) := ⟨extend 1 b4101.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4103 : PLift (Upto 4103) := ⟨extend 1 b4102.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4104 : PLift (Upto 4104) := ⟨extend 1 b4103.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4105 : PLift (Upto 4105) := ⟨extend 1 b4104.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4106 : PLift (Upto 4106) := ⟨extend 1 b4105.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4107 : PLift (Upto 4107) := ⟨extend 1 b4106.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4108 : PLift (Upto 4108) := ⟨extend 1 b4107.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4109 : PLift (Upto 4109) := ⟨extend 1 b4108.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4110 : PLift (Upto 4110) := ⟨extend 1 b4109.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4111 : PLift (Upto 4111) := ⟨extend 1 b4110.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4112 : PLift (Upto 4112) := ⟨extend 1 b4111.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4113 : PLift (Upto 4113) := ⟨extend 1 b4112.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4114 : PLift (Upto 4114) := ⟨extend 1 b4113.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4115 : PLift (Upto 4115) := ⟨extend 1 b4114.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4116 : PLift (Upto 4116) := ⟨extend 1 b4115.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4117 : PLift (Upto 4117) := ⟨extend 1 b4116.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4118 : PLift (Upto 4118) := ⟨extend 1 b4117.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4119 : PLift (Upto 4119) := ⟨extend 1 b4118.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4120 : PLift (Upto 4120) := ⟨extend 1 b4119.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4121 : PLift (Upto 4121) := ⟨extend 1 b4120.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4122 : PLift (Upto 4122) := ⟨extend 1 b4121.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4123 : PLift (Upto 4123) := ⟨extend 1 b4122.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4124 : PLift (Upto 4124) := ⟨extend 1 b4123.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4125 : PLift (Upto 4125) := ⟨extend 1 b4124.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4126 : PLift (Upto 4126) := ⟨extend 1 b4125.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4127 : PLift (Upto 4127) := ⟨extend 1 b4126.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4128 : PLift (Upto 4128) := ⟨extend 1 b4127.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4129 : PLift (Upto 4129) := ⟨extend 1 b4128.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4130 : PLift (Upto 4130) := ⟨extend 1 b4129.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4131 : PLift (Upto 4131) := ⟨extend 1 b4130.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4132 : PLift (Upto 4132) := ⟨extend 1 b4131.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4133 : PLift (Upto 4133) := ⟨extend 1 b4132.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4134 : PLift (Upto 4134) := ⟨extend 1 b4133.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4135 : PLift (Upto 4135) := ⟨extend 1 b4134.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4136 : PLift (Upto 4136) := ⟨extend 1 b4135.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4137 : PLift (Upto 4137) := ⟨extend 1 b4136.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4138 : PLift (Upto 4138) := ⟨extend 1 b4137.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4139 : PLift (Upto 4139) := ⟨extend 1 b4138.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4140 : PLift (Upto 4140) := ⟨extend 1 b4139.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4141 : PLift (Upto 4141) := ⟨extend 1 b4140.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4142 : PLift (Upto 4142) := ⟨extend 1 b4141.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4143 : PLift (Upto 4143) := ⟨extend 1 b4142.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4144 : PLift (Upto 4144) := ⟨extend 1 b4143.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4145 : PLift (Upto 4145) := ⟨extend 1 b4144.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4146 : PLift (Upto 4146) := ⟨extend 1 b4145.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4147 : PLift (Upto 4147) := ⟨extend 1 b4146.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4148 : PLift (Upto 4148) := ⟨extend 1 b4147.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4149 : PLift (Upto 4149) := ⟨extend 1 b4148.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4150 : PLift (Upto 4150) := ⟨extend 1 b4149.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4151 : PLift (Upto 4151) := ⟨extend 1 b4150.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4152 : PLift (Upto 4152) := ⟨extend 1 b4151.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4153 : PLift (Upto 4153) := ⟨extend 1 b4152.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4154 : PLift (Upto 4154) := ⟨extend 1 b4153.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4155 : PLift (Upto 4155) := ⟨extend 1 b4154.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4156 : PLift (Upto 4156) := ⟨extend 1 b4155.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4157 : PLift (Upto 4157) := ⟨extend 1 b4156.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4158 : PLift (Upto 4158) := ⟨extend 1 b4157.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4159 : PLift (Upto 4159) := ⟨extend 1 b4158.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4160 : PLift (Upto 4160) := ⟨extend 1 b4159.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4161 : PLift (Upto 4161) := ⟨extend 1 b4160.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4162 : PLift (Upto 4162) := ⟨extend 1 b4161.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4163 : PLift (Upto 4163) := ⟨extend 1 b4162.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4164 : PLift (Upto 4164) := ⟨extend 1 b4163.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4165 : PLift (Upto 4165) := ⟨extend 1 b4164.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4166 : PLift (Upto 4166) := ⟨extend 1 b4165.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4167 : PLift (Upto 4167) := ⟨extend 1 b4166.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4168 : PLift (Upto 4168) := ⟨extend 1 b4167.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4169 : PLift (Upto 4169) := ⟨extend 1 b4168.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4170 : PLift (Upto 4170) := ⟨extend 1 b4169.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4171 : PLift (Upto 4171) := ⟨extend 1 b4170.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4172 : PLift (Upto 4172) := ⟨extend 1 b4171.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4173 : PLift (Upto 4173) := ⟨extend 1 b4172.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4174 : PLift (Upto 4174) := ⟨extend 1 b4173.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4175 : PLift (Upto 4175) := ⟨extend 1 b4174.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4176 : PLift (Upto 4176) := ⟨extend 1 b4175.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4177 : PLift (Upto 4177) := ⟨extend 1 b4176.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4178 : PLift (Upto 4178) := ⟨extend 1 b4177.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4179 : PLift (Upto 4179) := ⟨extend 1 b4178.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4180 : PLift (Upto 4180) := ⟨extend 1 b4179.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4181 : PLift (Upto 4181) := ⟨extend 1 b4180.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4182 : PLift (Upto 4182) := ⟨extend 1 b4181.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4183 : PLift (Upto 4183) := ⟨extend 1 b4182.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4184 : PLift (Upto 4184) := ⟨extend 1 b4183.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4185 : PLift (Upto 4185) := ⟨extend 1 b4184.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4186 : PLift (Upto 4186) := ⟨extend 1 b4185.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4187 : PLift (Upto 4187) := ⟨extend 1 b4186.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4188 : PLift (Upto 4188) := ⟨extend 1 b4187.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4189 : PLift (Upto 4189) := ⟨extend 1 b4188.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4190 : PLift (Upto 4190) := ⟨extend 1 b4189.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4191 : PLift (Upto 4191) := ⟨extend 1 b4190.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4192 : PLift (Upto 4192) := ⟨extend 1 b4191.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4193 : PLift (Upto 4193) := ⟨extend 1 b4192.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4194 : PLift (Upto 4194) := ⟨extend 1 b4193.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4195 : PLift (Upto 4195) := ⟨extend 1 b4194.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4196 : PLift (Upto 4196) := ⟨extend 1 b4195.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4197 : PLift (Upto 4197) := ⟨extend 1 b4196.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4198 : PLift (Upto 4198) := ⟨extend 1 b4197.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4199 : PLift (Upto 4199) := ⟨extend 1 b4198.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4200 : PLift (Upto 4200) := ⟨extend 1 b4199.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4201 : PLift (Upto 4201) := ⟨extend 1 b4200.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4202 : PLift (Upto 4202) := ⟨extend 1 b4201.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4203 : PLift (Upto 4203) := ⟨extend 1 b4202.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4204 : PLift (Upto 4204) := ⟨extend 1 b4203.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4205 : PLift (Upto 4205) := ⟨extend 1 b4204.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4206 : PLift (Upto 4206) := ⟨extend 1 b4205.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4207 : PLift (Upto 4207) := ⟨extend 1 b4206.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4208 : PLift (Upto 4208) := ⟨extend 1 b4207.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4209 : PLift (Upto 4209) := ⟨extend 1 b4208.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4210 : PLift (Upto 4210) := ⟨extend 1 b4209.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4211 : PLift (Upto 4211) := ⟨extend 1 b4210.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4212 : PLift (Upto 4212) := ⟨extend 1 b4211.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4213 : PLift (Upto 4213) := ⟨extend 1 b4212.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4214 : PLift (Upto 4214) := ⟨extend 1 b4213.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4215 : PLift (Upto 4215) := ⟨extend 1 b4214.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4216 : PLift (Upto 4216) := ⟨extend 1 b4215.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4217 : PLift (Upto 4217) := ⟨extend 1 b4216.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4218 : PLift (Upto 4218) := ⟨extend 1 b4217.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4219 : PLift (Upto 4219) := ⟨extend 1 b4218.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4220 : PLift (Upto 4220) := ⟨extend 1 b4219.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4221 : PLift (Upto 4221) := ⟨extend 1 b4220.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4222 : PLift (Upto 4222) := ⟨extend 1 b4221.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4223 : PLift (Upto 4223) := ⟨extend 1 b4222.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4224 : PLift (Upto 4224) := ⟨extend 1 b4223.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4225 : PLift (Upto 4225) := ⟨extend 1 b4224.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4226 : PLift (Upto 4226) := ⟨extend 1 b4225.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4227 : PLift (Upto 4227) := ⟨extend 1 b4226.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4228 : PLift (Upto 4228) := ⟨extend 1 b4227.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4229 : PLift (Upto 4229) := ⟨extend 1 b4228.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4230 : PLift (Upto 4230) := ⟨extend 1 b4229.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4231 : PLift (Upto 4231) := ⟨extend 1 b4230.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4232 : PLift (Upto 4232) := ⟨extend 1 b4231.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4233 : PLift (Upto 4233) := ⟨extend 1 b4232.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4234 : PLift (Upto 4234) := ⟨extend 1 b4233.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4235 : PLift (Upto 4235) := ⟨extend 1 b4234.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4236 : PLift (Upto 4236) := ⟨extend 1 b4235.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4237 : PLift (Upto 4237) := ⟨extend 1 b4236.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4238 : PLift (Upto 4238) := ⟨extend 1 b4237.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4239 : PLift (Upto 4239) := ⟨extend 1 b4238.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4240 : PLift (Upto 4240) := ⟨extend 1 b4239.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4241 : PLift (Upto 4241) := ⟨extend 1 b4240.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4242 : PLift (Upto 4242) := ⟨extend 1 b4241.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4243 : PLift (Upto 4243) := ⟨extend 1 b4242.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4244 : PLift (Upto 4244) := ⟨extend 1 b4243.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4245 : PLift (Upto 4245) := ⟨extend 1 b4244.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4246 : PLift (Upto 4246) := ⟨extend 1 b4245.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4247 : PLift (Upto 4247) := ⟨extend 1 b4246.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4248 : PLift (Upto 4248) := ⟨extend 1 b4247.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4249 : PLift (Upto 4249) := ⟨extend 1 b4248.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4250 : PLift (Upto 4250) := ⟨extend 1 b4249.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4251 : PLift (Upto 4251) := ⟨extend 1 b4250.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4252 : PLift (Upto 4252) := ⟨extend 1 b4251.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4253 : PLift (Upto 4253) := ⟨extend 1 b4252.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4254 : PLift (Upto 4254) := ⟨extend 1 b4253.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4255 : PLift (Upto 4255) := ⟨extend 1 b4254.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4256 : PLift (Upto 4256) := ⟨extend 1 b4255.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4257 : PLift (Upto 4257) := ⟨extend 1 b4256.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4258 : PLift (Upto 4258) := ⟨extend 1 b4257.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4259 : PLift (Upto 4259) := ⟨extend 1 b4258.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4260 : PLift (Upto 4260) := ⟨extend 1 b4259.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4261 : PLift (Upto 4261) := ⟨extend 1 b4260.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4262 : PLift (Upto 4262) := ⟨extend 1 b4261.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4263 : PLift (Upto 4263) := ⟨extend 1 b4262.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4264 : PLift (Upto 4264) := ⟨extend 1 b4263.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4265 : PLift (Upto 4265) := ⟨extend 1 b4264.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4266 : PLift (Upto 4266) := ⟨extend 1 b4265.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4267 : PLift (Upto 4267) := ⟨extend 1 b4266.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4268 : PLift (Upto 4268) := ⟨extend 1 b4267.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4269 : PLift (Upto 4269) := ⟨extend 1 b4268.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4270 : PLift (Upto 4270) := ⟨extend 1 b4269.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4271 : PLift (Upto 4271) := ⟨extend 1 b4270.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4272 : PLift (Upto 4272) := ⟨extend 1 b4271.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4273 : PLift (Upto 4273) := ⟨extend 1 b4272.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4274 : PLift (Upto 4274) := ⟨extend 1 b4273.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4275 : PLift (Upto 4275) := ⟨extend 1 b4274.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4276 : PLift (Upto 4276) := ⟨extend 1 b4275.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4277 : PLift (Upto 4277) := ⟨extend 1 b4276.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4278 : PLift (Upto 4278) := ⟨extend 1 b4277.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4279 : PLift (Upto 4279) := ⟨extend 1 b4278.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4280 : PLift (Upto 4280) := ⟨extend 1 b4279.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4281 : PLift (Upto 4281) := ⟨extend 1 b4280.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4282 : PLift (Upto 4282) := ⟨extend 1 b4281.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4283 : PLift (Upto 4283) := ⟨extend 1 b4282.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4284 : PLift (Upto 4284) := ⟨extend 1 b4283.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4285 : PLift (Upto 4285) := ⟨extend 1 b4284.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4286 : PLift (Upto 4286) := ⟨extend 1 b4285.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4287 : PLift (Upto 4287) := ⟨extend 1 b4286.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4288 : PLift (Upto 4288) := ⟨extend 1 b4287.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4289 : PLift (Upto 4289) := ⟨extend 1 b4288.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4290 : PLift (Upto 4290) := ⟨extend 1 b4289.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4291 : PLift (Upto 4291) := ⟨extend 1 b4290.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4292 : PLift (Upto 4292) := ⟨extend 1 b4291.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4293 : PLift (Upto 4293) := ⟨extend 1 b4292.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4294 : PLift (Upto 4294) := ⟨extend 1 b4293.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4295 : PLift (Upto 4295) := ⟨extend 1 b4294.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4296 : PLift (Upto 4296) := ⟨extend 1 b4295.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4297 : PLift (Upto 4297) := ⟨extend 1 b4296.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4298 : PLift (Upto 4298) := ⟨extend 1 b4297.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4299 : PLift (Upto 4299) := ⟨extend 1 b4298.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4300 : PLift (Upto 4300) := ⟨extend 1 b4299.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4301 : PLift (Upto 4301) := ⟨extend 1 b4300.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4302 : PLift (Upto 4302) := ⟨extend 1 b4301.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4303 : PLift (Upto 4303) := ⟨extend 1 b4302.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4304 : PLift (Upto 4304) := ⟨extend 1 b4303.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4305 : PLift (Upto 4305) := ⟨extend 1 b4304.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4306 : PLift (Upto 4306) := ⟨extend 1 b4305.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4307 : PLift (Upto 4307) := ⟨extend 1 b4306.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4308 : PLift (Upto 4308) := ⟨extend 1 b4307.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4309 : PLift (Upto 4309) := ⟨extend 1 b4308.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4310 : PLift (Upto 4310) := ⟨extend 1 b4309.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4311 : PLift (Upto 4311) := ⟨extend 1 b4310.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4312 : PLift (Upto 4312) := ⟨extend 1 b4311.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4313 : PLift (Upto 4313) := ⟨extend 1 b4312.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4314 : PLift (Upto 4314) := ⟨extend 1 b4313.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4315 : PLift (Upto 4315) := ⟨extend 1 b4314.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4316 : PLift (Upto 4316) := ⟨extend 1 b4315.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4317 : PLift (Upto 4317) := ⟨extend 1 b4316.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4318 : PLift (Upto 4318) := ⟨extend 1 b4317.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4319 : PLift (Upto 4319) := ⟨extend 1 b4318.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4320 : PLift (Upto 4320) := ⟨extend 1 b4319.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4321 : PLift (Upto 4321) := ⟨extend 1 b4320.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4322 : PLift (Upto 4322) := ⟨extend 1 b4321.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4323 : PLift (Upto 4323) := ⟨extend 1 b4322.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4324 : PLift (Upto 4324) := ⟨extend 1 b4323.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4325 : PLift (Upto 4325) := ⟨extend 1 b4324.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4326 : PLift (Upto 4326) := ⟨extend 1 b4325.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4327 : PLift (Upto 4327) := ⟨extend 1 b4326.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4328 : PLift (Upto 4328) := ⟨extend 1 b4327.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4329 : PLift (Upto 4329) := ⟨extend 1 b4328.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4330 : PLift (Upto 4330) := ⟨extend 1 b4329.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4331 : PLift (Upto 4331) := ⟨extend 1 b4330.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4332 : PLift (Upto 4332) := ⟨extend 1 b4331.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4333 : PLift (Upto 4333) := ⟨extend 1 b4332.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4334 : PLift (Upto 4334) := ⟨extend 1 b4333.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4335 : PLift (Upto 4335) := ⟨extend 1 b4334.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4336 : PLift (Upto 4336) := ⟨extend 1 b4335.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4337 : PLift (Upto 4337) := ⟨extend 1 b4336.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4338 : PLift (Upto 4338) := ⟨extend 1 b4337.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4339 : PLift (Upto 4339) := ⟨extend 1 b4338.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4340 : PLift (Upto 4340) := ⟨extend 1 b4339.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4341 : PLift (Upto 4341) := ⟨extend 1 b4340.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4342 : PLift (Upto 4342) := ⟨extend 1 b4341.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4343 : PLift (Upto 4343) := ⟨extend 1 b4342.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4344 : PLift (Upto 4344) := ⟨extend 1 b4343.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4345 : PLift (Upto 4345) := ⟨extend 1 b4344.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4346 : PLift (Upto 4346) := ⟨extend 1 b4345.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4347 : PLift (Upto 4347) := ⟨extend 1 b4346.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4348 : PLift (Upto 4348) := ⟨extend 1 b4347.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4349 : PLift (Upto 4349) := ⟨extend 1 b4348.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4350 : PLift (Upto 4350) := ⟨extend 1 b4349.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4351 : PLift (Upto 4351) := ⟨extend 1 b4350.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4352 : PLift (Upto 4352) := ⟨extend 1 b4351.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4353 : PLift (Upto 4353) := ⟨extend 1 b4352.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4354 : PLift (Upto 4354) := ⟨extend 1 b4353.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4355 : PLift (Upto 4355) := ⟨extend 1 b4354.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4356 : PLift (Upto 4356) := ⟨extend 1 b4355.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4357 : PLift (Upto 4357) := ⟨extend 1 b4356.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4358 : PLift (Upto 4358) := ⟨extend 1 b4357.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4359 : PLift (Upto 4359) := ⟨extend 1 b4358.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4360 : PLift (Upto 4360) := ⟨extend 1 b4359.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4361 : PLift (Upto 4361) := ⟨extend 1 b4360.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4362 : PLift (Upto 4362) := ⟨extend 1 b4361.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4363 : PLift (Upto 4363) := ⟨extend 1 b4362.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4364 : PLift (Upto 4364) := ⟨extend 1 b4363.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4365 : PLift (Upto 4365) := ⟨extend 1 b4364.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4366 : PLift (Upto 4366) := ⟨extend 1 b4365.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4367 : PLift (Upto 4367) := ⟨extend 1 b4366.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4368 : PLift (Upto 4368) := ⟨extend 1 b4367.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4369 : PLift (Upto 4369) := ⟨extend 1 b4368.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4370 : PLift (Upto 4370) := ⟨extend 1 b4369.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4371 : PLift (Upto 4371) := ⟨extend 1 b4370.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4372 : PLift (Upto 4372) := ⟨extend 1 b4371.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4373 : PLift (Upto 4373) := ⟨extend 1 b4372.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4374 : PLift (Upto 4374) := ⟨extend 1 b4373.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4375 : PLift (Upto 4375) := ⟨extend 1 b4374.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4376 : PLift (Upto 4376) := ⟨extend 1 b4375.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4377 : PLift (Upto 4377) := ⟨extend 1 b4376.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4378 : PLift (Upto 4378) := ⟨extend 1 b4377.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4379 : PLift (Upto 4379) := ⟨extend 1 b4378.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4380 : PLift (Upto 4380) := ⟨extend 1 b4379.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4381 : PLift (Upto 4381) := ⟨extend 1 b4380.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4382 : PLift (Upto 4382) := ⟨extend 1 b4381.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4383 : PLift (Upto 4383) := ⟨extend 1 b4382.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4384 : PLift (Upto 4384) := ⟨extend 1 b4383.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4385 : PLift (Upto 4385) := ⟨extend 1 b4384.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4386 : PLift (Upto 4386) := ⟨extend 1 b4385.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4387 : PLift (Upto 4387) := ⟨extend 1 b4386.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4388 : PLift (Upto 4388) := ⟨extend 1 b4387.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4389 : PLift (Upto 4389) := ⟨extend 1 b4388.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4390 : PLift (Upto 4390) := ⟨extend 1 b4389.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4391 : PLift (Upto 4391) := ⟨extend 1 b4390.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4392 : PLift (Upto 4392) := ⟨extend 1 b4391.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4393 : PLift (Upto 4393) := ⟨extend 1 b4392.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4394 : PLift (Upto 4394) := ⟨extend 1 b4393.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4395 : PLift (Upto 4395) := ⟨extend 1 b4394.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4396 : PLift (Upto 4396) := ⟨extend 1 b4395.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4397 : PLift (Upto 4397) := ⟨extend 1 b4396.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4398 : PLift (Upto 4398) := ⟨extend 1 b4397.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4399 : PLift (Upto 4399) := ⟨extend 1 b4398.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4400 : PLift (Upto 4400) := ⟨extend 1 b4399.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4401 : PLift (Upto 4401) := ⟨extend 1 b4400.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4402 : PLift (Upto 4402) := ⟨extend 1 b4401.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4403 : PLift (Upto 4403) := ⟨extend 1 b4402.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4404 : PLift (Upto 4404) := ⟨extend 1 b4403.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4405 : PLift (Upto 4405) := ⟨extend 1 b4404.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4406 : PLift (Upto 4406) := ⟨extend 1 b4405.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4407 : PLift (Upto 4407) := ⟨extend 1 b4406.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4408 : PLift (Upto 4408) := ⟨extend 1 b4407.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4409 : PLift (Upto 4409) := ⟨extend 1 b4408.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4410 : PLift (Upto 4410) := ⟨extend 1 b4409.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4411 : PLift (Upto 4411) := ⟨extend 1 b4410.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4412 : PLift (Upto 4412) := ⟨extend 1 b4411.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4413 : PLift (Upto 4413) := ⟨extend 1 b4412.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4414 : PLift (Upto 4414) := ⟨extend 1 b4413.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4415 : PLift (Upto 4415) := ⟨extend 1 b4414.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4416 : PLift (Upto 4416) := ⟨extend 1 b4415.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4417 : PLift (Upto 4417) := ⟨extend 1 b4416.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4418 : PLift (Upto 4418) := ⟨extend 1 b4417.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4419 : PLift (Upto 4419) := ⟨extend 1 b4418.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4420 : PLift (Upto 4420) := ⟨extend 1 b4419.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4421 : PLift (Upto 4421) := ⟨extend 1 b4420.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4422 : PLift (Upto 4422) := ⟨extend 1 b4421.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4423 : PLift (Upto 4423) := ⟨extend 1 b4422.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4424 : PLift (Upto 4424) := ⟨extend 1 b4423.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4425 : PLift (Upto 4425) := ⟨extend 1 b4424.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4426 : PLift (Upto 4426) := ⟨extend 1 b4425.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4427 : PLift (Upto 4427) := ⟨extend 1 b4426.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4428 : PLift (Upto 4428) := ⟨extend 1 b4427.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4429 : PLift (Upto 4429) := ⟨extend 1 b4428.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4430 : PLift (Upto 4430) := ⟨extend 1 b4429.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4431 : PLift (Upto 4431) := ⟨extend 1 b4430.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4432 : PLift (Upto 4432) := ⟨extend 1 b4431.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4433 : PLift (Upto 4433) := ⟨extend 1 b4432.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4434 : PLift (Upto 4434) := ⟨extend 1 b4433.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4435 : PLift (Upto 4435) := ⟨extend 1 b4434.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4436 : PLift (Upto 4436) := ⟨extend 1 b4435.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4437 : PLift (Upto 4437) := ⟨extend 1 b4436.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4438 : PLift (Upto 4438) := ⟨extend 1 b4437.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4439 : PLift (Upto 4439) := ⟨extend 1 b4438.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4440 : PLift (Upto 4440) := ⟨extend 1 b4439.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4441 : PLift (Upto 4441) := ⟨extend 1 b4440.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4442 : PLift (Upto 4442) := ⟨extend 1 b4441.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4443 : PLift (Upto 4443) := ⟨extend 1 b4442.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4444 : PLift (Upto 4444) := ⟨extend 1 b4443.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4445 : PLift (Upto 4445) := ⟨extend 1 b4444.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4446 : PLift (Upto 4446) := ⟨extend 1 b4445.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4447 : PLift (Upto 4447) := ⟨extend 1 b4446.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4448 : PLift (Upto 4448) := ⟨extend 1 b4447.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4449 : PLift (Upto 4449) := ⟨extend 1 b4448.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4450 : PLift (Upto 4450) := ⟨extend 1 b4449.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4451 : PLift (Upto 4451) := ⟨extend 1 b4450.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4452 : PLift (Upto 4452) := ⟨extend 1 b4451.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4453 : PLift (Upto 4453) := ⟨extend 1 b4452.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4454 : PLift (Upto 4454) := ⟨extend 1 b4453.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4455 : PLift (Upto 4455) := ⟨extend 1 b4454.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4456 : PLift (Upto 4456) := ⟨extend 1 b4455.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4457 : PLift (Upto 4457) := ⟨extend 1 b4456.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4458 : PLift (Upto 4458) := ⟨extend 1 b4457.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4459 : PLift (Upto 4459) := ⟨extend 1 b4458.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4460 : PLift (Upto 4460) := ⟨extend 1 b4459.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4461 : PLift (Upto 4461) := ⟨extend 1 b4460.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4462 : PLift (Upto 4462) := ⟨extend 1 b4461.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4463 : PLift (Upto 4463) := ⟨extend 1 b4462.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4464 : PLift (Upto 4464) := ⟨extend 1 b4463.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4465 : PLift (Upto 4465) := ⟨extend 1 b4464.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4466 : PLift (Upto 4466) := ⟨extend 1 b4465.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4467 : PLift (Upto 4467) := ⟨extend 1 b4466.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4468 : PLift (Upto 4468) := ⟨extend 1 b4467.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4469 : PLift (Upto 4469) := ⟨extend 1 b4468.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4470 : PLift (Upto 4470) := ⟨extend 1 b4469.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4471 : PLift (Upto 4471) := ⟨extend 1 b4470.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4472 : PLift (Upto 4472) := ⟨extend 1 b4471.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4473 : PLift (Upto 4473) := ⟨extend 1 b4472.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4474 : PLift (Upto 4474) := ⟨extend 1 b4473.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4475 : PLift (Upto 4475) := ⟨extend 1 b4474.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4476 : PLift (Upto 4476) := ⟨extend 1 b4475.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4477 : PLift (Upto 4477) := ⟨extend 1 b4476.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4478 : PLift (Upto 4478) := ⟨extend 1 b4477.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4479 : PLift (Upto 4479) := ⟨extend 1 b4478.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4480 : PLift (Upto 4480) := ⟨extend 1 b4479.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4481 : PLift (Upto 4481) := ⟨extend 1 b4480.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4482 : PLift (Upto 4482) := ⟨extend 1 b4481.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4483 : PLift (Upto 4483) := ⟨extend 1 b4482.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4484 : PLift (Upto 4484) := ⟨extend 1 b4483.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4485 : PLift (Upto 4485) := ⟨extend 1 b4484.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4486 : PLift (Upto 4486) := ⟨extend 1 b4485.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4487 : PLift (Upto 4487) := ⟨extend 1 b4486.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4488 : PLift (Upto 4488) := ⟨extend 1 b4487.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4489 : PLift (Upto 4489) := ⟨extend 1 b4488.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4490 : PLift (Upto 4490) := ⟨extend 1 b4489.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4491 : PLift (Upto 4491) := ⟨extend 1 b4490.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4492 : PLift (Upto 4492) := ⟨extend 1 b4491.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4493 : PLift (Upto 4493) := ⟨extend 1 b4492.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4494 : PLift (Upto 4494) := ⟨extend 1 b4493.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4495 : PLift (Upto 4495) := ⟨extend 1 b4494.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4496 : PLift (Upto 4496) := ⟨extend 1 b4495.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4497 : PLift (Upto 4497) := ⟨extend 1 b4496.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4498 : PLift (Upto 4498) := ⟨extend 1 b4497.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4499 : PLift (Upto 4499) := ⟨extend 1 b4498.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4500 : PLift (Upto 4500) := ⟨extend 1 b4499.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4501 : PLift (Upto 4501) := ⟨extend 1 b4500.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4502 : PLift (Upto 4502) := ⟨extend 1 b4501.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4503 : PLift (Upto 4503) := ⟨extend 1 b4502.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4504 : PLift (Upto 4504) := ⟨extend 1 b4503.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4505 : PLift (Upto 4505) := ⟨extend 1 b4504.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4506 : PLift (Upto 4506) := ⟨extend 1 b4505.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4507 : PLift (Upto 4507) := ⟨extend 1 b4506.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4508 : PLift (Upto 4508) := ⟨extend 1 b4507.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4509 : PLift (Upto 4509) := ⟨extend 1 b4508.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4510 : PLift (Upto 4510) := ⟨extend 1 b4509.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4511 : PLift (Upto 4511) := ⟨extend 1 b4510.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4512 : PLift (Upto 4512) := ⟨extend 1 b4511.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4513 : PLift (Upto 4513) := ⟨extend 1 b4512.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4514 : PLift (Upto 4514) := ⟨extend 1 b4513.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4515 : PLift (Upto 4515) := ⟨extend 1 b4514.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4516 : PLift (Upto 4516) := ⟨extend 1 b4515.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4517 : PLift (Upto 4517) := ⟨extend 1 b4516.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4518 : PLift (Upto 4518) := ⟨extend 1 b4517.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4519 : PLift (Upto 4519) := ⟨extend 1 b4518.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4520 : PLift (Upto 4520) := ⟨extend 1 b4519.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4521 : PLift (Upto 4521) := ⟨extend 1 b4520.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4522 : PLift (Upto 4522) := ⟨extend 1 b4521.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4523 : PLift (Upto 4523) := ⟨extend 1 b4522.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4524 : PLift (Upto 4524) := ⟨extend 1 b4523.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4525 : PLift (Upto 4525) := ⟨extend 1 b4524.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4526 : PLift (Upto 4526) := ⟨extend 1 b4525.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4527 : PLift (Upto 4527) := ⟨extend 1 b4526.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4528 : PLift (Upto 4528) := ⟨extend 1 b4527.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4529 : PLift (Upto 4529) := ⟨extend 1 b4528.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4530 : PLift (Upto 4530) := ⟨extend 1 b4529.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4531 : PLift (Upto 4531) := ⟨extend 1 b4530.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4532 : PLift (Upto 4532) := ⟨extend 1 b4531.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4533 : PLift (Upto 4533) := ⟨extend 1 b4532.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4534 : PLift (Upto 4534) := ⟨extend 1 b4533.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4535 : PLift (Upto 4535) := ⟨extend 1 b4534.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4536 : PLift (Upto 4536) := ⟨extend 1 b4535.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4537 : PLift (Upto 4537) := ⟨extend 1 b4536.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4538 : PLift (Upto 4538) := ⟨extend 1 b4537.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4539 : PLift (Upto 4539) := ⟨extend 1 b4538.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4540 : PLift (Upto 4540) := ⟨extend 1 b4539.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4541 : PLift (Upto 4541) := ⟨extend 1 b4540.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4542 : PLift (Upto 4542) := ⟨extend 1 b4541.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4543 : PLift (Upto 4543) := ⟨extend 1 b4542.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4544 : PLift (Upto 4544) := ⟨extend 1 b4543.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4545 : PLift (Upto 4545) := ⟨extend 1 b4544.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4546 : PLift (Upto 4546) := ⟨extend 1 b4545.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4547 : PLift (Upto 4547) := ⟨extend 1 b4546.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4548 : PLift (Upto 4548) := ⟨extend 1 b4547.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4549 : PLift (Upto 4549) := ⟨extend 1 b4548.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4550 : PLift (Upto 4550) := ⟨extend 1 b4549.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4551 : PLift (Upto 4551) := ⟨extend 1 b4550.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4552 : PLift (Upto 4552) := ⟨extend 1 b4551.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4553 : PLift (Upto 4553) := ⟨extend 1 b4552.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4554 : PLift (Upto 4554) := ⟨extend 1 b4553.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4555 : PLift (Upto 4555) := ⟨extend 1 b4554.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4556 : PLift (Upto 4556) := ⟨extend 1 b4555.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4557 : PLift (Upto 4557) := ⟨extend 1 b4556.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4558 : PLift (Upto 4558) := ⟨extend 1 b4557.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4559 : PLift (Upto 4559) := ⟨extend 1 b4558.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4560 : PLift (Upto 4560) := ⟨extend 1 b4559.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4561 : PLift (Upto 4561) := ⟨extend 1 b4560.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4562 : PLift (Upto 4562) := ⟨extend 1 b4561.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4563 : PLift (Upto 4563) := ⟨extend 1 b4562.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4564 : PLift (Upto 4564) := ⟨extend 1 b4563.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4565 : PLift (Upto 4565) := ⟨extend 1 b4564.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4566 : PLift (Upto 4566) := ⟨extend 1 b4565.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4567 : PLift (Upto 4567) := ⟨extend 1 b4566.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4568 : PLift (Upto 4568) := ⟨extend 1 b4567.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4569 : PLift (Upto 4569) := ⟨extend 1 b4568.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4570 : PLift (Upto 4570) := ⟨extend 1 b4569.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4571 : PLift (Upto 4571) := ⟨extend 1 b4570.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4572 : PLift (Upto 4572) := ⟨extend 1 b4571.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4573 : PLift (Upto 4573) := ⟨extend 1 b4572.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4574 : PLift (Upto 4574) := ⟨extend 1 b4573.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4575 : PLift (Upto 4575) := ⟨extend 1 b4574.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4576 : PLift (Upto 4576) := ⟨extend 1 b4575.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4577 : PLift (Upto 4577) := ⟨extend 1 b4576.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4578 : PLift (Upto 4578) := ⟨extend 1 b4577.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4579 : PLift (Upto 4579) := ⟨extend 1 b4578.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4580 : PLift (Upto 4580) := ⟨extend 1 b4579.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4581 : PLift (Upto 4581) := ⟨extend 1 b4580.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4582 : PLift (Upto 4582) := ⟨extend 1 b4581.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4583 : PLift (Upto 4583) := ⟨extend 1 b4582.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4584 : PLift (Upto 4584) := ⟨extend 1 b4583.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4585 : PLift (Upto 4585) := ⟨extend 1 b4584.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4586 : PLift (Upto 4586) := ⟨extend 1 b4585.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4587 : PLift (Upto 4587) := ⟨extend 1 b4586.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4588 : PLift (Upto 4588) := ⟨extend 1 b4587.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4589 : PLift (Upto 4589) := ⟨extend 1 b4588.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4590 : PLift (Upto 4590) := ⟨extend 1 b4589.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4591 : PLift (Upto 4591) := ⟨extend 1 b4590.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4592 : PLift (Upto 4592) := ⟨extend 1 b4591.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4593 : PLift (Upto 4593) := ⟨extend 1 b4592.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4594 : PLift (Upto 4594) := ⟨extend 1 b4593.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4595 : PLift (Upto 4595) := ⟨extend 1 b4594.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4596 : PLift (Upto 4596) := ⟨extend 1 b4595.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4597 : PLift (Upto 4597) := ⟨extend 1 b4596.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4598 : PLift (Upto 4598) := ⟨extend 1 b4597.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4599 : PLift (Upto 4599) := ⟨extend 1 b4598.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4600 : PLift (Upto 4600) := ⟨extend 1 b4599.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4601 : PLift (Upto 4601) := ⟨extend 1 b4600.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4602 : PLift (Upto 4602) := ⟨extend 1 b4601.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4603 : PLift (Upto 4603) := ⟨extend 1 b4602.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4604 : PLift (Upto 4604) := ⟨extend 1 b4603.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4605 : PLift (Upto 4605) := ⟨extend 1 b4604.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4606 : PLift (Upto 4606) := ⟨extend 1 b4605.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4607 : PLift (Upto 4607) := ⟨extend 1 b4606.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4608 : PLift (Upto 4608) := ⟨extend 1 b4607.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4609 : PLift (Upto 4609) := ⟨extend 1 b4608.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4610 : PLift (Upto 4610) := ⟨extend 1 b4609.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4611 : PLift (Upto 4611) := ⟨extend 1 b4610.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4612 : PLift (Upto 4612) := ⟨extend 1 b4611.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4613 : PLift (Upto 4613) := ⟨extend 1 b4612.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4614 : PLift (Upto 4614) := ⟨extend 1 b4613.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4615 : PLift (Upto 4615) := ⟨extend 1 b4614.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4616 : PLift (Upto 4616) := ⟨extend 1 b4615.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4617 : PLift (Upto 4617) := ⟨extend 1 b4616.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4618 : PLift (Upto 4618) := ⟨extend 1 b4617.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4619 : PLift (Upto 4619) := ⟨extend 1 b4618.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4620 : PLift (Upto 4620) := ⟨extend 1 b4619.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4621 : PLift (Upto 4621) := ⟨extend 1 b4620.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4622 : PLift (Upto 4622) := ⟨extend 1 b4621.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4623 : PLift (Upto 4623) := ⟨extend 1 b4622.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4624 : PLift (Upto 4624) := ⟨extend 1 b4623.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4625 : PLift (Upto 4625) := ⟨extend 1 b4624.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4626 : PLift (Upto 4626) := ⟨extend 1 b4625.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4627 : PLift (Upto 4627) := ⟨extend 1 b4626.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4628 : PLift (Upto 4628) := ⟨extend 1 b4627.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4629 : PLift (Upto 4629) := ⟨extend 1 b4628.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4630 : PLift (Upto 4630) := ⟨extend 1 b4629.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4631 : PLift (Upto 4631) := ⟨extend 1 b4630.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4632 : PLift (Upto 4632) := ⟨extend 1 b4631.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4633 : PLift (Upto 4633) := ⟨extend 1 b4632.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4634 : PLift (Upto 4634) := ⟨extend 1 b4633.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4635 : PLift (Upto 4635) := ⟨extend 1 b4634.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4636 : PLift (Upto 4636) := ⟨extend 1 b4635.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4637 : PLift (Upto 4637) := ⟨extend 1 b4636.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4638 : PLift (Upto 4638) := ⟨extend 1 b4637.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4639 : PLift (Upto 4639) := ⟨extend 1 b4638.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4640 : PLift (Upto 4640) := ⟨extend 1 b4639.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4641 : PLift (Upto 4641) := ⟨extend 1 b4640.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4642 : PLift (Upto 4642) := ⟨extend 1 b4641.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4643 : PLift (Upto 4643) := ⟨extend 1 b4642.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4644 : PLift (Upto 4644) := ⟨extend 1 b4643.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4645 : PLift (Upto 4645) := ⟨extend 1 b4644.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4646 : PLift (Upto 4646) := ⟨extend 1 b4645.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4647 : PLift (Upto 4647) := ⟨extend 1 b4646.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4648 : PLift (Upto 4648) := ⟨extend 1 b4647.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4649 : PLift (Upto 4649) := ⟨extend 1 b4648.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4650 : PLift (Upto 4650) := ⟨extend 1 b4649.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4651 : PLift (Upto 4651) := ⟨extend 1 b4650.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4652 : PLift (Upto 4652) := ⟨extend 1 b4651.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4653 : PLift (Upto 4653) := ⟨extend 1 b4652.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4654 : PLift (Upto 4654) := ⟨extend 1 b4653.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4655 : PLift (Upto 4655) := ⟨extend 1 b4654.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4656 : PLift (Upto 4656) := ⟨extend 1 b4655.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4657 : PLift (Upto 4657) := ⟨extend 1 b4656.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4658 : PLift (Upto 4658) := ⟨extend 1 b4657.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4659 : PLift (Upto 4659) := ⟨extend 1 b4658.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4660 : PLift (Upto 4660) := ⟨extend 1 b4659.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4661 : PLift (Upto 4661) := ⟨extend 1 b4660.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4662 : PLift (Upto 4662) := ⟨extend 1 b4661.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4663 : PLift (Upto 4663) := ⟨extend 1 b4662.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4664 : PLift (Upto 4664) := ⟨extend 1 b4663.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4665 : PLift (Upto 4665) := ⟨extend 1 b4664.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4666 : PLift (Upto 4666) := ⟨extend 1 b4665.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4667 : PLift (Upto 4667) := ⟨extend 1 b4666.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4668 : PLift (Upto 4668) := ⟨extend 1 b4667.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4669 : PLift (Upto 4669) := ⟨extend 1 b4668.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4670 : PLift (Upto 4670) := ⟨extend 1 b4669.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4671 : PLift (Upto 4671) := ⟨extend 1 b4670.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4672 : PLift (Upto 4672) := ⟨extend 1 b4671.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4673 : PLift (Upto 4673) := ⟨extend 1 b4672.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4674 : PLift (Upto 4674) := ⟨extend 1 b4673.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4675 : PLift (Upto 4675) := ⟨extend 1 b4674.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4676 : PLift (Upto 4676) := ⟨extend 1 b4675.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4677 : PLift (Upto 4677) := ⟨extend 1 b4676.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4678 : PLift (Upto 4678) := ⟨extend 1 b4677.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4679 : PLift (Upto 4679) := ⟨extend 1 b4678.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4680 : PLift (Upto 4680) := ⟨extend 1 b4679.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4681 : PLift (Upto 4681) := ⟨extend 1 b4680.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4682 : PLift (Upto 4682) := ⟨extend 1 b4681.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4683 : PLift (Upto 4683) := ⟨extend 1 b4682.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4684 : PLift (Upto 4684) := ⟨extend 1 b4683.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4685 : PLift (Upto 4685) := ⟨extend 1 b4684.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4686 : PLift (Upto 4686) := ⟨extend 1 b4685.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4687 : PLift (Upto 4687) := ⟨extend 1 b4686.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4688 : PLift (Upto 4688) := ⟨extend 1 b4687.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4689 : PLift (Upto 4689) := ⟨extend 1 b4688.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4690 : PLift (Upto 4690) := ⟨extend 1 b4689.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4691 : PLift (Upto 4691) := ⟨extend 1 b4690.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4692 : PLift (Upto 4692) := ⟨extend 1 b4691.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4693 : PLift (Upto 4693) := ⟨extend 1 b4692.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4694 : PLift (Upto 4694) := ⟨extend 1 b4693.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4695 : PLift (Upto 4695) := ⟨extend 1 b4694.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4696 : PLift (Upto 4696) := ⟨extend 1 b4695.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4697 : PLift (Upto 4697) := ⟨extend 1 b4696.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4698 : PLift (Upto 4698) := ⟨extend 1 b4697.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4699 : PLift (Upto 4699) := ⟨extend 1 b4698.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4700 : PLift (Upto 4700) := ⟨extend 1 b4699.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4701 : PLift (Upto 4701) := ⟨extend 1 b4700.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4702 : PLift (Upto 4702) := ⟨extend 1 b4701.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4703 : PLift (Upto 4703) := ⟨extend 1 b4702.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4704 : PLift (Upto 4704) := ⟨extend 1 b4703.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4705 : PLift (Upto 4705) := ⟨extend 1 b4704.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4706 : PLift (Upto 4706) := ⟨extend 1 b4705.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4707 : PLift (Upto 4707) := ⟨extend 1 b4706.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4708 : PLift (Upto 4708) := ⟨extend 1 b4707.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4709 : PLift (Upto 4709) := ⟨extend 1 b4708.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4710 : PLift (Upto 4710) := ⟨extend 1 b4709.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4711 : PLift (Upto 4711) := ⟨extend 1 b4710.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4712 : PLift (Upto 4712) := ⟨extend 1 b4711.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4713 : PLift (Upto 4713) := ⟨extend 1 b4712.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4714 : PLift (Upto 4714) := ⟨extend 1 b4713.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4715 : PLift (Upto 4715) := ⟨extend 1 b4714.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4716 : PLift (Upto 4716) := ⟨extend 1 b4715.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4717 : PLift (Upto 4717) := ⟨extend 1 b4716.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4718 : PLift (Upto 4718) := ⟨extend 1 b4717.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4719 : PLift (Upto 4719) := ⟨extend 1 b4718.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4720 : PLift (Upto 4720) := ⟨extend 1 b4719.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4721 : PLift (Upto 4721) := ⟨extend 1 b4720.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4722 : PLift (Upto 4722) := ⟨extend 1 b4721.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4723 : PLift (Upto 4723) := ⟨extend 1 b4722.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4724 : PLift (Upto 4724) := ⟨extend 1 b4723.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4725 : PLift (Upto 4725) := ⟨extend 1 b4724.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4726 : PLift (Upto 4726) := ⟨extend 1 b4725.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4727 : PLift (Upto 4727) := ⟨extend 1 b4726.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4728 : PLift (Upto 4728) := ⟨extend 1 b4727.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4729 : PLift (Upto 4729) := ⟨extend 1 b4728.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4730 : PLift (Upto 4730) := ⟨extend 1 b4729.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4731 : PLift (Upto 4731) := ⟨extend 1 b4730.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4732 : PLift (Upto 4732) := ⟨extend 1 b4731.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4733 : PLift (Upto 4733) := ⟨extend 1 b4732.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4734 : PLift (Upto 4734) := ⟨extend 1 b4733.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4735 : PLift (Upto 4735) := ⟨extend 1 b4734.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4736 : PLift (Upto 4736) := ⟨extend 1 b4735.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4737 : PLift (Upto 4737) := ⟨extend 1 b4736.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4738 : PLift (Upto 4738) := ⟨extend 1 b4737.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4739 : PLift (Upto 4739) := ⟨extend 1 b4738.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4740 : PLift (Upto 4740) := ⟨extend 1 b4739.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4741 : PLift (Upto 4741) := ⟨extend 1 b4740.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4742 : PLift (Upto 4742) := ⟨extend 1 b4741.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4743 : PLift (Upto 4743) := ⟨extend 1 b4742.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4744 : PLift (Upto 4744) := ⟨extend 1 b4743.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4745 : PLift (Upto 4745) := ⟨extend 1 b4744.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4746 : PLift (Upto 4746) := ⟨extend 1 b4745.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4747 : PLift (Upto 4747) := ⟨extend 1 b4746.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4748 : PLift (Upto 4748) := ⟨extend 1 b4747.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4749 : PLift (Upto 4749) := ⟨extend 1 b4748.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4750 : PLift (Upto 4750) := ⟨extend 1 b4749.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4751 : PLift (Upto 4751) := ⟨extend 1 b4750.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4752 : PLift (Upto 4752) := ⟨extend 1 b4751.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4753 : PLift (Upto 4753) := ⟨extend 1 b4752.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4754 : PLift (Upto 4754) := ⟨extend 1 b4753.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4755 : PLift (Upto 4755) := ⟨extend 1 b4754.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4756 : PLift (Upto 4756) := ⟨extend 1 b4755.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4757 : PLift (Upto 4757) := ⟨extend 1 b4756.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4758 : PLift (Upto 4758) := ⟨extend 1 b4757.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4759 : PLift (Upto 4759) := ⟨extend 1 b4758.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4760 : PLift (Upto 4760) := ⟨extend 1 b4759.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4761 : PLift (Upto 4761) := ⟨extend 1 b4760.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4762 : PLift (Upto 4762) := ⟨extend 1 b4761.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4763 : PLift (Upto 4763) := ⟨extend 1 b4762.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4764 : PLift (Upto 4764) := ⟨extend 1 b4763.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4765 : PLift (Upto 4765) := ⟨extend 1 b4764.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4766 : PLift (Upto 4766) := ⟨extend 1 b4765.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4767 : PLift (Upto 4767) := ⟨extend 1 b4766.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4768 : PLift (Upto 4768) := ⟨extend 1 b4767.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4769 : PLift (Upto 4769) := ⟨extend 1 b4768.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4770 : PLift (Upto 4770) := ⟨extend 1 b4769.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4771 : PLift (Upto 4771) := ⟨extend 1 b4770.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4772 : PLift (Upto 4772) := ⟨extend 1 b4771.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4773 : PLift (Upto 4773) := ⟨extend 1 b4772.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4774 : PLift (Upto 4774) := ⟨extend 1 b4773.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4775 : PLift (Upto 4775) := ⟨extend 1 b4774.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4776 : PLift (Upto 4776) := ⟨extend 1 b4775.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4777 : PLift (Upto 4777) := ⟨extend 1 b4776.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4778 : PLift (Upto 4778) := ⟨extend 1 b4777.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4779 : PLift (Upto 4779) := ⟨extend 1 b4778.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4780 : PLift (Upto 4780) := ⟨extend 1 b4779.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4781 : PLift (Upto 4781) := ⟨extend 1 b4780.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4782 : PLift (Upto 4782) := ⟨extend 1 b4781.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4783 : PLift (Upto 4783) := ⟨extend 1 b4782.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4784 : PLift (Upto 4784) := ⟨extend 1 b4783.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4785 : PLift (Upto 4785) := ⟨extend 1 b4784.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4786 : PLift (Upto 4786) := ⟨extend 1 b4785.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4787 : PLift (Upto 4787) := ⟨extend 1 b4786.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4788 : PLift (Upto 4788) := ⟨extend 1 b4787.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4789 : PLift (Upto 4789) := ⟨extend 1 b4788.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4790 : PLift (Upto 4790) := ⟨extend 1 b4789.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4791 : PLift (Upto 4791) := ⟨extend 1 b4790.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4792 : PLift (Upto 4792) := ⟨extend 1 b4791.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4793 : PLift (Upto 4793) := ⟨extend 1 b4792.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4794 : PLift (Upto 4794) := ⟨extend 1 b4793.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4795 : PLift (Upto 4795) := ⟨extend 1 b4794.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4796 : PLift (Upto 4796) := ⟨extend 1 b4795.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4797 : PLift (Upto 4797) := ⟨extend 1 b4796.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4798 : PLift (Upto 4798) := ⟨extend 1 b4797.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4799 : PLift (Upto 4799) := ⟨extend 1 b4798.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4800 : PLift (Upto 4800) := ⟨extend 1 b4799.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4801 : PLift (Upto 4801) := ⟨extend 1 b4800.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4802 : PLift (Upto 4802) := ⟨extend 1 b4801.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4803 : PLift (Upto 4803) := ⟨extend 1 b4802.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4804 : PLift (Upto 4804) := ⟨extend 1 b4803.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4805 : PLift (Upto 4805) := ⟨extend 1 b4804.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4806 : PLift (Upto 4806) := ⟨extend 1 b4805.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4807 : PLift (Upto 4807) := ⟨extend 1 b4806.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4808 : PLift (Upto 4808) := ⟨extend 1 b4807.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4809 : PLift (Upto 4809) := ⟨extend 1 b4808.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4810 : PLift (Upto 4810) := ⟨extend 1 b4809.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4811 : PLift (Upto 4811) := ⟨extend 1 b4810.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4812 : PLift (Upto 4812) := ⟨extend 1 b4811.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4813 : PLift (Upto 4813) := ⟨extend 1 b4812.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4814 : PLift (Upto 4814) := ⟨extend 1 b4813.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4815 : PLift (Upto 4815) := ⟨extend 1 b4814.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4816 : PLift (Upto 4816) := ⟨extend 1 b4815.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4817 : PLift (Upto 4817) := ⟨extend 1 b4816.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4818 : PLift (Upto 4818) := ⟨extend 1 b4817.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4819 : PLift (Upto 4819) := ⟨extend 1 b4818.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4820 : PLift (Upto 4820) := ⟨extend 1 b4819.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4821 : PLift (Upto 4821) := ⟨extend 1 b4820.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4822 : PLift (Upto 4822) := ⟨extend 1 b4821.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4823 : PLift (Upto 4823) := ⟨extend 1 b4822.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4824 : PLift (Upto 4824) := ⟨extend 1 b4823.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4825 : PLift (Upto 4825) := ⟨extend 1 b4824.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4826 : PLift (Upto 4826) := ⟨extend 1 b4825.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4827 : PLift (Upto 4827) := ⟨extend 1 b4826.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4828 : PLift (Upto 4828) := ⟨extend 1 b4827.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4829 : PLift (Upto 4829) := ⟨extend 1 b4828.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4830 : PLift (Upto 4830) := ⟨extend 1 b4829.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4831 : PLift (Upto 4831) := ⟨extend 1 b4830.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4832 : PLift (Upto 4832) := ⟨extend 1 b4831.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4833 : PLift (Upto 4833) := ⟨extend 1 b4832.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4834 : PLift (Upto 4834) := ⟨extend 1 b4833.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4835 : PLift (Upto 4835) := ⟨extend 1 b4834.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4836 : PLift (Upto 4836) := ⟨extend 1 b4835.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4837 : PLift (Upto 4837) := ⟨extend 1 b4836.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4838 : PLift (Upto 4838) := ⟨extend 1 b4837.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4839 : PLift (Upto 4839) := ⟨extend 1 b4838.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4840 : PLift (Upto 4840) := ⟨extend 1 b4839.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4841 : PLift (Upto 4841) := ⟨extend 1 b4840.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4842 : PLift (Upto 4842) := ⟨extend 1 b4841.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4843 : PLift (Upto 4843) := ⟨extend 1 b4842.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4844 : PLift (Upto 4844) := ⟨extend 1 b4843.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4845 : PLift (Upto 4845) := ⟨extend 1 b4844.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4846 : PLift (Upto 4846) := ⟨extend 1 b4845.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4847 : PLift (Upto 4847) := ⟨extend 1 b4846.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4848 : PLift (Upto 4848) := ⟨extend 1 b4847.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4849 : PLift (Upto 4849) := ⟨extend 1 b4848.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4850 : PLift (Upto 4850) := ⟨extend 1 b4849.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4851 : PLift (Upto 4851) := ⟨extend 1 b4850.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4852 : PLift (Upto 4852) := ⟨extend 1 b4851.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4853 : PLift (Upto 4853) := ⟨extend 1 b4852.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4854 : PLift (Upto 4854) := ⟨extend 1 b4853.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4855 : PLift (Upto 4855) := ⟨extend 1 b4854.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4856 : PLift (Upto 4856) := ⟨extend 1 b4855.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4857 : PLift (Upto 4857) := ⟨extend 1 b4856.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4858 : PLift (Upto 4858) := ⟨extend 1 b4857.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4859 : PLift (Upto 4859) := ⟨extend 1 b4858.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4860 : PLift (Upto 4860) := ⟨extend 1 b4859.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4861 : PLift (Upto 4861) := ⟨extend 1 b4860.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4862 : PLift (Upto 4862) := ⟨extend 1 b4861.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4863 : PLift (Upto 4863) := ⟨extend 1 b4862.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4864 : PLift (Upto 4864) := ⟨extend 1 b4863.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4865 : PLift (Upto 4865) := ⟨extend 1 b4864.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4866 : PLift (Upto 4866) := ⟨extend 1 b4865.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4867 : PLift (Upto 4867) := ⟨extend 1 b4866.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4868 : PLift (Upto 4868) := ⟨extend 1 b4867.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4869 : PLift (Upto 4869) := ⟨extend 1 b4868.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4870 : PLift (Upto 4870) := ⟨extend 1 b4869.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4871 : PLift (Upto 4871) := ⟨extend 1 b4870.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4872 : PLift (Upto 4872) := ⟨extend 1 b4871.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4873 : PLift (Upto 4873) := ⟨extend 1 b4872.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4874 : PLift (Upto 4874) := ⟨extend 1 b4873.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4875 : PLift (Upto 4875) := ⟨extend 1 b4874.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4876 : PLift (Upto 4876) := ⟨extend 1 b4875.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4877 : PLift (Upto 4877) := ⟨extend 1 b4876.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4878 : PLift (Upto 4878) := ⟨extend 1 b4877.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4879 : PLift (Upto 4879) := ⟨extend 1 b4878.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4880 : PLift (Upto 4880) := ⟨extend 1 b4879.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4881 : PLift (Upto 4881) := ⟨extend 1 b4880.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4882 : PLift (Upto 4882) := ⟨extend 1 b4881.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4883 : PLift (Upto 4883) := ⟨extend 1 b4882.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4884 : PLift (Upto 4884) := ⟨extend 1 b4883.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4885 : PLift (Upto 4885) := ⟨extend 1 b4884.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4886 : PLift (Upto 4886) := ⟨extend 1 b4885.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4887 : PLift (Upto 4887) := ⟨extend 1 b4886.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4888 : PLift (Upto 4888) := ⟨extend 1 b4887.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4889 : PLift (Upto 4889) := ⟨extend 1 b4888.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4890 : PLift (Upto 4890) := ⟨extend 1 b4889.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4891 : PLift (Upto 4891) := ⟨extend 1 b4890.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4892 : PLift (Upto 4892) := ⟨extend 1 b4891.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4893 : PLift (Upto 4893) := ⟨extend 1 b4892.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4894 : PLift (Upto 4894) := ⟨extend 1 b4893.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4895 : PLift (Upto 4895) := ⟨extend 1 b4894.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4896 : PLift (Upto 4896) := ⟨extend 1 b4895.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4897 : PLift (Upto 4897) := ⟨extend 1 b4896.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4898 : PLift (Upto 4898) := ⟨extend 1 b4897.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4899 : PLift (Upto 4899) := ⟨extend 1 b4898.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4900 : PLift (Upto 4900) := ⟨extend 1 b4899.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4901 : PLift (Upto 4901) := ⟨extend 1 b4900.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4902 : PLift (Upto 4902) := ⟨extend 1 b4901.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4903 : PLift (Upto 4903) := ⟨extend 1 b4902.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4904 : PLift (Upto 4904) := ⟨extend 1 b4903.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4905 : PLift (Upto 4905) := ⟨extend 1 b4904.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4906 : PLift (Upto 4906) := ⟨extend 1 b4905.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4907 : PLift (Upto 4907) := ⟨extend 1 b4906.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4908 : PLift (Upto 4908) := ⟨extend 1 b4907.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4909 : PLift (Upto 4909) := ⟨extend 1 b4908.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4910 : PLift (Upto 4910) := ⟨extend 1 b4909.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4911 : PLift (Upto 4911) := ⟨extend 1 b4910.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4912 : PLift (Upto 4912) := ⟨extend 1 b4911.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4913 : PLift (Upto 4913) := ⟨extend 1 b4912.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4914 : PLift (Upto 4914) := ⟨extend 1 b4913.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4915 : PLift (Upto 4915) := ⟨extend 1 b4914.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4916 : PLift (Upto 4916) := ⟨extend 1 b4915.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4917 : PLift (Upto 4917) := ⟨extend 1 b4916.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4918 : PLift (Upto 4918) := ⟨extend 1 b4917.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4919 : PLift (Upto 4919) := ⟨extend 1 b4918.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4920 : PLift (Upto 4920) := ⟨extend 1 b4919.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4921 : PLift (Upto 4921) := ⟨extend 1 b4920.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4922 : PLift (Upto 4922) := ⟨extend 1 b4921.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4923 : PLift (Upto 4923) := ⟨extend 1 b4922.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4924 : PLift (Upto 4924) := ⟨extend 1 b4923.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4925 : PLift (Upto 4925) := ⟨extend 1 b4924.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4926 : PLift (Upto 4926) := ⟨extend 1 b4925.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4927 : PLift (Upto 4927) := ⟨extend 1 b4926.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4928 : PLift (Upto 4928) := ⟨extend 1 b4927.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4929 : PLift (Upto 4929) := ⟨extend 1 b4928.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4930 : PLift (Upto 4930) := ⟨extend 1 b4929.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4931 : PLift (Upto 4931) := ⟨extend 1 b4930.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4932 : PLift (Upto 4932) := ⟨extend 1 b4931.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4933 : PLift (Upto 4933) := ⟨extend 1 b4932.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4934 : PLift (Upto 4934) := ⟨extend 1 b4933.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4935 : PLift (Upto 4935) := ⟨extend 1 b4934.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4936 : PLift (Upto 4936) := ⟨extend 1 b4935.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4937 : PLift (Upto 4937) := ⟨extend 1 b4936.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4938 : PLift (Upto 4938) := ⟨extend 1 b4937.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4939 : PLift (Upto 4939) := ⟨extend 1 b4938.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4940 : PLift (Upto 4940) := ⟨extend 1 b4939.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4941 : PLift (Upto 4941) := ⟨extend 1 b4940.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4942 : PLift (Upto 4942) := ⟨extend 1 b4941.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4943 : PLift (Upto 4943) := ⟨extend 1 b4942.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4944 : PLift (Upto 4944) := ⟨extend 1 b4943.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4945 : PLift (Upto 4945) := ⟨extend 1 b4944.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4946 : PLift (Upto 4946) := ⟨extend 1 b4945.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4947 : PLift (Upto 4947) := ⟨extend 1 b4946.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4948 : PLift (Upto 4948) := ⟨extend 1 b4947.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4949 : PLift (Upto 4949) := ⟨extend 1 b4948.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4950 : PLift (Upto 4950) := ⟨extend 1 b4949.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4951 : PLift (Upto 4951) := ⟨extend 1 b4950.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4952 : PLift (Upto 4952) := ⟨extend 1 b4951.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4953 : PLift (Upto 4953) := ⟨extend 1 b4952.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4954 : PLift (Upto 4954) := ⟨extend 1 b4953.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4955 : PLift (Upto 4955) := ⟨extend 1 b4954.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4956 : PLift (Upto 4956) := ⟨extend 1 b4955.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4957 : PLift (Upto 4957) := ⟨extend 1 b4956.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4958 : PLift (Upto 4958) := ⟨extend 1 b4957.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4959 : PLift (Upto 4959) := ⟨extend 1 b4958.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4960 : PLift (Upto 4960) := ⟨extend 1 b4959.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4961 : PLift (Upto 4961) := ⟨extend 1 b4960.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4962 : PLift (Upto 4962) := ⟨extend 1 b4961.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4963 : PLift (Upto 4963) := ⟨extend 1 b4962.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4964 : PLift (Upto 4964) := ⟨extend 1 b4963.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4965 : PLift (Upto 4965) := ⟨extend 1 b4964.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4966 : PLift (Upto 4966) := ⟨extend 1 b4965.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4967 : PLift (Upto 4967) := ⟨extend 1 b4966.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4968 : PLift (Upto 4968) := ⟨extend 1 b4967.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4969 : PLift (Upto 4969) := ⟨extend 1 b4968.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4970 : PLift (Upto 4970) := ⟨extend 1 b4969.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4971 : PLift (Upto 4971) := ⟨extend 1 b4970.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4972 : PLift (Upto 4972) := ⟨extend 1 b4971.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4973 : PLift (Upto 4973) := ⟨extend 1 b4972.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4974 : PLift (Upto 4974) := ⟨extend 1 b4973.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4975 : PLift (Upto 4975) := ⟨extend 1 b4974.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4976 : PLift (Upto 4976) := ⟨extend 1 b4975.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4977 : PLift (Upto 4977) := ⟨extend 1 b4976.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4978 : PLift (Upto 4978) := ⟨extend 1 b4977.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4979 : PLift (Upto 4979) := ⟨extend 1 b4978.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4980 : PLift (Upto 4980) := ⟨extend 1 b4979.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4981 : PLift (Upto 4981) := ⟨extend 1 b4980.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4982 : PLift (Upto 4982) := ⟨extend 1 b4981.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4983 : PLift (Upto 4983) := ⟨extend 1 b4982.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4984 : PLift (Upto 4984) := ⟨extend 1 b4983.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4985 : PLift (Upto 4985) := ⟨extend 1 b4984.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4986 : PLift (Upto 4986) := ⟨extend 1 b4985.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4987 : PLift (Upto 4987) := ⟨extend 1 b4986.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4988 : PLift (Upto 4988) := ⟨extend 1 b4987.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4989 : PLift (Upto 4989) := ⟨extend 1 b4988.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4990 : PLift (Upto 4990) := ⟨extend 1 b4989.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4991 : PLift (Upto 4991) := ⟨extend 1 b4990.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4992 : PLift (Upto 4992) := ⟨extend 1 b4991.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4993 : PLift (Upto 4993) := ⟨extend 1 b4992.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4994 : PLift (Upto 4994) := ⟨extend 1 b4993.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4995 : PLift (Upto 4995) := ⟨extend 1 b4994.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4996 : PLift (Upto 4996) := ⟨extend 1 b4995.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4997 : PLift (Upto 4997) := ⟨extend 1 b4996.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4998 : PLift (Upto 4998) := ⟨extend 1 b4997.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b4999 : PLift (Upto 4999) := ⟨extend 1 b4998.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5000 : PLift (Upto 5000) := ⟨extend 1 b4999.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5001 : PLift (Upto 5001) := ⟨extend 1 b5000.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5002 : PLift (Upto 5002) := ⟨extend 1 b5001.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5003 : PLift (Upto 5003) := ⟨extend 1 b5002.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5004 : PLift (Upto 5004) := ⟨extend 1 b5003.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5005 : PLift (Upto 5005) := ⟨extend 1 b5004.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5006 : PLift (Upto 5006) := ⟨extend 1 b5005.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5007 : PLift (Upto 5007) := ⟨extend 1 b5006.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5008 : PLift (Upto 5008) := ⟨extend 1 b5007.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5009 : PLift (Upto 5009) := ⟨extend 1 b5008.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5010 : PLift (Upto 5010) := ⟨extend 1 b5009.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5011 : PLift (Upto 5011) := ⟨extend 1 b5010.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5012 : PLift (Upto 5012) := ⟨extend 1 b5011.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5013 : PLift (Upto 5013) := ⟨extend 1 b5012.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5014 : PLift (Upto 5014) := ⟨extend 1 b5013.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5015 : PLift (Upto 5015) := ⟨extend 1 b5014.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5016 : PLift (Upto 5016) := ⟨extend 1 b5015.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5017 : PLift (Upto 5017) := ⟨extend 1 b5016.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5018 : PLift (Upto 5018) := ⟨extend 1 b5017.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5019 : PLift (Upto 5019) := ⟨extend 1 b5018.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5020 : PLift (Upto 5020) := ⟨extend 1 b5019.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5021 : PLift (Upto 5021) := ⟨extend 1 b5020.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5022 : PLift (Upto 5022) := ⟨extend 1 b5021.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5023 : PLift (Upto 5023) := ⟨extend 1 b5022.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5024 : PLift (Upto 5024) := ⟨extend 1 b5023.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5025 : PLift (Upto 5025) := ⟨extend 1 b5024.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5026 : PLift (Upto 5026) := ⟨extend 1 b5025.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5027 : PLift (Upto 5027) := ⟨extend 1 b5026.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5028 : PLift (Upto 5028) := ⟨extend 1 b5027.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5029 : PLift (Upto 5029) := ⟨extend 1 b5028.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5030 : PLift (Upto 5030) := ⟨extend 1 b5029.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5031 : PLift (Upto 5031) := ⟨extend 1 b5030.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5032 : PLift (Upto 5032) := ⟨extend 1 b5031.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5033 : PLift (Upto 5033) := ⟨extend 1 b5032.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5034 : PLift (Upto 5034) := ⟨extend 1 b5033.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5035 : PLift (Upto 5035) := ⟨extend 1 b5034.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5036 : PLift (Upto 5036) := ⟨extend 1 b5035.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5037 : PLift (Upto 5037) := ⟨extend 1 b5036.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5038 : PLift (Upto 5038) := ⟨extend 1 b5037.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5039 : PLift (Upto 5039) := ⟨extend 1 b5038.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5040 : PLift (Upto 5040) := ⟨extend 1 b5039.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5041 : PLift (Upto 5041) := ⟨extend 1 b5040.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5042 : PLift (Upto 5042) := ⟨extend 1 b5041.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5043 : PLift (Upto 5043) := ⟨extend 1 b5042.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5044 : PLift (Upto 5044) := ⟨extend 1 b5043.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5045 : PLift (Upto 5045) := ⟨extend 1 b5044.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5046 : PLift (Upto 5046) := ⟨extend 1 b5045.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5047 : PLift (Upto 5047) := ⟨extend 1 b5046.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5048 : PLift (Upto 5048) := ⟨extend 1 b5047.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5049 : PLift (Upto 5049) := ⟨extend 1 b5048.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5050 : PLift (Upto 5050) := ⟨extend 1 b5049.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5051 : PLift (Upto 5051) := ⟨extend 1 b5050.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5052 : PLift (Upto 5052) := ⟨extend 1 b5051.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5053 : PLift (Upto 5053) := ⟨extend 1 b5052.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5054 : PLift (Upto 5054) := ⟨extend 1 b5053.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5055 : PLift (Upto 5055) := ⟨extend 1 b5054.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5056 : PLift (Upto 5056) := ⟨extend 1 b5055.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5057 : PLift (Upto 5057) := ⟨extend 1 b5056.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5058 : PLift (Upto 5058) := ⟨extend 1 b5057.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5059 : PLift (Upto 5059) := ⟨extend 1 b5058.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5060 : PLift (Upto 5060) := ⟨extend 1 b5059.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5061 : PLift (Upto 5061) := ⟨extend 1 b5060.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5062 : PLift (Upto 5062) := ⟨extend 1 b5061.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5063 : PLift (Upto 5063) := ⟨extend 1 b5062.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5064 : PLift (Upto 5064) := ⟨extend 1 b5063.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5065 : PLift (Upto 5065) := ⟨extend 1 b5064.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5066 : PLift (Upto 5066) := ⟨extend 1 b5065.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5067 : PLift (Upto 5067) := ⟨extend 1 b5066.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5068 : PLift (Upto 5068) := ⟨extend 1 b5067.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5069 : PLift (Upto 5069) := ⟨extend 1 b5068.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5070 : PLift (Upto 5070) := ⟨extend 1 b5069.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5071 : PLift (Upto 5071) := ⟨extend 1 b5070.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5072 : PLift (Upto 5072) := ⟨extend 1 b5071.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5073 : PLift (Upto 5073) := ⟨extend 1 b5072.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5074 : PLift (Upto 5074) := ⟨extend 1 b5073.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5075 : PLift (Upto 5075) := ⟨extend 1 b5074.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5076 : PLift (Upto 5076) := ⟨extend 1 b5075.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5077 : PLift (Upto 5077) := ⟨extend 1 b5076.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5078 : PLift (Upto 5078) := ⟨extend 1 b5077.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5079 : PLift (Upto 5079) := ⟨extend 1 b5078.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5080 : PLift (Upto 5080) := ⟨extend 1 b5079.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5081 : PLift (Upto 5081) := ⟨extend 1 b5080.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5082 : PLift (Upto 5082) := ⟨extend 1 b5081.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5083 : PLift (Upto 5083) := ⟨extend 1 b5082.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5084 : PLift (Upto 5084) := ⟨extend 1 b5083.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5085 : PLift (Upto 5085) := ⟨extend 1 b5084.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5086 : PLift (Upto 5086) := ⟨extend 1 b5085.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5087 : PLift (Upto 5087) := ⟨extend 1 b5086.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5088 : PLift (Upto 5088) := ⟨extend 1 b5087.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5089 : PLift (Upto 5089) := ⟨extend 1 b5088.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5090 : PLift (Upto 5090) := ⟨extend 1 b5089.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5091 : PLift (Upto 5091) := ⟨extend 1 b5090.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5092 : PLift (Upto 5092) := ⟨extend 1 b5091.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5093 : PLift (Upto 5093) := ⟨extend 1 b5092.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5094 : PLift (Upto 5094) := ⟨extend 1 b5093.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5095 : PLift (Upto 5095) := ⟨extend 1 b5094.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5096 : PLift (Upto 5096) := ⟨extend 1 b5095.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5097 : PLift (Upto 5097) := ⟨extend 1 b5096.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5098 : PLift (Upto 5098) := ⟨extend 1 b5097.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5099 : PLift (Upto 5099) := ⟨extend 1 b5098.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5100 : PLift (Upto 5100) := ⟨extend 1 b5099.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5101 : PLift (Upto 5101) := ⟨extend 1 b5100.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5102 : PLift (Upto 5102) := ⟨extend 1 b5101.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5103 : PLift (Upto 5103) := ⟨extend 1 b5102.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5104 : PLift (Upto 5104) := ⟨extend 1 b5103.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5105 : PLift (Upto 5105) := ⟨extend 1 b5104.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5106 : PLift (Upto 5106) := ⟨extend 1 b5105.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5107 : PLift (Upto 5107) := ⟨extend 1 b5106.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5108 : PLift (Upto 5108) := ⟨extend 1 b5107.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5109 : PLift (Upto 5109) := ⟨extend 1 b5108.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5110 : PLift (Upto 5110) := ⟨extend 1 b5109.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5111 : PLift (Upto 5111) := ⟨extend 1 b5110.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5112 : PLift (Upto 5112) := ⟨extend 1 b5111.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5113 : PLift (Upto 5113) := ⟨extend 1 b5112.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5114 : PLift (Upto 5114) := ⟨extend 1 b5113.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5115 : PLift (Upto 5115) := ⟨extend 1 b5114.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5116 : PLift (Upto 5116) := ⟨extend 1 b5115.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5117 : PLift (Upto 5117) := ⟨extend 1 b5116.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5118 : PLift (Upto 5118) := ⟨extend 1 b5117.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5119 : PLift (Upto 5119) := ⟨extend 1 b5118.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5120 : PLift (Upto 5120) := ⟨extend 1 b5119.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5121 : PLift (Upto 5121) := ⟨extend 1 b5120.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5122 : PLift (Upto 5122) := ⟨extend 1 b5121.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5123 : PLift (Upto 5123) := ⟨extend 1 b5122.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5124 : PLift (Upto 5124) := ⟨extend 1 b5123.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5125 : PLift (Upto 5125) := ⟨extend 1 b5124.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5126 : PLift (Upto 5126) := ⟨extend 1 b5125.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5127 : PLift (Upto 5127) := ⟨extend 1 b5126.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5128 : PLift (Upto 5128) := ⟨extend 1 b5127.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5129 : PLift (Upto 5129) := ⟨extend 1 b5128.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5130 : PLift (Upto 5130) := ⟨extend 1 b5129.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5131 : PLift (Upto 5131) := ⟨extend 1 b5130.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5132 : PLift (Upto 5132) := ⟨extend 1 b5131.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5133 : PLift (Upto 5133) := ⟨extend 1 b5132.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5134 : PLift (Upto 5134) := ⟨extend 1 b5133.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5135 : PLift (Upto 5135) := ⟨extend 1 b5134.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5136 : PLift (Upto 5136) := ⟨extend 1 b5135.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5137 : PLift (Upto 5137) := ⟨extend 1 b5136.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5138 : PLift (Upto 5138) := ⟨extend 1 b5137.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5139 : PLift (Upto 5139) := ⟨extend 1 b5138.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5140 : PLift (Upto 5140) := ⟨extend 1 b5139.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5141 : PLift (Upto 5141) := ⟨extend 1 b5140.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5142 : PLift (Upto 5142) := ⟨extend 1 b5141.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5143 : PLift (Upto 5143) := ⟨extend 1 b5142.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5144 : PLift (Upto 5144) := ⟨extend 1 b5143.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5145 : PLift (Upto 5145) := ⟨extend 1 b5144.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5146 : PLift (Upto 5146) := ⟨extend 1 b5145.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5147 : PLift (Upto 5147) := ⟨extend 1 b5146.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5148 : PLift (Upto 5148) := ⟨extend 1 b5147.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5149 : PLift (Upto 5149) := ⟨extend 1 b5148.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5150 : PLift (Upto 5150) := ⟨extend 1 b5149.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5151 : PLift (Upto 5151) := ⟨extend 1 b5150.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5152 : PLift (Upto 5152) := ⟨extend 1 b5151.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5153 : PLift (Upto 5153) := ⟨extend 1 b5152.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5154 : PLift (Upto 5154) := ⟨extend 1 b5153.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5155 : PLift (Upto 5155) := ⟨extend 1 b5154.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5156 : PLift (Upto 5156) := ⟨extend 1 b5155.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5157 : PLift (Upto 5157) := ⟨extend 1 b5156.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5158 : PLift (Upto 5158) := ⟨extend 1 b5157.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5159 : PLift (Upto 5159) := ⟨extend 1 b5158.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5160 : PLift (Upto 5160) := ⟨extend 1 b5159.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5161 : PLift (Upto 5161) := ⟨extend 1 b5160.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5162 : PLift (Upto 5162) := ⟨extend 1 b5161.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5163 : PLift (Upto 5163) := ⟨extend 1 b5162.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5164 : PLift (Upto 5164) := ⟨extend 1 b5163.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5165 : PLift (Upto 5165) := ⟨extend 1 b5164.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5166 : PLift (Upto 5166) := ⟨extend 1 b5165.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5167 : PLift (Upto 5167) := ⟨extend 1 b5166.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5168 : PLift (Upto 5168) := ⟨extend 1 b5167.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5169 : PLift (Upto 5169) := ⟨extend 1 b5168.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5170 : PLift (Upto 5170) := ⟨extend 1 b5169.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5171 : PLift (Upto 5171) := ⟨extend 1 b5170.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5172 : PLift (Upto 5172) := ⟨extend 1 b5171.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5173 : PLift (Upto 5173) := ⟨extend 1 b5172.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5174 : PLift (Upto 5174) := ⟨extend 1 b5173.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5175 : PLift (Upto 5175) := ⟨extend 1 b5174.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5176 : PLift (Upto 5176) := ⟨extend 1 b5175.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5177 : PLift (Upto 5177) := ⟨extend 1 b5176.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5178 : PLift (Upto 5178) := ⟨extend 1 b5177.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5179 : PLift (Upto 5179) := ⟨extend 1 b5178.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5180 : PLift (Upto 5180) := ⟨extend 1 b5179.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5181 : PLift (Upto 5181) := ⟨extend 1 b5180.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5182 : PLift (Upto 5182) := ⟨extend 1 b5181.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5183 : PLift (Upto 5183) := ⟨extend 1 b5182.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5184 : PLift (Upto 5184) := ⟨extend 1 b5183.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5185 : PLift (Upto 5185) := ⟨extend 1 b5184.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5186 : PLift (Upto 5186) := ⟨extend 1 b5185.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5187 : PLift (Upto 5187) := ⟨extend 1 b5186.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5188 : PLift (Upto 5188) := ⟨extend 1 b5187.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5189 : PLift (Upto 5189) := ⟨extend 1 b5188.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5190 : PLift (Upto 5190) := ⟨extend 1 b5189.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5191 : PLift (Upto 5191) := ⟨extend 1 b5190.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5192 : PLift (Upto 5192) := ⟨extend 1 b5191.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5193 : PLift (Upto 5193) := ⟨extend 1 b5192.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5194 : PLift (Upto 5194) := ⟨extend 1 b5193.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5195 : PLift (Upto 5195) := ⟨extend 1 b5194.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5196 : PLift (Upto 5196) := ⟨extend 1 b5195.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5197 : PLift (Upto 5197) := ⟨extend 1 b5196.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5198 : PLift (Upto 5198) := ⟨extend 1 b5197.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5199 : PLift (Upto 5199) := ⟨extend 1 b5198.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5200 : PLift (Upto 5200) := ⟨extend 1 b5199.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5201 : PLift (Upto 5201) := ⟨extend 1 b5200.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5202 : PLift (Upto 5202) := ⟨extend 1 b5201.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5203 : PLift (Upto 5203) := ⟨extend 1 b5202.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5204 : PLift (Upto 5204) := ⟨extend 1 b5203.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5205 : PLift (Upto 5205) := ⟨extend 1 b5204.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5206 : PLift (Upto 5206) := ⟨extend 1 b5205.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5207 : PLift (Upto 5207) := ⟨extend 1 b5206.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5208 : PLift (Upto 5208) := ⟨extend 1 b5207.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5209 : PLift (Upto 5209) := ⟨extend 1 b5208.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5210 : PLift (Upto 5210) := ⟨extend 1 b5209.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5211 : PLift (Upto 5211) := ⟨extend 1 b5210.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5212 : PLift (Upto 5212) := ⟨extend 1 b5211.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5213 : PLift (Upto 5213) := ⟨extend 1 b5212.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5214 : PLift (Upto 5214) := ⟨extend 1 b5213.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5215 : PLift (Upto 5215) := ⟨extend 1 b5214.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5216 : PLift (Upto 5216) := ⟨extend 1 b5215.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5217 : PLift (Upto 5217) := ⟨extend 1 b5216.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5218 : PLift (Upto 5218) := ⟨extend 1 b5217.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5219 : PLift (Upto 5219) := ⟨extend 1 b5218.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5220 : PLift (Upto 5220) := ⟨extend 1 b5219.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5221 : PLift (Upto 5221) := ⟨extend 1 b5220.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5222 : PLift (Upto 5222) := ⟨extend 1 b5221.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5223 : PLift (Upto 5223) := ⟨extend 1 b5222.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5224 : PLift (Upto 5224) := ⟨extend 1 b5223.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5225 : PLift (Upto 5225) := ⟨extend 1 b5224.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5226 : PLift (Upto 5226) := ⟨extend 1 b5225.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5227 : PLift (Upto 5227) := ⟨extend 1 b5226.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5228 : PLift (Upto 5228) := ⟨extend 1 b5227.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5229 : PLift (Upto 5229) := ⟨extend 1 b5228.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5230 : PLift (Upto 5230) := ⟨extend 1 b5229.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5231 : PLift (Upto 5231) := ⟨extend 1 b5230.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5232 : PLift (Upto 5232) := ⟨extend 1 b5231.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5233 : PLift (Upto 5233) := ⟨extend 1 b5232.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5234 : PLift (Upto 5234) := ⟨extend 1 b5233.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5235 : PLift (Upto 5235) := ⟨extend 1 b5234.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5236 : PLift (Upto 5236) := ⟨extend 1 b5235.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5237 : PLift (Upto 5237) := ⟨extend 1 b5236.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5238 : PLift (Upto 5238) := ⟨extend 1 b5237.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5239 : PLift (Upto 5239) := ⟨extend 1 b5238.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5240 : PLift (Upto 5240) := ⟨extend 1 b5239.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5241 : PLift (Upto 5241) := ⟨extend 1 b5240.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5242 : PLift (Upto 5242) := ⟨extend 1 b5241.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5243 : PLift (Upto 5243) := ⟨extend 1 b5242.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5244 : PLift (Upto 5244) := ⟨extend 1 b5243.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5245 : PLift (Upto 5245) := ⟨extend 1 b5244.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5246 : PLift (Upto 5246) := ⟨extend 1 b5245.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5247 : PLift (Upto 5247) := ⟨extend 1 b5246.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5248 : PLift (Upto 5248) := ⟨extend 1 b5247.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5249 : PLift (Upto 5249) := ⟨extend 1 b5248.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5250 : PLift (Upto 5250) := ⟨extend 1 b5249.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5251 : PLift (Upto 5251) := ⟨extend 1 b5250.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5252 : PLift (Upto 5252) := ⟨extend 1 b5251.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5253 : PLift (Upto 5253) := ⟨extend 1 b5252.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5254 : PLift (Upto 5254) := ⟨extend 1 b5253.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5255 : PLift (Upto 5255) := ⟨extend 1 b5254.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5256 : PLift (Upto 5256) := ⟨extend 1 b5255.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5257 : PLift (Upto 5257) := ⟨extend 1 b5256.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5258 : PLift (Upto 5258) := ⟨extend 1 b5257.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5259 : PLift (Upto 5259) := ⟨extend 1 b5258.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5260 : PLift (Upto 5260) := ⟨extend 1 b5259.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5261 : PLift (Upto 5261) := ⟨extend 1 b5260.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5262 : PLift (Upto 5262) := ⟨extend 1 b5261.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5263 : PLift (Upto 5263) := ⟨extend 1 b5262.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5264 : PLift (Upto 5264) := ⟨extend 1 b5263.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5265 : PLift (Upto 5265) := ⟨extend 1 b5264.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5266 : PLift (Upto 5266) := ⟨extend 1 b5265.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5267 : PLift (Upto 5267) := ⟨extend 1 b5266.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5268 : PLift (Upto 5268) := ⟨extend 1 b5267.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5269 : PLift (Upto 5269) := ⟨extend 1 b5268.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5270 : PLift (Upto 5270) := ⟨extend 1 b5269.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5271 : PLift (Upto 5271) := ⟨extend 1 b5270.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5272 : PLift (Upto 5272) := ⟨extend 1 b5271.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5273 : PLift (Upto 5273) := ⟨extend 1 b5272.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5274 : PLift (Upto 5274) := ⟨extend 1 b5273.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5275 : PLift (Upto 5275) := ⟨extend 1 b5274.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5276 : PLift (Upto 5276) := ⟨extend 1 b5275.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5277 : PLift (Upto 5277) := ⟨extend 1 b5276.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5278 : PLift (Upto 5278) := ⟨extend 1 b5277.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5279 : PLift (Upto 5279) := ⟨extend 1 b5278.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5280 : PLift (Upto 5280) := ⟨extend 1 b5279.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5281 : PLift (Upto 5281) := ⟨extend 1 b5280.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5282 : PLift (Upto 5282) := ⟨extend 1 b5281.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5283 : PLift (Upto 5283) := ⟨extend 1 b5282.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5284 : PLift (Upto 5284) := ⟨extend 1 b5283.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5285 : PLift (Upto 5285) := ⟨extend 1 b5284.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5286 : PLift (Upto 5286) := ⟨extend 1 b5285.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5287 : PLift (Upto 5287) := ⟨extend 1 b5286.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5288 : PLift (Upto 5288) := ⟨extend 1 b5287.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5289 : PLift (Upto 5289) := ⟨extend 1 b5288.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5290 : PLift (Upto 5290) := ⟨extend 1 b5289.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5291 : PLift (Upto 5291) := ⟨extend 1 b5290.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5292 : PLift (Upto 5292) := ⟨extend 1 b5291.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5293 : PLift (Upto 5293) := ⟨extend 1 b5292.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5294 : PLift (Upto 5294) := ⟨extend 1 b5293.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5295 : PLift (Upto 5295) := ⟨extend 1 b5294.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5296 : PLift (Upto 5296) := ⟨extend 1 b5295.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5297 : PLift (Upto 5297) := ⟨extend 1 b5296.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5298 : PLift (Upto 5298) := ⟨extend 1 b5297.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5299 : PLift (Upto 5299) := ⟨extend 1 b5298.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5300 : PLift (Upto 5300) := ⟨extend 1 b5299.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5301 : PLift (Upto 5301) := ⟨extend 1 b5300.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5302 : PLift (Upto 5302) := ⟨extend 1 b5301.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5303 : PLift (Upto 5303) := ⟨extend 1 b5302.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5304 : PLift (Upto 5304) := ⟨extend 1 b5303.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5305 : PLift (Upto 5305) := ⟨extend 1 b5304.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5306 : PLift (Upto 5306) := ⟨extend 1 b5305.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5307 : PLift (Upto 5307) := ⟨extend 1 b5306.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5308 : PLift (Upto 5308) := ⟨extend 1 b5307.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5309 : PLift (Upto 5309) := ⟨extend 1 b5308.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5310 : PLift (Upto 5310) := ⟨extend 1 b5309.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5311 : PLift (Upto 5311) := ⟨extend 1 b5310.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5312 : PLift (Upto 5312) := ⟨extend 1 b5311.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5313 : PLift (Upto 5313) := ⟨extend 1 b5312.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5314 : PLift (Upto 5314) := ⟨extend 1 b5313.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5315 : PLift (Upto 5315) := ⟨extend 1 b5314.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5316 : PLift (Upto 5316) := ⟨extend 1 b5315.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5317 : PLift (Upto 5317) := ⟨extend 1 b5316.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5318 : PLift (Upto 5318) := ⟨extend 1 b5317.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5319 : PLift (Upto 5319) := ⟨extend 1 b5318.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5320 : PLift (Upto 5320) := ⟨extend 1 b5319.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5321 : PLift (Upto 5321) := ⟨extend 1 b5320.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5322 : PLift (Upto 5322) := ⟨extend 1 b5321.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5323 : PLift (Upto 5323) := ⟨extend 1 b5322.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5324 : PLift (Upto 5324) := ⟨extend 1 b5323.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5325 : PLift (Upto 5325) := ⟨extend 1 b5324.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5326 : PLift (Upto 5326) := ⟨extend 1 b5325.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5327 : PLift (Upto 5327) := ⟨extend 1 b5326.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5328 : PLift (Upto 5328) := ⟨extend 1 b5327.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5329 : PLift (Upto 5329) := ⟨extend 1 b5328.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5330 : PLift (Upto 5330) := ⟨extend 1 b5329.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5331 : PLift (Upto 5331) := ⟨extend 1 b5330.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5332 : PLift (Upto 5332) := ⟨extend 1 b5331.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5333 : PLift (Upto 5333) := ⟨extend 1 b5332.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5334 : PLift (Upto 5334) := ⟨extend 1 b5333.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5335 : PLift (Upto 5335) := ⟨extend 1 b5334.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5336 : PLift (Upto 5336) := ⟨extend 1 b5335.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5337 : PLift (Upto 5337) := ⟨extend 1 b5336.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5338 : PLift (Upto 5338) := ⟨extend 1 b5337.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5339 : PLift (Upto 5339) := ⟨extend 1 b5338.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5340 : PLift (Upto 5340) := ⟨extend 1 b5339.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5341 : PLift (Upto 5341) := ⟨extend 1 b5340.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5342 : PLift (Upto 5342) := ⟨extend 1 b5341.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5343 : PLift (Upto 5343) := ⟨extend 1 b5342.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5344 : PLift (Upto 5344) := ⟨extend 1 b5343.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5345 : PLift (Upto 5345) := ⟨extend 1 b5344.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5346 : PLift (Upto 5346) := ⟨extend 1 b5345.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5347 : PLift (Upto 5347) := ⟨extend 1 b5346.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5348 : PLift (Upto 5348) := ⟨extend 1 b5347.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5349 : PLift (Upto 5349) := ⟨extend 1 b5348.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5350 : PLift (Upto 5350) := ⟨extend 1 b5349.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5351 : PLift (Upto 5351) := ⟨extend 1 b5350.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5352 : PLift (Upto 5352) := ⟨extend 1 b5351.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5353 : PLift (Upto 5353) := ⟨extend 1 b5352.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5354 : PLift (Upto 5354) := ⟨extend 1 b5353.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5355 : PLift (Upto 5355) := ⟨extend 1 b5354.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5356 : PLift (Upto 5356) := ⟨extend 1 b5355.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5357 : PLift (Upto 5357) := ⟨extend 1 b5356.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5358 : PLift (Upto 5358) := ⟨extend 1 b5357.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5359 : PLift (Upto 5359) := ⟨extend 1 b5358.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5360 : PLift (Upto 5360) := ⟨extend 1 b5359.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5361 : PLift (Upto 5361) := ⟨extend 1 b5360.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5362 : PLift (Upto 5362) := ⟨extend 1 b5361.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5363 : PLift (Upto 5363) := ⟨extend 1 b5362.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5364 : PLift (Upto 5364) := ⟨extend 1 b5363.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5365 : PLift (Upto 5365) := ⟨extend 1 b5364.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5366 : PLift (Upto 5366) := ⟨extend 1 b5365.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5367 : PLift (Upto 5367) := ⟨extend 1 b5366.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5368 : PLift (Upto 5368) := ⟨extend 1 b5367.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5369 : PLift (Upto 5369) := ⟨extend 1 b5368.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5370 : PLift (Upto 5370) := ⟨extend 1 b5369.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5371 : PLift (Upto 5371) := ⟨extend 1 b5370.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5372 : PLift (Upto 5372) := ⟨extend 1 b5371.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5373 : PLift (Upto 5373) := ⟨extend 1 b5372.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5374 : PLift (Upto 5374) := ⟨extend 1 b5373.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5375 : PLift (Upto 5375) := ⟨extend 1 b5374.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5376 : PLift (Upto 5376) := ⟨extend 1 b5375.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5377 : PLift (Upto 5377) := ⟨extend 1 b5376.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5378 : PLift (Upto 5378) := ⟨extend 1 b5377.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5379 : PLift (Upto 5379) := ⟨extend 1 b5378.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5380 : PLift (Upto 5380) := ⟨extend 1 b5379.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5381 : PLift (Upto 5381) := ⟨extend 1 b5380.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5382 : PLift (Upto 5382) := ⟨extend 1 b5381.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5383 : PLift (Upto 5383) := ⟨extend 1 b5382.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5384 : PLift (Upto 5384) := ⟨extend 1 b5383.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5385 : PLift (Upto 5385) := ⟨extend 1 b5384.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5386 : PLift (Upto 5386) := ⟨extend 1 b5385.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5387 : PLift (Upto 5387) := ⟨extend 1 b5386.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5388 : PLift (Upto 5388) := ⟨extend 1 b5387.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5389 : PLift (Upto 5389) := ⟨extend 1 b5388.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5390 : PLift (Upto 5390) := ⟨extend 1 b5389.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5391 : PLift (Upto 5391) := ⟨extend 1 b5390.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5392 : PLift (Upto 5392) := ⟨extend 1 b5391.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5393 : PLift (Upto 5393) := ⟨extend 1 b5392.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5394 : PLift (Upto 5394) := ⟨extend 1 b5393.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5395 : PLift (Upto 5395) := ⟨extend 1 b5394.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5396 : PLift (Upto 5396) := ⟨extend 1 b5395.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5397 : PLift (Upto 5397) := ⟨extend 1 b5396.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5398 : PLift (Upto 5398) := ⟨extend 1 b5397.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5399 : PLift (Upto 5399) := ⟨extend 1 b5398.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5400 : PLift (Upto 5400) := ⟨extend 1 b5399.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5401 : PLift (Upto 5401) := ⟨extend 1 b5400.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5402 : PLift (Upto 5402) := ⟨extend 1 b5401.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5403 : PLift (Upto 5403) := ⟨extend 1 b5402.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5404 : PLift (Upto 5404) := ⟨extend 1 b5403.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5405 : PLift (Upto 5405) := ⟨extend 1 b5404.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5406 : PLift (Upto 5406) := ⟨extend 1 b5405.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5407 : PLift (Upto 5407) := ⟨extend 1 b5406.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5408 : PLift (Upto 5408) := ⟨extend 1 b5407.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5409 : PLift (Upto 5409) := ⟨extend 1 b5408.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5410 : PLift (Upto 5410) := ⟨extend 1 b5409.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5411 : PLift (Upto 5411) := ⟨extend 1 b5410.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5412 : PLift (Upto 5412) := ⟨extend 1 b5411.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5413 : PLift (Upto 5413) := ⟨extend 1 b5412.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5414 : PLift (Upto 5414) := ⟨extend 1 b5413.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5415 : PLift (Upto 5415) := ⟨extend 1 b5414.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5416 : PLift (Upto 5416) := ⟨extend 1 b5415.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5417 : PLift (Upto 5417) := ⟨extend 1 b5416.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5418 : PLift (Upto 5418) := ⟨extend 1 b5417.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5419 : PLift (Upto 5419) := ⟨extend 1 b5418.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5420 : PLift (Upto 5420) := ⟨extend 1 b5419.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5421 : PLift (Upto 5421) := ⟨extend 1 b5420.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5422 : PLift (Upto 5422) := ⟨extend 1 b5421.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5423 : PLift (Upto 5423) := ⟨extend 1 b5422.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5424 : PLift (Upto 5424) := ⟨extend 1 b5423.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5425 : PLift (Upto 5425) := ⟨extend 1 b5424.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5426 : PLift (Upto 5426) := ⟨extend 1 b5425.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5427 : PLift (Upto 5427) := ⟨extend 1 b5426.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5428 : PLift (Upto 5428) := ⟨extend 1 b5427.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5429 : PLift (Upto 5429) := ⟨extend 1 b5428.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5430 : PLift (Upto 5430) := ⟨extend 1 b5429.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5431 : PLift (Upto 5431) := ⟨extend 1 b5430.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5432 : PLift (Upto 5432) := ⟨extend 1 b5431.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5433 : PLift (Upto 5433) := ⟨extend 1 b5432.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5434 : PLift (Upto 5434) := ⟨extend 1 b5433.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5435 : PLift (Upto 5435) := ⟨extend 1 b5434.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5436 : PLift (Upto 5436) := ⟨extend 1 b5435.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5437 : PLift (Upto 5437) := ⟨extend 1 b5436.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5438 : PLift (Upto 5438) := ⟨extend 1 b5437.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5439 : PLift (Upto 5439) := ⟨extend 1 b5438.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5440 : PLift (Upto 5440) := ⟨extend 1 b5439.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5441 : PLift (Upto 5441) := ⟨extend 1 b5440.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5442 : PLift (Upto 5442) := ⟨extend 1 b5441.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5443 : PLift (Upto 5443) := ⟨extend 1 b5442.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5444 : PLift (Upto 5444) := ⟨extend 1 b5443.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5445 : PLift (Upto 5445) := ⟨extend 1 b5444.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5446 : PLift (Upto 5446) := ⟨extend 1 b5445.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5447 : PLift (Upto 5447) := ⟨extend 1 b5446.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5448 : PLift (Upto 5448) := ⟨extend 1 b5447.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5449 : PLift (Upto 5449) := ⟨extend 1 b5448.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5450 : PLift (Upto 5450) := ⟨extend 1 b5449.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5451 : PLift (Upto 5451) := ⟨extend 1 b5450.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5452 : PLift (Upto 5452) := ⟨extend 1 b5451.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5453 : PLift (Upto 5453) := ⟨extend 1 b5452.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5454 : PLift (Upto 5454) := ⟨extend 1 b5453.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5455 : PLift (Upto 5455) := ⟨extend 1 b5454.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5456 : PLift (Upto 5456) := ⟨extend 1 b5455.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5457 : PLift (Upto 5457) := ⟨extend 1 b5456.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5458 : PLift (Upto 5458) := ⟨extend 1 b5457.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5459 : PLift (Upto 5459) := ⟨extend 1 b5458.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5460 : PLift (Upto 5460) := ⟨extend 1 b5459.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5461 : PLift (Upto 5461) := ⟨extend 1 b5460.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5462 : PLift (Upto 5462) := ⟨extend 1 b5461.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5463 : PLift (Upto 5463) := ⟨extend 1 b5462.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5464 : PLift (Upto 5464) := ⟨extend 1 b5463.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5465 : PLift (Upto 5465) := ⟨extend 1 b5464.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5466 : PLift (Upto 5466) := ⟨extend 1 b5465.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5467 : PLift (Upto 5467) := ⟨extend 1 b5466.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5468 : PLift (Upto 5468) := ⟨extend 1 b5467.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5469 : PLift (Upto 5469) := ⟨extend 1 b5468.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5470 : PLift (Upto 5470) := ⟨extend 1 b5469.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5471 : PLift (Upto 5471) := ⟨extend 1 b5470.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5472 : PLift (Upto 5472) := ⟨extend 1 b5471.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5473 : PLift (Upto 5473) := ⟨extend 1 b5472.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5474 : PLift (Upto 5474) := ⟨extend 1 b5473.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5475 : PLift (Upto 5475) := ⟨extend 1 b5474.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5476 : PLift (Upto 5476) := ⟨extend 1 b5475.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5477 : PLift (Upto 5477) := ⟨extend 1 b5476.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5478 : PLift (Upto 5478) := ⟨extend 1 b5477.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5479 : PLift (Upto 5479) := ⟨extend 1 b5478.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5480 : PLift (Upto 5480) := ⟨extend 1 b5479.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5481 : PLift (Upto 5481) := ⟨extend 1 b5480.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5482 : PLift (Upto 5482) := ⟨extend 1 b5481.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5483 : PLift (Upto 5483) := ⟨extend 1 b5482.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5484 : PLift (Upto 5484) := ⟨extend 1 b5483.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5485 : PLift (Upto 5485) := ⟨extend 1 b5484.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5486 : PLift (Upto 5486) := ⟨extend 1 b5485.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5487 : PLift (Upto 5487) := ⟨extend 1 b5486.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5488 : PLift (Upto 5488) := ⟨extend 1 b5487.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5489 : PLift (Upto 5489) := ⟨extend 1 b5488.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5490 : PLift (Upto 5490) := ⟨extend 1 b5489.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5491 : PLift (Upto 5491) := ⟨extend 1 b5490.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5492 : PLift (Upto 5492) := ⟨extend 1 b5491.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5493 : PLift (Upto 5493) := ⟨extend 1 b5492.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5494 : PLift (Upto 5494) := ⟨extend 1 b5493.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5495 : PLift (Upto 5495) := ⟨extend 1 b5494.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5496 : PLift (Upto 5496) := ⟨extend 1 b5495.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5497 : PLift (Upto 5497) := ⟨extend 1 b5496.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5498 : PLift (Upto 5498) := ⟨extend 1 b5497.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5499 : PLift (Upto 5499) := ⟨extend 1 b5498.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5500 : PLift (Upto 5500) := ⟨extend 1 b5499.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5501 : PLift (Upto 5501) := ⟨extend 1 b5500.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5502 : PLift (Upto 5502) := ⟨extend 1 b5501.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5503 : PLift (Upto 5503) := ⟨extend 1 b5502.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5504 : PLift (Upto 5504) := ⟨extend 1 b5503.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5505 : PLift (Upto 5505) := ⟨extend 1 b5504.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5506 : PLift (Upto 5506) := ⟨extend 1 b5505.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5507 : PLift (Upto 5507) := ⟨extend 1 b5506.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5508 : PLift (Upto 5508) := ⟨extend 1 b5507.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5509 : PLift (Upto 5509) := ⟨extend 1 b5508.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5510 : PLift (Upto 5510) := ⟨extend 1 b5509.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5511 : PLift (Upto 5511) := ⟨extend 1 b5510.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5512 : PLift (Upto 5512) := ⟨extend 1 b5511.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5513 : PLift (Upto 5513) := ⟨extend 1 b5512.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5514 : PLift (Upto 5514) := ⟨extend 1 b5513.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5515 : PLift (Upto 5515) := ⟨extend 1 b5514.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5516 : PLift (Upto 5516) := ⟨extend 1 b5515.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5517 : PLift (Upto 5517) := ⟨extend 1 b5516.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5518 : PLift (Upto 5518) := ⟨extend 1 b5517.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5519 : PLift (Upto 5519) := ⟨extend 1 b5518.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5520 : PLift (Upto 5520) := ⟨extend 1 b5519.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5521 : PLift (Upto 5521) := ⟨extend 1 b5520.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5522 : PLift (Upto 5522) := ⟨extend 1 b5521.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5523 : PLift (Upto 5523) := ⟨extend 1 b5522.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5524 : PLift (Upto 5524) := ⟨extend 1 b5523.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5525 : PLift (Upto 5525) := ⟨extend 1 b5524.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5526 : PLift (Upto 5526) := ⟨extend 1 b5525.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5527 : PLift (Upto 5527) := ⟨extend 1 b5526.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5528 : PLift (Upto 5528) := ⟨extend 1 b5527.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5529 : PLift (Upto 5529) := ⟨extend 1 b5528.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5530 : PLift (Upto 5530) := ⟨extend 1 b5529.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5531 : PLift (Upto 5531) := ⟨extend 1 b5530.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5532 : PLift (Upto 5532) := ⟨extend 1 b5531.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5533 : PLift (Upto 5533) := ⟨extend 1 b5532.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5534 : PLift (Upto 5534) := ⟨extend 1 b5533.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5535 : PLift (Upto 5535) := ⟨extend 1 b5534.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5536 : PLift (Upto 5536) := ⟨extend 1 b5535.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5537 : PLift (Upto 5537) := ⟨extend 1 b5536.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5538 : PLift (Upto 5538) := ⟨extend 1 b5537.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5539 : PLift (Upto 5539) := ⟨extend 1 b5538.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5540 : PLift (Upto 5540) := ⟨extend 1 b5539.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5541 : PLift (Upto 5541) := ⟨extend 1 b5540.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5542 : PLift (Upto 5542) := ⟨extend 1 b5541.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5543 : PLift (Upto 5543) := ⟨extend 1 b5542.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5544 : PLift (Upto 5544) := ⟨extend 1 b5543.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5545 : PLift (Upto 5545) := ⟨extend 1 b5544.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5546 : PLift (Upto 5546) := ⟨extend 1 b5545.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5547 : PLift (Upto 5547) := ⟨extend 1 b5546.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5548 : PLift (Upto 5548) := ⟨extend 1 b5547.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5549 : PLift (Upto 5549) := ⟨extend 1 b5548.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5550 : PLift (Upto 5550) := ⟨extend 1 b5549.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5551 : PLift (Upto 5551) := ⟨extend 1 b5550.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5552 : PLift (Upto 5552) := ⟨extend 1 b5551.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5553 : PLift (Upto 5553) := ⟨extend 1 b5552.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5554 : PLift (Upto 5554) := ⟨extend 1 b5553.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5555 : PLift (Upto 5555) := ⟨extend 1 b5554.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5556 : PLift (Upto 5556) := ⟨extend 1 b5555.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5557 : PLift (Upto 5557) := ⟨extend 1 b5556.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5558 : PLift (Upto 5558) := ⟨extend 1 b5557.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5559 : PLift (Upto 5559) := ⟨extend 1 b5558.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5560 : PLift (Upto 5560) := ⟨extend 1 b5559.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5561 : PLift (Upto 5561) := ⟨extend 1 b5560.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5562 : PLift (Upto 5562) := ⟨extend 1 b5561.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5563 : PLift (Upto 5563) := ⟨extend 1 b5562.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5564 : PLift (Upto 5564) := ⟨extend 1 b5563.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5565 : PLift (Upto 5565) := ⟨extend 1 b5564.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5566 : PLift (Upto 5566) := ⟨extend 1 b5565.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5567 : PLift (Upto 5567) := ⟨extend 1 b5566.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5568 : PLift (Upto 5568) := ⟨extend 1 b5567.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5569 : PLift (Upto 5569) := ⟨extend 1 b5568.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5570 : PLift (Upto 5570) := ⟨extend 1 b5569.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5571 : PLift (Upto 5571) := ⟨extend 1 b5570.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5572 : PLift (Upto 5572) := ⟨extend 1 b5571.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5573 : PLift (Upto 5573) := ⟨extend 1 b5572.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5574 : PLift (Upto 5574) := ⟨extend 1 b5573.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5575 : PLift (Upto 5575) := ⟨extend 1 b5574.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5576 : PLift (Upto 5576) := ⟨extend 1 b5575.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5577 : PLift (Upto 5577) := ⟨extend 1 b5576.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5578 : PLift (Upto 5578) := ⟨extend 1 b5577.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5579 : PLift (Upto 5579) := ⟨extend 1 b5578.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5580 : PLift (Upto 5580) := ⟨extend 1 b5579.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5581 : PLift (Upto 5581) := ⟨extend 1 b5580.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5582 : PLift (Upto 5582) := ⟨extend 1 b5581.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5583 : PLift (Upto 5583) := ⟨extend 1 b5582.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5584 : PLift (Upto 5584) := ⟨extend 1 b5583.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5585 : PLift (Upto 5585) := ⟨extend 1 b5584.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5586 : PLift (Upto 5586) := ⟨extend 1 b5585.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5587 : PLift (Upto 5587) := ⟨extend 1 b5586.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5588 : PLift (Upto 5588) := ⟨extend 1 b5587.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5589 : PLift (Upto 5589) := ⟨extend 1 b5588.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5590 : PLift (Upto 5590) := ⟨extend 1 b5589.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5591 : PLift (Upto 5591) := ⟨extend 1 b5590.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5592 : PLift (Upto 5592) := ⟨extend 1 b5591.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5593 : PLift (Upto 5593) := ⟨extend 1 b5592.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5594 : PLift (Upto 5594) := ⟨extend 1 b5593.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5595 : PLift (Upto 5595) := ⟨extend 1 b5594.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5596 : PLift (Upto 5596) := ⟨extend 1 b5595.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5597 : PLift (Upto 5597) := ⟨extend 1 b5596.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5598 : PLift (Upto 5598) := ⟨extend 1 b5597.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5599 : PLift (Upto 5599) := ⟨extend 1 b5598.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5600 : PLift (Upto 5600) := ⟨extend 1 b5599.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5601 : PLift (Upto 5601) := ⟨extend 1 b5600.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5602 : PLift (Upto 5602) := ⟨extend 1 b5601.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5603 : PLift (Upto 5603) := ⟨extend 1 b5602.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5604 : PLift (Upto 5604) := ⟨extend 1 b5603.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5605 : PLift (Upto 5605) := ⟨extend 1 b5604.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5606 : PLift (Upto 5606) := ⟨extend 1 b5605.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5607 : PLift (Upto 5607) := ⟨extend 1 b5606.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5608 : PLift (Upto 5608) := ⟨extend 1 b5607.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5609 : PLift (Upto 5609) := ⟨extend 1 b5608.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5610 : PLift (Upto 5610) := ⟨extend 1 b5609.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5611 : PLift (Upto 5611) := ⟨extend 1 b5610.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5612 : PLift (Upto 5612) := ⟨extend 1 b5611.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5613 : PLift (Upto 5613) := ⟨extend 1 b5612.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5614 : PLift (Upto 5614) := ⟨extend 1 b5613.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5615 : PLift (Upto 5615) := ⟨extend 1 b5614.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5616 : PLift (Upto 5616) := ⟨extend 1 b5615.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5617 : PLift (Upto 5617) := ⟨extend 1 b5616.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5618 : PLift (Upto 5618) := ⟨extend 1 b5617.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5619 : PLift (Upto 5619) := ⟨extend 1 b5618.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5620 : PLift (Upto 5620) := ⟨extend 1 b5619.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5621 : PLift (Upto 5621) := ⟨extend 1 b5620.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5622 : PLift (Upto 5622) := ⟨extend 1 b5621.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5623 : PLift (Upto 5623) := ⟨extend 1 b5622.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5624 : PLift (Upto 5624) := ⟨extend 1 b5623.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5625 : PLift (Upto 5625) := ⟨extend 1 b5624.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5626 : PLift (Upto 5626) := ⟨extend 1 b5625.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5627 : PLift (Upto 5627) := ⟨extend 1 b5626.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5628 : PLift (Upto 5628) := ⟨extend 1 b5627.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5629 : PLift (Upto 5629) := ⟨extend 1 b5628.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5630 : PLift (Upto 5630) := ⟨extend 1 b5629.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5631 : PLift (Upto 5631) := ⟨extend 1 b5630.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5632 : PLift (Upto 5632) := ⟨extend 1 b5631.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5633 : PLift (Upto 5633) := ⟨extend 1 b5632.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5634 : PLift (Upto 5634) := ⟨extend 1 b5633.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5635 : PLift (Upto 5635) := ⟨extend 1 b5634.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5636 : PLift (Upto 5636) := ⟨extend 1 b5635.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5637 : PLift (Upto 5637) := ⟨extend 1 b5636.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5638 : PLift (Upto 5638) := ⟨extend 1 b5637.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5639 : PLift (Upto 5639) := ⟨extend 1 b5638.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5640 : PLift (Upto 5640) := ⟨extend 1 b5639.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5641 : PLift (Upto 5641) := ⟨extend 1 b5640.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5642 : PLift (Upto 5642) := ⟨extend 1 b5641.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5643 : PLift (Upto 5643) := ⟨extend 1 b5642.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5644 : PLift (Upto 5644) := ⟨extend 1 b5643.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5645 : PLift (Upto 5645) := ⟨extend 1 b5644.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5646 : PLift (Upto 5646) := ⟨extend 1 b5645.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5647 : PLift (Upto 5647) := ⟨extend 1 b5646.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5648 : PLift (Upto 5648) := ⟨extend 1 b5647.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5649 : PLift (Upto 5649) := ⟨extend 1 b5648.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5650 : PLift (Upto 5650) := ⟨extend 1 b5649.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5651 : PLift (Upto 5651) := ⟨extend 1 b5650.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5652 : PLift (Upto 5652) := ⟨extend 1 b5651.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5653 : PLift (Upto 5653) := ⟨extend 1 b5652.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5654 : PLift (Upto 5654) := ⟨extend 1 b5653.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5655 : PLift (Upto 5655) := ⟨extend 1 b5654.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5656 : PLift (Upto 5656) := ⟨extend 1 b5655.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5657 : PLift (Upto 5657) := ⟨extend 1 b5656.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5658 : PLift (Upto 5658) := ⟨extend 1 b5657.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5659 : PLift (Upto 5659) := ⟨extend 1 b5658.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5660 : PLift (Upto 5660) := ⟨extend 1 b5659.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5661 : PLift (Upto 5661) := ⟨extend 1 b5660.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5662 : PLift (Upto 5662) := ⟨extend 1 b5661.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5663 : PLift (Upto 5663) := ⟨extend 1 b5662.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5664 : PLift (Upto 5664) := ⟨extend 1 b5663.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5665 : PLift (Upto 5665) := ⟨extend 1 b5664.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5666 : PLift (Upto 5666) := ⟨extend 1 b5665.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5667 : PLift (Upto 5667) := ⟨extend 1 b5666.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5668 : PLift (Upto 5668) := ⟨extend 1 b5667.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5669 : PLift (Upto 5669) := ⟨extend 1 b5668.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5670 : PLift (Upto 5670) := ⟨extend 1 b5669.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5671 : PLift (Upto 5671) := ⟨extend 1 b5670.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5672 : PLift (Upto 5672) := ⟨extend 1 b5671.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5673 : PLift (Upto 5673) := ⟨extend 1 b5672.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5674 : PLift (Upto 5674) := ⟨extend 1 b5673.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5675 : PLift (Upto 5675) := ⟨extend 1 b5674.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5676 : PLift (Upto 5676) := ⟨extend 1 b5675.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5677 : PLift (Upto 5677) := ⟨extend 1 b5676.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5678 : PLift (Upto 5678) := ⟨extend 1 b5677.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5679 : PLift (Upto 5679) := ⟨extend 1 b5678.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5680 : PLift (Upto 5680) := ⟨extend 1 b5679.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5681 : PLift (Upto 5681) := ⟨extend 1 b5680.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5682 : PLift (Upto 5682) := ⟨extend 1 b5681.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5683 : PLift (Upto 5683) := ⟨extend 1 b5682.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5684 : PLift (Upto 5684) := ⟨extend 1 b5683.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5685 : PLift (Upto 5685) := ⟨extend 1 b5684.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5686 : PLift (Upto 5686) := ⟨extend 1 b5685.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5687 : PLift (Upto 5687) := ⟨extend 1 b5686.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5688 : PLift (Upto 5688) := ⟨extend 1 b5687.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5689 : PLift (Upto 5689) := ⟨extend 1 b5688.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5690 : PLift (Upto 5690) := ⟨extend 1 b5689.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5691 : PLift (Upto 5691) := ⟨extend 1 b5690.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5692 : PLift (Upto 5692) := ⟨extend 1 b5691.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5693 : PLift (Upto 5693) := ⟨extend 1 b5692.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5694 : PLift (Upto 5694) := ⟨extend 1 b5693.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5695 : PLift (Upto 5695) := ⟨extend 1 b5694.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5696 : PLift (Upto 5696) := ⟨extend 1 b5695.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5697 : PLift (Upto 5697) := ⟨extend 1 b5696.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5698 : PLift (Upto 5698) := ⟨extend 1 b5697.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5699 : PLift (Upto 5699) := ⟨extend 1 b5698.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5700 : PLift (Upto 5700) := ⟨extend 1 b5699.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5701 : PLift (Upto 5701) := ⟨extend 1 b5700.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5702 : PLift (Upto 5702) := ⟨extend 1 b5701.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5703 : PLift (Upto 5703) := ⟨extend 1 b5702.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5704 : PLift (Upto 5704) := ⟨extend 1 b5703.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5705 : PLift (Upto 5705) := ⟨extend 1 b5704.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5706 : PLift (Upto 5706) := ⟨extend 1 b5705.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5707 : PLift (Upto 5707) := ⟨extend 1 b5706.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5708 : PLift (Upto 5708) := ⟨extend 1 b5707.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5709 : PLift (Upto 5709) := ⟨extend 1 b5708.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5710 : PLift (Upto 5710) := ⟨extend 1 b5709.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5711 : PLift (Upto 5711) := ⟨extend 1 b5710.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5712 : PLift (Upto 5712) := ⟨extend 1 b5711.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5713 : PLift (Upto 5713) := ⟨extend 1 b5712.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5714 : PLift (Upto 5714) := ⟨extend 1 b5713.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5715 : PLift (Upto 5715) := ⟨extend 1 b5714.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5716 : PLift (Upto 5716) := ⟨extend 1 b5715.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5717 : PLift (Upto 5717) := ⟨extend 1 b5716.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5718 : PLift (Upto 5718) := ⟨extend 1 b5717.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5719 : PLift (Upto 5719) := ⟨extend 1 b5718.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5720 : PLift (Upto 5720) := ⟨extend 1 b5719.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5721 : PLift (Upto 5721) := ⟨extend 1 b5720.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5722 : PLift (Upto 5722) := ⟨extend 1 b5721.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5723 : PLift (Upto 5723) := ⟨extend 1 b5722.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5724 : PLift (Upto 5724) := ⟨extend 1 b5723.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5725 : PLift (Upto 5725) := ⟨extend 1 b5724.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5726 : PLift (Upto 5726) := ⟨extend 1 b5725.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5727 : PLift (Upto 5727) := ⟨extend 1 b5726.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5728 : PLift (Upto 5728) := ⟨extend 1 b5727.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5729 : PLift (Upto 5729) := ⟨extend 1 b5728.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5730 : PLift (Upto 5730) := ⟨extend 1 b5729.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5731 : PLift (Upto 5731) := ⟨extend 1 b5730.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5732 : PLift (Upto 5732) := ⟨extend 1 b5731.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5733 : PLift (Upto 5733) := ⟨extend 1 b5732.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5734 : PLift (Upto 5734) := ⟨extend 1 b5733.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5735 : PLift (Upto 5735) := ⟨extend 1 b5734.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5736 : PLift (Upto 5736) := ⟨extend 1 b5735.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5737 : PLift (Upto 5737) := ⟨extend 1 b5736.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5738 : PLift (Upto 5738) := ⟨extend 1 b5737.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5739 : PLift (Upto 5739) := ⟨extend 1 b5738.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5740 : PLift (Upto 5740) := ⟨extend 1 b5739.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5741 : PLift (Upto 5741) := ⟨extend 1 b5740.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5742 : PLift (Upto 5742) := ⟨extend 1 b5741.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5743 : PLift (Upto 5743) := ⟨extend 1 b5742.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5744 : PLift (Upto 5744) := ⟨extend 1 b5743.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5745 : PLift (Upto 5745) := ⟨extend 1 b5744.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5746 : PLift (Upto 5746) := ⟨extend 1 b5745.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5747 : PLift (Upto 5747) := ⟨extend 1 b5746.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5748 : PLift (Upto 5748) := ⟨extend 1 b5747.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5749 : PLift (Upto 5749) := ⟨extend 1 b5748.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5750 : PLift (Upto 5750) := ⟨extend 1 b5749.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5751 : PLift (Upto 5751) := ⟨extend 1 b5750.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5752 : PLift (Upto 5752) := ⟨extend 1 b5751.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5753 : PLift (Upto 5753) := ⟨extend 1 b5752.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5754 : PLift (Upto 5754) := ⟨extend 1 b5753.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5755 : PLift (Upto 5755) := ⟨extend 1 b5754.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5756 : PLift (Upto 5756) := ⟨extend 1 b5755.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5757 : PLift (Upto 5757) := ⟨extend 1 b5756.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5758 : PLift (Upto 5758) := ⟨extend 1 b5757.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5759 : PLift (Upto 5759) := ⟨extend 1 b5758.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5760 : PLift (Upto 5760) := ⟨extend 1 b5759.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5761 : PLift (Upto 5761) := ⟨extend 1 b5760.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5762 : PLift (Upto 5762) := ⟨extend 1 b5761.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5763 : PLift (Upto 5763) := ⟨extend 1 b5762.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5764 : PLift (Upto 5764) := ⟨extend 1 b5763.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5765 : PLift (Upto 5765) := ⟨extend 1 b5764.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5766 : PLift (Upto 5766) := ⟨extend 1 b5765.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5767 : PLift (Upto 5767) := ⟨extend 1 b5766.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5768 : PLift (Upto 5768) := ⟨extend 1 b5767.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5769 : PLift (Upto 5769) := ⟨extend 1 b5768.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5770 : PLift (Upto 5770) := ⟨extend 1 b5769.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5771 : PLift (Upto 5771) := ⟨extend 1 b5770.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5772 : PLift (Upto 5772) := ⟨extend 1 b5771.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5773 : PLift (Upto 5773) := ⟨extend 1 b5772.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5774 : PLift (Upto 5774) := ⟨extend 1 b5773.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5775 : PLift (Upto 5775) := ⟨extend 1 b5774.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5776 : PLift (Upto 5776) := ⟨extend 1 b5775.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5777 : PLift (Upto 5777) := ⟨extend 1 b5776.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5778 : PLift (Upto 5778) := ⟨extend 1 b5777.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5779 : PLift (Upto 5779) := ⟨extend 1 b5778.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5780 : PLift (Upto 5780) := ⟨extend 1 b5779.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5781 : PLift (Upto 5781) := ⟨extend 1 b5780.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5782 : PLift (Upto 5782) := ⟨extend 1 b5781.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5783 : PLift (Upto 5783) := ⟨extend 1 b5782.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5784 : PLift (Upto 5784) := ⟨extend 1 b5783.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5785 : PLift (Upto 5785) := ⟨extend 1 b5784.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5786 : PLift (Upto 5786) := ⟨extend 1 b5785.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5787 : PLift (Upto 5787) := ⟨extend 1 b5786.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5788 : PLift (Upto 5788) := ⟨extend 1 b5787.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5789 : PLift (Upto 5789) := ⟨extend 1 b5788.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5790 : PLift (Upto 5790) := ⟨extend 1 b5789.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5791 : PLift (Upto 5791) := ⟨extend 1 b5790.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5792 : PLift (Upto 5792) := ⟨extend 1 b5791.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5793 : PLift (Upto 5793) := ⟨extend 1 b5792.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5794 : PLift (Upto 5794) := ⟨extend 1 b5793.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5795 : PLift (Upto 5795) := ⟨extend 1 b5794.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5796 : PLift (Upto 5796) := ⟨extend 1 b5795.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5797 : PLift (Upto 5797) := ⟨extend 1 b5796.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5798 : PLift (Upto 5798) := ⟨extend 1 b5797.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5799 : PLift (Upto 5799) := ⟨extend 1 b5798.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5800 : PLift (Upto 5800) := ⟨extend 1 b5799.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5801 : PLift (Upto 5801) := ⟨extend 1 b5800.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5802 : PLift (Upto 5802) := ⟨extend 1 b5801.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5803 : PLift (Upto 5803) := ⟨extend 1 b5802.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5804 : PLift (Upto 5804) := ⟨extend 1 b5803.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5805 : PLift (Upto 5805) := ⟨extend 1 b5804.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5806 : PLift (Upto 5806) := ⟨extend 1 b5805.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5807 : PLift (Upto 5807) := ⟨extend 1 b5806.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5808 : PLift (Upto 5808) := ⟨extend 1 b5807.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5809 : PLift (Upto 5809) := ⟨extend 1 b5808.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5810 : PLift (Upto 5810) := ⟨extend 1 b5809.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5811 : PLift (Upto 5811) := ⟨extend 1 b5810.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5812 : PLift (Upto 5812) := ⟨extend 1 b5811.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5813 : PLift (Upto 5813) := ⟨extend 1 b5812.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5814 : PLift (Upto 5814) := ⟨extend 1 b5813.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5815 : PLift (Upto 5815) := ⟨extend 1 b5814.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5816 : PLift (Upto 5816) := ⟨extend 1 b5815.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5817 : PLift (Upto 5817) := ⟨extend 1 b5816.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5818 : PLift (Upto 5818) := ⟨extend 1 b5817.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5819 : PLift (Upto 5819) := ⟨extend 1 b5818.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5820 : PLift (Upto 5820) := ⟨extend 1 b5819.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5821 : PLift (Upto 5821) := ⟨extend 1 b5820.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5822 : PLift (Upto 5822) := ⟨extend 1 b5821.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5823 : PLift (Upto 5823) := ⟨extend 1 b5822.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5824 : PLift (Upto 5824) := ⟨extend 1 b5823.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5825 : PLift (Upto 5825) := ⟨extend 1 b5824.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5826 : PLift (Upto 5826) := ⟨extend 1 b5825.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5827 : PLift (Upto 5827) := ⟨extend 1 b5826.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5828 : PLift (Upto 5828) := ⟨extend 1 b5827.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5829 : PLift (Upto 5829) := ⟨extend 1 b5828.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5830 : PLift (Upto 5830) := ⟨extend 1 b5829.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5831 : PLift (Upto 5831) := ⟨extend 1 b5830.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5832 : PLift (Upto 5832) := ⟨extend 1 b5831.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5833 : PLift (Upto 5833) := ⟨extend 1 b5832.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5834 : PLift (Upto 5834) := ⟨extend 1 b5833.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5835 : PLift (Upto 5835) := ⟨extend 1 b5834.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5836 : PLift (Upto 5836) := ⟨extend 1 b5835.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5837 : PLift (Upto 5837) := ⟨extend 1 b5836.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5838 : PLift (Upto 5838) := ⟨extend 1 b5837.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5839 : PLift (Upto 5839) := ⟨extend 1 b5838.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5840 : PLift (Upto 5840) := ⟨extend 1 b5839.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5841 : PLift (Upto 5841) := ⟨extend 1 b5840.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5842 : PLift (Upto 5842) := ⟨extend 1 b5841.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5843 : PLift (Upto 5843) := ⟨extend 1 b5842.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5844 : PLift (Upto 5844) := ⟨extend 1 b5843.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5845 : PLift (Upto 5845) := ⟨extend 1 b5844.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5846 : PLift (Upto 5846) := ⟨extend 1 b5845.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5847 : PLift (Upto 5847) := ⟨extend 1 b5846.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5848 : PLift (Upto 5848) := ⟨extend 1 b5847.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5849 : PLift (Upto 5849) := ⟨extend 1 b5848.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5850 : PLift (Upto 5850) := ⟨extend 1 b5849.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5851 : PLift (Upto 5851) := ⟨extend 1 b5850.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5852 : PLift (Upto 5852) := ⟨extend 1 b5851.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5853 : PLift (Upto 5853) := ⟨extend 1 b5852.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5854 : PLift (Upto 5854) := ⟨extend 1 b5853.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5855 : PLift (Upto 5855) := ⟨extend 1 b5854.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5856 : PLift (Upto 5856) := ⟨extend 1 b5855.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5857 : PLift (Upto 5857) := ⟨extend 1 b5856.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5858 : PLift (Upto 5858) := ⟨extend 1 b5857.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5859 : PLift (Upto 5859) := ⟨extend 1 b5858.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5860 : PLift (Upto 5860) := ⟨extend 1 b5859.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5861 : PLift (Upto 5861) := ⟨extend 1 b5860.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5862 : PLift (Upto 5862) := ⟨extend 1 b5861.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5863 : PLift (Upto 5863) := ⟨extend 1 b5862.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5864 : PLift (Upto 5864) := ⟨extend 1 b5863.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5865 : PLift (Upto 5865) := ⟨extend 1 b5864.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5866 : PLift (Upto 5866) := ⟨extend 1 b5865.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5867 : PLift (Upto 5867) := ⟨extend 1 b5866.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5868 : PLift (Upto 5868) := ⟨extend 1 b5867.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5869 : PLift (Upto 5869) := ⟨extend 1 b5868.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5870 : PLift (Upto 5870) := ⟨extend 1 b5869.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5871 : PLift (Upto 5871) := ⟨extend 1 b5870.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5872 : PLift (Upto 5872) := ⟨extend 1 b5871.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5873 : PLift (Upto 5873) := ⟨extend 1 b5872.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5874 : PLift (Upto 5874) := ⟨extend 1 b5873.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5875 : PLift (Upto 5875) := ⟨extend 1 b5874.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5876 : PLift (Upto 5876) := ⟨extend 1 b5875.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5877 : PLift (Upto 5877) := ⟨extend 1 b5876.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5878 : PLift (Upto 5878) := ⟨extend 1 b5877.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5879 : PLift (Upto 5879) := ⟨extend 1 b5878.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5880 : PLift (Upto 5880) := ⟨extend 1 b5879.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5881 : PLift (Upto 5881) := ⟨extend 1 b5880.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5882 : PLift (Upto 5882) := ⟨extend 1 b5881.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5883 : PLift (Upto 5883) := ⟨extend 1 b5882.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5884 : PLift (Upto 5884) := ⟨extend 1 b5883.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5885 : PLift (Upto 5885) := ⟨extend 1 b5884.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5886 : PLift (Upto 5886) := ⟨extend 1 b5885.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5887 : PLift (Upto 5887) := ⟨extend 1 b5886.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5888 : PLift (Upto 5888) := ⟨extend 1 b5887.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5889 : PLift (Upto 5889) := ⟨extend 1 b5888.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5890 : PLift (Upto 5890) := ⟨extend 1 b5889.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5891 : PLift (Upto 5891) := ⟨extend 1 b5890.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5892 : PLift (Upto 5892) := ⟨extend 1 b5891.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5893 : PLift (Upto 5893) := ⟨extend 1 b5892.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5894 : PLift (Upto 5894) := ⟨extend 1 b5893.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5895 : PLift (Upto 5895) := ⟨extend 1 b5894.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5896 : PLift (Upto 5896) := ⟨extend 1 b5895.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5897 : PLift (Upto 5897) := ⟨extend 1 b5896.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5898 : PLift (Upto 5898) := ⟨extend 1 b5897.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5899 : PLift (Upto 5899) := ⟨extend 1 b5898.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5900 : PLift (Upto 5900) := ⟨extend 1 b5899.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5901 : PLift (Upto 5901) := ⟨extend 1 b5900.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5902 : PLift (Upto 5902) := ⟨extend 1 b5901.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5903 : PLift (Upto 5903) := ⟨extend 1 b5902.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5904 : PLift (Upto 5904) := ⟨extend 1 b5903.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5905 : PLift (Upto 5905) := ⟨extend 1 b5904.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5906 : PLift (Upto 5906) := ⟨extend 1 b5905.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5907 : PLift (Upto 5907) := ⟨extend 1 b5906.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5908 : PLift (Upto 5908) := ⟨extend 1 b5907.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5909 : PLift (Upto 5909) := ⟨extend 1 b5908.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5910 : PLift (Upto 5910) := ⟨extend 1 b5909.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5911 : PLift (Upto 5911) := ⟨extend 1 b5910.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5912 : PLift (Upto 5912) := ⟨extend 1 b5911.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5913 : PLift (Upto 5913) := ⟨extend 1 b5912.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5914 : PLift (Upto 5914) := ⟨extend 1 b5913.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5915 : PLift (Upto 5915) := ⟨extend 1 b5914.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5916 : PLift (Upto 5916) := ⟨extend 1 b5915.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5917 : PLift (Upto 5917) := ⟨extend 1 b5916.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5918 : PLift (Upto 5918) := ⟨extend 1 b5917.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5919 : PLift (Upto 5919) := ⟨extend 1 b5918.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5920 : PLift (Upto 5920) := ⟨extend 1 b5919.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5921 : PLift (Upto 5921) := ⟨extend 1 b5920.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5922 : PLift (Upto 5922) := ⟨extend 1 b5921.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5923 : PLift (Upto 5923) := ⟨extend 1 b5922.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5924 : PLift (Upto 5924) := ⟨extend 1 b5923.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5925 : PLift (Upto 5925) := ⟨extend 1 b5924.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5926 : PLift (Upto 5926) := ⟨extend 1 b5925.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5927 : PLift (Upto 5927) := ⟨extend 1 b5926.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5928 : PLift (Upto 5928) := ⟨extend 1 b5927.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5929 : PLift (Upto 5929) := ⟨extend 1 b5928.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5930 : PLift (Upto 5930) := ⟨extend 1 b5929.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5931 : PLift (Upto 5931) := ⟨extend 1 b5930.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5932 : PLift (Upto 5932) := ⟨extend 1 b5931.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5933 : PLift (Upto 5933) := ⟨extend 1 b5932.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5934 : PLift (Upto 5934) := ⟨extend 1 b5933.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5935 : PLift (Upto 5935) := ⟨extend 1 b5934.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5936 : PLift (Upto 5936) := ⟨extend 1 b5935.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5937 : PLift (Upto 5937) := ⟨extend 1 b5936.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5938 : PLift (Upto 5938) := ⟨extend 1 b5937.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5939 : PLift (Upto 5939) := ⟨extend 1 b5938.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5940 : PLift (Upto 5940) := ⟨extend 1 b5939.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5941 : PLift (Upto 5941) := ⟨extend 1 b5940.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5942 : PLift (Upto 5942) := ⟨extend 1 b5941.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5943 : PLift (Upto 5943) := ⟨extend 1 b5942.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5944 : PLift (Upto 5944) := ⟨extend 1 b5943.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5945 : PLift (Upto 5945) := ⟨extend 1 b5944.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5946 : PLift (Upto 5946) := ⟨extend 1 b5945.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5947 : PLift (Upto 5947) := ⟨extend 1 b5946.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5948 : PLift (Upto 5948) := ⟨extend 1 b5947.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5949 : PLift (Upto 5949) := ⟨extend 1 b5948.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5950 : PLift (Upto 5950) := ⟨extend 1 b5949.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5951 : PLift (Upto 5951) := ⟨extend 1 b5950.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5952 : PLift (Upto 5952) := ⟨extend 1 b5951.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5953 : PLift (Upto 5953) := ⟨extend 1 b5952.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5954 : PLift (Upto 5954) := ⟨extend 1 b5953.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5955 : PLift (Upto 5955) := ⟨extend 1 b5954.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5956 : PLift (Upto 5956) := ⟨extend 1 b5955.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5957 : PLift (Upto 5957) := ⟨extend 1 b5956.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5958 : PLift (Upto 5958) := ⟨extend 1 b5957.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5959 : PLift (Upto 5959) := ⟨extend 1 b5958.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5960 : PLift (Upto 5960) := ⟨extend 1 b5959.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5961 : PLift (Upto 5961) := ⟨extend 1 b5960.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5962 : PLift (Upto 5962) := ⟨extend 1 b5961.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5963 : PLift (Upto 5963) := ⟨extend 1 b5962.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5964 : PLift (Upto 5964) := ⟨extend 1 b5963.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5965 : PLift (Upto 5965) := ⟨extend 1 b5964.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5966 : PLift (Upto 5966) := ⟨extend 1 b5965.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5967 : PLift (Upto 5967) := ⟨extend 1 b5966.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5968 : PLift (Upto 5968) := ⟨extend 1 b5967.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5969 : PLift (Upto 5969) := ⟨extend 1 b5968.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5970 : PLift (Upto 5970) := ⟨extend 1 b5969.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5971 : PLift (Upto 5971) := ⟨extend 1 b5970.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5972 : PLift (Upto 5972) := ⟨extend 1 b5971.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5973 : PLift (Upto 5973) := ⟨extend 1 b5972.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5974 : PLift (Upto 5974) := ⟨extend 1 b5973.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5975 : PLift (Upto 5975) := ⟨extend 1 b5974.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5976 : PLift (Upto 5976) := ⟨extend 1 b5975.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5977 : PLift (Upto 5977) := ⟨extend 1 b5976.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5978 : PLift (Upto 5978) := ⟨extend 1 b5977.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5979 : PLift (Upto 5979) := ⟨extend 1 b5978.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5980 : PLift (Upto 5980) := ⟨extend 1 b5979.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5981 : PLift (Upto 5981) := ⟨extend 1 b5980.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5982 : PLift (Upto 5982) := ⟨extend 1 b5981.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5983 : PLift (Upto 5983) := ⟨extend 1 b5982.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5984 : PLift (Upto 5984) := ⟨extend 1 b5983.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5985 : PLift (Upto 5985) := ⟨extend 1 b5984.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5986 : PLift (Upto 5986) := ⟨extend 1 b5985.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5987 : PLift (Upto 5987) := ⟨extend 1 b5986.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5988 : PLift (Upto 5988) := ⟨extend 1 b5987.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5989 : PLift (Upto 5989) := ⟨extend 1 b5988.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5990 : PLift (Upto 5990) := ⟨extend 1 b5989.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5991 : PLift (Upto 5991) := ⟨extend 1 b5990.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5992 : PLift (Upto 5992) := ⟨extend 1 b5991.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5993 : PLift (Upto 5993) := ⟨extend 1 b5992.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5994 : PLift (Upto 5994) := ⟨extend 1 b5993.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5995 : PLift (Upto 5995) := ⟨extend 1 b5994.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5996 : PLift (Upto 5996) := ⟨extend 1 b5995.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5997 : PLift (Upto 5997) := ⟨extend 1 b5996.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5998 : PLift (Upto 5998) := ⟨extend 1 b5997.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b5999 : PLift (Upto 5999) := ⟨extend 1 b5998.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6000 : PLift (Upto 6000) := ⟨extend 1 b5999.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6001 : PLift (Upto 6001) := ⟨extend 1 b6000.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6002 : PLift (Upto 6002) := ⟨extend 1 b6001.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6003 : PLift (Upto 6003) := ⟨extend 1 b6002.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6004 : PLift (Upto 6004) := ⟨extend 1 b6003.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6005 : PLift (Upto 6005) := ⟨extend 1 b6004.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6006 : PLift (Upto 6006) := ⟨extend 1 b6005.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6007 : PLift (Upto 6007) := ⟨extend 1 b6006.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6008 : PLift (Upto 6008) := ⟨extend 1 b6007.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6009 : PLift (Upto 6009) := ⟨extend 1 b6008.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6010 : PLift (Upto 6010) := ⟨extend 1 b6009.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6011 : PLift (Upto 6011) := ⟨extend 1 b6010.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6012 : PLift (Upto 6012) := ⟨extend 1 b6011.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6013 : PLift (Upto 6013) := ⟨extend 1 b6012.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6014 : PLift (Upto 6014) := ⟨extend 1 b6013.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6015 : PLift (Upto 6015) := ⟨extend 1 b6014.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6016 : PLift (Upto 6016) := ⟨extend 1 b6015.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6017 : PLift (Upto 6017) := ⟨extend 1 b6016.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6018 : PLift (Upto 6018) := ⟨extend 1 b6017.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6019 : PLift (Upto 6019) := ⟨extend 1 b6018.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6020 : PLift (Upto 6020) := ⟨extend 1 b6019.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6021 : PLift (Upto 6021) := ⟨extend 1 b6020.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6022 : PLift (Upto 6022) := ⟨extend 1 b6021.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6023 : PLift (Upto 6023) := ⟨extend 1 b6022.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6024 : PLift (Upto 6024) := ⟨extend 1 b6023.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6025 : PLift (Upto 6025) := ⟨extend 1 b6024.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6026 : PLift (Upto 6026) := ⟨extend 1 b6025.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6027 : PLift (Upto 6027) := ⟨extend 1 b6026.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6028 : PLift (Upto 6028) := ⟨extend 1 b6027.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6029 : PLift (Upto 6029) := ⟨extend 1 b6028.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6030 : PLift (Upto 6030) := ⟨extend 1 b6029.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6031 : PLift (Upto 6031) := ⟨extend 1 b6030.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6032 : PLift (Upto 6032) := ⟨extend 1 b6031.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6033 : PLift (Upto 6033) := ⟨extend 1 b6032.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6034 : PLift (Upto 6034) := ⟨extend 1 b6033.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6035 : PLift (Upto 6035) := ⟨extend 1 b6034.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6036 : PLift (Upto 6036) := ⟨extend 1 b6035.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6037 : PLift (Upto 6037) := ⟨extend 1 b6036.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6038 : PLift (Upto 6038) := ⟨extend 1 b6037.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6039 : PLift (Upto 6039) := ⟨extend 1 b6038.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6040 : PLift (Upto 6040) := ⟨extend 1 b6039.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6041 : PLift (Upto 6041) := ⟨extend 1 b6040.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6042 : PLift (Upto 6042) := ⟨extend 1 b6041.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6043 : PLift (Upto 6043) := ⟨extend 1 b6042.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6044 : PLift (Upto 6044) := ⟨extend 1 b6043.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6045 : PLift (Upto 6045) := ⟨extend 1 b6044.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6046 : PLift (Upto 6046) := ⟨extend 1 b6045.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6047 : PLift (Upto 6047) := ⟨extend 1 b6046.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6048 : PLift (Upto 6048) := ⟨extend 1 b6047.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6049 : PLift (Upto 6049) := ⟨extend 1 b6048.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6050 : PLift (Upto 6050) := ⟨extend 1 b6049.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6051 : PLift (Upto 6051) := ⟨extend 1 b6050.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6052 : PLift (Upto 6052) := ⟨extend 1 b6051.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6053 : PLift (Upto 6053) := ⟨extend 1 b6052.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6054 : PLift (Upto 6054) := ⟨extend 1 b6053.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6055 : PLift (Upto 6055) := ⟨extend 1 b6054.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6056 : PLift (Upto 6056) := ⟨extend 1 b6055.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6057 : PLift (Upto 6057) := ⟨extend 1 b6056.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6058 : PLift (Upto 6058) := ⟨extend 1 b6057.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6059 : PLift (Upto 6059) := ⟨extend 1 b6058.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6060 : PLift (Upto 6060) := ⟨extend 1 b6059.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6061 : PLift (Upto 6061) := ⟨extend 1 b6060.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6062 : PLift (Upto 6062) := ⟨extend 1 b6061.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6063 : PLift (Upto 6063) := ⟨extend 1 b6062.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6064 : PLift (Upto 6064) := ⟨extend 1 b6063.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6065 : PLift (Upto 6065) := ⟨extend 1 b6064.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6066 : PLift (Upto 6066) := ⟨extend 1 b6065.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6067 : PLift (Upto 6067) := ⟨extend 1 b6066.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6068 : PLift (Upto 6068) := ⟨extend 1 b6067.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6069 : PLift (Upto 6069) := ⟨extend 1 b6068.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6070 : PLift (Upto 6070) := ⟨extend 1 b6069.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6071 : PLift (Upto 6071) := ⟨extend 1 b6070.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6072 : PLift (Upto 6072) := ⟨extend 1 b6071.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6073 : PLift (Upto 6073) := ⟨extend 1 b6072.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6074 : PLift (Upto 6074) := ⟨extend 1 b6073.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6075 : PLift (Upto 6075) := ⟨extend 1 b6074.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6076 : PLift (Upto 6076) := ⟨extend 1 b6075.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6077 : PLift (Upto 6077) := ⟨extend 1 b6076.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6078 : PLift (Upto 6078) := ⟨extend 1 b6077.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6079 : PLift (Upto 6079) := ⟨extend 1 b6078.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6080 : PLift (Upto 6080) := ⟨extend 1 b6079.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6081 : PLift (Upto 6081) := ⟨extend 1 b6080.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6082 : PLift (Upto 6082) := ⟨extend 1 b6081.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6083 : PLift (Upto 6083) := ⟨extend 1 b6082.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6084 : PLift (Upto 6084) := ⟨extend 1 b6083.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6085 : PLift (Upto 6085) := ⟨extend 1 b6084.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6086 : PLift (Upto 6086) := ⟨extend 1 b6085.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6087 : PLift (Upto 6087) := ⟨extend 1 b6086.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6088 : PLift (Upto 6088) := ⟨extend 1 b6087.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6089 : PLift (Upto 6089) := ⟨extend 1 b6088.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6090 : PLift (Upto 6090) := ⟨extend 1 b6089.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6091 : PLift (Upto 6091) := ⟨extend 1 b6090.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6092 : PLift (Upto 6092) := ⟨extend 1 b6091.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6093 : PLift (Upto 6093) := ⟨extend 1 b6092.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6094 : PLift (Upto 6094) := ⟨extend 1 b6093.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6095 : PLift (Upto 6095) := ⟨extend 1 b6094.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6096 : PLift (Upto 6096) := ⟨extend 1 b6095.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6097 : PLift (Upto 6097) := ⟨extend 1 b6096.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6098 : PLift (Upto 6098) := ⟨extend 1 b6097.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6099 : PLift (Upto 6099) := ⟨extend 1 b6098.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6100 : PLift (Upto 6100) := ⟨extend 1 b6099.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6101 : PLift (Upto 6101) := ⟨extend 1 b6100.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6102 : PLift (Upto 6102) := ⟨extend 1 b6101.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6103 : PLift (Upto 6103) := ⟨extend 1 b6102.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6104 : PLift (Upto 6104) := ⟨extend 1 b6103.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6105 : PLift (Upto 6105) := ⟨extend 1 b6104.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6106 : PLift (Upto 6106) := ⟨extend 1 b6105.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6107 : PLift (Upto 6107) := ⟨extend 1 b6106.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6108 : PLift (Upto 6108) := ⟨extend 1 b6107.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6109 : PLift (Upto 6109) := ⟨extend 1 b6108.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6110 : PLift (Upto 6110) := ⟨extend 1 b6109.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6111 : PLift (Upto 6111) := ⟨extend 1 b6110.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6112 : PLift (Upto 6112) := ⟨extend 1 b6111.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6113 : PLift (Upto 6113) := ⟨extend 1 b6112.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6114 : PLift (Upto 6114) := ⟨extend 1 b6113.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6115 : PLift (Upto 6115) := ⟨extend 1 b6114.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6116 : PLift (Upto 6116) := ⟨extend 1 b6115.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6117 : PLift (Upto 6117) := ⟨extend 1 b6116.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6118 : PLift (Upto 6118) := ⟨extend 1 b6117.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6119 : PLift (Upto 6119) := ⟨extend 1 b6118.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6120 : PLift (Upto 6120) := ⟨extend 1 b6119.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6121 : PLift (Upto 6121) := ⟨extend 1 b6120.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6122 : PLift (Upto 6122) := ⟨extend 1 b6121.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6123 : PLift (Upto 6123) := ⟨extend 1 b6122.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6124 : PLift (Upto 6124) := ⟨extend 1 b6123.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6125 : PLift (Upto 6125) := ⟨extend 1 b6124.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6126 : PLift (Upto 6126) := ⟨extend 1 b6125.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6127 : PLift (Upto 6127) := ⟨extend 1 b6126.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6128 : PLift (Upto 6128) := ⟨extend 1 b6127.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6129 : PLift (Upto 6129) := ⟨extend 1 b6128.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6130 : PLift (Upto 6130) := ⟨extend 1 b6129.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6131 : PLift (Upto 6131) := ⟨extend 1 b6130.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6132 : PLift (Upto 6132) := ⟨extend 1 b6131.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6133 : PLift (Upto 6133) := ⟨extend 1 b6132.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6134 : PLift (Upto 6134) := ⟨extend 1 b6133.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6135 : PLift (Upto 6135) := ⟨extend 1 b6134.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6136 : PLift (Upto 6136) := ⟨extend 1 b6135.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6137 : PLift (Upto 6137) := ⟨extend 1 b6136.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6138 : PLift (Upto 6138) := ⟨extend 1 b6137.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6139 : PLift (Upto 6139) := ⟨extend 1 b6138.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6140 : PLift (Upto 6140) := ⟨extend 1 b6139.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6141 : PLift (Upto 6141) := ⟨extend 1 b6140.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6142 : PLift (Upto 6142) := ⟨extend 1 b6141.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6143 : PLift (Upto 6143) := ⟨extend 1 b6142.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6144 : PLift (Upto 6144) := ⟨extend 1 b6143.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6145 : PLift (Upto 6145) := ⟨extend 1 b6144.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6146 : PLift (Upto 6146) := ⟨extend 1 b6145.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6147 : PLift (Upto 6147) := ⟨extend 1 b6146.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6148 : PLift (Upto 6148) := ⟨extend 1 b6147.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6149 : PLift (Upto 6149) := ⟨extend 1 b6148.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6150 : PLift (Upto 6150) := ⟨extend 1 b6149.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6151 : PLift (Upto 6151) := ⟨extend 1 b6150.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6152 : PLift (Upto 6152) := ⟨extend 1 b6151.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6153 : PLift (Upto 6153) := ⟨extend 1 b6152.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6154 : PLift (Upto 6154) := ⟨extend 1 b6153.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6155 : PLift (Upto 6155) := ⟨extend 1 b6154.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6156 : PLift (Upto 6156) := ⟨extend 1 b6155.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6157 : PLift (Upto 6157) := ⟨extend 1 b6156.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6158 : PLift (Upto 6158) := ⟨extend 1 b6157.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6159 : PLift (Upto 6159) := ⟨extend 1 b6158.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6160 : PLift (Upto 6160) := ⟨extend 1 b6159.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6161 : PLift (Upto 6161) := ⟨extend 1 b6160.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6162 : PLift (Upto 6162) := ⟨extend 1 b6161.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6163 : PLift (Upto 6163) := ⟨extend 1 b6162.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6164 : PLift (Upto 6164) := ⟨extend 1 b6163.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6165 : PLift (Upto 6165) := ⟨extend 1 b6164.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6166 : PLift (Upto 6166) := ⟨extend 1 b6165.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6167 : PLift (Upto 6167) := ⟨extend 1 b6166.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6168 : PLift (Upto 6168) := ⟨extend 1 b6167.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6169 : PLift (Upto 6169) := ⟨extend 1 b6168.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6170 : PLift (Upto 6170) := ⟨extend 1 b6169.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6171 : PLift (Upto 6171) := ⟨extend 1 b6170.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6172 : PLift (Upto 6172) := ⟨extend 1 b6171.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6173 : PLift (Upto 6173) := ⟨extend 1 b6172.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6174 : PLift (Upto 6174) := ⟨extend 1 b6173.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6175 : PLift (Upto 6175) := ⟨extend 1 b6174.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6176 : PLift (Upto 6176) := ⟨extend 1 b6175.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6177 : PLift (Upto 6177) := ⟨extend 1 b6176.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6178 : PLift (Upto 6178) := ⟨extend 1 b6177.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6179 : PLift (Upto 6179) := ⟨extend 1 b6178.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6180 : PLift (Upto 6180) := ⟨extend 1 b6179.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6181 : PLift (Upto 6181) := ⟨extend 1 b6180.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6182 : PLift (Upto 6182) := ⟨extend 1 b6181.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6183 : PLift (Upto 6183) := ⟨extend 1 b6182.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6184 : PLift (Upto 6184) := ⟨extend 1 b6183.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6185 : PLift (Upto 6185) := ⟨extend 1 b6184.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6186 : PLift (Upto 6186) := ⟨extend 1 b6185.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6187 : PLift (Upto 6187) := ⟨extend 1 b6186.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6188 : PLift (Upto 6188) := ⟨extend 1 b6187.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6189 : PLift (Upto 6189) := ⟨extend 1 b6188.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6190 : PLift (Upto 6190) := ⟨extend 1 b6189.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6191 : PLift (Upto 6191) := ⟨extend 1 b6190.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6192 : PLift (Upto 6192) := ⟨extend 1 b6191.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6193 : PLift (Upto 6193) := ⟨extend 1 b6192.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6194 : PLift (Upto 6194) := ⟨extend 1 b6193.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6195 : PLift (Upto 6195) := ⟨extend 1 b6194.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6196 : PLift (Upto 6196) := ⟨extend 1 b6195.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6197 : PLift (Upto 6197) := ⟨extend 1 b6196.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6198 : PLift (Upto 6198) := ⟨extend 1 b6197.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6199 : PLift (Upto 6199) := ⟨extend 1 b6198.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6200 : PLift (Upto 6200) := ⟨extend 1 b6199.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6201 : PLift (Upto 6201) := ⟨extend 1 b6200.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6202 : PLift (Upto 6202) := ⟨extend 1 b6201.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6203 : PLift (Upto 6203) := ⟨extend 1 b6202.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6204 : PLift (Upto 6204) := ⟨extend 1 b6203.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6205 : PLift (Upto 6205) := ⟨extend 1 b6204.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6206 : PLift (Upto 6206) := ⟨extend 1 b6205.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6207 : PLift (Upto 6207) := ⟨extend 1 b6206.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6208 : PLift (Upto 6208) := ⟨extend 1 b6207.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6209 : PLift (Upto 6209) := ⟨extend 1 b6208.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6210 : PLift (Upto 6210) := ⟨extend 1 b6209.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6211 : PLift (Upto 6211) := ⟨extend 1 b6210.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6212 : PLift (Upto 6212) := ⟨extend 1 b6211.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6213 : PLift (Upto 6213) := ⟨extend 1 b6212.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6214 : PLift (Upto 6214) := ⟨extend 1 b6213.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6215 : PLift (Upto 6215) := ⟨extend 1 b6214.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6216 : PLift (Upto 6216) := ⟨extend 1 b6215.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6217 : PLift (Upto 6217) := ⟨extend 1 b6216.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6218 : PLift (Upto 6218) := ⟨extend 1 b6217.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6219 : PLift (Upto 6219) := ⟨extend 1 b6218.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6220 : PLift (Upto 6220) := ⟨extend 1 b6219.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6221 : PLift (Upto 6221) := ⟨extend 1 b6220.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6222 : PLift (Upto 6222) := ⟨extend 1 b6221.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6223 : PLift (Upto 6223) := ⟨extend 1 b6222.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6224 : PLift (Upto 6224) := ⟨extend 1 b6223.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6225 : PLift (Upto 6225) := ⟨extend 1 b6224.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6226 : PLift (Upto 6226) := ⟨extend 1 b6225.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6227 : PLift (Upto 6227) := ⟨extend 1 b6226.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6228 : PLift (Upto 6228) := ⟨extend 1 b6227.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6229 : PLift (Upto 6229) := ⟨extend 1 b6228.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6230 : PLift (Upto 6230) := ⟨extend 1 b6229.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6231 : PLift (Upto 6231) := ⟨extend 1 b6230.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6232 : PLift (Upto 6232) := ⟨extend 1 b6231.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6233 : PLift (Upto 6233) := ⟨extend 1 b6232.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6234 : PLift (Upto 6234) := ⟨extend 1 b6233.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6235 : PLift (Upto 6235) := ⟨extend 1 b6234.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6236 : PLift (Upto 6236) := ⟨extend 1 b6235.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6237 : PLift (Upto 6237) := ⟨extend 1 b6236.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6238 : PLift (Upto 6238) := ⟨extend 1 b6237.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6239 : PLift (Upto 6239) := ⟨extend 1 b6238.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6240 : PLift (Upto 6240) := ⟨extend 1 b6239.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6241 : PLift (Upto 6241) := ⟨extend 1 b6240.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6242 : PLift (Upto 6242) := ⟨extend 1 b6241.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6243 : PLift (Upto 6243) := ⟨extend 1 b6242.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6244 : PLift (Upto 6244) := ⟨extend 1 b6243.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6245 : PLift (Upto 6245) := ⟨extend 1 b6244.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6246 : PLift (Upto 6246) := ⟨extend 1 b6245.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6247 : PLift (Upto 6247) := ⟨extend 1 b6246.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6248 : PLift (Upto 6248) := ⟨extend 1 b6247.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6249 : PLift (Upto 6249) := ⟨extend 1 b6248.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6250 : PLift (Upto 6250) := ⟨extend 1 b6249.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6251 : PLift (Upto 6251) := ⟨extend 1 b6250.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6252 : PLift (Upto 6252) := ⟨extend 1 b6251.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6253 : PLift (Upto 6253) := ⟨extend 1 b6252.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6254 : PLift (Upto 6254) := ⟨extend 1 b6253.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6255 : PLift (Upto 6255) := ⟨extend 1 b6254.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6256 : PLift (Upto 6256) := ⟨extend 1 b6255.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6257 : PLift (Upto 6257) := ⟨extend 1 b6256.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6258 : PLift (Upto 6258) := ⟨extend 1 b6257.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6259 : PLift (Upto 6259) := ⟨extend 1 b6258.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6260 : PLift (Upto 6260) := ⟨extend 1 b6259.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6261 : PLift (Upto 6261) := ⟨extend 1 b6260.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6262 : PLift (Upto 6262) := ⟨extend 1 b6261.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6263 : PLift (Upto 6263) := ⟨extend 1 b6262.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6264 : PLift (Upto 6264) := ⟨extend 1 b6263.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6265 : PLift (Upto 6265) := ⟨extend 1 b6264.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6266 : PLift (Upto 6266) := ⟨extend 1 b6265.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6267 : PLift (Upto 6267) := ⟨extend 1 b6266.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6268 : PLift (Upto 6268) := ⟨extend 1 b6267.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6269 : PLift (Upto 6269) := ⟨extend 1 b6268.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6270 : PLift (Upto 6270) := ⟨extend 1 b6269.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6271 : PLift (Upto 6271) := ⟨extend 1 b6270.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6272 : PLift (Upto 6272) := ⟨extend 1 b6271.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6273 : PLift (Upto 6273) := ⟨extend 1 b6272.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6274 : PLift (Upto 6274) := ⟨extend 1 b6273.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6275 : PLift (Upto 6275) := ⟨extend 1 b6274.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6276 : PLift (Upto 6276) := ⟨extend 1 b6275.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6277 : PLift (Upto 6277) := ⟨extend 1 b6276.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6278 : PLift (Upto 6278) := ⟨extend 1 b6277.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6279 : PLift (Upto 6279) := ⟨extend 1 b6278.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6280 : PLift (Upto 6280) := ⟨extend 1 b6279.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6281 : PLift (Upto 6281) := ⟨extend 1 b6280.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6282 : PLift (Upto 6282) := ⟨extend 1 b6281.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6283 : PLift (Upto 6283) := ⟨extend 1 b6282.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6284 : PLift (Upto 6284) := ⟨extend 1 b6283.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6285 : PLift (Upto 6285) := ⟨extend 1 b6284.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6286 : PLift (Upto 6286) := ⟨extend 1 b6285.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6287 : PLift (Upto 6287) := ⟨extend 1 b6286.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6288 : PLift (Upto 6288) := ⟨extend 1 b6287.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6289 : PLift (Upto 6289) := ⟨extend 1 b6288.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6290 : PLift (Upto 6290) := ⟨extend 1 b6289.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6291 : PLift (Upto 6291) := ⟨extend 1 b6290.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6292 : PLift (Upto 6292) := ⟨extend 1 b6291.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6293 : PLift (Upto 6293) := ⟨extend 1 b6292.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6294 : PLift (Upto 6294) := ⟨extend 1 b6293.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6295 : PLift (Upto 6295) := ⟨extend 1 b6294.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6296 : PLift (Upto 6296) := ⟨extend 1 b6295.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6297 : PLift (Upto 6297) := ⟨extend 1 b6296.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6298 : PLift (Upto 6298) := ⟨extend 1 b6297.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6299 : PLift (Upto 6299) := ⟨extend 1 b6298.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6300 : PLift (Upto 6300) := ⟨extend 1 b6299.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6301 : PLift (Upto 6301) := ⟨extend 1 b6300.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6302 : PLift (Upto 6302) := ⟨extend 1 b6301.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6303 : PLift (Upto 6303) := ⟨extend 1 b6302.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6304 : PLift (Upto 6304) := ⟨extend 1 b6303.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6305 : PLift (Upto 6305) := ⟨extend 1 b6304.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6306 : PLift (Upto 6306) := ⟨extend 1 b6305.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6307 : PLift (Upto 6307) := ⟨extend 1 b6306.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6308 : PLift (Upto 6308) := ⟨extend 1 b6307.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6309 : PLift (Upto 6309) := ⟨extend 1 b6308.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6310 : PLift (Upto 6310) := ⟨extend 1 b6309.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6311 : PLift (Upto 6311) := ⟨extend 1 b6310.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6312 : PLift (Upto 6312) := ⟨extend 1 b6311.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6313 : PLift (Upto 6313) := ⟨extend 1 b6312.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6314 : PLift (Upto 6314) := ⟨extend 1 b6313.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6315 : PLift (Upto 6315) := ⟨extend 1 b6314.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6316 : PLift (Upto 6316) := ⟨extend 1 b6315.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6317 : PLift (Upto 6317) := ⟨extend 1 b6316.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6318 : PLift (Upto 6318) := ⟨extend 1 b6317.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6319 : PLift (Upto 6319) := ⟨extend 1 b6318.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6320 : PLift (Upto 6320) := ⟨extend 1 b6319.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6321 : PLift (Upto 6321) := ⟨extend 1 b6320.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6322 : PLift (Upto 6322) := ⟨extend 1 b6321.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6323 : PLift (Upto 6323) := ⟨extend 1 b6322.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6324 : PLift (Upto 6324) := ⟨extend 1 b6323.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6325 : PLift (Upto 6325) := ⟨extend 1 b6324.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6326 : PLift (Upto 6326) := ⟨extend 1 b6325.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6327 : PLift (Upto 6327) := ⟨extend 1 b6326.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6328 : PLift (Upto 6328) := ⟨extend 1 b6327.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6329 : PLift (Upto 6329) := ⟨extend 1 b6328.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6330 : PLift (Upto 6330) := ⟨extend 1 b6329.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6331 : PLift (Upto 6331) := ⟨extend 1 b6330.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6332 : PLift (Upto 6332) := ⟨extend 1 b6331.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6333 : PLift (Upto 6333) := ⟨extend 1 b6332.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6334 : PLift (Upto 6334) := ⟨extend 1 b6333.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6335 : PLift (Upto 6335) := ⟨extend 1 b6334.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6336 : PLift (Upto 6336) := ⟨extend 1 b6335.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6337 : PLift (Upto 6337) := ⟨extend 1 b6336.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6338 : PLift (Upto 6338) := ⟨extend 1 b6337.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6339 : PLift (Upto 6339) := ⟨extend 1 b6338.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6340 : PLift (Upto 6340) := ⟨extend 1 b6339.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6341 : PLift (Upto 6341) := ⟨extend 1 b6340.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6342 : PLift (Upto 6342) := ⟨extend 1 b6341.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6343 : PLift (Upto 6343) := ⟨extend 1 b6342.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6344 : PLift (Upto 6344) := ⟨extend 1 b6343.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6345 : PLift (Upto 6345) := ⟨extend 1 b6344.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6346 : PLift (Upto 6346) := ⟨extend 1 b6345.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6347 : PLift (Upto 6347) := ⟨extend 1 b6346.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6348 : PLift (Upto 6348) := ⟨extend 1 b6347.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6349 : PLift (Upto 6349) := ⟨extend 1 b6348.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6350 : PLift (Upto 6350) := ⟨extend 1 b6349.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6351 : PLift (Upto 6351) := ⟨extend 1 b6350.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6352 : PLift (Upto 6352) := ⟨extend 1 b6351.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6353 : PLift (Upto 6353) := ⟨extend 1 b6352.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6354 : PLift (Upto 6354) := ⟨extend 1 b6353.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6355 : PLift (Upto 6355) := ⟨extend 1 b6354.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6356 : PLift (Upto 6356) := ⟨extend 1 b6355.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6357 : PLift (Upto 6357) := ⟨extend 1 b6356.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6358 : PLift (Upto 6358) := ⟨extend 1 b6357.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6359 : PLift (Upto 6359) := ⟨extend 1 b6358.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6360 : PLift (Upto 6360) := ⟨extend 1 b6359.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6361 : PLift (Upto 6361) := ⟨extend 1 b6360.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6362 : PLift (Upto 6362) := ⟨extend 1 b6361.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6363 : PLift (Upto 6363) := ⟨extend 1 b6362.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6364 : PLift (Upto 6364) := ⟨extend 1 b6363.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6365 : PLift (Upto 6365) := ⟨extend 1 b6364.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6366 : PLift (Upto 6366) := ⟨extend 1 b6365.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6367 : PLift (Upto 6367) := ⟨extend 1 b6366.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6368 : PLift (Upto 6368) := ⟨extend 1 b6367.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6369 : PLift (Upto 6369) := ⟨extend 1 b6368.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6370 : PLift (Upto 6370) := ⟨extend 1 b6369.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6371 : PLift (Upto 6371) := ⟨extend 1 b6370.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6372 : PLift (Upto 6372) := ⟨extend 1 b6371.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6373 : PLift (Upto 6373) := ⟨extend 1 b6372.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6374 : PLift (Upto 6374) := ⟨extend 1 b6373.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6375 : PLift (Upto 6375) := ⟨extend 1 b6374.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6376 : PLift (Upto 6376) := ⟨extend 1 b6375.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6377 : PLift (Upto 6377) := ⟨extend 1 b6376.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6378 : PLift (Upto 6378) := ⟨extend 1 b6377.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6379 : PLift (Upto 6379) := ⟨extend 1 b6378.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6380 : PLift (Upto 6380) := ⟨extend 1 b6379.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6381 : PLift (Upto 6381) := ⟨extend 1 b6380.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6382 : PLift (Upto 6382) := ⟨extend 1 b6381.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6383 : PLift (Upto 6383) := ⟨extend 1 b6382.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6384 : PLift (Upto 6384) := ⟨extend 1 b6383.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6385 : PLift (Upto 6385) := ⟨extend 1 b6384.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6386 : PLift (Upto 6386) := ⟨extend 1 b6385.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6387 : PLift (Upto 6387) := ⟨extend 1 b6386.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6388 : PLift (Upto 6388) := ⟨extend 1 b6387.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6389 : PLift (Upto 6389) := ⟨extend 1 b6388.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6390 : PLift (Upto 6390) := ⟨extend 1 b6389.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6391 : PLift (Upto 6391) := ⟨extend 1 b6390.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6392 : PLift (Upto 6392) := ⟨extend 1 b6391.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6393 : PLift (Upto 6393) := ⟨extend 1 b6392.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6394 : PLift (Upto 6394) := ⟨extend 1 b6393.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6395 : PLift (Upto 6395) := ⟨extend 1 b6394.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6396 : PLift (Upto 6396) := ⟨extend 1 b6395.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6397 : PLift (Upto 6397) := ⟨extend 1 b6396.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6398 : PLift (Upto 6398) := ⟨extend 1 b6397.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6399 : PLift (Upto 6399) := ⟨extend 1 b6398.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6400 : PLift (Upto 6400) := ⟨extend 1 b6399.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6401 : PLift (Upto 6401) := ⟨extend 1 b6400.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6402 : PLift (Upto 6402) := ⟨extend 1 b6401.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6403 : PLift (Upto 6403) := ⟨extend 1 b6402.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6404 : PLift (Upto 6404) := ⟨extend 1 b6403.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6405 : PLift (Upto 6405) := ⟨extend 1 b6404.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6406 : PLift (Upto 6406) := ⟨extend 1 b6405.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6407 : PLift (Upto 6407) := ⟨extend 1 b6406.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6408 : PLift (Upto 6408) := ⟨extend 1 b6407.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6409 : PLift (Upto 6409) := ⟨extend 1 b6408.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6410 : PLift (Upto 6410) := ⟨extend 1 b6409.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6411 : PLift (Upto 6411) := ⟨extend 1 b6410.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6412 : PLift (Upto 6412) := ⟨extend 1 b6411.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6413 : PLift (Upto 6413) := ⟨extend 1 b6412.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6414 : PLift (Upto 6414) := ⟨extend 1 b6413.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6415 : PLift (Upto 6415) := ⟨extend 1 b6414.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6416 : PLift (Upto 6416) := ⟨extend 1 b6415.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6417 : PLift (Upto 6417) := ⟨extend 1 b6416.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6418 : PLift (Upto 6418) := ⟨extend 1 b6417.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6419 : PLift (Upto 6419) := ⟨extend 1 b6418.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6420 : PLift (Upto 6420) := ⟨extend 1 b6419.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6421 : PLift (Upto 6421) := ⟨extend 1 b6420.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6422 : PLift (Upto 6422) := ⟨extend 1 b6421.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6423 : PLift (Upto 6423) := ⟨extend 1 b6422.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6424 : PLift (Upto 6424) := ⟨extend 1 b6423.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6425 : PLift (Upto 6425) := ⟨extend 1 b6424.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6426 : PLift (Upto 6426) := ⟨extend 1 b6425.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6427 : PLift (Upto 6427) := ⟨extend 1 b6426.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6428 : PLift (Upto 6428) := ⟨extend 1 b6427.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6429 : PLift (Upto 6429) := ⟨extend 1 b6428.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6430 : PLift (Upto 6430) := ⟨extend 1 b6429.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6431 : PLift (Upto 6431) := ⟨extend 1 b6430.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6432 : PLift (Upto 6432) := ⟨extend 1 b6431.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6433 : PLift (Upto 6433) := ⟨extend 1 b6432.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6434 : PLift (Upto 6434) := ⟨extend 1 b6433.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6435 : PLift (Upto 6435) := ⟨extend 1 b6434.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6436 : PLift (Upto 6436) := ⟨extend 1 b6435.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6437 : PLift (Upto 6437) := ⟨extend 1 b6436.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6438 : PLift (Upto 6438) := ⟨extend 1 b6437.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6439 : PLift (Upto 6439) := ⟨extend 1 b6438.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6440 : PLift (Upto 6440) := ⟨extend 1 b6439.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6441 : PLift (Upto 6441) := ⟨extend 1 b6440.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6442 : PLift (Upto 6442) := ⟨extend 1 b6441.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6443 : PLift (Upto 6443) := ⟨extend 1 b6442.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6444 : PLift (Upto 6444) := ⟨extend 1 b6443.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6445 : PLift (Upto 6445) := ⟨extend 1 b6444.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6446 : PLift (Upto 6446) := ⟨extend 1 b6445.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6447 : PLift (Upto 6447) := ⟨extend 1 b6446.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6448 : PLift (Upto 6448) := ⟨extend 1 b6447.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6449 : PLift (Upto 6449) := ⟨extend 1 b6448.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6450 : PLift (Upto 6450) := ⟨extend 1 b6449.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6451 : PLift (Upto 6451) := ⟨extend 1 b6450.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6452 : PLift (Upto 6452) := ⟨extend 1 b6451.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6453 : PLift (Upto 6453) := ⟨extend 1 b6452.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6454 : PLift (Upto 6454) := ⟨extend 1 b6453.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6455 : PLift (Upto 6455) := ⟨extend 1 b6454.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6456 : PLift (Upto 6456) := ⟨extend 1 b6455.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6457 : PLift (Upto 6457) := ⟨extend 1 b6456.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6458 : PLift (Upto 6458) := ⟨extend 1 b6457.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6459 : PLift (Upto 6459) := ⟨extend 1 b6458.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6460 : PLift (Upto 6460) := ⟨extend 1 b6459.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6461 : PLift (Upto 6461) := ⟨extend 1 b6460.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6462 : PLift (Upto 6462) := ⟨extend 1 b6461.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6463 : PLift (Upto 6463) := ⟨extend 1 b6462.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6464 : PLift (Upto 6464) := ⟨extend 1 b6463.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6465 : PLift (Upto 6465) := ⟨extend 1 b6464.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6466 : PLift (Upto 6466) := ⟨extend 1 b6465.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6467 : PLift (Upto 6467) := ⟨extend 1 b6466.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6468 : PLift (Upto 6468) := ⟨extend 1 b6467.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6469 : PLift (Upto 6469) := ⟨extend 1 b6468.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6470 : PLift (Upto 6470) := ⟨extend 1 b6469.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6471 : PLift (Upto 6471) := ⟨extend 1 b6470.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6472 : PLift (Upto 6472) := ⟨extend 1 b6471.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6473 : PLift (Upto 6473) := ⟨extend 1 b6472.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6474 : PLift (Upto 6474) := ⟨extend 1 b6473.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6475 : PLift (Upto 6475) := ⟨extend 1 b6474.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6476 : PLift (Upto 6476) := ⟨extend 1 b6475.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6477 : PLift (Upto 6477) := ⟨extend 1 b6476.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6478 : PLift (Upto 6478) := ⟨extend 1 b6477.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6479 : PLift (Upto 6479) := ⟨extend 1 b6478.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6480 : PLift (Upto 6480) := ⟨extend 1 b6479.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6481 : PLift (Upto 6481) := ⟨extend 1 b6480.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6482 : PLift (Upto 6482) := ⟨extend 1 b6481.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6483 : PLift (Upto 6483) := ⟨extend 1 b6482.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6484 : PLift (Upto 6484) := ⟨extend 1 b6483.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6485 : PLift (Upto 6485) := ⟨extend 1 b6484.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6486 : PLift (Upto 6486) := ⟨extend 1 b6485.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6487 : PLift (Upto 6487) := ⟨extend 1 b6486.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6488 : PLift (Upto 6488) := ⟨extend 1 b6487.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6489 : PLift (Upto 6489) := ⟨extend 1 b6488.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6490 : PLift (Upto 6490) := ⟨extend 1 b6489.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6491 : PLift (Upto 6491) := ⟨extend 1 b6490.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6492 : PLift (Upto 6492) := ⟨extend 1 b6491.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6493 : PLift (Upto 6493) := ⟨extend 1 b6492.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6494 : PLift (Upto 6494) := ⟨extend 1 b6493.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6495 : PLift (Upto 6495) := ⟨extend 1 b6494.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6496 : PLift (Upto 6496) := ⟨extend 1 b6495.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6497 : PLift (Upto 6497) := ⟨extend 1 b6496.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6498 : PLift (Upto 6498) := ⟨extend 1 b6497.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6499 : PLift (Upto 6499) := ⟨extend 1 b6498.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6500 : PLift (Upto 6500) := ⟨extend 1 b6499.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6501 : PLift (Upto 6501) := ⟨extend 1 b6500.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6502 : PLift (Upto 6502) := ⟨extend 1 b6501.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6503 : PLift (Upto 6503) := ⟨extend 1 b6502.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6504 : PLift (Upto 6504) := ⟨extend 1 b6503.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6505 : PLift (Upto 6505) := ⟨extend 1 b6504.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6506 : PLift (Upto 6506) := ⟨extend 1 b6505.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6507 : PLift (Upto 6507) := ⟨extend 1 b6506.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6508 : PLift (Upto 6508) := ⟨extend 1 b6507.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6509 : PLift (Upto 6509) := ⟨extend 1 b6508.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6510 : PLift (Upto 6510) := ⟨extend 1 b6509.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6511 : PLift (Upto 6511) := ⟨extend 1 b6510.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6512 : PLift (Upto 6512) := ⟨extend 1 b6511.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6513 : PLift (Upto 6513) := ⟨extend 1 b6512.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6514 : PLift (Upto 6514) := ⟨extend 1 b6513.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6515 : PLift (Upto 6515) := ⟨extend 1 b6514.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6516 : PLift (Upto 6516) := ⟨extend 1 b6515.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6517 : PLift (Upto 6517) := ⟨extend 1 b6516.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6518 : PLift (Upto 6518) := ⟨extend 1 b6517.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6519 : PLift (Upto 6519) := ⟨extend 1 b6518.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6520 : PLift (Upto 6520) := ⟨extend 1 b6519.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6521 : PLift (Upto 6521) := ⟨extend 1 b6520.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6522 : PLift (Upto 6522) := ⟨extend 1 b6521.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6523 : PLift (Upto 6523) := ⟨extend 1 b6522.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6524 : PLift (Upto 6524) := ⟨extend 1 b6523.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6525 : PLift (Upto 6525) := ⟨extend 1 b6524.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6526 : PLift (Upto 6526) := ⟨extend 1 b6525.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6527 : PLift (Upto 6527) := ⟨extend 1 b6526.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6528 : PLift (Upto 6528) := ⟨extend 1 b6527.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6529 : PLift (Upto 6529) := ⟨extend 1 b6528.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6530 : PLift (Upto 6530) := ⟨extend 1 b6529.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6531 : PLift (Upto 6531) := ⟨extend 1 b6530.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6532 : PLift (Upto 6532) := ⟨extend 1 b6531.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6533 : PLift (Upto 6533) := ⟨extend 1 b6532.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6534 : PLift (Upto 6534) := ⟨extend 1 b6533.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6535 : PLift (Upto 6535) := ⟨extend 1 b6534.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6536 : PLift (Upto 6536) := ⟨extend 1 b6535.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6537 : PLift (Upto 6537) := ⟨extend 1 b6536.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6538 : PLift (Upto 6538) := ⟨extend 1 b6537.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6539 : PLift (Upto 6539) := ⟨extend 1 b6538.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6540 : PLift (Upto 6540) := ⟨extend 1 b6539.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6541 : PLift (Upto 6541) := ⟨extend 1 b6540.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6542 : PLift (Upto 6542) := ⟨extend 1 b6541.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6543 : PLift (Upto 6543) := ⟨extend 1 b6542.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6544 : PLift (Upto 6544) := ⟨extend 1 b6543.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6545 : PLift (Upto 6545) := ⟨extend 1 b6544.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6546 : PLift (Upto 6546) := ⟨extend 1 b6545.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6547 : PLift (Upto 6547) := ⟨extend 1 b6546.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6548 : PLift (Upto 6548) := ⟨extend 1 b6547.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6549 : PLift (Upto 6549) := ⟨extend 1 b6548.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6550 : PLift (Upto 6550) := ⟨extend 1 b6549.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6551 : PLift (Upto 6551) := ⟨extend 1 b6550.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6552 : PLift (Upto 6552) := ⟨extend 1 b6551.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6553 : PLift (Upto 6553) := ⟨extend 1 b6552.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6554 : PLift (Upto 6554) := ⟨extend 1 b6553.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6555 : PLift (Upto 6555) := ⟨extend 1 b6554.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6556 : PLift (Upto 6556) := ⟨extend 1 b6555.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6557 : PLift (Upto 6557) := ⟨extend 1 b6556.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6558 : PLift (Upto 6558) := ⟨extend 1 b6557.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6559 : PLift (Upto 6559) := ⟨extend 1 b6558.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6560 : PLift (Upto 6560) := ⟨extend 1 b6559.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6561 : PLift (Upto 6561) := ⟨extend 1 b6560.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6562 : PLift (Upto 6562) := ⟨extend 1 b6561.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6563 : PLift (Upto 6563) := ⟨extend 1 b6562.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6564 : PLift (Upto 6564) := ⟨extend 1 b6563.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6565 : PLift (Upto 6565) := ⟨extend 1 b6564.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6566 : PLift (Upto 6566) := ⟨extend 1 b6565.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6567 : PLift (Upto 6567) := ⟨extend 1 b6566.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6568 : PLift (Upto 6568) := ⟨extend 1 b6567.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6569 : PLift (Upto 6569) := ⟨extend 1 b6568.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6570 : PLift (Upto 6570) := ⟨extend 1 b6569.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6571 : PLift (Upto 6571) := ⟨extend 1 b6570.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6572 : PLift (Upto 6572) := ⟨extend 1 b6571.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6573 : PLift (Upto 6573) := ⟨extend 1 b6572.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6574 : PLift (Upto 6574) := ⟨extend 1 b6573.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6575 : PLift (Upto 6575) := ⟨extend 1 b6574.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6576 : PLift (Upto 6576) := ⟨extend 1 b6575.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6577 : PLift (Upto 6577) := ⟨extend 1 b6576.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6578 : PLift (Upto 6578) := ⟨extend 1 b6577.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6579 : PLift (Upto 6579) := ⟨extend 1 b6578.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6580 : PLift (Upto 6580) := ⟨extend 1 b6579.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6581 : PLift (Upto 6581) := ⟨extend 1 b6580.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6582 : PLift (Upto 6582) := ⟨extend 1 b6581.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6583 : PLift (Upto 6583) := ⟨extend 1 b6582.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6584 : PLift (Upto 6584) := ⟨extend 1 b6583.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6585 : PLift (Upto 6585) := ⟨extend 1 b6584.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6586 : PLift (Upto 6586) := ⟨extend 1 b6585.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6587 : PLift (Upto 6587) := ⟨extend 1 b6586.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6588 : PLift (Upto 6588) := ⟨extend 1 b6587.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6589 : PLift (Upto 6589) := ⟨extend 1 b6588.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6590 : PLift (Upto 6590) := ⟨extend 1 b6589.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6591 : PLift (Upto 6591) := ⟨extend 1 b6590.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6592 : PLift (Upto 6592) := ⟨extend 1 b6591.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6593 : PLift (Upto 6593) := ⟨extend 1 b6592.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6594 : PLift (Upto 6594) := ⟨extend 1 b6593.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6595 : PLift (Upto 6595) := ⟨extend 1 b6594.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6596 : PLift (Upto 6596) := ⟨extend 1 b6595.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6597 : PLift (Upto 6597) := ⟨extend 1 b6596.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6598 : PLift (Upto 6598) := ⟨extend 1 b6597.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6599 : PLift (Upto 6599) := ⟨extend 1 b6598.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6600 : PLift (Upto 6600) := ⟨extend 1 b6599.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6601 : PLift (Upto 6601) := ⟨extend 1 b6600.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6602 : PLift (Upto 6602) := ⟨extend 1 b6601.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6603 : PLift (Upto 6603) := ⟨extend 1 b6602.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6604 : PLift (Upto 6604) := ⟨extend 1 b6603.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6605 : PLift (Upto 6605) := ⟨extend 1 b6604.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6606 : PLift (Upto 6606) := ⟨extend 1 b6605.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6607 : PLift (Upto 6607) := ⟨extend 1 b6606.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6608 : PLift (Upto 6608) := ⟨extend 1 b6607.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6609 : PLift (Upto 6609) := ⟨extend 1 b6608.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6610 : PLift (Upto 6610) := ⟨extend 1 b6609.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6611 : PLift (Upto 6611) := ⟨extend 1 b6610.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6612 : PLift (Upto 6612) := ⟨extend 1 b6611.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6613 : PLift (Upto 6613) := ⟨extend 1 b6612.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6614 : PLift (Upto 6614) := ⟨extend 1 b6613.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6615 : PLift (Upto 6615) := ⟨extend 1 b6614.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6616 : PLift (Upto 6616) := ⟨extend 1 b6615.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6617 : PLift (Upto 6617) := ⟨extend 1 b6616.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6618 : PLift (Upto 6618) := ⟨extend 1 b6617.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6619 : PLift (Upto 6619) := ⟨extend 1 b6618.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6620 : PLift (Upto 6620) := ⟨extend 1 b6619.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6621 : PLift (Upto 6621) := ⟨extend 1 b6620.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6622 : PLift (Upto 6622) := ⟨extend 1 b6621.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6623 : PLift (Upto 6623) := ⟨extend 1 b6622.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6624 : PLift (Upto 6624) := ⟨extend 1 b6623.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6625 : PLift (Upto 6625) := ⟨extend 1 b6624.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6626 : PLift (Upto 6626) := ⟨extend 1 b6625.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6627 : PLift (Upto 6627) := ⟨extend 1 b6626.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6628 : PLift (Upto 6628) := ⟨extend 1 b6627.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6629 : PLift (Upto 6629) := ⟨extend 1 b6628.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6630 : PLift (Upto 6630) := ⟨extend 1 b6629.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6631 : PLift (Upto 6631) := ⟨extend 1 b6630.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6632 : PLift (Upto 6632) := ⟨extend 1 b6631.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6633 : PLift (Upto 6633) := ⟨extend 1 b6632.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6634 : PLift (Upto 6634) := ⟨extend 1 b6633.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6635 : PLift (Upto 6635) := ⟨extend 1 b6634.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6636 : PLift (Upto 6636) := ⟨extend 1 b6635.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6637 : PLift (Upto 6637) := ⟨extend 1 b6636.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6638 : PLift (Upto 6638) := ⟨extend 1 b6637.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6639 : PLift (Upto 6639) := ⟨extend 1 b6638.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6640 : PLift (Upto 6640) := ⟨extend 1 b6639.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6641 : PLift (Upto 6641) := ⟨extend 1 b6640.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6642 : PLift (Upto 6642) := ⟨extend 1 b6641.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6643 : PLift (Upto 6643) := ⟨extend 1 b6642.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6644 : PLift (Upto 6644) := ⟨extend 1 b6643.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6645 : PLift (Upto 6645) := ⟨extend 1 b6644.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6646 : PLift (Upto 6646) := ⟨extend 1 b6645.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6647 : PLift (Upto 6647) := ⟨extend 1 b6646.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6648 : PLift (Upto 6648) := ⟨extend 1 b6647.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6649 : PLift (Upto 6649) := ⟨extend 1 b6648.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6650 : PLift (Upto 6650) := ⟨extend 1 b6649.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6651 : PLift (Upto 6651) := ⟨extend 1 b6650.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6652 : PLift (Upto 6652) := ⟨extend 1 b6651.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6653 : PLift (Upto 6653) := ⟨extend 1 b6652.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6654 : PLift (Upto 6654) := ⟨extend 1 b6653.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6655 : PLift (Upto 6655) := ⟨extend 1 b6654.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6656 : PLift (Upto 6656) := ⟨extend 1 b6655.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6657 : PLift (Upto 6657) := ⟨extend 1 b6656.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6658 : PLift (Upto 6658) := ⟨extend 1 b6657.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6659 : PLift (Upto 6659) := ⟨extend 1 b6658.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6660 : PLift (Upto 6660) := ⟨extend 1 b6659.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6661 : PLift (Upto 6661) := ⟨extend 1 b6660.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6662 : PLift (Upto 6662) := ⟨extend 1 b6661.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6663 : PLift (Upto 6663) := ⟨extend 1 b6662.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6664 : PLift (Upto 6664) := ⟨extend 1 b6663.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6665 : PLift (Upto 6665) := ⟨extend 1 b6664.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6666 : PLift (Upto 6666) := ⟨extend 1 b6665.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6667 : PLift (Upto 6667) := ⟨extend 1 b6666.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6668 : PLift (Upto 6668) := ⟨extend 1 b6667.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6669 : PLift (Upto 6669) := ⟨extend 1 b6668.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6670 : PLift (Upto 6670) := ⟨extend 1 b6669.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6671 : PLift (Upto 6671) := ⟨extend 1 b6670.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6672 : PLift (Upto 6672) := ⟨extend 1 b6671.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6673 : PLift (Upto 6673) := ⟨extend 1 b6672.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6674 : PLift (Upto 6674) := ⟨extend 1 b6673.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6675 : PLift (Upto 6675) := ⟨extend 1 b6674.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6676 : PLift (Upto 6676) := ⟨extend 1 b6675.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6677 : PLift (Upto 6677) := ⟨extend 1 b6676.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6678 : PLift (Upto 6678) := ⟨extend 1 b6677.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6679 : PLift (Upto 6679) := ⟨extend 1 b6678.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6680 : PLift (Upto 6680) := ⟨extend 1 b6679.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6681 : PLift (Upto 6681) := ⟨extend 1 b6680.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6682 : PLift (Upto 6682) := ⟨extend 1 b6681.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6683 : PLift (Upto 6683) := ⟨extend 1 b6682.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6684 : PLift (Upto 6684) := ⟨extend 1 b6683.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6685 : PLift (Upto 6685) := ⟨extend 1 b6684.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6686 : PLift (Upto 6686) := ⟨extend 1 b6685.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6687 : PLift (Upto 6687) := ⟨extend 1 b6686.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6688 : PLift (Upto 6688) := ⟨extend 1 b6687.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6689 : PLift (Upto 6689) := ⟨extend 1 b6688.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6690 : PLift (Upto 6690) := ⟨extend 1 b6689.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6691 : PLift (Upto 6691) := ⟨extend 1 b6690.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6692 : PLift (Upto 6692) := ⟨extend 1 b6691.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6693 : PLift (Upto 6693) := ⟨extend 1 b6692.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6694 : PLift (Upto 6694) := ⟨extend 1 b6693.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6695 : PLift (Upto 6695) := ⟨extend 1 b6694.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6696 : PLift (Upto 6696) := ⟨extend 1 b6695.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6697 : PLift (Upto 6697) := ⟨extend 1 b6696.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6698 : PLift (Upto 6698) := ⟨extend 1 b6697.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6699 : PLift (Upto 6699) := ⟨extend 1 b6698.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6700 : PLift (Upto 6700) := ⟨extend 1 b6699.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6701 : PLift (Upto 6701) := ⟨extend 1 b6700.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6702 : PLift (Upto 6702) := ⟨extend 1 b6701.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6703 : PLift (Upto 6703) := ⟨extend 1 b6702.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6704 : PLift (Upto 6704) := ⟨extend 1 b6703.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6705 : PLift (Upto 6705) := ⟨extend 1 b6704.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6706 : PLift (Upto 6706) := ⟨extend 1 b6705.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6707 : PLift (Upto 6707) := ⟨extend 1 b6706.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6708 : PLift (Upto 6708) := ⟨extend 1 b6707.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6709 : PLift (Upto 6709) := ⟨extend 1 b6708.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6710 : PLift (Upto 6710) := ⟨extend 1 b6709.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6711 : PLift (Upto 6711) := ⟨extend 1 b6710.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6712 : PLift (Upto 6712) := ⟨extend 1 b6711.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6713 : PLift (Upto 6713) := ⟨extend 1 b6712.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6714 : PLift (Upto 6714) := ⟨extend 1 b6713.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6715 : PLift (Upto 6715) := ⟨extend 1 b6714.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6716 : PLift (Upto 6716) := ⟨extend 1 b6715.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6717 : PLift (Upto 6717) := ⟨extend 1 b6716.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6718 : PLift (Upto 6718) := ⟨extend 1 b6717.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6719 : PLift (Upto 6719) := ⟨extend 1 b6718.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6720 : PLift (Upto 6720) := ⟨extend 1 b6719.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6721 : PLift (Upto 6721) := ⟨extend 1 b6720.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6722 : PLift (Upto 6722) := ⟨extend 1 b6721.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6723 : PLift (Upto 6723) := ⟨extend 1 b6722.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6724 : PLift (Upto 6724) := ⟨extend 1 b6723.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6725 : PLift (Upto 6725) := ⟨extend 1 b6724.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6726 : PLift (Upto 6726) := ⟨extend 1 b6725.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6727 : PLift (Upto 6727) := ⟨extend 1 b6726.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6728 : PLift (Upto 6728) := ⟨extend 1 b6727.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6729 : PLift (Upto 6729) := ⟨extend 1 b6728.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6730 : PLift (Upto 6730) := ⟨extend 1 b6729.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6731 : PLift (Upto 6731) := ⟨extend 1 b6730.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6732 : PLift (Upto 6732) := ⟨extend 1 b6731.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6733 : PLift (Upto 6733) := ⟨extend 1 b6732.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6734 : PLift (Upto 6734) := ⟨extend 1 b6733.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6735 : PLift (Upto 6735) := ⟨extend 1 b6734.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6736 : PLift (Upto 6736) := ⟨extend 1 b6735.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6737 : PLift (Upto 6737) := ⟨extend 1 b6736.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6738 : PLift (Upto 6738) := ⟨extend 1 b6737.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6739 : PLift (Upto 6739) := ⟨extend 1 b6738.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6740 : PLift (Upto 6740) := ⟨extend 1 b6739.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6741 : PLift (Upto 6741) := ⟨extend 1 b6740.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6742 : PLift (Upto 6742) := ⟨extend 1 b6741.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6743 : PLift (Upto 6743) := ⟨extend 1 b6742.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6744 : PLift (Upto 6744) := ⟨extend 1 b6743.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6745 : PLift (Upto 6745) := ⟨extend 1 b6744.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6746 : PLift (Upto 6746) := ⟨extend 1 b6745.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6747 : PLift (Upto 6747) := ⟨extend 1 b6746.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6748 : PLift (Upto 6748) := ⟨extend 1 b6747.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6749 : PLift (Upto 6749) := ⟨extend 1 b6748.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6750 : PLift (Upto 6750) := ⟨extend 1 b6749.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6751 : PLift (Upto 6751) := ⟨extend 1 b6750.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6752 : PLift (Upto 6752) := ⟨extend 1 b6751.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6753 : PLift (Upto 6753) := ⟨extend 1 b6752.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6754 : PLift (Upto 6754) := ⟨extend 1 b6753.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6755 : PLift (Upto 6755) := ⟨extend 1 b6754.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6756 : PLift (Upto 6756) := ⟨extend 1 b6755.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6757 : PLift (Upto 6757) := ⟨extend 1 b6756.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6758 : PLift (Upto 6758) := ⟨extend 1 b6757.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6759 : PLift (Upto 6759) := ⟨extend 1 b6758.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6760 : PLift (Upto 6760) := ⟨extend 1 b6759.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6761 : PLift (Upto 6761) := ⟨extend 1 b6760.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6762 : PLift (Upto 6762) := ⟨extend 1 b6761.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6763 : PLift (Upto 6763) := ⟨extend 1 b6762.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6764 : PLift (Upto 6764) := ⟨extend 1 b6763.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6765 : PLift (Upto 6765) := ⟨extend 1 b6764.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6766 : PLift (Upto 6766) := ⟨extend 1 b6765.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6767 : PLift (Upto 6767) := ⟨extend 1 b6766.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6768 : PLift (Upto 6768) := ⟨extend 1 b6767.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6769 : PLift (Upto 6769) := ⟨extend 1 b6768.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6770 : PLift (Upto 6770) := ⟨extend 1 b6769.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6771 : PLift (Upto 6771) := ⟨extend 1 b6770.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6772 : PLift (Upto 6772) := ⟨extend 1 b6771.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6773 : PLift (Upto 6773) := ⟨extend 1 b6772.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6774 : PLift (Upto 6774) := ⟨extend 1 b6773.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6775 : PLift (Upto 6775) := ⟨extend 1 b6774.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6776 : PLift (Upto 6776) := ⟨extend 1 b6775.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6777 : PLift (Upto 6777) := ⟨extend 1 b6776.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6778 : PLift (Upto 6778) := ⟨extend 1 b6777.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6779 : PLift (Upto 6779) := ⟨extend 1 b6778.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6780 : PLift (Upto 6780) := ⟨extend 1 b6779.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6781 : PLift (Upto 6781) := ⟨extend 1 b6780.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6782 : PLift (Upto 6782) := ⟨extend 1 b6781.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6783 : PLift (Upto 6783) := ⟨extend 1 b6782.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6784 : PLift (Upto 6784) := ⟨extend 1 b6783.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6785 : PLift (Upto 6785) := ⟨extend 1 b6784.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6786 : PLift (Upto 6786) := ⟨extend 1 b6785.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6787 : PLift (Upto 6787) := ⟨extend 1 b6786.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6788 : PLift (Upto 6788) := ⟨extend 1 b6787.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6789 : PLift (Upto 6789) := ⟨extend 1 b6788.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6790 : PLift (Upto 6790) := ⟨extend 1 b6789.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6791 : PLift (Upto 6791) := ⟨extend 1 b6790.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6792 : PLift (Upto 6792) := ⟨extend 1 b6791.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6793 : PLift (Upto 6793) := ⟨extend 1 b6792.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6794 : PLift (Upto 6794) := ⟨extend 1 b6793.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6795 : PLift (Upto 6795) := ⟨extend 1 b6794.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6796 : PLift (Upto 6796) := ⟨extend 1 b6795.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6797 : PLift (Upto 6797) := ⟨extend 1 b6796.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6798 : PLift (Upto 6798) := ⟨extend 1 b6797.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6799 : PLift (Upto 6799) := ⟨extend 1 b6798.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6800 : PLift (Upto 6800) := ⟨extend 1 b6799.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6801 : PLift (Upto 6801) := ⟨extend 1 b6800.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6802 : PLift (Upto 6802) := ⟨extend 1 b6801.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6803 : PLift (Upto 6803) := ⟨extend 1 b6802.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6804 : PLift (Upto 6804) := ⟨extend 1 b6803.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6805 : PLift (Upto 6805) := ⟨extend 1 b6804.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6806 : PLift (Upto 6806) := ⟨extend 1 b6805.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6807 : PLift (Upto 6807) := ⟨extend 1 b6806.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6808 : PLift (Upto 6808) := ⟨extend 1 b6807.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6809 : PLift (Upto 6809) := ⟨extend 1 b6808.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6810 : PLift (Upto 6810) := ⟨extend 1 b6809.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6811 : PLift (Upto 6811) := ⟨extend 1 b6810.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6812 : PLift (Upto 6812) := ⟨extend 1 b6811.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6813 : PLift (Upto 6813) := ⟨extend 1 b6812.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6814 : PLift (Upto 6814) := ⟨extend 1 b6813.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6815 : PLift (Upto 6815) := ⟨extend 1 b6814.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6816 : PLift (Upto 6816) := ⟨extend 1 b6815.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6817 : PLift (Upto 6817) := ⟨extend 1 b6816.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6818 : PLift (Upto 6818) := ⟨extend 1 b6817.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6819 : PLift (Upto 6819) := ⟨extend 1 b6818.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6820 : PLift (Upto 6820) := ⟨extend 1 b6819.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6821 : PLift (Upto 6821) := ⟨extend 1 b6820.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6822 : PLift (Upto 6822) := ⟨extend 1 b6821.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6823 : PLift (Upto 6823) := ⟨extend 1 b6822.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6824 : PLift (Upto 6824) := ⟨extend 1 b6823.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6825 : PLift (Upto 6825) := ⟨extend 1 b6824.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6826 : PLift (Upto 6826) := ⟨extend 1 b6825.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6827 : PLift (Upto 6827) := ⟨extend 1 b6826.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6828 : PLift (Upto 6828) := ⟨extend 1 b6827.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6829 : PLift (Upto 6829) := ⟨extend 1 b6828.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6830 : PLift (Upto 6830) := ⟨extend 1 b6829.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6831 : PLift (Upto 6831) := ⟨extend 1 b6830.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6832 : PLift (Upto 6832) := ⟨extend 1 b6831.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6833 : PLift (Upto 6833) := ⟨extend 1 b6832.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6834 : PLift (Upto 6834) := ⟨extend 1 b6833.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6835 : PLift (Upto 6835) := ⟨extend 1 b6834.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6836 : PLift (Upto 6836) := ⟨extend 1 b6835.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6837 : PLift (Upto 6837) := ⟨extend 1 b6836.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6838 : PLift (Upto 6838) := ⟨extend 1 b6837.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6839 : PLift (Upto 6839) := ⟨extend 1 b6838.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6840 : PLift (Upto 6840) := ⟨extend 1 b6839.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6841 : PLift (Upto 6841) := ⟨extend 1 b6840.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6842 : PLift (Upto 6842) := ⟨extend 1 b6841.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6843 : PLift (Upto 6843) := ⟨extend 1 b6842.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6844 : PLift (Upto 6844) := ⟨extend 1 b6843.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6845 : PLift (Upto 6845) := ⟨extend 1 b6844.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6846 : PLift (Upto 6846) := ⟨extend 1 b6845.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6847 : PLift (Upto 6847) := ⟨extend 1 b6846.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6848 : PLift (Upto 6848) := ⟨extend 1 b6847.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6849 : PLift (Upto 6849) := ⟨extend 1 b6848.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6850 : PLift (Upto 6850) := ⟨extend 1 b6849.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6851 : PLift (Upto 6851) := ⟨extend 1 b6850.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6852 : PLift (Upto 6852) := ⟨extend 1 b6851.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6853 : PLift (Upto 6853) := ⟨extend 1 b6852.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6854 : PLift (Upto 6854) := ⟨extend 1 b6853.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6855 : PLift (Upto 6855) := ⟨extend 1 b6854.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6856 : PLift (Upto 6856) := ⟨extend 1 b6855.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6857 : PLift (Upto 6857) := ⟨extend 1 b6856.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6858 : PLift (Upto 6858) := ⟨extend 1 b6857.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6859 : PLift (Upto 6859) := ⟨extend 1 b6858.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6860 : PLift (Upto 6860) := ⟨extend 1 b6859.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6861 : PLift (Upto 6861) := ⟨extend 1 b6860.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6862 : PLift (Upto 6862) := ⟨extend 1 b6861.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6863 : PLift (Upto 6863) := ⟨extend 1 b6862.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6864 : PLift (Upto 6864) := ⟨extend 1 b6863.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6865 : PLift (Upto 6865) := ⟨extend 1 b6864.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6866 : PLift (Upto 6866) := ⟨extend 1 b6865.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6867 : PLift (Upto 6867) := ⟨extend 1 b6866.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6868 : PLift (Upto 6868) := ⟨extend 1 b6867.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6869 : PLift (Upto 6869) := ⟨extend 1 b6868.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6870 : PLift (Upto 6870) := ⟨extend 1 b6869.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6871 : PLift (Upto 6871) := ⟨extend 1 b6870.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6872 : PLift (Upto 6872) := ⟨extend 1 b6871.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6873 : PLift (Upto 6873) := ⟨extend 1 b6872.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6874 : PLift (Upto 6874) := ⟨extend 1 b6873.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6875 : PLift (Upto 6875) := ⟨extend 1 b6874.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6876 : PLift (Upto 6876) := ⟨extend 1 b6875.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6877 : PLift (Upto 6877) := ⟨extend 1 b6876.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6878 : PLift (Upto 6878) := ⟨extend 1 b6877.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6879 : PLift (Upto 6879) := ⟨extend 1 b6878.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6880 : PLift (Upto 6880) := ⟨extend 1 b6879.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6881 : PLift (Upto 6881) := ⟨extend 1 b6880.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6882 : PLift (Upto 6882) := ⟨extend 1 b6881.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6883 : PLift (Upto 6883) := ⟨extend 1 b6882.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6884 : PLift (Upto 6884) := ⟨extend 1 b6883.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6885 : PLift (Upto 6885) := ⟨extend 1 b6884.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6886 : PLift (Upto 6886) := ⟨extend 1 b6885.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6887 : PLift (Upto 6887) := ⟨extend 1 b6886.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6888 : PLift (Upto 6888) := ⟨extend 1 b6887.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6889 : PLift (Upto 6889) := ⟨extend 1 b6888.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6890 : PLift (Upto 6890) := ⟨extend 1 b6889.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6891 : PLift (Upto 6891) := ⟨extend 1 b6890.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6892 : PLift (Upto 6892) := ⟨extend 1 b6891.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6893 : PLift (Upto 6893) := ⟨extend 1 b6892.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6894 : PLift (Upto 6894) := ⟨extend 1 b6893.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6895 : PLift (Upto 6895) := ⟨extend 1 b6894.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6896 : PLift (Upto 6896) := ⟨extend 1 b6895.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6897 : PLift (Upto 6897) := ⟨extend 1 b6896.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6898 : PLift (Upto 6898) := ⟨extend 1 b6897.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6899 : PLift (Upto 6899) := ⟨extend 1 b6898.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6900 : PLift (Upto 6900) := ⟨extend 1 b6899.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6901 : PLift (Upto 6901) := ⟨extend 1 b6900.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6902 : PLift (Upto 6902) := ⟨extend 1 b6901.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6903 : PLift (Upto 6903) := ⟨extend 1 b6902.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6904 : PLift (Upto 6904) := ⟨extend 1 b6903.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6905 : PLift (Upto 6905) := ⟨extend 1 b6904.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6906 : PLift (Upto 6906) := ⟨extend 1 b6905.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6907 : PLift (Upto 6907) := ⟨extend 1 b6906.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6908 : PLift (Upto 6908) := ⟨extend 1 b6907.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6909 : PLift (Upto 6909) := ⟨extend 1 b6908.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6910 : PLift (Upto 6910) := ⟨extend 1 b6909.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6911 : PLift (Upto 6911) := ⟨extend 1 b6910.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6912 : PLift (Upto 6912) := ⟨extend 1 b6911.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6913 : PLift (Upto 6913) := ⟨extend 1 b6912.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6914 : PLift (Upto 6914) := ⟨extend 1 b6913.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6915 : PLift (Upto 6915) := ⟨extend 1 b6914.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6916 : PLift (Upto 6916) := ⟨extend 1 b6915.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6917 : PLift (Upto 6917) := ⟨extend 1 b6916.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6918 : PLift (Upto 6918) := ⟨extend 1 b6917.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6919 : PLift (Upto 6919) := ⟨extend 1 b6918.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6920 : PLift (Upto 6920) := ⟨extend 1 b6919.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6921 : PLift (Upto 6921) := ⟨extend 1 b6920.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6922 : PLift (Upto 6922) := ⟨extend 1 b6921.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6923 : PLift (Upto 6923) := ⟨extend 1 b6922.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6924 : PLift (Upto 6924) := ⟨extend 1 b6923.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6925 : PLift (Upto 6925) := ⟨extend 1 b6924.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6926 : PLift (Upto 6926) := ⟨extend 1 b6925.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6927 : PLift (Upto 6927) := ⟨extend 1 b6926.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6928 : PLift (Upto 6928) := ⟨extend 1 b6927.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6929 : PLift (Upto 6929) := ⟨extend 1 b6928.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6930 : PLift (Upto 6930) := ⟨extend 1 b6929.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6931 : PLift (Upto 6931) := ⟨extend 1 b6930.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6932 : PLift (Upto 6932) := ⟨extend 1 b6931.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6933 : PLift (Upto 6933) := ⟨extend 1 b6932.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6934 : PLift (Upto 6934) := ⟨extend 1 b6933.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6935 : PLift (Upto 6935) := ⟨extend 1 b6934.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6936 : PLift (Upto 6936) := ⟨extend 1 b6935.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6937 : PLift (Upto 6937) := ⟨extend 1 b6936.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6938 : PLift (Upto 6938) := ⟨extend 1 b6937.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6939 : PLift (Upto 6939) := ⟨extend 1 b6938.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6940 : PLift (Upto 6940) := ⟨extend 1 b6939.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6941 : PLift (Upto 6941) := ⟨extend 1 b6940.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6942 : PLift (Upto 6942) := ⟨extend 1 b6941.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6943 : PLift (Upto 6943) := ⟨extend 1 b6942.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6944 : PLift (Upto 6944) := ⟨extend 1 b6943.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6945 : PLift (Upto 6945) := ⟨extend 1 b6944.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6946 : PLift (Upto 6946) := ⟨extend 1 b6945.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6947 : PLift (Upto 6947) := ⟨extend 1 b6946.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6948 : PLift (Upto 6948) := ⟨extend 1 b6947.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6949 : PLift (Upto 6949) := ⟨extend 1 b6948.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6950 : PLift (Upto 6950) := ⟨extend 1 b6949.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6951 : PLift (Upto 6951) := ⟨extend 1 b6950.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6952 : PLift (Upto 6952) := ⟨extend 1 b6951.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6953 : PLift (Upto 6953) := ⟨extend 1 b6952.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6954 : PLift (Upto 6954) := ⟨extend 1 b6953.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6955 : PLift (Upto 6955) := ⟨extend 1 b6954.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6956 : PLift (Upto 6956) := ⟨extend 1 b6955.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6957 : PLift (Upto 6957) := ⟨extend 1 b6956.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6958 : PLift (Upto 6958) := ⟨extend 1 b6957.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6959 : PLift (Upto 6959) := ⟨extend 1 b6958.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6960 : PLift (Upto 6960) := ⟨extend 1 b6959.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6961 : PLift (Upto 6961) := ⟨extend 1 b6960.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6962 : PLift (Upto 6962) := ⟨extend 1 b6961.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6963 : PLift (Upto 6963) := ⟨extend 1 b6962.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6964 : PLift (Upto 6964) := ⟨extend 1 b6963.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6965 : PLift (Upto 6965) := ⟨extend 1 b6964.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6966 : PLift (Upto 6966) := ⟨extend 1 b6965.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6967 : PLift (Upto 6967) := ⟨extend 1 b6966.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6968 : PLift (Upto 6968) := ⟨extend 1 b6967.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6969 : PLift (Upto 6969) := ⟨extend 1 b6968.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6970 : PLift (Upto 6970) := ⟨extend 1 b6969.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6971 : PLift (Upto 6971) := ⟨extend 1 b6970.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6972 : PLift (Upto 6972) := ⟨extend 1 b6971.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6973 : PLift (Upto 6973) := ⟨extend 1 b6972.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6974 : PLift (Upto 6974) := ⟨extend 1 b6973.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6975 : PLift (Upto 6975) := ⟨extend 1 b6974.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6976 : PLift (Upto 6976) := ⟨extend 1 b6975.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6977 : PLift (Upto 6977) := ⟨extend 1 b6976.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6978 : PLift (Upto 6978) := ⟨extend 1 b6977.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6979 : PLift (Upto 6979) := ⟨extend 1 b6978.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6980 : PLift (Upto 6980) := ⟨extend 1 b6979.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6981 : PLift (Upto 6981) := ⟨extend 1 b6980.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6982 : PLift (Upto 6982) := ⟨extend 1 b6981.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6983 : PLift (Upto 6983) := ⟨extend 1 b6982.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6984 : PLift (Upto 6984) := ⟨extend 1 b6983.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6985 : PLift (Upto 6985) := ⟨extend 1 b6984.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6986 : PLift (Upto 6986) := ⟨extend 1 b6985.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6987 : PLift (Upto 6987) := ⟨extend 1 b6986.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6988 : PLift (Upto 6988) := ⟨extend 1 b6987.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6989 : PLift (Upto 6989) := ⟨extend 1 b6988.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6990 : PLift (Upto 6990) := ⟨extend 1 b6989.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6991 : PLift (Upto 6991) := ⟨extend 1 b6990.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6992 : PLift (Upto 6992) := ⟨extend 1 b6991.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6993 : PLift (Upto 6993) := ⟨extend 1 b6992.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6994 : PLift (Upto 6994) := ⟨extend 1 b6993.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6995 : PLift (Upto 6995) := ⟨extend 1 b6994.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6996 : PLift (Upto 6996) := ⟨extend 1 b6995.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6997 : PLift (Upto 6997) := ⟨extend 1 b6996.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6998 : PLift (Upto 6998) := ⟨extend 1 b6997.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b6999 : PLift (Upto 6999) := ⟨extend 1 b6998.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7000 : PLift (Upto 7000) := ⟨extend 1 b6999.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7001 : PLift (Upto 7001) := ⟨extend 1 b7000.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7002 : PLift (Upto 7002) := ⟨extend 1 b7001.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7003 : PLift (Upto 7003) := ⟨extend 1 b7002.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7004 : PLift (Upto 7004) := ⟨extend 1 b7003.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7005 : PLift (Upto 7005) := ⟨extend 1 b7004.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7006 : PLift (Upto 7006) := ⟨extend 1 b7005.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7007 : PLift (Upto 7007) := ⟨extend 1 b7006.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7008 : PLift (Upto 7008) := ⟨extend 1 b7007.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7009 : PLift (Upto 7009) := ⟨extend 1 b7008.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7010 : PLift (Upto 7010) := ⟨extend 1 b7009.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7011 : PLift (Upto 7011) := ⟨extend 1 b7010.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7012 : PLift (Upto 7012) := ⟨extend 1 b7011.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7013 : PLift (Upto 7013) := ⟨extend 1 b7012.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7014 : PLift (Upto 7014) := ⟨extend 1 b7013.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7015 : PLift (Upto 7015) := ⟨extend 1 b7014.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7016 : PLift (Upto 7016) := ⟨extend 1 b7015.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7017 : PLift (Upto 7017) := ⟨extend 1 b7016.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7018 : PLift (Upto 7018) := ⟨extend 1 b7017.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7019 : PLift (Upto 7019) := ⟨extend 1 b7018.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7020 : PLift (Upto 7020) := ⟨extend 1 b7019.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7021 : PLift (Upto 7021) := ⟨extend 1 b7020.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7022 : PLift (Upto 7022) := ⟨extend 1 b7021.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7023 : PLift (Upto 7023) := ⟨extend 1 b7022.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7024 : PLift (Upto 7024) := ⟨extend 1 b7023.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7025 : PLift (Upto 7025) := ⟨extend 1 b7024.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7026 : PLift (Upto 7026) := ⟨extend 1 b7025.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7027 : PLift (Upto 7027) := ⟨extend 1 b7026.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7028 : PLift (Upto 7028) := ⟨extend 1 b7027.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7029 : PLift (Upto 7029) := ⟨extend 1 b7028.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7030 : PLift (Upto 7030) := ⟨extend 1 b7029.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7031 : PLift (Upto 7031) := ⟨extend 1 b7030.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7032 : PLift (Upto 7032) := ⟨extend 1 b7031.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7033 : PLift (Upto 7033) := ⟨extend 1 b7032.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7034 : PLift (Upto 7034) := ⟨extend 1 b7033.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7035 : PLift (Upto 7035) := ⟨extend 1 b7034.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7036 : PLift (Upto 7036) := ⟨extend 1 b7035.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7037 : PLift (Upto 7037) := ⟨extend 1 b7036.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7038 : PLift (Upto 7038) := ⟨extend 1 b7037.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7039 : PLift (Upto 7039) := ⟨extend 1 b7038.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7040 : PLift (Upto 7040) := ⟨extend 1 b7039.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7041 : PLift (Upto 7041) := ⟨extend 1 b7040.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7042 : PLift (Upto 7042) := ⟨extend 1 b7041.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7043 : PLift (Upto 7043) := ⟨extend 1 b7042.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7044 : PLift (Upto 7044) := ⟨extend 1 b7043.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7045 : PLift (Upto 7045) := ⟨extend 1 b7044.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7046 : PLift (Upto 7046) := ⟨extend 1 b7045.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7047 : PLift (Upto 7047) := ⟨extend 1 b7046.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7048 : PLift (Upto 7048) := ⟨extend 1 b7047.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7049 : PLift (Upto 7049) := ⟨extend 1 b7048.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7050 : PLift (Upto 7050) := ⟨extend 1 b7049.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7051 : PLift (Upto 7051) := ⟨extend 1 b7050.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7052 : PLift (Upto 7052) := ⟨extend 1 b7051.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7053 : PLift (Upto 7053) := ⟨extend 1 b7052.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7054 : PLift (Upto 7054) := ⟨extend 1 b7053.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7055 : PLift (Upto 7055) := ⟨extend 1 b7054.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7056 : PLift (Upto 7056) := ⟨extend 1 b7055.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7057 : PLift (Upto 7057) := ⟨extend 1 b7056.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7058 : PLift (Upto 7058) := ⟨extend 1 b7057.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7059 : PLift (Upto 7059) := ⟨extend 1 b7058.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7060 : PLift (Upto 7060) := ⟨extend 1 b7059.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7061 : PLift (Upto 7061) := ⟨extend 1 b7060.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7062 : PLift (Upto 7062) := ⟨extend 1 b7061.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7063 : PLift (Upto 7063) := ⟨extend 1 b7062.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7064 : PLift (Upto 7064) := ⟨extend 1 b7063.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7065 : PLift (Upto 7065) := ⟨extend 1 b7064.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7066 : PLift (Upto 7066) := ⟨extend 1 b7065.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7067 : PLift (Upto 7067) := ⟨extend 1 b7066.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7068 : PLift (Upto 7068) := ⟨extend 1 b7067.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7069 : PLift (Upto 7069) := ⟨extend 1 b7068.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7070 : PLift (Upto 7070) := ⟨extend 1 b7069.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7071 : PLift (Upto 7071) := ⟨extend 1 b7070.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7072 : PLift (Upto 7072) := ⟨extend 1 b7071.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7073 : PLift (Upto 7073) := ⟨extend 1 b7072.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7074 : PLift (Upto 7074) := ⟨extend 1 b7073.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7075 : PLift (Upto 7075) := ⟨extend 1 b7074.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7076 : PLift (Upto 7076) := ⟨extend 1 b7075.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7077 : PLift (Upto 7077) := ⟨extend 1 b7076.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7078 : PLift (Upto 7078) := ⟨extend 1 b7077.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7079 : PLift (Upto 7079) := ⟨extend 1 b7078.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7080 : PLift (Upto 7080) := ⟨extend 1 b7079.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7081 : PLift (Upto 7081) := ⟨extend 1 b7080.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7082 : PLift (Upto 7082) := ⟨extend 1 b7081.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7083 : PLift (Upto 7083) := ⟨extend 1 b7082.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7084 : PLift (Upto 7084) := ⟨extend 1 b7083.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7085 : PLift (Upto 7085) := ⟨extend 1 b7084.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7086 : PLift (Upto 7086) := ⟨extend 1 b7085.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7087 : PLift (Upto 7087) := ⟨extend 1 b7086.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7088 : PLift (Upto 7088) := ⟨extend 1 b7087.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7089 : PLift (Upto 7089) := ⟨extend 1 b7088.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7090 : PLift (Upto 7090) := ⟨extend 1 b7089.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7091 : PLift (Upto 7091) := ⟨extend 1 b7090.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7092 : PLift (Upto 7092) := ⟨extend 1 b7091.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7093 : PLift (Upto 7093) := ⟨extend 1 b7092.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7094 : PLift (Upto 7094) := ⟨extend 1 b7093.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7095 : PLift (Upto 7095) := ⟨extend 1 b7094.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7096 : PLift (Upto 7096) := ⟨extend 1 b7095.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7097 : PLift (Upto 7097) := ⟨extend 1 b7096.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7098 : PLift (Upto 7098) := ⟨extend 1 b7097.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7099 : PLift (Upto 7099) := ⟨extend 1 b7098.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7100 : PLift (Upto 7100) := ⟨extend 1 b7099.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7101 : PLift (Upto 7101) := ⟨extend 1 b7100.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7102 : PLift (Upto 7102) := ⟨extend 1 b7101.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7103 : PLift (Upto 7103) := ⟨extend 1 b7102.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7104 : PLift (Upto 7104) := ⟨extend 1 b7103.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7105 : PLift (Upto 7105) := ⟨extend 1 b7104.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7106 : PLift (Upto 7106) := ⟨extend 1 b7105.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7107 : PLift (Upto 7107) := ⟨extend 1 b7106.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7108 : PLift (Upto 7108) := ⟨extend 1 b7107.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7109 : PLift (Upto 7109) := ⟨extend 1 b7108.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7110 : PLift (Upto 7110) := ⟨extend 1 b7109.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7111 : PLift (Upto 7111) := ⟨extend 1 b7110.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7112 : PLift (Upto 7112) := ⟨extend 1 b7111.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7113 : PLift (Upto 7113) := ⟨extend 1 b7112.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7114 : PLift (Upto 7114) := ⟨extend 1 b7113.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7115 : PLift (Upto 7115) := ⟨extend 1 b7114.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7116 : PLift (Upto 7116) := ⟨extend 1 b7115.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7117 : PLift (Upto 7117) := ⟨extend 1 b7116.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7118 : PLift (Upto 7118) := ⟨extend 1 b7117.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7119 : PLift (Upto 7119) := ⟨extend 1 b7118.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7120 : PLift (Upto 7120) := ⟨extend 1 b7119.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7121 : PLift (Upto 7121) := ⟨extend 1 b7120.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7122 : PLift (Upto 7122) := ⟨extend 1 b7121.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7123 : PLift (Upto 7123) := ⟨extend 1 b7122.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7124 : PLift (Upto 7124) := ⟨extend 1 b7123.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7125 : PLift (Upto 7125) := ⟨extend 1 b7124.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7126 : PLift (Upto 7126) := ⟨extend 1 b7125.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7127 : PLift (Upto 7127) := ⟨extend 1 b7126.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7128 : PLift (Upto 7128) := ⟨extend 1 b7127.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7129 : PLift (Upto 7129) := ⟨extend 1 b7128.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7130 : PLift (Upto 7130) := ⟨extend 1 b7129.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7131 : PLift (Upto 7131) := ⟨extend 1 b7130.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7132 : PLift (Upto 7132) := ⟨extend 1 b7131.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7133 : PLift (Upto 7133) := ⟨extend 1 b7132.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7134 : PLift (Upto 7134) := ⟨extend 1 b7133.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7135 : PLift (Upto 7135) := ⟨extend 1 b7134.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7136 : PLift (Upto 7136) := ⟨extend 1 b7135.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7137 : PLift (Upto 7137) := ⟨extend 1 b7136.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7138 : PLift (Upto 7138) := ⟨extend 1 b7137.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7139 : PLift (Upto 7139) := ⟨extend 1 b7138.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7140 : PLift (Upto 7140) := ⟨extend 1 b7139.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7141 : PLift (Upto 7141) := ⟨extend 1 b7140.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7142 : PLift (Upto 7142) := ⟨extend 1 b7141.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7143 : PLift (Upto 7143) := ⟨extend 1 b7142.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7144 : PLift (Upto 7144) := ⟨extend 1 b7143.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7145 : PLift (Upto 7145) := ⟨extend 1 b7144.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7146 : PLift (Upto 7146) := ⟨extend 1 b7145.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7147 : PLift (Upto 7147) := ⟨extend 1 b7146.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7148 : PLift (Upto 7148) := ⟨extend 1 b7147.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7149 : PLift (Upto 7149) := ⟨extend 1 b7148.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7150 : PLift (Upto 7150) := ⟨extend 1 b7149.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7151 : PLift (Upto 7151) := ⟨extend 1 b7150.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7152 : PLift (Upto 7152) := ⟨extend 1 b7151.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7153 : PLift (Upto 7153) := ⟨extend 1 b7152.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7154 : PLift (Upto 7154) := ⟨extend 1 b7153.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7155 : PLift (Upto 7155) := ⟨extend 1 b7154.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7156 : PLift (Upto 7156) := ⟨extend 1 b7155.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7157 : PLift (Upto 7157) := ⟨extend 1 b7156.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7158 : PLift (Upto 7158) := ⟨extend 1 b7157.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7159 : PLift (Upto 7159) := ⟨extend 1 b7158.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7160 : PLift (Upto 7160) := ⟨extend 1 b7159.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7161 : PLift (Upto 7161) := ⟨extend 1 b7160.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7162 : PLift (Upto 7162) := ⟨extend 1 b7161.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7163 : PLift (Upto 7163) := ⟨extend 1 b7162.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7164 : PLift (Upto 7164) := ⟨extend 1 b7163.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7165 : PLift (Upto 7165) := ⟨extend 1 b7164.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7166 : PLift (Upto 7166) := ⟨extend 1 b7165.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7167 : PLift (Upto 7167) := ⟨extend 1 b7166.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7168 : PLift (Upto 7168) := ⟨extend 1 b7167.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7169 : PLift (Upto 7169) := ⟨extend 1 b7168.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7170 : PLift (Upto 7170) := ⟨extend 1 b7169.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7171 : PLift (Upto 7171) := ⟨extend 1 b7170.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7172 : PLift (Upto 7172) := ⟨extend 1 b7171.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7173 : PLift (Upto 7173) := ⟨extend 1 b7172.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7174 : PLift (Upto 7174) := ⟨extend 1 b7173.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7175 : PLift (Upto 7175) := ⟨extend 1 b7174.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7176 : PLift (Upto 7176) := ⟨extend 1 b7175.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7177 : PLift (Upto 7177) := ⟨extend 1 b7176.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7178 : PLift (Upto 7178) := ⟨extend 1 b7177.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7179 : PLift (Upto 7179) := ⟨extend 1 b7178.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7180 : PLift (Upto 7180) := ⟨extend 1 b7179.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7181 : PLift (Upto 7181) := ⟨extend 1 b7180.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7182 : PLift (Upto 7182) := ⟨extend 1 b7181.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7183 : PLift (Upto 7183) := ⟨extend 1 b7182.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7184 : PLift (Upto 7184) := ⟨extend 1 b7183.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7185 : PLift (Upto 7185) := ⟨extend 1 b7184.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7186 : PLift (Upto 7186) := ⟨extend 1 b7185.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7187 : PLift (Upto 7187) := ⟨extend 1 b7186.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7188 : PLift (Upto 7188) := ⟨extend 1 b7187.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7189 : PLift (Upto 7189) := ⟨extend 1 b7188.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7190 : PLift (Upto 7190) := ⟨extend 1 b7189.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7191 : PLift (Upto 7191) := ⟨extend 1 b7190.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7192 : PLift (Upto 7192) := ⟨extend 1 b7191.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7193 : PLift (Upto 7193) := ⟨extend 1 b7192.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7194 : PLift (Upto 7194) := ⟨extend 1 b7193.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7195 : PLift (Upto 7195) := ⟨extend 1 b7194.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7196 : PLift (Upto 7196) := ⟨extend 1 b7195.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7197 : PLift (Upto 7197) := ⟨extend 1 b7196.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7198 : PLift (Upto 7198) := ⟨extend 1 b7197.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7199 : PLift (Upto 7199) := ⟨extend 1 b7198.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7200 : PLift (Upto 7200) := ⟨extend 1 b7199.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7201 : PLift (Upto 7201) := ⟨extend 1 b7200.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7202 : PLift (Upto 7202) := ⟨extend 1 b7201.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7203 : PLift (Upto 7203) := ⟨extend 1 b7202.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7204 : PLift (Upto 7204) := ⟨extend 1 b7203.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7205 : PLift (Upto 7205) := ⟨extend 1 b7204.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7206 : PLift (Upto 7206) := ⟨extend 1 b7205.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7207 : PLift (Upto 7207) := ⟨extend 1 b7206.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7208 : PLift (Upto 7208) := ⟨extend 1 b7207.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7209 : PLift (Upto 7209) := ⟨extend 1 b7208.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7210 : PLift (Upto 7210) := ⟨extend 1 b7209.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7211 : PLift (Upto 7211) := ⟨extend 1 b7210.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7212 : PLift (Upto 7212) := ⟨extend 1 b7211.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7213 : PLift (Upto 7213) := ⟨extend 1 b7212.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7214 : PLift (Upto 7214) := ⟨extend 1 b7213.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7215 : PLift (Upto 7215) := ⟨extend 1 b7214.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7216 : PLift (Upto 7216) := ⟨extend 1 b7215.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7217 : PLift (Upto 7217) := ⟨extend 1 b7216.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7218 : PLift (Upto 7218) := ⟨extend 1 b7217.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7219 : PLift (Upto 7219) := ⟨extend 1 b7218.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7220 : PLift (Upto 7220) := ⟨extend 1 b7219.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7221 : PLift (Upto 7221) := ⟨extend 1 b7220.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7222 : PLift (Upto 7222) := ⟨extend 1 b7221.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7223 : PLift (Upto 7223) := ⟨extend 1 b7222.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7224 : PLift (Upto 7224) := ⟨extend 1 b7223.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7225 : PLift (Upto 7225) := ⟨extend 1 b7224.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7226 : PLift (Upto 7226) := ⟨extend 1 b7225.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7227 : PLift (Upto 7227) := ⟨extend 1 b7226.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7228 : PLift (Upto 7228) := ⟨extend 1 b7227.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7229 : PLift (Upto 7229) := ⟨extend 1 b7228.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7230 : PLift (Upto 7230) := ⟨extend 1 b7229.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7231 : PLift (Upto 7231) := ⟨extend 1 b7230.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7232 : PLift (Upto 7232) := ⟨extend 1 b7231.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7233 : PLift (Upto 7233) := ⟨extend 1 b7232.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7234 : PLift (Upto 7234) := ⟨extend 1 b7233.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7235 : PLift (Upto 7235) := ⟨extend 1 b7234.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7236 : PLift (Upto 7236) := ⟨extend 1 b7235.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7237 : PLift (Upto 7237) := ⟨extend 1 b7236.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7238 : PLift (Upto 7238) := ⟨extend 1 b7237.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7239 : PLift (Upto 7239) := ⟨extend 1 b7238.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7240 : PLift (Upto 7240) := ⟨extend 1 b7239.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7241 : PLift (Upto 7241) := ⟨extend 1 b7240.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7242 : PLift (Upto 7242) := ⟨extend 1 b7241.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7243 : PLift (Upto 7243) := ⟨extend 1 b7242.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7244 : PLift (Upto 7244) := ⟨extend 1 b7243.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7245 : PLift (Upto 7245) := ⟨extend 1 b7244.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7246 : PLift (Upto 7246) := ⟨extend 1 b7245.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7247 : PLift (Upto 7247) := ⟨extend 1 b7246.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7248 : PLift (Upto 7248) := ⟨extend 1 b7247.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7249 : PLift (Upto 7249) := ⟨extend 1 b7248.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7250 : PLift (Upto 7250) := ⟨extend 1 b7249.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7251 : PLift (Upto 7251) := ⟨extend 1 b7250.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7252 : PLift (Upto 7252) := ⟨extend 1 b7251.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7253 : PLift (Upto 7253) := ⟨extend 1 b7252.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7254 : PLift (Upto 7254) := ⟨extend 1 b7253.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7255 : PLift (Upto 7255) := ⟨extend 1 b7254.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7256 : PLift (Upto 7256) := ⟨extend 1 b7255.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7257 : PLift (Upto 7257) := ⟨extend 1 b7256.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7258 : PLift (Upto 7258) := ⟨extend 1 b7257.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7259 : PLift (Upto 7259) := ⟨extend 1 b7258.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7260 : PLift (Upto 7260) := ⟨extend 1 b7259.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7261 : PLift (Upto 7261) := ⟨extend 1 b7260.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7262 : PLift (Upto 7262) := ⟨extend 1 b7261.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7263 : PLift (Upto 7263) := ⟨extend 1 b7262.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7264 : PLift (Upto 7264) := ⟨extend 1 b7263.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7265 : PLift (Upto 7265) := ⟨extend 1 b7264.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7266 : PLift (Upto 7266) := ⟨extend 1 b7265.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7267 : PLift (Upto 7267) := ⟨extend 1 b7266.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7268 : PLift (Upto 7268) := ⟨extend 1 b7267.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7269 : PLift (Upto 7269) := ⟨extend 1 b7268.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7270 : PLift (Upto 7270) := ⟨extend 1 b7269.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7271 : PLift (Upto 7271) := ⟨extend 1 b7270.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7272 : PLift (Upto 7272) := ⟨extend 1 b7271.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7273 : PLift (Upto 7273) := ⟨extend 1 b7272.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7274 : PLift (Upto 7274) := ⟨extend 1 b7273.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7275 : PLift (Upto 7275) := ⟨extend 1 b7274.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7276 : PLift (Upto 7276) := ⟨extend 1 b7275.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7277 : PLift (Upto 7277) := ⟨extend 1 b7276.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7278 : PLift (Upto 7278) := ⟨extend 1 b7277.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7279 : PLift (Upto 7279) := ⟨extend 1 b7278.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7280 : PLift (Upto 7280) := ⟨extend 1 b7279.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7281 : PLift (Upto 7281) := ⟨extend 1 b7280.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7282 : PLift (Upto 7282) := ⟨extend 1 b7281.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7283 : PLift (Upto 7283) := ⟨extend 1 b7282.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7284 : PLift (Upto 7284) := ⟨extend 1 b7283.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7285 : PLift (Upto 7285) := ⟨extend 1 b7284.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7286 : PLift (Upto 7286) := ⟨extend 1 b7285.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7287 : PLift (Upto 7287) := ⟨extend 1 b7286.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7288 : PLift (Upto 7288) := ⟨extend 1 b7287.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7289 : PLift (Upto 7289) := ⟨extend 1 b7288.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7290 : PLift (Upto 7290) := ⟨extend 1 b7289.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7291 : PLift (Upto 7291) := ⟨extend 1 b7290.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7292 : PLift (Upto 7292) := ⟨extend 1 b7291.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7293 : PLift (Upto 7293) := ⟨extend 1 b7292.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7294 : PLift (Upto 7294) := ⟨extend 1 b7293.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7295 : PLift (Upto 7295) := ⟨extend 1 b7294.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7296 : PLift (Upto 7296) := ⟨extend 1 b7295.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7297 : PLift (Upto 7297) := ⟨extend 1 b7296.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7298 : PLift (Upto 7298) := ⟨extend 1 b7297.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7299 : PLift (Upto 7299) := ⟨extend 1 b7298.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7300 : PLift (Upto 7300) := ⟨extend 1 b7299.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7301 : PLift (Upto 7301) := ⟨extend 1 b7300.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7302 : PLift (Upto 7302) := ⟨extend 1 b7301.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7303 : PLift (Upto 7303) := ⟨extend 1 b7302.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7304 : PLift (Upto 7304) := ⟨extend 1 b7303.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7305 : PLift (Upto 7305) := ⟨extend 1 b7304.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7306 : PLift (Upto 7306) := ⟨extend 1 b7305.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7307 : PLift (Upto 7307) := ⟨extend 1 b7306.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7308 : PLift (Upto 7308) := ⟨extend 1 b7307.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7309 : PLift (Upto 7309) := ⟨extend 1 b7308.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7310 : PLift (Upto 7310) := ⟨extend 1 b7309.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7311 : PLift (Upto 7311) := ⟨extend 1 b7310.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7312 : PLift (Upto 7312) := ⟨extend 1 b7311.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7313 : PLift (Upto 7313) := ⟨extend 1 b7312.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7314 : PLift (Upto 7314) := ⟨extend 1 b7313.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7315 : PLift (Upto 7315) := ⟨extend 1 b7314.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7316 : PLift (Upto 7316) := ⟨extend 1 b7315.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7317 : PLift (Upto 7317) := ⟨extend 1 b7316.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7318 : PLift (Upto 7318) := ⟨extend 1 b7317.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7319 : PLift (Upto 7319) := ⟨extend 1 b7318.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7320 : PLift (Upto 7320) := ⟨extend 1 b7319.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7321 : PLift (Upto 7321) := ⟨extend 1 b7320.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7322 : PLift (Upto 7322) := ⟨extend 1 b7321.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7323 : PLift (Upto 7323) := ⟨extend 1 b7322.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7324 : PLift (Upto 7324) := ⟨extend 1 b7323.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7325 : PLift (Upto 7325) := ⟨extend 1 b7324.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7326 : PLift (Upto 7326) := ⟨extend 1 b7325.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7327 : PLift (Upto 7327) := ⟨extend 1 b7326.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7328 : PLift (Upto 7328) := ⟨extend 1 b7327.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7329 : PLift (Upto 7329) := ⟨extend 1 b7328.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7330 : PLift (Upto 7330) := ⟨extend 1 b7329.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7331 : PLift (Upto 7331) := ⟨extend 1 b7330.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7332 : PLift (Upto 7332) := ⟨extend 1 b7331.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7333 : PLift (Upto 7333) := ⟨extend 1 b7332.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7334 : PLift (Upto 7334) := ⟨extend 1 b7333.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7335 : PLift (Upto 7335) := ⟨extend 1 b7334.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7336 : PLift (Upto 7336) := ⟨extend 1 b7335.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7337 : PLift (Upto 7337) := ⟨extend 1 b7336.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7338 : PLift (Upto 7338) := ⟨extend 1 b7337.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7339 : PLift (Upto 7339) := ⟨extend 1 b7338.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7340 : PLift (Upto 7340) := ⟨extend 1 b7339.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7341 : PLift (Upto 7341) := ⟨extend 1 b7340.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7342 : PLift (Upto 7342) := ⟨extend 1 b7341.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7343 : PLift (Upto 7343) := ⟨extend 1 b7342.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7344 : PLift (Upto 7344) := ⟨extend 1 b7343.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7345 : PLift (Upto 7345) := ⟨extend 1 b7344.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7346 : PLift (Upto 7346) := ⟨extend 1 b7345.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7347 : PLift (Upto 7347) := ⟨extend 1 b7346.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7348 : PLift (Upto 7348) := ⟨extend 1 b7347.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7349 : PLift (Upto 7349) := ⟨extend 1 b7348.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7350 : PLift (Upto 7350) := ⟨extend 1 b7349.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7351 : PLift (Upto 7351) := ⟨extend 1 b7350.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7352 : PLift (Upto 7352) := ⟨extend 1 b7351.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7353 : PLift (Upto 7353) := ⟨extend 1 b7352.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7354 : PLift (Upto 7354) := ⟨extend 1 b7353.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7355 : PLift (Upto 7355) := ⟨extend 1 b7354.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7356 : PLift (Upto 7356) := ⟨extend 1 b7355.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7357 : PLift (Upto 7357) := ⟨extend 1 b7356.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7358 : PLift (Upto 7358) := ⟨extend 1 b7357.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7359 : PLift (Upto 7359) := ⟨extend 1 b7358.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7360 : PLift (Upto 7360) := ⟨extend 1 b7359.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7361 : PLift (Upto 7361) := ⟨extend 1 b7360.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7362 : PLift (Upto 7362) := ⟨extend 1 b7361.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7363 : PLift (Upto 7363) := ⟨extend 1 b7362.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7364 : PLift (Upto 7364) := ⟨extend 1 b7363.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7365 : PLift (Upto 7365) := ⟨extend 1 b7364.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7366 : PLift (Upto 7366) := ⟨extend 1 b7365.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7367 : PLift (Upto 7367) := ⟨extend 1 b7366.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7368 : PLift (Upto 7368) := ⟨extend 1 b7367.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7369 : PLift (Upto 7369) := ⟨extend 1 b7368.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7370 : PLift (Upto 7370) := ⟨extend 1 b7369.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7371 : PLift (Upto 7371) := ⟨extend 1 b7370.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7372 : PLift (Upto 7372) := ⟨extend 1 b7371.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7373 : PLift (Upto 7373) := ⟨extend 1 b7372.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7374 : PLift (Upto 7374) := ⟨extend 1 b7373.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7375 : PLift (Upto 7375) := ⟨extend 1 b7374.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7376 : PLift (Upto 7376) := ⟨extend 1 b7375.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7377 : PLift (Upto 7377) := ⟨extend 1 b7376.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7378 : PLift (Upto 7378) := ⟨extend 1 b7377.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7379 : PLift (Upto 7379) := ⟨extend 1 b7378.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7380 : PLift (Upto 7380) := ⟨extend 1 b7379.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7381 : PLift (Upto 7381) := ⟨extend 1 b7380.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7382 : PLift (Upto 7382) := ⟨extend 1 b7381.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7383 : PLift (Upto 7383) := ⟨extend 1 b7382.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7384 : PLift (Upto 7384) := ⟨extend 1 b7383.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7385 : PLift (Upto 7385) := ⟨extend 1 b7384.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7386 : PLift (Upto 7386) := ⟨extend 1 b7385.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7387 : PLift (Upto 7387) := ⟨extend 1 b7386.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7388 : PLift (Upto 7388) := ⟨extend 1 b7387.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7389 : PLift (Upto 7389) := ⟨extend 1 b7388.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7390 : PLift (Upto 7390) := ⟨extend 1 b7389.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7391 : PLift (Upto 7391) := ⟨extend 1 b7390.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7392 : PLift (Upto 7392) := ⟨extend 1 b7391.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7393 : PLift (Upto 7393) := ⟨extend 1 b7392.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7394 : PLift (Upto 7394) := ⟨extend 1 b7393.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7395 : PLift (Upto 7395) := ⟨extend 1 b7394.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7396 : PLift (Upto 7396) := ⟨extend 1 b7395.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7397 : PLift (Upto 7397) := ⟨extend 1 b7396.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7398 : PLift (Upto 7398) := ⟨extend 1 b7397.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7399 : PLift (Upto 7399) := ⟨extend 1 b7398.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7400 : PLift (Upto 7400) := ⟨extend 1 b7399.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7401 : PLift (Upto 7401) := ⟨extend 1 b7400.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7402 : PLift (Upto 7402) := ⟨extend 1 b7401.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7403 : PLift (Upto 7403) := ⟨extend 1 b7402.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7404 : PLift (Upto 7404) := ⟨extend 1 b7403.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7405 : PLift (Upto 7405) := ⟨extend 1 b7404.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7406 : PLift (Upto 7406) := ⟨extend 1 b7405.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7407 : PLift (Upto 7407) := ⟨extend 1 b7406.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7408 : PLift (Upto 7408) := ⟨extend 1 b7407.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7409 : PLift (Upto 7409) := ⟨extend 1 b7408.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7410 : PLift (Upto 7410) := ⟨extend 1 b7409.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7411 : PLift (Upto 7411) := ⟨extend 1 b7410.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7412 : PLift (Upto 7412) := ⟨extend 1 b7411.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7413 : PLift (Upto 7413) := ⟨extend 1 b7412.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7414 : PLift (Upto 7414) := ⟨extend 1 b7413.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7415 : PLift (Upto 7415) := ⟨extend 1 b7414.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7416 : PLift (Upto 7416) := ⟨extend 1 b7415.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7417 : PLift (Upto 7417) := ⟨extend 1 b7416.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7418 : PLift (Upto 7418) := ⟨extend 1 b7417.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7419 : PLift (Upto 7419) := ⟨extend 1 b7418.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7420 : PLift (Upto 7420) := ⟨extend 1 b7419.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7421 : PLift (Upto 7421) := ⟨extend 1 b7420.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7422 : PLift (Upto 7422) := ⟨extend 1 b7421.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7423 : PLift (Upto 7423) := ⟨extend 1 b7422.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7424 : PLift (Upto 7424) := ⟨extend 1 b7423.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7425 : PLift (Upto 7425) := ⟨extend 1 b7424.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7426 : PLift (Upto 7426) := ⟨extend 1 b7425.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7427 : PLift (Upto 7427) := ⟨extend 1 b7426.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7428 : PLift (Upto 7428) := ⟨extend 1 b7427.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7429 : PLift (Upto 7429) := ⟨extend 1 b7428.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7430 : PLift (Upto 7430) := ⟨extend 1 b7429.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7431 : PLift (Upto 7431) := ⟨extend 1 b7430.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7432 : PLift (Upto 7432) := ⟨extend 1 b7431.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7433 : PLift (Upto 7433) := ⟨extend 1 b7432.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7434 : PLift (Upto 7434) := ⟨extend 1 b7433.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7435 : PLift (Upto 7435) := ⟨extend 1 b7434.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7436 : PLift (Upto 7436) := ⟨extend 1 b7435.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7437 : PLift (Upto 7437) := ⟨extend 1 b7436.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7438 : PLift (Upto 7438) := ⟨extend 1 b7437.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7439 : PLift (Upto 7439) := ⟨extend 1 b7438.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7440 : PLift (Upto 7440) := ⟨extend 1 b7439.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7441 : PLift (Upto 7441) := ⟨extend 1 b7440.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7442 : PLift (Upto 7442) := ⟨extend 1 b7441.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7443 : PLift (Upto 7443) := ⟨extend 1 b7442.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7444 : PLift (Upto 7444) := ⟨extend 1 b7443.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7445 : PLift (Upto 7445) := ⟨extend 1 b7444.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7446 : PLift (Upto 7446) := ⟨extend 1 b7445.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7447 : PLift (Upto 7447) := ⟨extend 1 b7446.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7448 : PLift (Upto 7448) := ⟨extend 1 b7447.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7449 : PLift (Upto 7449) := ⟨extend 1 b7448.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7450 : PLift (Upto 7450) := ⟨extend 1 b7449.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7451 : PLift (Upto 7451) := ⟨extend 1 b7450.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7452 : PLift (Upto 7452) := ⟨extend 1 b7451.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7453 : PLift (Upto 7453) := ⟨extend 1 b7452.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7454 : PLift (Upto 7454) := ⟨extend 1 b7453.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7455 : PLift (Upto 7455) := ⟨extend 1 b7454.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7456 : PLift (Upto 7456) := ⟨extend 1 b7455.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7457 : PLift (Upto 7457) := ⟨extend 1 b7456.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7458 : PLift (Upto 7458) := ⟨extend 1 b7457.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7459 : PLift (Upto 7459) := ⟨extend 1 b7458.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7460 : PLift (Upto 7460) := ⟨extend 1 b7459.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7461 : PLift (Upto 7461) := ⟨extend 1 b7460.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7462 : PLift (Upto 7462) := ⟨extend 1 b7461.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7463 : PLift (Upto 7463) := ⟨extend 1 b7462.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7464 : PLift (Upto 7464) := ⟨extend 1 b7463.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7465 : PLift (Upto 7465) := ⟨extend 1 b7464.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7466 : PLift (Upto 7466) := ⟨extend 1 b7465.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7467 : PLift (Upto 7467) := ⟨extend 1 b7466.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7468 : PLift (Upto 7468) := ⟨extend 1 b7467.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7469 : PLift (Upto 7469) := ⟨extend 1 b7468.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7470 : PLift (Upto 7470) := ⟨extend 1 b7469.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7471 : PLift (Upto 7471) := ⟨extend 1 b7470.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7472 : PLift (Upto 7472) := ⟨extend 1 b7471.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7473 : PLift (Upto 7473) := ⟨extend 1 b7472.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7474 : PLift (Upto 7474) := ⟨extend 1 b7473.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7475 : PLift (Upto 7475) := ⟨extend 1 b7474.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7476 : PLift (Upto 7476) := ⟨extend 1 b7475.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7477 : PLift (Upto 7477) := ⟨extend 1 b7476.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7478 : PLift (Upto 7478) := ⟨extend 1 b7477.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7479 : PLift (Upto 7479) := ⟨extend 1 b7478.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7480 : PLift (Upto 7480) := ⟨extend 1 b7479.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7481 : PLift (Upto 7481) := ⟨extend 1 b7480.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7482 : PLift (Upto 7482) := ⟨extend 1 b7481.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7483 : PLift (Upto 7483) := ⟨extend 1 b7482.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7484 : PLift (Upto 7484) := ⟨extend 1 b7483.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7485 : PLift (Upto 7485) := ⟨extend 1 b7484.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7486 : PLift (Upto 7486) := ⟨extend 1 b7485.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7487 : PLift (Upto 7487) := ⟨extend 1 b7486.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7488 : PLift (Upto 7488) := ⟨extend 1 b7487.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7489 : PLift (Upto 7489) := ⟨extend 1 b7488.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7490 : PLift (Upto 7490) := ⟨extend 1 b7489.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7491 : PLift (Upto 7491) := ⟨extend 1 b7490.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7492 : PLift (Upto 7492) := ⟨extend 1 b7491.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7493 : PLift (Upto 7493) := ⟨extend 1 b7492.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7494 : PLift (Upto 7494) := ⟨extend 1 b7493.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7495 : PLift (Upto 7495) := ⟨extend 1 b7494.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7496 : PLift (Upto 7496) := ⟨extend 1 b7495.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7497 : PLift (Upto 7497) := ⟨extend 1 b7496.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7498 : PLift (Upto 7498) := ⟨extend 1 b7497.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7499 : PLift (Upto 7499) := ⟨extend 1 b7498.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7500 : PLift (Upto 7500) := ⟨extend 1 b7499.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7501 : PLift (Upto 7501) := ⟨extend 1 b7500.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7502 : PLift (Upto 7502) := ⟨extend 1 b7501.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7503 : PLift (Upto 7503) := ⟨extend 1 b7502.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7504 : PLift (Upto 7504) := ⟨extend 1 b7503.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7505 : PLift (Upto 7505) := ⟨extend 1 b7504.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7506 : PLift (Upto 7506) := ⟨extend 1 b7505.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7507 : PLift (Upto 7507) := ⟨extend 1 b7506.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7508 : PLift (Upto 7508) := ⟨extend 1 b7507.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7509 : PLift (Upto 7509) := ⟨extend 1 b7508.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7510 : PLift (Upto 7510) := ⟨extend 1 b7509.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7511 : PLift (Upto 7511) := ⟨extend 1 b7510.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7512 : PLift (Upto 7512) := ⟨extend 1 b7511.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7513 : PLift (Upto 7513) := ⟨extend 1 b7512.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7514 : PLift (Upto 7514) := ⟨extend 1 b7513.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7515 : PLift (Upto 7515) := ⟨extend 1 b7514.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7516 : PLift (Upto 7516) := ⟨extend 1 b7515.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7517 : PLift (Upto 7517) := ⟨extend 1 b7516.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7518 : PLift (Upto 7518) := ⟨extend 1 b7517.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7519 : PLift (Upto 7519) := ⟨extend 1 b7518.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7520 : PLift (Upto 7520) := ⟨extend 1 b7519.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7521 : PLift (Upto 7521) := ⟨extend 1 b7520.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7522 : PLift (Upto 7522) := ⟨extend 1 b7521.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7523 : PLift (Upto 7523) := ⟨extend 1 b7522.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7524 : PLift (Upto 7524) := ⟨extend 1 b7523.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7525 : PLift (Upto 7525) := ⟨extend 1 b7524.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7526 : PLift (Upto 7526) := ⟨extend 1 b7525.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7527 : PLift (Upto 7527) := ⟨extend 1 b7526.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7528 : PLift (Upto 7528) := ⟨extend 1 b7527.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7529 : PLift (Upto 7529) := ⟨extend 1 b7528.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7530 : PLift (Upto 7530) := ⟨extend 1 b7529.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7531 : PLift (Upto 7531) := ⟨extend 1 b7530.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7532 : PLift (Upto 7532) := ⟨extend 1 b7531.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7533 : PLift (Upto 7533) := ⟨extend 1 b7532.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7534 : PLift (Upto 7534) := ⟨extend 1 b7533.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7535 : PLift (Upto 7535) := ⟨extend 1 b7534.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7536 : PLift (Upto 7536) := ⟨extend 1 b7535.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7537 : PLift (Upto 7537) := ⟨extend 1 b7536.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7538 : PLift (Upto 7538) := ⟨extend 1 b7537.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7539 : PLift (Upto 7539) := ⟨extend 1 b7538.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7540 : PLift (Upto 7540) := ⟨extend 1 b7539.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7541 : PLift (Upto 7541) := ⟨extend 1 b7540.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7542 : PLift (Upto 7542) := ⟨extend 1 b7541.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7543 : PLift (Upto 7543) := ⟨extend 1 b7542.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7544 : PLift (Upto 7544) := ⟨extend 1 b7543.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7545 : PLift (Upto 7545) := ⟨extend 1 b7544.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7546 : PLift (Upto 7546) := ⟨extend 1 b7545.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7547 : PLift (Upto 7547) := ⟨extend 1 b7546.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7548 : PLift (Upto 7548) := ⟨extend 1 b7547.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7549 : PLift (Upto 7549) := ⟨extend 1 b7548.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7550 : PLift (Upto 7550) := ⟨extend 1 b7549.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7551 : PLift (Upto 7551) := ⟨extend 1 b7550.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7552 : PLift (Upto 7552) := ⟨extend 1 b7551.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7553 : PLift (Upto 7553) := ⟨extend 1 b7552.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7554 : PLift (Upto 7554) := ⟨extend 1 b7553.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7555 : PLift (Upto 7555) := ⟨extend 1 b7554.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7556 : PLift (Upto 7556) := ⟨extend 1 b7555.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7557 : PLift (Upto 7557) := ⟨extend 1 b7556.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7558 : PLift (Upto 7558) := ⟨extend 1 b7557.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7559 : PLift (Upto 7559) := ⟨extend 1 b7558.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7560 : PLift (Upto 7560) := ⟨extend 1 b7559.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7561 : PLift (Upto 7561) := ⟨extend 1 b7560.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7562 : PLift (Upto 7562) := ⟨extend 1 b7561.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7563 : PLift (Upto 7563) := ⟨extend 1 b7562.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7564 : PLift (Upto 7564) := ⟨extend 1 b7563.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7565 : PLift (Upto 7565) := ⟨extend 1 b7564.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7566 : PLift (Upto 7566) := ⟨extend 1 b7565.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7567 : PLift (Upto 7567) := ⟨extend 1 b7566.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7568 : PLift (Upto 7568) := ⟨extend 1 b7567.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7569 : PLift (Upto 7569) := ⟨extend 1 b7568.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7570 : PLift (Upto 7570) := ⟨extend 1 b7569.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7571 : PLift (Upto 7571) := ⟨extend 1 b7570.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7572 : PLift (Upto 7572) := ⟨extend 1 b7571.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7573 : PLift (Upto 7573) := ⟨extend 1 b7572.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7574 : PLift (Upto 7574) := ⟨extend 1 b7573.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7575 : PLift (Upto 7575) := ⟨extend 1 b7574.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7576 : PLift (Upto 7576) := ⟨extend 1 b7575.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7577 : PLift (Upto 7577) := ⟨extend 1 b7576.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7578 : PLift (Upto 7578) := ⟨extend 1 b7577.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7579 : PLift (Upto 7579) := ⟨extend 1 b7578.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7580 : PLift (Upto 7580) := ⟨extend 1 b7579.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7581 : PLift (Upto 7581) := ⟨extend 1 b7580.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7582 : PLift (Upto 7582) := ⟨extend 1 b7581.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7583 : PLift (Upto 7583) := ⟨extend 1 b7582.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7584 : PLift (Upto 7584) := ⟨extend 1 b7583.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7585 : PLift (Upto 7585) := ⟨extend 1 b7584.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7586 : PLift (Upto 7586) := ⟨extend 1 b7585.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7587 : PLift (Upto 7587) := ⟨extend 1 b7586.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7588 : PLift (Upto 7588) := ⟨extend 1 b7587.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7589 : PLift (Upto 7589) := ⟨extend 1 b7588.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7590 : PLift (Upto 7590) := ⟨extend 1 b7589.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7591 : PLift (Upto 7591) := ⟨extend 1 b7590.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7592 : PLift (Upto 7592) := ⟨extend 1 b7591.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7593 : PLift (Upto 7593) := ⟨extend 1 b7592.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7594 : PLift (Upto 7594) := ⟨extend 1 b7593.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7595 : PLift (Upto 7595) := ⟨extend 1 b7594.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7596 : PLift (Upto 7596) := ⟨extend 1 b7595.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7597 : PLift (Upto 7597) := ⟨extend 1 b7596.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7598 : PLift (Upto 7598) := ⟨extend 1 b7597.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7599 : PLift (Upto 7599) := ⟨extend 1 b7598.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7600 : PLift (Upto 7600) := ⟨extend 1 b7599.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7601 : PLift (Upto 7601) := ⟨extend 1 b7600.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7602 : PLift (Upto 7602) := ⟨extend 1 b7601.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7603 : PLift (Upto 7603) := ⟨extend 1 b7602.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7604 : PLift (Upto 7604) := ⟨extend 1 b7603.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7605 : PLift (Upto 7605) := ⟨extend 1 b7604.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7606 : PLift (Upto 7606) := ⟨extend 1 b7605.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7607 : PLift (Upto 7607) := ⟨extend 1 b7606.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7608 : PLift (Upto 7608) := ⟨extend 1 b7607.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7609 : PLift (Upto 7609) := ⟨extend 1 b7608.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7610 : PLift (Upto 7610) := ⟨extend 1 b7609.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7611 : PLift (Upto 7611) := ⟨extend 1 b7610.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7612 : PLift (Upto 7612) := ⟨extend 1 b7611.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7613 : PLift (Upto 7613) := ⟨extend 1 b7612.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7614 : PLift (Upto 7614) := ⟨extend 1 b7613.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7615 : PLift (Upto 7615) := ⟨extend 1 b7614.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7616 : PLift (Upto 7616) := ⟨extend 1 b7615.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7617 : PLift (Upto 7617) := ⟨extend 1 b7616.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7618 : PLift (Upto 7618) := ⟨extend 1 b7617.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7619 : PLift (Upto 7619) := ⟨extend 1 b7618.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7620 : PLift (Upto 7620) := ⟨extend 1 b7619.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7621 : PLift (Upto 7621) := ⟨extend 1 b7620.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7622 : PLift (Upto 7622) := ⟨extend 1 b7621.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7623 : PLift (Upto 7623) := ⟨extend 1 b7622.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7624 : PLift (Upto 7624) := ⟨extend 1 b7623.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7625 : PLift (Upto 7625) := ⟨extend 1 b7624.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7626 : PLift (Upto 7626) := ⟨extend 1 b7625.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7627 : PLift (Upto 7627) := ⟨extend 1 b7626.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7628 : PLift (Upto 7628) := ⟨extend 1 b7627.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7629 : PLift (Upto 7629) := ⟨extend 1 b7628.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7630 : PLift (Upto 7630) := ⟨extend 1 b7629.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7631 : PLift (Upto 7631) := ⟨extend 1 b7630.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7632 : PLift (Upto 7632) := ⟨extend 1 b7631.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7633 : PLift (Upto 7633) := ⟨extend 1 b7632.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7634 : PLift (Upto 7634) := ⟨extend 1 b7633.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7635 : PLift (Upto 7635) := ⟨extend 1 b7634.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7636 : PLift (Upto 7636) := ⟨extend 1 b7635.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7637 : PLift (Upto 7637) := ⟨extend 1 b7636.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7638 : PLift (Upto 7638) := ⟨extend 1 b7637.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7639 : PLift (Upto 7639) := ⟨extend 1 b7638.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7640 : PLift (Upto 7640) := ⟨extend 1 b7639.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7641 : PLift (Upto 7641) := ⟨extend 1 b7640.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7642 : PLift (Upto 7642) := ⟨extend 1 b7641.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7643 : PLift (Upto 7643) := ⟨extend 1 b7642.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7644 : PLift (Upto 7644) := ⟨extend 1 b7643.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7645 : PLift (Upto 7645) := ⟨extend 1 b7644.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7646 : PLift (Upto 7646) := ⟨extend 1 b7645.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7647 : PLift (Upto 7647) := ⟨extend 1 b7646.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7648 : PLift (Upto 7648) := ⟨extend 1 b7647.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7649 : PLift (Upto 7649) := ⟨extend 1 b7648.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7650 : PLift (Upto 7650) := ⟨extend 1 b7649.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7651 : PLift (Upto 7651) := ⟨extend 1 b7650.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7652 : PLift (Upto 7652) := ⟨extend 1 b7651.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7653 : PLift (Upto 7653) := ⟨extend 1 b7652.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7654 : PLift (Upto 7654) := ⟨extend 1 b7653.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7655 : PLift (Upto 7655) := ⟨extend 1 b7654.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7656 : PLift (Upto 7656) := ⟨extend 1 b7655.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7657 : PLift (Upto 7657) := ⟨extend 1 b7656.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7658 : PLift (Upto 7658) := ⟨extend 1 b7657.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7659 : PLift (Upto 7659) := ⟨extend 1 b7658.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7660 : PLift (Upto 7660) := ⟨extend 1 b7659.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7661 : PLift (Upto 7661) := ⟨extend 1 b7660.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7662 : PLift (Upto 7662) := ⟨extend 1 b7661.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7663 : PLift (Upto 7663) := ⟨extend 1 b7662.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7664 : PLift (Upto 7664) := ⟨extend 1 b7663.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7665 : PLift (Upto 7665) := ⟨extend 1 b7664.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7666 : PLift (Upto 7666) := ⟨extend 1 b7665.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7667 : PLift (Upto 7667) := ⟨extend 1 b7666.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7668 : PLift (Upto 7668) := ⟨extend 1 b7667.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7669 : PLift (Upto 7669) := ⟨extend 1 b7668.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7670 : PLift (Upto 7670) := ⟨extend 1 b7669.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7671 : PLift (Upto 7671) := ⟨extend 1 b7670.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7672 : PLift (Upto 7672) := ⟨extend 1 b7671.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7673 : PLift (Upto 7673) := ⟨extend 1 b7672.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7674 : PLift (Upto 7674) := ⟨extend 1 b7673.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7675 : PLift (Upto 7675) := ⟨extend 1 b7674.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7676 : PLift (Upto 7676) := ⟨extend 1 b7675.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7677 : PLift (Upto 7677) := ⟨extend 1 b7676.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7678 : PLift (Upto 7678) := ⟨extend 1 b7677.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7679 : PLift (Upto 7679) := ⟨extend 1 b7678.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7680 : PLift (Upto 7680) := ⟨extend 1 b7679.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7681 : PLift (Upto 7681) := ⟨extend 1 b7680.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7682 : PLift (Upto 7682) := ⟨extend 1 b7681.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7683 : PLift (Upto 7683) := ⟨extend 1 b7682.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7684 : PLift (Upto 7684) := ⟨extend 1 b7683.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7685 : PLift (Upto 7685) := ⟨extend 1 b7684.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7686 : PLift (Upto 7686) := ⟨extend 1 b7685.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7687 : PLift (Upto 7687) := ⟨extend 1 b7686.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7688 : PLift (Upto 7688) := ⟨extend 1 b7687.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7689 : PLift (Upto 7689) := ⟨extend 1 b7688.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7690 : PLift (Upto 7690) := ⟨extend 1 b7689.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7691 : PLift (Upto 7691) := ⟨extend 1 b7690.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7692 : PLift (Upto 7692) := ⟨extend 1 b7691.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7693 : PLift (Upto 7693) := ⟨extend 1 b7692.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7694 : PLift (Upto 7694) := ⟨extend 1 b7693.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7695 : PLift (Upto 7695) := ⟨extend 1 b7694.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7696 : PLift (Upto 7696) := ⟨extend 1 b7695.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7697 : PLift (Upto 7697) := ⟨extend 1 b7696.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7698 : PLift (Upto 7698) := ⟨extend 1 b7697.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7699 : PLift (Upto 7699) := ⟨extend 1 b7698.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7700 : PLift (Upto 7700) := ⟨extend 1 b7699.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7701 : PLift (Upto 7701) := ⟨extend 1 b7700.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7702 : PLift (Upto 7702) := ⟨extend 1 b7701.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7703 : PLift (Upto 7703) := ⟨extend 1 b7702.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7704 : PLift (Upto 7704) := ⟨extend 1 b7703.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7705 : PLift (Upto 7705) := ⟨extend 1 b7704.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7706 : PLift (Upto 7706) := ⟨extend 1 b7705.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7707 : PLift (Upto 7707) := ⟨extend 1 b7706.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7708 : PLift (Upto 7708) := ⟨extend 1 b7707.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7709 : PLift (Upto 7709) := ⟨extend 1 b7708.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7710 : PLift (Upto 7710) := ⟨extend 1 b7709.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7711 : PLift (Upto 7711) := ⟨extend 1 b7710.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7712 : PLift (Upto 7712) := ⟨extend 1 b7711.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7713 : PLift (Upto 7713) := ⟨extend 1 b7712.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7714 : PLift (Upto 7714) := ⟨extend 1 b7713.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7715 : PLift (Upto 7715) := ⟨extend 1 b7714.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7716 : PLift (Upto 7716) := ⟨extend 1 b7715.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7717 : PLift (Upto 7717) := ⟨extend 1 b7716.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7718 : PLift (Upto 7718) := ⟨extend 1 b7717.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7719 : PLift (Upto 7719) := ⟨extend 1 b7718.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7720 : PLift (Upto 7720) := ⟨extend 1 b7719.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7721 : PLift (Upto 7721) := ⟨extend 1 b7720.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7722 : PLift (Upto 7722) := ⟨extend 1 b7721.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7723 : PLift (Upto 7723) := ⟨extend 1 b7722.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7724 : PLift (Upto 7724) := ⟨extend 1 b7723.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7725 : PLift (Upto 7725) := ⟨extend 1 b7724.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7726 : PLift (Upto 7726) := ⟨extend 1 b7725.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7727 : PLift (Upto 7727) := ⟨extend 1 b7726.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7728 : PLift (Upto 7728) := ⟨extend 1 b7727.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7729 : PLift (Upto 7729) := ⟨extend 1 b7728.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7730 : PLift (Upto 7730) := ⟨extend 1 b7729.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7731 : PLift (Upto 7731) := ⟨extend 1 b7730.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7732 : PLift (Upto 7732) := ⟨extend 1 b7731.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7733 : PLift (Upto 7733) := ⟨extend 1 b7732.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7734 : PLift (Upto 7734) := ⟨extend 1 b7733.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7735 : PLift (Upto 7735) := ⟨extend 1 b7734.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7736 : PLift (Upto 7736) := ⟨extend 1 b7735.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7737 : PLift (Upto 7737) := ⟨extend 1 b7736.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7738 : PLift (Upto 7738) := ⟨extend 1 b7737.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7739 : PLift (Upto 7739) := ⟨extend 1 b7738.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7740 : PLift (Upto 7740) := ⟨extend 1 b7739.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7741 : PLift (Upto 7741) := ⟨extend 1 b7740.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7742 : PLift (Upto 7742) := ⟨extend 1 b7741.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7743 : PLift (Upto 7743) := ⟨extend 1 b7742.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7744 : PLift (Upto 7744) := ⟨extend 1 b7743.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7745 : PLift (Upto 7745) := ⟨extend 1 b7744.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7746 : PLift (Upto 7746) := ⟨extend 1 b7745.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7747 : PLift (Upto 7747) := ⟨extend 1 b7746.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7748 : PLift (Upto 7748) := ⟨extend 1 b7747.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7749 : PLift (Upto 7749) := ⟨extend 1 b7748.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7750 : PLift (Upto 7750) := ⟨extend 1 b7749.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7751 : PLift (Upto 7751) := ⟨extend 1 b7750.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7752 : PLift (Upto 7752) := ⟨extend 1 b7751.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7753 : PLift (Upto 7753) := ⟨extend 1 b7752.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7754 : PLift (Upto 7754) := ⟨extend 1 b7753.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7755 : PLift (Upto 7755) := ⟨extend 1 b7754.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7756 : PLift (Upto 7756) := ⟨extend 1 b7755.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7757 : PLift (Upto 7757) := ⟨extend 1 b7756.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7758 : PLift (Upto 7758) := ⟨extend 1 b7757.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7759 : PLift (Upto 7759) := ⟨extend 1 b7758.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7760 : PLift (Upto 7760) := ⟨extend 1 b7759.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7761 : PLift (Upto 7761) := ⟨extend 1 b7760.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7762 : PLift (Upto 7762) := ⟨extend 1 b7761.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7763 : PLift (Upto 7763) := ⟨extend 1 b7762.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7764 : PLift (Upto 7764) := ⟨extend 1 b7763.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7765 : PLift (Upto 7765) := ⟨extend 1 b7764.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7766 : PLift (Upto 7766) := ⟨extend 1 b7765.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7767 : PLift (Upto 7767) := ⟨extend 1 b7766.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7768 : PLift (Upto 7768) := ⟨extend 1 b7767.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7769 : PLift (Upto 7769) := ⟨extend 1 b7768.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7770 : PLift (Upto 7770) := ⟨extend 1 b7769.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7771 : PLift (Upto 7771) := ⟨extend 1 b7770.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7772 : PLift (Upto 7772) := ⟨extend 1 b7771.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7773 : PLift (Upto 7773) := ⟨extend 1 b7772.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7774 : PLift (Upto 7774) := ⟨extend 1 b7773.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7775 : PLift (Upto 7775) := ⟨extend 1 b7774.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7776 : PLift (Upto 7776) := ⟨extend 1 b7775.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7777 : PLift (Upto 7777) := ⟨extend 1 b7776.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7778 : PLift (Upto 7778) := ⟨extend 1 b7777.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7779 : PLift (Upto 7779) := ⟨extend 1 b7778.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7780 : PLift (Upto 7780) := ⟨extend 1 b7779.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7781 : PLift (Upto 7781) := ⟨extend 1 b7780.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7782 : PLift (Upto 7782) := ⟨extend 1 b7781.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7783 : PLift (Upto 7783) := ⟨extend 1 b7782.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7784 : PLift (Upto 7784) := ⟨extend 1 b7783.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7785 : PLift (Upto 7785) := ⟨extend 1 b7784.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7786 : PLift (Upto 7786) := ⟨extend 1 b7785.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7787 : PLift (Upto 7787) := ⟨extend 1 b7786.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7788 : PLift (Upto 7788) := ⟨extend 1 b7787.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7789 : PLift (Upto 7789) := ⟨extend 1 b7788.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7790 : PLift (Upto 7790) := ⟨extend 1 b7789.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7791 : PLift (Upto 7791) := ⟨extend 1 b7790.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7792 : PLift (Upto 7792) := ⟨extend 1 b7791.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7793 : PLift (Upto 7793) := ⟨extend 1 b7792.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7794 : PLift (Upto 7794) := ⟨extend 1 b7793.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7795 : PLift (Upto 7795) := ⟨extend 1 b7794.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7796 : PLift (Upto 7796) := ⟨extend 1 b7795.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7797 : PLift (Upto 7797) := ⟨extend 1 b7796.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7798 : PLift (Upto 7798) := ⟨extend 1 b7797.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7799 : PLift (Upto 7799) := ⟨extend 1 b7798.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7800 : PLift (Upto 7800) := ⟨extend 1 b7799.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7801 : PLift (Upto 7801) := ⟨extend 1 b7800.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7802 : PLift (Upto 7802) := ⟨extend 1 b7801.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7803 : PLift (Upto 7803) := ⟨extend 1 b7802.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7804 : PLift (Upto 7804) := ⟨extend 1 b7803.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7805 : PLift (Upto 7805) := ⟨extend 1 b7804.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7806 : PLift (Upto 7806) := ⟨extend 1 b7805.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7807 : PLift (Upto 7807) := ⟨extend 1 b7806.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7808 : PLift (Upto 7808) := ⟨extend 1 b7807.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7809 : PLift (Upto 7809) := ⟨extend 1 b7808.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7810 : PLift (Upto 7810) := ⟨extend 1 b7809.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7811 : PLift (Upto 7811) := ⟨extend 1 b7810.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7812 : PLift (Upto 7812) := ⟨extend 1 b7811.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7813 : PLift (Upto 7813) := ⟨extend 1 b7812.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7814 : PLift (Upto 7814) := ⟨extend 1 b7813.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7815 : PLift (Upto 7815) := ⟨extend 1 b7814.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7816 : PLift (Upto 7816) := ⟨extend 1 b7815.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7817 : PLift (Upto 7817) := ⟨extend 1 b7816.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7818 : PLift (Upto 7818) := ⟨extend 1 b7817.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7819 : PLift (Upto 7819) := ⟨extend 1 b7818.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7820 : PLift (Upto 7820) := ⟨extend 1 b7819.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7821 : PLift (Upto 7821) := ⟨extend 1 b7820.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7822 : PLift (Upto 7822) := ⟨extend 1 b7821.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7823 : PLift (Upto 7823) := ⟨extend 1 b7822.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7824 : PLift (Upto 7824) := ⟨extend 1 b7823.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7825 : PLift (Upto 7825) := ⟨extend 1 b7824.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7826 : PLift (Upto 7826) := ⟨extend 1 b7825.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7827 : PLift (Upto 7827) := ⟨extend 1 b7826.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7828 : PLift (Upto 7828) := ⟨extend 1 b7827.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7829 : PLift (Upto 7829) := ⟨extend 1 b7828.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7830 : PLift (Upto 7830) := ⟨extend 1 b7829.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7831 : PLift (Upto 7831) := ⟨extend 1 b7830.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7832 : PLift (Upto 7832) := ⟨extend 1 b7831.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7833 : PLift (Upto 7833) := ⟨extend 1 b7832.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7834 : PLift (Upto 7834) := ⟨extend 1 b7833.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7835 : PLift (Upto 7835) := ⟨extend 1 b7834.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7836 : PLift (Upto 7836) := ⟨extend 1 b7835.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7837 : PLift (Upto 7837) := ⟨extend 1 b7836.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7838 : PLift (Upto 7838) := ⟨extend 1 b7837.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7839 : PLift (Upto 7839) := ⟨extend 1 b7838.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7840 : PLift (Upto 7840) := ⟨extend 1 b7839.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7841 : PLift (Upto 7841) := ⟨extend 1 b7840.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7842 : PLift (Upto 7842) := ⟨extend 1 b7841.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7843 : PLift (Upto 7843) := ⟨extend 1 b7842.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7844 : PLift (Upto 7844) := ⟨extend 1 b7843.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7845 : PLift (Upto 7845) := ⟨extend 1 b7844.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7846 : PLift (Upto 7846) := ⟨extend 1 b7845.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7847 : PLift (Upto 7847) := ⟨extend 1 b7846.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7848 : PLift (Upto 7848) := ⟨extend 1 b7847.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7849 : PLift (Upto 7849) := ⟨extend 1 b7848.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7850 : PLift (Upto 7850) := ⟨extend 1 b7849.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7851 : PLift (Upto 7851) := ⟨extend 1 b7850.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7852 : PLift (Upto 7852) := ⟨extend 1 b7851.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7853 : PLift (Upto 7853) := ⟨extend 1 b7852.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7854 : PLift (Upto 7854) := ⟨extend 1 b7853.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7855 : PLift (Upto 7855) := ⟨extend 1 b7854.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7856 : PLift (Upto 7856) := ⟨extend 1 b7855.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7857 : PLift (Upto 7857) := ⟨extend 1 b7856.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7858 : PLift (Upto 7858) := ⟨extend 1 b7857.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7859 : PLift (Upto 7859) := ⟨extend 1 b7858.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7860 : PLift (Upto 7860) := ⟨extend 1 b7859.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7861 : PLift (Upto 7861) := ⟨extend 1 b7860.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7862 : PLift (Upto 7862) := ⟨extend 1 b7861.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7863 : PLift (Upto 7863) := ⟨extend 1 b7862.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7864 : PLift (Upto 7864) := ⟨extend 1 b7863.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7865 : PLift (Upto 7865) := ⟨extend 1 b7864.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7866 : PLift (Upto 7866) := ⟨extend 1 b7865.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7867 : PLift (Upto 7867) := ⟨extend 1 b7866.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7868 : PLift (Upto 7868) := ⟨extend 1 b7867.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7869 : PLift (Upto 7869) := ⟨extend 1 b7868.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7870 : PLift (Upto 7870) := ⟨extend 1 b7869.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7871 : PLift (Upto 7871) := ⟨extend 1 b7870.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7872 : PLift (Upto 7872) := ⟨extend 1 b7871.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7873 : PLift (Upto 7873) := ⟨extend 1 b7872.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7874 : PLift (Upto 7874) := ⟨extend 1 b7873.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7875 : PLift (Upto 7875) := ⟨extend 1 b7874.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7876 : PLift (Upto 7876) := ⟨extend 1 b7875.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7877 : PLift (Upto 7877) := ⟨extend 1 b7876.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7878 : PLift (Upto 7878) := ⟨extend 1 b7877.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7879 : PLift (Upto 7879) := ⟨extend 1 b7878.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7880 : PLift (Upto 7880) := ⟨extend 1 b7879.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7881 : PLift (Upto 7881) := ⟨extend 1 b7880.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7882 : PLift (Upto 7882) := ⟨extend 1 b7881.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7883 : PLift (Upto 7883) := ⟨extend 1 b7882.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7884 : PLift (Upto 7884) := ⟨extend 1 b7883.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7885 : PLift (Upto 7885) := ⟨extend 1 b7884.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7886 : PLift (Upto 7886) := ⟨extend 1 b7885.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7887 : PLift (Upto 7887) := ⟨extend 1 b7886.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7888 : PLift (Upto 7888) := ⟨extend 1 b7887.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7889 : PLift (Upto 7889) := ⟨extend 1 b7888.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7890 : PLift (Upto 7890) := ⟨extend 1 b7889.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7891 : PLift (Upto 7891) := ⟨extend 1 b7890.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7892 : PLift (Upto 7892) := ⟨extend 1 b7891.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7893 : PLift (Upto 7893) := ⟨extend 1 b7892.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7894 : PLift (Upto 7894) := ⟨extend 1 b7893.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7895 : PLift (Upto 7895) := ⟨extend 1 b7894.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7896 : PLift (Upto 7896) := ⟨extend 1 b7895.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7897 : PLift (Upto 7897) := ⟨extend 1 b7896.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7898 : PLift (Upto 7898) := ⟨extend 1 b7897.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7899 : PLift (Upto 7899) := ⟨extend 1 b7898.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7900 : PLift (Upto 7900) := ⟨extend 1 b7899.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7901 : PLift (Upto 7901) := ⟨extend 1 b7900.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7902 : PLift (Upto 7902) := ⟨extend 1 b7901.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7903 : PLift (Upto 7903) := ⟨extend 1 b7902.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7904 : PLift (Upto 7904) := ⟨extend 1 b7903.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7905 : PLift (Upto 7905) := ⟨extend 1 b7904.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7906 : PLift (Upto 7906) := ⟨extend 1 b7905.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7907 : PLift (Upto 7907) := ⟨extend 1 b7906.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7908 : PLift (Upto 7908) := ⟨extend 1 b7907.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7909 : PLift (Upto 7909) := ⟨extend 1 b7908.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7910 : PLift (Upto 7910) := ⟨extend 1 b7909.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7911 : PLift (Upto 7911) := ⟨extend 1 b7910.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7912 : PLift (Upto 7912) := ⟨extend 1 b7911.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7913 : PLift (Upto 7913) := ⟨extend 1 b7912.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7914 : PLift (Upto 7914) := ⟨extend 1 b7913.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7915 : PLift (Upto 7915) := ⟨extend 1 b7914.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7916 : PLift (Upto 7916) := ⟨extend 1 b7915.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7917 : PLift (Upto 7917) := ⟨extend 1 b7916.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7918 : PLift (Upto 7918) := ⟨extend 1 b7917.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7919 : PLift (Upto 7919) := ⟨extend 1 b7918.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7920 : PLift (Upto 7920) := ⟨extend 1 b7919.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7921 : PLift (Upto 7921) := ⟨extend 1 b7920.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7922 : PLift (Upto 7922) := ⟨extend 1 b7921.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7923 : PLift (Upto 7923) := ⟨extend 1 b7922.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7924 : PLift (Upto 7924) := ⟨extend 1 b7923.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7925 : PLift (Upto 7925) := ⟨extend 1 b7924.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7926 : PLift (Upto 7926) := ⟨extend 1 b7925.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7927 : PLift (Upto 7927) := ⟨extend 1 b7926.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7928 : PLift (Upto 7928) := ⟨extend 1 b7927.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7929 : PLift (Upto 7929) := ⟨extend 1 b7928.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7930 : PLift (Upto 7930) := ⟨extend 1 b7929.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7931 : PLift (Upto 7931) := ⟨extend 1 b7930.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7932 : PLift (Upto 7932) := ⟨extend 1 b7931.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7933 : PLift (Upto 7933) := ⟨extend 1 b7932.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7934 : PLift (Upto 7934) := ⟨extend 1 b7933.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7935 : PLift (Upto 7935) := ⟨extend 1 b7934.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7936 : PLift (Upto 7936) := ⟨extend 1 b7935.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7937 : PLift (Upto 7937) := ⟨extend 1 b7936.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7938 : PLift (Upto 7938) := ⟨extend 1 b7937.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7939 : PLift (Upto 7939) := ⟨extend 1 b7938.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7940 : PLift (Upto 7940) := ⟨extend 1 b7939.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7941 : PLift (Upto 7941) := ⟨extend 1 b7940.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7942 : PLift (Upto 7942) := ⟨extend 1 b7941.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7943 : PLift (Upto 7943) := ⟨extend 1 b7942.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7944 : PLift (Upto 7944) := ⟨extend 1 b7943.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7945 : PLift (Upto 7945) := ⟨extend 1 b7944.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7946 : PLift (Upto 7946) := ⟨extend 1 b7945.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7947 : PLift (Upto 7947) := ⟨extend 1 b7946.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7948 : PLift (Upto 7948) := ⟨extend 1 b7947.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7949 : PLift (Upto 7949) := ⟨extend 1 b7948.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7950 : PLift (Upto 7950) := ⟨extend 1 b7949.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7951 : PLift (Upto 7951) := ⟨extend 1 b7950.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7952 : PLift (Upto 7952) := ⟨extend 1 b7951.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7953 : PLift (Upto 7953) := ⟨extend 1 b7952.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7954 : PLift (Upto 7954) := ⟨extend 1 b7953.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7955 : PLift (Upto 7955) := ⟨extend 1 b7954.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7956 : PLift (Upto 7956) := ⟨extend 1 b7955.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7957 : PLift (Upto 7957) := ⟨extend 1 b7956.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7958 : PLift (Upto 7958) := ⟨extend 1 b7957.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7959 : PLift (Upto 7959) := ⟨extend 1 b7958.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7960 : PLift (Upto 7960) := ⟨extend 1 b7959.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7961 : PLift (Upto 7961) := ⟨extend 1 b7960.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7962 : PLift (Upto 7962) := ⟨extend 1 b7961.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7963 : PLift (Upto 7963) := ⟨extend 1 b7962.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7964 : PLift (Upto 7964) := ⟨extend 1 b7963.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7965 : PLift (Upto 7965) := ⟨extend 1 b7964.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7966 : PLift (Upto 7966) := ⟨extend 1 b7965.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7967 : PLift (Upto 7967) := ⟨extend 1 b7966.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7968 : PLift (Upto 7968) := ⟨extend 1 b7967.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7969 : PLift (Upto 7969) := ⟨extend 1 b7968.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7970 : PLift (Upto 7970) := ⟨extend 1 b7969.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7971 : PLift (Upto 7971) := ⟨extend 1 b7970.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7972 : PLift (Upto 7972) := ⟨extend 1 b7971.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7973 : PLift (Upto 7973) := ⟨extend 1 b7972.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7974 : PLift (Upto 7974) := ⟨extend 1 b7973.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7975 : PLift (Upto 7975) := ⟨extend 1 b7974.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7976 : PLift (Upto 7976) := ⟨extend 1 b7975.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7977 : PLift (Upto 7977) := ⟨extend 1 b7976.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7978 : PLift (Upto 7978) := ⟨extend 1 b7977.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7979 : PLift (Upto 7979) := ⟨extend 1 b7978.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7980 : PLift (Upto 7980) := ⟨extend 1 b7979.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7981 : PLift (Upto 7981) := ⟨extend 1 b7980.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7982 : PLift (Upto 7982) := ⟨extend 1 b7981.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7983 : PLift (Upto 7983) := ⟨extend 1 b7982.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7984 : PLift (Upto 7984) := ⟨extend 1 b7983.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7985 : PLift (Upto 7985) := ⟨extend 1 b7984.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7986 : PLift (Upto 7986) := ⟨extend 1 b7985.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7987 : PLift (Upto 7987) := ⟨extend 1 b7986.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7988 : PLift (Upto 7988) := ⟨extend 1 b7987.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7989 : PLift (Upto 7989) := ⟨extend 1 b7988.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7990 : PLift (Upto 7990) := ⟨extend 1 b7989.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7991 : PLift (Upto 7991) := ⟨extend 1 b7990.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7992 : PLift (Upto 7992) := ⟨extend 1 b7991.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7993 : PLift (Upto 7993) := ⟨extend 1 b7992.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7994 : PLift (Upto 7994) := ⟨extend 1 b7993.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7995 : PLift (Upto 7995) := ⟨extend 1 b7994.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7996 : PLift (Upto 7996) := ⟨extend 1 b7995.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7997 : PLift (Upto 7997) := ⟨extend 1 b7996.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7998 : PLift (Upto 7998) := ⟨extend 1 b7997.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b7999 : PLift (Upto 7999) := ⟨extend 1 b7998.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8000 : PLift (Upto 8000) := ⟨extend 1 b7999.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8001 : PLift (Upto 8001) := ⟨extend 1 b8000.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8002 : PLift (Upto 8002) := ⟨extend 1 b8001.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8003 : PLift (Upto 8003) := ⟨extend 1 b8002.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8004 : PLift (Upto 8004) := ⟨extend 1 b8003.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8005 : PLift (Upto 8005) := ⟨extend 1 b8004.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8006 : PLift (Upto 8006) := ⟨extend 1 b8005.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8007 : PLift (Upto 8007) := ⟨extend 1 b8006.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8008 : PLift (Upto 8008) := ⟨extend 1 b8007.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8009 : PLift (Upto 8009) := ⟨extend 1 b8008.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8010 : PLift (Upto 8010) := ⟨extend 1 b8009.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8011 : PLift (Upto 8011) := ⟨extend 1 b8010.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8012 : PLift (Upto 8012) := ⟨extend 1 b8011.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8013 : PLift (Upto 8013) := ⟨extend 1 b8012.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8014 : PLift (Upto 8014) := ⟨extend 1 b8013.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8015 : PLift (Upto 8015) := ⟨extend 1 b8014.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8016 : PLift (Upto 8016) := ⟨extend 1 b8015.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8017 : PLift (Upto 8017) := ⟨extend 1 b8016.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8018 : PLift (Upto 8018) := ⟨extend 1 b8017.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8019 : PLift (Upto 8019) := ⟨extend 1 b8018.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8020 : PLift (Upto 8020) := ⟨extend 1 b8019.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8021 : PLift (Upto 8021) := ⟨extend 1 b8020.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8022 : PLift (Upto 8022) := ⟨extend 1 b8021.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8023 : PLift (Upto 8023) := ⟨extend 1 b8022.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8024 : PLift (Upto 8024) := ⟨extend 1 b8023.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8025 : PLift (Upto 8025) := ⟨extend 1 b8024.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8026 : PLift (Upto 8026) := ⟨extend 1 b8025.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8027 : PLift (Upto 8027) := ⟨extend 1 b8026.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8028 : PLift (Upto 8028) := ⟨extend 1 b8027.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8029 : PLift (Upto 8029) := ⟨extend 1 b8028.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8030 : PLift (Upto 8030) := ⟨extend 1 b8029.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8031 : PLift (Upto 8031) := ⟨extend 1 b8030.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8032 : PLift (Upto 8032) := ⟨extend 1 b8031.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8033 : PLift (Upto 8033) := ⟨extend 1 b8032.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8034 : PLift (Upto 8034) := ⟨extend 1 b8033.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8035 : PLift (Upto 8035) := ⟨extend 1 b8034.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8036 : PLift (Upto 8036) := ⟨extend 1 b8035.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8037 : PLift (Upto 8037) := ⟨extend 1 b8036.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8038 : PLift (Upto 8038) := ⟨extend 1 b8037.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8039 : PLift (Upto 8039) := ⟨extend 1 b8038.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8040 : PLift (Upto 8040) := ⟨extend 1 b8039.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8041 : PLift (Upto 8041) := ⟨extend 1 b8040.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8042 : PLift (Upto 8042) := ⟨extend 1 b8041.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8043 : PLift (Upto 8043) := ⟨extend 1 b8042.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8044 : PLift (Upto 8044) := ⟨extend 1 b8043.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8045 : PLift (Upto 8045) := ⟨extend 1 b8044.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8046 : PLift (Upto 8046) := ⟨extend 1 b8045.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8047 : PLift (Upto 8047) := ⟨extend 1 b8046.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8048 : PLift (Upto 8048) := ⟨extend 1 b8047.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8049 : PLift (Upto 8049) := ⟨extend 1 b8048.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8050 : PLift (Upto 8050) := ⟨extend 1 b8049.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8051 : PLift (Upto 8051) := ⟨extend 1 b8050.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8052 : PLift (Upto 8052) := ⟨extend 1 b8051.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8053 : PLift (Upto 8053) := ⟨extend 1 b8052.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8054 : PLift (Upto 8054) := ⟨extend 1 b8053.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8055 : PLift (Upto 8055) := ⟨extend 1 b8054.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8056 : PLift (Upto 8056) := ⟨extend 1 b8055.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8057 : PLift (Upto 8057) := ⟨extend 1 b8056.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8058 : PLift (Upto 8058) := ⟨extend 1 b8057.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8059 : PLift (Upto 8059) := ⟨extend 1 b8058.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8060 : PLift (Upto 8060) := ⟨extend 1 b8059.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8061 : PLift (Upto 8061) := ⟨extend 1 b8060.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8062 : PLift (Upto 8062) := ⟨extend 1 b8061.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8063 : PLift (Upto 8063) := ⟨extend 1 b8062.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8064 : PLift (Upto 8064) := ⟨extend 1 b8063.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8065 : PLift (Upto 8065) := ⟨extend 1 b8064.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8066 : PLift (Upto 8066) := ⟨extend 1 b8065.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8067 : PLift (Upto 8067) := ⟨extend 1 b8066.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8068 : PLift (Upto 8068) := ⟨extend 1 b8067.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8069 : PLift (Upto 8069) := ⟨extend 1 b8068.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8070 : PLift (Upto 8070) := ⟨extend 1 b8069.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8071 : PLift (Upto 8071) := ⟨extend 1 b8070.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8072 : PLift (Upto 8072) := ⟨extend 1 b8071.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8073 : PLift (Upto 8073) := ⟨extend 1 b8072.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8074 : PLift (Upto 8074) := ⟨extend 1 b8073.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8075 : PLift (Upto 8075) := ⟨extend 1 b8074.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8076 : PLift (Upto 8076) := ⟨extend 1 b8075.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8077 : PLift (Upto 8077) := ⟨extend 1 b8076.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8078 : PLift (Upto 8078) := ⟨extend 1 b8077.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8079 : PLift (Upto 8079) := ⟨extend 1 b8078.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8080 : PLift (Upto 8080) := ⟨extend 1 b8079.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8081 : PLift (Upto 8081) := ⟨extend 1 b8080.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8082 : PLift (Upto 8082) := ⟨extend 1 b8081.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8083 : PLift (Upto 8083) := ⟨extend 1 b8082.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8084 : PLift (Upto 8084) := ⟨extend 1 b8083.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8085 : PLift (Upto 8085) := ⟨extend 1 b8084.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8086 : PLift (Upto 8086) := ⟨extend 1 b8085.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8087 : PLift (Upto 8087) := ⟨extend 1 b8086.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8088 : PLift (Upto 8088) := ⟨extend 1 b8087.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8089 : PLift (Upto 8089) := ⟨extend 1 b8088.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8090 : PLift (Upto 8090) := ⟨extend 1 b8089.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8091 : PLift (Upto 8091) := ⟨extend 1 b8090.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8092 : PLift (Upto 8092) := ⟨extend 1 b8091.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8093 : PLift (Upto 8093) := ⟨extend 1 b8092.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8094 : PLift (Upto 8094) := ⟨extend 1 b8093.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8095 : PLift (Upto 8095) := ⟨extend 1 b8094.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8096 : PLift (Upto 8096) := ⟨extend 1 b8095.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8097 : PLift (Upto 8097) := ⟨extend 1 b8096.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8098 : PLift (Upto 8098) := ⟨extend 1 b8097.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8099 : PLift (Upto 8099) := ⟨extend 1 b8098.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8100 : PLift (Upto 8100) := ⟨extend 1 b8099.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8101 : PLift (Upto 8101) := ⟨extend 1 b8100.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8102 : PLift (Upto 8102) := ⟨extend 1 b8101.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8103 : PLift (Upto 8103) := ⟨extend 1 b8102.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8104 : PLift (Upto 8104) := ⟨extend 1 b8103.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8105 : PLift (Upto 8105) := ⟨extend 1 b8104.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8106 : PLift (Upto 8106) := ⟨extend 1 b8105.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8107 : PLift (Upto 8107) := ⟨extend 1 b8106.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8108 : PLift (Upto 8108) := ⟨extend 1 b8107.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8109 : PLift (Upto 8109) := ⟨extend 1 b8108.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8110 : PLift (Upto 8110) := ⟨extend 1 b8109.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8111 : PLift (Upto 8111) := ⟨extend 1 b8110.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8112 : PLift (Upto 8112) := ⟨extend 1 b8111.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8113 : PLift (Upto 8113) := ⟨extend 1 b8112.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8114 : PLift (Upto 8114) := ⟨extend 1 b8113.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8115 : PLift (Upto 8115) := ⟨extend 1 b8114.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8116 : PLift (Upto 8116) := ⟨extend 1 b8115.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8117 : PLift (Upto 8117) := ⟨extend 1 b8116.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8118 : PLift (Upto 8118) := ⟨extend 1 b8117.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8119 : PLift (Upto 8119) := ⟨extend 1 b8118.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8120 : PLift (Upto 8120) := ⟨extend 1 b8119.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8121 : PLift (Upto 8121) := ⟨extend 1 b8120.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8122 : PLift (Upto 8122) := ⟨extend 1 b8121.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8123 : PLift (Upto 8123) := ⟨extend 1 b8122.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8124 : PLift (Upto 8124) := ⟨extend 1 b8123.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8125 : PLift (Upto 8125) := ⟨extend 1 b8124.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8126 : PLift (Upto 8126) := ⟨extend 1 b8125.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8127 : PLift (Upto 8127) := ⟨extend 1 b8126.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8128 : PLift (Upto 8128) := ⟨extend 1 b8127.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8129 : PLift (Upto 8129) := ⟨extend 1 b8128.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8130 : PLift (Upto 8130) := ⟨extend 1 b8129.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8131 : PLift (Upto 8131) := ⟨extend 1 b8130.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8132 : PLift (Upto 8132) := ⟨extend 1 b8131.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8133 : PLift (Upto 8133) := ⟨extend 1 b8132.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8134 : PLift (Upto 8134) := ⟨extend 1 b8133.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8135 : PLift (Upto 8135) := ⟨extend 1 b8134.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8136 : PLift (Upto 8136) := ⟨extend 1 b8135.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8137 : PLift (Upto 8137) := ⟨extend 1 b8136.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8138 : PLift (Upto 8138) := ⟨extend 1 b8137.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8139 : PLift (Upto 8139) := ⟨extend 1 b8138.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8140 : PLift (Upto 8140) := ⟨extend 1 b8139.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8141 : PLift (Upto 8141) := ⟨extend 1 b8140.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8142 : PLift (Upto 8142) := ⟨extend 1 b8141.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8143 : PLift (Upto 8143) := ⟨extend 1 b8142.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8144 : PLift (Upto 8144) := ⟨extend 1 b8143.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8145 : PLift (Upto 8145) := ⟨extend 1 b8144.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8146 : PLift (Upto 8146) := ⟨extend 1 b8145.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8147 : PLift (Upto 8147) := ⟨extend 1 b8146.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8148 : PLift (Upto 8148) := ⟨extend 1 b8147.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8149 : PLift (Upto 8149) := ⟨extend 1 b8148.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8150 : PLift (Upto 8150) := ⟨extend 1 b8149.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8151 : PLift (Upto 8151) := ⟨extend 1 b8150.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8152 : PLift (Upto 8152) := ⟨extend 1 b8151.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8153 : PLift (Upto 8153) := ⟨extend 1 b8152.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8154 : PLift (Upto 8154) := ⟨extend 1 b8153.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8155 : PLift (Upto 8155) := ⟨extend 1 b8154.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8156 : PLift (Upto 8156) := ⟨extend 1 b8155.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8157 : PLift (Upto 8157) := ⟨extend 1 b8156.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8158 : PLift (Upto 8158) := ⟨extend 1 b8157.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8159 : PLift (Upto 8159) := ⟨extend 1 b8158.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8160 : PLift (Upto 8160) := ⟨extend 1 b8159.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8161 : PLift (Upto 8161) := ⟨extend 1 b8160.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8162 : PLift (Upto 8162) := ⟨extend 1 b8161.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8163 : PLift (Upto 8163) := ⟨extend 1 b8162.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8164 : PLift (Upto 8164) := ⟨extend 1 b8163.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8165 : PLift (Upto 8165) := ⟨extend 1 b8164.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8166 : PLift (Upto 8166) := ⟨extend 1 b8165.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8167 : PLift (Upto 8167) := ⟨extend 1 b8166.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8168 : PLift (Upto 8168) := ⟨extend 1 b8167.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8169 : PLift (Upto 8169) := ⟨extend 1 b8168.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8170 : PLift (Upto 8170) := ⟨extend 1 b8169.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8171 : PLift (Upto 8171) := ⟨extend 1 b8170.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8172 : PLift (Upto 8172) := ⟨extend 1 b8171.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8173 : PLift (Upto 8173) := ⟨extend 1 b8172.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8174 : PLift (Upto 8174) := ⟨extend 1 b8173.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8175 : PLift (Upto 8175) := ⟨extend 1 b8174.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8176 : PLift (Upto 8176) := ⟨extend 1 b8175.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8177 : PLift (Upto 8177) := ⟨extend 1 b8176.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8178 : PLift (Upto 8178) := ⟨extend 1 b8177.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8179 : PLift (Upto 8179) := ⟨extend 1 b8178.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8180 : PLift (Upto 8180) := ⟨extend 1 b8179.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8181 : PLift (Upto 8181) := ⟨extend 1 b8180.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8182 : PLift (Upto 8182) := ⟨extend 1 b8181.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8183 : PLift (Upto 8183) := ⟨extend 1 b8182.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8184 : PLift (Upto 8184) := ⟨extend 1 b8183.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8185 : PLift (Upto 8185) := ⟨extend 1 b8184.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8186 : PLift (Upto 8186) := ⟨extend 1 b8185.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8187 : PLift (Upto 8187) := ⟨extend 1 b8186.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8188 : PLift (Upto 8188) := ⟨extend 1 b8187.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8189 : PLift (Upto 8189) := ⟨extend 1 b8188.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8190 : PLift (Upto 8190) := ⟨extend 1 b8189.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8191 : PLift (Upto 8191) := ⟨extend 1 b8190.down (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def b8192 : PLift (Upto 8192) := ⟨extend 1 b8191.down (by decide +kernel)⟩

/-- The problem itself in this range: `A(k) > 0` for `4096 ≤ k < 8192`. -/
theorem A_pos_range {k : ℕ} (hk : 4096 ≤ k) (hk2 : k < 8192) :
    0 < OMA.S_theta_sum_odd_part_positive_for_every_modulus.A k := by
  have h : ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * OMA.S_theta_sum_odd_part_positive_for_every_modulus.A k := by
    rw [OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.A_def]
    exact b8192.down k hk hk2
  have hge := OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.first_order_ge
    (show 2 ≤ k by omega)
  have hk0 : (2 : ℤ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  linarith

end ThetaFinite

theorem OMA.solution : OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3_H2_R1.H1 := by
  intro k hk1 hk2
  exact ThetaFinite.b8192.down k hk1 hk2
