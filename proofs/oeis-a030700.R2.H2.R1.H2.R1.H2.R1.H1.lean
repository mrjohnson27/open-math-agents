import OMAReductions.R_oeis_a030700_R2_H2_R1_H2_R1_H2_R1
-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A030700; statement by @Nealanio.
-- @SultanovIlnur's proof of oeis-a030700.R2.H2.R1.H2.R1.H1 uses
-- residues in successive chunks through exponent 100000. We use
-- the same recurrence with an audited table for four-digit words.

/-!
# Locating zeros in powers of three
Positions are numbered from the right, starting with zero.
The search runs on the exact residue and the proof separately checks
that a position is within the displayed number. The width is allowed
to end in two more digits after all the four-digit words.
-/

namespace ThreeZeros

-- The bit at index x is set if the four digits of x, left-padded
-- with zeros to length four, include a zero. Audit every set bit.
def zeroTable : ℕ := 0x401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007ff00401004010040100401007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def audit : ℕ → Bool
  | 0 => true
  | i + 1 =>
    ((zeroTable >>> i) &&& 1 == 0 ||
     i % 10 == 0 || i / 10 % 10 == 0 || i / 100 % 10 == 0 || i / 1000 % 10 == 0) && audit i

set_option maxRecDepth 22000 in
theorem audited : audit 10000 = true := by decide +kernel

theorem table_of_audit {c : ℕ} (hc : audit c = true) : ∀ x < c,
    (zeroTable >>> x) &&& 1 ≠ 0 → ∃ j < 4, x / 10 ^ j % 10 = 0 := by
  induction c with
  | zero => intro x hx; omega
  | succ c ih =>
    intro x hx hb
    rw [audit,Bool.and_eq_true] at hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with lt | rfl
    · exact ih hc.2 x lt hb
    rcases hc with ⟨h,_⟩
    simp only [Bool.or_eq_true, beq_iff_eq, hb, false_or] at h
    rcases h with ((h|h)|h)|h
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩

theorem table_sound : ∀ x < 10000, (zeroTable >>> x) &&& 1 ≠ 0 →
    ∃ j < 4, x / 10 ^ j % 10 = 0 := table_of_audit audited


def scan (two : Bool) : ℕ → ℕ → Bool
  | r, 0 => two && (r % 10 == 0 || r / 10 % 10 == 0)
  | r, j+1 =>
    match (zeroTable >>> (r % 10000)) &&& 1 with
    | 0 => scan two (r / 10000) j
    | _ + 1 => true

def width (two : Bool) (w : ℕ) : ℕ := 4*w + if two then 2 else 0

theorem lift_digit {r d j : ℕ} (hj : j < d)
    (h : (r % 10^d) / 10^j % 10 = 0) : r / 10^j % 10 = 0 := by
  have dvd : 10^j * 10 ∣ 10^d := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 hj
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self]
  exact h

theorem scan_sound (two : Bool) : ∀ w r, scan two r w = true →
    ∃ j < width two w, r / 10^j % 10 = 0 := by
  intro w
  induction w with
  | zero =>
    intro r h
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h | h⟩ := h
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by simpa using h⟩
  | succ w ih =>
    intro r h
    simp only [scan] at h
    split at h
    · obtain ⟨j,hj,he⟩ := ih (r/10000) h
      refine ⟨4+j, by unfold width at *; omega, ?_⟩
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      exact he
    · rename_i k hk
      obtain ⟨j,hj,he⟩ :=
        table_sound _ (Nat.mod_lt r (show 0 < 10000 by decide)) (by omega)
      exact ⟨j, by unfold width; omega, lift_digit hj he⟩

def check (two : Bool) (w : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r, c+1 =>
    match scan two r w with
    | true => check two w ((r * 3) % 10^(width two w)) c
    | false => false

theorem check_sound (two : Bool) (w : ℕ) :
    ∀ c b, check two w (3^b % 10^(width two w)) c = true →
    ∀ k < c, ∃ j < width two w, 3^(b+k) / 10^j % 10 = 0 := by
  intro c
  induction c with
  | zero => intro b _ k hk; omega
  | succ c ih =>
    intro b h k hk
    simp only [check] at h
    split at h
    · rename_i hzero
      cases k with
      | zero =>
        obtain ⟨j,hj,hd⟩ := scan_sound _ _ _ hzero
        exact ⟨j,hj,lift_digit hj hd⟩
      | succ k =>
        rw [Nat.mod_mul_mod, ← pow_succ] at h
        rw [show b+k.succ = b+1+k by omega]
        exact ih (b+1) h k (by omega)
    · contradiction

def batchSize : ℕ := 10000

def witness (two : Bool) (w b : ℕ) : Bool :=
  check two w (3^(500 + batchSize*b) % 10^(width two w)) batchSize

def Done (two : Bool) (w c : ℕ) : Prop :=
  ∀ b < c, witness two w b = true

noncomputable def beginChecks (two : Bool) (w : ℕ) : PLift (Done two w 0) :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

noncomputable def extendChecks {two : Bool} {w c : ℕ} (a : PLift (Done two w c))
    (b : witness two w c = true) : PLift (Done two w (c+1)) := by
  constructor
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact a.down i h
  · exact b

theorem located {two : Bool} {w c : ℕ} (a : PLift (Done two w c)) (n : ℕ)
    (hl : 500 ≤ n) (hu : n < 500 + batchSize*c) :
    ∃ j < width two w, 3^n / 10^j % 10 = 0 := by
  have hs : 0 < batchSize := by decide
  have hd : (n-500)/batchSize < c := by
    rw [Nat.div_lt_iff_lt_mul hs, Nat.mul_comm]
    omega
  have hit := check_sound two w batchSize (500+batchSize*((n-500)/batchSize))
    (a.down _ hd) _ (Nat.mod_lt (n-500) hs)
  rw [add_assoc, add_comm (batchSize * _), Nat.mod_add_div, Nat.add_sub_of_le hl] at hit
  exact hit

theorem digit_mem (x j : ℕ) (hj : 10^j ≤ x) : x / 10^j % 10 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    have hx : x ≠ 0 := by rw [pow_zero] at hj; omega
    rw [Nat.digits_eq_cons_digits_div (by decide) hx, pow_zero, Nat.div_one]
    exact List.mem_cons_self
  | succ j ih =>
    have hx : x ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hj)
    rw [Nat.digits_eq_cons_digits_div (by decide) hx, pow_succ', ← Nat.div_div_eq_div_mul]
    apply List.mem_cons_of_mem
    exact ih _ ((Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [pow_succ] at hj))

theorem in_display (n j : ℕ) (h : 3*j ≤ n) : 10^j ≤ 3^n := by
  calc
    10^j ≤ (3^3)^j := Nat.pow_le_pow_left (by decide) j
    _ = 3^(3*j) := (pow_mul _ _ _).symm
    _ ≤ 3^n := Nat.pow_le_pow_right (by decide) h

def initial : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68]

-- At small exponents we stop when the entire quotient is zero.
def early : ℕ → ℕ → Bool
  | _, 0 => false
  | r, j+1 => r != 0 && (r % 10 == 0 || early (r / 10) j)

theorem early_sound : ∀ j r, early r j = true →
    ∃ i < j, 10^i ≤ r ∧ r / 10^i % 10 = 0 := by
  intro j
  induction j with
  | zero => intro r h; contradiction
  | succ j ih =>
    intro r h
    simp only [early, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h0,h1|h1⟩ := h
    · exact ⟨0, by omega, by rw [pow_zero]; omega, by simpa using h1⟩
    obtain ⟨i,hi,hr,hd⟩ := ih _ h1
    exact ⟨i+1, by omega, by rw [pow_succ]; exact (Nat.le_div_iff_mul_le (by decide)).mp hr,
      by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hd⟩

theorem early_iff (f r : ℕ) (hr : r < 10^f) :
    early r f = true ↔ 0 ∈ Nat.digits 10 r := by
  induction f generalizing r with
  | zero =>
    have hz : r = 0 := by simp at hr; exact hr
    simp [hz,early]
  | succ f ih =>
    by_cases hz : r = 0
    · simp [hz,early]
    have hr' : r/10 < 10^f :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at hr)
    rw [Nat.digits_eq_cons_digits_div (by decide) hz]
    simp only [early,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,
      beq_iff_eq,List.mem_cons,ih _ hr']
    exact ⟨fun h => h.2.imp Eq.symm id, fun h => ⟨hz,h.imp Eq.symm id⟩⟩

theorem small : ∀ n < 69, (0 ∉ Nat.digits 10 (3^n) ↔ n ∈ initial) := by
  have ok : ∀ n < 69, (early (3^n) 69 ≠ true ↔ n ∈ initial) := by decide +kernel
  intro n hn
  have hlt : 3^n < 10^69 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) _) (Nat.pow_lt_pow_right (by decide) hn)
  rw [← early_iff 69 _ hlt]
  exact ok n hn

theorem preludeZeros : ∀ n < 500, 68 < n →
    ∃ j < 144, 10^j ≤ 3^n ∧ 3^n / 10^j % 10 = 0 := by
  have ok : ∀ n < 500, 68 < n → early (3^n) 144 = true := by decide +kernel
  intro n hn hl
  exact early_sound _ _ (ok n hn hl)


theorem listed (n : ℕ) (h : n ∈ initial) : n ≤ 68 := by
  simp [initial] at h
  omega


/-- Lifting one digit of precision for the period. -/
theorem step_period (x : ℕ) (m : ℕ) :
    ∃ z : ℕ, (1+x)^m = 1 + m*x + z*x^2 := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    rcases ih with ⟨z,h⟩
    exact ⟨m+z*(1+x), by rw [pow_succ,h]; ring⟩

theorem three_period (d : ℕ) :
    ∃ v : ℕ, 3^(500 * 10^d) = 1 + v * 10^(4+d) := by
  induction d with
  | zero =>
    refine ⟨3^500/10^4, ?_⟩
    decide +kernel
  | succ d ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨z,hz⟩ := step_period (v*10^(4+d)) 10
    refine ⟨v + z*v^2*10^(3+d), ?_⟩
    rw [pow_succ 10 d, ← mul_assoc, pow_mul, hv, hz]
    simp only [pow_add, pow_one]
    ring

theorem add_period (d n k : ℕ) :
    3^(n + k * (500 * 10^d)) ≡ 3^n [MOD 10^(4+d)] := by
  obtain ⟨v,hv⟩ := three_period d
  have h : 3^(500 * 10^d) ≡ 1 [MOD 10^(4+d)] := by
    rw [hv]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl 1)
  rw [pow_add (3:ℕ) n, Nat.mul_comm k, pow_mul]
  simpa using (h.pow k).mul_left (3^n)

theorem periodic_digit (d n k j : ℕ) (hj : j < 4+d) :
    3^(n+k*(500*10^d)) / 10^j % 10 = 3^n / 10^j % 10 := by
  have h : 10^j * 10 ∣ 10^(4+d) := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 hj
  have he := (add_period d n k).of_dvd h
  rw [← Nat.mod_mul_right_div_self, show _ % _ = _ % _ from he, Nat.mod_mul_right_div_self]



set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_1 : PLift (Done false 36 1) :=
  extendChecks (beginChecks false 36) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_2 : PLift (Done false 36 2) :=
  extendChecks checked_1 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_3 : PLift (Done false 36 3) :=
  extendChecks checked_2 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_4 : PLift (Done false 36 4) :=
  extendChecks checked_3 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_5 : PLift (Done false 36 5) :=
  extendChecks checked_4 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_6 : PLift (Done false 36 6) :=
  extendChecks checked_5 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_7 : PLift (Done false 36 7) :=
  extendChecks checked_6 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_8 : PLift (Done false 36 8) :=
  extendChecks checked_7 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_9 : PLift (Done false 36 9) :=
  extendChecks checked_8 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_10 : PLift (Done false 36 10) :=
  extendChecks checked_9 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_11 : PLift (Done false 36 11) :=
  extendChecks checked_10 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_12 : PLift (Done false 36 12) :=
  extendChecks checked_11 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_13 : PLift (Done false 36 13) :=
  extendChecks checked_12 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_14 : PLift (Done false 36 14) :=
  extendChecks checked_13 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_15 : PLift (Done false 36 15) :=
  extendChecks checked_14 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_16 : PLift (Done false 36 16) :=
  extendChecks checked_15 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_17 : PLift (Done false 36 17) :=
  extendChecks checked_16 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_18 : PLift (Done false 36 18) :=
  extendChecks checked_17 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_19 : PLift (Done false 36 19) :=
  extendChecks checked_18 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_20 : PLift (Done false 36 20) :=
  extendChecks checked_19 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_21 : PLift (Done false 36 21) :=
  extendChecks checked_20 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_22 : PLift (Done false 36 22) :=
  extendChecks checked_21 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_23 : PLift (Done false 36 23) :=
  extendChecks checked_22 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_24 : PLift (Done false 36 24) :=
  extendChecks checked_23 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_25 : PLift (Done false 36 25) :=
  extendChecks checked_24 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_26 : PLift (Done false 36 26) :=
  extendChecks checked_25 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_27 : PLift (Done false 36 27) :=
  extendChecks checked_26 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_28 : PLift (Done false 36 28) :=
  extendChecks checked_27 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_29 : PLift (Done false 36 29) :=
  extendChecks checked_28 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_30 : PLift (Done false 36 30) :=
  extendChecks checked_29 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_31 : PLift (Done false 36 31) :=
  extendChecks checked_30 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_32 : PLift (Done false 36 32) :=
  extendChecks checked_31 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_33 : PLift (Done false 36 33) :=
  extendChecks checked_32 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_34 : PLift (Done false 36 34) :=
  extendChecks checked_33 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_35 : PLift (Done false 36 35) :=
  extendChecks checked_34 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_36 : PLift (Done false 36 36) :=
  extendChecks checked_35 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_37 : PLift (Done false 36 37) :=
  extendChecks checked_36 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_38 : PLift (Done false 36 38) :=
  extendChecks checked_37 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_39 : PLift (Done false 36 39) :=
  extendChecks checked_38 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_40 : PLift (Done false 36 40) :=
  extendChecks checked_39 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_41 : PLift (Done false 36 41) :=
  extendChecks checked_40 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_42 : PLift (Done false 36 42) :=
  extendChecks checked_41 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_43 : PLift (Done false 36 43) :=
  extendChecks checked_42 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_44 : PLift (Done false 36 44) :=
  extendChecks checked_43 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_45 : PLift (Done false 36 45) :=
  extendChecks checked_44 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_46 : PLift (Done false 36 46) :=
  extendChecks checked_45 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_47 : PLift (Done false 36 47) :=
  extendChecks checked_46 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_48 : PLift (Done false 36 48) :=
  extendChecks checked_47 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_49 : PLift (Done false 36 49) :=
  extendChecks checked_48 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_50 : PLift (Done false 36 50) :=
  extendChecks checked_49 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_51 : PLift (Done false 36 51) :=
  extendChecks checked_50 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_52 : PLift (Done false 36 52) :=
  extendChecks checked_51 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_53 : PLift (Done false 36 53) :=
  extendChecks checked_52 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_54 : PLift (Done false 36 54) :=
  extendChecks checked_53 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_55 : PLift (Done false 36 55) :=
  extendChecks checked_54 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_56 : PLift (Done false 36 56) :=
  extendChecks checked_55 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_57 : PLift (Done false 36 57) :=
  extendChecks checked_56 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_58 : PLift (Done false 36 58) :=
  extendChecks checked_57 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_59 : PLift (Done false 36 59) :=
  extendChecks checked_58 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_60 : PLift (Done false 36 60) :=
  extendChecks checked_59 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_61 : PLift (Done false 36 61) :=
  extendChecks checked_60 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_62 : PLift (Done false 36 62) :=
  extendChecks checked_61 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_63 : PLift (Done false 36 63) :=
  extendChecks checked_62 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_64 : PLift (Done false 36 64) :=
  extendChecks checked_63 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_65 : PLift (Done false 36 65) :=
  extendChecks checked_64 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_66 : PLift (Done false 36 66) :=
  extendChecks checked_65 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_67 : PLift (Done false 36 67) :=
  extendChecks checked_66 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_68 : PLift (Done false 36 68) :=
  extendChecks checked_67 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_69 : PLift (Done false 36 69) :=
  extendChecks checked_68 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_70 : PLift (Done false 36 70) :=
  extendChecks checked_69 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_71 : PLift (Done false 36 71) :=
  extendChecks checked_70 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_72 : PLift (Done false 36 72) :=
  extendChecks checked_71 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_73 : PLift (Done false 36 73) :=
  extendChecks checked_72 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_74 : PLift (Done false 36 74) :=
  extendChecks checked_73 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_75 : PLift (Done false 36 75) :=
  extendChecks checked_74 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_76 : PLift (Done false 36 76) :=
  extendChecks checked_75 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_77 : PLift (Done false 36 77) :=
  extendChecks checked_76 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_78 : PLift (Done false 36 78) :=
  extendChecks checked_77 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_79 : PLift (Done false 36 79) :=
  extendChecks checked_78 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_80 : PLift (Done false 36 80) :=
  extendChecks checked_79 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_81 : PLift (Done false 36 81) :=
  extendChecks checked_80 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_82 : PLift (Done false 36 82) :=
  extendChecks checked_81 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_83 : PLift (Done false 36 83) :=
  extendChecks checked_82 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_84 : PLift (Done false 36 84) :=
  extendChecks checked_83 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_85 : PLift (Done false 36 85) :=
  extendChecks checked_84 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_86 : PLift (Done false 36 86) :=
  extendChecks checked_85 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_87 : PLift (Done false 36 87) :=
  extendChecks checked_86 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_88 : PLift (Done false 36 88) :=
  extendChecks checked_87 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_89 : PLift (Done false 36 89) :=
  extendChecks checked_88 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_90 : PLift (Done false 36 90) :=
  extendChecks checked_89 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_91 : PLift (Done false 36 91) :=
  extendChecks checked_90 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_92 : PLift (Done false 36 92) :=
  extendChecks checked_91 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_93 : PLift (Done false 36 93) :=
  extendChecks checked_92 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_94 : PLift (Done false 36 94) :=
  extendChecks checked_93 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_95 : PLift (Done false 36 95) :=
  extendChecks checked_94 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_96 : PLift (Done false 36 96) :=
  extendChecks checked_95 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_97 : PLift (Done false 36 97) :=
  extendChecks checked_96 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_98 : PLift (Done false 36 98) :=
  extendChecks checked_97 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_99 : PLift (Done false 36 99) :=
  extendChecks checked_98 (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private noncomputable def checked_100 : PLift (Done false 36 100) :=
  extendChecks checked_99 (by decide +kernel)

/-- A zero very close to the units end of the decimal expansion. -/
theorem suffix (n : ℕ) (h : 68 < n) (le : n ≤ 1000000) :
    ∃ j < 144, 10^j ≤ 3^n ∧ 3^n / 10^j % 10 = 0 := by
  by_cases hs : n < 500
  · obtain ⟨j,hj,a,b⟩ := preludeZeros _ hs h
    exact ⟨j,by omega,a,b⟩
  have hu : n < 500 + batchSize*100 := by unfold batchSize; omega
  obtain ⟨j,hj,hd⟩ := located checked_100 n (by omega) hu
  change j < 144 at hj
  exact ⟨j,hj,in_display n j (by omega),hd⟩

/-- No smaller uniform width suffices on this interval. -/
theorem sharp : (∀ j < 143, 3^395128 / 10^j % 10 ≠ 0) ∧
    3^395128 / 10^143 % 10 = 0 := by
  decide +kernel

theorem classify (n : ℕ) (hu : n ≤ 1000000) :
    0 ∉ Nat.digits 10 (3^n) ↔ n ∈ initial := by
  by_cases h : n < 69
  · exact small n h
  obtain ⟨j,_,h1,h2⟩ := suffix n (by omega) hu
  have m := digit_mem (3^n) j h1
  rw [h2] at m
  exact ⟨fun a => False.elim (a m), fun a => False.elim (h (Nat.lt_succ_of_le (listed n a)))⟩


/-- Every certified position persists on an infinite progression. -/
theorem all_translates (n k : ℕ) (h : 68 < n) (hu : n ≤ 1000000) :
    0 ∈ Nat.digits 10 (3^(n+k*(500*10^140))) := by
  obtain ⟨j,hj,hle,he⟩ := suffix n h hu
  have ht := periodic_digit 140 n k j hj
  have hd := digit_mem (3^(n+k*(500*10^140))) j
    (hle.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  rwa [ht,he] at hd

/-- At these exponents all the previous positions are nonzero. -/
theorem infinitely_sharp (k : ℕ) :
    (∀ j < 143, 3^(395128+k*(500*10^140)) / 10^j % 10 ≠ 0) ∧
    3^(395128+k*(500*10^140)) / 10^143 % 10 = 0 := by
  constructor
  · intro j hj
    rw [periodic_digit 140 _ _ _ (by omega)]
    exact sharp.1 _ hj
  · rw [periodic_digit 140 _ _ _ (by decide)]
    exact sharp.2

end ThreeZeros

theorem OMA.solution : OMA.R_oeis_a030700_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro X lo hi A ha _ n hn
  obtain ⟨hl,hr,hz⟩ := (ha n).mp hn
  obtain ⟨j,hj,_,he⟩ := ThreeZeros.suffix n (by omega) (by omega)
  exact False.elim (hz ⟨j, by omega⟩ he)
