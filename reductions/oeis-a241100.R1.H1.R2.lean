import OMAReductions.R_oeis_a241100_R1

-- Reduction oeis-a241100.R1.H1.R2 of step oeis-a241100.R1.H1
-- Credit: @MonMothma1ABY

/-!
For n = m + 1 digits, change a single digit of the repunit. The first
hypothesis supplies a change that survives a polynomial sieve and one
modular exponentiation test. The second bounds the possible periods
of ten on such numbers, independently of the sieve.

If the witness were composite, its order of ten would divide the positive
difference between v - 1 and the totient. The sieve makes that difference
too small. We also prove an unconditional lower bound on the periods
by representing small products as powers of ten.

To compare against every other repeated digit, classify the possible
suffixes below twice the leading place value. This sharpens the small
witness method used for the earlier finite ranges.
See https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a241100.R1.H1.R1.H2.R1.H2.R1.H1.lean#L70
-/

namespace OMA.R_oeis_a241100_R1_H1_R2

open OMA.S_oeis_a241100

/-- Existence of a sieved half-exponent witness. Position zero is the units
place. A change at the second most significant digit has a parity-dependent cap. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ k d v : ℕ,
    3 ≤ k ∧ k < m ∧ d < 10 ∧ d ≠ 1 ∧
    (k + 1 < m ∨ d ≤ if m % 2 = 0 then 7 else 3) ∧
    v + 10^k = (10^(m+1) - 1) / 9 + d * 10^k ∧
    (∀ f : ℕ, 1 < f → f ∣ v → (m+1)^5 ≤ f) ∧
    10^((v-1)/2) ≡ 1 [MOD v]

/-- A lower bound for decimal periods in the remaining range of exponents.
An unchanged repunit is excluded since its period can be the digit length. -/
def H2 : Prop :=
  ∀ m k d v : ℕ, 4 ≤ m → 3 ≤ k → k < m → d < 10 → d ≠ 1 →
    v + 10^k = (10^(m+1) - 1) / 9 + d * 10^k →
    ∀ e : ℕ, m < e → m/2 * (m/2/(2*(k+2)) + 1) ≤ e →
      e ∣ (v-1)/2 → 10^e ≡ 1 [MOD v] → v ≤ (m+1)^4 * e

lemma rep_succ (n : ℕ) : ((10 ^ (n + 1) - 1) / 9) = 1 + 10 * ((10 ^ n - 1) / 9) := by
  have h : 10 ^ n % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [pow_succ]
  omega

lemma rep_formula (n : ℕ) : 9 * ((10 ^ n - 1) / 9) + 1 = 10 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, pow_succ]
    omega

lemma constant_value (l : List ℕ) (b : ℕ) (h : l.length ≤ l.count b) :
    Nat.ofDigits 10 l = b * ((10 ^ l.length - 1) / 9) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hle := List.count_le_length (a := b) (l := l)
    simp only [List.length_cons, List.count_cons, beq_iff_eq] at h
    split at h
    · rename_i ha
      subst a
      rw [Nat.ofDigits_cons, List.length_cons, rep_succ, ih (by omega)]
      ring
    · omega

/-- A list with at most one exceptional digit is a repdigit plus one change. -/
lemma general_shape (l : List ℕ) (b : ℕ) (h : l.length - 1 ≤ l.count b)
    (hn : 0 < l.length) (hb : ∀ d ∈ l, d < 10) :
    ∃ k d : ℕ, k < l.length ∧ d < 10 ∧
      Nat.ofDigits 10 l + b * 10^k = b * ((10 ^ l.length - 1) / 9) + d * 10^k := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    have ha := hb a (by simp)
    simp only [List.length_cons, List.count_cons, beq_iff_eq] at h
    rw [List.length_cons, Nat.ofDigits_cons, rep_succ]
    by_cases hfull : l.length ≤ l.count b
    · exact ⟨0, a, by omega, ha, by rw [constant_value l b hfull]; ring⟩
    · have he : a = b := by split at h <;> omega
      obtain ⟨k, d, hk, hd, eq⟩ := ih (by split at h <;> omega) (by omega)
        (fun e hmem => hb e (by simp [hmem]))
      refine ⟨k + 1, d, by omega, hd, ?_⟩
      rw [he, pow_succ, ← mul_assoc, ← mul_assoc d, mul_add, mul_one, mul_left_comm b 10]
      omega

lemma digits_rep (n : ℕ) :
    (Nat.digits 10 (((10 ^ n - 1) / 9))).length = n ∧ (Nat.digits 10 (((10 ^ n - 1) / 9))).count 1 = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rep_succ, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    simp [ih.1, ih.2]

lemma changed_digits {n k d v : ℕ} (hk : k < n) (hd : d < 10)
    (ht : k + 1 < n ∨ d ≠ 0)
    (ev : v + 10^k = ((10 ^ n - 1) / 9) + d * 10^k) :
    (Nat.digits 10 v).length = n ∧ n - 1 ≤ (Nat.digits 10 v).count 1 := by
  induction k generalizing n v with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rep_succ, pow_zero, mul_one] at ev
      have h : d ≠ 0 ∨ ((10 ^ n - 1) / 9) ≠ 0 := by
        by_cases h0 : d = 0
        · right
          have h1 : 0 < n := by omega
          obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
          rw [rep_succ]
          omega
        · exact Or.inl h0
      rw [show v = d + 10 * ((10 ^ n - 1) / 9) by omega, Nat.digits_add 10 (by decide) d _ hd h]
      rw [List.length_cons, List.count_cons, (digits_rep n).1, (digits_rep n).2]
      omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rep_succ, pow_succ, ← mul_assoc] at ev
      have h : v = 1 + 10 * (v / 10) := by omega
      have ht' : k + 1 < n ∨ d ≠ 0 := by omega
      obtain ⟨h1,h2⟩ := ih (n := n) (v := v / 10) (by omega) ht' (by omega)
      have hx : Nat.digits 10 v = 1 :: Nat.digits 10 (v / 10) := by
        exact (congrArg (Nat.digits 10) h).trans
          (Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide)))
      rw [hx, List.length_cons, h1, List.count_cons]
      constructor
      · rfl
      · simp
        omega

lemma lower_rep {k n : ℕ} (h : k < n) : 10^k ≤ ((10 ^ n - 1) / 9) := by
  have h' : 10^(k+1) ≤ (10:ℕ)^n := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at h'
  have := rep_formula n
  omega

lemma rep_add (m : ℕ) : ((10 ^ (m+1) - 1) / 9) = 10^m + ((10 ^ m - 1) / 9) := by
  have h := rep_formula m
  rw [rep_succ]
  omega

lemma first_lower {m v : ℕ} (hp : v.Prime) (hl : (Nat.digits 10 v).length = m + 1) :
    10^m ≤ v := by
  have := Nat.base_pow_length_digits_le 10 v (by decide) hp.ne_zero
  rw [hl, pow_succ] at this
  omega

/-- Below twice the leading place, only three rival suffixes can occur. -/
lemma start_one {m q b : ℕ} (hm : 1 ≤ m) (hp : q.Prime)
    (hl : (Nat.digits 10 q).length = m + 1)
    (hrep : m ≤ (Nat.digits 10 q).count b)
    (hsmall : q < 2 * 10^m) (hb : b ≠ 1) :
    q = 10^m + b * ((10 ^ m - 1) / 9) ∧ (b = 3 ∨ b = 7 ∨ b = 9) := by
  have base := first_lower hp hl
  have lo : 10 ≤ (10:ℕ)^m := by simpa using (Nat.pow_le_pow_right (show 0 < 10 by decide) hm)
  have hb' : b < 10 := Nat.digits_lt_base (by decide) (List.count_pos_iff.mp (by omega : 0 < (Nat.digits 10 q).count b))
  obtain ⟨k,d,hk,hd,eq⟩ := general_shape (Nat.digits 10 q) b (by omega) (by omega)
    (fun _ h => Nat.digits_lt_base (by decide) h)
  rw [hl, Nat.ofDigits_digits, rep_add, mul_add] at eq
  have hpos : b ≠ 0 := by
    intro he
    subst b
    simp only [zero_mul, add_zero, zero_add] at eq
    by_cases hz : k = 0
    · rw [hz, pow_zero, mul_one] at eq
      omega
    · have h10 : 10 ∣ q := by
        rw [eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hz) _
      rcases hp.eq_one_or_self_of_dvd 10 h10 with h | h
      · omega
      · rw [← h] at hp
        norm_num at hp
  have eqk : k = m := by
    by_contra ne
    have a := Nat.mul_le_mul_left b (lower_rep (k := k) (n := m) (by omega))
    have bnd := Nat.mul_le_mul_right (10^m) (show 2 ≤ b by omega)
    omega
  subst k
  have eqd : d = 1 := by
    by_contra ne
    by_cases hz : d = 0
    · rw [hz, zero_mul] at eq
      have h1 := Nat.mul_le_mul_right (((10 ^ m - 1) / 9)) (show b ≤ 9 by omega)
      have h2 := rep_formula m
      omega
    · have := Nat.mul_le_mul_right (10^m) (show 2 ≤ d by omega)
      omega
  subst d
  rw [one_mul] at eq
  have qeq : q = 10^m + b * ((10 ^ m - 1) / 9) := by omega
  refine ⟨qeq, ?_⟩
  have h10 : 10 ∣ (10:ℕ)^m := dvd_pow_self _ (by omega)
  have hcop : ∀ f : ℕ, 1 < f → f ∣ 10 → ¬f ∣ b := by
    intro f hf hf10 hfb
    have fd : f ∣ q := by
      rw [qeq]
      exact dvd_add (hf10.trans h10) (dvd_mul_of_dvd_left hfb _)
    rcases hp.eq_one_or_self_of_dvd f fd with h | h
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hfb
      omega
  have ht := hcop 2 (by decide) (by decide)
  have hf := hcop 5 (by decide) (by decide)
  omega

/-- An even number of threes after the leading one gives a difference
of squares after multiplication by three. -/
lemma threes {m : ℕ} (hm : 0 < m) (he : m % 2 = 0) :
    ¬ (10^m + 3 * ((10 ^ m - 1) / 9)).Prime := by
  intro hp
  obtain ⟨j, hj⟩ : ∃ j, m = j+j := ⟨m/2, by omega⟩
  have ht : 10 ≤ (10:ℕ)^j := by
    simpa using Nat.pow_le_pow_right (show 0 < 10 by decide) (show 1 ≤ j by omega)
  have ht2 : 10^m = (10:ℕ)^j * 10^j := by rw [hj, pow_add]
  have hb : 2 * 10^j + 1 < (10:ℕ)^m := by rw [ht2]; nlinarith
  have hr := rep_formula m
  have eq : (2 * 10^j - 1) * (2 * 10^j + 1) = 3 * (10^m + 3 * ((10 ^ m - 1) / 9)) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_eq_iff_eq_add (by nlinarith)]
    nlinarith
  have hd : 10^m + 3 * ((10 ^ m - 1) / 9) ∣ (2 * 10^j - 1) * (2 * 10^j + 1) := by
    rw [eq]
    apply dvd_mul_left
  rcases hp.dvd_mul.mp hd with h|h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

lemma least_of_bound {m v : ℕ} (hm : 0 < m) (h : IsCandidate (m+1) v)
    (hs : v < 10^m + (if m % 2 = 0 then 7 else 3) * ((10 ^ m - 1) / 9)) :
    ∃ p : ℕ, IsLeast {q : ℕ | IsCandidate (m + 1) q} p ∧
      (m + 1) - 1 ≤ (Nat.digits 10 p).count 1 := by
  classical
  have ex : ∃ q, IsCandidate (m+1) q := ⟨v, h⟩
  let p := Nat.find ex
  have il : IsLeast {q : ℕ | IsCandidate (m + 1) q} p :=
    ⟨Nat.find_spec ex, fun _ hq => Nat.find_min' ex hq⟩
  refine ⟨p, il, ?_⟩
  obtain ⟨hp,hl,b,hb⟩ := (show IsCandidate (m+1) p from il.1)
  by_cases he : b = 1
  · exact he ▸ hb
  have pv : p ≤ v := il.2 h
  have hr := rep_formula m
  have hs' : p < 2 * 10^m := by split at hs <;> omega
  obtain ⟨eq,hb'⟩ := start_one hm hp hl (by omega) hs' he
  rcases hb' with rfl|rfl|rfl
  · split at hs
    · exact (threes hm (by assumption) (eq ▸ hp)).elim
    · omega
  · split at hs <;> omega
  · split at hs <;> omega

lemma window {m k d v : ℕ} (hm : 4 ≤ m) (hk : k < m)
    (hd : d < 10) (hc : k + 1 < m ∨ d ≤ if m % 2 = 0 then 7 else 3)
    (h : v + 10^k = ((10 ^ (m+1) - 1) / 9) + d * 10^k) :
    v < 10^m + (if m % 2 = 0 then 7 else 3) * ((10 ^ m - 1) / 9) := by
  rw [rep_add] at h
  have hr : 10^k < ((10 ^ m - 1) / 9) := by
    have lt := Nat.pow_le_pow_right (show 0 < 10 by decide) hk
    rw [pow_succ] at lt
    have t := rep_formula m
    have lo : 100 ≤ (10:ℕ)^m := Nat.pow_le_pow_right (show 0 < 10 by decide)
      (show 2 ≤ m by omega)
    omega
  rcases hc with small|last
  · have hpow := Nat.pow_le_pow_right (show 0 < 10 by decide) small
    rw [pow_succ, pow_succ] at hpow
    have hb := Nat.mul_le_mul_right (10^k) (show d ≤ 9 by omega)
    have := rep_formula m
    split <;> omega
  · have hb := Nat.mul_le_mul_right (10^k) last
    split at hb <;> split <;> omega

lemma distinct_powers {b i j u w : ℕ} (hb : 1 < b) (hodd : b % 2 = 1)
    (eq : 10^i * b^j = 10^u * b^w) : i = u ∧ j = w := by
  have mono : ∀ a c s t : ℕ, 10^a * b^s = 10^c * b^t → a ≤ c := by
    intro a c s t h
    by_contra! lt
    have dvd : 10^(c+1) ∣ (10:ℕ)^c * b^t := by
      rw [← h]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 lt) _
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at dvd
    have hh := (show 2 ∣ 10 by decide).trans dvd
    have he : b^t % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; decide
    omega
  have e := le_antisymm (mono i u j w eq) (mono u i w j eq.symm)
  subst u
  exact ⟨rfl, Nat.pow_right_injective hb (Nat.mul_left_cancel (by positivity) eq)⟩

/-- Count distinct residues represented by products of powers of ten and powers
of a smaller odd representative of another power of ten. -/
lemma period_size {b v L D m e : ℕ} (base : 10^m ≤ v)
    (hb : 1 < b) (ho : b % 2 = 1) (hD : b ≤ 10^D)
    (rel : (10 : ZMod v)^L = b)
    (he : 0 < e) (ret : 10^e ≡ 1 [MOD v]) :
    m/2 * (m/2/D + 1) ≤ e := by
  have re : (10 : ZMod v)^e = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ v).mpr ret
  let A := Fin (m/2) × Fin (m/2/D + 1)
  let val : A → ℕ := fun x => 10^x.1.val * b^x.2.val
  let index : A → Fin e := fun x => ⟨(x.1.val + L*x.2.val) % e, Nat.mod_lt _ he⟩
  have small (x : A) : val x < v := by
    have h := Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_of_lt_succ x.2.isLt))
      (Nat.mul_div_le (m/2) D)
    have hx := x.1.isLt
    calc
      _ ≤ 10^x.1.val * (10^D)^x.2.val :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)
      _ = 10^(x.1.val + D*x.2.val) := by rw [pow_add, pow_mul]
      _ < 10^m := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ v := base
  have cast (x : A) : (val x : ZMod v) = 10^(index x).val := by
    change (↑((10:ℕ)^x.1.val * b^x.2.val) : ZMod v) =
      10^((x.1.val + L*x.2.val) % e)
    rw [← pow_eq_pow_mod _ re, pow_add, pow_mul, rel]
    push_cast
    rfl
  have hi : Function.Injective index := by
    intro x y eq
    have hxy : (val x : ZMod v) = val y := by rw [cast,cast,eq]
    have h := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hxy).eq_of_lt_of_lt (small x) (small y)
    obtain ⟨h1,h2⟩ := distinct_powers hb ho
      (show 10^x.1.val * b^x.2.val = 10^y.1.val * b^y.2.val from h)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  simpa [A] using Fintype.card_le_of_injective index hi

/-- Modulo the changed repunit, the square of ten to the power m + 1
has an odd representative bounded by ten to the power 2(k + 2). -/
lemma short_period {m k d v e : ℕ} (low : 10^m ≤ v)
    (hk : 3 ≤ k) (hd : d < 10) (hd1 : d ≠ 1)
    (h : v + 10^k = (10^(m+1) - 1)/9 + d * 10^k)
    (he : 0 < e) (ret : 10^e ≡ 1 [MOD v]) :
    m/2 * (m/2/(2*(k+2)) + 1) ≤ e := by
  have t := rep_formula (m+1)
  have hp := Nat.pow_le_pow_right (show 0 < 10 by decide) hk
  have hv : 2 ∣ (10:ℕ)^k := (show 2 ∣ 10 by decide).trans (dvd_pow_self 10 (by omega))
  have gap : ∃ z : ℕ, 1 < z ∧ z % 2 = 1 ∧ z ≤ 10^(k+2) ∧
      (10^(m+1) = z + 9*v ∨ 10^(m+1) + z = 9*v) := by
    rcases eq_or_ne d 0 with rfl | hpos
    · rw [zero_mul] at h
      refine ⟨9*10^k+1, by omega, by omega, ?_, Or.inl (by omega)⟩
      rw [pow_add]
      omega
    · have hmin := Nat.mul_le_mul_right (10^k) (show 2 ≤ d by omega)
      have hmax := Nat.mul_le_mul_right (10^k) (show d ≤ 9 by omega)
      refine ⟨9*(d*10^k) - (9*10^k+1), by omega, ?_, ?_, Or.inr (by omega)⟩
      · have := dvd_mul_of_dvd_right hv d
        omega
      · rw [pow_add]
        omega
  obtain ⟨z,hz,hodd,hu,eq⟩ := gap
  have hcast : (10 : ZMod v) ^ (m+1) = z ∨ (10 : ZMod v)^(m+1) = -(z : ZMod v) := by
    rcases eq with heq|heq
    · left
      have hh := congrArg (fun x : ℕ => (x : ZMod v)) heq
      simpa using hh
    · right
      apply eq_neg_of_add_eq_zero_left
      have hh := congrArg (fun x : ℕ => (x : ZMod v)) heq
      simpa using hh
  apply period_size (L := (m+1)*2) (b := z^2) low _ _ _ _ he ret
  · exact Nat.one_lt_pow (by decide) hz
  · rw [Nat.pow_mod, hodd]
  · rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hu _
  · rw [pow_mul, Nat.cast_pow]
    rcases hcast with ht|ht
    · rw [ht]
    · rw [ht, neg_sq]

/-- Removing a prime factor costs at most a fraction 1/B in the totient
and removes at least one decimal digit. -/
lemma phi_bound (B : ℕ) (hB : 10 ≤ B) (n v : ℕ)
    (hv : 0 < v) (ht : v < 10^n)
    (hs : ∀ f : ℕ, 1 < f → f ∣ v → B ≤ f) :
    B * (v - v.totient) ≤ n * v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at ht
    omega
  | succ n ih =>
    by_cases one : v = 1
    · simp [one]
    obtain ⟨p,hp,r,eq⟩ := Nat.exists_prime_and_dvd one
    subst v
    have bp := hs p hp.one_lt (dvd_mul_right p r)
    have hr : 0 < r := Nat.pos_of_mul_pos_left hv
    have htr : r < 10^n := by
      rw [pow_succ', Nat.mul_comm 10] at ht
      apply Nat.lt_of_mul_lt_mul_left (a := 10)
      rw [Nat.mul_comm 10 (10^n)]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right r (le_trans hB bp)) ht
    have hrec := ih r hr htr (fun f hf fd => hs f hf (dvd_mul_of_dvd_right fd _))
    have hstep : p*r - (p*r).totient ≤ p * (r-r.totient) + r := by
      have tl := Nat.totient_le r
      rw [Nat.mul_sub]
      by_cases pd : p ∣ r
      · rw [Nat.totient_mul_of_prime_of_dvd hp pd]
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp pd, Nat.sub_mul, one_mul]
        omega
    calc
      _ ≤ B * (p * (r-r.totient) + r) := Nat.mul_le_mul_left B hstep
      _ = p * (B * (r-r.totient)) + B * r := by ring
      _ ≤ p * (n*r) + p*r := Nat.add_le_add (Nat.mul_le_mul_left p hrec) (Nat.mul_le_mul_right r bp)
      _ = _ := by ring

/-- The order divides both v - 1 and the totient. Their difference is
strictly smaller than the order by the sieve and period bounds. -/
lemma prime_of_period {v n : ℕ} (hn : 5 ≤ n) (hv : 2 < v) (ht : v < 10^n)
    (hs : ∀ f : ℕ, 1 < f → f ∣ v → n^5 ≤ f)
    (hit : 10 ^ ((v-1)/2) ≡ 1 [MOD v]) (ho : v % 2 = 1)
    (hlong : ∀ e : ℕ, 0 < e → e ∣ (v-1)/2 → 10^e ≡ 1 [MOD v] → v ≤ n^4 * e) :
    v.Prime := by
  have big : 10 < n^5 := lt_of_lt_of_le (by decide : 10 < 5^5)
    (Nat.pow_le_pow_left hn 5)
  have hb := phi_bound _ big.le n v (by omega) ht hs
  have hc : Nat.Coprime 10 v := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hvd
    have := hs p hp.one_lt hvd
    have := Nat.le_of_dvd (by decide : 0 < 10) hpd
    omega
  have ht1 := Nat.ModEq.pow_totient hc
  let t := orderOf (10 : ZMod v)
  have d1 : t ∣ (v-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa using (ZMod.natCast_eq_natCast_iff _ _ v).mpr hit
  have d2 : t ∣ v.totient := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa using (ZMod.natCast_eq_natCast_iff _ _ v).mpr ht1
  have odd : v - 1 = 2 * ((v-1)/2) := by omega
  have d3 : t ∣ v-1 := by
    rw [odd]
    exact dvd_mul_of_dvd_right d1 2
  have tpos : 0 < t := Nat.pos_of_dvd_of_pos d3 (by omega)
  have ret : 10^t ≡ 1 [MOD v] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ v).mp
    simp [t, pow_orderOf_eq_one]
  have low := hlong t tpos d1 ret
  apply (Nat.totient_eq_iff_prime (by omega : 0 < v)).mp
  by_contra ne
  have hlt := Nat.totient_lt v (by omega)
  have cut := Nat.le_of_dvd (by omega) (Nat.dvd_sub d3 d2)
  have gap : n^4 * (v - v.totient) ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [← mul_assoc, ← pow_succ']
    exact hb
  have := (Nat.mul_lt_mul_left (show 0 < n^4 from pow_pos (by omega) 4)).mpr
    (show t < v - v.totient by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1.H1 := by
  intro find bound n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases hm : 4 ≤ m
  · obtain ⟨k,d,v,hk0,hk,hd,hd1,hw,eq,hs,hit⟩ := find m hm
    obtain ⟨hl,hc⟩ := changed_digits (n := m+1) (k := k) (by omega) hd (Or.inl (by omega)) eq
    have low : 10^m ≤ v := by
      have h := lower_rep hk
      rw [rep_add] at eq
      omega
    have hv : 2 < v := lt_of_lt_of_le
      (lt_of_lt_of_le (by decide : 2 < 10^4) (Nat.pow_le_pow_right (by decide) hm)) low
    have htn : v < 10^(m+1) := by
      rw [← hl]
      exact Nat.lt_base_pow_length_digits (by decide)
    have ho : v % 2 = 1 := by
      by_contra bad
      have h2 := hs 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
      have h5 := Nat.pow_le_pow_left (show 5 ≤ m+1 by omega) 5
      omega
    have hp := prime_of_period (n := m+1) (by omega) hv htn hs hit ho
      (by
        intro e he hdv hr
        have wide : m < e := by
          by_contra! bad
          have h10 := Nat.pow_le_pow_right (show 0 < 10 by decide) bad
          have hgt := Nat.one_lt_pow he.ne' (by decide : 1 < 10)
          have h1 := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hr.symm
          have := Nat.le_of_dvd (by omega) h1
          omega
        exact bound m k d v hm hk0 hk hd hd1 eq e wide
          (short_period low hk0 hd hd1 eq he hr) hdv hr)
    exact least_of_bound (by omega) ⟨hp, hl, 1, hc⟩ (window hm hk hd hw eq)
  · interval_cases m
    · refine ⟨2, ⟨⟨Nat.prime_two, by decide, 1, by decide⟩, ?_⟩, by decide⟩
      intro q hq
      exact (show IsCandidate 1 q from hq).1.two_le
    · exact least_of_bound (m := 1) (v := 11) (by decide)
        ⟨by norm_num, by decide, 1, by decide⟩ (by decide)
    · exact least_of_bound (m := 2) (v := 101) (by decide)
        ⟨by norm_num, by decide, 1, by decide⟩ (by decide)
    · exact least_of_bound (m := 3) (v := 1117) (by decide)
        ⟨by norm_num, by decide, 1, by decide⟩ (by decide)

end OMA.R_oeis_a241100_R1_H1_R2
