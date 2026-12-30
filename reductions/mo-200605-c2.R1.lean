import OMAStatements.S_mo_200605_c2

-- Reduction mo-200605-c2.R1
-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/200605
/- The minimal exponents for divisibility among the odd numbers at least
five are 9 and the primes at least 5. At each minimal exponent we only
need an integer obstruction, tested on ordered primitive quadruples.
These tests do not require a stronger conjecture: for n positive,
representing every positive integer would represent p/q by representing
p*q^(n-1) and multiplying the two denominator bases by q. -/

namespace OMA.R_mo_200605_c2_R1

/-- The outstanding pure power of 3. -/
def H1 : Prop :=
  ∃ m : ℕ, 1 < m ∧ ∀ a b c d : ℕ, 0 < a → a ≤ b → 0 < c → c ≤ d → d < b →
    Nat.Coprime (a.gcd b) (c.gcd d) → a^9 + b^9 ≠ m * (c^9 + d^9)

/-- The prime exponents. The missing integer can depend on p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ m : ℕ, 1 < m ∧ ∀ a b c d : ℕ, 0 < a → a ≤ b → 0 < c → c ≤ d → d < b →
      Nat.Coprime (a.gcd b) (c.gcd d) → a^p + b^p ≠ m * (c^p + d^p)

lemma minimal_exponent (n : ℕ) (hn : Odd n) (h : 5 ≤ n) :
    9 ∣ n ∨ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ n := by
  have large (p : ℕ) (hp : p.Prime) (hd : p ∣ n) (h3 : p ≠ 3) : 5 ≤ p := by
    have h2 : ¬ 2 ∣ p := fun d => by
      have := d.trans hd
      rw [Nat.odd_iff] at hn
      omega
    have := hp.two_le
    omega
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, hk⟩ := h3
    by_cases hk3 : 3 ∣ k
    · obtain ⟨l, hl⟩ := hk3
      exact Or.inl ⟨l, by omega⟩
    have hp := Nat.minFac_prime (show k ≠ 1 by omega)
    have hd := Nat.minFac_dvd k
    have hd' : k.minFac ∣ n := hd.trans (by rw [hk]; exact dvd_mul_left _ _)
    exact Or.inr ⟨_, hp, large _ hp hd' (by intro eq; rw [eq] at hd; contradiction), hd'⟩
  · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    exact Or.inr ⟨_, hp, large _ hp hd (by intro eq; rw [eq] at hd; contradiction), hd⟩

lemma primitive (n m a b c d : ℕ) (h : a^n + b^n = m * (c^n + d^n))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hm : 1 < m) :
    ∃ w x y z : ℕ, 0 < w ∧ w ≤ x ∧ 0 < y ∧ y ≤ z ∧ z < x ∧
      Nat.Coprime (w.gcd x) (y.gcd z) ∧ w^n + x^n = m * (y^n + z^n) := by
  let g := Nat.gcd (a.gcd b) (c.gcd d)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have h₁ : g ∣ a.gcd b := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ c.gcd d := Nat.gcd_dvd_right _ _
  have ga := h₁.trans (Nat.gcd_dvd_left a b)
  have gb := h₁.trans (Nat.gcd_dvd_right a b)
  have gc := h₂.trans (Nat.gcd_dvd_left c d)
  have gd := h₂.trans (Nat.gcd_dvd_right c d)
  have hw := Nat.div_pos (Nat.le_of_dvd ha ga) hg
  have hy := Nat.div_pos (Nat.le_of_dvd hc gc) hg
  have hwx : a / g ≤ b / g := Nat.div_le_div_right hab
  have hyz : c / g ≤ d / g := Nat.div_le_div_right hcd
  have eq : (a/g)^n + (b/g)^n = m * ((c/g)^n + (d/g)^n) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg n)
    rw [mul_add, mul_left_comm (g^n) m, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow,
      Nat.mul_div_cancel' ga, Nat.mul_div_cancel' gb, Nat.mul_div_cancel' gc, Nat.mul_div_cancel' gd]
    exact h
  refine ⟨_, _, _, _, hw, hwx, hy, hyz, ?_, ?_, eq⟩
  · by_contra! hxb
    have t := Nat.pow_le_pow_left hxb n
    have u := Nat.pow_le_pow_left hwx n
    have v := Nat.mul_le_mul_right ((c/g)^n + (d/g)^n) (show 2 ≤ m by omega)
    have pos := pow_pos hy n
    omega
  · rw [Nat.gcd_div ga gb, Nat.gcd_div gc gd]
    exact Nat.coprime_div_gcd_div_gcd hg

theorem main : H1 → H2 → type_of% @OMA.S_mo_200605_c2.main := by
  intro h₁ h₂ n hn hn5
  obtain ⟨p, hp, m, hm, missing⟩ :
      ∃ p : ℕ, p ∣ n ∧ ∃ m : ℕ, 1 < m ∧ ∀ a b c d : ℕ,
        0 < a → a ≤ b → 0 < c → c ≤ d → d < b →
        Nat.Coprime (a.gcd b) (c.gcd d) → a^p + b^p ≠ m * (c^p + d^p) := by
    rcases minimal_exponent n hn hn5 with h9 | ⟨p, hp, hp5, hd⟩
    · exact ⟨9, h9, h₁⟩
    · exact ⟨p, hd, h₂ p hp hp5⟩
  refine ⟨m, by positivity, ?_⟩
  rintro ⟨a, b, c, d, ha, hb, hc, hd, eq⟩
  have eq' : a^n + b^n = m * (c^n + d^n) := by
    exact_mod_cast ((eq_div_iff (by positivity)).mp eq).symm
  obtain ⟨k, hk⟩ := hp
  rw [hk, mul_comm p k, pow_mul, pow_mul, pow_mul, pow_mul] at eq'
  have ordered (s t : ℕ) : (min s t)^p + (max s t)^p = s^p + t^p := by
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  rw [← ordered (a^k) (b^k), ← ordered (c^k) (d^k)] at eq'
  obtain ⟨w, x, y, z, hw, hwx, hy, hyz, hzx, cop, he⟩ :=
    primitive _ _ _ _ _ _ eq' (by positivity) (min_le_max) (by positivity) (min_le_max) hm
  exact missing w x y z hw hwx hy hyz hzx cop he

end OMA.R_mo_200605_c2_R1
