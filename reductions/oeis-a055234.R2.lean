import OMAStatements.S_oeis_a055234

-- Reduction oeis-a055234.R2, prime numerators and descent on the gcd
-- Credit: @Aranduil
-- Source: https://oeis.org/A055234

namespace OMA.R_oeis_a055234_R2

open ArithmeticFunction

/-- Seek just one quotient p/t for each remaining prime numerator.
The denominator may depend on p. Prime-power divisor sums and the case
where 2p−1 is prime need no assumption. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (2 * p - 1).Prime →
    (∀ q e : ℕ, q.Prime → 0 < e → (∑ i ∈ Finset.range (e + 1), q ^ i) ≠ p) →
    ∃ t x : ℕ, 0 < t ∧ t < p ∧ 0 < x ∧ t * sigma 1 x = p * x.totient

/-- A local move for two overlapping arguments whose quotient product is
integral. Decrease their gcd, preserving the product of the two quotients.
Neither individual quotient needs to be preserved. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → 1 < x.gcd y →
    x.totient * y.totient ∣ sigma 1 x * sigma 1 y →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.gcd v < x.gcd y ∧
      sigma 1 u * sigma 1 v * (x.totient * y.totient) =
      sigma 1 x * sigma 1 y * (u.totient * v.totient)

lemma argument_le_sigma (x : ℕ) (hx : 0 < x) : x ≤ sigma 1 x := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors_self x hx.ne')

lemma prime_quotient (h : H1) (p : ℕ) (hp : p.Prime) :
    ∃ t x : ℕ, 0 < t ∧ t < p ∧ 0 < x ∧ t * sigma 1 x = p * x.totient := by
  have hp' := hp.one_lt
  by_cases hq : (2 * p - 1).Prime
  · refine ⟨p - 1, 2 * p - 1, by omega, by omega, hq.pos, ?_⟩
    rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm, Nat.totient_prime hq,
      show 1 + (2 * p - 1) = 2 * p by omega,
      show 2 * p - 1 - 1 = 2 * (p - 1) by omega]
    ring
  by_cases hg : ∀ q e : ℕ, q.Prime → 0 < e → (∑ i ∈ Finset.range (e + 1), q ^ i) ≠ p
  · exact h p hp hq hg
  push Not at hg
  obtain ⟨q, e, prime, he, eq⟩ := hg
  have hpow : 1 < q ^ e := one_lt_pow₀ prime.one_lt he.ne'
  have heq : sigma 1 (q ^ e) = p := (sigma_one_apply_prime_pow prime).trans eq
  have hpos : 0 < q ^ e := by omega
  refine ⟨(q ^ e).totient, q ^ e, Nat.totient_pos.mpr hpos, ?_, hpos, ?_⟩
  · exact (Nat.totient_lt _ hpow).trans_le ((argument_le_sigma _ hpos).trans_eq heq)
  · rw [heq, Nat.mul_comm]

/-- Every integral product of two quotients collapses to a single quotient
under H2, by strong induction on the common divisor. -/
lemma combine (h : H2) (n x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (he : sigma 1 x * sigma 1 y = n * (x.totient * y.totient)) :
    ∃ z : ℕ, 0 < z ∧ sigma 1 z = n * z.totient := by
  induction hd : x.gcd y using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    by_cases hc : x.gcd y = 1
    · refine ⟨x * y, Nat.mul_pos hx hy, ?_⟩
      rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc, he]
    have hgt : 1 < x.gcd y := by
      have := Nat.gcd_pos_of_pos_left y hx
      omega
    obtain ⟨u, v, hu, hv, hlt, hmove⟩ := h x y hx hy hgt ⟨n, he.trans (Nat.mul_comm ..)⟩
    refine ih (u.gcd v) (hlt.trans_eq hd) u v hu hv ?_ rfl
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.totient_pos.mpr hx) (Nat.totient_pos.mpr hy))
    rw [hmove, he]
    ring

/-- Conversely, the conjecture gives both conditions. In H1 take t=1.
In H2 a witness for the integral product paired with 1 suffices. -/
lemma necessary (h : ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, 0 < x ∧
    ∑ d ∈ x.divisors, d = n * x.totient) : H1 ∧ H2 := by
  constructor
  · intro p hp _ _
    obtain ⟨x, hx, eq⟩ := h p hp.pos
    exact ⟨1, x, Nat.one_pos, hp.one_lt, hx, by rw [one_mul, sigma_one_apply, eq]⟩
  · rintro x y hx hy hg ⟨n, hn⟩
    have hpos := Nat.mul_pos (hx.trans_le (argument_le_sigma _ hx))
      (hy.trans_le (argument_le_sigma _ hy))
    rw [hn] at hpos
    have hn' : 0 < n := Nat.pos_of_mul_pos_left hpos
    obtain ⟨z, hz, eq⟩ := h n hn'
    refine ⟨z, 1, hz, Nat.one_pos, by simpa using hg, ?_⟩
    rw [hn, sigma_one_apply z, eq, show sigma 1 1 = 1 by simp, Nat.totient_one]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055234.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n = 1
    · exact ⟨1, Nat.one_pos, by simp [h]⟩
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h
    have hk' : 0 < k := by
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hk
      omega
    obtain ⟨t, x, ht, htp, hx, eq⟩ := prime_quotient h₁ p hp
    obtain ⟨y, hy, ey⟩ := ih (t * k) ((Nat.mul_lt_mul_of_pos_right htp hk').trans_eq hk.symm)
      (Nat.mul_pos ht hk')
    have ec : sigma 1 x * sigma 1 y = n * (x.totient * y.totient) := by
      rw [sigma_one_apply y, ey, hk]
      calc
        _ = (t * sigma 1 x) * (k * y.totient) := by ring
        _ = _ := by rw [eq]; ring
    obtain ⟨z, hz, ez⟩ := combine h₂ n x y hx hy ec
    exact ⟨z, hz, by rw [← sigma_one_apply, ez]⟩

end OMA.R_oeis_a055234_R2
