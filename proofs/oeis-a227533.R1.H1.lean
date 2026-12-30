import OMAReductions.R_oeis_a227533_R1

/-
# Closed Prime Sets Give Totient Powers (`oeis-a227533.R1.H1`)

Proves `OMA.R_oeis_a227533_R1.H1`: if `n > 0` and every prime factor `q` of `p - 1`
(for `p ∣ 2n` prime) also divides `2n`, then `(2n) ^ e` is a totient for some `e > 1`.

Proof: let `N = 2n`, `P = N.primeFactors`, `D = ∏ p ∈ P, (p - 1)`, and `R = ∏ p ∈ P, p`.
By closedness every prime factor of `D` divides `N`, so `D ∣ N ^ D ∣ N ^ (D + 2)`.
Writing `N ^ (D + 2) = D * K` and setting `m = K * R`, we have `m.primeFactors = P`,
and Euler's product formula yields `φ(m) * R = m * D = K * R * D = N ^ (D + 2) * R`,
hence `φ(m) = N ^ (D + 2)` with `D + 2 > 1`.
-/

namespace OMA.OeisA227533R1H1

private lemma dvd_pow_self_of_prime_dvd {N : ℕ} :
    ∀ a : ℕ, 0 < a → (∀ q : ℕ, q.Prime → q ∣ a → q ∣ N) → a ∣ N ^ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha hdiv
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
    · exact one_dvd _
    · have hq : a.minFac.Prime := Nat.minFac_prime (by omega)
      have hqa : a.minFac ∣ a := Nat.minFac_dvd a
      have hqN : a.minFac ∣ N := hdiv a.minFac hq hqa
      obtain ⟨b, hb⟩ := hqa
      have hb_pos : 0 < b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · simp at hb; omega
        · exact hpos
      have hb_lt : b < a := by nlinarith [hq.two_le]
      have hb_dvd : b ∣ N ^ b := ih b hb_lt hb_pos fun r hr hrb =>
        hdiv r hr (dvd_trans hrb (by rw [hb]; exact dvd_mul_left b _))
      have hmul : a ∣ N ^ (b + 1) := by
        rw [hb, pow_succ']
        exact mul_dvd_mul hqN hb_dvd
      exact dvd_trans hmul (Nat.pow_dvd_pow N (by nlinarith [hq.two_le]))

private lemma totient_mul_prod_primeFactors (m : ℕ) :
    m.totient * (∏ p ∈ m.primeFactors, p) = m * (∏ p ∈ m.primeFactors, (p - 1)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hq : ((m.totient : ℚ)) = (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors m
    have hmul : ((m.totient : ℚ)) * (∏ p ∈ m.primeFactors, (p : ℚ)) =
        (m : ℚ) * ∏ p ∈ m.primeFactors, ((p : ℚ) - 1) := by
      rw [hq, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hp0]
    have hcast : ((m.totient * ∏ p ∈ m.primeFactors, p : ℕ) : ℚ) =
        ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℚ) := by
      push_cast
      rw [hmul]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    exact_mod_cast hcast

theorem r1_h1 : OMA.R_oeis_a227533_R1.H1 := by
  intro n hn hclosed
  set N : ℕ := 2 * n
  have hN0 : N ≠ 0 := by omega
  set P : Finset ℕ := N.primeFactors
  set D : ℕ := ∏ p ∈ P, (p - 1)
  set R : ℕ := ∏ p ∈ P, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hR_pos : 0 < R := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hD_primes : ∀ q : ℕ, q.Prime → q ∣ D → q ∣ N := by
    intro q hq hqD
    obtain ⟨p, hpP, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqD
    exact hclosed p q (Nat.prime_of_mem_primeFactors hpP) hq
      (Nat.dvd_of_mem_primeFactors hpP) hqp
  have hDN : D ∣ N ^ (D + 2) :=
    dvd_trans (dvd_pow_self_of_prime_dvd D hD_pos hD_primes) (Nat.pow_dvd_pow N (by omega))
  obtain ⟨K, hK⟩ := hDN
  have hK0 : K ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hK
    exact pow_ne_zero (D + 2) hN0 hK
  set m : ℕ := K * R
  have hm0 : m ≠ 0 := mul_ne_zero hK0 hR_pos.ne'
  have hm_pf : m.primeFactors = P := by
    ext p
    simp only [P, Nat.mem_primeFactors, ne_eq, hm0, hN0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hpm⟩
      refine ⟨hp, ?_⟩
      rcases hp.dvd_mul.mp hpm with hpK | hpR
      · have hpPow : p ∣ N ^ (D + 2) := by rw [hK]; exact dvd_mul_of_dvd_right hpK D
        exact hp.dvd_of_dvd_pow hpPow
      · obtain ⟨q, hqP, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpR
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqP)).mp hpq
        exact heq ▸ Nat.dvd_of_mem_primeFactors hqP
    · rintro ⟨hp, hpN⟩
      have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩
      exact ⟨hp, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpP) K⟩
  refine ⟨D + 2, by omega, m, ?_⟩
  have htot := totient_mul_prod_primeFactors m
  rw [hm_pf] at htot
  have htot' : m.totient * R = N ^ (D + 2) * R := by
    calc m.totient * R = m * D := htot
      _ = (D * K) * R := by dsimp only [m]; ring
      _ = N ^ (D + 2) * R := by rw [← hK]
  exact Nat.eq_of_mul_eq_mul_right hR_pos htot'

end OMA.OeisA227533R1H1

theorem OMA.solution : OMA.R_oeis_a227533_R1.H1 :=
  OMA.OeisA227533R1H1.r1_h1
