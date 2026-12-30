import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Vacuous, but the plain base-3 bound is too weak: 3^5 = 243 is below the ceiling of 600.
-- The hypotheses also force every exponent in the factorisation to be EVEN, hence at least 2 for
-- each prime factor, so each local factor p ^ (factorization p) is at least 3^2 = 9. That squares
-- the usable base and gives 9^5 = 59049 > 600, which contradicts k <= 600.
theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k h300 h600 _hterm hodd heven _h3 hcard
  exfalso
  have hk0 : k ≠ 0 := by omega
  have h3p : ∀ p ∈ k.primeFactors, 3 ≤ p := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hodd
      obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hp
      omega
    omega
  have hexp : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p := by
    intro p hp
    have h1 : 0 < k.factorization p :=
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hk0
        (Nat.dvd_of_mem_primeFactors hp))
    obtain ⟨c, hc⟩ := heven p
    omega
  have key : ∀ p ∈ k.primeFactors, 9 ≤ p ^ k.factorization p := by
    intro p hp
    calc (9 : ℕ) = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left (h3p p hp) 2
      _ ≤ p ^ k.factorization p :=
          Nat.pow_le_pow_right (by have := h3p p hp; omega) (hexp p hp)
  have hself : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    have h := Nat.factorization_prod_pow_eq_self hk0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hbig : (9 : ℕ) ^ k.primeFactors.card ≤ k := by
    calc (9 : ℕ) ^ k.primeFactors.card
        = ∏ _p ∈ k.primeFactors, (9 : ℕ) := (Finset.prod_const 9).symm
      _ ≤ ∏ p ∈ k.primeFactors, p ^ k.factorization p := Finset.prod_le_prod' key
      _ = k := hself
  have : (59049 : ℕ) ≤ k := by
    calc (59049 : ℕ) = 9 ^ 5 := by norm_num
      _ ≤ 9 ^ k.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
      _ ≤ k := hbig
  omega
