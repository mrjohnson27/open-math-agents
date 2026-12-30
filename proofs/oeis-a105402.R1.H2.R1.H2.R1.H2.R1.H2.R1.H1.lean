import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a105402.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- Vacuous: any odd k with all even prime exponents and at least 3 distinct prime factors
-- satisfies k ≥ ∏ p ∈ k.primeFactors, p^2 ≥ 9^3 = 729 > 600.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hle _ hodd heven hcard _
  have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hcard
  have hge2 : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p := by
    intro p hp
    have hpos : 0 < k.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization k).symm ▸ hp))
    obtain ⟨t, ht⟩ := heven p
    omega
  have hge3 : ∀ p ∈ k.primeFactors, 3 ≤ p := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2
      obtain ⟨m, hm⟩ := hodd
      obtain ⟨t, ht⟩ := hp_dvd
      omega
    have := hp_prime.two_le
    omega
  have hlb : 729 ≤ k := by
    calc 729 = 9 ^ 3 := by norm_num
      _ ≤ 9 ^ k.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
      _ = ∏ _p ∈ k.primeFactors, 9 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ k.primeFactors, p ^ 2 := Finset.prod_le_prod' fun p hp => by
          have := hge3 p hp; nlinarith
      _ ≤ ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
          Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).one_le (hge2 p hp)
      _ = k := Nat.prod_factorization_pow_eq_self hk0
  omega
