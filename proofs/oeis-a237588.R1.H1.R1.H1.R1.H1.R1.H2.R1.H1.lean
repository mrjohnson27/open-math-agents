import OMAReductions.R_oeis_a237588_R1_H1_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _ _ hcard
  have hne : (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hne with ⟨p, hp_mem⟩
  rw [Finset.mem_filter] at hp_mem
  rcases hp_mem with ⟨hp_pf, hp3, hfac⟩
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hp7 : 7 ≤ p := by
    by_contra h
    have hlt : p < 7 := by omega
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · omega
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)
  have h4 : 4 ≤ n.factorization p := by omega
  have hp4_dvd : p ^ 4 ∣ n := dvd_trans (Nat.pow_dvd_pow p h4) (Nat.ordProj_dvd n p)
  have hp4_le : p ^ 4 ≤ n := Nat.le_of_dvd (by omega) hp4_dvd
  have h74_le : 7 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp7 4
  omega
