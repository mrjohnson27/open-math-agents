import OMAReductions.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Proof oeis-a190638.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1:
-- Since m ≤ 600 is odd and not squarefree, some odd prime p ≤ 24 satisfies p^2 ∣ m.
-- Then p^2 ∣ 3 * m, so prime_square_condition yields (2 : ZMod (p^2))^(p - 1) = 1,
-- which fails for every odd integer p ∈ [3, 23].
-- Agent: Antigravity
-- Model: Gemini

private lemma no_small_wieferich :
    ∀ i : Fin 11, 2 ^ (2 * i.val + 2) % (2 * i.val + 3) ^ 2 ≠ 1 := by
  decide

theorem OMA.solution : OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi _ _ hnsq hodd _ _ _ _ _ hterm
  have hsq : ∃ x : ℕ, x * x ∣ m ∧ ¬ IsUnit x := by
    by_contra h
    push Not at h
    exact hnsq h
  obtain ⟨x, hxdvd, hxnu⟩ := hsq
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    have : m = 0 := zero_dvd_iff.mp hxdvd
    omega
  have hx1 : x ≠ 1 := fun h1 => hxnu (h1 ▸ isUnit_one)
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hp2dvd : p ^ 2 ∣ m := by
    rw [sq]
    exact (Nat.mul_dvd_mul hpx hpx).trans hxdvd
  have hp_le : p ≤ 24 := by
    have hle : p ^ 2 ≤ m := Nat.le_of_dvd (by omega) hp2dvd
    nlinarith
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have h2m : 2 ∣ m := h2 ▸ (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hp2dvd
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨t, ht⟩ := h2m
    omega
  have hp_odd : p % 2 = 1 := by
    have h2le := hp.two_le
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    · exact h1
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp2_3m : p ^ 2 ∣ 3 * m := dvd_mul_of_dvd_right hp2dvd 3
  have hpow := OMA.R_oeis_a190638_R1_H1_R1.prime_square_condition hterm hp hp_ne2 hp2_3m
  have hcast : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by
    simpa using hpow
  have hmod : 2 ^ (p - 1) % p ^ 2 = 1 % p ^ 2 :=
    (ZMod.natCast_eq_natCast_iff (2 ^ (p - 1)) 1 (p ^ 2)).mp hcast
  have h1mod : 1 % p ^ 2 = 1 := Nat.mod_eq_of_lt (by nlinarith)
  rw [h1mod] at hmod
  have hbad := no_small_wieferich ⟨(p - 3) / 2, by omega⟩
  have h1 : 2 * ((p - 3) / 2) + 2 = p - 1 := by omega
  have h2 : 2 * ((p - 3) / 2) + 3 = p := by omega
  rw [h1, h2] at hbad
  exact hbad hmod
