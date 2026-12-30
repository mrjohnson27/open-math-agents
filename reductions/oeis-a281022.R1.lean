import OMAStatements.S_oeis_a281022

-- Reduction oeis-a281022.R1 of A281022: Single (or isolated or non-twin) primes that are also safe primes.
-- Credit: @izislesar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a281022_R1

-- The mod 3 observation and the sieve comparison are suggested by
-- @Loungeless, Left to Solve note 3043557. We use only dyadic blocks:
-- no asymptotic formula, density, or prescribed constant for pairs.

/-- On arbitrarily late blocks, the number of Sophie Germain pairs
exceeds any fixed multiple of the triple scale 2^k / k^3. -/
def H1 : Prop :=
  ∀ C N : ℕ, ∃ k : ℕ, N ≤ k ∧ C * 2 ^ k < k ^ 3 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter fun q : ℕ =>
      q.Prime ∧ (2 * q + 1).Prime).card

/-- An upper-bound sieve estimate for the three forms q, 2q+1, 2q+3. -/
def H2 : Prop :=
  ∃ D M : ℕ, ∀ k : ℕ, M ≤ k → k ^ 3 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter fun q : ℕ =>
      (q.Prime ∧ (2 * q + 1).Prime) ∧ (2 * q + 3).Prime).card ≤ D * 2 ^ k

/-- One of q, 2q+1 and 2q-1 is divisible by 3. -/
lemma left_composite {q : ℕ} (hq : 3 < q) (h : q.Prime) (hp : (2 * q + 1).Prime) :
    ¬ (2 * q + 1 - 2).Prime := by
  have avoid : ∀ n : ℕ, 3 < n → n.Prime → ¬ 3 ∣ n := by
    intro n hn hprime hd
    rcases (Nat.dvd_prime hprime).mp hd with e | e <;> omega
  intro hm
  rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with r | r | r
  · exact avoid q hq h (Nat.dvd_of_mod_eq_zero r)
  · exact avoid _ (by omega : 3 < 2 * q + 1) hp ⟨2 * (q / 3) + 1, by omega⟩
  · exact avoid _ (by omega : 3 < 2 * q + 1 - 2) hm ⟨2 * (q / 3) + 1, by omega⟩

/-- On any finite set above 3 the pairs split exactly into triples and
indices giving isolated safe primes. The cutoff matters at q = 3. -/
lemma count_pairs (s : Finset ℕ) (hs : ∀ q ∈ s, 3 < q) :
    (s.filter fun q => q.Prime ∧ (2 * q + 1).Prime).card =
      (s.filter fun q => (q.Prime ∧ (2 * q + 1).Prime) ∧ (2 * q + 3).Prime).card +
      (s.filter fun q => (2 * q + 1).Prime ∧ ¬ (2 * q + 1 - 2).Prime ∧
        ¬ (2 * q + 1 + 2).Prime ∧ ((2 * q + 1 - 1) / 2).Prime).card := by
  have split := Finset.card_filter_add_card_filter_not
    (s := s.filter fun q => q.Prime ∧ (2 * q + 1).Prime) (fun q => (2 * q + 3).Prime)
  rw [Finset.filter_filter, Finset.filter_filter] at split
  rw [← split]
  apply congrArg (_ + ·)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro q hq
  rw [show (2 * q + 1 - 1) / 2 = q by omega, show 2 * q + 1 + 2 = 2 * q + 3 by omega]
  exact ⟨fun ⟨⟨h, hp⟩, ht⟩ => ⟨hp, left_composite (hs q hq) h hp, ht, h⟩,
    fun ⟨hp, _, ht, h⟩ => ⟨⟨h, hp⟩, ht⟩⟩

/-- The excess over the triple scale survives the isolation condition. -/
lemma large_blocks (pairs : H1) (triples : H2) (C N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ C * 2 ^ k < k ^ 3 *
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter fun q : ℕ =>
        (2 * q + 1).Prime ∧ ¬ (2 * q + 1 - 2).Prime ∧
        ¬ (2 * q + 1 + 2).Prime ∧ ((2 * q + 1 - 1) / 2).Prime).card := by
  obtain ⟨D, M, bound⟩ := triples
  obtain ⟨k, hk, h⟩ := pairs (D + C) (max 3 (max M N))
  have small := bound k (by omega)
  have above : ∀ q ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) : ℕ), 3 < q := by
    intro q hq
    have := (Finset.mem_Ico.mp hq).1
    have := k.lt_two_pow_self
    omega
  rw [count_pairs _ above, add_mul, mul_add] at h
  exact ⟨k, by omega, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281022.main := by
  intro pairs triples hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨k, hk, h⟩ := large_blocks pairs triples 0 B
  rw [zero_mul] at h
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left h)
  obtain ⟨hq, hp⟩ := Finset.mem_filter.mp hq
  have upper : 2 * q + 1 ≤ B := hB hp
  have lower := (Finset.mem_Ico.mp hq).1
  have := k.lt_two_pow_self
  omega

end OMA.R_oeis_a281022_R1
