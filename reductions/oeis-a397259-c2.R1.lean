import OMAStatements.S_oeis_a397259_c2

-- Credit: @Aranduil
-- Buss's conjecture in OEIS A397259, with the sequence of A067836.

namespace OMA.R_oeis_a397259_c2_R1

open OMA.S_oeis_a397259_c2

/-- A cubic bound for the next prime gap in terms of any prime missing from the
factorization of the running product. A missing prime need not be the least one. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → ¬ p ∣ (st n).1 →
    ∃ d : ℕ, 1 < d ∧ d < p^3 ∧ ((st n).1 + d).Prime

/-- A prime reached by adding a semiprime with p ≤ q < p² has an earlier
prime competitor. Squares are included. -/
def H2 : Prop :=
  ∀ n p q : ℕ, p.Prime → q.Prime → p ≤ q → q < p^2 →
    ((st n).1 + p*q).Prime →
    ∃ d : ℕ, 1 < d ∧ d < p*q ∧ ((st n).1 + d).Prime

-- Credit: @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59bdf9fd3950cfa6a3c589b1f0490119404834d0/reductions/oeis-a397259.R1.lean#L16-L22 (via LTS Wiki)
lemma nextPrimeAbove_spec (x : ℕ) :
    (nextPrimeAbove x).Prime ∧ x < nextPrimeAbove x := by
  have hne : ({p : ℕ | p.Prime ∧ x < p} : Set ℕ).Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (x + 1)
    exact ⟨p, hp2, by omega⟩
  exact Nat.sInf_mem hne

lemma least_gap (n : ℕ) :
    1 < B n ∧ ((st n).1 + B n).Prime ∧
    ∀ d : ℕ, 1 < d → ((st n).1 + d).Prime → B n ≤ d := by
  cases n with
  | zero =>
    change 1 < 2 ∧ (1+2 : ℕ).Prime ∧ ∀ d : ℕ, 1 < d → (1+d).Prime → 2 ≤ d
    exact ⟨by decide, by decide, fun d h _ => h⟩
  | succ n =>
    let P := (st (n+1)).1
    have hg : B (n+1) = nextPrimeAbove (P+1) - P := rfl
    obtain ⟨hp, hgt⟩ := nextPrimeAbove_spec (P+1)
    rw [hg]
    refine ⟨by omega, ?_, ?_⟩
    · change (P + (nextPrimeAbove (P+1) - P)).Prime
      rwa [Nat.add_sub_of_le (by omega)]
    · intro d hd hprime
      have hle : nextPrimeAbove (P+1) ≤ P+d :=
        Nat.sInf_le (s := {q : ℕ | q.Prime ∧ P+1 < q}) ⟨hprime, by omega⟩
      omega

lemma product_pos (n : ℕ) : 0 < (st n).1 := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    change 0 < (st n).1 * B n
    exact Nat.mul_pos ih (Nat.zero_lt_of_lt (least_gap n).1)

lemma fresh (n d : ℕ) (hd : 1 < d) (hb : d ∣ B n) : ¬ d ∣ (st n).1 := by
  intro h
  have he := ((least_gap n).2.1.eq_one_or_self_of_dvd d (Nat.dvd_add h hb)).resolve_left
    (by omega)
  have := Nat.le_of_dvd (show 0 < B n from Nat.zero_lt_of_lt (least_gap n).1) hb
  have := product_pos n
  omega

lemma past_dvd {i n : ℕ} (h : i < n) : B i ∣ (st n).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change B i ∣ (st n).1 * B n
    by_cases h' : i = n
    · rw [h']; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

lemma distinct : Function.Injective B := by
  have aux {i n : ℕ} (h : i < n) : B i ≠ B n :=
    fun e => fresh n (B i) (least_gap i).1 (dvd_of_eq e) (past_dvd h)
  intro i n e
  rcases lt_trichotomy i n with h|h|h
  · exact False.elim (aux h e)
  · exact h
  · exact False.elim (aux h e.symm)

lemma gap_bound (h : H1) (n p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ (st n).1) : B n < p^3 := by
  obtain ⟨d, hd, hu, hq⟩ := h n p hp hn
  exact lt_of_le_of_lt ((least_gap n).2.2 d hd hq) hu

/-- An entirely missing prime factor would force the infinite range into a finite interval. -/
lemma covers_products (h : H1) (p : ℕ) (hp : p.Prime) : ∃ n, p ∣ (st n).1 := by
  by_contra! hmiss
  apply (Set.infinite_range_of_injective distinct).not_finite
  apply (Set.finite_Iio (p^3)).subset
  rintro _ ⟨n, rfl⟩
  exact gap_bound h n p hp (hmiss n)

-- Credit: @Alewawa
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59bdf9fd3950cfa6a3c589b1f0490119404834d0/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

lemma all_prime (h1 : H1) (h2 : H2) (n : ℕ) : (B n).Prime := by
  have h := least_gap n
  let p := (B n).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hnew := fresh n p hp.one_lt (Nat.minFac_dvd _)
  have hu := gap_bound h1 n p hp hnew
  by_contra hc
  obtain ⟨q, hq, hpq, he⟩ := semiprime_of_rough_composite h.1 hc hu
  have hlt : q < p^2 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    rw [← pow_succ']
    exact lt_of_eq_of_lt he.symm hu
  obtain ⟨d, hd, hlt, hprime⟩ := h2 n p q hp hq hpq hlt (by rw [← he]; exact h.2.1)
  exact (not_le_of_gt hlt) (he ▸ h.2.2 d hd hprime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397259_c2.main := by
  intro h1 h2
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    exact all_prime h1 h2 n
  · intro p hp
    change p.Prime at hp
    obtain ⟨n, hd⟩ := covers_products h1 p hp
    induction n with
    | zero => exact (hp.not_dvd_one hd).elim
    | succ n ih =>
      change p ∣ (st n).1 * B n at hd
      rcases hp.dvd_mul.mp hd with h|h
      · exact ih h
      · exact ⟨n, ((all_prime h1 h2 n).eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one).symm⟩

end OMA.R_oeis_a397259_c2_R1
