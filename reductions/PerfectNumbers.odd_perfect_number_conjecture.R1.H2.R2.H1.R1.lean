import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R2.H1.R1 of step PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R2.H1
-- Credit: @vika527

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2_H1_R1

/- The exponent e of 31 in 31*k is even, with e+1 prime to 3
   and not divisible by 125. At e=4 the geometric sum is 5*190861.
   The second factor must divide the cofactor, and cancels completely.
   For larger e, the odd geometric sum divides 25 times the cofactor. -/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2

def H1 : Prop := ∀ t : ℕ, 0 < t → Nat.Coprime 31 t →
    (∀ p : ℕ, p.Prime → p ∣ t → 5 < p) →
    σ 1 (190861*t) ≠ 10*31^3*t

def H2 : Prop := ∀ a m : ℕ, 5 ≤ a → Odd a → ¬ 3 ∣ a+2 → ¬ 125 ∣ a+2 →
    0 < m → Nat.Coprime 31 m → (∀ p : ℕ, p.Prime → p ∣ m → 5 < p) →
    σ 1 (31^(a+1)) ∣ 25*m →
    σ 1 (31^(a+1)) * σ 1 m ≠ 50 * (31^a*m)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2.H1 := by
  intro small large k hk rough eq
  have prime : Nat.Prime 31 := by decide
  let a := k.factorization 31
  let m := k / 31^a
  have hprod : 31^a*m = k := Nat.ordProj_mul_ordCompl_eq_self k 31
  have hm : 0 < m := Nat.ordCompl_pos 31 hk.ne'
  have cop : Nat.Coprime 31 m := Nat.coprime_ordCompl prime hk.ne'
  have rm : ∀ p : ℕ, p.Prime → p ∣ m → 5 < p :=
    fun p hp hd => rough p hp (hd.trans (Nat.ordCompl_dvd k 31))
  let s := σ 1 (31^(a+1))
  have hs : s * σ 1 m = 50*k := by
    unfold s
    rw [← isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left (a+1)),
      pow_succ', mul_assoc, hprod, eq]
  have block (d r : ℕ) (hd : d ∣ a+2) (hr : r ∣ ∑ i ∈ range d, 31^i) : r ∣ 50*k := by
    rw [← hs]
    apply dvd_mul_of_dvd_left
    unfold s
    rw [sigma_one_apply_prime_pow prime]
    exact hr.trans (geom_block_dvd 31 hd)
  have odd : Odd a := by
    by_contra h
    have h4 := block 2 4 (by obtain ⟨b,hb⟩ := Nat.not_odd_iff_even.mp h; exact ⟨b+1,by omega⟩) (by decide)
    have := rough 2 (by decide) (by omega)
    omega
  have h3 : ¬ 3 ∣ a+2 := by
    intro hd
    have h := block 3 3 hd (by decide)
    have := rough 3 (by decide) (by omega)
    omega
  have h5 : ¬ 125 ∣ a+2 := by
    intro hd
    have h := block 125 125 hd (by decide +kernel)
    have := rough 5 (by decide) (by omega)
    omega
  by_cases ha : a = 3
  · have val : s = 5*190861 := by
      unfold s
      rw [ha, sigma_one_apply_prime_pow prime]
      decide
    rw [val, ← hprod, ha] at hs
    have hd : 190861 ∣ m := by
      apply (show Nat.Coprime 190861 (50*31^3) by decide).dvd_of_dvd_mul_left
      rw [mul_assoc, ← hs]
      exact dvd_mul_of_dvd_left (by decide) _
    obtain ⟨t,ht⟩ := hd
    have dt : t ∣ m := ht.symm ▸ dvd_mul_left t 190861
    apply small t (by omega) (cop.of_dvd_right dt) (fun p hp hpt => rm p hp (hpt.trans dt))
    rw [ht] at hs
    omega
  · have co : Nat.Coprime 31 s := by
      apply prime.coprime_iff_not_dvd.mpr
      unfold s
      rw [sigma_one_apply_prime_pow prime, geom_sum_succ]
      intro h
      exact prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right 31 _)).mpr h)
    have so : Odd s := by
      unfold s
      rw [sigma_one_apply_prime_pow prime, Finset.odd_sum_iff_odd_card_odd]
      simpa [(show Odd 31 by decide).pow] using odd.add_even (by decide : Even 2)
    have div : s ∣ 25*m := by
      apply (so.coprime_two_right.mul_right (co.symm.pow_right a)).dvd_of_dvd_mul_left
      rw [show 2*31^a*(25*m) = 50*(31^a*m) by ring, hprod, ← hs]
      exact dvd_mul_right _ _
    apply large a m (by obtain ⟨b,hb⟩ := odd; omega) odd h3 h5 hm cop rm div
    rwa [hprod]

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2_H1_R1
