import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @vavo

open Finset ArithmeticFunction

private theorem lower : 1645 ≤ sigma 1 1225 := by
  rw [sigma_one_apply]
  let s : Finset ℕ := {1225, 245, 175}
  have hs : s ⊆ Nat.divisors 1225 := by
    intro d hd
    simp [s] at hd
    rcases hd with rfl | rfl | rfl <;> rw [Nat.mem_divisors] <;> decide
  calc
    1645 = ∑ d ∈ s, d := by decide
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (by intros; omega)

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b lo hi _ _ mf card bound
  rw [← sq, Nat.primeFactors_pow b (by decide : 2 ≠ 0)] at card
  let f := b.primeFactors.orderEmbOfFin card
  let x := f 0
  let y := f 1
  let z := f 2
  have xy : x < y := f.strictMono (by decide : (0 : Fin 3) < 1)
  have yz : y < z := f.strictMono (by decide : (1 : Fin 3) < 2)
  have mem (i : Fin 3) : f i ∈ b.primeFactors := orderEmbOfFin_mem _ card i
  have small (i : Fin 3) : f i = 5 ∨ f i = 7 ∨ f i = 11 ∨ 13 ≤ f i := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (mem i)
    have h := mf.trans_le (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_of_dvd_left hd b))
    generalize f i = p at hp h ⊢
    by_cases he : 13 ≤ p
    · omega
    interval_cases p <;> first | omega | norm_num at hp
  have sub : ({x,y,z} : Finset ℕ) ⊆ b.primeFactors := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem 0, mem 1, mem 2⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) sub).trans (Nat.prod_primeFactors_dvd b)
  simp [xy.ne, yz.ne, (xy.trans yz).ne, ← mul_assoc] at hd
  have lim := Nat.le_of_dvd (show 0 < b by omega) hd
  have sx : x = 5 ∨ x = 7 ∨ x = 11 ∨ 13 ≤ x := small 0
  have sy : y = 5 ∨ y = 7 ∨ y = 11 ∨ 13 ≤ y := small 1
  have sz : z = 5 ∨ z = 7 ∨ z = 11 ∨ 13 ≤ z := small 2
  have hy : y = 7 := by
    by_contra h
    have bad : 715 ≤ x * y * z := Nat.mul_le_mul
      (Nat.mul_le_mul (show 5 ≤ x by omega) (show 11 ≤ y by omega)) (show 13 ≤ z by omega)
    omega
  have hx : x = 5 := by omega
  rw [hx, hy] at hd lim
  have eq : b = 35 * z := by
    obtain ⟨k, hk⟩ := hd
    by_cases h : k ≤ 1
    · interval_cases k <;> simp at hk <;> omega
    have ht := Nat.mul_le_mul_left (5 * 7 * z) (show 2 ≤ k by omega)
    omega
  have hz : z.Prime := (Nat.mem_primeFactors.mp (mem 2)).1
  have nd : ¬ z ∣ 1225 := by
    have h1 : 11 ≤ z := by omega
    have h2 : z ≤ 17 := by omega
    interval_cases z <;> decide
  have strict := (bound z 2 1225 hz (by decide) nd (by rw [eq]; ring)).2
  have := lower
  omega
