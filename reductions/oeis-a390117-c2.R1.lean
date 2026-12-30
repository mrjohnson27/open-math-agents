import OMAStatements.S_oeis_a390117_c2

-- Credit: @Aranduil
-- Zhi-Wei Sun, OEIS A390117, part (i).

namespace OMA.R_oeis_a390117_c2_R1

open OMA.S_oeis_a390117_c2

/-- The sieve by primes through the cutoff leaves a nonempty set. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let B := Nat.sqrt (4 * (n + 6))
    ∃ m ∈ Finset.Icc 2 B, B < (m*n + 1).minFac

/-- A relative upper bound for prime pairs in a hyperbolic strip with product
congruent to one. Count squares once, and allow both counts to be zero.
This quantitative estimate is conjectural. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let B := Nat.sqrt (4 * (n + 6))
    let S := (Finset.Icc 2 B).filter fun m => B < (m*n + 1).minFac
    let I := Finset.Ioo B n
    let T := (I ×ˢ I).filter fun r =>
      r.1 ≤ r.2 ∧ r.1.Prime ∧ r.2.Prime ∧
        2*n+1 ≤ r.1*r.2 ∧ r.1*r.2 ≤ B*n+1 ∧ r.1*r.2 % n = 1
    5 * T.card ≤ 4 * S.card

-- Related argument for rough composites by @Alewawa, here bounded by q < n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59bdf9fd3950cfa6a3c589b1f0490119404834d0/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
lemma factor_pair (m n B : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hmB : m ≤ B) (hB : B = Nat.sqrt (4*(n+6)))
    (hr : B < (m*n+1).minFac) (hc : ¬ (m*n+1).Prime) :
    ∃ p q : ℕ, B < p ∧ p ≤ q ∧ q < n ∧ p.Prime ∧ q.Prime ∧ p*q = m*n+1 := by
  let x := m*n+1
  let p := x.minFac
  let q := x/p
  change B < p at hr
  have he : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hlo : p ≤ q := Nat.minFac_le_div (by unfold x; omega) hc
  have hup : q < n := by
    by_contra! h
    have := Nat.mul_le_mul (show m+1 ≤ p by omega) h
    rw [he, add_mul, one_mul] at this
    unfold x at this
    omega
  have hpp : p.Prime := Nat.minFac_prime (by unfold x; nlinarith)
  refine ⟨p, q, hr, hlo, hup, hpp, ?_, he⟩
  by_contra hq
  have hdx : q ∣ x := ⟨p, by rw [mul_comm, he]⟩
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd q).trans hdx)
  have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) hq
  have hs : Nat.sqrt (4*(n+6)) < q.minFac := by omega
  have := Nat.sqrt_lt.mp hs
  rw [sq] at hsq
  omega

lemma sqrt_bound (a n : ℕ) (ha : a^2 ≤ 4*(n+6)) :
    (a : ℝ) ≤ 2 * Real.sqrt ((n:ℝ)+6) := by
  have ha' : (a:ℝ)^2 ≤ 4*((n:ℝ)+6) := by exact_mod_cast ha
  have hs := Real.sq_sqrt (show 0 ≤ (n:ℝ)+6 by positivity)
  have hp := Real.sqrt_nonneg ((n:ℝ)+6)
  nlinarith

/-- At least one in five sieve survivors is prime under the pair estimate. -/
lemma count_primes (h2 : H2) (n : ℕ) (hn : 3 ≤ n) :
    let B := Nat.sqrt (4 * (n + 6))
    let S := (Finset.Icc 2 B).filter fun m => B < (m*n + 1).minFac
    S.card ≤ 5 * (S.filter fun m => (m*n+1).Prime).card := by
  let B := Nat.sqrt (4 * (n + 6))
  let S := (Finset.Icc 2 B).filter fun m => B < (m*n + 1).minFac
  let I := Finset.Ioo B n
  let T := (I ×ˢ I).filter fun r =>
    r.1 ≤ r.2 ∧ r.1.Prime ∧ r.2.Prime ∧
      2*n+1 ≤ r.1*r.2 ∧ r.1*r.2 ≤ B*n+1 ∧ r.1*r.2 % n = 1
  let bad := S.filter fun m => ¬ (m*n+1).Prime
  have hT : 5 * T.card ≤ 4 * S.card := h2 n hn
  have hsub : bad.image (fun m => m*n+1) ⊆ T.image (fun r => r.1*r.2) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hs
    obtain ⟨hm, hmB⟩ := Finset.mem_Icc.mp hi
    obtain ⟨p, q, hp, hpq, hq, pp, qp, he⟩ :=
      factor_pair m n B hn hm hmB rfl hr hc
    refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hp, by omega⟩,
        Finset.mem_Ioo.mpr ⟨by omega, hq⟩⟩
    · refine ⟨hpq, pp, qp, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [he]
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hmB) _
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hinj : Function.Injective (fun m : ℕ => m*n+1) := by
    intro a b h
    exact Nat.mul_right_cancel (by omega : 0 < n) (Nat.add_right_cancel h)
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun m => (m*n+1).Prime)
  change S.card ≤ 5 * (S.filter fun m => (m*n+1).Prime).card
  unfold bad at hcard
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390117_c2.main := by
  intro h1 h2 n hn
  have witness : ∃ m : ℕ, 1 < m ∧ (m*n+1).Prime ∧ m^2 ≤ 4*(n+6) := by
    by_cases h : 3 ≤ n
    · let B := Nat.sqrt (4 * (n + 6))
      let S := (Finset.Icc 2 B).filter fun m => B < (m*n + 1).minFac
      obtain ⟨m, hm, hr⟩ := h1 n h
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hr⟩⟩
      have hc : S.card ≤ 5 * (S.filter fun m => (m*n+1).Prime).card := count_primes h2 n h
      have hpos' : 0 < (S.filter fun m => (m*n+1).Prime).card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos'
      obtain ⟨hks, hp⟩ := Finset.mem_filter.mp hk
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hks).1
      exact ⟨k, hl, hp, (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' _)⟩
    · exact ⟨2, by decide, by interval_cases n <;> decide, by omega⟩
  obtain ⟨m, hm, hp, hs⟩ := witness
  have hle : a n ≤ m := Nat.sInf_le (s := {m : ℕ | 1 < m ∧ (m*n+1).Prime}) ⟨hm, hp⟩
  exact sqrt_bound _ _ ((Nat.pow_le_pow_left hle 2).trans hs)

end OMA.R_oeis_a390117_c2_R1
