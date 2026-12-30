import OMAStatements.S_oeis_a218980

-- Original proof by @maaaakks (PR #24073).
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a218980.lean (via LTS Wiki)

open OMA.S_oeis_a218980

theorem OMA.solution : type_of% @OMA.S_oeis_a218980.main := by
  refine Set.infinite_iff_exists_gt.2 fun n => ?_
  obtain ⟨p, hp, hpr, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 5) (q := 3) (a := 2) (by decide) (by decide)
  refine ⟨p, ⟨by omega, ?_⟩, by omega⟩
  rintro ⟨x, y, z, hx, hy, hz, e, h⟩
  -- Each proper divisor contributes to the sum left after subtracting u.
  have bound {u d : ℕ} (hd : d ∣ u) (hlt : d < u) : d ≤ ∑ i ∈ u.properDivisors, i :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_properDivisors.2 ⟨hd, hlt⟩)
  have k (u : ℕ) : (1 < u → 1 ≤ ∑ i ∈ u.properDivisors, i) ∧
      (3 < u → 3 ∣ u → 3 ≤ ∑ i ∈ u.properDivisors, i) :=
    ⟨bound (one_dvd u), fun hlt hd => bound hd hlt⟩
  simp only [sigma, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, hpr.properDivisors, Finset.sum_singleton] at h
  have := k x
  have := k y
  have := k z
  unfold Nat.ModEq at hm
  omega
