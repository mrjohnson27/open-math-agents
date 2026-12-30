import OMAStatements.S_mo_268498

-- Reduction mo-268498.R1 of The prime gap 2 and the prime gap 4, are they equally common?
-- Credit: @Aranduil
-- The Hardy-Littlewood prediction for two shifts was pointed out in the
-- original discussion by Douglas Zare. Only a one-sided lower bound and
-- cancellation are needed here. Neither assumes a precise leading constant.

namespace OMA.R_mo_268498_R1

open Filter Topology Finset OMA.S_mo_268498

/-- A lower bound of the predicted order for ordinary cousin prime pairs. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c ≤ (((range X).filter fun p => p.Prime ∧ (p + 4).Prime).card : ℝ) *
      (Real.log X ^ 2 / X)

/-- The signed difference of the two prime correlations is of smaller order. -/
def H2 : Prop :=
  Tendsto (fun X : ℕ =>
    ((((range X).filter fun p => p.Prime ∧ (p + 2).Prime).card : ℝ) -
      ((range X).filter fun p => p.Prime ∧ (p + 4).Prime).card) *
      (Real.log X ^ 2 / X)) atTop (𝓝 0)

/-- Every prime after the one at i is at least the prime at i+1. -/
lemma next_le {i q : ℕ} (hq : q.Prime) (hlt : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : i < Nat.count Nat.Prime q := sm.lt_iff_lt.mp (by rwa [Nat.nth_count hq])
  exact (sm.monotone hi).trans_eq (Nat.nth_count hq)

lemma mod_three {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro he
  have hd := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
  omega

/-- Only the pair 3,7 has an intervening prime. -/
lemma shift_iff (i d : ℕ) (hd : d = 2 ∨ d = 4) :
    let p := Nat.nth Nat.Prime i
    (p.Prime ∧ (p + d).Prime ∧ (d = 4 → p ≠ 3)) ↔
      Nat.nth Nat.Prime (i + 1) - p = d := by
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i + 1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hq : q.Prime := Nat.prime_nth_prime _
  have hlt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  change (p.Prime ∧ (p + d).Prime ∧ (d = 4 → p ≠ 3)) ↔ q - p = d
  constructor
  · rintro ⟨_, hpd, hex⟩
    have hu : q ≤ p + d := next_le hpd (show p < p + d by omega)
    have h1 := hp.eq_two_or_odd
    have h2 := hq.eq_two_or_odd
    have h3 := hpd.eq_two_or_odd
    have hp2 := hp.two_le
    by_contra hn
    have hd4 : d = 4 := by omega
    have hne := hex hd4
    have hp3 : 3 < p := by omega
    have h4 := mod_three hp hp3
    have h5 := mod_three hq (by omega)
    have h6 := mod_three hpd (by omega)
    have hre : q = p + 2 := by omega
    rw [hre] at h5
    rw [hd4] at h6
    have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [Nat.add_mod] at h5 h6
    rcases hpmod with h | h <;> rw [h] at h5 h6
    all_goals omega
  · intro h
    refine ⟨hp, by rwa [show p + d = q by omega], ?_⟩
    intro hd4 hp3
    have h5 : q ≤ 5 := next_le (by decide : Nat.Prime 5) (show p < 5 by omega)
    omega

/-- Change from the first N gaps to lower endpoints strictly below prime N+1. -/
lemma count_shift (d N : ℕ) (hd : d = 2 ∨ d = 4) :
    count d N = ((range (Nat.nth Nat.Prime N)).filter fun p =>
      p.Prime ∧ (p + d).Prime ∧ (d = 4 → p ≠ 3)).card := by
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold count
  apply card_bij (fun k _ => Nat.nth Nat.Prime (k - 1))
  · intro k hk
    obtain ⟨hk', hg⟩ := mem_filter.mp hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp hk'
    refine mem_filter.mpr ⟨mem_range.mpr (sm (by omega)), (shift_iff _ d hd).mpr ?_⟩
    rwa [Nat.sub_add_cancel hl]
  · intro i hi j hj hij
    have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hj' := (mem_Icc.mp (mem_filter.mp hj).1).1
    have he := sm.injective hij
    omega
  · intro p hp
    obtain ⟨hr, h⟩ := mem_filter.mp hp
    have ep := Nat.nth_count h.1
    have hi : Nat.count Nat.Prime p < N := sm.lt_iff_lt.mp (by rw [ep]; exact mem_range.mp hr)
    refine ⟨Nat.count Nat.Prime p + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hi⟩, ?_⟩, ?_⟩
    · rw [Nat.add_sub_cancel]
      apply (shift_iff _ d hd).mp
      simpa only [ep] using h
    · simpa only [Nat.add_sub_cancel] using ep

lemma count_two (N : ℕ) :
    count 2 N = ((range (Nat.nth Nat.Prime N)).filter fun p => p.Prime ∧ (p + 2).Prime).card := by
  simpa using count_shift 2 N (.inl rfl)

lemma count_four (N : ℕ) (hN : 3 < Nat.nth Nat.Prime N) :
    count 4 N + 1 = ((range (Nat.nth Nat.Prime N)).filter fun p => p.Prime ∧ (p + 4).Prime).card := by
  let S := (range (Nat.nth Nat.Prime N)).filter fun p => p.Prime ∧ (p + 4).Prime
  have hs : 3 ∈ S := mem_filter.mpr ⟨mem_range.mpr hN, by decide⟩
  rw [count_shift 4 N (.inr rfl)]
  refine Eq.trans ?_ (card_erase_add_one hs)
  congr 2
  ext p
  simp only [mem_erase, mem_filter]
  tauto

theorem main : H1 → H2 → type_of% @OMA.S_mo_268498.main := by
  rintro ⟨c, hc, h4⟩ hdiff
  unfold H2 at hdiff
  let P := Nat.nth Nat.Prime
  let w := fun N : ℕ => Real.log (P N) ^ 2 / (P N : ℝ)
  have hp : Tendsto P atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hw : Tendsto w atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact hl.comp (tendsto_natCast_atTop_atTop.comp hp)
  -- Add back the single exceptional pair. Its normalized weight vanishes.
  have hs : Tendsto (fun N => ((count 2 N : ℝ) - count 4 N) * w N) atTop (𝓝 0) := by
    have h := (hdiff.comp hp).add hw
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hp.eventually (eventually_gt_atTop 3)] with N hN
    simp only [Function.comp_apply, w, P, ← count_two N, ← count_four N hN,
      Nat.cast_add, Nat.cast_one]
    ring
  have hc' : (0 : ℝ) < c / 2 := by positivity
  have hl : ∀ᶠ N in atTop, c / 2 ≤ (count 4 N : ℝ) * w N := by
    filter_upwards [hp.eventually h4, hp.eventually (eventually_gt_atTop 3),
      hw.eventually (gt_mem_nhds hc')] with N hN hx he
    unfold P at hN
    rw [← count_four N hx, Nat.cast_add, Nat.cast_one] at hN
    change c ≤ ((count 4 N : ℝ) + 1) * w N at hN
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl, Metric.tendsto_nhds.mp hs (ε * (c / 2)) (by positivity)] with N hb hsmall
  rw [Real.dist_eq, sub_zero] at hsmall
  rw [Real.dist_eq]
  have hpos : 0 < (count 4 N : ℝ) * w N := hc'.trans_le hb
  have hd : (count 4 N : ℝ) ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hid : ((count 2 N : ℝ) / count 4 N - 1) * ((count 4 N : ℝ) * w N) =
      ((count 2 N : ℝ) - count 4 N) * w N := by
    field_simp
  apply lt_of_mul_lt_mul_right _ hpos.le
  calc
    _ = |((count 2 N : ℝ) - count 4 N) * w N| := by
      rw [← hid, abs_mul, abs_of_pos hpos]
    _ < ε * (c / 2) := hsmall
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hε.le

end OMA.R_mo_268498_R1
