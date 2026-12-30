import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- H1.R1.H3.R1.H3.R1.H1: Bounded-3 residual (b2 <= 1, b1 <= 1 or c2 <= 1)
-- Credit: @pokemonlover1234
--
-- Proves H1.R1.H3.R1.H3.R1.H1 (genus-0 r(a) = 3 one-sided-leaf Zieve covers with b <= 3, c <= 3, s < min(b3, c3), b2 <= 1, and b1 <= 1 or c2 <= 1) via HasLeafTriple opA/subdivision/split lifts and closed-form 3-chain constructions.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

private def applyPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
  | [] => 1
  | false :: ps => y * applyPath y z ps
  | true :: ps => z * applyPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => y (evalPath y z ps v)
  | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
    applyPath y z ps v = evalPath y z ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private def evalPathFun {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => fy (evalPathFun fy fz ps v)
  | true :: ps, v => fz (evalPathFun fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
    (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
    evalPath y z ps v = evalPathFun fy fz ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [evalPath, evalPathFun, hy, hz, ih]

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private lemma mkBaseOrbit {d : ℕ} (x : Perm (Fin d)) (fx : Fin d → Fin d)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (u : Fin d) (r : ℕ) (hr : 0 < r)
    (hcyc : (fx^[r]) u = u)
    (hmin : ∀ k : Fin r, 0 < k.val → (fx^[k.val]) u ≠ u) :
    oL x u = r ∧ orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hcyc' : (x^[r]) u = u := by rw [hfx_iter]; exact hcyc
  have hmin' : ∀ k : Fin r, 0 < k.val → (x^[k.val]) u ≠ u := fun k hk => by rw [hfx_iter]; exact hmin k hk
  have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u) := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
      have h2 : (x^[a.val]) ((x^[b.val - a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨b.val - a.val, by omega⟩ (show 0 < b.val - a.val by omega)
        ((x.bijective.iterate a.val).1 h2)
    · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
      have h2 : (x^[b.val]) ((x^[a.val - b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨a.val - b.val, by omega⟩ (show 0 < a.val - b.val by omega)
        ((x.bijective.iterate b.val).1 h2)
  have horb : orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
    ext v; simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq; refine ⟨⟨n % r, Nat.mod_lt n hr⟩, ?_⟩
      have hper : ∀ m : ℕ, (x ^ (r * m)) u = u := by
        have hrpow : (x ^ r) u = u := by rw [Equiv.Perm.coe_pow]; exact hcyc'
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hrpow, ih]
      have hdiv : n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
      conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
      rw [Equiv.Perm.coe_pow]
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  exact ⟨by rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], horb⟩

private lemma mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (hfy_val : ∀ v : Fin d, y v = fy v)
    (hfz_val : ∀ v : Fin d, z v = fz v)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v) :
    x * y * z = 1 ∧ Transitive x y z := by
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx; rw [hx_inv, mul_assoc, inv_mul_cancel]
  refine ⟨hxyz, ?_⟩; rw [transitive_iff_yz hxyz]
  let u₀ : Fin d := ⟨0, hd⟩
  intro i j
  have hgi : applyPath y z (paths i) u₀ = i := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
  have hgj : applyPath y z (paths j) u₀ = j := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
  refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
    Subgroup.mul_mem _ (applyPath_mem y z (paths j))
      (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
  change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
  have hinv : (applyPath y z (paths i))⁻¹ i = u₀ :=
    ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
  rw [hinv, hgj]

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a marked edge `(w, v)`. -/
private def HasEdgeAt (d : ℕ) (a b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

/-- 2-edge gluing of an arbitrary `HasEdgeAt` base map onto a `HasMultiTreeEdgeAt`. -/
private lemma glue_2edge_gen {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + ({v₁} + {v₂}) = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
      calc fullCycleType z' + ({v₁} + {v₂})
          = fullCycleType z' + {v₁, v₂} := rfl
        _ = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

-- Write your proof section here (keep 'end <namespace>' at the bottom).

private def HasMultiTreeTwoEdges (d : ℕ) (b c : Multiset ℕ) (w1 v1 w2 v2 : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u1 u2 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u1 = w1 ∧ oL z u1 = v1 ∧ oL y u2 = w2 ∧ oL z u2 = v2 ∧
    ¬ y.SameCycle u1 u2 ∧ ¬ z.SameCycle u1 u2

private lemma hasMultiTreeTwoEdges_cast {d d' w1 v1 w2 v2 : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTreeTwoEdges d b c w1 v1 w2 v2) :
    HasMultiTreeTwoEdges d' b c w1 v1 w2 v2 := by
  subst h; exact ht

private lemma hasMultiTreeTwoEdges_symm {d w1 v1 w2 v2 : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTreeTwoEdges d b c w1 v1 w2 v2) :
    HasMultiTreeTwoEdges d c b v1 w1 v2 w2 := by
  rcases ht with ⟨x, y, z, u1, u2, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j; rcases htr i j with ⟨g, hg, hgi⟩; exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u1, u2, hxyz', htr', ?_, by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hz1], by rw [oL_inv, hy1], by rw [oL_inv, hz2], by rw [oL_inv, hy2],
    fun h => hnz ((sameCycle_inv_iff z u1 u2).mp h), fun h => hny ((sameCycle_inv_iff y u1 u2).mp h)⟩
  rw [fullCycleType_inv, hfx, Nat.add_comm b.card c.card]

/-- Base `d = 3` path with two disjoint edges `(1, 2)` and `(2, 1)`. -/
private lemma hasMultiTreeTwoEdges_base_d3 :
    HasMultiTreeTwoEdges 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 2 1 := by
  let x : Perm (Fin 3) := formPermProd [[0, 1, 2]]
  let y : Perm (Fin 3) := formPermProd [[1, 2]]
  let z : Perm (Fin 3) := formPermProd [[0, 1]]
  let fx : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0
  let fy : Fin 3 → Fin 3 | 0 => 0 | 1 => 2 | 2 => 1
  let fz : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 2
  let paths : Fin 3 → List Bool | 0 => [] | 1 => [true] | 2 => [false, true]
  have hfxv : ∀ v : Fin 3, x v = fx v := fun v => by fin_cases v <;> decide
  have hfyv : ∀ v : Fin 3, y v = fy v := fun v => by fin_cases v <;> decide
  have hfzv : ∀ v : Fin 3, z v = fz v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 3) x y z fy fz fx paths hfyv hfzv hfxv (by decide) (by decide)
  have hfx : fullCycleType x = ({3} : Multiset ℕ) :=
    fullCycleType_of_formPermProd x [[0, 1, 2]] rfl (by decide) (by decide) (by decide)
  have hfy : fullCycleType y = 1 ::ₘ ({2} : Multiset ℕ) := by
    have h := fullCycleType_of_formPermProd y [[1, 2]] rfl (by decide) (by decide) (by decide)
    rw [h]; change 2 ::ₘ {1} = 1 ::ₘ {2}; simp only [← Multiset.singleton_add]; abel
  have hfz : fullCycleType z = 2 ::ₘ ({1} : Multiset ℕ) :=
    fullCycleType_of_formPermProd z [[0, 1]] rfl (by decide) (by decide) (by decide)
  have hy0 : oL y 0 = 1 := (oL_eq_one_iff y 0).mpr (hfyv 0)
  have hz2 : oL z 2 = 1 := (oL_eq_one_iff z 2).mpr (hfzv 2)
  have hy2 : oL y 2 = 2 :=
    (mkBaseOrbit y fy hfyv 2 2 (by omega) (by decide) (by decide)).1
  have hz0 : oL z 0 = 2 :=
    (mkBaseOrbit z fz hfzv 0 2 (by omega) (by decide) (by decide)).1
  refine ⟨x, y, z, 0, 2, hxyz, htr, ?_, hfy, hfz, hy0, hz0, hy2, hz2,
    fun h => by have := oL_of_sameCycle h; omega, fun h => by have := oL_of_sameCycle h; omega⟩
  simpa using hfx

/-- Universal constructor for `HasMultiTreeTwoEdges` when the second edge is `(1, 2)` and
    `w1, v1 ≥ 1, w1 + v1 ≥ 3`: applies `lift_opB` to a `universal_multiTree_edgeAt` on `d - 1` darts. -/
private lemma hasMultiTreeTwoEdges_of_12 {d w1 v1 : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1)
    (hnonempty : 1 ≤ b_rem.card + c_rem.card)
    (hb_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w1 + 1 + b_rem.sum = d) (hcsum : v1 + 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 3 ≤ d) :
    HasMultiTreeTwoEdges d (w1 ::ₘ 1 ::ₘ b_rem) (v1 ::ₘ 2 ::ₘ c_rem) w1 v1 1 2 := by
  have hd_ge4 : 4 ≤ d := by omega
  have ht' : HasMultiTreeEdgeAt (d - 1) (w1 ::ₘ b_rem) (v1 ::ₘ 1 ::ₘ c_rem) w1 v1 := by
    apply universal_multiTree_edgeAt (d - 1) (w := w1) (v := v1) (b_rem := b_rem) (c_rem := 1 ::ₘ c_rem)
    · simp; omega
    · exact hw1
    · exact hv1
    · exact hwv1
    · exact hb_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h; omega; exact hc_pos y h
    · omega
    · simp; omega
    · simp; omega
    · exact Or.inr (Multiset.mem_cons_self 1 c_rem)
  rcases ht' with ⟨x, y, z, u1, hxyz, htr, hfx, hfy, hfz, hyu1, hzu1⟩
  let f' := (w1 ::ₘ b_rem).card + (v1 ::ₘ 1 ::ₘ c_rem).card - 1
  have hf'_eq : f' = b_rem.card + c_rem.card + 2 := by simp [f']; omega
  -- Find a fixed point `u` of `z` disjoint from `u1`'s `z`-cycle:
  have hex_u : ∃ u : Fin (d - 1), oL z u = 1 ∧ ¬ z.SameCycle u u1 := by
    by_cases hv1_eq : v1 = 1
    · -- At least 2 fixed points of `z` exist since `1 ::ₘ 1 ::ₘ c_rem` has `count 1 ≥ 2`:
      have hcnt : 2 ≤ (Finset.univ.filter (fun v : Fin (d - 1) => oL z v = 1)).card := by
        have h1 := (mul_count_fullCycleType z 1).symm
        rw [hfz, hv1_eq] at h1
        have hc2 : 2 ≤ (1 ::ₘ 1 ::ₘ c_rem).count 1 := by simp
        omega
      have hlt : ({u1} : Finset (Fin (d - 1))).card < (Finset.univ.filter (fun v => oL z v = 1)).card := by
        simp; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨u, hu_mem, hu_ne⟩
      have hozu : oL z u = 1 := (Finset.mem_filter.mp hu_mem).2
      have hzu_fix : z u = u := (oL_eq_one_iff z u).mp hozu
      refine ⟨u, hozu, fun hsc => ?_⟩
      have hm : u1 ∈ orbSet z u := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hzu_fix, Finset.mem_singleton] at hm
      exact hu_ne (Finset.mem_singleton.mpr hm.symm)
    · have h1_in : 1 ∈ fullCycleType z := by rw [hfz]; simp
      rcases exists_mem_oL_of_mem_fullCycleType h1_in with ⟨u, hozu⟩
      refine ⟨u, hozu, fun hsc => ?_⟩
      have := oL_of_sameCycle hsc; omega
  rcases hex_u with ⟨u, hozu, hnz_uu1⟩
  -- Since `z u = u` and `d - 1 ≥ 3`, transitivity gives `y u ≠ u`, hence `x (y u) = u ≠ y u`, so `oL x (y u) = f'`!
  have hzu_fix : z u = u := (oL_eq_one_iff z u).mp hozu
  have hyu_ne : y u ≠ u := by
    intro hyu_eq
    have hex_w : ∃ w : Fin (d - 1), w ≠ u := by
      by_contra hall; push Not at hall
      have hc : Fintype.card (Fin (d - 1)) ≤ ({u} : Finset (Fin (d - 1))).card :=
        Finset.card_le_card fun v _ => Finset.mem_singleton.mpr (hall v)
      simp only [Fintype.card_fin, Finset.card_singleton] at hc; omega
    rcases hex_w with ⟨w, hwu⟩
    rcases (transitive_iff_yz hxyz).mp htr u w with ⟨g, hg, hguw⟩
    have hfix : ∀ f ∈ Subgroup.closure ({y, z} : Set (Perm (Fin (d - 1)))), f u = u := by
      intro f hf; induction hf using Subgroup.closure_induction with
      | mem s hs => rcases hs with rfl | rfl; exact hyu_eq; exact hzu_fix
      | one => rfl
      | mul f1 f2 _ _ ih1 ih2 => simp [ih2, ih1]
      | inv f _ ih => have h := perm_inv_apply f u; rwa [ih] at h
    exact hwu (hguw.symm.trans (hfix g hg))
  have hox_yu : oL x (y u) = f' := by
    have hxyu : x (y u) = u := by
      have h1 := congrArg (fun p : Perm (Fin (d - 1)) => p u) hxyz
      simp only [Perm.mul_apply, Perm.one_apply, hzu_fix] at h1; exact h1
    have hne1 : oL x (y u) ≠ 1 := fun h => hyu_ne (((oL_eq_one_iff x (y u)).mp h).symm.trans hxyu)
    have hmem : oL x (y u) ∈ fullCycleType x := oL_mem_fullCycleType x (y u)
    rw [hfx, Multiset.mem_cons] at hmem
    rcases hmem with heq | hrep
    · exact heq
    · exact absurd (Multiset.mem_replicate.mp hrep).2 hne1
  -- Apply `lift_opB` at `u`!
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hoy0, hoz0, hsc_z0, hz_ne, _, hy_keep⟩ := lift_opB hxyz htr u
  let t := swap u.succ (0 : Fin ((d - 1) + 1))
  let ty := swap (y u).succ (0 : Fin ((d - 1) + 1))
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := t * ext0 z
  have hfx_f' : fullCycleType x = f' ::ₘ Multiset.replicate (d - 1 - f') 1 := hfx
  have hfx_eq : fullCycleType x' = (f' + 1) ::ₘ Multiset.replicate ((d - 1) - f') 1 := by
    rw [hfx_f', hox_yu] at hfx'
    have hc : fullCycleType x' + {f'} = ((f' + 1) ::ₘ Multiset.replicate ((d - 1) - f') 1) + {f'} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy_eq : fullCycleType y' = w1 ::ₘ 1 ::ₘ b_rem := by
    rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz_eq : fullCycleType z' = v1 ::ₘ 2 ::ₘ c_rem := by
    rw [hfz, hozu] at hfz'
    have hc : fullCycleType z' + {1} = (v1 ::ₘ 2 ::ₘ c_rem) + {1} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hy'_u1 : oL y' u1.succ = w1 := by rw [(hy_keep u1).1, hyu1]
  have hz'_u1 : oL z' u1.succ = v1 := by rw [(hz_ne u1 hnz_uu1).1, hzu1]
  have hny' : ¬ y'.SameCycle u1.succ 0 := fun hsc => ext0_not_sameCycle_zero y u1 hsc
  have hnz' : ¬ z'.SameCycle u1.succ 0 := fun hsc => (hz_ne u1 hnz_uu1).2 (hsc_z0.trans hsc.symm)
  refine hasMultiTreeTwoEdges_cast (by omega : (d - 1) + 1 = d)
    ⟨x', y', z', u1.succ, 0, hxyz', htr', ?_, hfy_eq, hfz_eq,
      hy'_u1, hz'_u1, hoy0, by rw [hoz0, hozu], hny', hnz'⟩
  have hcard : (w1 ::ₘ 1 ::ₘ b_rem).card + (v1 ::ₘ 2 ::ₘ c_rem).card - 1 = f' + 1 := by
    simp [f']; omega
  have hsub : (d - 1) + 1 - (f' + 1) = (d - 1) - f' := by omega
  rw [hcard, hsub]; exact hfx_eq

private lemma hasMultiTreeTwoEdges_of_21 {d w1 v1 : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1)
    (hnonempty : 1 ≤ b_rem.card + c_rem.card)
    (hb_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w1 + 2 + b_rem.sum = d) (hcsum : v1 + 1 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 3 ≤ d) :
    HasMultiTreeTwoEdges d (w1 ::ₘ 2 ::ₘ b_rem) (v1 ::ₘ 1 ::ₘ c_rem) w1 v1 2 1 :=
  hasMultiTreeTwoEdges_symm (hasMultiTreeTwoEdges_of_12 hv1 hw1 (by omega)
    (by omega) hc_pos hb_pos hcsum hbsum (by omega))

/-- 2-edge glue a `HasMultiTreeEdgeAt` onto the first marked edge `(w1, v1)` of a
    `HasMultiTreeTwoEdges`, leaving the second marked edge `(w2, v2)` untouched as `HasEdgeAt`. -/
private lemma glue_2edge_multiTreeTwoEdges {d1 d2 w1 v1 w1' v1' w2 v2 : ℕ}
    {b1' c1' b2'' c2'' : Multiset ℕ}
    (ht1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ b1') (v1 ::ₘ c1') w1 v1)
    (ht2 : HasMultiTreeTwoEdges d2 (w1' ::ₘ w2 ::ₘ b2'') (v1' ::ₘ v2 ::ₘ c2'') w1' v1' w2 v2) :
    HasEdgeAt (d1 + d2)
      (((b1'.card + c1'.card + 1) ::ₘ Multiset.replicate (d1 - (b1'.card + c1'.card + 1)) 1) +
       ((b2''.card + c2''.card + 3) ::ₘ Multiset.replicate (d2 - (b2''.card + c2''.card + 3)) 1))
      ((w1 + w1') ::ₘ w2 ::ₘ (b1' + b2''))
      ((v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'')) w2 v2 := by
  rcases ht1 with ⟨x1, y1, z1, u1, hxyz1, htr1, hfx1, hfy1, hfz1, hyu1, hzu1⟩
  rcases ht2 with ⟨x2, y2, z2, u2a, u2b, hxyz2, htr2, hfx2, hfy2, hfz2, hy2a, hz2a, hy2b, hz2b, hny2, hnz2⟩
  let e1 : Fin (d1 + d2) := finSumFinEquiv (Sum.inl u1)
  let e2 : Fin (d1 + d2) := finSumFinEquiv (Sum.inr u2a)
  let eb : Fin (d1 + d2) := finSumFinEquiv (Sum.inr u2b)
  let τ := swap e1 e2
  let x' := permSum x1 x2
  let y' := permSum y1 y2 * τ
  let z' := τ * permSum z1 z2
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x1 x2 * permSum y1 y2 * (τ * τ) * permSum z1 z2 := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x1 * y1 * z1) (x2 * y2 * z2) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz1, hxyz2, permSum_one]
  have htr' : Transitive x' y' z' := glue_2edge_transitive hxyz1 hxyz2 htr1 htr2 u1 u2a
  have hfx' : fullCycleType x' =
      ((b1'.card + c1'.card + 1) ::ₘ Multiset.replicate (d1 - (b1'.card + c1'.card + 1)) 1) +
      ((b2''.card + c2''.card + 3) ::ₘ Multiset.replicate (d2 - (b2''.card + c2''.card + 3)) 1) := by
    rw [show x' = permSum x1 x2 from rfl, permSum_fullCycleType, hfx1, hfx2]
    have h1 : (w1 ::ₘ b1').card + (v1 ::ₘ c1').card - 1 = b1'.card + c1'.card + 1 := by simp; omega
    have h2 : (w1' ::ₘ w2 ::ₘ b2'').card + (v1' ::ₘ v2 ::ₘ c2'').card - 1 = b2''.card + c2''.card + 3 := by simp; omega
    rw [h1, h2]
  have hny : ¬ (permSum y1 y2).SameCycle e1 e2 := permSum_not_sameCycle_lr y1 y2 u1 u2a
  have hnz : ¬ (permSum z1 z2).SameCycle e1 e2 := permSum_not_sameCycle_lr z1 z2 u1 u2a
  have hfy' : fullCycleType y' = (w1 + w1') ::ₘ w2 ::ₘ (b1' + b2'') := by
    have h := fullCycleType_mul_swap (permSum y1 y2) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy1, hfy2, hyu1, hy2a] at h
    have hc : fullCycleType y' + ({w1} + {w1'}) = ((w1 + w1') ::ₘ w2 ::ₘ (b1' + b2'')) + ({w1} + {w1'}) := by
      calc fullCycleType y' + ({w1} + {w1'}) = fullCycleType y' + {w1, w1'} := rfl
        _ = (w1 ::ₘ b1') + (w1' ::ₘ w2 ::ₘ b2'') + {w1 + w1'} := h
        _ = ((w1 + w1') ::ₘ w2 ::ₘ (b1' + b2'')) + ({w1} + {w1'}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz' : fullCycleType z' = (v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'') := by
    have h := fullCycleType_swap_mul (permSum z1 z2) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz1, hfz2, hzu1, hz2a] at h
    have hc : fullCycleType z' + ({v1} + {v1'}) = ((v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'')) + ({v1} + {v1'}) := by
      calc fullCycleType z' + ({v1} + {v1'}) = fullCycleType z' + {v1, v1'} := rfl
        _ = (v1 ::ₘ c1') + (v1' ::ₘ v2 ::ₘ c2'') + {v1 + v1'} := h
        _ = ((v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'')) + ({v1} + {v1'}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hny_eb1 : ¬ (permSum y1 y2).SameCycle e1 eb := permSum_not_sameCycle_lr y1 y2 u1 u2b
  have hny_eb2 : ¬ (permSum y1 y2).SameCycle e2 eb := fun h => hny2 ((permSum_sameCycle_inr y1 y2 u2a u2b).mp h)
  have hnz_eb1 : ¬ (permSum z1 z2).SameCycle e1 eb := permSum_not_sameCycle_lr z1 z2 u1 u2b
  have hnz_eb2 : ¬ (permSum z1 z2).SameCycle e2 eb := fun h => hnz2 ((permSum_sameCycle_inr z1 z2 u2a u2b).mp h)
  have hy'_eb : oL y' eb = w2 := by
    rw [oL_mul_swap_other (permSum y1 y2) hny_eb1 hny_eb2, permSum_oL_inr, hy2b]
  have hz'_eb : oL z' eb = v2 := by
    rw [oL_swap_mul_other (permSum z1 z2) hnz_eb1 hnz_eb2, permSum_oL_inr, hz2b]
  exact ⟨x', y', z', eb, hxyz', htr', hfx', hfy', hfz', hy'_eb, hz'_eb⟩

/-- 3-multi-tree chain gluer: glues `T_1`, `T_2`, `T_3` across two `(3, 3)` hubs. -/
private lemma chain2hub_glue {d1 d2 d3 w1 v1 w2a v2a w2b v2b w3 v3 : ℕ}
    {b1' c1' b2'' c2'' b3' c3' : Multiset ℕ}
    (hw12 : w1 + w2a = 3) (hv12 : v1 + v2a = 3)
    (hw23 : w2b + w3 = 3) (hv23 : v2b + v3 = 3)
    (ht1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ b1') (v1 ::ₘ c1') w1 v1)
    (ht2 : HasMultiTreeTwoEdges d2 (w2a ::ₘ w2b ::ₘ b2'') (v2a ::ₘ v2b ::ₘ c2'') w2a v2a w2b v2b)
    (ht3 : HasMultiTreeEdgeAt d3 (w3 ::ₘ b3') (v3 ::ₘ c3') w3 v3) :
    ∃ x y z : Perm (Fin (d1 + d2 + d3)),
      fullCycleType x =
        (b1'.card + c1'.card + 1) ::ₘ (b2''.card + c2''.card + 3) ::ₘ (b3'.card + c3'.card + 1) ::ₘ
        Multiset.replicate ((d1 - (b1'.card + c1'.card + 1)) +
                            (d2 - (b2''.card + c2''.card + 3)) +
                            (d3 - (b3'.card + c3'.card + 1))) 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ (b1' + b2'' + b3') ∧
      fullCycleType z = 3 ::ₘ 3 ::ₘ (c1' + c2'' + c3') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h12 := glue_2edge_multiTreeTwoEdges ht1 ht2
  have h12' : HasEdgeAt (d1 + d2)
      (((b1'.card + c1'.card + 1) ::ₘ Multiset.replicate (d1 - (b1'.card + c1'.card + 1)) 1) +
       ((b2''.card + c2''.card + 3) ::ₘ Multiset.replicate (d2 - (b2''.card + c2''.card + 3)) 1))
      (w2b ::ₘ (3 ::ₘ (b1' + b2''))) (v2b ::ₘ (3 ::ₘ (c1' + c2''))) w2b v2b := by
    rw [hw12, hv12] at h12
    have hb : (3 ::ₘ w2b ::ₘ (b1' + b2'')) = w2b ::ₘ 3 ::ₘ (b1' + b2'') := by
      simp only [← Multiset.singleton_add]; abel
    have hc : (3 ::ₘ v2b ::ₘ (c1' + c2'')) = v2b ::ₘ 3 ::ₘ (c1' + c2'') := by
      simp only [← Multiset.singleton_add]; abel
    rw [hb, hc] at h12; exact h12
  rcases glue_2edge_gen h12' ht3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, Multiset.replicate_add, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hw23]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hv23]; simp only [← Multiset.singleton_add]; abel

/-- 3-integer decoupling lemma: for `d1 + d2 + d3 = B3 - B1` (`B3, B1 : ℕ`),
    `max 0 d1 + max 0 d2 + max 0 d3 ≤ B3` iff `-B1 ≤ di ≤ B3` for every `i ∈ {1, 2, 3}`! -/
private lemma sum_pos_le_of_box3 {d1 d2 d3 : ℤ} {B3 B1 : ℕ}
    (hsum : d1 + d2 + d3 = (B3 : ℤ) - (B1 : ℤ))
    (h1 : -(B1 : ℤ) ≤ d1 ∧ d1 ≤ (B3 : ℤ))
    (h2 : -(B1 : ℤ) ≤ d2 ∧ d2 ≤ (B3 : ℤ))
    (h3 : -(B1 : ℤ) ≤ d3 ∧ d3 ≤ (B3 : ℤ)) :
    max 0 d1 + max 0 d2 + max 0 d3 ≤ (B3 : ℤ) ∧
    max 0 (-d1) + max 0 (-d2) + max 0 (-d3) ≤ (B1 : ℤ) := by
  omega

/-- Also handle `B1 = 0` for `HasMultiTreeEdgeAt d (w :: b_rem) (v :: c_rem) w v` when `(w, v) ∈ {(1, 2), (2, 1)}`:
    using `multiTree_to_edge_1v` / `multiTree_to_edge_w1` + `universal_multiTree`, NO leaf in `b_rem ∨ c_rem`
    is needed at all (because `v - 1 = 1` or `w - 1 = 1` supplies the `1` to `universal_multiTree`!!)! -/
private lemma multiTreeEdgeAt_321_uncond {d w v B3 B2 B1 C3 C2 : ℕ}
    (hwv : (w = 1 ∧ v = 2) ∨ (w = 2 ∧ v = 1))
    (hnonempty : 1 ≤ B3 + B2 + B1 + C3 + C2)
    (hbsum : w + 3 * B3 + 2 * B2 + B1 = d)
    (hcsum : v + 3 * C3 + 2 * C2 = d)
    (hle : B3 + B2 + B1 + C3 + C2 + 1 ≤ d) :
    HasMultiTreeEdgeAt d
      (w ::ₘ (Multiset.replicate B3 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1))
      (v ::ₘ (Multiset.replicate C3 3 + Multiset.replicate C2 2)) w v := by
  let br : Multiset ℕ := Multiset.replicate B3 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1
  let cr : Multiset ℕ := Multiset.replicate C3 3 + Multiset.replicate C2 2
  have hbr_card : br.card = B3 + B2 + B1 := by simp [br]
  have hcr_card : cr.card = C3 + C2 := by simp [cr]
  have hbr_sum : br.sum = 3 * B3 + 2 * B2 + B1 := by simp [br]; clear * -; omega
  have hcr_sum : cr.sum = 3 * C3 + 2 * C2 := by simp [cr]; clear * -; omega
  have hbr_pos : ∀ x ∈ br, 0 < x := fun x hx => by
    simp only [br, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
  have hcr_pos : ∀ y ∈ cr, 0 < y := fun y hy => by
    simp only [cr, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  rcases hwv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hbr_ne : br ≠ 0 := by
      intro h0; have hs := congrArg Multiset.sum h0; simp [hbr_sum] at hs
      clear * - hbsum hcsum hnonempty hs; omega
    have hmt : HasMultiTree (d - 1) br (1 ::ₘ cr) :=
      universal_multiTree (br.card + (1 ::ₘ cr).card) rfl hbr_ne Multiset.cons_ne_zero
        hbr_pos (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => h ▸ Nat.zero_lt_one) (hcr_pos y))
        (by rw [hbr_sum]; clear * - hbsum; omega) (by simp [hcr_sum]; clear * - hcsum; omega)
        (by rw [multiset_gcd_eq_one_of_mem_one (by simp), one_mul, Multiset.card_cons, hbr_card, hcr_card]
            clear * - hle hbsum hcsum hnonempty; omega)
    exact multiTree_to_edge_1v (by decide) (by clear * - hbsum hcsum hnonempty; omega)
      (by rw [hbr_card, hcr_card]; clear * - hle; omega) hmt
  · have hcr_ne : cr ≠ 0 := by
      intro h0; have hs := congrArg Multiset.sum h0; simp [hcr_sum] at hs
      clear * - hbsum hcsum hnonempty hs; omega
    have hmt : HasMultiTree (d - 1) (1 ::ₘ br) cr :=
      universal_multiTree ((1 ::ₘ br).card + cr.card) rfl Multiset.cons_ne_zero hcr_ne
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.zero_lt_one) (hbr_pos x)) hcr_pos
        (by simp [hbr_sum]; clear * - hbsum; omega) (by rw [hcr_sum]; clear * - hcsum; omega)
        (by rw [multiset_gcd_eq_one_of_mem_one (by simp), one_mul, Multiset.card_cons, hbr_card, hcr_card]
            clear * - hle hbsum hcsum hnonempty; omega)
    exact multiTree_to_edge_w1 (by decide) (by clear * - hbsum hcsum hnonempty; omega)
      (by rw [hbr_card, hcr_card]; clear * - hle; omega) hmt

private lemma split_cap3 {rem cap1 cap2 cap3 : ℕ} (hle : rem ≤ cap1 + cap2 + cap3) :
    ∃ k1 k2 k3 : ℕ, k1 ≤ cap1 ∧ k2 ≤ cap2 ∧ k3 ≤ cap3 ∧ k1 + k2 + k3 = rem := by
  refine ⟨min rem cap1, min (rem - min rem cap1) cap2, rem - min rem cap1 - min (rem - min rem cap1) cap2,
    ?_, ?_, ?_, ?_⟩ <;> omega

private lemma bin_B_counts {x k : ℕ} {dB : ℤ}
    (_habs : |dB| ≤ (x : ℤ)) (hk : (k : ℤ) ≤ ((x : ℤ) - |dB|) / 2) :
    ∃ B3 B2 B1 : ℕ,
      B3 + B2 + B1 = x ∧
      (B3 : ℤ) - (B1 : ℤ) = dB ∧
      (B3 : ℤ) = max 0 dB + k ∧
      (B1 : ℤ) = max 0 (-dB) + k := by
  rcases le_total 0 dB with h | h
  · rw [abs_of_nonneg h] at hk
    refine ⟨(max 0 dB).toNat + k, x - ((max 0 dB).toNat + k) - ((max 0 (-dB)).toNat + k),
      (max 0 (-dB)).toNat + k, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [abs_of_nonpos h] at hk
    refine ⟨(max 0 dB).toNat + k, x - ((max 0 dB).toNat + k) - ((max 0 (-dB)).toNat + k),
      (max 0 (-dB)).toNat + k, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma bin_C_counts {y : ℕ} {c3z : ℤ} (h0 : 0 ≤ c3z) (hle : c3z ≤ y) :
    ∃ C3 C2 : ℕ, (C3 : ℤ) = c3z ∧ C3 + C2 = y :=
  ⟨c3z.toNat, y - c3z.toNat, by omega, by omega⟩

private lemma chain3_edge_assign {del1 del2 del3 : ℤ}
    (hdel1 : del1 = 1 ∨ del1 = -1) (hdel3 : del3 = 1 ∨ del3 = -1) (hdel2 : del1 + del2 + del3 = 0) :
    ∃ w1 v1 w2a v2a w3 v3 w2b v2b : ℕ,
      ((w1 = 1 ∧ v1 = 2) ∨ (w1 = 2 ∧ v1 = 1)) ∧
      ((w3 = 1 ∧ v3 = 2) ∨ (w3 = 2 ∧ v3 = 1)) ∧
      w1 + w2a = 3 ∧ v1 + v2a = 3 ∧ w2b + w3 = 3 ∧ v2b + v3 = 3 ∧
      (w1 : ℤ) = (if del1 = 1 then 1 else 2) ∧ (v1 : ℤ) = (if del1 = 1 then 2 else 1) ∧
      (w3 : ℤ) = (if del3 = 1 then 1 else 2) ∧ (v3 : ℤ) = (if del3 = 1 then 2 else 1) ∧
      (w2a + w2b : ℤ) = 3 - del2 / 2 ∧ (v2a + v2b : ℤ) = 3 + del2 / 2 := by
  rcases hdel1 with rfl | rfl <;> rcases hdel3 with rfl | rfl
  · have : del2 = -2 := by omega
    subst this; exact ⟨1, 2, 2, 1, 1, 2, 2, 1, by simp⟩
  · have : del2 = 0 := by omega
    subst this; exact ⟨1, 2, 2, 1, 2, 1, 1, 2, by simp⟩
  · have : del2 = 0 := by omega
    subst this; exact ⟨2, 1, 1, 2, 1, 2, 2, 1, by simp⟩
  · have : del2 = 2 := by omega
    subst this; exact ⟨2, 1, 1, 2, 2, 1, 1, 2, by simp⟩

private lemma chain3_bin_C_and_dB {f1 f2 f3 s B3 B2 B1 C3 C2 : ℕ}
    {del1 del2 del3 : ℤ} {s1 s2 s3 x1 x2 x3 : ℕ}
    (hdel1 : del1 = 1 ∨ del1 = -1) (hdel3 : del3 = 1 ∨ del3 = -1) (hdel2 : del1 + del2 + del3 = 0)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hs_sum : s1 + s2 + s3 = s) (hx_sum : x1 + x2 + x3 = B3 + B2 + B1)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hx1_bounds :
      (if del1 = 1 then 1 else 0) ≤ x1 ∧ x1 ≤ (if del1 = 1 then f1 - 1 else f1 - 2) ∧
      ((f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1) ≤ 2 * (x1 : ℤ) ∧
      3 * (x1 : ℤ) ≤ 2 * (f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1 ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ≤ 3 * (x1 : ℤ) ∧
      (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x1 : ℤ) ∧
      2 * (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) + (B1 : ℤ))
    (hx2_bounds :
      (if del2 = 2 then 1 else 0) ≤ x2 ∧ x2 ≤ (f2 - 3) - (if del2 = -2 then 1 else 0) ∧
      ((f2 - 3 : ℤ) + del2 / 2 - s2) ≤ 2 * (x2 : ℤ) ∧
      3 * (x2 : ℤ) ≤ 2 * (f2 - 3 : ℤ) + del2 / 2 - s2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 ≤ 3 * (x2 : ℤ) ∧
      (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 - (B3 : ℤ) ≤ 2 * (x2 : ℤ) ∧
      2 * (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 + (B1 : ℤ))
    (hx3_bounds :
      (if del3 = 1 then 1 else 0) ≤ x3 ∧ x3 ≤ (if del3 = 1 then f3 - 1 else f3 - 2) ∧
      ((f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3) ≤ 2 * (x3 : ℤ) ∧
      3 * (x3 : ℤ) ≤ 2 * (f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3 ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ≤ 3 * (x3 : ℤ) ∧
      (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x3 : ℤ) ∧
      2 * (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dB1 : ℤ := (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1)
      let dB2 : ℤ := (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2
      let dB3 : ℤ := (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2) :
    ∃ (w1 v1 w2a v2a w3 v3 w2b v2b y1 y2 y3 C3_1 C2_1 C3_2 C2_2 C3_3 C2_3 : ℕ) (dB1 dB2 dB3 : ℤ),
      ((w1 = 1 ∧ v1 = 2) ∨ (w1 = 2 ∧ v1 = 1)) ∧
      ((w3 = 1 ∧ v3 = 2) ∨ (w3 = 2 ∧ v3 = 1)) ∧
      w1 + w2a = 3 ∧ v1 + v2a = 3 ∧ w2b + w3 = 3 ∧ v2b + v3 = 3 ∧
      x1 + y1 = f1 - 1 ∧ x2 + y2 = f2 - 3 ∧ x3 + y3 = f3 - 1 ∧
      C3_1 + C2_1 = y1 ∧ C3_2 + C2_2 = y2 ∧ C3_3 + C2_3 = y3 ∧
      v1 + 3 * C3_1 + 2 * C2_1 = f1 + s1 ∧
      v2a + v2b + 3 * C3_2 + 2 * C2_2 = f2 + s2 ∧
      v3 + 3 * C3_3 + 2 * C2_3 = f3 + s3 ∧
      C3_1 + C3_2 + C3_3 = C3 ∧ C2_1 + C2_2 + C2_3 = C2 ∧
      (w1 : ℤ) + 2 * x1 + dB1 = f1 + s1 ∧
      (w2a + w2b : ℤ) + 2 * x2 + dB2 = f2 + s2 ∧
      (w3 : ℤ) + 2 * x3 + dB3 = f3 + s3 ∧
      dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ) ∧
      max 0 dB1 + max 0 dB2 + max 0 dB3 ≤ (B3 : ℤ) ∧
      |dB1| ≤ (x1 : ℤ) ∧ |dB2| ≤ (x2 : ℤ) ∧ |dB3| ≤ (x3 : ℤ) ∧
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2 := by
  rcases chain3_edge_assign hdel1 hdel3 hdel2 with
    ⟨w1, v1, w2a, v2a, w3, v3, w2b, v2b, hwv1, hwv3, hw12, hv12, hw23, hv23, hw1z, hv1z, hw3z, hv3z, hw2z, hv2z⟩
  obtain ⟨y1, hy1⟩ : ∃ y1 : ℕ, x1 + y1 = f1 - 1 := ⟨f1 - 1 - x1, by clear * - hf1 hx1_bounds; omega⟩
  obtain ⟨y2, hy2⟩ : ∃ y2 : ℕ, x2 + y2 = f2 - 3 := ⟨f2 - 3 - x2, by clear * - hf2 hx2_bounds; omega⟩
  obtain ⟨y3, hy3⟩ : ∃ y3 : ℕ, x3 + y3 = f3 - 1 := ⟨f3 - 1 - x3, by clear * - hf3 hx3_bounds; omega⟩
  rcases bin_C_counts (y := y1) (c3z := (s1 : ℤ) + x1 - y1 - (v1 - 1 : ℤ))
    (by clear * - hf1 hy1 hv1z hx1_bounds; omega) (by clear * - hf1 hy1 hv1z hx1_bounds; omega) with ⟨C3_1, C2_1, hC3_1, hC1_sum⟩
  rcases bin_C_counts (y := y2) (c3z := (s2 : ℤ) + x2 - y2 - del2 / 2)
    (by clear * - hf2 hy2 hx2_bounds; omega) (by clear * - hf2 hy2 hx2_bounds; omega) with ⟨C3_2, C2_2, hC3_2, hC2_sum⟩
  rcases bin_C_counts (y := y3) (c3z := (s3 : ℤ) + x3 - y3 - (v3 - 1 : ℤ))
    (by clear * - hf3 hy3 hv3z hx3_bounds; omega) (by clear * - hf3 hy3 hv3z hx3_bounds; omega) with ⟨C3_3, C2_3, hC3_3, hC3_sum⟩
  obtain ⟨dB1, hdB1⟩ : ∃ dB1 : ℤ, dB1 = (s1 : ℤ) + y1 - x1 - (w1 - 1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨dB2, hdB2⟩ : ∃ dB2 : ℤ, dB2 = (s2 : ℤ) + y2 - x2 + del2 / 2 := ⟨_, rfl⟩
  obtain ⟨dB3, hdB3⟩ : ∃ dB3 : ℤ, dB3 = (s3 : ℤ) + y3 - x3 - (w3 - 1 : ℤ) := ⟨_, rfl⟩
  have hcw : (w1 : ℤ) - 1 + ((w3 : ℤ) - 1) - del2 / 2 = 1 := by clear * - hdel1 hdel3 hdel2 hw1z hw3z; omega
  have hcv : (v1 : ℤ) - 1 + ((v3 : ℤ) - 1) + del2 / 2 = 1 := by clear * - hdel1 hdel3 hdel2 hv1z hv3z; omega
  have hC3_tot : C3_1 + C3_2 + C3_3 = C3 := by
    clear * - hf1 hf2 hf3 hy1 hy2 hy3 hs_sum hx_sum hN_sum h2s h2diff hC3_1 hC3_2 hC3_3 hcv; omega
  have hC2_tot : C2_1 + C2_2 + C2_3 = C2 := by
    clear * - hf1 hf2 hf3 hy1 hy2 hy3 hC1_sum hC2_sum hC3_sum hx_sum hN_sum hC3_tot; omega
  have hdB_sum : dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ) := by
    clear * - hf1 hf2 hf3 hy1 hy2 hy3 hs_sum hx_sum hN_sum h2s h2diff hdB1 hdB2 hdB3 hcw; omega
  have hbox := sum_pos_le_of_box3 hdB_sum
    (by clear * - hf1 hy1 hw1z hdB1 hx1_bounds; omega)
    (by clear * - hf2 hy2 hdB2 hx2_bounds; omega)
    (by clear * - hf3 hy3 hw3z hdB3 hx3_bounds; omega)
  have hdB1_eq : (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1) = dB1 := by
    clear * - hf1 hy1 hw1z hdB1; omega
  have hdB2_eq : (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2 = dB2 := by
    clear * - hf2 hy2 hdB2; omega
  have hdB3_eq : (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1) = dB3 := by
    clear * - hf3 hy3 hw3z hdB3; omega
  dsimp only at hcap; rw [hdB1_eq, hdB2_eq, hdB3_eq] at hcap
  exact ⟨w1, v1, w2a, v2a, w3, v3, w2b, v2b, y1, y2, y3, C3_1, C2_1, C3_2, C2_2, C3_3, C2_3, dB1, dB2, dB3,
    hwv1, hwv3, hw12, hv12, hw23, hv23, hy1, hy2, hy3, hC1_sum, hC2_sum, hC3_sum,
    by clear * - hf1 hy1 hC3_1 hC1_sum; omega,
    by clear * - hf2 hy2 hv2z hC3_2 hC2_sum; omega,
    by clear * - hf3 hy3 hC3_3 hC3_sum; omega,
    hC3_tot, hC2_tot,
    by clear * - hf1 hy1 hdB1; omega,
    by clear * - hf2 hy2 hw2z hdB2; omega,
    by clear * - hf3 hy3 hdB3; omega,
    hdB_sum, hbox.1,
    by rw [abs_le]; clear * - hf1 hy1 hw1z hdB1 hx1_bounds; omega,
    by rw [abs_le]; clear * - hf2 hy2 hdB2 hx2_bounds; omega,
    by rw [abs_le]; clear * - hf3 hy3 hw3z hdB3 hx3_bounds; omega,
    hcap⟩

private lemma chain3_B_split {B3 B2 B1 x1 x2 x3 : ℕ} {dB1 dB2 dB3 : ℤ}
    (hx_sum : x1 + x2 + x3 = B3 + B2 + B1)
    (hdB_sum : dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ))
    (hbox : max 0 dB1 + max 0 dB2 + max 0 dB3 ≤ (B3 : ℤ))
    (habs1 : |dB1| ≤ (x1 : ℤ)) (habs2 : |dB2| ≤ (x2 : ℤ)) (habs3 : |dB3| ≤ (x3 : ℤ))
    (hcap : (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
      ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2) :
    ∃ B3_1 B2_1 B1_1 B3_2 B2_2 B1_2 B3_3 B2_3 B1_3 : ℕ,
      B3_1 + B2_1 + B1_1 = x1 ∧ (B3_1 : ℤ) - B1_1 = dB1 ∧
      B3_2 + B2_2 + B1_2 = x2 ∧ (B3_2 : ℤ) - B1_2 = dB2 ∧
      B3_3 + B2_3 + B1_3 = x3 ∧ (B3_3 : ℤ) - B1_3 = dB3 ∧
      B3_1 + B3_2 + B3_3 = B3 ∧ B2_1 + B2_2 + B2_3 = B2 ∧ B1_1 + B1_2 + B1_3 = B1 := by
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, (rem : ℤ) = (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) :=
    ⟨((B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3)).toNat, by clear * - hbox; omega⟩
  obtain ⟨cap1, hcap1⟩ : ∃ cap1 : ℕ, (cap1 : ℤ) = ((x1 : ℤ) - |dB1|) / 2 :=
    ⟨(((x1 : ℤ) - |dB1|) / 2).toNat, by clear * - habs1; omega⟩
  obtain ⟨cap2, hcap2⟩ : ∃ cap2 : ℕ, (cap2 : ℤ) = ((x2 : ℤ) - |dB2|) / 2 :=
    ⟨(((x2 : ℤ) - |dB2|) / 2).toNat, by clear * - habs2; omega⟩
  obtain ⟨cap3, hcap3⟩ : ∃ cap3 : ℕ, (cap3 : ℤ) = ((x3 : ℤ) - |dB3|) / 2 :=
    ⟨(((x3 : ℤ) - |dB3|) / 2).toNat, by clear * - habs3; omega⟩
  rcases split_cap3 (rem := rem) (cap1 := cap1) (cap2 := cap2) (cap3 := cap3)
    (by clear * - hcap hrem hcap1 hcap2 hcap3; omega) with ⟨k1, k2, k3, hk1, hk2, hk3, hksum⟩
  rcases bin_B_counts (k := k1) habs1 (by clear * - hk1 hcap1; omega) with ⟨B3_1, B2_1, B1_1, hB1f, hB1d, hB1_3, _⟩
  rcases bin_B_counts (k := k2) habs2 (by clear * - hk2 hcap2; omega) with ⟨B3_2, B2_2, B1_2, hB2f, hB2d, hB2_3, _⟩
  rcases bin_B_counts (k := k3) habs3 (by clear * - hk3 hcap3; omega) with ⟨B3_3, B2_3, B1_3, hB3f, hB3d, hB3_3, _⟩
  have hB3_tot : B3_1 + B3_2 + B3_3 = B3 := by clear * - hB1_3 hB2_3 hB3_3 hksum hrem; omega
  have hB1_tot : B1_1 + B1_2 + B1_3 = B1 := by clear * - hB1d hB2d hB3d hdB_sum hB3_tot; omega
  have hB2_tot : B2_1 + B2_2 + B2_3 = B2 := by clear * - hB1f hB2f hB3f hx_sum hB3_tot hB1_tot; omega
  exact ⟨B3_1, B2_1, B1_1, B3_2, B2_2, B1_2, B3_3, B2_3, B1_3,
    hB1f, hB1d, hB2f, hB2d, hB3f, hB3d, hB3_tot, hB2_tot, hB1_tot⟩

/-- Exact 3-bin decoupling driver for `3-chain`: given `(s1, s2, s3)` and `(x1, x2, x3)` satisfying
    the decoupled per-bin inequalities plus `B3 - sum_pos ≤ cap`, builds the `3-chain` realization! -/
private lemma chain3_of_3bin_witness {d f1 f2 f3 s B3 B2 B1 C3 C2 : ℕ}
    {del1 del2 del3 : ℤ} {s1 s2 s3 x1 x2 x3 : ℕ}
    (hdel1 : del1 = 1 ∨ del1 = -1)
    (hdel3 : del3 = 1 ∨ del3 = -1)
    (hdel2 : del1 + del2 + del3 = 0)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hd_eq : f1 + f2 + f3 + s = d)
    (hs_sum : s1 + s2 + s3 = s)
    (hx_sum : x1 + x2 + x3 = B3 + B2 + B1)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hx1_bounds :
      (if del1 = 1 then 1 else 0) ≤ x1 ∧ x1 ≤ (if del1 = 1 then f1 - 1 else f1 - 2) ∧
      ((f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1) ≤ 2 * (x1 : ℤ) ∧
      3 * (x1 : ℤ) ≤ 2 * (f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1 ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ≤ 3 * (x1 : ℤ) ∧
      (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x1 : ℤ) ∧
      2 * (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) + (B1 : ℤ))
    (hx2_bounds :
      (if del2 = 2 then 1 else 0) ≤ x2 ∧ x2 ≤ (f2 - 3) - (if del2 = -2 then 1 else 0) ∧
      ((f2 - 3 : ℤ) + del2 / 2 - s2) ≤ 2 * (x2 : ℤ) ∧
      3 * (x2 : ℤ) ≤ 2 * (f2 - 3 : ℤ) + del2 / 2 - s2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 ≤ 3 * (x2 : ℤ) ∧
      (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 - (B3 : ℤ) ≤ 2 * (x2 : ℤ) ∧
      2 * (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 + (B1 : ℤ))
    (hx3_bounds :
      (if del3 = 1 then 1 else 0) ≤ x3 ∧ x3 ≤ (if del3 = 1 then f3 - 1 else f3 - 2) ∧
      ((f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3) ≤ 2 * (x3 : ℤ) ∧
      3 * (x3 : ℤ) ≤ 2 * (f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3 ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ≤ 3 * (x3 : ℤ) ∧
      (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x3 : ℤ) ∧
      2 * (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dB1 : ℤ := (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1)
      let dB2 : ℤ := (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2
      let dB3 : ℤ := (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases chain3_bin_C_and_dB hdel1 hdel3 hdel2 hf1 hf2 hf3 hs_sum hx_sum hN_sum h2s h2diff
      hx1_bounds hx2_bounds hx3_bounds hcap with
    ⟨w1, v1, w2a, v2a, w3, v3, w2b, v2b, y1, y2, y3, C3_1, C2_1, C3_2, C2_2, C3_3, C2_3, dB1, dB2, dB3,
      hwv1, hwv3, hw12, hv12, hw23, hv23, hy1, hy2, hy3, hC1_sum, hC2_sum, hC3_sum,
      hc1_d, hc2_d, hc3_d, hC3_tot, hC2_tot, hb1_z, hb2_z, hb3_z, hdB_sum, hbox, habs1, habs2, habs3, hcap'⟩
  rcases chain3_B_split hx_sum hdB_sum hbox habs1 habs2 habs3 hcap' with
    ⟨B3_1, B2_1, B1_1, B3_2, B2_2, B1_2, B3_3, B2_3, B1_3,
      hB1f, hB1d, hB2f, hB2d, hB3f, hB3d, hB3_tot, hB2_tot, hB1_tot⟩
  have hb1_d : w1 + 3 * B3_1 + 2 * B2_1 + B1_1 = f1 + s1 := by clear * - hb1_z hB1f hB1d; omega
  have hb2_d : w2a + w2b + 3 * B3_2 + 2 * B2_2 + B1_2 = f2 + s2 := by clear * - hb2_z hB2f hB2d; omega
  have hb3_d : w3 + 3 * B3_3 + 2 * B2_3 + B1_3 = f3 + s3 := by clear * - hb3_z hB3f hB3d; omega
  have h1_card : B3_1 + B2_1 + B1_1 + C3_1 + C2_1 + 1 = f1 := by clear * - hf1 hy1 hB1f hC1_sum; omega
  have h2_card : B3_2 + B2_2 + B1_2 + C3_2 + C2_2 + 3 = f2 := by clear * - hf2 hy2 hB2f hC2_sum; omega
  have h3_card : B3_3 + B2_3 + B1_3 + C3_3 + C2_3 + 1 = f3 := by clear * - hf3 hy3 hB3f hC3_sum; omega
  have ht1 : HasMultiTreeEdgeAt (f1 + s1)
      (w1 ::ₘ (Multiset.replicate B3_1 3 + Multiset.replicate B2_1 2 + Multiset.replicate B1_1 1))
      (v1 ::ₘ (Multiset.replicate C3_1 3 + Multiset.replicate C2_1 2)) w1 v1 :=
    multiTreeEdgeAt_321_uncond hwv1 (by clear * - hf1 h1_card; omega) hb1_d hc1_d (by clear * - h1_card; omega)
  have ht3 : HasMultiTreeEdgeAt (f3 + s3)
      (w3 ::ₘ (Multiset.replicate B3_3 3 + Multiset.replicate B2_3 2 + Multiset.replicate B1_3 1))
      (v3 ::ₘ (Multiset.replicate C3_3 3 + Multiset.replicate C2_3 2)) w3 v3 :=
    multiTreeEdgeAt_321_uncond hwv3 (by clear * - hf3 h3_card; omega) hb3_d hc3_d (by clear * - h3_card; omega)
  have ht2 : HasMultiTreeTwoEdges (f2 + s2)
      (w2a ::ₘ w2b ::ₘ (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1))
      (v2a ::ₘ v2b ::ₘ (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2)) w2a v2a w2b v2b := by
    by_cases h0 : B3_2 + B2_2 + B1_2 + C3_2 + C2_2 = 0
    · have hB0 : B3_2 = 0 ∧ B2_2 = 0 ∧ B1_2 = 0 ∧ C3_2 = 0 ∧ C2_2 = 0 := by clear * - h0; omega
      rcases hB0 with ⟨h30, h20, h10, hc30, hc20⟩
      rw [h30, h20, h10, hc30, hc20]
      simp only [Multiset.replicate_zero, zero_add]
      rcases hwv1 with ⟨hw1_1, hv1_2⟩ | ⟨hw1_2, hv1_1⟩ <;> rcases hwv3 with ⟨hw3_1, hv3_2⟩ | ⟨hw3_2, hv3_1⟩
      · exfalso; clear * - hw1_1 hv1_2 hw3_1 hv3_2 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
      · have he : w2a = 2 ∧ v2a = 1 ∧ w2b = 1 ∧ v2b = 2 ∧ 3 = f2 + s2 := by
          clear * - hw1_1 hv1_2 hw3_2 hv3_1 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
        rcases he with ⟨rfl, rfl, rfl, rfl, hd2_3⟩
        exact hasMultiTreeTwoEdges_cast hd2_3 (hasMultiTreeTwoEdges_symm hasMultiTreeTwoEdges_base_d3)
      · have he : w2a = 1 ∧ v2a = 2 ∧ w2b = 2 ∧ v2b = 1 ∧ 3 = f2 + s2 := by
          clear * - hw1_2 hv1_1 hw3_1 hv3_2 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
        rcases he with ⟨rfl, rfl, rfl, rfl, hd2_3⟩
        exact hasMultiTreeTwoEdges_cast hd2_3 hasMultiTreeTwoEdges_base_d3
      · exfalso; clear * - hw1_2 hv1_1 hw3_2 hv3_1 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
    · have hpos_b : ∀ x ∈ (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1), 0 < x := by
        intro x hx; simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
      have hpos_c : ∀ y ∈ (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2), 0 < y := by
        intro y hy; simp only [Multiset.mem_add, Multiset.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hcard_pos : 1 ≤ (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1).card +
          (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2).card := by
        simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h0; omega
      have hcard_le : (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1).card +
          (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2).card + 3 ≤ f2 + s2 := by
        simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h2_card; omega
      have hw2a_1 : 1 ≤ w2a := by clear * - hwv1 hw12; omega
      have hv2a_1 : 1 ≤ v2a := by clear * - hwv1 hv12; omega
      have hwv2a : 3 ≤ w2a + v2a := by clear * - hwv1 hw12 hv12; omega
      rcases hwv3 with ⟨hw3_1, hv3_2⟩ | ⟨hw3_2, hv3_1⟩
      · have hw2b_eq : w2b = 2 := by clear * - hw3_1 hw23; omega
        have hv2b_eq : v2b = 1 := by clear * - hv3_2 hv23; omega
        rw [hw2b_eq, hv2b_eq]
        exact hasMultiTreeTwoEdges_of_21 hw2a_1 hv2a_1 hwv2a hcard_pos hpos_b hpos_c
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hb2_d hw2b_eq; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hc2_d hv2b_eq; omega)
          hcard_le
      · have hw2b_eq : w2b = 1 := by clear * - hw3_2 hw23; omega
        have hv2b_eq : v2b = 2 := by clear * - hv3_1 hv23; omega
        rw [hw2b_eq, hv2b_eq]
        exact hasMultiTreeTwoEdges_of_12 hw2a_1 hv2a_1 hwv2a hcard_pos hpos_b hpos_c
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hb2_d hw2b_eq; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hc2_d hv2b_eq; omega)
          hcard_le
  have hgl := chain2hub_glue hw12 hv12 hw23 hv23 ht1 ht2 ht3
  refine realizable_cast (by clear * - hd_eq hs_sum; omega : (f1 + s1) + (f2 + s2) + (f3 + s3) = d) ?_
  rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (Multiset.replicate B3_1 3 + Multiset.replicate B2_1 2 + Multiset.replicate B1_1 1).card +
        (Multiset.replicate C3_1 3 + Multiset.replicate C2_1 2).card + 1 = f1 := by
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h1_card; omega
    have h2 : (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1).card +
        (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2).card + 3 = f2 := by
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h2_card; omega
    have h3 : (Multiset.replicate B3_3 3 + Multiset.replicate B2_3 2 + Multiset.replicate B1_3 1).card +
        (Multiset.replicate C3_3 3 + Multiset.replicate C2_3 2).card + 1 = f3 := by
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h3_card; omega
    rw [h1, h2, h3, show (f1 + s1 - f1) + (f2 + s2 - f2) + (f3 + s3 - f3) = s by clear * - hs_sum; omega]
  · rw [hfy]
    rw [show B3 + 2 = B3_1 + B3_2 + B3_3 + 2 by clear * - hB3_tot; omega,
      show B2 = B2_1 + B2_2 + B2_3 by clear * - hB2_tot; omega,
      show B1 = B1_1 + B1_2 + B1_3 by clear * - hB1_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel
  · rw [hfz]
    rw [show C3 + 2 = C3_1 + C3_2 + C3_3 + 2 by clear * - hC3_tot; omega,
      show C2 = C2_1 + C2_2 + C2_3 by clear * - hC2_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel


-- =====================================================================

-- Section 3C: Universal `b3 ≤ s` Disjoint `(2, 2)` Matching (`b' ≤ 2`),
-- `C4_B` / `C4_32` 3-bin witness drivers, and Unconditional 3-Bin Discrete IVT
-- =====================================================================

private def binL (N A E mn B3 s : ℤ) : ℤ :=
  max (max mn ((N + A - s + 1) / 2)) (max ((N + s - E + 2) / 3) ((N + s - E - B3 + 1) / 2))

private def binR (N A E mx B1 s : ℤ) : ℤ :=
  min (min mx ((2 * N + A - s) / 3)) (min (N + s - E) ((N + s - E + B1) / 2))

private lemma exists_sum3_in_box {L1 R1 L2 R2 L3 R3 T : ℤ}
    (h1 : L1 ≤ R1) (h2 : L2 ≤ R2) (h3 : L3 ≤ R3)
    (hL : L1 + L2 + L3 ≤ T) (hR : T ≤ R1 + R2 + R3) :
    ∃ x1 x2 x3 : ℤ, L1 ≤ x1 ∧ x1 ≤ R1 ∧ L2 ≤ x2 ∧ x2 ≤ R2 ∧ L3 ≤ x3 ∧ x3 ≤ R3 ∧ x1 + x2 + x3 = T := by
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℤ, x1 = max L1 (min R1 (T - L2 - L3)) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℤ, x2 = max L2 (min R2 (T - x1 - L3)) := ⟨_, rfl⟩
  refine ⟨x1, x2, T - x1 - x2, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;> omega

private lemma abs_eq_two_max_sub (z : ℤ) : |z| = 2 * max 0 z - z := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

private lemma binL_binR_to_bounds {N A E mn mx B3 B1 s z : ℤ}
    (hl : binL N A E mn B3 s ≤ z) (hr : z ≤ binR N A E mx B1 s) :
    mn ≤ z ∧ z ≤ mx ∧
    N + A - s ≤ 2 * z ∧ 3 * z ≤ 2 * N + A - s ∧
    N + s - E ≤ 3 * z ∧ z ≤ N + s - E ∧
    N + s - E - B3 ≤ 2 * z ∧ 2 * z ≤ N + s - E + B1 := by
  simp only [binL, binR, max_le_iff, le_min_iff] at hl hr
  rcases hl with ⟨⟨hl0, hl1⟩, ⟨hl2, hl3⟩⟩
  rcases hr with ⟨⟨hr0, hr1⟩, ⟨hr2, hr3⟩⟩
  exact ⟨hl0, hr0, by clear * - hl1; omega, by clear * - hr1; omega,
    by clear * - hl2; omega, hr2, by clear * - hl3; omega, by clear * - hr3; omega⟩

/-- Parity-adjusted lower bound `binLp`: bumps `binL` by `+1` when its parity disagrees with `(N + s + E + off) % 2`. -/
private def binLp (N A E mn B3 off s : ℤ) : ℤ :=
  let L := binL N A E mn B3 s
  if L % 2 = (N + s + E + off) % 2 then L else L + 1

/-- Parity-adjusted upper bound `binRp`: lowers `binR` by `-1` when its parity disagrees with `(N + s + E + off) % 2`. -/
private def binRp (N A E mx B1 off s : ℤ) : ℤ :=
  let R := binR N A E mx B1 s
  if R % 2 = (N + s + E + off) % 2 then R else R - 1

private lemma binLp_props (N A E mn B3 off s : ℤ) :
    binL N A E mn B3 s ≤ binLp N A E mn B3 off s ∧
    binLp N A E mn B3 off s ≤ binL N A E mn B3 s + 1 ∧
    binLp N A E mn B3 off s % 2 = (N + s + E + off) % 2 := by
  dsimp only [binLp]; split_ifs <;> omega

private lemma binRp_props (N A E mx B1 off s : ℤ) :
    binR N A E mx B1 s - 1 ≤ binRp N A E mx B1 off s ∧
    binRp N A E mx B1 off s ≤ binR N A E mx B1 s ∧
    binRp N A E mx B1 off s % 2 = (N + s + E + off) % 2 := by
  dsimp only [binRp]; split_ifs <;> omega

private lemma exists_sum3_in_box_par {L1 R1 L2 R2 L3 R3 T : ℤ}
    (h1 : L1 ≤ R1) (h2 : L2 ≤ R2) (h3 : L3 ≤ R3)
    (h1p : L1 % 2 = R1 % 2) (h2p : L2 % 2 = R2 % 2) (h3p : L3 % 2 = R3 % 2)
    (hL : L1 + L2 + L3 ≤ T) (hR : T ≤ R1 + R2 + R3)
    (hTp : (L1 + L2 + L3) % 2 = T % 2) :
    ∃ z1 z2 z3 : ℤ,
      L1 ≤ z1 ∧ z1 ≤ R1 ∧ z1 % 2 = L1 % 2 ∧
      L2 ≤ z2 ∧ z2 ≤ R2 ∧ z2 % 2 = L2 % 2 ∧
      L3 ≤ z3 ∧ z3 ≤ R3 ∧ z3 % 2 = L3 % 2 ∧
      z1 + z2 + z3 = T := by
  rcases exists_sum3_in_box (L1 := 0) (R1 := (R1 - L1) / 2) (L2 := 0) (R2 := (R2 - L2) / 2)
      (L3 := 0) (R3 := (R3 - L3) / 2) (T := (T - L1 - L2 - L3) / 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) with
    ⟨y1, y2, y3, h1l, h1r, h2l, h2r, h3l, h3r, hys⟩
  refine ⟨L1 + 2 * y1, L2 + 2 * y2, L3 + 2 * y3,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

/-- Automatic `3-chain` realization when `B2 ≤ 1` from ANY `(s1, s2, s3)` and `o1, o2, o3 ∈ {0, 1}`
    with `o1 + o2 + o3 = B2` satisfying `binLp ≤ binRp` and `FL_p ≤ nB ≤ FR_p`. -/
private lemma chain3_of_3bin_bounds_b2_01 {d f1 f2 f3 s B3 B2 B1 C3 C2 s1 s2 s3 : ℕ}
    {del1 del2 del3 o1 o2 o3 : ℤ}
    (hdel1 : del1 = 1 ∨ del1 = -1) (hdel3 : del3 = 1 ∨ del3 = -1) (hdel2 : del1 + del2 + del3 = 0)
    (ho1 : o1 = 0 ∨ o1 = 1) (ho2 : o2 = 0 ∨ o2 = 1) (ho3 : o3 = 0 ∨ o3 = 1)
    (ho_sum : o1 + o2 + o3 = (B2 : ℤ))
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hd_eq : f1 + f2 + f3 + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hL1 : binLp (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then 1 else 0) B3 o1 s1 ≤
      binRp (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then f1 - 1 else f1 - 2) B1 o1 s1)
    (hL2 : binLp (f2 - 3) (del2 / 2) (-(del2 / 2)) (if del2 = 2 then 1 else 0) B3 o2 s2 ≤
      binRp (f2 - 3) (del2 / 2) (-(del2 / 2)) ((f2 - 3) - (if del2 = -2 then 1 else 0)) B1 o2 s2)
    (hL3 : binLp (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then 1 else 0) B3 o3 s3 ≤
      binRp (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then f3 - 1 else f3 - 2) B1 o3 s3)
    (hFL : binLp (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then 1 else 0) B3 o1 s1 +
      binLp (f2 - 3) (del2 / 2) (-(del2 / 2)) (if del2 = 2 then 1 else 0) B3 o2 s2 +
      binLp (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then 1 else 0) B3 o3 s3 ≤ (B3 + B2 + B1 : ℤ))
    (hFR : (B3 + B2 + B1 : ℤ) ≤
      binRp (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then f1 - 1 else f1 - 2) B1 o1 s1 +
      binRp (f2 - 3) (del2 / 2) (-(del2 / 2)) ((f2 - 3) - (if del2 = -2 then 1 else 0)) B1 o2 s2 +
      binRp (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then f3 - 1 else f3 - 2) B1 o3 s3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp1 := binLp_props (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
    (if del1 = 1 then 1 else 0) B3 o1 s1
  have hr1 := binRp_props (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
    (if del1 = 1 then f1 - 1 else f1 - 2) B1 o1 s1
  have hp2 := binLp_props (f2 - 3) (del2 / 2) (-(del2 / 2)) (if del2 = 2 then 1 else 0) B3 o2 s2
  have hr2 := binRp_props (f2 - 3) (del2 / 2) (-(del2 / 2)) ((f2 - 3) - (if del2 = -2 then 1 else 0)) B1 o2 s2
  have hp3 := binLp_props (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
    (if del3 = 1 then 1 else 0) B3 o3 s3
  have hr3 := binRp_props (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
    (if del3 = 1 then f3 - 1 else f3 - 2) B1 o3 s3
  have hdel2_cases : del2 = -2 ∨ del2 = 0 ∨ del2 = 2 := by clear * - hdel1 hdel3 hdel2; omega
  have hE_sum : (if del1 = 1 then (0 : ℤ) else 1) + (-(del2 / 2)) + (if del3 = 1 then (0 : ℤ) else 1) = 1 := by
    rcases hdel1 with rfl | rfl <;> rcases hdel3 with rfl | rfl <;> simp at hdel2 ⊢ <;> omega
  have hTp : (binLp (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then 1 else 0) B3 o1 s1 +
      binLp (f2 - 3) (del2 / 2) (-(del2 / 2)) (if del2 = 2 then 1 else 0) B3 o2 s2 +
      binLp (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then 1 else 0) B3 o3 s3) % 2 = (B3 + B2 + B1 : ℤ) % 2 := by
    have h1 := hp1.2.2; have h2' := hp2.2.2; have h3 := hp3.2.2
    clear * - h1 h2' h3 hf1 hf2 hf3 hs_sum hN_sum h2s h2diff hE_sum ho_sum; omega
  rcases exists_sum3_in_box_par hL1 hL2 hL3 (hp1.2.2.trans hr1.2.2.symm)
      (hp2.2.2.trans hr2.2.2.symm) (hp3.2.2.trans hr3.2.2.symm) hFL hFR hTp with
    ⟨z1, z2, z3, h1l, h1r, h1p, h2l, h2r, h2p, h3l, h3r, h3p, hzs⟩
  have hb1 := binL_binR_to_bounds (le_trans hp1.1 h1l) (le_trans h1r hr1.2.1)
  have hb2 := binL_binR_to_bounds (le_trans hp2.1 h2l) (le_trans h2r hr2.2.1)
  have hb3 := binL_binR_to_bounds (le_trans hp3.1 h3l) (le_trans h3r hr3.2.1)
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℕ, (x1 : ℤ) = z1 := ⟨z1.toNat, by clear * - hb1; omega⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℕ, (x2 : ℤ) = z2 := ⟨z2.toNat, by clear * - hb2; omega⟩
  obtain ⟨x3, hx3⟩ : ∃ x3 : ℕ, (x3 : ℤ) = z3 := ⟨z3.toNat, by clear * - hb3; omega⟩
  have hx1_b : (if del1 = 1 then 1 else 0) ≤ x1 ∧ x1 ≤ (if del1 = 1 then f1 - 1 else f1 - 2) ∧
      ((f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1) ≤ 2 * (x1 : ℤ) ∧
      3 * (x1 : ℤ) ≤ 2 * (f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1 ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ≤ 3 * (x1 : ℤ) ∧
      (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x1 : ℤ) ∧
      2 * (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) + (B1 : ℤ) := by
    rw [← hx1] at hb1
    refine ⟨by clear * - hdel1 hb1; (rcases hdel1 with rfl | rfl <;> simp at hb1 ⊢); omega,
      by clear * - hdel1 hf1 hb1; rcases hdel1 with rfl | rfl <;> simp at hb1 ⊢ <;> omega,
      hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2.1, hb1.2.2.2.2.2.2.1, hb1.2.2.2.2.2.2.2⟩
  have hx2_b : (if del2 = 2 then 1 else 0) ≤ x2 ∧ x2 ≤ (f2 - 3) - (if del2 = -2 then 1 else 0) ∧
      ((f2 - 3 : ℤ) + del2 / 2 - s2) ≤ 2 * (x2 : ℤ) ∧
      3 * (x2 : ℤ) ≤ 2 * (f2 - 3 : ℤ) + del2 / 2 - s2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 ≤ 3 * (x2 : ℤ) ∧
      (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 - (B3 : ℤ) ≤ 2 * (x2 : ℤ) ∧
      2 * (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 + (B1 : ℤ) := by
    rw [← hx2] at hb2
    have hsub : ∀ a b : ℤ, a - -b = a + b := fun a b => sub_neg_eq_add a b
    simp only [hsub] at hb2
    refine ⟨by clear * - hdel2_cases hb2; (rcases hdel2_cases with rfl | rfl | rfl <;> simp at hb2 ⊢); omega,
      by clear * - hdel2_cases hf2 hb2; rcases hdel2_cases with rfl | rfl | rfl <;> simp at hb2 ⊢ <;> omega,
      hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.2⟩
  have hx3_b : (if del3 = 1 then 1 else 0) ≤ x3 ∧ x3 ≤ (if del3 = 1 then f3 - 1 else f3 - 2) ∧
      ((f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3) ≤ 2 * (x3 : ℤ) ∧
      3 * (x3 : ℤ) ≤ 2 * (f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3 ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ≤ 3 * (x3 : ℤ) ∧
      (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x3 : ℤ) ∧
      2 * (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) + (B1 : ℤ) := by
    rw [← hx3] at hb3
    refine ⟨by clear * - hdel3 hb3; (rcases hdel3 with rfl | rfl <;> simp at hb3 ⊢); omega,
      by clear * - hdel3 hf3 hb3; rcases hdel3 with rfl | rfl <;> simp at hb3 ⊢ <;> omega,
      hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2.1, hb3.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2⟩
  have hcap :
      let dB1 : ℤ := (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1)
      let dB2 : ℤ := (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2
      let dB3 : ℤ := (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2 := by
    dsimp only
    obtain ⟨dB1, hd1⟩ : ∃ d : ℤ, d = (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1) := ⟨_, rfl⟩
    obtain ⟨dB2, hd2⟩ : ∃ d : ℤ, d = (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2 := ⟨_, rfl⟩
    obtain ⟨dB3, hd3⟩ : ∃ d : ℤ, d = (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1) := ⟨_, rfl⟩
    rw [← hd1, ← hd2, ← hd3]
    have hdsum : dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ) := by
      clear * - hdel1 hdel3 hdel2 hf1 hf2 hf3 hs_sum hN_sum h2s h2diff hzs hx1 hx2 hx3 hd1 hd2 hd3; omega
    have hsum_abs : ((x1 : ℤ) - |dB1|) + ((x2 : ℤ) - |dB2|) + ((x3 : ℤ) - |dB3|) =
        2 * ((B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3)) + (B2 : ℤ) := by
      rw [abs_eq_two_max_sub dB1, abs_eq_two_max_sub dB2, abs_eq_two_max_sub dB3]
      clear * - hzs hx1 hx2 hx3 hdsum; omega
    have hpar1 : ((x1 : ℤ) - |dB1|) % 2 = o1 := by
      rw [abs_eq_two_max_sub dB1]; have := h1p.trans hp1.2.2
      clear * - this hx1 hd1 ho1; omega
    have hpar2 : ((x2 : ℤ) - |dB2|) % 2 = o2 := by
      rw [abs_eq_two_max_sub dB2]; have := h2p.trans hp2.2.2
      clear * - this hx2 hd2 ho2; omega
    have hpar3 : ((x3 : ℤ) - |dB3|) % 2 = o3 := by
      rw [abs_eq_two_max_sub dB3]; have := h3p.trans hp3.2.2
      clear * - this hx3 hd3 ho3; omega
    clear * - hsum_abs hpar1 hpar2 hpar3 ho_sum; omega
  exact chain3_of_3bin_witness hdel1 hdel3 hdel2 hf1 hf2 hf3 hd_eq hs_sum
    (by clear * - hzs hx1 hx2 hx3; omega) hN_sum h2s h2diff hx1_b hx2_b hx3_b hcap

private def HasLeafTriple (d f1 f2 f3 s b3 b1 c3 : ℕ) (b_ext c_ext : Multiset ℕ) (hasL1 : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (r1 r2 r3 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b1 1 + b_ext ∧
    fullCycleType z = Multiset.replicate c3 3 + c_ext ∧
    oL x r1 = f1 ∧ oL x r2 = f2 ∧ oL x r3 = f3 ∧
    ¬ x.SameCycle r1 r2 ∧ ¬ x.SameCycle r1 r3 ∧ ¬ x.SameCycle r2 r3 ∧
    (hasL1 = true → ∃ u1, y u1 = u1 ∧ x.SameCycle u1 r1) ∧
    (∃ u2, y u2 = u2 ∧ x.SameCycle u2 r2) ∧
    (∃ u3, y u3 = u3 ∧ x.SameCycle u3 r3) ∧
    (∃ e12, x.SameCycle e12 r1 ∧ x.SameCycle (y e12) r2) ∧
    (∃ e21, x.SameCycle e21 r2 ∧ x.SameCycle (y e21) r1) ∧
    (∃ e13, x.SameCycle e13 r1 ∧ x.SameCycle (y e13) r3) ∧
    (∃ e31, x.SameCycle e31 r3 ∧ x.SameCycle (y e31) r1) ∧
    (∃ e23, x.SameCycle e23 r2 ∧ x.SameCycle (y e23) r3) ∧
    (∃ e32, x.SameCycle e32 r3 ∧ x.SameCycle (y e32) r2)

private lemma hasLeafTriple_cast {d d' f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (h : d = d') (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1) :
    HasLeafTriple d' f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1 := by
  subst h; exact ht

private lemma hasLeafTriple_swap23 {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1) :
    HasLeafTriple d f1 f3 f2 s b3 b1 c3 b_ext c_ext hasL1 := by
  rcases ht with ⟨x, y, z, r1, r2, r3, hxyz, htr, hfx, hfy, hfz,
    ho1, ho2, ho3, h12, h13, h23, hu1, hu2, hu3, e12, e21, e13, e31, e23, e32⟩
  refine ⟨x, y, z, r1, r3, r2, hxyz, htr, ?_, hfy, hfz,
    ho1, ho3, ho2, h13, h12, fun h => h23 h.symm, hu1, hu3, hu2, e13, e31, e12, e21, e32, e23⟩
  rw [hfx]; simp only [← Multiset.singleton_add]; abel

private lemma hasLeafTriple_swap12 {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext true) :
    HasLeafTriple d f2 f1 f3 s b3 b1 c3 b_ext c_ext true := by
  rcases ht with ⟨x, y, z, r1, r2, r3, hxyz, htr, hfx, hfy, hfz,
    ho1, ho2, ho3, h12, h13, h23, hu1, hu2, hu3, e12, e21, e13, e31, e23, e32⟩
  refine ⟨x, y, z, r2, r1, r3, hxyz, htr, ?_, hfy, hfz,
    ho2, ho1, ho3, fun h => h12 h.symm, h23, h13, fun _ => hu2, hu1 rfl, hu3, e21, e12, e23, e32, e13, e31⟩
  rw [hfx]; simp only [← Multiset.singleton_add]; abel

private lemma hasLeafTriple_swap13 {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext true) :
    HasLeafTriple d f3 f2 f1 s b3 b1 c3 b_ext c_ext true :=
  hasLeafTriple_swap12 (hasLeafTriple_swap23 (hasLeafTriple_swap12 ht))

private lemma hasLeafTriple_toRealizable {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b1 1 + b_ext ∧
      fullCycleType z = Multiset.replicate c3 3 + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma fullCycleType_one_fin (k : ℕ) :
    fullCycleType (1 : Perm (Fin k)) = Multiset.replicate k 1 := by
  simp [fullCycleType, Perm.cycleType_one]

private lemma mul_swap_absorb {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hb : p b = b) (hab : a ≠ b) :
    ¬ p.SameCycle a b ∧
    fullCycleType (p * swap a b) + {oL p a, 1} = fullCycleType p + {oL p a + 1} ∧
    oL (p * swap a b) a = oL p a + 1 ∧
    (∀ x, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ x = b) ∧
    (∀ x y, ¬ p.SameCycle a x → x ≠ b → ((p * swap a b).SameCycle x y ↔ p.SameCycle x y)) ∧
    (∀ x, ¬ p.SameCycle a x → x ≠ b → oL (p * swap a b) x = oL p x) := by
  have hsc_b : ∀ x, p.SameCycle b x ↔ x = b := fun x => by
    constructor
    · rintro ⟨k, hk⟩
      have hfix : (p ^ k) b = b := by
        have h1 : ∀ n : ℕ, (p ^ n) b = b := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hb]
        cases k with
        | ofNat n => exact h1 n
        | negSucc n =>
          have hinv : p⁻¹ b = b := by rw [Perm.inv_eq_iff_eq]; exact hb.symm
          have h2 : ∀ m : ℕ, (p⁻¹ ^ m) b = b := fun m => by
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hinv]
          simpa [zpow_negSucc, inv_pow] using h2 (n + 1)
      exact hk.symm.trans hfix
    · rintro rfl; exact Perm.SameCycle.refl _ _
  have hnab : ¬ p.SameCycle a b := fun h => hab ((hsc_b a).mp h.symm)
  have hob : oL p b = 1 := (oL_eq_one_iff p b).mpr hb
  have hct := fullCycleType_mul_swap p hnab; rw [hob] at hct
  have hol := oL_mul_swap_left p hnab; rw [hob] at hol
  refine ⟨hnab, hct, hol, fun x => ?_, fun x y hx hxb => ?_, fun x hx hxb => ?_⟩
  · rw [sameCycle_mul_swap p hnab x, hsc_b x]
  · exact sameCycle_mul_swap_other p hx (fun h => hxb ((hsc_b x).mp h))
  · exact oL_mul_swap_other p hx (fun h => hxb ((hsc_b x).mp h))

private lemma swap_mul_absorb {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hb : p b = b) (hab : a ≠ b) :
    ¬ p.SameCycle a b ∧
    fullCycleType (swap a b * p) + {oL p a, 1} = fullCycleType p + {oL p a + 1} ∧
    oL (swap a b * p) a = oL p a + 1 ∧
    (∀ x, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ x = b) ∧
    (∀ x y, ¬ p.SameCycle a x → x ≠ b → ((swap a b * p).SameCycle x y ↔ p.SameCycle x y)) ∧
    (∀ x, ¬ p.SameCycle a x → x ≠ b → oL (swap a b * p) x = oL p x) := by
  have hsc_b : ∀ x, p.SameCycle b x ↔ x = b := fun x => by
    constructor
    · rintro ⟨k, hk⟩
      have hfix : (p ^ k) b = b := by
        have h1 : ∀ n : ℕ, (p ^ n) b = b := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hb]
        cases k with
        | ofNat n => exact h1 n
        | negSucc n =>
          have hinv : p⁻¹ b = b := by rw [Perm.inv_eq_iff_eq]; exact hb.symm
          have h2 : ∀ m : ℕ, (p⁻¹ ^ m) b = b := fun m => by
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hinv]
          simpa [zpow_negSucc, inv_pow] using h2 (n + 1)
      exact hk.symm.trans hfix
    · rintro rfl; exact Perm.SameCycle.refl _ _
  have hnab : ¬ p.SameCycle a b := fun h => hab ((hsc_b a).mp h.symm)
  have hob : oL p b = 1 := (oL_eq_one_iff p b).mpr hb
  have hct := fullCycleType_swap_mul p hnab; rw [hob] at hct
  have hol := oL_swap_mul_left p hnab; rw [hob] at hol
  refine ⟨hnab, hct, hol, fun x => ?_, fun x y hx hxb => ?_, fun x hx hxb => ?_⟩
  · rw [sameCycle_swap_mul p hnab x, hsc_b x]
  · exact sameCycle_swap_mul_other p hx (fun h => hxb ((hsc_b x).mp h))
  · exact oL_swap_mul_other p hx (fun h => hxb ((hsc_b x).mp h))

private lemma mul_swap_list_absorb {d : ℕ} :
    ∀ (L : List (Fin d)) (p : Perm (Fin d)) (a : Fin d),
      L.Nodup → a ∉ L → (∀ b ∈ L, p b = b) →
      fullCycleType (L.foldl (fun q b => q * swap a b) p) + {oL p a} + Multiset.replicate L.length 1 =
        fullCycleType p + {oL p a + L.length} ∧
      oL (L.foldl (fun q b => q * swap a b) p) a = oL p a + L.length ∧
      (∀ x, (L.foldl (fun q b => q * swap a b) p).SameCycle a x ↔ p.SameCycle a x ∨ x ∈ L) ∧
      (∀ x y, ¬ p.SameCycle a x → x ∉ L →
        ((L.foldl (fun q b => q * swap a b) p).SameCycle x y ↔ p.SameCycle x y)) ∧
      (∀ x, ¬ p.SameCycle a x → x ∉ L →
        oL (L.foldl (fun q b => q * swap a b) p) x = oL p x) := by
  intro L
  induction L with
  | nil =>
    intro p a _ _ _
    refine ⟨by simp, by simp, fun x => by simp, fun x y _ _ => Iff.rfl, fun x _ _ => rfl⟩
  | cons b tl ih =>
    intro p a hnd hna hfix
    have hb_fix : p b = b := hfix b (by simp)
    have hab : a ≠ b := fun h => hna (by simp [h])
    have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hb_ntl : b ∉ tl := (List.nodup_cons.mp hnd).1
    have ha_ntl : a ∉ tl := fun h => hna (by simp [h])
    have h1 := mul_swap_absorb p hb_fix hab
    have htl_fix : ∀ c ∈ tl, (p * swap a b) c = c := fun c hc => by
      have hca : c ≠ a := fun h => ha_ntl (h ▸ hc)
      have hcb : c ≠ b := fun h => hb_ntl (h ▸ hc)
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hca hcb, hfix c (by simp [hc])]
    have h2 := ih (p * swap a b) a hnd_tl ha_ntl htl_fix
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨?_, ?_, fun x => ?_, fun x y hx hnx => ?_, fun x hx hnx => ?_⟩
    · have hct1 := h1.2.1; have hol1 := h1.2.2.1; have hct2 := h2.1
      rw [hol1] at hct2
      have hpair : ({oL p a, 1} : Multiset ℕ) = {oL p a} + {1} := by simp [Multiset.insert_eq_cons]
      rw [hpair] at hct1
      have hrep : Multiset.replicate (tl.length + 1) 1 = Multiset.replicate tl.length 1 + {1} := by
        rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
      rw [hrep]
      have heq : (fullCycleType (tl.foldl (fun q b => q * swap a b) (p * swap a b)) + {oL p a} +
          (Multiset.replicate tl.length 1 + {1})) + {oL p a + 1} =
          (fullCycleType p + {oL p a + (tl.length + 1)}) + {oL p a + 1} := by
        rw [show oL p a + (tl.length + 1) = oL p a + 1 + tl.length by omega]
        calc _ = (fullCycleType (tl.foldl (fun q b => q * swap a b) (p * swap a b)) + {oL p a + 1} +
              Multiset.replicate tl.length 1) + ({oL p a} + {1}) := by abel
          _ = (fullCycleType (p * swap a b) + {oL p a + 1 + tl.length}) + ({oL p a} + {1}) := by rw [hct2]
          _ = (fullCycleType (p * swap a b) + ({oL p a} + {1})) + {oL p a + 1 + tl.length} := by abel
          _ = (fullCycleType p + {oL p a + 1}) + {oL p a + 1 + tl.length} := by rw [hct1]
          _ = (fullCycleType p + {oL p a + 1 + tl.length}) + {oL p a + 1} := by abel
      exact add_right_cancel heq
    · rw [h2.2.1, h1.2.2.1]; omega
    · rw [h2.2.2.1 x, h1.2.2.2.1 x]; simp [or_assoc]
    · have hnx_b : x ≠ b := fun h => hnx (by simp [h])
      have hnx_tl : x ∉ tl := fun h => hnx (by simp [h])
      have hns1 : ¬ (p * swap a b).SameCycle a x := by
        rw [h1.2.2.2.1 x]; push Not; exact ⟨hx, hnx_b⟩
      rw [h2.2.2.2.1 x y hns1 hnx_tl, h1.2.2.2.2.1 x y hx hnx_b]
    · have hnx_b : x ≠ b := fun h => hnx (by simp [h])
      have hnx_tl : x ∉ tl := fun h => hnx (by simp [h])
      have hns1 : ¬ (p * swap a b).SameCycle a x := by
        rw [h1.2.2.2.1 x]; push Not; exact ⟨hx, hnx_b⟩
      rw [h2.2.2.2.2 x hns1 hnx_tl, h1.2.2.2.2.2 x hx hnx_b]

private lemma swap_list_mul_absorb {d : ℕ} :
    ∀ (L : List (Fin d)) (p : Perm (Fin d)) (a : Fin d),
      L.Nodup → a ∉ L → (∀ b ∈ L, p b = b) →
      fullCycleType (L.foldr (fun b q => swap a b * q) p) + {oL p a} + Multiset.replicate L.length 1 =
        fullCycleType p + {oL p a + L.length} ∧
      oL (L.foldr (fun b q => swap a b * q) p) a = oL p a + L.length ∧
      (∀ x, (L.foldr (fun b q => swap a b * q) p).SameCycle a x ↔ p.SameCycle a x ∨ x ∈ L) ∧
      (∀ x y, ¬ p.SameCycle a x → x ∉ L →
        ((L.foldr (fun b q => swap a b * q) p).SameCycle x y ↔ p.SameCycle x y)) ∧
      (∀ x, ¬ p.SameCycle a x → x ∉ L →
        oL (L.foldr (fun b q => swap a b * q) p) x = oL p x) := by
  intro L
  induction L with
  | nil =>
    intro p a _ _ _
    refine ⟨by simp, by simp, fun x => by simp, fun x y _ _ => Iff.rfl, fun x _ _ => rfl⟩
  | cons b tl ih =>
    intro p a hnd hna hfix
    have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hb_ntl : b ∉ tl := (List.nodup_cons.mp hnd).1
    have ha_ntl : a ∉ tl := fun h => hna (by simp [h])
    have hab : a ≠ b := fun h => hna (by simp [h])
    have h1 := ih p a hnd_tl ha_ntl (fun c hc => hfix c (by simp [hc]))
    set q := tl.foldr (fun c r => swap a c * r) p
    have hq_b : q b = b := by
      have hfold : ∀ (M : List (Fin d)), a ∉ M → b ∉ M →
          (M.foldr (fun c r => swap a c * r) p) b = b := fun M => by
        induction M with
        | nil => intro _ _; exact hfix b (by simp)
        | cons c ms ihm =>
          intro hna' hnb'
          simp only [List.foldr_cons, Perm.mul_apply]
          rw [ihm (fun h => hna' (by simp [h])) (fun h => hnb' (by simp [h]))]
          exact swap_apply_of_ne_of_ne (Ne.symm hab) (fun h => hnb' (by simp [h]))
      exact hfold tl ha_ntl hb_ntl
    have h2 := swap_mul_absorb q hq_b hab
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨?_, ?_, fun x => ?_, fun x y hx hnx => ?_, fun x hx hnx => ?_⟩
    · have hct1 := h1.1; have hol1 := h1.2.1; have hct2 := h2.2.1
      rw [hol1] at hct2
      have hpair : ({oL p a + tl.length, 1} : Multiset ℕ) = {oL p a + tl.length} + {1} := by
        simp [Multiset.insert_eq_cons]
      rw [hpair] at hct2
      have hrep : Multiset.replicate (tl.length + 1) 1 = Multiset.replicate tl.length 1 + {1} := by
        rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
      rw [hrep]
      have heq : (fullCycleType (swap a b * q) + {oL p a} + (Multiset.replicate tl.length 1 + {1})) +
          {oL p a + tl.length} = (fullCycleType p + {oL p a + (tl.length + 1)}) + {oL p a + tl.length} := by
        rw [show oL p a + (tl.length + 1) = oL p a + tl.length + 1 by omega]
        calc _ = (fullCycleType (swap a b * q) + ({oL p a + tl.length} + {1})) + {oL p a} +
              Multiset.replicate tl.length 1 := by abel
          _ = (fullCycleType q + {oL p a + tl.length + 1}) + {oL p a} +
              Multiset.replicate tl.length 1 := by rw [hct2]
          _ = (fullCycleType q + {oL p a} + Multiset.replicate tl.length 1) +
              {oL p a + tl.length + 1} := by abel
          _ = (fullCycleType p + {oL p a + tl.length}) + {oL p a + tl.length + 1} := by rw [hct1]
          _ = (fullCycleType p + {oL p a + tl.length + 1}) + {oL p a + tl.length} := by abel
      exact add_right_cancel heq
    · rw [h2.2.2.1, h1.2.1]; omega
    · rw [h2.2.2.2.1 x, h1.2.2.1 x, List.mem_cons]; tauto
    · have hnx_b : x ≠ b := fun h => hnx (by simp [h])
      have hnx_tl : x ∉ tl := fun h => hnx (by simp [h])
      have hns1 : ¬ q.SameCycle a x := by
        rw [h1.2.2.1 x]; push Not; exact ⟨hx, hnx_tl⟩
      rw [h2.2.2.2.2.1 x y hns1 hnx_b, h1.2.2.2.1 x y hx hnx_tl]
    · have hnx_b : x ≠ b := fun h => hnx (by simp [h])
      have hnx_tl : x ∉ tl := fun h => hnx (by simp [h])
      have hns1 : ¬ q.SameCycle a x := by
        rw [h1.2.2.1 x]; push Not; exact ⟨hx, hnx_tl⟩
      rw [h2.2.2.2.2.2 x hns1 hnx_b, h1.2.2.2.2 x hx hnx_tl]

/-- Helper: reachability in `<y', z'>` when every old edge of `y, z` is simulated and new darts reach an old dart. -/
private lemma transitive_lift_yz {d k : ℕ} {x y z : Perm (Fin d)} {x' y' z' : Perm (Fin (d + k))}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hxyz' : x' * y' * z' = 1)
    (hy_sim : ∀ v : Fin d, ∃ g ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + k)))),
      g (Fin.castAdd k v) = Fin.castAdd k (y v))
    (hz_sim : ∀ v : Fin d, ∃ g ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + k)))),
      g (Fin.castAdd k v) = Fin.castAdd k (z v))
    (hnew : ∀ j : Fin k, ∃ (g : Perm (Fin (d + k))) (v : Fin d),
      g ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + k)))) ∧
      g (Fin.castAdd k v) = Fin.natAdd d j) :
    Transitive x' y' z' := by
  rw [transitive_iff_yz hxyz']
  rw [transitive_iff_yz hxyz] at htr
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + k))))
  have hold : ∀ a b : Fin d, ∃ g ∈ G, g (Fin.castAdd k a) = Fin.castAdd k b := by
    intro a b
    rcases htr a b with ⟨g, hg, hgab⟩
    have hmem : ∀ h ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ v : Fin d, ∃ g' ∈ G, g' (Fin.castAdd k v) = Fin.castAdd k (h v) := by
      intro h hh
      refine Subgroup.closure_induction
        (p := fun h _ => ∀ v : Fin d, ∃ g' ∈ G, g' (Fin.castAdd k v) = Fin.castAdd k (h v))
        ?_ ?_ ?_ ?_ hh
      · intro h' hh' v
        rcases Set.mem_insert_iff.mp hh' with rfl | h'z
        · exact hy_sim v
        · rw [Set.mem_singleton_iff.mp h'z]; exact hz_sim v
      · intro v; exact ⟨1, G.one_mem, rfl⟩
      · intro h1 h2 _ _ ih1 ih2 v
        rcases ih2 v with ⟨g2, hg2, heq2⟩
        rcases ih1 (h2 v) with ⟨g1, hg1, heq1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
      · intro h1 _ ih1 v
        rcases ih1 (h1⁻¹ v) with ⟨g1, hg1, heq1⟩
        rw [perm_apply_inv] at heq1
        exact ⟨g1⁻¹, G.inv_mem hg1, by rw [Perm.inv_eq_iff_eq]; exact heq1.symm⟩
    rcases hmem g hg a with ⟨g', hg', heq⟩
    exact ⟨g', hg', by rw [heq, hgab]⟩
  have hto_old : ∀ w : Fin (d + k), ∃ (g : Perm (Fin (d + k))) (v : Fin d),
      g ∈ G ∧ g (Fin.castAdd k v) = w := by
    intro w
    refine Fin.addCases (fun v => ⟨1, v, G.one_mem, rfl⟩) (fun j => ?_) w
    rcases hnew j with ⟨g, v, hg, heq⟩
    exact ⟨g, v, hg, heq⟩
  intro w1 w2
  rcases hto_old w1 with ⟨g1, v1, hg1, heq1⟩
  rcases hto_old w2 with ⟨g2, v2, hg2, heq2⟩
  rcases hold v1 v2 with ⟨gm, hgm, heqm⟩
  refine ⟨g2 * gm * g1⁻¹, G.mul_mem (G.mul_mem hg2 hgm) (G.inv_mem hg1), ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, show g1⁻¹ w1 = Fin.castAdd k v1 by rw [Perm.inv_eq_iff_eq]; exact heq1.symm, heqm, heq2]

private lemma permSum_castAdd {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (v : Fin d₁) :
    permSum p₁ p₂ (Fin.castAdd d₂ v) = Fin.castAdd d₂ (p₁ v) := by
  simpa [finSumFinEquiv_apply_left] using permSum_inl p₁ p₂ v

private lemma permSum_natAdd {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (Fin.natAdd d₁ j) = Fin.natAdd d₁ (p₂ j) := by
  simpa [finSumFinEquiv_apply_right] using permSum_inr p₁ p₂ j

private lemma permSum_sameCycle_castAdd {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (Fin.castAdd d₂ a) (Fin.castAdd d₂ b) ↔ p₁.SameCycle a b := by
  simpa [finSumFinEquiv_apply_left] using permSum_sameCycle_inl p₁ p₂ a b

private lemma permSum_oL_castAdd {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (Fin.castAdd d₂ a) = oL p₁ a := by
  simpa [finSumFinEquiv_apply_left] using permSum_oL_inl p₁ p₂ a

/-- Op S: Attach a 3-dart leaf-digon at a white leaf on face `f2` (`+2` to `f2`, `+1` to `s, b3, c3`). -/
private lemma hasLeafTriple_opS_2 {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1) :
    HasLeafTriple (d + 3) f1 (f2 + 2) f3 (s + 1) (b3 + 1) b1 (c3 + 1) b_ext c_ext hasL1 := by
  rcases ht with ⟨x, y, z, r1, r2, r3, hxyz, htr, hfx, hfy, hfz,
    ho1, ho2, ho3, h12, h13, h23, hu1, ⟨u, hyu, hsc_u⟩, hu3,
    e12, e21, e13, e31, e23, e32⟩
  let i : Fin d → Fin (d + 3) := Fin.castAdd 3
  let j0 : Fin (d + 3) := Fin.natAdd d 0
  let j1 : Fin (d + 3) := Fin.natAdd d 1
  let j2 : Fin (d + 3) := Fin.natAdd d 2
  have hne_ij : ∀ (v : Fin d) (m : Fin 3), i v ≠ Fin.natAdd d m := fun v m h => by
    have := congrArg Fin.val h; simp [i] at this; omega
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  have hj02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j0, j2] at this
  have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this
  let z3 : Perm (Fin 3) := formPermProd [[0, 2, 1]]
  have hz3_0 : z3 0 = 2 := by decide
  have hz3_1 : z3 1 = 0 := by decide
  have hz3_2 : z3 2 = 1 := by decide
  have hz3_ct : fullCycleType z3 = {3} := by
    have h := fullCycleType_of_formPermProd z3 [[0, 2, 1]] rfl (by decide) (by decide) (by decide)
    rw [h]; rfl
  let y' : Perm (Fin (d + 3)) := ([j1, j0] : List (Fin (d + 3))).foldl (fun q b => q * swap (i u) b) (permSum y (1 : Perm (Fin 3)))
  let z' : Perm (Fin (d + 3)) := permSum z z3
  let x' : Perm (Fin (d + 3)) := ([j0, j2] : List (Fin (d + 3))).foldl (fun q b => q * swap (i u) b) (permSum x (1 : Perm (Fin 3)))
  have hxyz' : x' * y' * z' = 1 := by
    apply Equiv.ext; intro w
    have hxyz_pt : ∀ v : Fin d, x (y (z v)) = v := fun v => by
      have := congrArg (fun p : Perm (Fin d) => p v) hxyz
      simpa [Perm.mul_apply] using this
    refine Fin.addCases (fun v => ?_) (fun m => ?_) w
    · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
      rw [permSum_castAdd]
      by_cases hzv : z v = u
      · rw [hzv, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) hj01,
          permSum_natAdd, Perm.one_apply, swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) hj02,
          swap_apply_right, permSum_castAdd, ← hyu, ← hzv, hxyz_pt v]
      · have hne_zv : i (z v) ≠ i u := fun h => hzv (Fin.castAdd_injective d 3 h)
        rw [swap_apply_of_ne_of_ne hne_zv (hne_ij (z v) 0),
          swap_apply_of_ne_of_ne hne_zv (hne_ij (z v) 1), permSum_castAdd]
        have hyzv_ne : y (z v) ≠ u := fun h => hzv (y.injective (h.trans hyu.symm))
        have hne_yzv : i (y (z v)) ≠ i u := fun h => hyzv_ne (Fin.castAdd_injective d 3 h)
        rw [swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 2),
          swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 0), permSum_castAdd, hxyz_pt v]
    · fin_cases m
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z3) j0)))))) = j0
        rw [permSum_natAdd, hz3_0]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) hj02.symm,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) hj12.symm,
          permSum_natAdd, Perm.one_apply, swap_apply_right, swap_apply_left, permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z3) j1)))))) = j1
        rw [permSum_natAdd, hz3_1]
        rw [swap_apply_right, swap_apply_left, permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) hj12,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) hj01.symm, permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z3) j2)))))) = j2
        rw [permSum_natAdd, hz3_2]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) hj01.symm, swap_apply_right,
          permSum_castAdd, hyu, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) hj02.symm,
          permSum_natAdd, Perm.one_apply]
  have hy'_old : ∀ v : Fin d, v ≠ u → y' (i v) = i (y v) := fun v hvu => by
    have hne : i v ≠ i u := fun h => hvu (Fin.castAdd_injective d 3 h)
    simp only [y', List.foldl_cons, List.foldl_nil, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hne (hne_ij v 0), swap_apply_of_ne_of_ne hne (hne_ij v 1), permSum_castAdd]
  have hy'_u : y' (i u) = j0 := by
    simp only [y', List.foldl_cons, List.foldl_nil, Perm.mul_apply, swap_apply_left]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) hj01, permSum_natAdd]; rfl
  have hy'_j0 : y' j0 = j1 := by
    simp only [y', List.foldl_cons, List.foldl_nil, Perm.mul_apply, swap_apply_right, swap_apply_left]
    rw [permSum_natAdd]; rfl
  have hy'_j2 : y' j2 = j2 := by
    simp only [y', List.foldl_cons, List.foldl_nil, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) hj02.symm,
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) hj12.symm, permSum_natAdd]; rfl
  have htr' : Transitive x' y' z' := by
    refine transitive_lift_yz hxyz htr hxyz' ?_ ?_ ?_
    · intro v
      by_cases hvu : v = u
      · subst hvu; exact ⟨1, Subgroup.one_mem _, by rw [hyu]; rfl⟩
      · exact ⟨y', Subgroup.subset_closure (by simp), hy'_old v hvu⟩
    · intro v; exact ⟨z', Subgroup.subset_closure (by simp), permSum_castAdd z z3 v⟩
    · intro m; fin_cases m
      · exact ⟨y', u, Subgroup.subset_closure (by simp), hy'_u⟩
      · exact ⟨y' * y', u, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)),
          by rw [Perm.mul_apply, hy'_u, hy'_j0]; rfl⟩
      · exact ⟨z' * y', u, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)),
          by rw [Perm.mul_apply, hy'_u]; exact (permSum_natAdd z z3 0).trans (congrArg (Fin.natAdd d) hz3_0)⟩
  -- Compute fullCycleType x', y', z' via mul_swap_list_absorb + permSum_fullCycleType
  have hx_ab := mul_swap_list_absorb [j0, j2] (permSum x (1 : Perm (Fin 3))) (i u)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]; exact hj02)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne_ij u 0, hne_ij u 2⟩)
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact permSum_natAdd _ _ 0
      · rw [List.mem_singleton.mp hb']; exact permSum_natAdd _ _ 2)
  have hy_ab := mul_swap_list_absorb [j1, j0] (permSum y (1 : Perm (Fin 3))) (i u)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]; exact hj01.symm)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne_ij u 1, hne_ij u 0⟩)
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact permSum_natAdd _ _ 1
      · rw [List.mem_singleton.mp hb']; exact permSum_natAdd _ _ 0)
  have hox_u : oL (permSum x (1 : Perm (Fin 3))) (i u) = f2 := by
    rw [permSum_oL_castAdd, oL_of_sameCycle hsc_u, ho2]
  have hoy_u : oL (permSum y (1 : Perm (Fin 3))) (i u) = 1 := by
    rw [permSum_oL_castAdd, (oL_eq_one_iff y u).mpr hyu]
  have hfx' : fullCycleType x' = f1 ::ₘ (f2 + 2) ::ₘ f3 ::ₘ Multiset.replicate (s + 1) 1 := by
    have hct := hx_ab.1
    change fullCycleType x' + {oL (permSum x 1) (i u)} + Multiset.replicate 2 1 =
      fullCycleType (permSum x 1) + {oL (permSum x 1) (i u) + 2} at hct
    rw [hox_u, permSum_fullCycleType, fullCycleType_one_fin, hfx] at hct
    have hrep3 : Multiset.replicate 3 1 = Multiset.replicate 2 1 + ({1} : Multiset ℕ) := by
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
    rw [hrep3] at hct
    have hres : fullCycleType x' + ({f2} + Multiset.replicate 2 1) =
        (f1 ::ₘ (f2 + 2) ::ₘ f3 ::ₘ Multiset.replicate (s + 1) 1) + ({f2} + Multiset.replicate 2 1) := by
      rw [Multiset.replicate_succ]
      calc fullCycleType x' + ({f2} + Multiset.replicate 2 1)
          = fullCycleType x' + {f2} + Multiset.replicate 2 1 := by abel
        _ = (f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1) + (Multiset.replicate 2 1 + {1}) + {f2 + 2} := hct
        _ = (f1 ::ₘ (f2 + 2) ::ₘ f3 ::ₘ (1 ::ₘ Multiset.replicate s 1)) + ({f2} + Multiset.replicate 2 1) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hres
  have hfy' : fullCycleType y' = Multiset.replicate (b3 + 1) 3 + Multiset.replicate b1 1 + b_ext := by
    have hct := hy_ab.1
    change fullCycleType y' + {oL (permSum y 1) (i u)} + Multiset.replicate 2 1 =
      fullCycleType (permSum y 1) + {oL (permSum y 1) (i u) + 2} at hct
    rw [hoy_u, permSum_fullCycleType, fullCycleType_one_fin, hfy] at hct
    have hrep3 : Multiset.replicate 3 1 = Multiset.replicate 2 1 + ({1} : Multiset ℕ) := by
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
    rw [hrep3] at hct
    have hres : fullCycleType y' + ({1} + Multiset.replicate 2 1) =
        (Multiset.replicate (b3 + 1) 3 + Multiset.replicate b1 1 + b_ext) + ({1} + Multiset.replicate 2 1) := by
      rw [Multiset.replicate_succ]
      calc fullCycleType y' + ({1} + Multiset.replicate 2 1)
          = fullCycleType y' + {1} + Multiset.replicate 2 1 := by abel
        _ = (Multiset.replicate b3 3 + Multiset.replicate b1 1 + b_ext) +
              (Multiset.replicate 2 1 + {1}) + {1 + 2} := hct
        _ = ((3 ::ₘ Multiset.replicate b3 3) + Multiset.replicate b1 1 + b_ext) +
              ({1} + Multiset.replicate 2 1) := by
            simp only [show (1 + 2 : ℕ) = 3 by norm_num, ← Multiset.singleton_add]; abel
    exact add_right_cancel hres
  have hfz' : fullCycleType z' = Multiset.replicate (c3 + 1) 3 + c_ext := by
    rw [permSum_fullCycleType, hfz, hz3_ct, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  -- SameCycle and oL facts for x'
  have hnin_x : ∀ v : Fin d, i v ∉ ([j0, j2] : List (Fin (d + 3))) := fun v => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne_ij v 0, hne_ij v 2⟩
  have hsc_old : ∀ v w : Fin d, x'.SameCycle (i v) (i w) ↔ x.SameCycle v w := fun v w => by
    by_cases hv : x.SameCycle u v
    · have h1 : x'.SameCycle (i u) (i v) :=
        (hx_ab.2.2.1 (i v)).mpr (Or.inl ((permSum_sameCycle_castAdd x 1 u v).mpr hv))
      have h2 : x'.SameCycle (i u) (i w) ↔ x.SameCycle u w := by
        rw [hx_ab.2.2.1 (i w), permSum_sameCycle_castAdd]
        exact ⟨fun h => h.resolve_right (hnin_x w), Or.inl⟩
      constructor
      · intro hvw; exact hv.symm.trans (h2.mp (h1.trans hvw))
      · intro hvw; exact h1.symm.trans (h2.mpr (hv.trans hvw))
    · have hnv : ¬ (permSum x (1 : Perm (Fin 3))).SameCycle (i u) (i v) := by
        rw [permSum_sameCycle_castAdd]; exact hv
      rw [hx_ab.2.2.2.1 (i v) (i w) hnv (hnin_x v), permSum_sameCycle_castAdd]
  have hsc_j2 : x'.SameCycle j2 (i r2) := by
    have h1 : x'.SameCycle (i u) j2 := (hx_ab.2.2.1 j2).mpr (Or.inr (by simp))
    have h2 : x'.SameCycle (i u) (i r2) := (hsc_old u r2).mpr hsc_u
    exact h1.symm.trans h2
  have ho1' : oL x' (i r1) = f1 := by
    have hnr1 : ¬ (permSum x (1 : Perm (Fin 3))).SameCycle (i u) (i r1) := by
      rw [permSum_sameCycle_castAdd]; exact fun h => h12 (h.symm.trans hsc_u)
    rw [hx_ab.2.2.2.2 (i r1) hnr1 (hnin_x r1), permSum_oL_castAdd, ho1]
  have ho2' : oL x' (i r2) = f2 + 2 := by
    have h := hx_ab.2.1
    change oL x' (i u) = oL (permSum x 1) (i u) + 2 at h
    rw [hox_u] at h
    rw [← oL_of_sameCycle ((hsc_old u r2).mpr hsc_u), h]
  have ho3' : oL x' (i r3) = f3 := by
    have hnr3 : ¬ (permSum x (1 : Perm (Fin 3))).SameCycle (i u) (i r3) := by
      rw [permSum_sameCycle_castAdd]; exact fun h => h23 (hsc_u.symm.trans h)
    rw [hx_ab.2.2.2.2 (i r3) hnr3 (hnin_x r3), permSum_oL_castAdd, ho3]
  have hnot_u_edge : ∀ {e a b : Fin d}, ¬ x.SameCycle a b → x.SameCycle e a → x.SameCycle (y e) b → e ≠ u :=
    fun hnab hea hyeb heu => by subst heu; rw [hyu] at hyeb; exact hnab (hea.symm.trans hyeb)
  refine ⟨x', y', z', i r1, i r2, i r3, hxyz', htr', hfx', hfy', hfz', ho1', ho2', ho3',
    fun h => h12 ((hsc_old r1 r2).mp h), fun h => h13 ((hsc_old r1 r3).mp h),
    fun h => h23 ((hsc_old r2 r3).mp h), ?_, ⟨j2, hy'_j2, hsc_j2⟩, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hl1; rcases hu1 hl1 with ⟨u1, hyu1, hsc1⟩
    have hu1_ne : u1 ≠ u := fun h => h12 (hsc1.symm.trans (h ▸ hsc_u))
    exact ⟨i u1, by rw [hy'_old u1 hu1_ne, hyu1], (hsc_old u1 r1).mpr hsc1⟩
  · rcases hu3 with ⟨u3, hyu3, hsc3⟩
    have hu3_ne : u3 ≠ u := fun h => h23 (hsc_u.symm.trans (h ▸ hsc3))
    exact ⟨i u3, by rw [hy'_old u3 hu3_ne, hyu3], (hsc_old u3 r3).mpr hsc3⟩
  · rcases e12 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r1).mpr h1, by rw [hy'_old e (hnot_u_edge h12 h1 h2)]; exact (hsc_old (y e) r2).mpr h2⟩
  · rcases e21 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r2).mpr h1, by rw [hy'_old e (hnot_u_edge (fun h => h12 h.symm) h1 h2)]; exact (hsc_old (y e) r1).mpr h2⟩
  · rcases e13 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r1).mpr h1, by rw [hy'_old e (hnot_u_edge h13 h1 h2)]; exact (hsc_old (y e) r3).mpr h2⟩
  · rcases e31 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r3).mpr h1, by rw [hy'_old e (hnot_u_edge (fun h => h13 h.symm) h1 h2)]; exact (hsc_old (y e) r1).mpr h2⟩
  · rcases e23 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r2).mpr h1, by rw [hy'_old e (hnot_u_edge h23 h1 h2)]; exact (hsc_old (y e) r3).mpr h2⟩
  · rcases e32 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r3).mpr h1, by rw [hy'_old e (hnot_u_edge (fun h => h23 h.symm) h1 h2)]; exact (hsc_old (y e) r2).mpr h2⟩

/-- Op K1: Attach a 6-dart leaf-fork at a white leaf on face `f2` (`+6` to `f2`, `+1` to `b3`, `+3` to `b1`, `+2` to `c3`). -/
private lemma hasLeafTriple_opK1_2 {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1) :
    HasLeafTriple (d + 6) f1 (f2 + 6) f3 s (b3 + 1) (b1 + 3) (c3 + 2) b_ext c_ext hasL1 := by
  rcases ht with ⟨x, y, z, r1, r2, r3, hxyz, htr, hfx, hfy, hfz,
    ho1, ho2, ho3, h12, h13, h23, hu1, ⟨u, hyu, hsc_u⟩, hu3,
    e12, e21, e13, e31, e23, e32⟩
  let i : Fin d → Fin (d + 6) := Fin.castAdd 6
  let j0 : Fin (d + 6) := Fin.natAdd d 0
  let j1 : Fin (d + 6) := Fin.natAdd d 1
  let j2 : Fin (d + 6) := Fin.natAdd d 2
  let j3 : Fin (d + 6) := Fin.natAdd d 3
  let j4 : Fin (d + 6) := Fin.natAdd d 4
  let j5 : Fin (d + 6) := Fin.natAdd d 5
  have hne_ij : ∀ (v : Fin d) (m : Fin 6), i v ≠ Fin.natAdd d m := fun v m h => by
    have := congrArg Fin.val h; simp [i] at this; omega
  have hne_jj : ∀ (a b : Fin 6), a ≠ b → Fin.natAdd d a ≠ Fin.natAdd d b := fun a b hab h =>
    hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
  let z6 : Perm (Fin 6) := formPermProd [[0, 2, 3], [1, 4, 5]]
  have hz6_val : z6 0 = 2 ∧ z6 2 = 3 ∧ z6 3 = 0 ∧ z6 1 = 4 ∧ z6 4 = 5 ∧ z6 5 = 1 := by decide
  have hz6_ct : fullCycleType z6 = 3 ::ₘ {3} := by
    have h := fullCycleType_of_formPermProd z6 [[0, 2, 3], [1, 4, 5]] rfl (by decide) (by decide) (by decide)
    rw [h]; rfl
  let y' : Perm (Fin (d + 6)) := permSum y (1 : Perm (Fin 6)) * swap (i u) j1 * swap (i u) j0
  let z' : Perm (Fin (d + 6)) := permSum z z6
  let x' : Perm (Fin (d + 6)) :=
    ([j0, j2, j3, j1, j4, j5] : List (Fin (d + 6))).foldl (fun q b => q * swap (i u) b) (permSum x (1 : Perm (Fin 6)))
  have hxyz' : x' * y' * z' = 1 := by
    apply Equiv.ext; intro w
    have hxyz_pt : ∀ v : Fin d, x (y (z v)) = v := fun v => by
      have := congrArg (fun p : Perm (Fin d) => p v) hxyz
      simpa [Perm.mul_apply] using this
    refine Fin.addCases (fun v => ?_) (fun m => ?_) w
    · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
      rw [permSum_castAdd]
      by_cases hzv : z v = u
      · rw [hzv, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 1 (by decide)), permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 2 (by decide)),
          swap_apply_right, permSum_castAdd, ← hyu, ← hzv, hxyz_pt v]
      · have hne_zv : i (z v) ≠ i u := fun h => hzv (Fin.castAdd_injective d 6 h)
        rw [swap_apply_of_ne_of_ne hne_zv (hne_ij (z v) 0),
          swap_apply_of_ne_of_ne hne_zv (hne_ij (z v) 1), permSum_castAdd]
        have hyzv_ne : y (z v) ≠ u := fun h => hzv (y.injective (h.trans hyu.symm))
        have hne_yzv : i (y (z v)) ≠ i u := fun h => hyzv_ne (Fin.castAdd_injective d 6 h)
        rw [swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 5),
          swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 4),
          swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 1),
          swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 3),
          swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 2),
          swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 0), permSum_castAdd, hxyz_pt v]
    · fin_cases m
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 (swap (i u) j3 (swap (i u) j1 (swap (i u) j4 (swap (i u) j5
          ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z6) j0)))))))))) = j0
        rw [permSum_natAdd, hz6_val.1]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 1 (by decide)), permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 3 (by decide)),
          swap_apply_right, swap_apply_left, permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 (swap (i u) j3 (swap (i u) j1 (swap (i u) j4 (swap (i u) j5
          ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z6) j1)))))))))) = j1
        rw [permSum_natAdd, hz6_val.2.2.2.1]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 1 (by decide)), permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 5 (by decide)),
          swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) (hne_jj 1 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) (hne_jj 1 2 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) (hne_jj 1 0 (by decide)), permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 (swap (i u) j3 (swap (i u) j1 (swap (i u) j4 (swap (i u) j5
          ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z6) j2)))))))))) = j2
        rw [permSum_natAdd, hz6_val.2.1]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 1 (by decide)), permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 1 (by decide)),
          swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 0 (by decide)), permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 (swap (i u) j3 (swap (i u) j1 (swap (i u) j4 (swap (i u) j5
          ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z6) j3)))))))))) = j3
        rw [permSum_natAdd, hz6_val.2.2.1]
        rw [swap_apply_right, swap_apply_left, permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) (hne_jj 1 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) (hne_jj 1 4 (by decide)),
          swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 2 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 3)) (hne_jj 3 0 (by decide)), permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 (swap (i u) j3 (swap (i u) j1 (swap (i u) j4 (swap (i u) j5
          ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z6) j4)))))))))) = j4
        rw [permSum_natAdd, hz6_val.2.2.2.2.1]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 1 (by decide)), permSum_natAdd, Perm.one_apply,
          swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 2 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 4)) (hne_jj 4 0 (by decide)), permSum_natAdd, Perm.one_apply]
      · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', List.foldl_cons, List.foldl_nil]
        change (permSum x 1) (swap (i u) j0 (swap (i u) j2 (swap (i u) j3 (swap (i u) j1 (swap (i u) j4 (swap (i u) j5
          ((permSum y 1) (swap (i u) j1 (swap (i u) j0 ((permSum z z6) j5)))))))))) = j5
        rw [permSum_natAdd, hz6_val.2.2.2.2.2]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 1)) (hne_jj 1 0 (by decide)),
          swap_apply_right, permSum_castAdd, hyu, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 2 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 5)) (hne_jj 5 0 (by decide)), permSum_natAdd, Perm.one_apply]
  have hy'_old : ∀ v : Fin d, v ≠ u → y' (i v) = i (y v) := fun v hvu => by
    have hne : i v ≠ i u := fun h => hvu (Fin.castAdd_injective d 6 h)
    simp only [y', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hne (hne_ij v 0), swap_apply_of_ne_of_ne hne (hne_ij v 1), permSum_castAdd]
  have hy'_u : y' (i u) = j0 := by
    simp only [y', Perm.mul_apply, swap_apply_left]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 0)) (hne_jj 0 1 (by decide)), permSum_natAdd]; rfl
  have hy'_j0 : y' j0 = j1 := by
    simp only [y', Perm.mul_apply, swap_apply_right, swap_apply_left]
    rw [permSum_natAdd]; rfl
  have hy'_j2 : y' j2 = j2 := by
    simp only [y', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 0 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij u 2)) (hne_jj 2 1 (by decide)), permSum_natAdd]; rfl
  have htr' : Transitive x' y' z' := by
    refine transitive_lift_yz hxyz htr hxyz' ?_ ?_ ?_
    · intro v; by_cases hvu : v = u
      · subst hvu; exact ⟨1, Subgroup.one_mem _, by rw [hyu]; rfl⟩
      · exact ⟨y', Subgroup.subset_closure (by simp), hy'_old v hvu⟩
    · intro v; exact ⟨z', Subgroup.subset_closure (by simp), permSum_castAdd z z6 v⟩
    · intro m
      have hyG : y' ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 6)))) := Subgroup.subset_closure (by simp)
      have hzG : z' ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 6)))) := Subgroup.subset_closure (by simp)
      have hz'_0 : z' j0 = j2 := (permSum_natAdd z z6 0).trans (congrArg (Fin.natAdd d) hz6_val.1)
      have hz'_2 : z' j2 = j3 := (permSum_natAdd z z6 2).trans (congrArg (Fin.natAdd d) hz6_val.2.1)
      have hz'_1 : z' j1 = j4 := (permSum_natAdd z z6 1).trans (congrArg (Fin.natAdd d) hz6_val.2.2.2.1)
      have hz'_4 : z' j4 = j5 := (permSum_natAdd z z6 4).trans (congrArg (Fin.natAdd d) hz6_val.2.2.2.2.1)
      fin_cases m
      · exact ⟨y', u, hyG, hy'_u⟩
      · exact ⟨y' * y', u, Subgroup.mul_mem _ hyG hyG, by rw [Perm.mul_apply, hy'_u, hy'_j0]; rfl⟩
      · exact ⟨z' * y', u, Subgroup.mul_mem _ hzG hyG, by rw [Perm.mul_apply, hy'_u, hz'_0]; rfl⟩
      · exact ⟨z' * z' * y', u, Subgroup.mul_mem _ (Subgroup.mul_mem _ hzG hzG) hyG,
          by rw [Perm.mul_apply, Perm.mul_apply, hy'_u, hz'_0, hz'_2]; rfl⟩
      · exact ⟨z' * (y' * y'), u, Subgroup.mul_mem _ hzG (Subgroup.mul_mem _ hyG hyG),
          by rw [Perm.mul_apply, Perm.mul_apply, hy'_u, hy'_j0, hz'_1]; rfl⟩
      · exact ⟨z' * z' * (y' * y'), u, Subgroup.mul_mem _ (Subgroup.mul_mem _ hzG hzG) (Subgroup.mul_mem _ hyG hyG),
          by rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hy'_u, hy'_j0, hz'_1, hz'_4]; rfl⟩
  have hnin_x : ∀ v : Fin d, i v ∉ ([j0, j2, j3, j1, j4, j5] : List (Fin (d + 6))) := fun v => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hne_ij v 0, hne_ij v 2, hne_ij v 3, hne_ij v 1, hne_ij v 4, hne_ij v 5⟩
  have hx_ab := mul_swap_list_absorb [j0, j2, j3, j1, j4, j5] (permSum x (1 : Perm (Fin 6))) (i u)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_jj 0 2 (by decide), hne_jj 0 3 (by decide), hne_jj 0 1 (by decide), hne_jj 0 4 (by decide), hne_jj 0 5 (by decide)⟩,
          ⟨hne_jj 2 3 (by decide), hne_jj 2 1 (by decide), hne_jj 2 4 (by decide), hne_jj 2 5 (by decide)⟩,
          ⟨hne_jj 3 1 (by decide), hne_jj 3 4 (by decide), hne_jj 3 5 (by decide)⟩,
          ⟨hne_jj 1 4 (by decide), hne_jj 1 5 (by decide)⟩, hne_jj 4 5 (by decide)⟩)
    (hnin_x u)
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | h1
      · exact permSum_natAdd _ _ 0
      rcases List.mem_cons.mp h1 with rfl | h2
      · exact permSum_natAdd _ _ 2
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact permSum_natAdd _ _ 3
      rcases List.mem_cons.mp h3 with rfl | h4
      · exact permSum_natAdd _ _ 1
      rcases List.mem_cons.mp h4 with rfl | h5
      · exact permSum_natAdd _ _ 4
      rw [List.mem_singleton.mp h5]; exact permSum_natAdd _ _ 5)
  have hy_ab := mul_swap_list_absorb [j1, j0] (permSum y (1 : Perm (Fin 6))) (i u)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]; exact hne_jj 1 0 (by decide))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne_ij u 1, hne_ij u 0⟩)
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | h1
      · exact permSum_natAdd _ _ 1
      rw [List.mem_singleton.mp h1]; exact permSum_natAdd _ _ 0)
  have hox_u : oL (permSum x (1 : Perm (Fin 6))) (i u) = f2 := by
    rw [permSum_oL_castAdd, oL_of_sameCycle hsc_u, ho2]
  have hoy_u : oL (permSum y (1 : Perm (Fin 6))) (i u) = 1 := by
    rw [permSum_oL_castAdd, (oL_eq_one_iff y u).mpr hyu]
  have hfx' : fullCycleType x' = f1 ::ₘ (f2 + 6) ::ₘ f3 ::ₘ Multiset.replicate s 1 := by
    have hct := hx_ab.1
    change fullCycleType x' + {oL (permSum x 1) (i u)} + Multiset.replicate 6 1 =
      fullCycleType (permSum x 1) + {oL (permSum x 1) (i u) + 6} at hct
    rw [hox_u, permSum_fullCycleType, fullCycleType_one_fin, hfx] at hct
    have hres : fullCycleType x' + ({f2} + Multiset.replicate 6 1) =
        (f1 ::ₘ (f2 + 6) ::ₘ f3 ::ₘ Multiset.replicate s 1) + ({f2} + Multiset.replicate 6 1) := by
      calc fullCycleType x' + ({f2} + Multiset.replicate 6 1)
          = fullCycleType x' + {f2} + Multiset.replicate 6 1 := by abel
        _ = (f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1) + Multiset.replicate 6 1 + {f2 + 6} := hct
        _ = (f1 ::ₘ (f2 + 6) ::ₘ f3 ::ₘ Multiset.replicate s 1) + ({f2} + Multiset.replicate 6 1) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hres
  have hfy' : fullCycleType y' = Multiset.replicate (b3 + 1) 3 + Multiset.replicate (b1 + 3) 1 + b_ext := by
    have hct := hy_ab.1
    change fullCycleType y' + {oL (permSum y 1) (i u)} + Multiset.replicate 2 1 =
      fullCycleType (permSum y 1) + {oL (permSum y 1) (i u) + 2} at hct
    rw [hoy_u, permSum_fullCycleType, fullCycleType_one_fin, hfy] at hct
    have hrep6 : Multiset.replicate 6 1 = Multiset.replicate 2 1 + ({1} + Multiset.replicate 3 1) := by
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
    rw [hrep6] at hct
    have hrep_b3 : Multiset.replicate (b3 + 1) 3 = 3 ::ₘ Multiset.replicate b3 3 := Multiset.replicate_succ _ _
    have hrep_b1 : Multiset.replicate (b1 + 3) 1 = Multiset.replicate b1 1 + Multiset.replicate 3 1 := Multiset.replicate_add _ _ _
    have hres : fullCycleType y' + ({1} + Multiset.replicate 2 1) =
        (Multiset.replicate (b3 + 1) 3 + Multiset.replicate (b1 + 3) 1 + b_ext) + ({1} + Multiset.replicate 2 1) := by
      rw [hrep_b3, hrep_b1]
      calc fullCycleType y' + ({1} + Multiset.replicate 2 1)
          = fullCycleType y' + {1} + Multiset.replicate 2 1 := by abel
        _ = (Multiset.replicate b3 3 + Multiset.replicate b1 1 + b_ext) +
              (Multiset.replicate 2 1 + ({1} + Multiset.replicate 3 1)) + {1 + 2} := hct
        _ = ((3 ::ₘ Multiset.replicate b3 3) + (Multiset.replicate b1 1 + Multiset.replicate 3 1) + b_ext) +
              ({1} + Multiset.replicate 2 1) := by
            simp only [show (1 + 2 : ℕ) = 3 by norm_num, ← Multiset.singleton_add]; abel
    exact add_right_cancel hres
  have hfz' : fullCycleType z' = Multiset.replicate (c3 + 2) 3 + c_ext := by
    rw [permSum_fullCycleType, hfz, hz6_ct, Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  have hsc_old : ∀ v w : Fin d, x'.SameCycle (i v) (i w) ↔ x.SameCycle v w := fun v w => by
    by_cases hv : x.SameCycle u v
    · have h1 : x'.SameCycle (i u) (i v) :=
        (hx_ab.2.2.1 (i v)).mpr (Or.inl ((permSum_sameCycle_castAdd x 1 u v).mpr hv))
      have h2 : x'.SameCycle (i u) (i w) ↔ x.SameCycle u w := by
        rw [hx_ab.2.2.1 (i w), permSum_sameCycle_castAdd]
        exact ⟨fun h => h.resolve_right (hnin_x w), Or.inl⟩
      exact ⟨fun hvw => hv.symm.trans (h2.mp (h1.trans hvw)), fun hvw => h1.symm.trans (h2.mpr (hv.trans hvw))⟩
    · have hnv : ¬ (permSum x (1 : Perm (Fin 6))).SameCycle (i u) (i v) := by rw [permSum_sameCycle_castAdd]; exact hv
      rw [hx_ab.2.2.2.1 (i v) (i w) hnv (hnin_x v), permSum_sameCycle_castAdd]
  have hsc_j2 : x'.SameCycle j2 (i r2) :=
    ((hx_ab.2.2.1 j2).mpr (Or.inr (by simp))).symm.trans ((hsc_old u r2).mpr hsc_u)
  have ho1' : oL x' (i r1) = f1 := by
    have hnr1 : ¬ (permSum x (1 : Perm (Fin 6))).SameCycle (i u) (i r1) := by
      rw [permSum_sameCycle_castAdd]; exact fun h => h12 (h.symm.trans hsc_u)
    rw [hx_ab.2.2.2.2 (i r1) hnr1 (hnin_x r1), permSum_oL_castAdd, ho1]
  have ho2' : oL x' (i r2) = f2 + 6 := by
    have h := hx_ab.2.1
    change oL x' (i u) = oL (permSum x 1) (i u) + 6 at h
    rw [hox_u] at h; rw [← oL_of_sameCycle ((hsc_old u r2).mpr hsc_u), h]
  have ho3' : oL x' (i r3) = f3 := by
    have hnr3 : ¬ (permSum x (1 : Perm (Fin 6))).SameCycle (i u) (i r3) := by
      rw [permSum_sameCycle_castAdd]; exact fun h => h23 (hsc_u.symm.trans h)
    rw [hx_ab.2.2.2.2 (i r3) hnr3 (hnin_x r3), permSum_oL_castAdd, ho3]
  have hnot_u_edge : ∀ {e a b : Fin d}, ¬ x.SameCycle a b → x.SameCycle e a → x.SameCycle (y e) b → e ≠ u :=
    fun hnab hea hyeb heu => by subst heu; rw [hyu] at hyeb; exact hnab (hea.symm.trans hyeb)
  refine ⟨x', y', z', i r1, i r2, i r3, hxyz', htr', hfx', hfy', hfz', ho1', ho2', ho3',
    fun h => h12 ((hsc_old r1 r2).mp h), fun h => h13 ((hsc_old r1 r3).mp h),
    fun h => h23 ((hsc_old r2 r3).mp h), ?_, ⟨j2, hy'_j2, hsc_j2⟩, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hl1; rcases hu1 hl1 with ⟨u1, hyu1, hsc1⟩
    have hu1_ne : u1 ≠ u := fun h => h12 (hsc1.symm.trans (h ▸ hsc_u))
    exact ⟨i u1, by rw [hy'_old u1 hu1_ne, hyu1], (hsc_old u1 r1).mpr hsc1⟩
  · rcases hu3 with ⟨u3, hyu3, hsc3⟩
    have hu3_ne : u3 ≠ u := fun h => h23 (hsc_u.symm.trans (h ▸ hsc3))
    exact ⟨i u3, by rw [hy'_old u3 hu3_ne, hyu3], (hsc_old u3 r3).mpr hsc3⟩
  · rcases e12 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r1).mpr h1, by rw [hy'_old e (hnot_u_edge h12 h1 h2)]; exact (hsc_old (y e) r2).mpr h2⟩
  · rcases e21 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r2).mpr h1, by rw [hy'_old e (hnot_u_edge (fun h => h12 h.symm) h1 h2)]; exact (hsc_old (y e) r1).mpr h2⟩
  · rcases e13 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r1).mpr h1, by rw [hy'_old e (hnot_u_edge h13 h1 h2)]; exact (hsc_old (y e) r3).mpr h2⟩
  · rcases e31 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r3).mpr h1, by rw [hy'_old e (hnot_u_edge (fun h => h13 h.symm) h1 h2)]; exact (hsc_old (y e) r1).mpr h2⟩
  · rcases e23 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r2).mpr h1, by rw [hy'_old e (hnot_u_edge h23 h1 h2)]; exact (hsc_old (y e) r3).mpr h2⟩
  · rcases e32 with ⟨e, h1, h2⟩; exact ⟨i e, (hsc_old e r3).mpr h1, by rw [hy'_old e (hnot_u_edge (fun h => h23 h.symm) h1 h2)]; exact (hsc_old (y e) r2).mpr h2⟩

/-- Op K2: Subdivide a `y`-edge `(e, y e)` between faces `f2` and `f3` (`+4` to `f2`, `+2` to `f3`,
    `+1` to `b3`, `+3` to `b1`, `+2` to `c3`). Works for both `hasL1 = true` and `hasL1 = false`. -/
private lemma hasLeafTriple_opK2_23 {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1) :
    HasLeafTriple (d + 6) f1 (f2 + 4) (f3 + 2) s (b3 + 1) (b1 + 3) (c3 + 2) b_ext c_ext hasL1 := by
  rcases ht with ⟨x, y, z, r1, r2, r3, hxyz, htr, hfx, hfy, hfz,
    ho1, ho2, ho3, h12, h13, h23, hu1, hu2, hu3,
    e12, e21, e13, e31, ⟨e, hsc_e, hsc_ye⟩, e32⟩
  let i : Fin d → Fin (d + 6) := Fin.castAdd 6
  let j0 : Fin (d + 6) := Fin.natAdd d 0
  let j1 : Fin (d + 6) := Fin.natAdd d 1
  let j2 : Fin (d + 6) := Fin.natAdd d 2
  let j3 : Fin (d + 6) := Fin.natAdd d 3
  let j4 : Fin (d + 6) := Fin.natAdd d 4
  let j5 : Fin (d + 6) := Fin.natAdd d 5
  have hne_ij : ∀ (v : Fin d) (m : Fin 6), i v ≠ Fin.natAdd d m := fun v m h => by
    have := congrArg Fin.val h; simp [i] at this; omega
  have hne_jj : ∀ (a b : Fin 6), a ≠ b → Fin.natAdd d a ≠ Fin.natAdd d b := fun a b hab h =>
    hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
  let y6 : Perm (Fin 6) := formPermProd [[0, 2, 1]]
  let z6 : Perm (Fin 6) := formPermProd [[2, 4, 5]]
  have hy6_val : y6 0 = 2 ∧ y6 2 = 1 ∧ y6 1 = 0 ∧ y6 3 = 3 ∧ y6 4 = 4 ∧ y6 5 = 5 := by decide
  have hz6_val : z6 0 = 0 ∧ z6 1 = 1 ∧ z6 2 = 4 ∧ z6 4 = 5 ∧ z6 5 = 2 ∧ z6 3 = 3 := by decide
  have hy6_ct : fullCycleType y6 = 3 ::ₘ 1 ::ₘ 1 ::ₘ {1} := by
    have h := fullCycleType_of_formPermProd y6 [[0, 2, 1]] rfl (by decide) (by decide) (by decide)
    rw [h]; rfl
  have hz6_ct : fullCycleType z6 = 3 ::ₘ 1 ::ₘ 1 ::ₘ {1} := by
    have h := fullCycleType_of_formPermProd z6 [[2, 4, 5]] rfl (by decide) (by decide) (by decide)
    rw [h]; rfl
  let sw : Perm (Fin (d + 6)) := swap (i e) j1
  let y' : Perm (Fin (d + 6)) := permSum y y6
  let z_mid : Perm (Fin (d + 6)) := sw * permSum z z6 * sw
  let z' : Perm (Fin (d + 6)) := z_mid * swap (i e) j3 * swap (i e) j0
  let x_mid : Perm (Fin (d + 6)) :=
    ([j0, j3] : List (Fin (d + 6))).foldl (fun q b => q * swap (i (y e)) b) (permSum x (1 : Perm (Fin 6)))
  let x' : Perm (Fin (d + 6)) :=
    ([j2, j4, j5, j1] : List (Fin (d + 6))).foldr (fun b q => swap (i e) b * q) x_mid
  -- Pointwise check x' * y' * z' = 1
  have hxyz' : x' * y' * z' = 1 := by
    have hxyz_pt : ∀ v : Fin d, x (y (z v)) = v := fun v => by
      have := congrArg (fun p : Perm (Fin d) => p v) hxyz
      simpa [Perm.mul_apply] using this
    have hx_ye : x (y e) = z⁻¹ e := by
      have := congrArg (fun p : Perm (Fin d) => p (z⁻¹ e)) hxyz
      simp only [Perm.mul_apply, Perm.one_apply, perm_apply_inv] at this
      exact this
    apply Equiv.ext; intro w
    refine Fin.addCases (fun v => ?_) (fun m => ?_) w
    · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
        List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
      by_cases hve : v = e
      · rcases hve.symm with rfl
        rw [swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide)),
          permSum_natAdd, hz6_val.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide)),
          permSum_natAdd, hy6_val.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 2)) (hne_jj 2 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 2)) (hne_jj 2 0 (by decide)),
          permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 4 (by decide)),
          swap_apply_right]
      · have hne_ve : i v ≠ i e := fun h => hve (Fin.castAdd_injective d 6 h)
        rw [swap_apply_of_ne_of_ne hne_ve (hne_ij v 0),
          swap_apply_of_ne_of_ne hne_ve (hne_ij v 3),
          swap_apply_of_ne_of_ne hne_ve (hne_ij v 1), permSum_castAdd]
        by_cases hzv : z v = e
        · rw [hzv, swap_apply_left, permSum_natAdd, hy6_val.2.2.1,
            swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 0)) (hne_jj 0 3 (by decide)),
            swap_apply_right, permSum_castAdd, hx_ye, show z⁻¹ e = v by rw [← hzv, perm_inv_apply],
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 1),
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 5),
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 4),
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 2)]
        · have hne_zve : i (z v) ≠ i e := fun h => hzv (Fin.castAdd_injective d 6 h)
          rw [swap_apply_of_ne_of_ne hne_zve (hne_ij (z v) 1), permSum_castAdd]
          have hne_yzv : i (y (z v)) ≠ i (y e) := fun h =>
            hzv (y.injective (Fin.castAdd_injective d 6 h))
          rw [swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 3),
            swap_apply_of_ne_of_ne hne_yzv (hne_ij (y (z v)) 0), permSum_castAdd, hxyz_pt v,
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 1),
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 5),
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 4),
            swap_apply_of_ne_of_ne hne_ve (hne_ij v 2)]
    · fin_cases m
      · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
          List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
        change swap (i e) j2 (swap (i e) j4 (swap (i e) j5 (swap (i e) j1 ((permSum x 1) (swap (i (y e)) j0 (swap (i (y e)) j3
          ((permSum y y6) (swap (i e) j1 ((permSum z z6) (swap (i e) j1 (swap (i e) j3 (swap (i e) j0 j0)))))))))))) = j0
        rw [swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide)),
          permSum_natAdd, hz6_val.2.2.2.2.2,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide)),
          permSum_natAdd, hy6_val.2.2.2.1, swap_apply_right, swap_apply_left,
          permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 2 (by decide))]
      · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
          List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
        change swap (i e) j2 (swap (i e) j4 (swap (i e) j5 (swap (i e) j1 ((permSum x 1) (swap (i (y e)) j0 (swap (i (y e)) j3
          ((permSum y y6) (swap (i e) j1 ((permSum z z6) (swap (i e) j1 (swap (i e) j3 (swap (i e) j0 j1)))))))))))) = j1
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 3 (by decide)),
          swap_apply_right, permSum_castAdd]
        by_cases hze : z e = e
        · -- `z e = e` gives `x (y e) = e`, contradicting `h23 : ¬ x.SameCycle e (y e)`.
          exfalso; have : x (y e) = e := by rw [hx_ye, Perm.inv_eq_iff_eq]; exact hze.symm
          exact h23 (hsc_e.symm.trans (Perm.SameCycle.symm ⟨1, by simpa using this⟩ |>.trans hsc_ye))
        · have hne_ze : i (z e) ≠ i e := fun h => hze (Fin.castAdd_injective d 6 h)
          rw [swap_apply_of_ne_of_ne hne_ze (hne_ij (z e) 1), permSum_castAdd]
          have hne_yze : i (y (z e)) ≠ i (y e) := fun h => hze (y.injective (Fin.castAdd_injective d 6 h))
          rw [swap_apply_of_ne_of_ne hne_yze (hne_ij (y (z e)) 3),
            swap_apply_of_ne_of_ne hne_yze (hne_ij (y (z e)) 0), permSum_castAdd, hxyz_pt e,
            swap_apply_left,
            swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 5 (by decide)),
            swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 4 (by decide)),
            swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 2 (by decide))]
      · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
          List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
        change swap (i e) j2 (swap (i e) j4 (swap (i e) j5 (swap (i e) j1 ((permSum x 1) (swap (i (y e)) j0 (swap (i (y e)) j3
          ((permSum y y6) (swap (i e) j1 ((permSum z z6) (swap (i e) j1 (swap (i e) j3 (swap (i e) j0 j2)))))))))))) = j2
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 1 (by decide)),
          permSum_natAdd, hz6_val.2.2.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 1 (by decide)),
          permSum_natAdd, hy6_val.2.2.2.2.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 4)) (hne_jj 4 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 4)) (hne_jj 4 0 (by decide)),
          permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 5 (by decide)),
          swap_apply_right, swap_apply_left]
      · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
          List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
        change swap (i e) j2 (swap (i e) j4 (swap (i e) j5 (swap (i e) j1 ((permSum x 1) (swap (i (y e)) j0 (swap (i (y e)) j3
          ((permSum y y6) (swap (i e) j1 ((permSum z z6) (swap (i e) j1 (swap (i e) j3 (swap (i e) j0 j3)))))))))))) = j3
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 0 (by decide)),
          swap_apply_right, swap_apply_left, permSum_natAdd, hz6_val.2.1, swap_apply_right,
          permSum_castAdd, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 3)) (hne_jj 3 0 (by decide)),
          permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 5 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 2 (by decide))]
      · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
          List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
        change swap (i e) j2 (swap (i e) j4 (swap (i e) j5 (swap (i e) j1 ((permSum x 1) (swap (i (y e)) j0 (swap (i (y e)) j3
          ((permSum y y6) (swap (i e) j1 ((permSum z z6) (swap (i e) j1 (swap (i e) j3 (swap (i e) j0 j4)))))))))))) = j4
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 1 (by decide)),
          permSum_natAdd, hz6_val.2.2.2.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 1 (by decide)),
          permSum_natAdd, hy6_val.2.2.2.2.2,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 5)) (hne_jj 5 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 5)) (hne_jj 5 0 (by decide)),
          permSum_natAdd, Perm.one_apply,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 1 (by decide)),
          swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 2 (by decide))]
      · simp only [Perm.mul_apply, Perm.one_apply, x', x_mid, y', z', z_mid, sw,
          List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil]
        change swap (i e) j2 (swap (i e) j4 (swap (i e) j5 (swap (i e) j1 ((permSum x 1) (swap (i (y e)) j0 (swap (i (y e)) j3
          ((permSum y y6) (swap (i e) j1 ((permSum z z6) (swap (i e) j1 (swap (i e) j3 (swap (i e) j0 j5)))))))))))) = j5
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 0 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 1 (by decide)),
          permSum_natAdd, hz6_val.2.2.2.2.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 1 (by decide)),
          permSum_natAdd, hy6_val.2.1,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 1)) (hne_jj 1 3 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) 1)) (hne_jj 1 0 (by decide)),
          permSum_natAdd, Perm.one_apply, swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 4 (by decide)),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 2 (by decide))]
  -- Transitivity of x', y', z'
  have hz'_e : z' (i e) = j0 := by
    simp only [z', z_mid, sw, Perm.mul_apply, swap_apply_left]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 3 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide)),
      permSum_natAdd, hz6_val.1,
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide))]
  have hz'_j0 : z' j0 = j3 := by
    simp only [z', z_mid, sw, Perm.mul_apply, swap_apply_right, swap_apply_left]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide)),
      permSum_natAdd, hz6_val.2.2.2.2.2,
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide))]
  have hz'_j2 : z' j2 = j4 := by
    simp only [z', z_mid, sw, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 0 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 3 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 2)) (hne_jj 2 1 (by decide)),
      permSum_natAdd, hz6_val.2.2.1,
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 1 (by decide))]
  have hz'_j4 : z' j4 = j5 := by
    simp only [z', z_mid, sw, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 0 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 3 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 4)) (hne_jj 4 1 (by decide)),
      permSum_natAdd, hz6_val.2.2.2.1,
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 5)) (hne_jj 5 1 (by decide))]
  have hy'_j0 : y' j0 = j2 := (permSum_natAdd y y6 0).trans (congrArg (Fin.natAdd d) hy6_val.1)
  have hy'_j2 : y' j2 = j1 := (permSum_natAdd y y6 2).trans (congrArg (Fin.natAdd d) hy6_val.2.1)
  have hz'_j1 : z' j1 = i (z e) := by
    have hze : z e ≠ e := by
      intro h
      have hx_ye : x (y e) = z⁻¹ e := by
        have := congrArg (fun p : Perm (Fin d) => p (z⁻¹ e)) hxyz
        simpa [Perm.mul_apply, perm_apply_inv] using this
      have : x (y e) = e := by rw [hx_ye, Perm.inv_eq_iff_eq]; exact h.symm
      exact h23 (hsc_e.symm.trans (Perm.SameCycle.symm ⟨1, by simpa using this⟩ |>.trans hsc_ye))
    simp only [z', z_mid, sw, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 0 (by decide)),
      swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 1)) (hne_jj 1 3 (by decide)),
      swap_apply_right, permSum_castAdd,
      swap_apply_of_ne_of_ne (fun h => hze (Fin.castAdd_injective d 6 h)) (hne_ij (z e) 1)]
  have htr' : Transitive x' y' z' := by
    have hyG : y' ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 6)))) := Subgroup.subset_closure (by simp)
    have hzG : z' ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 6)))) := Subgroup.subset_closure (by simp)
    have h_e_j1 : (y' * y' * z') (i e) = j1 := by rw [Perm.mul_apply, Perm.mul_apply, hz'_e, hy'_j0, hy'_j2]
    refine transitive_lift_yz hxyz htr hxyz' ?_ ?_ ?_
    · intro v; exact ⟨y', hyG, permSum_castAdd y y6 v⟩
    · intro v
      by_cases hve : v = e
      · rcases hve.symm with rfl
        exact ⟨z' * (y' * y' * z'), Subgroup.mul_mem _ hzG (Subgroup.mul_mem _ (Subgroup.mul_mem _ hyG hyG) hzG),
          by rw [Perm.mul_apply, h_e_j1, hz'_j1]⟩
      · by_cases hzv : z v = e
        · have hz'_v : z' (i v) = j1 := by
            simp only [z', z_mid, sw, Perm.mul_apply]
            have hne_ve : i v ≠ i e := fun h => hve (Fin.castAdd_injective d 6 h)
            rw [swap_apply_of_ne_of_ne hne_ve (hne_ij v 0),
              swap_apply_of_ne_of_ne hne_ve (hne_ij v 3),
              swap_apply_of_ne_of_ne hne_ve (hne_ij v 1), permSum_castAdd, hzv, swap_apply_left]
          exact ⟨(y' * y' * z')⁻¹ * z',
            Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hyG hyG) hzG)) hzG,
            by rw [Perm.mul_apply, hz'_v, hzv, Perm.inv_eq_iff_eq]; exact h_e_j1.symm⟩
        · exact ⟨z', hzG, by
            simp only [z', z_mid, sw, Perm.mul_apply]
            have hne_ve : i v ≠ i e := fun h => hve (Fin.castAdd_injective d 6 h)
            have hne_zv : i (z v) ≠ i e := fun h => hzv (Fin.castAdd_injective d 6 h)
            rw [swap_apply_of_ne_of_ne hne_ve (hne_ij v 0),
              swap_apply_of_ne_of_ne hne_ve (hne_ij v 3),
              swap_apply_of_ne_of_ne hne_ve (hne_ij v 1), permSum_castAdd,
              swap_apply_of_ne_of_ne hne_zv (hne_ij (z v) 1)]⟩
    · intro m; fin_cases m
      · exact ⟨z', e, hzG, hz'_e⟩
      · exact ⟨y' * y' * z', e, Subgroup.mul_mem _ (Subgroup.mul_mem _ hyG hyG) hzG, h_e_j1⟩
      · exact ⟨y' * z', e, Subgroup.mul_mem _ hyG hzG, by rw [Perm.mul_apply, hz'_e, hy'_j0]; rfl⟩
      · exact ⟨z' * z', e, Subgroup.mul_mem _ hzG hzG, by rw [Perm.mul_apply, hz'_e, hz'_j0]; rfl⟩
      · exact ⟨z' * y' * z', e, Subgroup.mul_mem _ (Subgroup.mul_mem _ hzG hyG) hzG,
          by rw [Perm.mul_apply, Perm.mul_apply, hz'_e, hy'_j0, hz'_j2]; rfl⟩
      · exact ⟨z' * z' * y' * z', e, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hzG hzG) hyG) hzG,
          by rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hz'_e, hy'_j0, hz'_j2, hz'_j4]; rfl⟩
  -- Cycle types of y', z', x'
  have hfy' : fullCycleType y' = Multiset.replicate (b3 + 1) 3 + Multiset.replicate (b1 + 3) 1 + b_ext := by
    rw [permSum_fullCycleType, hfy, hy6_ct, Multiset.replicate_succ, Multiset.replicate_add]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
  have hz_mid_ct : fullCycleType z_mid = Multiset.replicate (c3 + 1) 3 + Multiset.replicate 3 1 + c_ext := by
    have hsw_inv : sw⁻¹ = sw := swap_inv _ _
    have h1 : fullCycleType z_mid = fullCycleType (permSum z z6) := by
      simpa [z_mid, hsw_inv] using fullCycleType_conj (permSum z z6) sw
    rw [h1, permSum_fullCycleType, hfz, hz6_ct, Multiset.replicate_succ]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
  have hz_mid_fix : z_mid (i e) = i e ∧ z_mid j0 = j0 ∧ z_mid j3 = j3 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [z_mid, sw, Perm.mul_apply, swap_apply_left]
      rw [permSum_natAdd, hz6_val.2.1, swap_apply_right]
    · simp only [z_mid, sw, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide)),
        permSum_natAdd, hz6_val.1,
        swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 0)) (hne_jj 0 1 (by decide))]
    · simp only [z_mid, sw, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide)),
        permSum_natAdd, hz6_val.2.2.2.2.2,
        swap_apply_of_ne_of_ne (Ne.symm (hne_ij e 3)) (hne_jj 3 1 (by decide))]
  have hnin_03 : ∀ v : Fin d, i v ∉ ([j0, j3] : List (Fin (d + 6))) := fun v => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne_ij v 0, hne_ij v 3⟩
  have hnin_2451 : ∀ v : Fin d, i v ∉ ([j2, j4, j5, j1] : List (Fin (d + 6))) := fun v => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hne_ij v 2, hne_ij v 4, hne_ij v 5, hne_ij v 1⟩
  have hz_ab := mul_swap_list_absorb [j3, j0] z_mid (i e)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]; exact hne_jj 3 0 (by decide))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne_ij e 3, hne_ij e 0⟩)
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | h1
      · exact hz_mid_fix.2.2
      rw [List.mem_singleton.mp h1]; exact hz_mid_fix.2.1)
  have hfz' : fullCycleType z' = Multiset.replicate (c3 + 2) 3 + c_ext := by
    have hct := hz_ab.1
    change fullCycleType z' + {oL z_mid (i e)} + Multiset.replicate 2 1 =
      fullCycleType z_mid + {oL z_mid (i e) + 2} at hct
    rw [(oL_eq_one_iff z_mid (i e)).mpr hz_mid_fix.1, hz_mid_ct] at hct
    have hrep3 : Multiset.replicate 3 1 = Multiset.replicate 2 1 + ({1} : Multiset ℕ) := by
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
    rw [hrep3] at hct
    have hres : fullCycleType z' + ({1} + Multiset.replicate 2 1) =
        (Multiset.replicate (c3 + 2) 3 + c_ext) + ({1} + Multiset.replicate 2 1) := by
      rw [Multiset.replicate_succ]
      calc fullCycleType z' + ({1} + Multiset.replicate 2 1)
          = fullCycleType z' + {1} + Multiset.replicate 2 1 := by abel
        _ = (Multiset.replicate (c3 + 1) 3 + (Multiset.replicate 2 1 + {1}) + c_ext) + {1 + 2} := hct
        _ = ((3 ::ₘ Multiset.replicate (c3 + 1) 3) + c_ext) + ({1} + Multiset.replicate 2 1) := by
            simp only [show (1 + 2 : ℕ) = 3 by norm_num, ← Multiset.singleton_add]; abel
    exact add_right_cancel hres
  have hx1_ab := mul_swap_list_absorb [j0, j3] (permSum x (1 : Perm (Fin 6))) (i (y e))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]; exact hne_jj 0 3 (by decide))
    (hnin_03 (y e))
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | h1
      · exact permSum_natAdd _ _ 0
      rw [List.mem_singleton.mp h1]; exact permSum_natAdd _ _ 3)
  have hx2_ab := swap_list_mul_absorb [j2, j4, j5, j1] x_mid (i e)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_jj 2 4 (by decide), hne_jj 2 5 (by decide), hne_jj 2 1 (by decide)⟩,
          ⟨hne_jj 4 5 (by decide), hne_jj 4 1 (by decide)⟩, hne_jj 5 1 (by decide)⟩)
    (hnin_2451 e)
    (fun b hb => by
      have hfix_m : ∀ m : Fin 6, m ≠ 0 → m ≠ 3 → x_mid (Fin.natAdd d m) = Fin.natAdd d m := fun m h0 h3 => by
        simp only [x_mid, List.foldl_cons, List.foldl_nil, Perm.mul_apply]
        rw [swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) m)) (hne_jj m 3 h3),
          swap_apply_of_ne_of_ne (Ne.symm (hne_ij (y e) m)) (hne_jj m 0 h0), permSum_natAdd, Perm.one_apply]
      rcases List.mem_cons.mp hb with rfl | h1
      · exact hfix_m 2 (by decide) (by decide)
      rcases List.mem_cons.mp h1 with rfl | h2
      · exact hfix_m 4 (by decide) (by decide)
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact hfix_m 5 (by decide) (by decide)
      rw [List.mem_singleton.mp h3]; exact hfix_m 1 (by decide) (by decide))
  have hox_ye : oL (permSum x (1 : Perm (Fin 6))) (i (y e)) = f3 := by
    rw [permSum_oL_castAdd, oL_of_sameCycle hsc_ye, ho3]
  have hns_ye_e : ¬ (permSum x (1 : Perm (Fin 6))).SameCycle (i (y e)) (i e) := by
    rw [permSum_sameCycle_castAdd]; exact fun h => h23 (hsc_e.symm.trans (h.symm.trans hsc_ye))
  have hox_e : oL x_mid (i e) = f2 := by
    rw [hx1_ab.2.2.2.2 (i e) hns_ye_e (hnin_03 e), permSum_oL_castAdd, oL_of_sameCycle hsc_e, ho2]
  have hfx' : fullCycleType x' = f1 ::ₘ (f2 + 4) ::ₘ (f3 + 2) ::ₘ Multiset.replicate s 1 := by
    have hct1 := hx1_ab.1
    change fullCycleType x_mid + {oL (permSum x 1) (i (y e))} + Multiset.replicate 2 1 =
      fullCycleType (permSum x 1) + {oL (permSum x 1) (i (y e)) + 2} at hct1
    rw [hox_ye, permSum_fullCycleType, fullCycleType_one_fin, hfx] at hct1
    have hct2 := hx2_ab.1
    change fullCycleType x' + {oL x_mid (i e)} + Multiset.replicate 4 1 =
      fullCycleType x_mid + {oL x_mid (i e) + 4} at hct2
    rw [hox_e] at hct2
    have hrep6 : Multiset.replicate 6 1 = Multiset.replicate 2 1 + Multiset.replicate 4 1 := by
      rw [← Multiset.replicate_add]
    rw [hrep6] at hct1
    have hres : fullCycleType x' + ({f2} + {f3} + Multiset.replicate 2 1 + Multiset.replicate 4 1) =
        (f1 ::ₘ (f2 + 4) ::ₘ (f3 + 2) ::ₘ Multiset.replicate s 1) +
        ({f2} + {f3} + Multiset.replicate 2 1 + Multiset.replicate 4 1) := by
      calc fullCycleType x' + ({f2} + {f3} + Multiset.replicate 2 1 + Multiset.replicate 4 1)
          = (fullCycleType x' + {f2} + Multiset.replicate 4 1) + {f3} + Multiset.replicate 2 1 := by abel
        _ = (fullCycleType x_mid + {f2 + 4}) + {f3} + Multiset.replicate 2 1 := by rw [hct2]
        _ = (fullCycleType x_mid + {f3} + Multiset.replicate 2 1) + {f2 + 4} := by abel
        _ = ((f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1) +
              (Multiset.replicate 2 1 + Multiset.replicate 4 1) + {f3 + 2}) + {f2 + 4} := by rw [hct1]
        _ = (f1 ::ₘ (f2 + 4) ::ₘ (f3 + 2) ::ₘ Multiset.replicate s 1) +
              ({f2} + {f3} + Multiset.replicate 2 1 + Multiset.replicate 4 1) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hres
  have hsc_mid_old : ∀ v w : Fin d, x_mid.SameCycle (i v) (i w) ↔ x.SameCycle v w := fun v w => by
    by_cases hv : x.SameCycle (y e) v
    · have h1 : x_mid.SameCycle (i (y e)) (i v) :=
        (hx1_ab.2.2.1 (i v)).mpr (Or.inl ((permSum_sameCycle_castAdd x 1 (y e) v).mpr hv))
      have h2 : x_mid.SameCycle (i (y e)) (i w) ↔ x.SameCycle (y e) w := by
        rw [hx1_ab.2.2.1 (i w), permSum_sameCycle_castAdd]
        exact ⟨fun h => h.resolve_right (hnin_03 w), Or.inl⟩
      exact ⟨fun hvw => hv.symm.trans (h2.mp (h1.trans hvw)), fun hvw => h1.symm.trans (h2.mpr (hv.trans hvw))⟩
    · have hnv : ¬ (permSum x (1 : Perm (Fin 6))).SameCycle (i (y e)) (i v) := by rw [permSum_sameCycle_castAdd]; exact hv
      rw [hx1_ab.2.2.2.1 (i v) (i w) hnv (hnin_03 v), permSum_sameCycle_castAdd]
  have hsc_old : ∀ v w : Fin d, x'.SameCycle (i v) (i w) ↔ x.SameCycle v w := fun v w => by
    by_cases hv : x.SameCycle e v
    · have h1 : x'.SameCycle (i e) (i v) :=
        (hx2_ab.2.2.1 (i v)).mpr (Or.inl ((hsc_mid_old e v).mpr hv))
      have h2 : x'.SameCycle (i e) (i w) ↔ x.SameCycle e w := by
        rw [hx2_ab.2.2.1 (i w), hsc_mid_old]
        exact ⟨fun h => h.resolve_right (hnin_2451 w), Or.inl⟩
      exact ⟨fun hvw => hv.symm.trans (h2.mp (h1.trans hvw)), fun hvw => h1.symm.trans (h2.mpr (hv.trans hvw))⟩
    · have hnv : ¬ x_mid.SameCycle (i e) (i v) := by rw [hsc_mid_old]; exact hv
      rw [hx2_ab.2.2.2.1 (i v) (i w) hnv (hnin_2451 v), hsc_mid_old]
  have ho1' : oL x' (i r1) = f1 := by
    have h1 : ¬ x_mid.SameCycle (i e) (i r1) := by rw [hsc_mid_old]; exact fun h => h12 (h.symm.trans hsc_e)
    have h2 : ¬ (permSum x (1 : Perm (Fin 6))).SameCycle (i (y e)) (i r1) := by
      rw [permSum_sameCycle_castAdd]; exact fun h => h13 (h.symm.trans hsc_ye)
    rw [hx2_ab.2.2.2.2 (i r1) h1 (hnin_2451 r1), hx1_ab.2.2.2.2 (i r1) h2 (hnin_03 r1), permSum_oL_castAdd, ho1]
  have ho2' : oL x' (i r2) = f2 + 4 := by
    have h := hx2_ab.2.1
    change oL x' (i e) = oL x_mid (i e) + 4 at h
    rw [hox_e] at h; rw [← oL_of_sameCycle ((hsc_old e r2).mpr hsc_e), h]
  have ho3' : oL x' (i r3) = f3 + 2 := by
    have h1 : ¬ x_mid.SameCycle (i e) (i r3) := by rw [hsc_mid_old]; exact fun h => h23 (hsc_e.symm.trans h)
    have h2 := hx1_ab.2.1
    change oL x_mid (i (y e)) = oL (permSum x 1) (i (y e)) + 2 at h2
    rw [hox_ye] at h2
    rw [hx2_ab.2.2.2.2 (i r3) h1 (hnin_2451 r3), ← oL_of_sameCycle ((hsc_mid_old (y e) r3).mpr hsc_ye), h2]
  have hy'_i : ∀ v : Fin d, y' (i v) = i (y v) := fun v => permSum_castAdd y y6 v
  refine ⟨x', y', z', i r1, i r2, i r3, hxyz', htr', hfx', hfy', hfz', ho1', ho2', ho3',
    fun h => h12 ((hsc_old r1 r2).mp h), fun h => h13 ((hsc_old r1 r3).mp h),
    fun h => h23 ((hsc_old r2 r3).mp h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hl1; rcases hu1 hl1 with ⟨u1, hyu1, hsc1⟩
    exact ⟨i u1, by rw [hy'_i, hyu1], (hsc_old u1 r1).mpr hsc1⟩
  · rcases hu2 with ⟨u2, hyu2, hsc2⟩
    exact ⟨i u2, by rw [hy'_i, hyu2], (hsc_old u2 r2).mpr hsc2⟩
  · rcases hu3 with ⟨u3, hyu3, hsc3⟩
    exact ⟨i u3, by rw [hy'_i, hyu3], (hsc_old u3 r3).mpr hsc3⟩
  · rcases e12 with ⟨v, h1, h2⟩; exact ⟨i v, (hsc_old v r1).mpr h1, by rw [hy'_i]; exact (hsc_old (y v) r2).mpr h2⟩
  · rcases e21 with ⟨v, h1, h2⟩; exact ⟨i v, (hsc_old v r2).mpr h1, by rw [hy'_i]; exact (hsc_old (y v) r1).mpr h2⟩
  · rcases e13 with ⟨v, h1, h2⟩; exact ⟨i v, (hsc_old v r1).mpr h1, by rw [hy'_i]; exact (hsc_old (y v) r3).mpr h2⟩
  · rcases e31 with ⟨v, h1, h2⟩; exact ⟨i v, (hsc_old v r3).mpr h1, by rw [hy'_i]; exact (hsc_old (y v) r1).mpr h2⟩
  · exact ⟨i e, (hsc_old e r2).mpr hsc_e, by rw [hy'_i]; exact (hsc_old (y e) r3).mpr hsc_ye⟩
  · rcases e32 with ⟨v, h1, h2⟩; exact ⟨i v, (hsc_old v r3).mpr h1, by rw [hy'_i]; exact (hsc_old (y v) r2).mpr h2⟩

private lemma hasLeafTriple_opS_2_iter (k : ℕ) :
    ∀ {d f1 f2 f3 s b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool},
      HasLeafTriple d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1 →
      HasLeafTriple (d + 3 * k) f1 (f2 + 2 * k) f3 (s + k) (b3 + k) b1 (c3 + k) b_ext c_ext hasL1 := by
  induction k with
  | zero => intro d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1 h; simpa using h
  | succ m ih =>
    intro d f1 f2 f3 s b3 b1 c3 b_ext c_ext hasL1 h
    have h1 := hasLeafTriple_opS_2 (ih h)
    have hf2 : f2 + 2 * m + 2 = f2 + 2 * (m + 1) := by omega
    have hs : s + m + 1 = s + (m + 1) := by omega
    have hb3 : b3 + m + 1 = b3 + (m + 1) := by omega
    have hc3 : c3 + m + 1 = c3 + (m + 1) := by omega
    rw [hf2, hs, hb3, hc3] at h1
    exact hasLeafTriple_cast (by omega) h1

/-- Grow `(f2, f3)` by `(2*Q, 2*T)` holding `f1` fixed (`Q + T = s_rem + 3*m`), for any `hasL1`. -/
private lemma hasLeafTriple_grow2 (m : ℕ) :
    ∀ {d f1 f2 f3 s0 b3 b1 c3 s_rem Q T : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool},
      Q + T = s_rem + 3 * m →
      HasLeafTriple d f1 f2 f3 s0 b3 b1 c3 b_ext c_ext hasL1 →
      HasLeafTriple (d + 3 * s_rem + 6 * m) f1 (f2 + 2 * Q) (f3 + 2 * T)
        (s0 + s_rem) (b3 + s_rem + m) (b1 + 3 * m) (c3 + s_rem + 2 * m) b_ext c_ext hasL1 := by
  induction m with
  | zero =>
    intro d f1 f2 f3 s0 b3 b1 c3 s_rem Q T b_ext c_ext hasL1 hsum h
    have h1 := hasLeafTriple_opS_2_iter Q h
    have h2 := hasLeafTriple_swap23 (hasLeafTriple_opS_2_iter T (hasLeafTriple_swap23 h1))
    have hs : s0 + Q + T = s0 + s_rem := by omega
    have hb : b3 + Q + T = b3 + s_rem := by omega
    have hc : c3 + Q + T = c3 + s_rem := by omega
    rw [hs, hb, hc] at h2
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hasLeafTriple_cast (by omega) h2
  | succ k ih =>
    intro d f1 f2 f3 s0 b3 b1 c3 s_rem Q T b_ext c_ext hasL1 hsum h
    by_cases hQ3 : 3 ≤ Q
    · have h1 := ih (Q := Q - 3) (T := T) (s_rem := s_rem) (by omega) (hasLeafTriple_opK1_2 h)
      have heq : f2 + 6 + 2 * (Q - 3) = f2 + 2 * Q := by omega
      have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
      have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
      have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
      rw [heq, hb3, hb1, hc3] at h1
      exact hasLeafTriple_cast (by omega) h1
    · by_cases hT3 : 3 ≤ T
      · have h1 := ih (Q := Q) (T := T - 3) (s_rem := s_rem) (by omega)
          (hasLeafTriple_swap23 (hasLeafTriple_opK1_2 (hasLeafTriple_swap23 h)))
        have heq : f3 + 6 + 2 * (T - 3) = f3 + 2 * T := by omega
        have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
        have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
        have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
        rw [heq, hb3, hb1, hc3] at h1
        exact hasLeafTriple_cast (by omega) h1
      · by_cases hQT : Q ≥ T
        · have h1 := ih (Q := Q - 2) (T := T - 1) (s_rem := s_rem) (by omega) (hasLeafTriple_opK2_23 h)
          have hq : f2 + 4 + 2 * (Q - 2) = f2 + 2 * Q := by omega
          have ht' : f3 + 2 + 2 * (T - 1) = f3 + 2 * T := by omega
          have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
          have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
          have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
          rw [hq, ht', hb3, hb1, hc3] at h1
          exact hasLeafTriple_cast (by omega) h1
        · have h1 := ih (Q := Q - 1) (T := T - 2) (s_rem := s_rem) (by omega)
            (hasLeafTriple_swap23 (hasLeafTriple_opK2_23 (hasLeafTriple_swap23 h)))
          have hq : f2 + 2 + 2 * (Q - 1) = f2 + 2 * Q := by omega
          have ht' : f3 + 4 + 2 * (T - 2) = f3 + 2 * T := by omega
          have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
          have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
          have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
          rw [hq, ht', hb3, hb1, hc3] at h1
          exact hasLeafTriple_cast (by omega) h1

/-- Grow all three faces `(f1, f2, f3)` by `(2*P, 2*Q, 2*T)` when `1 ≤ s_rem` and `P + Q + T = s_rem + 3*m`. -/
private lemma hasLeafTriple_grow3 (m : ℕ) :
    ∀ {d f1 f2 f3 s0 b3 b1 c3 s_rem P Q T : ℕ} {b_ext c_ext : Multiset ℕ},
      1 ≤ s_rem → P + Q + T = s_rem + 3 * m →
      HasLeafTriple d f1 f2 f3 s0 b3 b1 c3 b_ext c_ext true →
      HasLeafTriple (d + 3 * s_rem + 6 * m) (f1 + 2 * P) (f2 + 2 * Q) (f3 + 2 * T)
        (s0 + s_rem) (b3 + s_rem + m) (b1 + 3 * m) (c3 + s_rem + 2 * m) b_ext c_ext true := by
  induction m with
  | zero =>
    intro d f1 f2 f3 s0 b3 b1 c3 s_rem P Q T b_ext c_ext _ hsum h
    have h1 := hasLeafTriple_swap12 (hasLeafTriple_opS_2_iter P (hasLeafTriple_swap12 h))
    have h2 := hasLeafTriple_opS_2_iter Q h1
    have h3 := hasLeafTriple_swap23 (hasLeafTriple_opS_2_iter T (hasLeafTriple_swap23 h2))
    have hs : s0 + P + Q + T = s0 + s_rem := by omega
    have hb : b3 + P + Q + T = b3 + s_rem := by omega
    have hc : c3 + P + Q + T = c3 + s_rem := by omega
    rw [hs, hb, hc] at h3
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hasLeafTriple_cast (by omega) h3
  | succ k ih =>
    intro d f1 f2 f3 s0 b3 b1 c3 s_rem P Q T b_ext c_ext hs1 hsum h
    by_cases hP3 : 3 ≤ P
    · have h1 := ih hs1 (P := P - 3) (Q := Q) (T := T) (by omega)
        (hasLeafTriple_swap12 (hasLeafTriple_opK1_2 (hasLeafTriple_swap12 h)))
      have hp : f1 + 6 + 2 * (P - 3) = f1 + 2 * P := by omega
      have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
      have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
      have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
      rw [hp, hb3, hb1, hc3] at h1
      exact hasLeafTriple_cast (by omega) h1
    · by_cases hQ3 : 3 ≤ Q
      · have h1 := ih hs1 (P := P) (Q := Q - 3) (T := T) (by omega) (hasLeafTriple_opK1_2 h)
        have hq : f2 + 6 + 2 * (Q - 3) = f2 + 2 * Q := by omega
        have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
        have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
        have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
        rw [hq, hb3, hb1, hc3] at h1
        exact hasLeafTriple_cast (by omega) h1
      · by_cases hT3 : 3 ≤ T
        · have h1 := ih hs1 (P := P) (Q := Q) (T := T - 3) (by omega)
            (hasLeafTriple_swap23 (hasLeafTriple_opK1_2 (hasLeafTriple_swap23 h)))
          have ht' : f3 + 6 + 2 * (T - 3) = f3 + 2 * T := by omega
          have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
          have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
          have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
          rw [ht', hb3, hb1, hc3] at h1
          exact hasLeafTriple_cast (by omega) h1
        · -- Now P, Q, T <= 2 and P + Q + T >= 4, so at least one is 2 and another is >= 1
          by_cases hP2 : P = 2
          · by_cases hQ1 : 1 ≤ Q
            · have h1 := ih hs1 (P := 0) (Q := Q - 1) (T := T) (by omega)
                (hasLeafTriple_swap13 (hasLeafTriple_swap23 (hasLeafTriple_opK2_23 (hasLeafTriple_swap23 (hasLeafTriple_swap13 h)))))
              have hp : f1 + 4 + 2 * 0 = f1 + 2 * P := by omega
              have hq : f2 + 2 + 2 * (Q - 1) = f2 + 2 * Q := by omega
              have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
              have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
              have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
              rw [hp, hq, hb3, hb1, hc3] at h1
              exact hasLeafTriple_cast (by omega) h1
            · have h1 := ih hs1 (P := 0) (Q := Q) (T := T - 1) (by omega)
                (hasLeafTriple_swap12 (hasLeafTriple_opK2_23 (hasLeafTriple_swap12 h)))
              have hp : f1 + 4 + 2 * 0 = f1 + 2 * P := by omega
              have ht' : f3 + 2 + 2 * (T - 1) = f3 + 2 * T := by omega
              have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
              have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
              have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
              rw [hp, ht', hb3, hb1, hc3] at h1
              exact hasLeafTriple_cast (by omega) h1
          · -- P <= 1, so Q + T >= 3 with Q, T <= 2
            by_cases hQ2 : Q = 2
            · have h1 := ih hs1 (P := P) (Q := Q - 2) (T := T - 1) (by omega) (hasLeafTriple_opK2_23 h)
              have hq : f2 + 4 + 2 * (Q - 2) = f2 + 2 * Q := by omega
              have ht' : f3 + 2 + 2 * (T - 1) = f3 + 2 * T := by omega
              have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
              have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
              have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
              rw [hq, ht', hb3, hb1, hc3] at h1
              exact hasLeafTriple_cast (by omega) h1
            · have h1 := ih hs1 (P := P) (Q := Q - 1) (T := T - 2) (by omega)
                (hasLeafTriple_swap23 (hasLeafTriple_opK2_23 (hasLeafTriple_swap23 h)))
              have hq : f2 + 2 + 2 * (Q - 1) = f2 + 2 * Q := by omega
              have ht' : f3 + 4 + 2 * (T - 2) = f3 + 2 * T := by omega
              have hb3 : b3 + 1 + s_rem + k = b3 + s_rem + (k + 1) := by omega
              have hb1 : b1 + 3 + 3 * k = b1 + 3 * (k + 1) := by omega
              have hc3 : c3 + 2 + s_rem + 2 * k = c3 + s_rem + 2 * (k + 1) := by omega
              rw [hq, ht', hb3, hb1, hc3] at h1
              exact hasLeafTriple_cast (by omega) h1

/-- Kernel-verified constructor for concrete `HasLeafTriple` base maps (`s = 0`). -/
private lemma mkLeafTriple {d f1 f2 f3 b3 b1 c3 : ℕ} {b_ext c_ext : Multiset ℕ} {hasL1 : Bool}
    (hd : 0 < d) (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3)
    (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (r1 r2 r3 u1 u2 u3 : Fin d) (ku1 ku2 ku3 : ℕ)
    (e12 : Fin d) (ke12a ke12b : ℕ) (e21 : Fin d) (ke21a ke21b : ℕ)
    (e13 : Fin d) (ke13a ke13b : ℕ) (e31 : Fin d) (ke31a ke31b : ℕ)
    (e23 : Fin d) (ke23a ke23b : ℕ) (e32 : Fin d) (ke32a ke32b : ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧ Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧ Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧ Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hfy_val : ∀ v : Fin d, formPermProd Ly v = fy v)
    (hfz_val : ∀ v : Fin d, formPermProd Lz v = fz v)
    (hfx_val : ∀ v : Fin d, formPermProd Lx v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v)
    (hfx : (Lx.map List.length : Multiset ℕ) + Multiset.replicate (d - (Lx.map List.length).sum) 1 = f1 ::ₘ f2 ::ₘ {f3})
    (hfy : (Ly.map List.length : Multiset ℕ) + Multiset.replicate (d - (Ly.map List.length).sum) 1 =
      Multiset.replicate b3 3 + Multiset.replicate b1 1 + b_ext)
    (hfz : (Lz.map List.length : Multiset ℕ) + Multiset.replicate (d - (Lz.map List.length).sum) 1 =
      Multiset.replicate c3 3 + c_ext)
    (h1c : (fx^[f1]) r1 = r1) (h1m : ∀ k : Fin f1, 0 < k.val → (fx^[k.val]) r1 ≠ r1)
    (h2c : (fx^[f2]) r2 = r2) (h2m : ∀ k : Fin f2, 0 < k.val → (fx^[k.val]) r2 ≠ r2)
    (h3c : (fx^[f3]) r3 = r3) (h3m : ∀ k : Fin f3, 0 < k.val → (fx^[k.val]) r3 ≠ r3)
    (hn12 : ∀ k : Fin f1, (fx^[k.val]) r1 ≠ r2)
    (hn13 : ∀ k : Fin f1, (fx^[k.val]) r1 ≠ r3)
    (hn23 : ∀ k : Fin f2, (fx^[k.val]) r2 ≠ r3)
    (hu1f : hasL1 = true → fy u1 = u1) (hu1x : hasL1 = true → (fx^[ku1]) r1 = u1)
    (hu2f : fy u2 = u2) (hu2x : (fx^[ku2]) r2 = u2)
    (hu3f : fy u3 = u3) (hu3x : (fx^[ku3]) r3 = u3)
    (he12a : (fx^[ke12a]) r1 = e12) (he12b : (fx^[ke12b]) r2 = fy e12)
    (he21a : (fx^[ke21a]) r2 = e21) (he21b : (fx^[ke21b]) r1 = fy e21)
    (he13a : (fx^[ke13a]) r1 = e13) (he13b : (fx^[ke13b]) r3 = fy e13)
    (he31a : (fx^[ke31a]) r3 = e31) (he31b : (fx^[ke31b]) r1 = fy e31)
    (he23a : (fx^[ke23a]) r2 = e23) (he23b : (fx^[ke23b]) r3 = fy e23)
    (he32a : (fx^[ke32a]) r3 = e32) (he32b : (fx^[ke32b]) r2 = fy e32) :
    HasLeafTriple d f1 f2 f3 0 b3 b1 c3 b_ext c_ext hasL1 := by
  let y := formPermProd Ly; let z := formPermProd Lz; let x := formPermProd Lx
  have htr := mkBaseTrans hd x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have h1 := mkBaseOrbit x fx hfx_val r1 f1 hf1 h1c h1m
  have h2 := mkBaseOrbit x fx hfx_val r2 f2 hf2 h2c h2m
  have h3 := mkBaseOrbit x fx hfx_val r3 f3 hf3 h3c h3m
  have hfx_it : ∀ n v, (x^[n]) v = (fx^[n]) v := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hsc_of : ∀ {k a b}, (fx^[k]) a = b → x.SameCycle b a := fun {k a b} h =>
    (sameCycle_of_nat_pow (p := x) (k := k) (by rw [Perm.coe_pow, hfx_it, h])).symm
  have hns_of : ∀ {f a b}, orbSet x a = Finset.univ.image (fun k : Fin f => (x^[k.val]) a) →
      (∀ k : Fin f, (fx^[k.val]) a ≠ b) → ¬ x.SameCycle a b := fun {f a b} horb hne hsc => by
    have hmem : b ∈ orbSet x a := mem_orbSet.mpr hsc
    rw [horb, Finset.mem_image] at hmem; rcases hmem with ⟨k, _, hk⟩; rw [hfx_it] at hk; exact hne k hk
  refine ⟨x, y, z, r1, r2, r3, htr.1, htr.2, ?_, ?_, ?_, h1.1, h2.1, h3.1,
    hns_of h1.2 hn12, hns_of h1.2 hn13, hns_of h2.2 hn23,
    fun hl1 => ⟨u1, by rw [hfy_val]; exact hu1f hl1, hsc_of (hu1x hl1)⟩,
    ⟨u2, by rw [hfy_val]; exact hu2f, hsc_of hu2x⟩,
    ⟨u3, by rw [hfy_val]; exact hu3f, hsc_of hu3x⟩,
    ⟨e12, hsc_of he12a, by rw [hfy_val]; exact hsc_of he12b⟩,
    ⟨e21, hsc_of he21a, by rw [hfy_val]; exact hsc_of he21b⟩,
    ⟨e13, hsc_of he13a, by rw [hfy_val]; exact hsc_of he13b⟩,
    ⟨e31, hsc_of he31a, by rw [hfy_val]; exact hsc_of he31b⟩,
    ⟨e23, hsc_of he23a, by rw [hfy_val]; exact hsc_of he23b⟩,
    ⟨e32, hsc_of he32a, by rw [hfy_val]; exact hsc_of he32b⟩⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]; simp
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

private lemma base_lt_11_335 :
    HasLeafTriple 11 3 3 5 0 2 3 3 ({2}) ({2}) true :=
  mkLeafTriple (d := 11) (f1 := 3) (f2 := 3) (f3 := 5)
    (b3 := 2) (b1 := 3) (c3 := 3) (b_ext := {2}) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7]] [[1, 8, 4], [6, 5, 0], [2, 9, 3], [7, 10]] [[1, 5, 8], [2, 4, 9], [0, 3, 6, 10, 7]]
    ![1, 2, 0, 4, 5, 3, 7, 6, 8, 9, 10] ![6, 8, 9, 2, 1, 0, 5, 10, 4, 3, 7] ![3, 5, 4, 6, 9, 8, 10, 0, 1, 2, 7]
    ![[], [false], [false, false], [false, true, true], [true, true, false], [true, true], [true], [false, true], [true, false], [true, false, false], [true, false, true]]
    1 2 0 8 9 10 2 2 3
    1 0 0 4 1 1
    5 1 1 0 0 0
    2 0 0 3 1 1
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_11_344 :
    HasLeafTriple 11 3 4 4 0 2 3 3 ({2}) ({2}) true :=
  mkLeafTriple (d := 11) (f1 := 3) (f2 := 4) (f3 := 4)
    (b3 := 2) (b1 := 3) (c3 := 3) (b_ext := {2}) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7]] [[1, 4, 8], [5, 6, 9], [0, 7, 10], [3, 2]] [[2, 8, 4], [0, 3, 9, 6], [1, 10, 7, 5]]
    ![1, 2, 0, 4, 5, 3, 7, 6, 8, 9, 10] ![7, 4, 3, 2, 8, 6, 9, 10, 1, 5, 0] ![3, 10, 8, 9, 2, 1, 0, 5, 4, 6, 7]
    ![[], [false], [false, false], [true, false, false], [true, false], [false, true, false], [false, true], [true], [true, true, false], [true, false, true], [true, true]]
    2 0 1 8 9 10 1 2 1
    2 0 0 3 1 2
    4 2 3 1 0 0
    0 0 0 5 3 1
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_11_245 :
    HasLeafTriple 11 2 4 5 0 2 3 3 ({2}) ({2}) false :=
  mkLeafTriple (d := 11) (f1 := 2) (f2 := 4) (f3 := 5)
    (b3 := 2) (b1 := 3) (c3 := 3) (b_ext := {2}) (c_ext := {2}) (hasL1 := false)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7]] [[5, 8, 1], [3, 7, 0], [10, 4, 2], [6, 9]] [[0, 4], [2, 8, 5, 10], [1, 7, 9, 6, 3]]
    ![1, 2, 0, 4, 5, 3, 7, 6, 8, 9, 10] ![3, 5, 10, 7, 2, 8, 9, 0, 1, 6, 4] ![4, 7, 8, 1, 0, 10, 3, 9, 5, 6, 2]
    ![[], [false], [false, false], [true], [false, true], [true, false], [false, true, true], [true, true], [true, true, false], [true, false, true, true], [true, false, false]]
    0 2 1 0 8 9 0 1 2
    4 1 2 2 0 0
    0 0 0 3 4 1
    5 2 4 1 0 0
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_11_236 :
    HasLeafTriple 11 2 3 6 0 2 3 3 ({2}) ({2}) false :=
  mkLeafTriple (d := 11) (f1 := 2) (f2 := 3) (f3 := 6)
    (b3 := 2) (b1 := 3) (c3 := 3) (b_ext := {2}) (c_ext := {2}) (hasL1 := false)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7]] [[3, 1, 8], [10, 6, 9], [2, 5, 7], [0, 4]] [[2, 3], [1, 4, 8], [0, 7, 10, 9, 6, 5]]
    ![1, 2, 0, 4, 5, 3, 7, 6, 8, 9, 10] ![4, 8, 5, 1, 0, 7, 9, 2, 3, 10, 6] ![7, 4, 3, 2, 8, 0, 5, 10, 1, 6, 9]
    ![[], [false], [false, false], [true, true, false], [true], [false, true], [false, true, false, true], [true, false, true], [true, false], [true, false, true, false, true], [true, true, false, true, false, true]]
    2 1 0 2 8 9 0 2 3
    3 1 1 1 0 0
    2 0 0 5 5 1
    4 1 5 0 0 0
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_446 :
    HasLeafTriple 14 4 4 6 0 3 5 4 (0) ({2}) true :=
  mkLeafTriple (d := 14) (f1 := 4) (f2 := 4) (f3 := 6)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[13, 0, 3], [6, 12, 1], [2, 10, 8], [7, 5, 11], [4, 9]] [[1, 13, 3, 7], [2, 12, 6, 10], [0, 8, 11, 5, 9, 4]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![3, 6, 10, 13, 9, 11, 12, 5, 2, 4, 8, 7, 1, 0] ![8, 13, 12, 7, 0, 9, 10, 1, 11, 4, 2, 5, 6, 3]
    ![[], [false], [false, false], [true], [false, true], [false, false, true], [true, false], [false, true, false], [true, true, false, false], [true, false, true], [true, false, false], [true, false, false, true], [true, true, false], [true, true]]
    1 2 0 13 10 9 1 3 4
    1 0 0 6 2 3
    3 2 5 0 0 0
    2 0 0 8 1 2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_338 :
    HasLeafTriple 14 3 3 8 0 3 5 4 (0) ({2}) true :=
  mkLeafTriple (d := 14) (f1 := 3) (f2 := 3) (f3 := 8)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[3, 9, 0], [2, 4, 11], [7, 10, 13], [1, 5, 6], [8, 12]] [[0, 11, 4], [1, 9, 3], [2, 6, 12, 8, 13, 10, 7, 5]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![3, 5, 4, 9, 11, 6, 1, 10, 12, 0, 13, 2, 8, 7] ![11, 9, 6, 1, 0, 2, 12, 5, 13, 3, 7, 4, 8, 10]
    ![[], [false], [false, false], [true], [false, true], [true, false], [true, true, false], [false, true, true, false], [false, false, true, true, false], [true, true], [true, false, true, true, false], [true, false, true], [true, false, false, true, true, false], [true, true, false, true, true, false]]
    0 1 2 11 9 10 1 1 5
    0 0 0 3 2 2
    4 2 7 2 0 0
    1 0 0 5 7 2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_356 :
    HasLeafTriple 14 3 5 6 0 3 5 4 (0) ({2}) true :=
  mkLeafTriple (d := 14) (f1 := 3) (f2 := 5) (f3 := 6)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[3, 13, 1], [12, 4, 6], [11, 2, 5], [0, 10, 8], [9, 7]] [[2, 13, 3], [1, 8, 9, 7, 4], [0, 11, 5, 12, 6, 10]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![10, 3, 5, 13, 6, 11, 12, 9, 0, 7, 8, 2, 4, 1] ![11, 8, 13, 2, 1, 12, 10, 4, 9, 7, 0, 5, 6, 3]
    ![[], [false], [false, false], [true, false], [false, true, false], [true, false, false], [false, true, true], [false, false, true, true], [true, true], [true, false, false, true, true], [true], [true, true, false, false], [true, false, true, true], [true, true, false]]
    2 1 0 13 9 10 1 2 5
    3 2 4 1 0 0
    2 0 0 5 2 2
    4 4 2 0 0 0
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_455 :
    HasLeafTriple 14 4 5 5 0 3 5 4 (0) ({2}) true :=
  mkLeafTriple (d := 14) (f1 := 4) (f2 := 5) (f3 := 5)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[11, 3, 10], [0, 13, 12], [6, 1, 4], [5, 2, 7], [9, 8]] [[2, 6, 9, 8], [0, 5, 1, 12, 13], [3, 7, 4, 11, 10]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![13, 4, 7, 10, 6, 2, 1, 5, 9, 8, 11, 3, 0, 12] ![5, 12, 6, 7, 11, 1, 9, 4, 2, 8, 3, 10, 13, 0]
    ![[], [false], [false, false], [false, false, true, false], [true, false], [false, true, false], [true, true, false], [true, false, false], [false, true, false, false], [true, false, true, false, false], [true, false, false, true, false], [true, true, false, false, true, false], [true, true], [true]]
    2 0 3 9 12 10 2 3 4
    2 0 0 1 2 0
    6 1 1 7 1 3
    5 1 0 4 2 1
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_347 :
    HasLeafTriple 14 3 4 7 0 3 5 4 (0) ({2}) true :=
  mkLeafTriple (d := 14) (f1 := 3) (f2 := 4) (f3 := 7)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := true)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[6, 0, 13], [8, 3, 10], [7, 2, 12], [11, 9, 5], [4, 1]] [[0, 7, 13], [2, 4, 8, 12], [1, 6, 10, 3, 9, 11, 5]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![13, 4, 12, 10, 1, 11, 0, 2, 3, 5, 8, 9, 7, 6] ![7, 6, 4, 9, 8, 1, 10, 13, 12, 11, 3, 5, 2, 0]
    ![[], [false], [false, false], [false, false, true, false], [true, false], [false, true, false], [true, true], [false, true, true], [false, false, true, true], [true, true, false, true, false], [true, false, false, true, false], [true, false, true, false], [true, false, false], [true]]
    0 2 1 13 12 9 2 3 4
    7 1 2 2 0 0
    0 0 0 6 1 1
    4 1 6 1 0 0
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_248 :
    HasLeafTriple 14 2 4 8 0 3 5 4 (0) ({2}) false :=
  mkLeafTriple (d := 14) (f1 := 2) (f2 := 4) (f3 := 8)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := false)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[8, 12, 1], [5, 7, 13], [10, 0, 3], [6, 11, 9], [2, 4]] [[0, 4], [2, 12, 8, 5], [1, 10, 3, 13, 7, 9, 11, 6]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![3, 8, 4, 10, 2, 7, 11, 13, 12, 6, 0, 9, 1, 5] ![4, 10, 12, 13, 0, 2, 1, 9, 5, 11, 3, 6, 8, 7]
    ![[], [false], [false, false], [true], [false, true], [false, false, true], [false, true, false], [false, false, true, false], [true, false], [true, true, false, true, false], [true, true], [true, false, true, false], [true, true, false], [true, false, false, true, false]]
    0 2 1 0 12 9 0 1 5
    4 1 3 2 0 0
    0 0 0 3 2 1
    5 3 2 1 0 0
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_266 :
    HasLeafTriple 14 2 6 6 0 3 5 4 (0) ({2}) false :=
  mkLeafTriple (d := 14) (f1 := 2) (f2 := 6) (f3 := 6)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := false)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[12, 4, 11], [1, 13, 8], [5, 6, 10], [0, 3, 9], [2, 7]] [[2, 8], [0, 7, 5, 12, 11, 4], [1, 9, 3, 10, 6, 13]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![3, 13, 7, 9, 11, 6, 10, 2, 1, 0, 5, 12, 4, 8] ![7, 9, 8, 10, 0, 12, 13, 5, 2, 3, 6, 4, 11, 1]
    ![[], [false], [false, false], [true], [false, true], [false, false, true], [false, true, true, false], [true, false, false], [true, true, false], [true, true], [true, false, true, true, false], [true, false, true], [true, true, false, true], [true, false]]
    2 0 1 2 11 9 0 4 1
    2 0 0 7 1 1
    8 1 4 1 0 0
    0 0 0 3 2 5
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_239 :
    HasLeafTriple 14 2 3 9 0 3 5 4 (0) ({2}) false :=
  mkLeafTriple (d := 14) (f1 := 2) (f2 := 3) (f3 := 9)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := false)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[6, 13, 4], [10, 0, 12], [7, 3, 9], [8, 5, 1], [11, 2]] [[4, 7], [3, 8, 9], [0, 11, 2, 5, 13, 6, 1, 10, 12]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![12, 8, 11, 9, 6, 1, 13, 3, 5, 7, 0, 2, 10, 4] ![11, 10, 5, 8, 7, 13, 1, 4, 9, 3, 12, 2, 0, 6]
    ![[], [false], [false, false], [false, true, true, false], [true, true, false, true, false], [true, true, false], [false, true, false], [false, false, true, false], [true, false], [true, false, true, true, false], [true, true], [true, false, false], [true], [true, false, true, false]]
    4 3 0 4 9 10 0 2 7
    7 1 1 3 0 0
    4 0 3 6 5 1
    8 1 5 5 3 0
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_lt_01_257 :
    HasLeafTriple 14 2 5 7 0 3 5 4 (0) ({2}) false :=
  mkLeafTriple (d := 14) (f1 := 2) (f2 := 5) (f3 := 7)
    (b3 := 3) (b1 := 5) (c3 := 4) (b_ext := 0) (c_ext := {2}) (hasL1 := false)
    (by decide) (by decide) (by decide) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[8, 1, 3], [5, 10, 11], [4, 0, 6], [7, 12, 13], [2, 9]] [[1, 4], [3, 11, 10, 5, 6], [0, 9, 2, 8, 13, 12, 7]]
    ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11, 12, 13] ![6, 3, 9, 8, 0, 10, 4, 12, 1, 2, 11, 5, 13, 7] ![9, 4, 8, 11, 1, 6, 3, 0, 13, 2, 5, 10, 7, 12]
    ![[], [false], [false, false], [true, false], [true, true], [false, true, true], [true], [false, true], [true, true, false], [true, false, false], [true, false, true, true], [true, true, false, true, true], [true, false, true], [true, true, false, true]]
    1 3 0 1 10 9 0 2 1
    4 1 3 3 0 1
    1 0 2 0 0 0
    6 4 6 8 3 4
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Helper to finish a `HasLeafTriple` realization from any permutation of `(p, q, t)`. -/
private lemma realizable_of_lt_perm {d f1 f2 f3 p q t s b3 b2 b1 c3 : ℕ}
    (hb2 : b2 ≤ 1)
    (hperm : (f1 ::ₘ f2 ::ₘ {f3} : Multiset ℕ) = p ::ₘ q ::ₘ {t})
    (ht : HasLeafTriple d f1 f2 f3 s b3 b1 c3 (if b2 = 1 then {2} else 0) {2} true ∨
          HasLeafTriple d f1 f2 f3 s b3 b1 c3 (if b2 = 1 then {2} else 0) {2} false) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hreal : ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b1 1 + (if b2 = 1 then {2} else 0) ∧
      fullCycleType z = Multiset.replicate c3 3 + {2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases ht with h | h
    · exact hasLeafTriple_toRealizable h
    · exact hasLeafTriple_toRealizable h
  rcases hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have h1 : f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 = (f1 ::ₘ f2 ::ₘ {f3}) + Multiset.replicate s 1 := by
      simp only [← Multiset.singleton_add]; abel
    have h2 : p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 = (p ::ₘ q ::ₘ {t}) + Multiset.replicate s 1 := by
      simp only [← Multiset.singleton_add]; abel
    rw [hfx, h1, hperm, ← h2]
  · rw [hfy]
    rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl
    · simp
    · simp only [ite_true, Multiset.replicate_one]; abel
  · rw [hfz, Multiset.replicate_one]

/-- Close `b2 = 1, c2 = 1` for all `s >= 1` using the 4 `d = 11` base maps. -/
private lemma realizable_h1_b2_1_c2_1 {d p q t s b3 b1 c3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hs1 : 1 ≤ s)
    (hb1 : 1 ≤ b1) (hd_a : p + q + t + s = d)
    (hd_b : 3 * b3 + 2 + b1 = d) (hd_c : 3 * c3 + 2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 1 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h3b1 : b1 % 3 = 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b1 = 3 * (m + 1) := ⟨b1 / 3 - 1, by omega⟩
  have hb3_eq : b3 = s + m + 2 := by omega
  have hc3_eq : c3 = s + 2 * m + 3 := by omega
  have hsum : p + q + t = 2 * s + 6 * m + 11 := by omega
  -- Helper to run grow3 on a `hasL1 = true` base `(a0, b0, c0)` with target `(f1, f2, f3)`
  have run3 : ∀ {a0 b0 c0 f1 f2 f3 : ℕ},
      a0 + b0 + c0 = 11 → a0 ≤ f1 → b0 ≤ f2 → c0 ≤ f3 →
      (f1 - a0) % 2 = 0 → (f2 - b0) % 2 = 0 → (f3 - c0) % 2 = 0 →
      (f1 ::ₘ f2 ::ₘ {f3} : Multiset ℕ) = p ::ₘ q ::ₘ {t} →
      HasLeafTriple 11 a0 b0 c0 0 2 3 3 {2} {2} true →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 1 2 + Multiset.replicate b1 1 ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro a0 b0 c0 f1 f2 f3 hs0 h1 h2 h3 hp1 hp2' hp3 hpm hbase
    have hfp : f1 + f2 + f3 = p + q + t := by
      have := congrArg Multiset.sum hpm; simp at this; omega
    have hg := hasLeafTriple_grow3 m (s_rem := s) (P := (f1 - a0) / 2) (Q := (f2 - b0) / 2)
      (T := (f3 - c0) / 2) hs1 (by omega) hbase
    refine realizable_of_lt_perm (b2 := 1) (by omega) hpm (Or.inl ?_)
    have hd_eq : 11 + 3 * s + 6 * m = d := by omega
    have hf1 : a0 + 2 * ((f1 - a0) / 2) = f1 := by omega
    have hf2 : b0 + 2 * ((f2 - b0) / 2) = f2 := by omega
    have hf3 : c0 + 2 * ((f3 - c0) / 2) = f3 := by omega
    have hs_eq : 0 + s = s := by omega
    have hb3' : 2 + s + m = b3 := by omega
    have hb1' : 3 + 3 * m = b1 := by omega
    have hc3' : 3 + s + 2 * m = c3 := by omega
    rw [hf1, hf2, hf3, hs_eq, hb3', hb1', hc3'] at hg
    simpa only [ite_true] using hasLeafTriple_cast hd_eq hg
  have run2 : ∀ {b0 c0 f2 f3 : ℕ},
      2 + b0 + c0 = 11 → p = 2 → b0 ≤ f2 → c0 ≤ f3 →
      (f2 - b0) % 2 = 0 → (f3 - c0) % 2 = 0 →
      (2 ::ₘ f2 ::ₘ {f3} : Multiset ℕ) = p ::ₘ q ::ₘ {t} →
      HasLeafTriple 11 2 b0 c0 0 2 3 3 {2} {2} false →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 1 2 + Multiset.replicate b1 1 ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b0 c0 f2 f3 hs0 hp_2 h2 h3 hp2' hp3 hpm hbase
    have hfp : 2 + f2 + f3 = p + q + t := by
      have := congrArg Multiset.sum hpm; simp at this; omega
    have hg := hasLeafTriple_grow2 m (s_rem := s) (Q := (f2 - b0) / 2) (T := (f3 - c0) / 2)
      (by omega) hbase
    refine realizable_of_lt_perm (b2 := 1) (by omega) hpm (Or.inr ?_)
    have hd_eq : 11 + 3 * s + 6 * m = d := by omega
    have hf2 : b0 + 2 * ((f2 - b0) / 2) = f2 := by omega
    have hf3 : c0 + 2 * ((f3 - c0) / 2) = f3 := by omega
    have hs_eq : 0 + s = s := by omega
    have hb3' : 2 + s + m = b3 := by omega
    have hb1' : 3 + 3 * m = b1 := by omega
    have hc3' : 3 + s + 2 * m = c3 := by omega
    rw [hf2, hf3, hs_eq, hb3', hb1', hc3'] at hg
    simpa only [ite_true] using hasLeafTriple_cast hd_eq hg
  -- Split by parities of (p, q, t) (sum is odd -> either OOO or EEO in some order)
  rcases Nat.even_or_odd p with ⟨kp, hkp⟩ | ⟨kp, hkp⟩ <;>
  rcases Nat.even_or_odd q with ⟨kq, hkq⟩ | ⟨kq, hkq⟩
  · -- p even, q even -> t odd
    by_cases hp_2 : p = 2
    · exact run2 (b0 := 4) (c0 := 5) (f2 := q) (f3 := t) (by omega) hp_2 (by omega) (by omega)
        (by omega) (by omega) (by rw [hp_2]) base_lt_11_245
    · exact run3 (a0 := 3) (b0 := 4) (c0 := 4) (f1 := t) (f2 := p) (f3 := q) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp only [← Multiset.singleton_add]; abel) base_lt_11_344
  · -- p even, q odd -> t even
    by_cases hp_2 : p = 2
    · exact run2 (b0 := 3) (c0 := 6) (f2 := q) (f3 := t) (by omega) hp_2 (by omega) (by omega)
        (by omega) (by omega) (by rw [hp_2]) base_lt_11_236
    · exact run3 (a0 := 3) (b0 := 4) (c0 := 4) (f1 := q) (f2 := p) (f3 := t) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp only [← Multiset.singleton_add]; abel) base_lt_11_344
  · -- p odd, q even -> t even
    exact run3 (a0 := 3) (b0 := 4) (c0 := 4) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) rfl base_lt_11_344
  · -- p odd, q odd -> t odd (t >= 5 since p + q + t >= 13)
    exact run3 (a0 := 3) (b0 := 3) (c0 := 5) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) rfl base_lt_11_335

/-- Close `b2 = 0, c2 = 1, 5 <= b1` (`k >= 1`) for all `s >= 1` using the 9 `d = 14` base maps. -/
private lemma realizable_h1_b2_0_c2_1_ge5 {d p q t s b3 b1 c3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hs1 : 1 ≤ s)
    (hb1 : 5 ≤ b1) (hd_a : p + q + t + s = d)
    (hd_b : 3 * b3 + b1 = d) (hd_c : 3 * c3 + 2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 0 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h3b1 : b1 % 3 = 2 := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b1 = 3 * (m + 1) + 2 := ⟨(b1 - 5) / 3, by omega⟩
  have hb3_eq : b3 = s + m + 3 := by omega
  have hc3_eq : c3 = s + 2 * m + 4 := by omega
  have hsum : p + q + t = 2 * s + 6 * m + 14 := by omega
  have run3 : ∀ {a0 b0 c0 f1 f2 f3 : ℕ},
      a0 + b0 + c0 = 14 → a0 ≤ f1 → b0 ≤ f2 → c0 ≤ f3 →
      (f1 - a0) % 2 = 0 → (f2 - b0) % 2 = 0 → (f3 - c0) % 2 = 0 →
      (f1 ::ₘ f2 ::ₘ {f3} : Multiset ℕ) = p ::ₘ q ::ₘ {t} →
      HasLeafTriple 14 a0 b0 c0 0 3 5 4 0 {2} true →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 0 2 + Multiset.replicate b1 1 ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro a0 b0 c0 f1 f2 f3 hs0 h1 h2 h3 hp1 hp2' hp3 hpm hbase
    have hfp : f1 + f2 + f3 = p + q + t := by
      have := congrArg Multiset.sum hpm; simp at this; omega
    have hg := hasLeafTriple_grow3 m (s_rem := s) (P := (f1 - a0) / 2) (Q := (f2 - b0) / 2)
      (T := (f3 - c0) / 2) hs1 (by omega) hbase
    refine realizable_of_lt_perm (b2 := 0) (by omega) hpm (Or.inl ?_)
    have hd_eq : 14 + 3 * s + 6 * m = d := by omega
    have hf1 : a0 + 2 * ((f1 - a0) / 2) = f1 := by omega
    have hf2 : b0 + 2 * ((f2 - b0) / 2) = f2 := by omega
    have hf3 : c0 + 2 * ((f3 - c0) / 2) = f3 := by omega
    have hs_eq : 0 + s = s := by omega
    have hb3' : 3 + s + m = b3 := by omega
    have hb1' : 5 + 3 * m = b1 := by omega
    have hc3' : 4 + s + 2 * m = c3 := by omega
    rw [hf1, hf2, hf3, hs_eq, hb3', hb1', hc3'] at hg
    simpa only [show (0 : ℕ) ≠ 1 by decide, ite_false] using hasLeafTriple_cast hd_eq hg
  have run2 : ∀ {b0 c0 f2 f3 : ℕ},
      2 + b0 + c0 = 14 → p = 2 → b0 ≤ f2 → c0 ≤ f3 →
      (f2 - b0) % 2 = 0 → (f3 - c0) % 2 = 0 →
      (2 ::ₘ f2 ::ₘ {f3} : Multiset ℕ) = p ::ₘ q ::ₘ {t} →
      HasLeafTriple 14 2 b0 c0 0 3 5 4 0 {2} false →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 0 2 + Multiset.replicate b1 1 ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b0 c0 f2 f3 hs0 hp_2 h2 h3 hp2' hp3 hpm hbase
    have hfp : 2 + f2 + f3 = p + q + t := by
      have := congrArg Multiset.sum hpm; simp at this; omega
    have hg := hasLeafTriple_grow2 m (s_rem := s) (Q := (f2 - b0) / 2) (T := (f3 - c0) / 2)
      (by omega) hbase
    refine realizable_of_lt_perm (b2 := 0) (by omega) hpm (Or.inr ?_)
    have hd_eq : 14 + 3 * s + 6 * m = d := by omega
    have hf2 : b0 + 2 * ((f2 - b0) / 2) = f2 := by omega
    have hf3 : c0 + 2 * ((f3 - c0) / 2) = f3 := by omega
    have hs_eq : 0 + s = s := by omega
    have hb3' : 3 + s + m = b3 := by omega
    have hb1' : 5 + 3 * m = b1 := by omega
    have hc3' : 4 + s + 2 * m = c3 := by omega
    rw [hf2, hf3, hs_eq, hb3', hb1', hc3'] at hg
    simpa only [show (0 : ℕ) ≠ 1 by decide, ite_false] using hasLeafTriple_cast hd_eq hg
  -- Split by parities of (p, q, t) (sum is even >= 16 -> EEE or OOE in some order)
  rcases Nat.even_or_odd p with ⟨kp, hkp⟩ | ⟨kp, hkp⟩ <;>
  rcases Nat.even_or_odd q with ⟨kq, hkq⟩ | ⟨kq, hkq⟩
  · -- EEE
    by_cases hp_2 : p = 2
    · by_cases hq_4 : q = 4
      · exact run2 (b0 := 4) (c0 := 8) (f2 := q) (f3 := t) (by omega) hp_2 (by omega) (by omega)
          (by omega) (by omega) (by rw [hp_2]) base_lt_01_248
      · exact run2 (b0 := 6) (c0 := 6) (f2 := q) (f3 := t) (by omega) hp_2 (by omega) (by omega)
          (by omega) (by omega) (by rw [hp_2]) base_lt_01_266
    · exact run3 (a0 := 4) (b0 := 4) (c0 := 6) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl base_lt_01_446
  · -- EOO (p even, q odd, t odd)
    by_cases hp_2 : p = 2
    · by_cases hq_3 : q = 3
      · exact run2 (b0 := 3) (c0 := 9) (f2 := q) (f3 := t) (by omega) hp_2 (by omega) (by omega)
          (by omega) (by omega) (by rw [hp_2]) base_lt_01_239
      · exact run2 (b0 := 5) (c0 := 7) (f2 := q) (f3 := t) (by omega) hp_2 (by omega) (by omega)
          (by omega) (by omega) (by rw [hp_2]) base_lt_01_257
    · by_cases hq_3 : q = 3
      · exact run3 (a0 := 3) (b0 := 4) (c0 := 7) (f1 := q) (f2 := p) (f3 := t) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by simp only [← Multiset.singleton_add]; abel) base_lt_01_347
      · exact run3 (a0 := 4) (b0 := 5) (c0 := 5) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) rfl base_lt_01_455
  · -- OEO (p odd, q even, t odd)
    by_cases hp_3 : p = 3
    · exact run3 (a0 := 3) (b0 := 4) (c0 := 7) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl base_lt_01_347
    · exact run3 (a0 := 4) (b0 := 5) (c0 := 5) (f1 := q) (f2 := p) (f3 := t) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp only [← Multiset.singleton_add]; abel) base_lt_01_455
  · -- OOE (p odd, q odd, t even >= 6)
    by_cases hq_3 : q = 3
    · exact run3 (a0 := 3) (b0 := 3) (c0 := 8) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl base_lt_01_338
    · exact run3 (a0 := 3) (b0 := 5) (c0 := 6) (f1 := p) (f2 := q) (f3 := t) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl base_lt_01_356



-- =====================================================================
-- Section 2: Closed-Form `chain3` for `b1 = 1` and `(b2 = 0, c2 = 1, b1 = 2)`
-- =====================================================================

/-- Fast parity-target witness: avoids `split_ifs` on `binLp`/`binRp` by exhibiting a single target `T`
    inside `[binL, binR]` of the right parity. -/
private lemma binLp_le_target_le_binRp {N A E mn mx B3 B1 off s T : ℤ}
    (hL0 : mn ≤ T) (hL1 : (N + A - s + 1) / 2 ≤ T) (hL2 : (N + s - E + 2) / 3 ≤ T)
    (hL3 : (N + s - E - B3 + 1) / 2 ≤ T)
    (hR0 : T ≤ mx) (hR1 : T ≤ (2 * N + A - s) / 3) (hR2 : T ≤ N + s - E)
    (hR3 : T ≤ (N + s - E + B1) / 2)
    (hpar : T % 2 = (N + s + E + off) % 2) :
    binLp N A E mn B3 off s ≤ T ∧ T ≤ binRp N A E mx B1 off s := by
  have hL : binL N A E mn B3 s ≤ T := max_le (max_le hL0 hL1) (max_le hL2 hL3)
  have hR : T ≤ binR N A E mx B1 s := le_min (le_min hR0 hR1) (le_min hR2 hR3)
  have hp := binLp_props N A E mn B3 off s
  have hr := binRp_props N A E mx B1 off s
  exact ⟨by clear * - hL hpar hp; omega, by clear * - hR hpar hr; omega⟩

/-- Single-bin target witness on outer Mode `+1` (`A = 1, E = 0, o = 0`) at `u = (f - 1) / 2`. -/
private lemma binLp_binRp_outer_pos_half {f B3 B1 u : ℕ} (hf : 2 ≤ f)
    (hu : u = (f - 1) / 2) (huB : u ≤ B3) (hB1 : 1 ≤ B1) :
    binLp (f - 1) 1 0 1 B3 0 u ≤ (f / 2 : ℤ) ∧
    (f / 2 : ℤ) ≤ binRp (f - 1) 1 0 (f - 1) B1 0 u := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f = 2 * k ∨ f = 2 * k + 1 := ⟨f / 2, by omega⟩
  rcases hk with rfl | rfl <;>
    exact binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Single-bin target witness on outer Mode `-1` (`A = 0, E = 1, o = 0`) at `u = (f - 2) / 2` for even `f >= 4`. -/
private lemma binLp_binRp_outer_neg_even {f B3 B1 u : ℕ} (hf : 4 ≤ f) (he : f % 2 = 0)
    (hu : u = (f - 2) / 2) (huB : u ≤ B3) (hB1 : 1 ≤ B1) :
    binLp (f - 1) 0 1 0 B3 0 u ≤ ((f - 2) / 2 : ℤ) ∧
    ((f - 2) / 2 : ℤ) ≤ binRp (f - 1) 0 1 (f - 2) B1 0 u := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, f = 2 * k := ⟨f / 2, by omega⟩
  exact binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma binLp_mid_m2_o0 {c B3 B1 : ℕ} (hc : 2 ≤ c) (hcB : c - 2 ≤ B3) (hB1 : 1 ≤ B1) :
    (binLp ((2 * c + 1 : ℕ) - 3) (-1) 1 0 B3 0 (c - 2 : ℕ) ≤ ((c : ℤ) - 1) ∧
     ((c : ℤ) - 1) ≤ binRp ((2 * c + 1 : ℕ) - 3) (-1) 1 (((2 * c + 1 : ℕ) - 3) - 1) B1 0 (c - 2 : ℕ)) ∧
    (binLp ((2 * c : ℕ) - 3) (-1) 1 0 B3 0 (c - 2 : ℕ) ≤ ((c : ℤ) - 2) ∧
     ((c : ℤ) - 2) ≤ binRp ((2 * c : ℕ) - 3) (-1) 1 (((2 * c : ℕ) - 3) - 1) B1 0 (c - 2 : ℕ)) :=
  ⟨binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega),
   binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private lemma binLp_mid_m2_o1 {c B3 B1 : ℕ} (hc : 3 ≤ c) (hcB : c - 3 ≤ B3) (hB1 : 1 ≤ B1) :
    (binLp ((2 * c + 1 : ℕ) - 3) (-1) 1 0 B3 1 (c - 3 : ℕ) ≤ ((c : ℤ) - 1) ∧
     ((c : ℤ) - 1) ≤ binRp ((2 * c + 1 : ℕ) - 3) (-1) 1 (((2 * c + 1 : ℕ) - 3) - 1) B1 1 (c - 3 : ℕ)) ∧
    (binLp ((2 * c : ℕ) - 3) (-1) 1 0 B3 1 (c - 3 : ℕ) ≤ ((c : ℤ) - 2) ∧
     ((c : ℤ) - 2) ≤ binRp ((2 * c : ℕ) - 3) (-1) 1 (((2 * c : ℕ) - 3) - 1) B1 1 (c - 3 : ℕ)) :=
  ⟨binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega),
   binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private lemma chain3_mode1_bounds {d f1 f2 f3 s B3 B2 B1 C3 C2 s1 s2 s3 : ℕ}
    {o1 o2 o3 : ℤ}
    (ho1 : o1 = 0 ∨ o1 = 1) (ho2 : o2 = 0 ∨ o2 = 1) (ho3 : o3 = 0 ∨ o3 = 1)
    (ho_sum : o1 + o2 + o3 = (B2 : ℤ))
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hd_eq : f1 + f2 + f3 + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (h1 : binLp (f1 - 1) 1 0 1 B3 o1 s1 ≤ binRp (f1 - 1) 1 0 (f1 - 1) B1 o1 s1)
    (h2 : binLp (f2 - 3) (-1) 1 0 B3 o2 s2 ≤ binRp (f2 - 3) (-1) 1 ((f2 - 3) - 1) B1 o2 s2)
    (h3 : binLp (f3 - 1) 1 0 1 B3 o3 s3 ≤ binRp (f3 - 1) 1 0 (f3 - 1) B1 o3 s3)
    (hFL : binLp (f1 - 1) 1 0 1 B3 o1 s1 + binLp (f2 - 3) (-1) 1 0 B3 o2 s2 +
      binLp (f3 - 1) 1 0 1 B3 o3 s3 ≤ (B3 + B2 + B1 : ℤ))
    (hFR : (B3 + B2 + B1 : ℤ) ≤ binRp (f1 - 1) 1 0 (f1 - 1) B1 o1 s1 +
      binRp (f2 - 3) (-1) 1 ((f2 - 3) - 1) B1 o2 s2 + binRp (f3 - 1) 1 0 (f3 - 1) B1 o3 s3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd2 : (-2 : ℤ) / 2 = -1 := by decide
  have hne : (-2 : ℤ) ≠ 2 := by decide
  exact chain3_of_3bin_bounds_b2_01 (del1 := 1) (del2 := -2) (del3 := 1)
    (Or.inl rfl) (Or.inl rfl) (by decide) ho1 ho2 ho3 ho_sum
    hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
    (by simp only [↓reduceIte]; exact h1)
    (by simp only [hd2, neg_neg, hne, ↓reduceIte]; exact h2)
    (by simp only [↓reduceIte]; exact h3)
    (by simp only [hd2, neg_neg, hne, ↓reduceIte]; exact hFL)
    (by simp only [hd2, neg_neg, ↓reduceIte]; exact hFR)

private lemma chain3_mode1_targets {d f1 f2 f3 s B3 B2 B1 C3 C2 s1 s2 s3 : ℕ}
    {o1 o2 o3 T1 T2 T3 : ℤ}
    (ho1 : o1 = 0 ∨ o1 = 1) (ho2 : o2 = 0 ∨ o2 = 1) (ho3 : o3 = 0 ∨ o3 = 1)
    (ho_sum : o1 + o2 + o3 = (B2 : ℤ))
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hd_eq : f1 + f2 + f3 + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hT : T1 + T2 + T3 = (B3 + B2 + B1 : ℤ))
    (h1 : binLp (f1 - 1) 1 0 1 B3 o1 s1 ≤ T1 ∧ T1 ≤ binRp (f1 - 1) 1 0 (f1 - 1) B1 o1 s1)
    (h2 : binLp (f2 - 3) (-1) 1 0 B3 o2 s2 ≤ T2 ∧ T2 ≤ binRp (f2 - 3) (-1) 1 ((f2 - 3) - 1) B1 o2 s2)
    (h3 : binLp (f3 - 1) 1 0 1 B3 o3 s3 ≤ T3 ∧ T3 ≤ binRp (f3 - 1) 1 0 (f3 - 1) B1 o3 s3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z :=
  chain3_mode1_bounds ho1 ho2 ho3 ho_sum
    hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
    (le_trans h1.1 h1.2) (le_trans h2.1 h2.2) (le_trans h3.1 h3.2)
    (by clear * - h1 h2 h3 hT; omega) (by clear * - h1 h2 h3 hT; omega)

private lemma chain3_mode2_targets {d f1 f2 f3 s B3 B2 B1 C3 C2 s1 s2 s3 : ℕ}
    {o1 o2 o3 T1 T2 T3 : ℤ}
    (ho1 : o1 = 0 ∨ o1 = 1) (ho2 : o2 = 0 ∨ o2 = 1) (ho3 : o3 = 0 ∨ o3 = 1)
    (ho_sum : o1 + o2 + o3 = (B2 : ℤ))
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hd_eq : f1 + f2 + f3 + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hT : T1 + T2 + T3 = (B3 + B2 + B1 : ℤ))
    (h1 : binLp (f1 - 1) 1 0 1 B3 o1 s1 ≤ T1 ∧ T1 ≤ binRp (f1 - 1) 1 0 (f1 - 1) B1 o1 s1)
    (h2 : binLp (f2 - 3) 0 0 0 B3 o2 s2 ≤ T2 ∧ T2 ≤ binRp (f2 - 3) 0 0 (f2 - 3) B1 o2 s2)
    (h3 : binLp (f3 - 1) 0 1 0 B3 o3 s3 ≤ T3 ∧ T3 ≤ binRp (f3 - 1) 0 1 (f3 - 2) B1 o3 s3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd2 : (0 : ℤ) / 2 = 0 := by decide
  have hne1 : (0 : ℤ) ≠ 2 := by decide
  have hne2 : (0 : ℤ) ≠ -2 := by decide
  have hne3 : (-1 : ℤ) ≠ 1 := by decide
  exact chain3_of_3bin_bounds_b2_01 (del1 := 1) (del2 := 0) (del3 := -1)
    (Or.inl rfl) (Or.inr rfl) (by decide) ho1 ho2 ho3 ho_sum
    hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
    (by simp only [↓reduceIte]; exact le_trans h1.1 h1.2)
    (by simp only [hd2, neg_zero, hne1, hne2, ↓reduceIte, sub_zero]; exact le_trans h2.1 h2.2)
    (by simp only [hne3, ↓reduceIte]; exact le_trans h3.1 h3.2)
    (by simp only [hd2, neg_zero, hne1, hne3, ↓reduceIte]; clear * - h1 h2 h3 hT; omega)
    (by simp only [hd2, neg_zero, hne2, hne3, ↓reduceIte, sub_zero]; clear * - h1 h2 h3 hT; omega)

private lemma realizable_h1_3s7 {d p q t s b3 c3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hs1 : 1 ≤ s)
    (hd_a : p + q + t + s = d) (hb3_eq : b3 = s + 2) (hc3_eq : c3 = s + 1) (hd_eq : d = 3 * s + 7) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 0 2 + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hb3_eq; subst hc3_eq
  have hsum : p + q + t = 2 * s + 7 := by omega
  by_cases h333 : p = 3 ∧ q = 3 ∧ t = 3
  · rcases h333 with ⟨rfl, rfl, rfl⟩
    have hs_1 : s = 1 := by omega
    subst hs_1
    have hd_10 : d = 10 := by omega
    subst hd_10
    exact chain3_of_3bin_bounds_b2_01 (d := 10) (f1 := 3) (f2 := 3) (f3 := 3)
      (s := 1) (B3 := 1) (B2 := 0) (B1 := 1) (C3 := 0) (C2 := 2) (s1 := 1) (s2 := 0) (s3 := 0)
      (del1 := 1) (del2 := 0) (del3 := -1) (o1 := 0) (o2 := 0) (o3 := 0)
      (Or.inl rfl) (Or.inr rfl) (by omega) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, p = 2 * a ∨ p = 2 * a + 1 := ⟨p / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, q = 2 * b ∨ q = 2 * b + 1 := ⟨q / 2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, t = 2 * c ∨ t = 2 * c + 1 := ⟨t / 2, by omega⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · omega
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a) (B3 := s) (B1 := 1) (u := a - 1) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_neg_even (f := 2 * b) (B3 := s) (B1 := 1) (u := b - 1) (by omega) (by omega) (by omega) (by omega) le_rfl
      have h2 : binLp ((2 * c + 1 : ℕ) - 3) 0 0 0 s 0 (c - 1 : ℕ) ≤ ((c : ℤ) - 1) ∧
          ((c : ℤ) - 1) ≤ binRp ((2 * c + 1 : ℕ) - 3) 0 0 ((2 * c + 1 : ℕ) - 3) (1 : ℕ) 0 (c - 1 : ℕ) :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      have hres := chain3_mode2_targets (d := d) (f1 := 2 * a) (f2 := 2 * c + 1) (f3 := 2 * b)
        (s := s) (B3 := s) (B2 := 0) (B1 := 1) (C3 := s - 1) (C2 := 2) (s1 := a - 1) (s2 := c - 1) (s3 := b - 1)
        (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a) (B3 := s) (B1 := 1) (u := a - 1) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_pos_half (f := 2 * b + 1) (B3 := s) (B1 := 1) (u := b) (by omega) (by omega) (by omega) le_rfl
      have h2 := (binLp_mid_m2_o0 (c := c) (B3 := s) (B1 := 1) (by omega) (by omega) le_rfl).2
      have hres := chain3_mode1_targets (d := d) (f1 := 2 * a) (f2 := 2 * c) (f3 := 2 * b + 1)
        (s := s) (B3 := s) (B2 := 0) (B1 := 1) (C3 := s - 1) (C2 := 2) (s1 := a - 1) (s2 := c - 2) (s3 := b)
        (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩
    · omega
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a + 1) (B3 := s) (B1 := 1) (u := a) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_pos_half (f := 2 * b) (B3 := s) (B1 := 1) (u := b - 1) (by omega) (by omega) (by omega) le_rfl
      have h2 := (binLp_mid_m2_o0 (c := c) (B3 := s) (B1 := 1) (by omega) (by omega) le_rfl).2
      have hres := chain3_mode1_targets (d := d) (f1 := 2 * a + 1) (f2 := 2 * c) (f3 := 2 * b)
        (s := s) (B3 := s) (B2 := 0) (B1 := 1) (C3 := s - 1) (C2 := 2) (s1 := a) (s2 := c - 2) (s3 := b - 1)
        (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩
    · omega
    · omega
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a + 1) (B3 := s) (B1 := 1) (u := a) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_pos_half (f := 2 * b + 1) (B3 := s) (B1 := 1) (u := b) (by omega) (by omega) (by omega) le_rfl
      have h2 := (binLp_mid_m2_o0 (c := c) (B3 := s) (B1 := 1) (by omega) (by omega) le_rfl).1
      have hres := chain3_mode1_targets (d := d) (f1 := 2 * a + 1) (f2 := 2 * c + 1) (f3 := 2 * b + 1)
        (s := s) (B3 := s) (B2 := 0) (B1 := 1) (C3 := s - 1) (C2 := 2) (s1 := a) (s2 := c - 2) (s3 := b)
        (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩

private lemma realizable_h1_3s8 {d p q t s b3 c3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hs1 : 1 ≤ s)
    (hd_a : p + q + t + s = d) (hb3_eq : b3 = s + 2) (hc3_eq : c3 = s + 2) (hd_eq : d = 3 * s + 8) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 0 2 + Multiset.replicate 2 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 1 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hb3_eq; subst hc3_eq
  have hsum : p + q + t = 2 * s + 8 := by omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, p = 2 * a ∨ p = 2 * a + 1 := ⟨p / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, q = 2 * b ∨ q = 2 * b + 1 := ⟨q / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, t = 2 * c ∨ t = 2 * c + 1 := ⟨t / 2, by omega⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · have h1 := binLp_binRp_outer_pos_half (f := 2 * a) (B3 := s) (B1 := 2) (u := a - 1) hp2 (by omega) (by omega) (by omega)
    have h3 := binLp_binRp_outer_pos_half (f := 2 * b) (B3 := s) (B1 := 2) (u := b - 1) (by omega) (by omega) (by omega) (by omega)
    have h2 := (binLp_mid_m2_o0 (c := c) (B3 := s) (B1 := 2) (by omega) (by omega) (by omega)).2
    have hres := chain3_mode1_targets (d := d) (f1 := 2 * a) (f2 := 2 * c) (f3 := 2 * b)
      (s := s) (B3 := s) (B2 := 0) (B1 := 2) (C3 := s) (C2 := 1) (s1 := a - 1) (s2 := c - 2) (s3 := b - 1)
      (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
      hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, by rw [hfy], by rw [hfz], hxyz, htr⟩
  · omega
  · omega
  · have h1 := binLp_binRp_outer_pos_half (f := 2 * a) (B3 := s) (B1 := 2) (u := a - 1) hp2 (by omega) (by omega) (by omega)
    have h3 := binLp_binRp_outer_pos_half (f := 2 * b + 1) (B3 := s) (B1 := 2) (u := b) (by omega) (by omega) (by omega) (by omega)
    have h2 := (binLp_mid_m2_o0 (c := c) (B3 := s) (B1 := 2) (by omega) (by omega) (by omega)).1
    have hres := chain3_mode1_targets (d := d) (f1 := 2 * a) (f2 := 2 * c + 1) (f3 := 2 * b + 1)
      (s := s) (B3 := s) (B2 := 0) (B1 := 2) (C3 := s) (C2 := 1) (s1 := a - 1) (s2 := c - 2) (s3 := b)
      (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
      hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, by rw [hfy], by rw [hfz], hxyz, htr⟩
  · omega
  · have h1 := binLp_binRp_outer_pos_half (f := 2 * a + 1) (B3 := s) (B1 := 2) (u := a) hp2 (by omega) (by omega) (by omega)
    have h3 := binLp_binRp_outer_pos_half (f := 2 * b) (B3 := s) (B1 := 2) (u := b - 1) (by omega) (by omega) (by omega) (by omega)
    have h2 := (binLp_mid_m2_o0 (c := c) (B3 := s) (B1 := 2) (by omega) (by omega) (by omega)).1
    have hres := chain3_mode1_targets (d := d) (f1 := 2 * a + 1) (f2 := 2 * c + 1) (f3 := 2 * b)
      (s := s) (B3 := s) (B2 := 0) (B1 := 2) (C3 := s) (C2 := 1) (s1 := a) (s2 := c - 2) (s3 := b - 1)
      (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
      hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, by rw [hfy], by rw [hfz], hxyz, htr⟩
  · have h1 := binLp_binRp_outer_pos_half (f := 2 * a + 1) (B3 := s) (B1 := 2) (u := a) hp2 (by omega) (by omega) (by omega)
    have h2 : binLp ((2 * b + 1 : ℕ) - 3) 0 0 0 s 0 (b - 1 : ℕ) ≤ ((b : ℤ) - 1) ∧
        ((b : ℤ) - 1) ≤ binRp ((2 * b + 1 : ℕ) - 3) 0 0 ((2 * b + 1 : ℕ) - 3) (2 : ℕ) 0 (b - 1 : ℕ) :=
      binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 : binLp ((2 * c : ℕ) - 1) 0 1 0 s 0 (c - 2 : ℕ) ≤ (c : ℤ) ∧
        (c : ℤ) ≤ binRp ((2 * c : ℕ) - 1) 0 1 ((2 * c : ℕ) - 2) (2 : ℕ) 0 (c - 2 : ℕ) :=
      binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hres := chain3_mode2_targets (d := d) (f1 := 2 * a + 1) (f2 := 2 * b + 1) (f3 := 2 * c)
      (s := s) (B3 := s) (B2 := 0) (B1 := 2) (C3 := s) (C2 := 1) (s1 := a) (s2 := b - 1) (s3 := c - 2)
      (o1 := 0) (o2 := 0) (o3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
      hp2 hq3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, by rw [hfy], by rw [hfz], hxyz, htr⟩
  · omega

private lemma realizable_h1_3s9 {d p q t s b3 c3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hs1 : 1 ≤ s)
    (hd_a : p + q + t + s = d) (hb3_eq : b3 = s + 2) (hc3_eq : c3 = s + 1) (hd_eq : d = 3 * s + 9) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 1 2 + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate 3 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hb3_eq; subst hc3_eq
  have hsum : p + q + t = 2 * s + 9 := by omega
  by_cases hfin : (p = 3 ∧ q = 4 ∧ t = 4) ∨ (p = 3 ∧ q = 3 ∧ t = 5) ∨
      (p = 3 ∧ q = 5 ∧ t = 5) ∨ (p = 5 ∧ q = 5 ∧ t = 5)
  · rcases hfin with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hs_1 : s = 1 := by omega
      subst hs_1
      have hd_12 : d = 12 := by omega
      subst hd_12
      exact chain3_of_3bin_bounds_b2_01 (d := 12) (f1 := 3) (f2 := 4) (f3 := 4)
        (s := 1) (B3 := 1) (B2 := 1) (B1 := 1) (C3 := 0) (C2 := 3) (s1 := 1) (s2 := 0) (s3 := 0)
        (del1 := 1) (del2 := -2) (del3 := 1) (o1 := 0) (o2 := 0) (o3 := 1)
        (Or.inl rfl) (Or.inl rfl) (by omega) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hs_1 : s = 1 := by omega
      subst hs_1
      have hd_12 : d = 12 := by omega
      subst hd_12
      rcases chain3_of_3bin_bounds_b2_01 (d := 12) (f1 := 3) (f2 := 5) (f3 := 3)
        (s := 1) (B3 := 1) (B2 := 1) (B1 := 1) (C3 := 0) (C2 := 3) (s1 := 1) (s2 := 0) (s3 := 0)
        (del1 := 1) (del2 := 0) (del3 := -1) (o1 := 0) (o2 := 1) (o3 := 0)
        (Or.inl rfl) (Or.inr rfl) (by omega) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
    · have hs_2 : s = 2 := by omega
      subst hs_2
      have hd_15 : d = 15 := by omega
      subst hd_15
      exact chain3_of_3bin_bounds_b2_01 (d := 15) (f1 := 3) (f2 := 5) (f3 := 5)
        (s := 2) (B3 := 2) (B2 := 1) (B1 := 1) (C3 := 1) (C2 := 3) (s1 := 1) (s2 := 0) (s3 := 1)
        (del1 := 1) (del2 := -2) (del3 := 1) (o1 := 0) (o2 := 0) (o3 := 1)
        (Or.inl rfl) (Or.inl rfl) (by omega) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hs_3 : s = 3 := by omega
      subst hs_3
      have hd_18 : d = 18 := by omega
      subst hd_18
      exact chain3_of_3bin_bounds_b2_01 (d := 18) (f1 := 5) (f2 := 5) (f3 := 5)
        (s := 3) (B3 := 3) (B2 := 1) (B1 := 1) (C3 := 2) (C2 := 3) (s1 := 2) (s2 := 0) (s3 := 1)
        (del1 := 1) (del2 := 0) (del3 := -1) (o1 := 0) (o2 := 1) (o3 := 0)
        (Or.inl rfl) (Or.inr rfl) (by omega) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, p = 2 * a ∨ p = 2 * a + 1 := ⟨p / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, q = 2 * b ∨ q = 2 * b + 1 := ⟨q / 2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, t = 2 * c ∨ t = 2 * c + 1 := ⟨t / 2, by omega⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · omega
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a) (B3 := s) (B1 := 1) (u := a - 1) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_neg_even (f := 2 * b) (B3 := s) (B1 := 1) (u := b - 1) (by omega) (by omega) (by omega) (by omega) le_rfl
      have h2 : binLp ((2 * c + 1 : ℕ) - 3) 0 0 0 s 1 (c - 2 : ℕ) ≤ ((c : ℤ) - 1) ∧
          ((c : ℤ) - 1) ≤ binRp ((2 * c + 1 : ℕ) - 3) 0 0 ((2 * c + 1 : ℕ) - 3) (1 : ℕ) 1 (c - 2 : ℕ) :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      have hres := chain3_mode2_targets (d := d) (f1 := 2 * a) (f2 := 2 * c + 1) (f3 := 2 * b)
        (s := s) (B3 := s) (B2 := 1) (B1 := 1) (C3 := s - 1) (C2 := 3) (s1 := a - 1) (s2 := c - 2) (s3 := b - 1)
        (o1 := 0) (o2 := 1) (o3 := 0) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a) (B3 := s) (B1 := 1) (u := a - 1) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_pos_half (f := 2 * b + 1) (B3 := s) (B1 := 1) (u := b) (by omega) (by omega) (by omega) le_rfl
      have h2 := (binLp_mid_m2_o1 (c := c) (B3 := s) (B1 := 1) (by omega) (by omega) le_rfl).2
      have hres := chain3_mode1_targets (d := d) (f1 := 2 * a) (f2 := 2 * c) (f3 := 2 * b + 1)
        (s := s) (B3 := s) (B2 := 1) (B1 := 1) (C3 := s - 1) (C2 := 3) (s1 := a - 1) (s2 := c - 3) (s3 := b)
        (o1 := 0) (o2 := 1) (o3 := 0) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩
    · omega
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a + 1) (B3 := s) (B1 := 1) (u := a) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_pos_half (f := 2 * b) (B3 := s) (B1 := 1) (u := b - 1) (by omega) (by omega) (by omega) le_rfl
      have h2 := (binLp_mid_m2_o1 (c := c) (B3 := s) (B1 := 1) (by omega) (by omega) le_rfl).2
      have hres := chain3_mode1_targets (d := d) (f1 := 2 * a + 1) (f2 := 2 * c) (f3 := 2 * b)
        (s := s) (B3 := s) (B2 := 1) (B1 := 1) (C3 := s - 1) (C2 := 3) (s1 := a) (s2 := c - 3) (s3 := b - 1)
        (o1 := 0) (o2 := 1) (o3 := 0) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩
    · omega
    · omega
    · have h1 := binLp_binRp_outer_pos_half (f := 2 * a + 1) (B3 := s) (B1 := 1) (u := a) hp2 (by omega) (by omega) le_rfl
      have h3 := binLp_binRp_outer_pos_half (f := 2 * b + 1) (B3 := s) (B1 := 1) (u := b) (by omega) (by omega) (by omega) le_rfl
      have h2 := (binLp_mid_m2_o1 (c := c) (B3 := s) (B1 := 1) (by omega) (by omega) le_rfl).1
      have hres := chain3_mode1_targets (d := d) (f1 := 2 * a + 1) (f2 := 2 * c + 1) (f3 := 2 * b + 1)
        (s := s) (B3 := s) (B2 := 1) (B1 := 1) (C3 := s - 1) (C2 := 3) (s1 := a) (s2 := c - 3) (s3 := b)
        (o1 := 0) (o2 := 1) (o3 := 0) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy], by rw [hfz, show s - 1 + 2 = s + 1 by omega], hxyz, htr⟩

-- =====================================================================

-- Section 5: Top-Level Unpacking & Proof of H1.R1.H3.R1.H3
-- =====================================================================

private lemma multiset_card_sum_123_h3 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 3 + m.count 2 + m.count 1 ∧
    m.sum = 3 * m.count 3 + 2 * m.count 2 + m.count 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_pos : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have ha_le3 : a ≤ 3 := hle3 a (Multiset.mem_cons_self a s)
    have hih := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hle3 x (Multiset.mem_cons_of_mem hx))
    have ha123 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha123 with rfl | rfl | rfl <;> (simp; omega)

private lemma unpack_r3_a_h3 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr3 : (a.filter (2 ≤ ·)).card = 3) (ha2 : a.count 2 ≤ 1) :
    ∃ p q t : ℕ, 2 ≤ p ∧ p ≤ q ∧ q ≤ t ∧ 3 ≤ q ∧ 1 ≤ a.count 1 ∧
      a.card = a.count 1 + 3 ∧
      a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 ∧
      p + q + t + a.count 1 = d := by
  have hsp := (Multiset.filter_add_not (2 ≤ ·) a).symm
  have h1_filt : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    have heq : a.filter (fun x => ¬ 2 ≤ x) = a.filter (1 = ·) := by
      apply Multiset.filter_congr; intro x hx; have := ha.1 x hx; omega
    rw [heq]
    exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq a 1).symm,
      fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
  have hcard : a.card = a.count 1 + 3 := by
    have hc := congrArg Multiset.card hsp
    rw [Multiset.card_add, hr3, h1_filt, Multiset.card_replicate] at hc; omega
  have hs1 : 1 ≤ a.count 1 := by omega
  set L := (a.filter (2 ≤ ·)).sort (· ≤ ·)
  have hL_perm : (L : Multiset ℕ) = a.filter (2 ≤ ·) := Multiset.sort_eq _ _
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hL_len : L.length = 3 := by
    have := congrArg Multiset.card hL_perm; rw [Multiset.coe_card, hr3] at this; exact this
  obtain ⟨p, q, t, hL_eq⟩ : ∃ p q t, L = [p, q, t] := by
    rcases L with _ | ⟨p, _ | ⟨q, _ | ⟨t, _ | _⟩⟩⟩ <;> simp at hL_len
    exact ⟨p, q, t, rfl⟩
  rw [hL_eq] at hL_perm hL_sort
  have hpq : p ≤ q := (List.pairwise_cons.mp hL_sort).1 q (by simp)
  have hqt : q ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1 t (by simp)
  have ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 := by
    conv_lhs => rw [hsp, h1_filt, ← hL_perm]
    simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.cons_add, zero_add]
  have hp2 : 2 ≤ p := by
    have hp_in : p ∈ a.filter (2 ≤ ·) := hL_perm ▸ Multiset.mem_coe.mpr (by simp)
    exact (Multiset.mem_filter.mp hp_in).2
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hp_2 : p = 2 := by omega
    have hq_2 : q = 2 := by omega
    have hcnt : 2 ≤ a.count 2 := by
      rw [ha_eq, hp_2, hq_2, Multiset.count_cons_self, Multiset.count_cons_self]; omega
    omega
  have hsum : p + q + t + a.count 1 = d := by
    have hs := ha.2.1; rw [ha_eq] at hs; simp at hs; omega
  exact ⟨p, q, t, hp2, hpq, hqt, hq3, hs1, hcard, ha_eq, hsum⟩

private lemma unpack_b3c3_h3 {d s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (h1b : 1 ∈ b) (h1nc : 1 ∉ c)
    (hb3 : ∀ x ∈ b, x ≤ 3) (hc3 : ∀ y ∈ c, y ≤ 3)
    (hsum_card : (s + 3) + b.card + c.card = d + 2) :
    1 ≤ b.count 1 ∧ 1 ≤ c.count 3 ∧ 1 ≤ c.count 2 ∧
    b.card = b.count 3 + b.count 2 + b.count 1 ∧
    c.card = c.count 3 + c.count 2 ∧
    b = Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 + Multiset.replicate (b.count 1) 1 ∧
    c = Multiset.replicate (c.count 3) 3 + Multiset.replicate (c.count 2) 2 ∧
    3 * b.count 3 + 2 * b.count 2 + b.count 1 = d ∧
    3 * c.count 3 + 2 * c.count 2 = d ∧
    b.count 3 + c.count 3 = 2 * s + b.count 1 + 2 := by
  have hb1 : 1 ≤ b.count 1 := Multiset.count_pos.mpr h1b
  have hcs_b := multiset_card_sum_123_h3 hb.1 hb3
  have hcs_c := multiset_card_sum_123_h3 hc.1 hc3
  rw [hb.2.1] at hcs_b; rw [hc.2.1] at hcs_c
  have hc1_0 : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1nc
  have hc3_pos : 1 ≤ c.count 3 := by
    by_contra h0
    have hdvd : 2 ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
      have hpos := hc.1 y hy; have hle := hc3 y hy
      have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
      have hne3 : y ≠ 3 := fun h => by
        have := Multiset.count_pos.mpr (h ▸ hy); omega
      have hy2 : y = 2 := by omega
      rw [hy2]
    rw [hc.2.2.2] at hdvd; omega
  have hc2_pos : 1 ≤ c.count 2 := by
    by_contra h0
    have hdvd : 3 ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
      have hpos := hc.1 y hy; have hle := hc3 y hy
      have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
      have hne2 : y ≠ 2 := fun h => by
        have := Multiset.count_pos.mpr (h ▸ hy); omega
      have hy3 : y = 3 := by omega
      rw [hy3]
    rw [hc.2.2.2] at hdvd; omega
  have hb_eq : b = Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 +
      Multiset.replicate (b.count 1) 1 := by
    have hsp1 := (Multiset.filter_add_not (3 = ·) b).symm
    have h3 : b.filter (3 = ·) = Multiset.replicate (b.count 3) 3 :=
      Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 3).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have hsp2 := (Multiset.filter_add_not (2 = ·) (b.filter (fun x => ¬ 3 = x))).symm
    have h2 : (b.filter (fun x => ¬ 3 = x)).filter (2 = ·) = Multiset.replicate (b.count 2) 2 := by
      have hf : (b.filter (fun x => ¬ 3 = x)).filter (2 = ·) = b.filter (2 = ·) := by
        rw [Multiset.filter_filter]; apply Multiset.filter_congr; intro x _; omega
      rw [hf]; exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 2).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have h1 : (b.filter (fun x => ¬ 3 = x)).filter (fun x => ¬ 2 = x) = Multiset.replicate (b.count 1) 1 := by
      have hf : (b.filter (fun x => ¬ 3 = x)).filter (fun x => ¬ 2 = x) = b.filter (1 = ·) := by
        rw [Multiset.filter_filter]; apply Multiset.filter_congr; intro x hx
        have := hb.1 x hx; have := hb3 x hx; omega
      rw [hf]; exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 1).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    conv_lhs => rw [hsp1, h3, hsp2, h2, h1, ← add_assoc]
  have hc_eq : c = Multiset.replicate (c.count 3) 3 + Multiset.replicate (c.count 2) 2 := by
    have hsp := (Multiset.filter_add_not (3 = ·) c).symm
    have h3 : c.filter (3 = ·) = Multiset.replicate (c.count 3) 3 :=
      Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq c 3).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have h2 : c.filter (fun x => ¬ 3 = x) = Multiset.replicate (c.count 2) 2 := by
      have hf : c.filter (fun x => ¬ 3 = x) = c.filter (2 = ·) := by
        apply Multiset.filter_congr; intro y hy
        have := hc.1 y hy; have := hc3 y hy; have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy); omega
      rw [hf]; exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq c 2).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    conv_lhs => rw [hsp, h3, h2]
  exact ⟨hb1, hc3_pos, hc2_pos, hcs_b.1, by omega, hb_eq, hc_eq, by omega, by omega, by omega⟩

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 _hrb2 _hrc2 ha2 hone hb3 hc3 hlt hb2 hbdry _hal _hbl _hcl _hlcm
  rcases unpack_r3_a_h3 ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, hs1, ha_card, ha_eq, hd_a⟩
  have hsum_card : (a.count 1 + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  rcases unpack_b3c3_h3 hb hc hone.1 hone.2 hb3 hc3 hsum_card with
    ⟨hb1, _hc3_pos, hc2_pos, hb_card, hc_card, hb_eq, hc_eq, hd_b, hd_c, hbc3⟩
  rw [ha_eq, hb_eq, hc_eq]
  set s := a.count 1
  set b3 := b.count 3; set b2 := b.count 2; set b1 := b.count 1
  set c3 := c.count 3; set c2 := c.count 2
  by_cases hc2_1 : c2 = 1
  · rw [hc2_1] at hd_c ⊢
    by_cases hb2_1 : b2 = 1
    · rw [hb2_1] at hd_b ⊢
      exact realizable_h1_b2_1_c2_1 hp2 hpq_le hqt_le hq3 hs1 hb1 hd_a (by omega) (by omega) hbc3
    · have hb2_0 : b2 = 0 := by omega
      rw [hb2_0] at hd_b ⊢
      by_cases hb1_2 : b1 = 2
      · rw [hb1_2] at hd_b hbc3 ⊢
        exact realizable_h1_3s8 hp2 hpq_le hqt_le hq3 hs1 hd_a (by omega) (by omega) (by omega)
      · exact realizable_h1_b2_0_c2_1_ge5 hp2 hpq_le hqt_le hq3 hs1 (by omega) hd_a (by omega) (by omega) hbc3
  · have hb1_1 : b1 = 1 := by omega
    rw [hb1_1] at hd_b hbc3 ⊢
    by_cases hb2_0 : b2 = 0
    · have hc2_eq : c2 = 2 := by omega
      rw [hb2_0] at hd_b ⊢; rw [hc2_eq] at hd_c ⊢
      exact realizable_h1_3s7 hp2 hpq_le hqt_le hq3 hs1 hd_a (by omega) (by omega) (by omega)
    · have hb2_1 : b2 = 1 := by omega
      have hc2_eq : c2 = 3 := by omega
      rw [hb2_1] at hd_b ⊢; rw [hc2_eq] at hd_c ⊢
      exact realizable_h1_3s9 hp2 hpq_le hqt_le hq3 hs1 hd_a (by omega) (by omega) (by omega)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1.solution_impl
