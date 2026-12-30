import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- H1.R1.H3.R1.H3.R1.H2: Bounded-3 residual (b2 <= 1, 2 <= b1, 2 <= c2, s <= 3)
-- Credit: @pokemonlover1234
--
-- Proves H1.R1.H3.R1.H3.R1.H2 (genus-0 r(a) = 3 one-sided-leaf Zieve covers with b <= 3, c <= 3, s < min(b3, c3), b2 <= 1, 2 <= b1, 2 <= c2, s <= 3) via 3D finite checks (d <= 51), 3A analytic bounds, 3B mod-6 transfer, and 3C mod-4 transfer.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2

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

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma perm_apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u ∧ p u ≠ u := by
  have hne : p u ≠ u := fun hf => by have := (oL_eq_one_iff p u).mpr hf; omega
  have hcy : (p.cycleOf u).IsCycle := Equiv.Perm.isCycle_cycleOf p hne
  have hord : orderOf (p.cycleOf u) = 2 := by
    rw [Equiv.Perm.IsCycle.orderOf hcy, ← oL_eq_card_cycleOf hne]; exact h2
  have hpow : (p.cycleOf u) ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpp : (p ^ 2) u = u := by
    have := congrArg (fun q : Perm (Fin d) => q u) hpow
    simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
  exact ⟨by simpa [sq] using hpp, hne⟩

private lemma sameCycle_eq_or_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
    (h2 : oL p u = 2) (hsc : p.SameCycle u v) : v = u ∨ v = p u := by
  rcases perm_apply_apply_of_oL_two h2 with ⟨hpp, _⟩
  rcases hsc with ⟨k, rfl⟩
  have hpow : ∀ n : ℕ, (p ^ n) u = u ∨ (p ^ n) u = p u := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hpp])
  have hinv : p⁻¹ u = p u := by rw [inv_eq_iff_eq]; exact hpp.symm
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    have hneg : ∀ m : ℕ, (p⁻¹ ^ m) u = u ∨ (p⁻¹ ^ m) u = p u := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h, hinv])
        · exact Or.inl (by rw [h, perm_inv_apply])
    simpa [zpow_negSucc, inv_pow] using hneg (n + 1)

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

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a tracked `(f0, w0)` corner. -/
private def HasFaceAtGen (d f₀ w₀ : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x (y u) = f₀

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

/-- In any transitive triple `(x, y, z)` with `fullCycleType x = f ::ₘ replicate s 1` (`2 ≤ f`),
    every non-full `y`-cycle contains a dart `a` with `oL x (y a) = f`. -/
private lemma exists_large_face_corner_of_multiTree {d f s : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate s 1) (hf2 : 2 ≤ f)
    (u0 : Fin d) (hnot_all : ∃ j : Fin d, ¬ y.SameCycle u0 j) :
    ∃ a : Fin d, y.SameCycle u0 a ∧ oL x (y a) = f := by
  have _ := hf2
  by_contra hno
  push Not at hno
  have hfix : ∀ a : Fin d, y.SameCycle u0 a → x (y a) = y a := by
    intro a hsc
    have hmem : oL x (y a) ∈ fullCycleType x := oL_mem_fullCycleType x (y a)
    rw [hfx, Multiset.mem_cons] at hmem
    rcases hmem with hf_eq | hrep
    · exact absurd hf_eq (hno a hsc)
    · rw [Multiset.mem_replicate] at hrep
      exact (oL_eq_one_iff x (y a)).mp hrep.2
  have hza_eq : ∀ a : Fin d, y.SameCycle u0 a → z a = y⁻¹ a := by
    intro a ha
    have h1 : y (z a) = x⁻¹ a := by
      have hxyz_a := congrArg (fun p : Perm (Fin d) => p a) hxyz
      simp only [Perm.mul_apply, Perm.one_apply] at hxyz_a
      have h2 := congrArg (fun t => x⁻¹ t) hxyz_a; simpa [perm_inv_apply] using h2
    have hxa : x a = a := by
      have h := hfix (y⁻¹ a) (ha.trans ⟨-1, rfl⟩)
      rwa [perm_apply_inv] at h
    have hxa_inv : x⁻¹ a = a := by
      have := congrArg (fun t => x⁻¹ t) hxa; simpa [perm_inv_apply] using this.symm
    rw [hxa_inv] at h1
    have := congrArg (fun t => y⁻¹ t) h1; simpa [perm_inv_apply] using this
  have hzinv_eq : ∀ a : Fin d, y.SameCycle u0 a → z⁻¹ a = y a := by
    intro a ha
    have h1 := hza_eq (y a) (ha.trans ⟨1, by simp⟩)
    rw [perm_inv_apply] at h1
    have := congrArg (fun t => z⁻¹ t) h1; simpa [perm_inv_apply] using this.symm
  have hstab : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
      (∀ a, y.SameCycle u0 a → y.SameCycle u0 (g a)) ∧
      (∀ a, y.SameCycle u0 a → y.SameCycle u0 (g⁻¹ a)) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨fun a ha => ha.trans ⟨1, by simp⟩, fun a ha => ha.trans ⟨-1, rfl⟩⟩
      · exact ⟨fun a ha => by rw [hza_eq a ha]; exact ha.trans ⟨-1, rfl⟩,
               fun a ha => by rw [hzinv_eq a ha]; exact ha.trans ⟨1, by simp⟩⟩
    | one => exact ⟨fun _ ha => ha, fun _ ha => ha⟩
    | mul p q _ _ ihp ihq =>
      exact ⟨fun a ha => ihp.1 (q a) (ihq.1 a ha),
             fun a ha => by rw [mul_inv_rev]; exact ihq.2 (p⁻¹ a) (ihp.2 a ha)⟩
    | inv p _ ihp =>
      exact ⟨ihp.2, fun a ha => by rw [inv_inv]; exact ihp.1 a ha⟩
  rcases hnot_all with ⟨j, hj⟩
  rcases (transitive_iff_yz hxyz).mp htr u0 j with ⟨g, hg, rfl⟩
  exact hj ((hstab g hg).1 u0 (SameCycle.refl y u0))

/-- 1-vertex gluing of `HasFaceAtGen` onto a white vertex `x₂ ∈ b₂'` DISJOINT from `w₂` of
    `HasMultiTreeEdgeAt`, preserving the marked edge `(w₂, v₂)` untouched. -/
private lemma glue_faceAtGen_multiTreeEdgeAt_other {d₁ d₂ f₁ w₁ w₂ v₂ x₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂'' c₁ c₂' : Multiset ℕ}
    (hk₂ : (w₂ ::ₘ x₂ ::ₘ b₂'').card + (v₂ ::ₘ c₂').card - 1 = k₂) (hk2_ge2 : 2 ≤ k₂)
    (h1 : HasFaceAtGen d₁ f₁ w₁ (f₁ ::ₘ a₁_rem) (w₁ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ x₂ ::ₘ b₂'') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂)
      ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      (w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'')) (v₂ ::ₘ (c₁ + c₂')) w₂ v₂ := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂p, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rw [hk₂] at hfx₂
  have hfy2_cons : fullCycleType y₂ = oL y₂ u₂ ::ₘ x₂ ::ₘ b₂'' := by rw [hfy₂, hyu₂]
  rcases exists_other_elem_of_fullCycleType y₂ u₂ hfy2_cons with ⟨v0, hnv0, hv0_oL⟩
  rcases exists_large_face_corner_of_multiTree hxyz₂ htr₂ hfx₂ hk2_ge2 v0 ⟨u₂, fun h => hnv0 h.symm⟩ with
    ⟨v_gl, hyv_sc, hxv_k2⟩
  have hnv_gl : ¬ y₂.SameCycle u₂ v_gl := fun h => hnv0 (h.trans hyv_sc.symm)
  have hyv_oL : oL y₂ v_gl = x₂ := by rw [← oL_of_sameCycle hyv_sc, hv0_oL]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v_gl)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v_gl))
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let x' := permSum x₁ x₂p * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v_gl
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v_gl
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v_gl
  have hnot_x : ¬ (permSum x₁ x₂p).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂p (y₁ u₁) (y₂ v_gl)
  have hfy' : fullCycleType y' = w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'') := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv_oL] at h
    have h2 : fullCycleType y' + ({w₁} + {x₂}) =
        (w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'')) + ({w₁} + {x₂}) := by
      calc fullCycleType y' + ({w₁} + {x₂}) = fullCycleType y' + {w₁, x₂} := rfl
        _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ x₂ ::ₘ b₂'') + {w₁ + x₂} := h
        _ = (w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'')) + ({w₁} + {x₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = v₂ ::ₘ (c₁ + c₂') := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hfx' : fullCycleType x' = (f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂p) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv_k2] at h
    have h2 : fullCycleType x' + ({f₁} + {k₂}) =
        ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
      calc fullCycleType x' + ({f₁} + {k₂}) = fullCycleType x' + {f₁, k₂} := rfl
        _ = (f₁ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₁ + k₂} := h
        _ = ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy_e2 : oL y' e₂ = w₂ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle i₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
    have hne2 : ¬ (permSum y₁ y₂).SameCycle i₂ e₂ := fun h =>
      hnv_gl ((permSum_sameCycle_inr y₁ y₂ v_gl u₂).mp h).symm
    rw [oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inr, hyu₂]
  have hoz_e2 : oL z' e₂ = v₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inr, hzu₂]
  exact ⟨x', y', z', e₂, hxyz', htr', hfx', hfy', hfz', hoy_e2, hoz_e2⟩

/-! ### Section 2: `multiTree_lift_p2_at_w` and `multiTree_edgeAt_lift_other_p2_y3` -/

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

/-- A genus-0 map with two vertex-disjoint and face-disjoint white corners `(f1, w1)` and `(f2, w2)`. -/
private def HasTwoFaceAtGen (d f1 w1 f2 w2 : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u1 u2 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u1 = w1 ∧ oL x (y u1) = f1 ∧
    oL y u2 = w2 ∧ oL x (y u2) = f2 ∧
    ¬ y.SameCycle u1 u2 ∧ ¬ x.SameCycle (y u1) (y u2)

/-- 1-vertex gluing of `HasTwoFaceAtGen` at its first corner `(f1, w1)` onto a `HasMultiTree`,
    preserving the disjoint second corner `(f2, w2)` as `HasFaceAtGen`. -/
private lemma glue_twoFaceAtGen_multiTree {d1 d2 f1 w1 f2 w2 wA kA : ℕ}
    {a_rem b_rem bA_rem c1 cA : Multiset ℕ}
    (hkA : (wA ::ₘ bA_rem).card + cA.card - 1 = kA)
    (h1 : HasTwoFaceAtGen d1 f1 w1 f2 w2 (f1 ::ₘ f2 ::ₘ a_rem) (w1 ::ₘ w2 ::ₘ b_rem) c1)
    (h2 : HasMultiTree d2 (wA ::ₘ bA_rem) cA) :
    HasFaceAtGen (d1 + d2) f2 w2
      (f2 ::ₘ (f1 + kA) ::ₘ (a_rem + Multiset.replicate (d2 - kA) 1))
      (w2 ::ₘ (w1 + wA) ::ₘ (b_rem + bA_rem))
      (c1 + cA) := by
  rcases h1 with ⟨x1, y1, z1, u1, u1b, hxyz1, htr1, hfx1, hfy1, hfz1, hyu1, hxu1, hyu1b, hxu1b, hny1, hnx1⟩
  rcases h2 with ⟨x2, y2, z2, g2, hxyz2, htr2, hgoL2, hfx2, hfy2, hfz2, hyf2, _⟩
  rw [hkA] at hgoL2 hfx2
  have hwA_mem : wA ∈ fullCycleType y2 := by rw [hfy2]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hwA_mem with ⟨v20, hv20⟩
  rcases hyf2 v20 with ⟨u2, hyv2_sc, hxv2_sc⟩
  have hyu2 : oL y2 u2 = wA := by rw [← oL_of_sameCycle hyv2_sc, hv20]
  have hxu2 : oL x2 (y2 u2) = kA := by rw [← oL_of_sameCycle hxv2_sc, hgoL2]
  let i1 : Fin (d1 + d2) := finSumFinEquiv (Sum.inl u1)
  let i2 : Fin (d1 + d2) := finSumFinEquiv (Sum.inr u2)
  let j1 : Fin (d1 + d2) := finSumFinEquiv (Sum.inl (y1 u1))
  let j2 : Fin (d1 + d2) := finSumFinEquiv (Sum.inr (y2 u2))
  let ib : Fin (d1 + d2) := finSumFinEquiv (Sum.inl u1b)
  let jb : Fin (d1 + d2) := finSumFinEquiv (Sum.inl (y1 u1b))
  let x' := permSum x1 x2 * swap j1 j2
  let y' := permSum y1 y2 * swap i1 i2
  let z' := permSum z1 z2
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz1 hxyz2 u1 u2
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz1 hxyz2 htr1 htr2 u1 u2
  have hnot_y : ¬ (permSum y1 y2).SameCycle i1 i2 := permSum_not_sameCycle_lr y1 y2 u1 u2
  have hnot_x : ¬ (permSum x1 x2).SameCycle j1 j2 := permSum_not_sameCycle_lr x1 x2 (y1 u1) (y2 u2)
  have hfy' : fullCycleType y' = w2 ::ₘ (w1 + wA) ::ₘ (b_rem + bA_rem) := by
    have h := fullCycleType_mul_swap (permSum y1 y2) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy1, hfy2, hyu1, hyu2] at h
    have hc : fullCycleType y' + ({w1} + {wA}) = (w2 ::ₘ (w1 + wA) ::ₘ (b_rem + bA_rem)) + ({w1} + {wA}) := by
      calc fullCycleType y' + ({w1} + {wA}) = fullCycleType y' + {w1, wA} := rfl
        _ = (w1 ::ₘ w2 ::ₘ b_rem) + (wA ::ₘ bA_rem) + {w1 + wA} := h
        _ = (w2 ::ₘ (w1 + wA) ::ₘ (b_rem + bA_rem)) + ({w1} + {wA}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz' : fullCycleType z' = c1 + cA := by
    rw [show z' = permSum z1 z2 from rfl, permSum_fullCycleType, hfz1, hfz2]
  have hfx' : fullCycleType x' = f2 ::ₘ (f1 + kA) ::ₘ (a_rem + Multiset.replicate (d2 - kA) 1) := by
    have h := fullCycleType_mul_swap (permSum x1 x2) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx1, hfx2, hxu1, hxu2] at h
    have hc : fullCycleType x' + ({f1} + {kA}) =
        (f2 ::ₘ (f1 + kA) ::ₘ (a_rem + Multiset.replicate (d2 - kA) 1)) + ({f1} + {kA}) := by
      calc fullCycleType x' + ({f1} + {kA}) = fullCycleType x' + {f1, kA} := rfl
        _ = (f1 ::ₘ f2 ::ₘ a_rem) + (kA ::ₘ Multiset.replicate (d2 - kA) 1) + {f1 + kA} := h
        _ = (f2 ::ₘ (f1 + kA) ::ₘ (a_rem + Multiset.replicate (d2 - kA) 1)) + ({f1} + {kA}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hny_ib1 : ¬ (permSum y1 y2).SameCycle i1 ib := fun h => hny1 ((permSum_sameCycle_inl y1 y2 u1 u1b).mp h)
  have hny_ib2 : ¬ (permSum y1 y2).SameCycle i2 ib := fun h => permSum_not_sameCycle_lr y1 y2 u1b u2 h.symm
  have hnx_jb1 : ¬ (permSum x1 x2).SameCycle j1 jb := fun h => hnx1 ((permSum_sameCycle_inl x1 x2 (y1 u1) (y1 u1b)).mp h)
  have hnx_jb2 : ¬ (permSum x1 x2).SameCycle j2 jb := fun h => permSum_not_sameCycle_lr x1 x2 (y1 u1b) (y2 u2) h.symm
  have hib_ne1 : ib ≠ i1 := fun h => hny_ib1 (h ▸ SameCycle.refl _ _)
  have hib_ne2 : ib ≠ i2 := fun h => hny_ib2 (h ▸ SameCycle.refl _ _)
  have hy'_ib : y' ib = jb := by
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hib_ne1 hib_ne2, ib, jb, permSum_inl]
  have hoy'_ib : oL y' ib = w2 := by
    rw [oL_mul_swap_other (permSum y1 y2) hny_ib1 hny_ib2, permSum_oL_inl, hyu1b]
  have hox'_ib : oL x' (y' ib) = f2 := by
    rw [hy'_ib, oL_mul_swap_other (permSum x1 x2) hnx_jb1 hnx_jb2, permSum_oL_inl, hxu1b]
  exact ⟨x', y', z', ib, hxyz', htr', hfx', hfy', hfz', hoy'_ib, hox'_ib⟩

/-- Concrete `C4` base map (`d = 4, a = (2, 2), b = (2, 2), c = (2, 2)`) with two disjoint `(2, 2)` corners. -/
private lemma base_C4_twoFace :
    HasTwoFaceAtGen 4 2 2 2 2 (2 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({2} : Multiset ℕ)) := by
  let x : Perm (Fin 4) := formPermProd [[0, 1], [2, 3]]
  let y : Perm (Fin 4) := formPermProd [[0, 2], [1, 3]]
  let z : Perm (Fin 4) := formPermProd [[0, 3], [1, 2]]
  let fx : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  let fy : Fin 4 → Fin 4 | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  let fz : Fin 4 → Fin 4 | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  let paths : Fin 4 → List Bool | 0 => [] | 1 => [false, true] | 2 => [false] | 3 => [true]
  have hfxv : ∀ v : Fin 4, x v = fx v := fun v => by fin_cases v <;> decide
  have hfyv : ∀ v : Fin 4, y v = fy v := fun v => by fin_cases v <;> decide
  have hfzv : ∀ v : Fin 4, z v = fz v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 4) x y z fy fz fx paths hfyv hfzv hfxv (by decide) (by decide)
  have hfx : fullCycleType x = 2 ::ₘ ({2} : Multiset ℕ) :=
    fullCycleType_of_formPermProd x [[0, 1], [2, 3]] rfl (by decide) (by decide) (by decide)
  have hfy : fullCycleType y = 2 ::ₘ ({2} : Multiset ℕ) :=
    fullCycleType_of_formPermProd y [[0, 2], [1, 3]] rfl (by decide) (by decide) (by decide)
  have hfz : fullCycleType z = 2 ::ₘ ({2} : Multiset ℕ) :=
    fullCycleType_of_formPermProd z [[0, 3], [1, 2]] rfl (by decide) (by decide) (by decide)
  have ho2 : ∀ p : Perm (Fin 4), fullCycleType p = 2 ::ₘ ({2} : Multiset ℕ) → ∀ v, oL p v = 2 := by
    intro p hp v; have hm := oL_mem_fullCycleType p v; rw [hp] at hm
    rcases Multiset.mem_cons.mp hm with h | h; exact h; exact Multiset.mem_singleton.mp h
  have hny : ¬ y.SameCycle 0 3 := fun h => by
    rcases sameCycle_eq_or_apply_of_oL_two (ho2 y hfy 0) h with h0 | h0
    · exact absurd h0 (by decide)
    · rw [hfyv] at h0; exact absurd h0 (by decide)
  have hnx : ¬ x.SameCycle (y 0) (y 3) := fun h => by
    rw [hfyv, hfyv] at h
    rcases sameCycle_eq_or_apply_of_oL_two (ho2 x hfx 2) h with h0 | h0
    · exact absurd h0 (by decide)
    · rw [hfxv] at h0; exact absurd h0 (by decide)
  exact ⟨x, y, z, 0, 3, hxyz, htr, hfx, hfy, hfz,
    ho2 y hfy 0, ho2 x hfx (y 0), ho2 y hfy 3, ho2 x hfx (y 3), hny, hnx⟩

/-- `C4_32` base map (`d = 5, a = (3, 2), b = (2, 2, 1), c = (3, 2)`) via `lift_opB` on `C4`,
    yielding both corner orderings `(3, 2) & (2, 2)` and `(2, 2) & (3, 2)`. -/
private lemma base_C4_32_twoFace :
    HasTwoFaceAtGen 5 3 2 2 2 (3 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) (3 ::ₘ ({2} : Multiset ℕ)) ∧
    HasTwoFaceAtGen 5 2 2 3 2 (2 ::ₘ ({3} : Multiset ℕ)) (2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) (3 ::ₘ ({2} : Multiset ℕ)) := by
  rcases base_C4_twoFace with ⟨x, y, z, u1, u2, hxyz, htr, hfx, hfy, hfz, hyu1, hxu1, hyu2, hxu2, hny, hnx⟩
  have hzu1 : oL z u1 = 2 := by
    have hm := oL_mem_fullCycleType z u1; rw [hfz] at hm
    rcases Multiset.mem_cons.mp hm with h | h; exact h; exact Multiset.mem_singleton.mp h
  obtain ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, _, _, hy_keep⟩ := lift_opB hxyz htr u1
  let t := swap u1.succ (0 : Fin 5)
  let ty := swap (y u1).succ (0 : Fin 5)
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := t * ext0 z
  have hfx_eq : fullCycleType x' = 3 ::ₘ ({2} : Multiset ℕ) := by
    rw [hfx, hxu1] at hfx'
    have hc : fullCycleType x' + {2} = (3 ::ₘ ({2} : Multiset ℕ)) + {2} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy_eq : fullCycleType y' = 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) := by
    rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz_eq : fullCycleType z' = 3 ::ₘ ({2} : Multiset ℕ) := by
    rw [hfz, hzu1] at hfz'
    have hc : fullCycleType z' + {2} = (3 ::ₘ ({2} : Multiset ℕ)) + {2} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hnx0 : ¬ (ext0 x).SameCycle (y u1).succ 0 := ext0_not_sameCycle_zero x (y u1)
  have hnx_u2_1 : ¬ (ext0 x).SameCycle (y u1).succ (y u2).succ := fun h =>
    hnx ((ext0_sameCycle_succ x (y u1) (y u2)).mp h)
  have hnx_u2_0 : ¬ (ext0 x).SameCycle 0 (y u2).succ := fun h =>
    ext0_not_sameCycle_zero x (y u2) h.symm
  have hy'_u1 : oL y' u1.succ = 2 := by rw [(hy_keep u1).1, hyu1]
  have hy'_u2 : oL y' u2.succ = 2 := by rw [(hy_keep u2).1, hyu2]
  have hny' : ¬ y'.SameCycle u1.succ u2.succ := fun h => hny ((hy_keep u1).2 u2 |>.mp h)
  have hox'_u1 : oL x' (y' u1.succ) = 3 := by
    rw [show y' u1.succ = (y u1).succ from ext0_succ y u1,
      oL_mul_swap_left (ext0 x) hnx0, ext0_oL_succ, ext0_oL_zero, hxu1]
  have hox'_u2 : oL x' (y' u2.succ) = 2 := by
    rw [show y' u2.succ = (y u2).succ from ext0_succ y u2,
      oL_mul_swap_other (ext0 x) hnx_u2_1 hnx_u2_0, ext0_oL_succ, hxu2]
  have hnx' : ¬ x'.SameCycle (y' u1.succ) (y' u2.succ) := by
    rw [show y' u1.succ = (y u1).succ from ext0_succ y u1, show y' u2.succ = (y u2).succ from ext0_succ y u2]
    intro hc
    rcases (sameCycle_mul_swap (ext0 x) hnx0 (y u2).succ).mp hc with ha | hb
    · exact hnx_u2_1 ha
    · exact hnx_u2_0 hb
  have hfx_sw : fullCycleType x' = 2 ::ₘ ({3} : Multiset ℕ) := by
    rw [hfx_eq]; simp only [← Multiset.singleton_add]; abel
  exact ⟨⟨x', y', z', u1.succ, u2.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
      hy'_u1, hox'_u1, hy'_u2, hox'_u2, hny', hnx'⟩,
    ⟨x', y', z', u2.succ, u1.succ, hxyz', htr', hfx_sw, hfy_eq, hfz_eq,
      hy'_u2, hox'_u2, hy'_u1, hox'_u1, fun h => hny' h.symm, fun h => hnx' h.symm⟩⟩

/-- Generic `C4`-bridge gluer (`C4` or `C4_32`): glues `T_A` (`1 ∈ b`) onto corner 1 of
    `HasTwoFaceAtGen`, `T_B` (`1 ∈ b` disjoint from marked `(wB, vB)`) onto corner 2 via
    `glue_faceAtGen_multiTreeEdgeAt_other`, and `T_C` (`(3 - wB, 3 - vB)`) onto `(wB, vB)`. -/
private lemma c4_bridge_glue_core {d0 offA offB dA dB dC wB vB wC vC kA kB kC : ℕ}
    {b0_rem c0 bA' cA bB'' cB' bC' cC' : Multiset ℕ}
    (hwBC : wB + wC = 3) (hvBC : vB + vC = 3)
    (hkA : (1 ::ₘ bA').card + cA.card - 1 = kA)
    (hkB : (wB ::ₘ 1 ::ₘ bB'').card + (vB ::ₘ cB').card - 1 = kB) (hkB2 : 2 ≤ kB)
    (hkC : (wC ::ₘ bC').card + (vC ::ₘ cC').card - 1 = kC)
    (h0 : HasTwoFaceAtGen d0 offA 2 offB 2 (offA ::ₘ ({offB} : Multiset ℕ)) (2 ::ₘ 2 ::ₘ b0_rem) c0)
    (hA : HasMultiTree dA (1 ::ₘ bA') cA)
    (hB : HasMultiTreeEdgeAt dB (wB ::ₘ 1 ::ₘ bB'') (vB ::ₘ cB') wB vB)
    (hC : HasMultiTreeEdgeAt dC (wC ::ₘ bC') (vC ::ₘ cC') wC vC) :
    ∃ x y z : Perm (Fin (d0 + dA + dB + dC)),
      fullCycleType x =
        (offA + kA) ::ₘ (offB + kB) ::ₘ kC ::ₘ
        Multiset.replicate ((dA - kA) + (dB - kB) + (dC - kC)) 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ (b0_rem + bA' + bB'' + bC') ∧
      fullCycleType z = 3 ::ₘ (c0 + cA + cB' + cC') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h0A := glue_twoFaceAtGen_multiTree (a_rem := 0) (b_rem := b0_rem) hkA h0 hA
  have h0AB := glue_faceAtGen_multiTreeEdgeAt_other (x₂ := 1) hkB hkB2 h0A hB
  rcases glue_2edge_gen h0AB hC with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hkC_eq : bC'.card + cC'.card + 1 = kC := by simp at hkC; omega
    rw [hkC_eq, Multiset.replicate_add, Multiset.replicate_add]
    simp only [zero_add, ← Multiset.singleton_add]; abel
  · rw [hfy, hwBC]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hvBC]

/-- `C4_bridge_B`: consumes `b3 -= 3, c3 -= 1, c2 -= 2` (`offA = offB = 2`). -/
private lemma c4_bridge_B_glue {dA dB dC wB vB wC vC kA kB kC : ℕ}
    {bA' cA bB'' cB' bC' cC' : Multiset ℕ}
    (hwBC : wB + wC = 3) (hvBC : vB + vC = 3)
    (hkA : (1 ::ₘ bA').card + cA.card - 1 = kA)
    (hkB : (wB ::ₘ 1 ::ₘ bB'').card + (vB ::ₘ cB').card - 1 = kB) (hkB2 : 2 ≤ kB)
    (hkC : (wC ::ₘ bC').card + (vC ::ₘ cC').card - 1 = kC)
    (hA : HasMultiTree dA (1 ::ₘ bA') cA)
    (hB : HasMultiTreeEdgeAt dB (wB ::ₘ 1 ::ₘ bB'') (vB ::ₘ cB') wB vB)
    (hC : HasMultiTreeEdgeAt dC (wC ::ₘ bC') (vC ::ₘ cC') wC vC) :
    ∃ x y z : Perm (Fin (4 + dA + dB + dC)),
      fullCycleType x =
        (2 + kA) ::ₘ (2 + kB) ::ₘ kC ::ₘ
        Multiset.replicate ((dA - kA) + (dB - kB) + (dC - kC)) 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ (bA' + bB'' + bC') ∧
      fullCycleType z = 3 ::ₘ 2 ::ₘ 2 ::ₘ (cA + cB' + cC') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h := c4_bridge_glue_core (b0_rem := 0) (c0 := 2 ::ₘ ({2} : Multiset ℕ))
    hwBC hvBC hkA hkB hkB2 hkC base_C4_twoFace hA hB hC
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]; simp only [zero_add]
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-- `C4_32_bridge`: consumes `b3 -= 3, b1 -= 1, c3 -= 2, c2 -= 1` with offsets `(3, 2)` or `(2, 3)`. -/
private lemma c4_32_bridge_glue {offA offB dA dB dC wB vB wC vC kA kB kC : ℕ}
    {bA' cA bB'' cB' bC' cC' : Multiset ℕ}
    (hoff : (offA = 3 ∧ offB = 2) ∨ (offA = 2 ∧ offB = 3))
    (hwBC : wB + wC = 3) (hvBC : vB + vC = 3)
    (hkA : (1 ::ₘ bA').card + cA.card - 1 = kA)
    (hkB : (wB ::ₘ 1 ::ₘ bB'').card + (vB ::ₘ cB').card - 1 = kB) (hkB2 : 2 ≤ kB)
    (hkC : (wC ::ₘ bC').card + (vC ::ₘ cC').card - 1 = kC)
    (hA : HasMultiTree dA (1 ::ₘ bA') cA)
    (hB : HasMultiTreeEdgeAt dB (wB ::ₘ 1 ::ₘ bB'') (vB ::ₘ cB') wB vB)
    (hC : HasMultiTreeEdgeAt dC (wC ::ₘ bC') (vC ::ₘ cC') wC vC) :
    ∃ x y z : Perm (Fin (5 + dA + dB + dC)),
      fullCycleType x =
        (offA + kA) ::ₘ (offB + kB) ::ₘ kC ::ₘ
        Multiset.replicate ((dA - kA) + (dB - kB) + (dC - kC)) 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ (bA' + bB'' + bC') ∧
      fullCycleType z = 3 ::ₘ 3 ::ₘ 2 ::ₘ (cA + cB' + cC') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h0 : HasTwoFaceAtGen 5 offA 2 offB 2 (offA ::ₘ ({offB} : Multiset ℕ))
      (2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) (3 ::ₘ ({2} : Multiset ℕ)) := by
    rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base_C4_32_twoFace.1
    · exact base_C4_32_twoFace.2
  rcases c4_bridge_glue_core (b0_rem := ({1} : Multiset ℕ)) (c0 := 3 ::ₘ ({2} : Multiset ℕ))
      hwBC hvBC hkA hkB hkB2 hkC h0 hA hB hC with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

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

/-- Pure arithmetic C-and-dB decomposition helper for `C4_B` and `C4_32` bridges (`delA = -1`). -/
private lemma c4B_bin_C_and_dB {fA fB fC s B3 B2 B1 C3 C2 : ℕ}
    {delB delC : ℤ} {sA sB sC xA xB xC : ℕ}
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (hfA : 2 ≤ fA) (hfB : 2 ≤ fB) (hfC : 2 ≤ fC)
    (hs_sum : sA + sB + sC = s) (hx_sum : xA + xB + xC = B3 + B2 + B1)
    (hN_sum : fA + (fB - 2) + (fC - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hxA_bounds :
      xA ≤ fA - 1 ∧
      ((fA : ℤ) - sA) ≤ 2 * (xA : ℤ) ∧
      3 * (xA : ℤ) ≤ 2 * (fA : ℤ) - sA ∧
      (fA : ℤ) + sA - 1 ≤ 3 * (xA : ℤ) ∧
      (xA : ℤ) ≤ (fA : ℤ) + sA - 1 ∧
      (fA : ℤ) + sA - 1 - (B3 : ℤ) ≤ 2 * (xA : ℤ) ∧
      2 * (xA : ℤ) ≤ (fA : ℤ) + sA - 1 + (B1 : ℤ))
    (hxB_bounds :
      xB ≤ (fB - 2) - (if delB = -2 then 1 else 0) ∧
      ((fB - 2 : ℤ) + delB / 2 - sB) ≤ 2 * (xB : ℤ) ∧
      3 * (xB : ℤ) ≤ 2 * (fB - 2 : ℤ) + delB / 2 - sB ∧
      (fB - 2 : ℤ) + sB + delB / 2 ≤ 3 * (xB : ℤ) ∧
      (xB : ℤ) ≤ (fB - 2 : ℤ) + sB + delB / 2 ∧
      (fB - 2 : ℤ) + sB + delB / 2 - (B3 : ℤ) ≤ 2 * (xB : ℤ) ∧
      2 * (xB : ℤ) ≤ (fB - 2 : ℤ) + sB + delB / 2 + (B1 : ℤ))
    (hxC_bounds :
      (if delC = 1 then 1 else 0) ≤ xC ∧ xC ≤ (if delC = 1 then fC - 1 else fC - 2) ∧
      ((fC - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC) ≤ 2 * (xC : ℤ) ∧
      3 * (xC : ℤ) ≤ 2 * (fC - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC ∧
      (fC - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ≤ 3 * (xC : ℤ) ∧
      (xC : ℤ) ≤ (fC - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ∧
      (fC - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (xC : ℤ) ∧
      2 * (xC : ℤ) ≤ (fC - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dBA : ℤ := (sA : ℤ) + ((fA : ℤ) - xA) - xA - 1
      let dBB : ℤ := (sB : ℤ) + ((fB - 2 : ℤ) - xB) - xB + delB / 2
      let dBC : ℤ := (sC : ℤ) + ((fC - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC) ≤
        ((xA : ℤ) - |dBA|) / 2 + ((xB : ℤ) - |dBB|) / 2 + ((xC : ℤ) - |dBC|) / 2) :
    ∃ (wB vB wC vC yA yB yC C3_A C2_A C3_B C2_B C3_C C2_C : ℕ) (dBA dBB dBC : ℤ),
      ((wB = 1 ∧ vB = 2) ∨ (wB = 2 ∧ vB = 1)) ∧
      ((wC = 1 ∧ vC = 2) ∨ (wC = 2 ∧ vC = 1)) ∧
      wB + wC = 3 ∧ vB + vC = 3 ∧
      xA + yA = fA ∧ xB + yB = fB - 2 ∧ xC + yC = fC - 1 ∧
      C3_A + C2_A = yA ∧ C3_B + C2_B = yB ∧ C3_C + C2_C = yC ∧
      3 * C3_A + 2 * C2_A = fA + sA ∧
      vB + 3 * C3_B + 2 * C2_B = fB + sB ∧
      vC + 3 * C3_C + 2 * C2_C = fC + sC ∧
      C3_A + C3_B + C3_C = C3 ∧ C2_A + C2_B + C2_C = C2 ∧
      1 + 2 * (xA : ℤ) + dBA = fA + sA ∧
      (wB + 1 : ℤ) + 2 * xB + dBB = fB + sB ∧
      (wC : ℤ) + 2 * xC + dBC = fC + sC ∧
      dBA + dBB + dBC = (B3 : ℤ) - (B1 : ℤ) ∧
      max 0 dBA + max 0 dBB + max 0 dBC ≤ (B3 : ℤ) ∧
      |dBA| ≤ (xA : ℤ) ∧ |dBB| ≤ (xB : ℤ) ∧ |dBC| ≤ (xC : ℤ) ∧
      (B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC) ≤
        ((xA : ℤ) - |dBA|) / 2 + ((xB : ℤ) - |dBB|) / 2 + ((xC : ℤ) - |dBC|) / 2 := by
  obtain ⟨wB, vB, wC, vC, hwvB, hwvC, hwBC, hvBC, hwBz, hvBz, hwCz, hvCz⟩ :
      ∃ wB vB wC vC : ℕ,
        ((wB = 1 ∧ vB = 2) ∨ (wB = 2 ∧ vB = 1)) ∧
        ((wC = 1 ∧ vC = 2) ∨ (wC = 2 ∧ vC = 1)) ∧
        wB + wC = 3 ∧ vB + vC = 3 ∧
        (wB : ℤ) = 1 - delB / 2 ∧ (vB : ℤ) = 2 + delB / 2 ∧
        (wC : ℤ) = (if delC = 1 then 1 else 2) ∧ (vC : ℤ) = (if delC = 1 then 2 else 1) := by
    have _ := hfA
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, 2, 2, 1, by simp⟩
    · exact ⟨2, 1, 1, 2, by simp⟩
  obtain ⟨yA, hyA⟩ : ∃ yA : ℕ, xA + yA = fA := ⟨fA - xA, by clear * - hfA hxA_bounds; omega⟩
  obtain ⟨yB, hyB⟩ : ∃ yB : ℕ, xB + yB = fB - 2 := ⟨fB - 2 - xB, by clear * - hfB hxB_bounds; omega⟩
  obtain ⟨yC, hyC⟩ : ∃ yC : ℕ, xC + yC = fC - 1 := ⟨fC - 1 - xC, by clear * - hfC hxC_bounds; omega⟩
  rcases bin_C_counts (y := yA) (c3z := (sA : ℤ) + xA - yA)
    (by clear * - hfA hyA hxA_bounds; omega) (by clear * - hfA hyA hxA_bounds; omega) with ⟨C3_A, C2_A, hC3_A, hCA_sum⟩
  rcases bin_C_counts (y := yB) (c3z := (sB : ℤ) + xB - yB - delB / 2)
    (by clear * - hfB hyB hxB_bounds; omega) (by clear * - hfB hyB hxB_bounds; omega) with ⟨C3_B, C2_B, hC3_B, hCB_sum⟩
  rcases bin_C_counts (y := yC) (c3z := (sC : ℤ) + xC - yC - (vC - 1 : ℤ))
    (by clear * - hfC hyC hvCz hxC_bounds; omega) (by clear * - hfC hyC hvCz hxC_bounds; omega) with ⟨C3_C, C2_C, hC3_C, hCC_sum⟩
  obtain ⟨dBA, hdBA⟩ : ∃ dBA : ℤ, dBA = (sA : ℤ) + yA - xA - 1 := ⟨_, rfl⟩
  obtain ⟨dBB, hdBB⟩ : ∃ dBB : ℤ, dBB = (sB : ℤ) + yB - xB + delB / 2 := ⟨_, rfl⟩
  obtain ⟨dBC, hdBC⟩ : ∃ dBC : ℤ, dBC = (sC : ℤ) + yC - xC - (wC - 1 : ℤ) := ⟨_, rfl⟩
  have hcw : 1 + ((wC : ℤ) - 1) - delB / 2 = 2 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hwCz <;> omega
  have hcv : ((vC : ℤ) - 1) + delB / 2 = 0 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hvCz <;> omega
  have hC3_tot : C3_A + C3_B + C3_C = C3 := by
    clear * - hfA hfB hfC hyA hyB hyC hs_sum hx_sum hN_sum h2s h2diff hC3_A hC3_B hC3_C hcv; omega
  have hC2_tot : C2_A + C2_B + C2_C = C2 := by
    clear * - hfA hfB hfC hyA hyB hyC hCA_sum hCB_sum hCC_sum hx_sum hN_sum hC3_tot; omega
  have hdB_sum : dBA + dBB + dBC = (B3 : ℤ) - (B1 : ℤ) := by
    clear * - hfA hfB hfC hyA hyB hyC hs_sum hx_sum hN_sum h2s h2diff hdBA hdBB hdBC hcw; omega
  have hbox := sum_pos_le_of_box3 hdB_sum
    (by clear * - hfA hyA hdBA hxA_bounds; omega)
    (by clear * - hfB hyB hdBB hxB_bounds; omega)
    (by clear * - hfC hyC hwCz hdBC hxC_bounds; omega)
  have hdBA_eq : (sA : ℤ) + ((fA : ℤ) - xA) - xA - 1 = dBA := by clear * - hfA hyA hdBA; omega
  have hdBB_eq : (sB : ℤ) + ((fB - 2 : ℤ) - xB) - xB + delB / 2 = dBB := by clear * - hfB hyB hdBB; omega
  have hdBC_eq : (sC : ℤ) + ((fC - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1) = dBC := by
    clear * - hfC hyC hwCz hdBC; omega
  dsimp only at hcap; rw [hdBA_eq, hdBB_eq, hdBC_eq] at hcap
  exact ⟨wB, vB, wC, vC, yA, yB, yC, C3_A, C2_A, C3_B, C2_B, C3_C, C2_C, dBA, dBB, dBC,
    hwvB, hwvC, hwBC, hvBC, hyA, hyB, hyC, hCA_sum, hCB_sum, hCC_sum,
    by clear * - hfA hyA hC3_A hCA_sum; omega,
    by clear * - hfB hyB hvBz hC3_B hCB_sum; omega,
    by clear * - hfC hyC hC3_C hCC_sum; omega,
    hC3_tot, hC2_tot,
    by clear * - hfA hyA hdBA; omega,
    by clear * - hfB hyB hwBz hdBB; omega,
    by clear * - hfC hyC hdBC; omega,
    hdB_sum, hbox.1,
    by rw [abs_le]; clear * - hfA hyA hdBA hxA_bounds; omega,
    by rw [abs_le]; clear * - hfB hyB hdBB hxB_bounds; omega,
    by rw [abs_le]; clear * - hfC hyC hwCz hdBC hxC_bounds; omega,
    hcap⟩

/-- Helper: build `T_A`, `T_B`, `T_C` for `C4_B` or `C4_32` given counts. -/
private lemma c4B_build_trees {fA fB fC sA sB sC wB vB wC vC B3_A B2_A B1_A B3_B B2_B B1_B B3_C B2_C B1_C
    C3_A C2_A C3_B C2_B C3_C C2_C : ℕ}
    (hwvB : (wB = 1 ∧ vB = 2) ∨ (wB = 2 ∧ vB = 1))
    (hwvC : (wC = 1 ∧ vC = 2) ∨ (wC = 2 ∧ vC = 1))
    (hfA : 2 ≤ fA) (hfB : 2 ≤ fB) (hfC : 2 ≤ fC)
    (hA_card : B3_A + B2_A + B1_A + C3_A + C2_A = fA)
    (hB_card : B3_B + B2_B + B1_B + C3_B + C2_B + 2 = fB)
    (hC_card : B3_C + B2_C + B1_C + C3_C + C2_C + 1 = fC)
    (hbA_d : 1 + 3 * B3_A + 2 * B2_A + B1_A = fA + sA)
    (hcA_d : 3 * C3_A + 2 * C2_A = fA + sA)
    (hbB_d : wB + 1 + 3 * B3_B + 2 * B2_B + B1_B = fB + sB)
    (hcB_d : vB + 3 * C3_B + 2 * C2_B = fB + sB)
    (hbC_d : wC + 3 * B3_C + 2 * B2_C + B1_C = fC + sC)
    (hcC_d : vC + 3 * C3_C + 2 * C2_C = fC + sC) :
    HasMultiTree (fA + sA)
      (1 ::ₘ (Multiset.replicate B3_A 3 + Multiset.replicate B2_A 2 + Multiset.replicate B1_A 1))
      (Multiset.replicate C3_A 3 + Multiset.replicate C2_A 2) ∧
    HasMultiTreeEdgeAt (fB + sB)
      (wB ::ₘ 1 ::ₘ (Multiset.replicate B3_B 3 + Multiset.replicate B2_B 2 + Multiset.replicate B1_B 1))
      (vB ::ₘ (Multiset.replicate C3_B 3 + Multiset.replicate C2_B 2)) wB vB ∧
    HasMultiTreeEdgeAt (fC + sC)
      (wC ::ₘ (Multiset.replicate B3_C 3 + Multiset.replicate B2_C 2 + Multiset.replicate B1_C 1))
      (vC ::ₘ (Multiset.replicate C3_C 3 + Multiset.replicate C2_C 2)) wC vC := by
  have _ := hfB
  have hA : HasMultiTree (fA + sA)
      (1 ::ₘ (Multiset.replicate B3_A 3 + Multiset.replicate B2_A 2 + Multiset.replicate B1_A 1))
      (Multiset.replicate C3_A 3 + Multiset.replicate C2_A 2) := by
    let bA := 1 ::ₘ (Multiset.replicate B3_A 3 + Multiset.replicate B2_A 2 + Multiset.replicate B1_A 1)
    let cA := Multiset.replicate C3_A 3 + Multiset.replicate C2_A 2
    have hcA_ne : cA ≠ 0 := by
      intro h0; have hs := congrArg Multiset.sum h0
      simp only [cA, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_zero] at hs
      clear * - hfA hcA_d hs; omega
    refine universal_multiTree (bA.card + cA.card) rfl Multiset.cons_ne_zero hcA_ne ?_ ?_ ?_ ?_ ?_
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
      · decide
      · simp only [Multiset.mem_add, Multiset.mem_replicate] at h
        rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
    · intro y hy; simp only [Multiset.mem_add, Multiset.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    · simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      clear * - hbA_d; omega
    · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hcA_d; omega
    · rw [multiset_gcd_eq_one_of_mem_one (by simp), one_mul]
      simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
      clear * - hA_card; omega
  have hB : HasMultiTreeEdgeAt (fB + sB)
      (wB ::ₘ 1 ::ₘ (Multiset.replicate B3_B 3 + Multiset.replicate B2_B 2 + Multiset.replicate B1_B 1))
      (vB ::ₘ (Multiset.replicate C3_B 3 + Multiset.replicate C2_B 2)) wB vB := by
    have h1 : 1 ::ₘ (Multiset.replicate B3_B 3 + Multiset.replicate B2_B 2 + Multiset.replicate B1_B 1) =
        Multiset.replicate B3_B 3 + Multiset.replicate B2_B 2 + Multiset.replicate (B1_B + 1) 1 := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [h1]
    exact multiTreeEdgeAt_321_uncond hwvB (by clear * - hB_card; omega) (by clear * - hbB_d; omega) hcB_d
      (by clear * - hB_card; omega)
  have hC : HasMultiTreeEdgeAt (fC + sC)
      (wC ::ₘ (Multiset.replicate B3_C 3 + Multiset.replicate B2_C 2 + Multiset.replicate B1_C 1))
      (vC ::ₘ (Multiset.replicate C3_C 3 + Multiset.replicate C2_C 2)) wC vC :=
    multiTreeEdgeAt_321_uncond hwvC (by clear * - hfC hC_card; omega) hbC_d hcC_d (by clear * - hC_card; omega)
  exact ⟨hA, hB, hC⟩

/-- Exact 3-bin witness driver for `C4_B` (consumes `b3 -= 3, c3 -= 1, c2 -= 2`, offsets `(2, 2)`). -/
private lemma c4B_of_3bin_witness {d fa fb fc s B3 B2 B1 C3 C2 : ℕ}
    {delB delC : ℤ} {sA sB sC xA xB xC : ℕ}
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hfc : 2 ≤ fc)
    (hd_eq : fa + fb + fc + s = d)
    (hs_sum : sA + sB + sC = s)
    (hx_sum : xA + xB + xC = B3 + B2 + B1)
    (hN_sum : (fa - 2) + (fb - 4) + (fc - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hxA_bounds :
      xA ≤ (fa - 2) - 1 ∧
      ((fa - 2 : ℤ) - sA) ≤ 2 * (xA : ℤ) ∧
      3 * (xA : ℤ) ≤ 2 * (fa - 2 : ℤ) - sA ∧
      (fa - 2 : ℤ) + sA - 1 ≤ 3 * (xA : ℤ) ∧
      (xA : ℤ) ≤ (fa - 2 : ℤ) + sA - 1 ∧
      (fa - 2 : ℤ) + sA - 1 - (B3 : ℤ) ≤ 2 * (xA : ℤ) ∧
      2 * (xA : ℤ) ≤ (fa - 2 : ℤ) + sA - 1 + (B1 : ℤ))
    (hxB_bounds :
      xB ≤ (fb - 4) - (if delB = -2 then 1 else 0) ∧
      ((fb - 4 : ℤ) + delB / 2 - sB) ≤ 2 * (xB : ℤ) ∧
      3 * (xB : ℤ) ≤ 2 * (fb - 4 : ℤ) + delB / 2 - sB ∧
      (fb - 4 : ℤ) + sB + delB / 2 ≤ 3 * (xB : ℤ) ∧
      (xB : ℤ) ≤ (fb - 4 : ℤ) + sB + delB / 2 ∧
      (fb - 4 : ℤ) + sB + delB / 2 - (B3 : ℤ) ≤ 2 * (xB : ℤ) ∧
      2 * (xB : ℤ) ≤ (fb - 4 : ℤ) + sB + delB / 2 + (B1 : ℤ))
    (hxC_bounds :
      (if delC = 1 then 1 else 0) ≤ xC ∧ xC ≤ (if delC = 1 then fc - 1 else fc - 2) ∧
      ((fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC) ≤ 2 * (xC : ℤ) ∧
      3 * (xC : ℤ) ≤ 2 * (fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ≤ 3 * (xC : ℤ) ∧
      (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (xC : ℤ) ∧
      2 * (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dBA : ℤ := (sA : ℤ) + ((fa - 2 : ℤ) - xA) - xA - 1
      let dBB : ℤ := (sB : ℤ) + ((fb - 4 : ℤ) - xB) - xB + delB / 2
      let dBC : ℤ := (sC : ℤ) + ((fc - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC) ≤
        ((xA : ℤ) - |dBA|) / 2 + ((xB : ℤ) - |dBB|) / 2 + ((xC : ℤ) - |dBC|) / 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 3) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 1) 3 + Multiset.replicate (C2 + 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsubB : (fb - 2) - 2 = fb - 4 := by clear * - hfb; omega
  have hfA2 : 2 ≤ fa - 2 := by clear * - hfa; omega
  have hfB2 : 2 ≤ fb - 2 := by clear * - hfb; omega
  have hcastA : ((fa - 2 : ℕ) : ℤ) = (fa : ℤ) - 2 := by clear * - hfa; omega
  have hcastB : (((fb - 2 : ℕ) : ℤ) - 2) = (fb : ℤ) - 4 := by clear * - hfb; omega
  rcases c4B_bin_C_and_dB (fA := fa - 2) (fB := fb - 2) (fC := fc) hdel hfA2 hfB2 hfc
      hs_sum hx_sum (by rw [hsubB]; exact hN_sum) h2s h2diff
      (by simpa only [hcastA] using hxA_bounds)
      (by simpa only [hsubB, hcastB] using hxB_bounds) hxC_bounds
      (by simpa only [hcastA, hcastB] using hcap) with
    ⟨wB, vB, wC, vC, yA, yB, yC, C3_A, C2_A, C3_B, C2_B, C3_C, C2_C, dBA, dBB, dBC,
      hwvB, hwvC, hwBC, hvBC, hyA, hyB, hyC, hCA_sum, hCB_sum, hCC_sum,
      hcA_d, hcB_d, hcC_d, hC3_tot, hC2_tot, hbA_z, hbB_z, hbC_z, hdB_sum, hbox, habsA, habsB, habsC, hcap'⟩
  rcases chain3_B_split hx_sum hdB_sum hbox habsA habsB habsC hcap' with
    ⟨B3_A, B2_A, B1_A, B3_B, B2_B, B1_B, B3_C, B2_C, B1_C,
      hBAf, hBAd, hBBf, hBBd, hBCf, hBCd, hB3_tot, hB2_tot, hB1_tot⟩
  have hA_card : B3_A + B2_A + B1_A + C3_A + C2_A = fa - 2 := by clear * - hyA hBAf hCA_sum; omega
  have hB_card : B3_B + B2_B + B1_B + C3_B + C2_B + 2 = fb - 2 := by clear * - hfB2 hyB hBBf hCB_sum; omega
  have hC_card : B3_C + B2_C + B1_C + C3_C + C2_C + 1 = fc := by clear * - hfc hyC hBCf hCC_sum; omega
  have hbA_d : 1 + 3 * B3_A + 2 * B2_A + B1_A = fa - 2 + sA := by clear * - hbA_z hBAf hBAd; omega
  have hbB_d : wB + 1 + 3 * B3_B + 2 * B2_B + B1_B = fb - 2 + sB := by clear * - hbB_z hBBf hBBd; omega
  have hbC_d : wC + 3 * B3_C + 2 * B2_C + B1_C = fc + sC := by clear * - hbC_z hBCf hBCd; omega
  rcases c4B_build_trees hwvB hwvC hfA2 hfB2 hfc
      hA_card hB_card hC_card hbA_d hcA_d hbB_d hcB_d hbC_d hcC_d with ⟨hA, hB, hC⟩
  have hkA : (1 ::ₘ (Multiset.replicate B3_A 3 + Multiset.replicate B2_A 2 + Multiset.replicate B1_A 1)).card +
      (Multiset.replicate C3_A 3 + Multiset.replicate C2_A 2).card - 1 = fa - 2 := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    clear * - hA_card; omega
  have hkB : (wB ::ₘ 1 ::ₘ (Multiset.replicate B3_B 3 + Multiset.replicate B2_B 2 + Multiset.replicate B1_B 1)).card +
      (vB ::ₘ (Multiset.replicate C3_B 3 + Multiset.replicate C2_B 2)).card - 1 = fb - 2 := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    clear * - hB_card; omega
  have hkC : (wC ::ₘ (Multiset.replicate B3_C 3 + Multiset.replicate B2_C 2 + Multiset.replicate B1_C 1)).card +
      (vC ::ₘ (Multiset.replicate C3_C 3 + Multiset.replicate C2_C 2)).card - 1 = fc := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    clear * - hC_card; omega
  have hgl := c4_bridge_B_glue hwBC hvBC hkA hkB hfB2 hkC hA hB hC
  refine realizable_cast (by clear * - hfa hfb hd_eq hs_sum; omega : 4 + (fa - 2 + sA) + (fb - 2 + sB) + (fc + sC) = d) ?_
  rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 2 + (fa - 2) = fa by clear * - hfa; omega, show 2 + (fb - 2) = fb by clear * - hfb; omega,
      show (fa - 2 + sA - (fa - 2)) + (fb - 2 + sB - (fb - 2)) + (fc + sC - fc) = s by clear * - hs_sum; omega]
  · rw [hfy, show B3 + 3 = B3_A + B3_B + B3_C + 3 by clear * - hB3_tot; omega,
      show B2 = B2_A + B2_B + B2_C by clear * - hB2_tot; omega,
      show B1 = B1_A + B1_B + B1_C by clear * - hB1_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel
  · rw [hfz, show C3 + 1 = C3_A + C3_B + C3_C + 1 by clear * - hC3_tot; omega,
      show C2 + 2 = C2_A + C2_B + C2_C + 2 by clear * - hC2_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel

/-- Exact 3-bin witness driver for `C4_32` (consumes `b3 -= 3, b1 -= 1, c3 -= 2, c2 -= 1`,
    offsets `(3, 2)` or `(2, 3)`). -/
private lemma c4_32_of_3bin_witness {d offA offB fa fb fc s B3 B2 B1 C3 C2 : ℕ}
    {delB delC : ℤ} {sA sB sC xA xB xC : ℕ}
    (hoff : (offA = 3 ∧ offB = 2) ∨ (offA = 2 ∧ offB = 3))
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (hfa : offA + 2 ≤ fa) (hfb : offB + 2 ≤ fb) (hfc : 2 ≤ fc)
    (hd_eq : fa + fb + fc + s = d)
    (hs_sum : sA + sB + sC = s)
    (hx_sum : xA + xB + xC = B3 + B2 + B1)
    (hN_sum : (fa - offA) + (fb - offB - 2) + (fc - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hxA_bounds :
      xA ≤ (fa - offA) - 1 ∧
      ((fa - offA : ℤ) - sA) ≤ 2 * (xA : ℤ) ∧
      3 * (xA : ℤ) ≤ 2 * (fa - offA : ℤ) - sA ∧
      (fa - offA : ℤ) + sA - 1 ≤ 3 * (xA : ℤ) ∧
      (xA : ℤ) ≤ (fa - offA : ℤ) + sA - 1 ∧
      (fa - offA : ℤ) + sA - 1 - (B3 : ℤ) ≤ 2 * (xA : ℤ) ∧
      2 * (xA : ℤ) ≤ (fa - offA : ℤ) + sA - 1 + (B1 : ℤ))
    (hxB_bounds :
      xB ≤ (fb - offB - 2) - (if delB = -2 then 1 else 0) ∧
      (((fb - offB : ℕ) : ℤ) - 2 + delB / 2 - sB) ≤ 2 * (xB : ℤ) ∧
      3 * (xB : ℤ) ≤ 2 * (((fb - offB : ℕ) : ℤ) - 2) + delB / 2 - sB ∧
      (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 ≤ 3 * (xB : ℤ) ∧
      (xB : ℤ) ≤ (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 ∧
      (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 - (B3 : ℤ) ≤ 2 * (xB : ℤ) ∧
      2 * (xB : ℤ) ≤ (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 + (B1 : ℤ))
    (hxC_bounds :
      (if delC = 1 then 1 else 0) ≤ xC ∧ xC ≤ (if delC = 1 then fc - 1 else fc - 2) ∧
      ((fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC) ≤ 2 * (xC : ℤ) ∧
      3 * (xC : ℤ) ≤ 2 * (fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ≤ 3 * (xC : ℤ) ∧
      (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (xC : ℤ) ∧
      2 * (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dBA : ℤ := (sA : ℤ) + ((fa - offA : ℤ) - xA) - xA - 1
      let dBB : ℤ := (sB : ℤ) + ((((fb - offB : ℕ) : ℤ) - 2) - xB) - xB + delB / 2
      let dBC : ℤ := (sC : ℤ) + ((fc - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC) ≤
        ((xA : ℤ) - |dBA|) / 2 + ((xB : ℤ) - |dBB|) / 2 + ((xC : ℤ) - |dBC|) / 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 3) 3 + Multiset.replicate B2 2 + Multiset.replicate (B1 + 1) 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate (C2 + 1) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hfA2 : 2 ≤ fa - offA := by clear * - hfa; omega
  have hfB2 : 2 ≤ fb - offB := by clear * - hfb; omega
  have hcastA : ((fa - offA : ℕ) : ℤ) = (fa : ℤ) - offA := by clear * - hfa; omega
  rcases c4B_bin_C_and_dB (fA := fa - offA) (fB := fb - offB) (fC := fc) hdel hfA2 hfB2 hfc
      hs_sum hx_sum hN_sum h2s h2diff
      (by simpa only [hcastA] using hxA_bounds) hxB_bounds hxC_bounds
      (by simpa only [hcastA] using hcap) with
    ⟨wB, vB, wC, vC, yA, yB, yC, C3_A, C2_A, C3_B, C2_B, C3_C, C2_C, dBA, dBB, dBC,
      hwvB, hwvC, hwBC, hvBC, hyA, hyB, hyC, hCA_sum, hCB_sum, hCC_sum,
      hcA_d, hcB_d, hcC_d, hC3_tot, hC2_tot, hbA_z, hbB_z, hbC_z, hdB_sum, hbox, habsA, habsB, habsC, hcap'⟩
  rcases chain3_B_split hx_sum hdB_sum hbox habsA habsB habsC hcap' with
    ⟨B3_A, B2_A, B1_A, B3_B, B2_B, B1_B, B3_C, B2_C, B1_C,
      hBAf, hBAd, hBBf, hBBd, hBCf, hBCd, hB3_tot, hB2_tot, hB1_tot⟩
  have hA_card : B3_A + B2_A + B1_A + C3_A + C2_A = fa - offA := by clear * - hyA hBAf hCA_sum; omega
  have hB_card : B3_B + B2_B + B1_B + C3_B + C2_B + 2 = fb - offB := by clear * - hfB2 hyB hBBf hCB_sum; omega
  have hC_card : B3_C + B2_C + B1_C + C3_C + C2_C + 1 = fc := by clear * - hfc hyC hBCf hCC_sum; omega
  have hbA_d : 1 + 3 * B3_A + 2 * B2_A + B1_A = fa - offA + sA := by clear * - hbA_z hBAf hBAd; omega
  have hbB_d : wB + 1 + 3 * B3_B + 2 * B2_B + B1_B = fb - offB + sB := by clear * - hbB_z hBBf hBBd; omega
  have hbC_d : wC + 3 * B3_C + 2 * B2_C + B1_C = fc + sC := by clear * - hbC_z hBCf hBCd; omega
  rcases c4B_build_trees hwvB hwvC hfA2 hfB2 hfc
      hA_card hB_card hC_card hbA_d hcA_d hbB_d hcB_d hbC_d hcC_d with ⟨hA, hB, hC⟩
  have hkA : (1 ::ₘ (Multiset.replicate B3_A 3 + Multiset.replicate B2_A 2 + Multiset.replicate B1_A 1)).card +
      (Multiset.replicate C3_A 3 + Multiset.replicate C2_A 2).card - 1 = fa - offA := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    clear * - hA_card; omega
  have hkB : (wB ::ₘ 1 ::ₘ (Multiset.replicate B3_B 3 + Multiset.replicate B2_B 2 + Multiset.replicate B1_B 1)).card +
      (vB ::ₘ (Multiset.replicate C3_B 3 + Multiset.replicate C2_B 2)).card - 1 = fb - offB := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    clear * - hB_card; omega
  have hkC : (wC ::ₘ (Multiset.replicate B3_C 3 + Multiset.replicate B2_C 2 + Multiset.replicate B1_C 1)).card +
      (vC ::ₘ (Multiset.replicate C3_C 3 + Multiset.replicate C2_C 2)).card - 1 = fc := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    clear * - hC_card; omega
  have hgl := c4_32_bridge_glue hoff hwBC hvBC hkA hkB hfB2 hkC hA hB hC
  have hoff_sum : offA + offB = 5 := by rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine realizable_cast (by clear * - hfa hfb hd_eq hs_sum hoff_sum; omega : 5 + (fa - offA + sA) + (fb - offB + sB) + (fc + sC) = d) ?_
  rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show offA + (fa - offA) = fa by clear * - hfa; omega, show offB + (fb - offB) = fb by clear * - hfb; omega,
      show (fa - offA + sA - (fa - offA)) + (fb - offB + sB - (fb - offB)) + (fc + sC - fc) = s by clear * - hs_sum; omega]
  · rw [hfy, show B3 + 3 = B3_A + B3_B + B3_C + 3 by clear * - hB3_tot; omega,
      show B2 = B2_A + B2_B + B2_C by clear * - hB2_tot; omega,
      show B1 + 1 = B1_A + B1_B + B1_C + 1 by clear * - hB1_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel
  · rw [hfz, show C3 + 2 = C3_A + C3_B + C3_C + 2 by clear * - hC3_tot; omega,
      show C2 + 1 = C2_A + C2_B + C2_C + 1 by clear * - hC2_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel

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

private lemma binLp_le_binRp_iff {N A E mn mx B3 B1 off s : ℤ} :
    binLp N A E mn B3 off s ≤ binRp N A E mx B1 off s ↔
      binL N A E mn B3 s ≤ binR N A E mx B1 s ∧
      (binL N A E mn B3 s = binR N A E mx B1 s →
        binL N A E mn B3 s % 2 = (N + s + E + off) % 2) := by
  have hL := binLp_props N A E mn B3 off s
  have hR := binRp_props N A E mx B1 off s
  constructor <;> intro h <;> omega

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

/-- Parity-aware `C4_B` driver for `B2 ≤ 1` from `binLp`/`binRp`. -/
private lemma c4B_of_3bin_bounds_b2_01 {d fa fb fc s B3 B2 B1 C3 C2 sA sB sC : ℕ}
    {delB delC o1 o2 o3 : ℤ}
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (ho1 : o1 = 0 ∨ o1 = 1) (ho2 : o2 = 0 ∨ o2 = 1) (ho3 : o3 = 0 ∨ o3 = 1)
    (ho_sum : o1 + o2 + o3 = (B2 : ℤ))
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hfc : 2 ≤ fc)
    (hd_eq : fa + fb + fc + s = d) (hs_sum : sA + sB + sC = s)
    (hN_sum : (fa - 2) + (fb - 4) + (fc - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hL1 : binLp (fa - 2) 0 1 0 B3 o1 sA ≤ binRp (fa - 2) 0 1 ((fa - 2) - 1) B1 o1 sA)
    (hL2 : binLp (fb - 4) (delB / 2) (-(delB / 2)) 0 B3 o2 sB ≤
      binRp (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) B1 o2 sB)
    (hL3 : binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then 1 else 0) B3 o3 sC ≤
      binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then fc - 1 else fc - 2) B1 o3 sC)
    (hFL : binLp (fa - 2) 0 1 0 B3 o1 sA +
      binLp (fb - 4) (delB / 2) (-(delB / 2)) 0 B3 o2 sB +
      binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then 1 else 0) B3 o3 sC ≤ (B3 + B2 + B1 : ℤ))
    (hFR : (B3 + B2 + B1 : ℤ) ≤
      binRp (fa - 2) 0 1 ((fa - 2) - 1) B1 o1 sA +
      binRp (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) B1 o2 sB +
      binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then fc - 1 else fc - 2) B1 o3 sC) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 3) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 1) 3 + Multiset.replicate (C2 + 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp1 := binLp_props (fa - 2) 0 1 0 B3 o1 sA
  have hr1 := binRp_props (fa - 2) 0 1 ((fa - 2) - 1) B1 o1 sA
  have hp2 := binLp_props (fb - 4) (delB / 2) (-(delB / 2)) 0 B3 o2 sB
  have hr2 := binRp_props (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) B1 o2 sB
  have hp3 := binLp_props (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
    (if delC = 1 then 1 else 0) B3 o3 sC
  have hr3 := binRp_props (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
    (if delC = 1 then fc - 1 else fc - 2) B1 o3 sC
  have hE_sum : (1 : ℤ) + (-(delB / 2)) + (if delC = 1 then (0 : ℤ) else 1) = 2 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hTp : (binLp (fa - 2) 0 1 0 B3 o1 sA +
      binLp (fb - 4) (delB / 2) (-(delB / 2)) 0 B3 o2 sB +
      binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then 1 else 0) B3 o3 sC) % 2 = (B3 + B2 + B1 : ℤ) % 2 := by
    have h1 := hp1.2.2; have h2' := hp2.2.2; have h3 := hp3.2.2
    clear * - h1 h2' h3 hfa hfb hfc hs_sum hN_sum h2s h2diff hE_sum ho_sum; omega
  rcases exists_sum3_in_box_par hL1 hL2 hL3 (hp1.2.2.trans hr1.2.2.symm)
      (hp2.2.2.trans hr2.2.2.symm) (hp3.2.2.trans hr3.2.2.symm) hFL hFR hTp with
    ⟨z1, z2, z3, h1l, h1r, h1p, h2l, h2r, h2p, h3l, h3r, h3p, hzs⟩
  have hb1 := binL_binR_to_bounds (le_trans hp1.1 h1l) (le_trans h1r hr1.2.1)
  have hb2 := binL_binR_to_bounds (le_trans hp2.1 h2l) (le_trans h2r hr2.2.1)
  have hb3 := binL_binR_to_bounds (le_trans hp3.1 h3l) (le_trans h3r hr3.2.1)
  obtain ⟨xA, hxA⟩ : ∃ xA : ℕ, (xA : ℤ) = z1 := ⟨z1.toNat, by clear * - hb1; omega⟩
  obtain ⟨xB, hxB⟩ : ∃ xB : ℕ, (xB : ℤ) = z2 := ⟨z2.toNat, by clear * - hb2; omega⟩
  obtain ⟨xC, hxC⟩ : ∃ xC : ℕ, (xC : ℤ) = z3 := ⟨z3.toNat, by clear * - hb3; omega⟩
  have hxA_b : xA ≤ (fa - 2) - 1 ∧
      ((fa - 2 : ℤ) - sA) ≤ 2 * (xA : ℤ) ∧
      3 * (xA : ℤ) ≤ 2 * (fa - 2 : ℤ) - sA ∧
      (fa - 2 : ℤ) + sA - 1 ≤ 3 * (xA : ℤ) ∧
      (xA : ℤ) ≤ (fa - 2 : ℤ) + sA - 1 ∧
      (fa - 2 : ℤ) + sA - 1 - (B3 : ℤ) ≤ 2 * (xA : ℤ) ∧
      2 * (xA : ℤ) ≤ (fa - 2 : ℤ) + sA - 1 + (B1 : ℤ) := by
    rw [← hxA] at hb1
    exact ⟨by clear * - hfa hb1; omega, by clear * - hb1; omega, by clear * - hb1; omega,
      hb1.2.2.2.2.1, hb1.2.2.2.2.2.1, hb1.2.2.2.2.2.2.1, hb1.2.2.2.2.2.2.2⟩
  have hxB_b : xB ≤ (fb - 4) - (if delB = -2 then 1 else 0) ∧
      ((fb - 4 : ℤ) + delB / 2 - sB) ≤ 2 * (xB : ℤ) ∧
      3 * (xB : ℤ) ≤ 2 * (fb - 4 : ℤ) + delB / 2 - sB ∧
      (fb - 4 : ℤ) + sB + delB / 2 ≤ 3 * (xB : ℤ) ∧
      (xB : ℤ) ≤ (fb - 4 : ℤ) + sB + delB / 2 ∧
      (fb - 4 : ℤ) + sB + delB / 2 - (B3 : ℤ) ≤ 2 * (xB : ℤ) ∧
      2 * (xB : ℤ) ≤ (fb - 4 : ℤ) + sB + delB / 2 + (B1 : ℤ) := by
    rw [← hxB] at hb2
    have hsub : ∀ a b : ℤ, a - -b = a + b := fun a b => sub_neg_eq_add a b
    simp only [hsub] at hb2
    exact ⟨by clear * - hdel hfb hb2; rcases hdel with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hb2 ⊢ <;> omega,
      hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.2⟩
  have hxC_b : (if delC = 1 then 1 else 0) ≤ xC ∧ xC ≤ (if delC = 1 then fc - 1 else fc - 2) ∧
      ((fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC) ≤ 2 * (xC : ℤ) ∧
      3 * (xC : ℤ) ≤ 2 * (fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ≤ 3 * (xC : ℤ) ∧
      (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (xC : ℤ) ∧
      2 * (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) + (B1 : ℤ) := by
    rw [← hxC] at hb3
    exact ⟨by clear * - hdel hb3; (rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hb3 ⊢); omega,
      by clear * - hdel hfc hb3; rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hb3 ⊢ <;> omega,
      hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2.1, hb3.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2⟩
  have hcap :
      let dBA : ℤ := (sA : ℤ) + ((fa - 2 : ℤ) - xA) - xA - 1
      let dBB : ℤ := (sB : ℤ) + ((fb - 4 : ℤ) - xB) - xB + delB / 2
      let dBC : ℤ := (sC : ℤ) + ((fc - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC) ≤
        ((xA : ℤ) - |dBA|) / 2 + ((xB : ℤ) - |dBB|) / 2 + ((xC : ℤ) - |dBC|) / 2 := by
    dsimp only
    obtain ⟨dBA, hd1⟩ : ∃ d : ℤ, d = (sA : ℤ) + ((fa - 2 : ℤ) - xA) - xA - 1 := ⟨_, rfl⟩
    obtain ⟨dBB, hd2⟩ : ∃ d : ℤ, d = (sB : ℤ) + ((fb - 4 : ℤ) - xB) - xB + delB / 2 := ⟨_, rfl⟩
    obtain ⟨dBC, hd3⟩ : ∃ d : ℤ, d = (sC : ℤ) + ((fc - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1) := ⟨_, rfl⟩
    rw [← hd1, ← hd2, ← hd3]
    have hdsum : dBA + dBB + dBC = (B3 : ℤ) - (B1 : ℤ) := by
      rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (clear * - hfa hfb hfc hs_sum hN_sum h2s h2diff hzs hxA hxB hxC hd1 hd2 hd3; omega)
    have hsum_abs : ((xA : ℤ) - |dBA|) + ((xB : ℤ) - |dBB|) + ((xC : ℤ) - |dBC|) =
        2 * ((B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC)) + (B2 : ℤ) := by
      rw [abs_eq_two_max_sub dBA, abs_eq_two_max_sub dBB, abs_eq_two_max_sub dBC]
      clear * - hzs hxA hxB hxC hdsum; omega
    have hpar1 : ((xA : ℤ) - |dBA|) % 2 = o1 := by
      rw [abs_eq_two_max_sub dBA]; have := h1p.trans hp1.2.2; clear * - this hxA hd1 ho1; omega
    have hpar2 : ((xB : ℤ) - |dBB|) % 2 = o2 := by
      rw [abs_eq_two_max_sub dBB]; have := h2p.trans hp2.2.2; clear * - this hxB hd2 ho2; omega
    have hpar3 : ((xC : ℤ) - |dBC|) % 2 = o3 := by
      rw [abs_eq_two_max_sub dBC]; have := h3p.trans hp3.2.2; clear * - this hxC hd3 ho3; omega
    clear * - hsum_abs hpar1 hpar2 hpar3 ho_sum; omega
  exact c4B_of_3bin_witness hdel hfa hfb hfc hd_eq hs_sum
    (by clear * - hzs hxA hxB hxC; omega) hN_sum h2s h2diff hxA_b hxB_b hxC_b hcap

/-- Parity-aware `C4_32` driver for `B2 ≤ 1` from `binLp`/`binRp`. -/
private lemma c4_32_of_3bin_bounds_b2_01 {d offA offB fa fb fc s B3 B2 B1 C3 C2 sA sB sC : ℕ}
    {delB delC o1 o2 o3 : ℤ}
    (hoff : (offA = 3 ∧ offB = 2) ∨ (offA = 2 ∧ offB = 3))
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (ho1 : o1 = 0 ∨ o1 = 1) (ho2 : o2 = 0 ∨ o2 = 1) (ho3 : o3 = 0 ∨ o3 = 1)
    (ho_sum : o1 + o2 + o3 = (B2 : ℤ))
    (hfa : offA + 2 ≤ fa) (hfb : offB + 2 ≤ fb) (hfc : 2 ≤ fc)
    (hd_eq : fa + fb + fc + s = d) (hs_sum : sA + sB + sC = s)
    (hN_sum : (fa - offA) + (fb - offB - 2) + (fc - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hL1 : binLp (fa - offA) 0 1 0 B3 o1 sA ≤ binRp (fa - offA) 0 1 ((fa - offA) - 1) B1 o1 sA)
    (hL2 : binLp ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) 0 B3 o2 sB ≤
      binRp ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) (((fb - offB : ℕ) - 2) - (if delB = -2 then 1 else 0)) B1 o2 sB)
    (hL3 : binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then 1 else 0) B3 o3 sC ≤
      binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then fc - 1 else fc - 2) B1 o3 sC)
    (hFL : binLp (fa - offA) 0 1 0 B3 o1 sA +
      binLp ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) 0 B3 o2 sB +
      binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then 1 else 0) B3 o3 sC ≤ (B3 + B2 + B1 : ℤ))
    (hFR : (B3 + B2 + B1 : ℤ) ≤
      binRp (fa - offA) 0 1 ((fa - offA) - 1) B1 o1 sA +
      binRp ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) (((fb - offB : ℕ) - 2) - (if delB = -2 then 1 else 0)) B1 o2 sB +
      binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then fc - 1 else fc - 2) B1 o3 sC) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 3) 3 + Multiset.replicate B2 2 + Multiset.replicate (B1 + 1) 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate (C2 + 1) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp1 := binLp_props (fa - offA) 0 1 0 B3 o1 sA
  have hr1 := binRp_props (fa - offA) 0 1 ((fa - offA) - 1) B1 o1 sA
  have hp2 := binLp_props ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) 0 B3 o2 sB
  have hr2 := binRp_props ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) (((fb - offB : ℕ) - 2) - (if delB = -2 then 1 else 0)) B1 o2 sB
  have hp3 := binLp_props (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
    (if delC = 1 then 1 else 0) B3 o3 sC
  have hr3 := binRp_props (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
    (if delC = 1 then fc - 1 else fc - 2) B1 o3 sC
  have hE_sum : (1 : ℤ) + (-(delB / 2)) + (if delC = 1 then (0 : ℤ) else 1) = 2 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hTp : (binLp (fa - offA) 0 1 0 B3 o1 sA +
      binLp ((fb - offB : ℕ) - 2) (delB / 2) (-(delB / 2)) 0 B3 o2 sB +
      binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
        (if delC = 1 then 1 else 0) B3 o3 sC) % 2 = (B3 + B2 + B1 : ℤ) % 2 := by
    have h1 := hp1.2.2; have h2' := hp2.2.2; have h3 := hp3.2.2
    clear * - h1 h2' h3 hfa hfb hfc hs_sum hN_sum h2s h2diff hE_sum ho_sum; omega
  rcases exists_sum3_in_box_par hL1 hL2 hL3 (hp1.2.2.trans hr1.2.2.symm)
      (hp2.2.2.trans hr2.2.2.symm) (hp3.2.2.trans hr3.2.2.symm) hFL hFR hTp with
    ⟨z1, z2, z3, h1l, h1r, h1p, h2l, h2r, h2p, h3l, h3r, h3p, hzs⟩
  have hb1 := binL_binR_to_bounds (le_trans hp1.1 h1l) (le_trans h1r hr1.2.1)
  have hb2 := binL_binR_to_bounds (le_trans hp2.1 h2l) (le_trans h2r hr2.2.1)
  have hb3 := binL_binR_to_bounds (le_trans hp3.1 h3l) (le_trans h3r hr3.2.1)
  obtain ⟨xA, hxA⟩ : ∃ xA : ℕ, (xA : ℤ) = z1 := ⟨z1.toNat, by clear * - hb1; omega⟩
  obtain ⟨xB, hxB⟩ : ∃ xB : ℕ, (xB : ℤ) = z2 := ⟨z2.toNat, by clear * - hb2; omega⟩
  obtain ⟨xC, hxC⟩ : ∃ xC : ℕ, (xC : ℤ) = z3 := ⟨z3.toNat, by clear * - hb3; omega⟩
  have hxA_b : xA ≤ (fa - offA) - 1 ∧
      ((fa - offA : ℤ) - sA) ≤ 2 * (xA : ℤ) ∧
      3 * (xA : ℤ) ≤ 2 * (fa - offA : ℤ) - sA ∧
      (fa - offA : ℤ) + sA - 1 ≤ 3 * (xA : ℤ) ∧
      (xA : ℤ) ≤ (fa - offA : ℤ) + sA - 1 ∧
      (fa - offA : ℤ) + sA - 1 - (B3 : ℤ) ≤ 2 * (xA : ℤ) ∧
      2 * (xA : ℤ) ≤ (fa - offA : ℤ) + sA - 1 + (B1 : ℤ) := by
    rw [← hxA] at hb1
    exact ⟨by clear * - hfa hb1; omega, by clear * - hb1; omega, by clear * - hb1; omega,
      hb1.2.2.2.2.1, hb1.2.2.2.2.2.1, hb1.2.2.2.2.2.2.1, hb1.2.2.2.2.2.2.2⟩
  have hxB_b : xB ≤ (fb - offB - 2) - (if delB = -2 then 1 else 0) ∧
      (((fb - offB : ℕ) : ℤ) - 2 + delB / 2 - sB) ≤ 2 * (xB : ℤ) ∧
      3 * (xB : ℤ) ≤ 2 * (((fb - offB : ℕ) : ℤ) - 2) + delB / 2 - sB ∧
      (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 ≤ 3 * (xB : ℤ) ∧
      (xB : ℤ) ≤ (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 ∧
      (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 - (B3 : ℤ) ≤ 2 * (xB : ℤ) ∧
      2 * (xB : ℤ) ≤ (((fb - offB : ℕ) : ℤ) - 2) + sB + delB / 2 + (B1 : ℤ) := by
    rw [← hxB] at hb2
    have hsub : ∀ a b : ℤ, a - -b = a + b := fun a b => sub_neg_eq_add a b
    simp only [hsub] at hb2
    exact ⟨by clear * - hdel hfb hb2; rcases hdel with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hb2 ⊢ <;> omega,
      hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.2⟩
  have hxC_b : (if delC = 1 then 1 else 0) ≤ xC ∧ xC ≤ (if delC = 1 then fc - 1 else fc - 2) ∧
      ((fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC) ≤ 2 * (xC : ℤ) ∧
      3 * (xC : ℤ) ≤ 2 * (fc - 1 : ℤ) + (if delC = 1 then 1 else 0) - sC ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ≤ 3 * (xC : ℤ) ∧
      (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) ∧
      (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (xC : ℤ) ∧
      2 * (xC : ℤ) ≤ (fc - 1 : ℤ) + sC - (if delC = 1 then 0 else 1) + (B1 : ℤ) := by
    rw [← hxC] at hb3
    exact ⟨by clear * - hdel hb3; (rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hb3 ⊢); omega,
      by clear * - hdel hfc hb3; rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hb3 ⊢ <;> omega,
      hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2.1, hb3.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2⟩
  have hcap :
      let dBA : ℤ := (sA : ℤ) + ((fa - offA : ℤ) - xA) - xA - 1
      let dBB : ℤ := (sB : ℤ) + ((((fb - offB : ℕ) : ℤ) - 2) - xB) - xB + delB / 2
      let dBC : ℤ := (sC : ℤ) + ((fc - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC) ≤
        ((xA : ℤ) - |dBA|) / 2 + ((xB : ℤ) - |dBB|) / 2 + ((xC : ℤ) - |dBC|) / 2 := by
    dsimp only
    obtain ⟨dBA, hd1⟩ : ∃ d : ℤ, d = (sA : ℤ) + ((fa - offA : ℤ) - xA) - xA - 1 := ⟨_, rfl⟩
    obtain ⟨dBB, hd2⟩ : ∃ d : ℤ, d = (sB : ℤ) + ((((fb - offB : ℕ) : ℤ) - 2) - xB) - xB + delB / 2 := ⟨_, rfl⟩
    obtain ⟨dBC, hd3⟩ : ∃ d : ℤ, d = (sC : ℤ) + ((fc - 1 : ℤ) - xC) - xC - (if delC = 1 then 0 else 1) := ⟨_, rfl⟩
    rw [← hd1, ← hd2, ← hd3]
    have hdsum : dBA + dBB + dBC = (B3 : ℤ) - (B1 : ℤ) := by
      rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (clear * - hfa hfb hfc hs_sum hN_sum h2s h2diff hzs hxA hxB hxC hd1 hd2 hd3; omega)
    have hsum_abs : ((xA : ℤ) - |dBA|) + ((xB : ℤ) - |dBB|) + ((xC : ℤ) - |dBC|) =
        2 * ((B3 : ℤ) - (max 0 dBA + max 0 dBB + max 0 dBC)) + (B2 : ℤ) := by
      rw [abs_eq_two_max_sub dBA, abs_eq_two_max_sub dBB, abs_eq_two_max_sub dBC]
      clear * - hzs hxA hxB hxC hdsum; omega
    have hpar1 : ((xA : ℤ) - |dBA|) % 2 = o1 := by
      rw [abs_eq_two_max_sub dBA]; have := h1p.trans hp1.2.2; clear * - this hxA hd1 ho1; omega
    have hpar2 : ((xB : ℤ) - |dBB|) % 2 = o2 := by
      rw [abs_eq_two_max_sub dBB]; have := h2p.trans hp2.2.2; clear * - this hxB hd2 ho2; omega
    have hpar3 : ((xC : ℤ) - |dBC|) % 2 = o3 := by
      rw [abs_eq_two_max_sub dBC]; have := h3p.trans hp3.2.2; clear * - this hxC hd3 ho3; omega
    clear * - hsum_abs hpar1 hpar2 hpar3 ho_sum; omega
  exact c4_32_of_3bin_witness hoff hdel hfa hfb hfc hd_eq hs_sum
    (by clear * - hzs hxA hxB hxC; omega) hN_sum h2s h2diff hxA_b hxB_b hxC_b hcap

-- =====================================================================
-- Exact 2-Stage Water-Fill (`waterfill3`) and Valid Endpoints (`binLo`/`binHi`)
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

/-- Pure-`Int` single-bin parity bounds for direct witness evaluation in `decide +kernel`. -/
private def binLpN (N A E mn B3 off u : ℤ) : ℤ :=
  let L := max (max mn ((N + A - u + 1) / 2)) (max ((N + u - E + 2) / 3) ((N + u - E - B3 + 1) / 2))
  if L % 2 = (N + u + E + off) % 2 then L else L + 1

private def binRpN (N A E mx B1 off u : ℤ) : ℤ :=
  let R := min (min mx ((2 * N + A - u) / 3)) (min (N + u - E) ((N + u - E + B1) / 2))
  if R % 2 = (N + u + E + off) % 2 then R else R - 1

private lemma binLpN_eq (N A E mn B3 off u : ℤ) : binLpN N A E mn B3 off u = binLp N A E mn B3 off u := rfl

private lemma binRpN_eq (N A E mx B1 off u : ℤ) : binRpN N A E mx B1 off u = binRp N A E mx B1 off u := rfl

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl

private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

private def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => cond (f n) (allNat n f) false

private def anyList {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, f => cond (f x) true (anyList xs f)

private lemma allNat_true {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    unfold allNat at h
    cases hfn : f n <;> simp [hfn] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h i hlt
    · exact hfn

private lemma anyList_true {α : Type} {l : List α} {f : α → Bool} (h : anyList l f = true) :
    ∃ x ∈ l, f x = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold anyList at h
    cases hfx : f x <;> simp [hfx] at h
    · rcases ih h with ⟨y, hy, hfy⟩; exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
    · exact ⟨x, List.mem_cons_self, hfx⟩

private lemma nble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h

private lemma nble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private lemma nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := Nat.beq_eq.mpr h

private lemma nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

private lemma maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  by_cases h : a ≤ b
  · rw [nble_true h, cond_true]; omega
  · rw [nble_false h, cond_false]; omega

private lemma minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  by_cases h : a ≤ b
  · rw [nble_true h, cond_true]; omega
  · rw [nble_false h, cond_false]; omega

private def binL6 (N a1 e1 mn B3 u : ℕ) : ℕ :=
  maxN (maxN (Nat.add mn 6) (Nat.div (Nat.sub (Nat.add (Nat.add N a1) 12) u) 2))
    (maxN (Nat.div (Nat.sub (Nat.add (Nat.add N u) 21) e1) 3)
          (Nat.div (Nat.sub (Nat.sub (Nat.add (Nat.add N u) 14) e1) B3) 2))

private def binLp6 (N a1 e1 mn B3 o u : ℕ) : ℕ :=
  let L := binL6 N a1 e1 mn B3 u
  Nat.add L (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add L N) u) e1) o) 1) 2)

private def binRp6 (N a1 e1 mxd B1 o u : ℕ) : ℕ :=
  let R := minN (minN (Nat.sub (Nat.add N 6) mxd) (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul 2 N) a1) 17) u) 3))
    (minN (Nat.sub (Nat.add (Nat.add N u) 7) e1)
          (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.add N u) B1) 13) e1) 2))
  Nat.sub R (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add R N) u) e1) o) 1) 2)

private lemma binL6_eq {N a1 e1 mn B3 u : ℕ} {A E : ℤ}
    (ha1 : A = (a1 : ℤ) - 1) (he1 : E = (e1 : ℤ) - 1) (he1_le : e1 ≤ 2) :
    (binL6 N a1 e1 mn B3 u : ℤ) = binL N A E mn B3 u + 6 := by
  unfold binL6; simp only [maxN_eq, binL, nat_add_eq, nat_sub_eq, nat_div_eq]
  subst ha1; subst he1
  have h1 : max ((mn : ℤ) + 6) (((N + a1 + 12 - u) / 2 : ℕ) : ℤ) =
      max (mn : ℤ) (((N : ℤ) + ((a1 : ℤ) - 1) - u + 1) / 2) + 6 := by omega
  have h2 : (((N + u + 21 - e1) / 3 : ℕ) : ℤ) =
      ((N : ℤ) + u - ((e1 : ℤ) - 1) + 2) / 3 + 6 := by omega
  have h3 : max ((mn : ℤ) + 6) (((N + u + 14 - e1 - B3) / 2 : ℕ) : ℤ) =
      max (mn : ℤ) (((N : ℤ) + u - ((e1 : ℤ) - 1) - B3 + 1) / 2) + 6 := by omega
  simp only [Nat.cast_max, Nat.cast_add, Nat.cast_ofNat]
  generalize (mn : ℤ) = m0 at h1 h3 ⊢
  generalize (((N + a1 + 12 - u) / 2 : ℕ) : ℤ) = x1 at h1 ⊢
  generalize (((N : ℤ) + ((a1 : ℤ) - 1) - u + 1) / 2) = y1 at h1 ⊢
  generalize (((N + u + 21 - e1) / 3 : ℕ) : ℤ) = x2 at h2 ⊢
  generalize (((N : ℤ) + u - ((e1 : ℤ) - 1) + 2) / 3) = y2 at h2 ⊢
  generalize (((N + u + 14 - e1 - B3) / 2 : ℕ) : ℤ) = x3 at h3 ⊢
  generalize (((N : ℤ) + u - ((e1 : ℤ) - 1) - B3 + 1) / 2) = y3 at h3 ⊢
  clear * - h1 h2 h3; omega

private lemma binLp6_eq {N a1 e1 mn B3 o u : ℕ} {A E : ℤ}
    (ha1 : A = (a1 : ℤ) - 1) (he1 : E = (e1 : ℤ) - 1) (he1_le : e1 ≤ 2) :
    (binLp6 N a1 e1 mn B3 o u : ℤ) = binLpN N A E mn B3 o u + 6 := by
  unfold binLp6 binLpN; dsimp only; simp only [nat_add_eq, nat_mod_eq]
  have hL := binL6_eq (N := N) (a1 := a1) (e1 := e1) (mn := mn) (B3 := B3) (u := u) ha1 he1 he1_le
  unfold binL at hL
  obtain ⟨Ln, hLn⟩ : ∃ x : ℕ, x = binL6 N a1 e1 mn B3 u := ⟨_, rfl⟩
  rw [← hLn] at hL ⊢
  obtain ⟨Li, hLi⟩ : ∃ x : ℤ, x = max (max (mn : ℤ) ((N + A - u + 1) / 2)) (max ((N + u - E + 2) / 3) ((N + u - E - B3 + 1) / 2)) := ⟨_, rfl⟩
  rw [← hLi] at hL ⊢
  subst ha1; subst he1; clear * - hL; split_ifs <;> omega

private lemma binRp6_eq {N a1 e1 mxd B1 o u : ℕ} {A E mx : ℤ}
    (ha1 : A = (a1 : ℤ) - 1) (he1 : E = (e1 : ℤ) - 1) (hmxd : mx = (N : ℤ) - mxd)
    (he1_le : e1 ≤ 2) (hmxd_le : mxd ≤ 1) (hu : u ≤ 14) :
    (binRp6 N a1 e1 mxd B1 o u : ℤ) = binRpN N A E mx B1 o u + 6 := by
  unfold binRp6 binRpN; dsimp only
  simp only [minN_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  subst ha1; subst he1; subst hmxd
  have h0 : ((N + 6 - mxd : ℕ) : ℤ) = ((N : ℤ) - mxd) + 6 := by omega
  have h1 : (((2 * N + a1 + 17 - u) / 3 : ℕ) : ℤ) = (2 * (N : ℤ) + ((a1 : ℤ) - 1) - u) / 3 + 6 := by omega
  have h2 : ((N + u + 7 - e1 : ℕ) : ℤ) = ((N : ℤ) + u - ((e1 : ℤ) - 1)) + 6 := by omega
  have h3 : (((N + u + B1 + 13 - e1) / 2 : ℕ) : ℤ) = ((N : ℤ) + u - ((e1 : ℤ) - 1) + B1) / 2 + 6 := by omega
  have hR : 1 ≤ min (min (N + 6 - mxd) ((2 * N + a1 + 17 - u) / 3)) (min (N + u + 7 - e1) ((N + u + B1 + 13 - e1) / 2)) := by
    refine le_min (le_min (by clear * - hmxd_le; omega) (by clear * - hu; omega))
      (le_min (by clear * - he1_le; omega) (by clear * - he1_le; omega))
  obtain ⟨Rn, hRn⟩ : ∃ x : ℕ, x = min (min (N + 6 - mxd) ((2 * N + a1 + 17 - u) / 3)) (min (N + u + 7 - e1) ((N + u + B1 + 13 - e1) / 2)) := ⟨_, rfl⟩
  rw [← hRn] at hR ⊢
  obtain ⟨Ri, hRi⟩ : ∃ x : ℤ, x = min (min ((N : ℤ) - mxd) ((2 * N + ((a1 : ℤ) - 1) - u) / 3)) (min (N + u - ((e1 : ℤ) - 1)) ((N + u - ((e1 : ℤ) - 1) + B1) / 2)) := ⟨_, rfl⟩
  rw [← hRi]
  have hEq : (Rn : ℤ) = Ri + 6 := by
    have hRn' : (Rn : ℤ) = min (min ((N + 6 - mxd : ℕ) : ℤ) (((2 * N + a1 + 17 - u) / 3 : ℕ) : ℤ))
        (min ((N + u + 7 - e1 : ℕ) : ℤ) (((N + u + B1 + 13 - e1) / 2 : ℕ) : ℤ)) := by
      rw [hRn]; push_cast; rfl
    rw [hRn', hRi, h0, h1, h2, h3]
    generalize ((N : ℤ) - mxd) = z0; generalize ((2 * (N : ℤ) + ((a1 : ℤ) - 1) - u) / 3) = z1
    generalize ((N : ℤ) + u - ((e1 : ℤ) - 1)) = z2; generalize (((N : ℤ) + u - ((e1 : ℤ) - 1) + B1) / 2) = z3
    clear * -; omega
  clear * - hEq hR; split_ifs <;> omega

private def s3Splits : ℕ → List (ℕ × ℕ × ℕ)
  | 1 => [(0, 1, 0), (0, 0, 1), (1, 0, 0)]
  | 2 => [(0, 2, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1), (0, 0, 2), (2, 0, 0)]
  | _ => [(1, 1, 1), (0, 2, 1), (1, 2, 0), (0, 3, 0), (0, 1, 2),
          (2, 1, 0), (1, 0, 2), (2, 0, 1), (0, 0, 3), (3, 0, 0)]

private def s3Offs (b2 : ℕ) : List (ℕ × ℕ × ℕ) :=
  match b2 with | 0 => [(0, 0, 0)] | _ => [(0, 1, 0), (1, 0, 0), (0, 0, 1)]

private lemma s3Splits_sub {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    ∀ sp ∈ s3Splits s, sp ∈ (List.range (s + 1)).flatMap (fun s1 =>
      (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)) := by
  rcases hs with rfl | rfl | rfl <;> decide

private lemma s3Splits_le {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    ∀ sp ∈ s3Splits s, sp.1 ≤ 14 ∧ sp.2.1 ≤ 14 ∧ sp.2.2 ≤ 14 := by
  rcases hs with rfl | rfl | rfl <;> decide

private lemma s3Offs_sub {b2 : ℕ} (hb2 : b2 ≤ 1) :
    ∀ o ∈ s3Offs b2, o ∈ (if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)]) := by
  rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;> decide

private def check3BinsN (N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3 B1 nB18 s1 s2 s3 o1 o2 o3 : ℕ) : Bool :=
  let L1 := binLp6 N1 a11 e11 m11 B3 o1 s1
  let R1 := binRp6 N1 a11 e11 d11 B1 o1 s1
  cond (Nat.ble L1 R1)
    (let L2 := binLp6 N2 a12 e12 m12 B3 o2 s2
     let R2 := binRp6 N2 a12 e12 d12 B1 o2 s2
     cond (Nat.ble L2 R2)
       (let L3 := binLp6 N3 a13 e13 m13 B3 o3 s3
        let R3 := binRp6 N3 a13 e13 d13 B1 o3 s3
        cond (Nat.ble L3 R3)
          (cond (Nat.ble (Nat.add (Nat.add L1 L2) L3) nB18)
            (Nat.ble nB18 (Nat.add (Nat.add R1 R2) R3)) false) false) false) false

private lemma check3BinsN_sound {N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3 B1 nB s1 s2 s3 o1 o2 o3 : ℕ}
    {A1 E1 M1 A2 E2 M2 A3 E3 M3 : ℤ}
    (ha1 : A1 = (a11 : ℤ) - 1) (he1 : E1 = (e11 : ℤ) - 1) (hd1 : M1 = (N1 : ℤ) - d11) (he1l : e11 ≤ 2) (hd1l : d11 ≤ 1) (hs1 : s1 ≤ 14)
    (ha2 : A2 = (a12 : ℤ) - 1) (he2 : E2 = (e12 : ℤ) - 1) (hd2 : M2 = (N2 : ℤ) - d12) (he2l : e12 ≤ 2) (hd2l : d12 ≤ 1) (hs2 : s2 ≤ 14)
    (ha3 : A3 = (a13 : ℤ) - 1) (he3 : E3 = (e13 : ℤ) - 1) (hd3 : M3 = (N3 : ℤ) - d13) (he3l : e13 ≤ 2) (hd3l : d13 ≤ 1) (hs3 : s3 ≤ 14)
    (hok : check3BinsN N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3 B1 (nB + 18) s1 s2 s3 o1 o2 o3 = true) :
    binLpN N1 A1 E1 m11 B3 o1 s1 ≤ binRpN N1 A1 E1 M1 B1 o1 s1 ∧
    binLpN N2 A2 E2 m12 B3 o2 s2 ≤ binRpN N2 A2 E2 M2 B1 o2 s2 ∧
    binLpN N3 A3 E3 m13 B3 o3 s3 ≤ binRpN N3 A3 E3 M3 B1 o3 s3 ∧
    binLpN N1 A1 E1 m11 B3 o1 s1 + binLpN N2 A2 E2 m12 B3 o2 s2 + binLpN N3 A3 E3 m13 B3 o3 s3 ≤ (nB : ℤ) ∧
    (nB : ℤ) ≤ binRpN N1 A1 E1 M1 B1 o1 s1 + binRpN N2 A2 E2 M2 B1 o2 s2 + binRpN N3 A3 E3 M3 B1 o3 s3 := by
  unfold check3BinsN at hok; dsimp only at hok; simp only [nat_add_eq] at hok
  cases h1 : Nat.ble (binLp6 N1 a11 e11 m11 B3 o1 s1) (binRp6 N1 a11 e11 d11 B1 o1 s1)
  · simp [h1] at hok
  simp only [h1, cond_true] at hok
  cases h2 : Nat.ble (binLp6 N2 a12 e12 m12 B3 o2 s2) (binRp6 N2 a12 e12 d12 B1 o2 s2)
  · simp [h2] at hok
  simp only [h2, cond_true] at hok
  cases h3 : Nat.ble (binLp6 N3 a13 e13 m13 B3 o3 s3) (binRp6 N3 a13 e13 d13 B1 o3 s3)
  · simp [h3] at hok
  simp only [h3, cond_true] at hok
  cases h4 : Nat.ble (binLp6 N1 a11 e11 m11 B3 o1 s1 + binLp6 N2 a12 e12 m12 B3 o2 s2 + binLp6 N3 a13 e13 m13 B3 o3 s3) (nB + 18)
  · simp [h4] at hok
  simp only [h4, cond_true] at hok
  have h1' := Nat.ble_eq.mp h1; have h2' := Nat.ble_eq.mp h2; have h3' := Nat.ble_eq.mp h3
  have h4' := Nat.ble_eq.mp h4; have h5' := Nat.ble_eq.mp hok
  have eL1 := binLp6_eq (N := N1) (a1 := a11) (e1 := e11) (mn := m11) (B3 := B3) (o := o1) (u := s1) ha1 he1 he1l
  have eR1 := binRp6_eq (N := N1) (a1 := a11) (e1 := e11) (mxd := d11) (B1 := B1) (o := o1) (u := s1) ha1 he1 hd1 he1l hd1l hs1
  have eL2 := binLp6_eq (N := N2) (a1 := a12) (e1 := e12) (mn := m12) (B3 := B3) (o := o2) (u := s2) ha2 he2 he2l
  have eR2 := binRp6_eq (N := N2) (a1 := a12) (e1 := e12) (mxd := d12) (B1 := B1) (o := o2) (u := s2) ha2 he2 hd2 he2l hd2l hs2
  have eL3 := binLp6_eq (N := N3) (a1 := a13) (e1 := e13) (mn := m13) (B3 := B3) (o := o3) (u := s3) ha3 he3 he3l
  have eR3 := binRp6_eq (N := N3) (a1 := a13) (e1 := e13) (mxd := d13) (B1 := B1) (o := o3) (u := s3) ha3 he3 hd3 he3l hd3l hs3
  clear * - h1' h2' h3' h4' h5' eL1 eR1 eL2 eR2 eL3 eR3; omega

private lemma nble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [nble_true h, decide_eq_true h]
  · rw [nble_false h, decide_eq_false h]

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) : b = true ∧ t = true := by
  cases b <;> simp at h ⊢; exact h

private lemma cond_true_true {b t : Bool} (h : cond b true t = true) : b = true ∨ t = true := by
  cases b <;> simp at h ⊢; exact h

/-- Direct `chain3` witness checker (`mode`: 1=(+1,-2,+1), 2=(+1,0,-1), 3=(-1,0,+1), 4=(-1,+2,-1)). -/
private def ch3DirectOk (f1 f2 f3 s1 s2 s3 B3 B2 B1 mode o1 o2 o3 : ℕ) : Bool :=
  if f1 < 2 ∨ f2 < 3 ∨ f3 < 2 ∨ o1 + o2 + o3 ≠ B2 then false else
  let d1 : ℤ := if mode = 1 ∨ mode = 2 then 1 else -1
  let d3 : ℤ := if mode = 1 ∨ mode = 3 then 1 else -1
  let d2 : ℤ := -(d1 + d3)
  let A1 : ℤ := if d1 = 1 then 1 else 0; let E1 : ℤ := if d1 = 1 then 0 else 1
  let m1 : ℤ := if d1 = 1 then 1 else 0; let M1 : ℤ := if d1 = 1 then (f1 : ℤ) - 1 else (f1 : ℤ) - 2
  let A2 : ℤ := d2 / 2; let E2 : ℤ := -(d2 / 2)
  let m2 : ℤ := if d2 = 2 then 1 else 0; let M2 : ℤ := ((f2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)
  let A3 : ℤ := if d3 = 1 then 1 else 0; let E3 : ℤ := if d3 = 1 then 0 else 1
  let m3 : ℤ := if d3 = 1 then 1 else 0; let M3 : ℤ := if d3 = 1 then (f3 : ℤ) - 1 else (f3 : ℤ) - 2
  let L1 := binLpN ((f1 : ℤ) - 1) A1 E1 m1 B3 o1 s1
  let R1 := binRpN ((f1 : ℤ) - 1) A1 E1 M1 B1 o1 s1
  let L2 := binLpN ((f2 : ℤ) - 3) A2 E2 m2 B3 o2 s2
  let R2 := binRpN ((f2 : ℤ) - 3) A2 E2 M2 B1 o2 s2
  let L3 := binLpN ((f3 : ℤ) - 1) A3 E3 m3 B3 o3 s3
  let R3 := binRpN ((f3 : ℤ) - 1) A3 E3 M3 B1 o3 s3
  let nB : ℤ := (B3 : ℤ) + (B2 : ℤ) + (B1 : ℤ)
  decide (L1 ≤ R1 ∧ L2 ≤ R2 ∧ L3 ≤ R3 ∧ L1 + L2 + L3 ≤ nB ∧ nB ≤ R1 + R2 + R3)

private lemma ch3DirectOk_sound {d f1 f2 f3 s s1 s2 s3 B3 B2 B1 C3 C2 mode o1 o2 o3 : ℕ}
    (hmode : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4)
    (ho1 : o1 ≤ 1) (ho2 : o2 ≤ 1) (ho3 : o3 ≤ 1)
    (hd_eq : f1 + f2 + f3 + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hok : ch3DirectOk f1 f2 f3 s1 s2 s3 B3 B2 B1 mode o1 o2 o3 = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hnotbad : ¬(f1 < 2 ∨ f2 < 3 ∨ f3 < 2 ∨ o1 + o2 + o3 ≠ B2) := by
    intro h; unfold ch3DirectOk at hok; rw [if_pos h] at hok; cases hok
  push Not at hnotbad
  rcases hnotbad with ⟨hf1, hf2, hf3, ho_sum⟩
  unfold ch3DirectOk at hok
  rw [if_neg (by omega)] at hok
  rcases hmode with rfl | rfl | rfl | rfl
  · dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok; norm_num at hok
    exact chain3_of_3bin_bounds_b2_01 (del1 := 1) (del2 := -2) (del3 := 1)
      (o1 := o1) (o2 := o2) (o3 := o3) (Or.inl rfl) (Or.inl rfl) (by norm_num)
      (by omega) (by omega) (by omega) (by omega) hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
      (by norm_num; exact hok.1) (by norm_num; exact hok.2.1) (by norm_num; exact hok.2.2.1)
      (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)
  · dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok; norm_num at hok
    exact chain3_of_3bin_bounds_b2_01 (del1 := 1) (del2 := 0) (del3 := -1)
      (o1 := o1) (o2 := o2) (o3 := o3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (by omega) (by omega) (by omega) (by omega) hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
      (by norm_num; exact hok.1) (by norm_num; exact hok.2.1) (by norm_num; exact hok.2.2.1)
      (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)
  · dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok; norm_num at hok
    exact chain3_of_3bin_bounds_b2_01 (del1 := -1) (del2 := 0) (del3 := 1)
      (o1 := o1) (o2 := o2) (o3 := o3) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (by omega) (by omega) (by omega) (by omega) hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
      (by norm_num; exact hok.1) (by norm_num; exact hok.2.1) (by norm_num; exact hok.2.2.1)
      (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)
  · dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok; norm_num at hok
    exact chain3_of_3bin_bounds_b2_01 (del1 := -1) (del2 := 2) (del3 := -1)
      (o1 := o1) (o2 := o2) (o3 := o3) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      (by omega) (by omega) (by omega) (by omega) hf1 hf2 hf3 hd_eq hs_sum hN_sum h2s h2diff
      (by norm_num; exact hok.1) (by norm_num; exact hok.2.1) (by norm_num; exact hok.2.2.1)
      (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)

/-- Direct `C4_B` witness checker (`dmode = 0`: `(0, -1)`, `dmode = 1`: `(-2, 1)`). -/
private def c4BDirectOk (fa fb fc s1 s2 s3 B3 B2 B1 dmode o1 o2 o3 : ℕ) : Bool :=
  if fa < 4 ∨ fb < 4 ∨ fc < 2 ∨ o1 + o2 + o3 ≠ B2 then false else
  let delB : ℤ := if dmode = 0 then 0 else -2
  let delC : ℤ := if dmode = 0 then -1 else 1
  let L1 := binLpN ((fa : ℤ) - 2) 0 1 0 B3 o1 s1
  let R1 := binRpN ((fa : ℤ) - 2) 0 1 (((fa : ℤ) - 2) - 1) B1 o1 s1
  let L2 := binLpN ((fb : ℤ) - 4) (delB / 2) (-(delB / 2)) 0 B3 o2 s2
  let R2 := binRpN ((fb : ℤ) - 4) (delB / 2) (-(delB / 2)) (((fb : ℤ) - 4) - (if delB = -2 then 1 else 0)) B1 o2 s2
  let L3 := binLpN ((fc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) B3 o3 s3
  let R3 := binRpN ((fc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then (fc : ℤ) - 1 else (fc : ℤ) - 2) B1 o3 s3
  let nB : ℤ := (B3 : ℤ) + (B2 : ℤ) + (B1 : ℤ)
  decide (L1 ≤ R1 ∧ L2 ≤ R2 ∧ L3 ≤ R3 ∧ L1 + L2 + L3 ≤ nB ∧ nB ≤ R1 + R2 + R3)

private lemma c4BDirectOk_sound {d fa fb fc s s1 s2 s3 B3 B2 B1 C3 C2 dmode o1 o2 o3 : ℕ}
    (hdm : dmode = 0 ∨ dmode = 1) (ho1 : o1 ≤ 1) (ho2 : o2 ≤ 1) (ho3 : o3 ≤ 1)
    (hd_eq : fa + fb + fc + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (fa - 2) + (fb - 4) + (fc - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hok : c4BDirectOk fa fb fc s1 s2 s3 B3 B2 B1 dmode o1 o2 o3 = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 3) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 1) 3 + Multiset.replicate (C2 + 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hnotbad : ¬(fa < 4 ∨ fb < 4 ∨ fc < 2 ∨ o1 + o2 + o3 ≠ B2) := by
    intro h; unfold c4BDirectOk at hok; rw [if_pos h] at hok; cases hok
  push Not at hnotbad
  rcases hnotbad with ⟨hfa, hfb, hfc, ho_sum⟩
  unfold c4BDirectOk at hok
  rw [if_neg (by omega)] at hok
  rcases hdm with rfl | rfl
  · dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok; norm_num at hok
    exact c4B_of_3bin_bounds_b2_01 (delB := 0) (delC := -1) (o1 := o1) (o2 := o2) (o3 := o3)
      (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hfa hfb hfc hd_eq hs_sum
      hN_sum h2s h2diff hok.1 (by norm_num; exact hok.2.1)
      (by norm_num; exact hok.2.2.1) (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)
  · dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok; norm_num at hok
    exact c4B_of_3bin_bounds_b2_01 (delB := -2) (delC := 1) (o1 := o1) (o2 := o2) (o3 := o3)
      (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hfa hfb hfc hd_eq hs_sum
      hN_sum h2s h2diff hok.1 (by norm_num; exact hok.2.1)
      (by norm_num; exact hok.2.2.1) (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)

/-- Direct `C4_32` witness checker (`offA = 2, offB = 3, delB = 0, delC = -1`). -/
private def c432DirectOk (fa fb fc s1 s2 s3 B3 B2 B1 o1 o2 o3 : ℕ) : Bool :=
  if fa < 4 ∨ fb < 5 ∨ fc < 2 ∨ o1 + o2 + o3 ≠ B2 then false else
  let L1 := binLpN ((fa : ℤ) - 2) 0 1 0 B3 o1 s1
  let R1 := binRpN ((fa : ℤ) - 2) 0 1 (((fa : ℤ) - 2) - 1) B1 o1 s1
  let L2 := binLpN ((fb : ℤ) - 5) 0 0 0 B3 o2 s2
  let R2 := binRpN ((fb : ℤ) - 5) 0 0 ((fb : ℤ) - 5) B1 o2 s2
  let L3 := binLpN ((fc : ℤ) - 1) 0 1 0 B3 o3 s3
  let R3 := binRpN ((fc : ℤ) - 1) 0 1 ((fc : ℤ) - 2) B1 o3 s3
  let nB : ℤ := (B3 : ℤ) + (B2 : ℤ) + (B1 : ℤ)
  decide (L1 ≤ R1 ∧ L2 ≤ R2 ∧ L3 ≤ R3 ∧ L1 + L2 + L3 ≤ nB ∧ nB ≤ R1 + R2 + R3)

private lemma c432DirectOk_sound {d fa fb fc s s1 s2 s3 B3 B2 B1 C3 C2 o1 o2 o3 : ℕ}
    (ho1 : o1 ≤ 1) (ho2 : o2 ≤ 1) (ho3 : o3 ≤ 1)
    (hd_eq : fa + fb + fc + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (fa - 2) + (fb - 3 - 2) + (fc - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)) - 2)
    (hok : c432DirectOk fa fb fc s1 s2 s3 B3 B2 B1 o1 o2 o3 = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 3) 3 + Multiset.replicate B2 2 + Multiset.replicate (B1 + 1) 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate (C2 + 1) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hnotbad : ¬(fa < 4 ∨ fb < 5 ∨ fc < 2 ∨ o1 + o2 + o3 ≠ B2) := by
    intro h; unfold c432DirectOk at hok; rw [if_pos h] at hok; cases hok
  push Not at hnotbad
  rcases hnotbad with ⟨hfa, hfb, hfc, ho_sum⟩
  unfold c432DirectOk at hok
  rw [if_neg (by omega)] at hok
  dsimp only at hok; have hok := of_decide_eq_true hok; simp only [binLpN_eq, binRpN_eq] at hok
  have hc2 : ((fb : ℤ) - 5) = (((fb - 3 : ℕ) : ℤ) - 2) := by omega
  rw [hc2] at hok
  exact c4_32_of_3bin_bounds_b2_01 (offA := 2) (offB := 3) (delB := 0) (delC := -1)
    (o1 := o1) (o2 := o2) (o3 := o3) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hfc hd_eq hs_sum
    hN_sum h2s h2diff hok.1 (by norm_num; exact hok.2.1)
    (by norm_num; exact hok.2.2.1) (by norm_num; exact hok.2.2.2.1) (by norm_num; exact hok.2.2.2.2)

/-- Direct search over `chain3`, `C4_B`, and `C4_32` for finite `d <= 51`, `s in {1, 2, 3}` (Case 3D). -/
private def s3dTupleOk (p q t s b3 b2 b1 : ℕ) : Bool :=
  let B3 := b3 - 2
  let offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)]
  let splits : List (ℕ × ℕ × ℕ) :=
    (List.range (s + 1)).flatMap fun s1 =>
      (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)
  let okCh3 := [(p, t, q), (p, q, t)].any fun perm : ℕ × ℕ × ℕ =>
    [1, 2, 3, 4].any fun mode =>
      splits.any fun sp : ℕ × ℕ × ℕ =>
        offs.any fun o : ℕ × ℕ × ℕ =>
          ch3DirectOk perm.1 perm.2.1 perm.2.2 sp.1 sp.2.1 sp.2.2 B3 b2 b1 mode o.1 o.2.1 o.2.2
  if okCh3 then true else
  let okC4B := b3 ≥ 3 &&
    [(p, t, q), (q, t, p), (p, q, t)].any fun perm : ℕ × ℕ × ℕ =>
      [0, 1].any fun dm =>
        splits.any fun sp : ℕ × ℕ × ℕ =>
          offs.any fun o : ℕ × ℕ × ℕ =>
            c4BDirectOk perm.1 perm.2.1 perm.2.2 sp.1 sp.2.1 sp.2.2 (b3 - 3) b2 b1 dm o.1 o.2.1 o.2.2
  if okC4B then true else
  b3 ≥ 3 && b1 ≥ 1 &&
    [(p, t, q), (q, t, p), (p, q, t)].any fun perm : ℕ × ℕ × ℕ =>
      splits.any fun sp : ℕ × ℕ × ℕ =>
        offs.any fun o : ℕ × ℕ × ℕ =>
          c432DirectOk perm.1 perm.2.1 perm.2.2 sp.1 sp.2.1 sp.2.2 (b3 - 3) b2 (b1 - 1) o.1 o.2.1 o.2.2

private def ch3DirectOkN (f1 f2 f3 s1 s2 s3 B3 B2 B1 mode o1 o2 o3 : ℕ) : Bool :=
  cond (Nat.ble 2 f1) (cond (Nat.ble 3 f2) (cond (Nat.ble 2 f3) (cond (Nat.beq (Nat.add (Nat.add o1 o2) o3) B2)
    (let nB18 := Nat.add (Nat.add (Nat.add B3 B2) B1) 18
     match mode with
     | 1 => check3BinsN (Nat.sub f1 1) 2 1 1 0 (Nat.sub f2 3) 0 2 0 1 (Nat.sub f3 1) 2 1 1 0 B3 B1 nB18 s1 s2 s3 o1 o2 o3
     | 2 => check3BinsN (Nat.sub f1 1) 2 1 1 0 (Nat.sub f2 3) 1 1 0 0 (Nat.sub f3 1) 1 2 0 1 B3 B1 nB18 s1 s2 s3 o1 o2 o3
     | 3 => check3BinsN (Nat.sub f1 1) 1 2 0 1 (Nat.sub f2 3) 1 1 0 0 (Nat.sub f3 1) 2 1 1 0 B3 B1 nB18 s1 s2 s3 o1 o2 o3
     | _ => check3BinsN (Nat.sub f1 1) 1 2 0 1 (Nat.sub f2 3) 2 0 1 0 (Nat.sub f3 1) 1 2 0 1 B3 B1 nB18 s1 s2 s3 o1 o2 o3)
    false) false) false) false

private lemma ch3DirectOkN_to_orig {f1 f2 f3 s1 s2 s3 B3 B2 B1 mode o1 o2 o3 : ℕ}
    (hmode : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4)
    (hs1 : s1 ≤ 14) (hs2 : s2 ≤ 14) (hs3 : s3 ≤ 14)
    (hok : ch3DirectOkN f1 f2 f3 s1 s2 s3 B3 B2 B1 mode o1 o2 o3 = true) :
    ch3DirectOk f1 f2 f3 s1 s2 s3 B3 B2 B1 mode o1 o2 o3 = true := by
  unfold ch3DirectOkN at hok; dsimp only at hok
  rcases cond_false_true hok with ⟨h1, hok⟩
  rcases cond_false_true hok with ⟨h2, hok⟩
  rcases cond_false_true hok with ⟨h3, hok⟩
  rcases cond_false_true hok with ⟨h4, hok⟩
  have hf1 : 2 ≤ f1 := Nat.ble_eq.mp h1
  have hf2 : 3 ≤ f2 := Nat.ble_eq.mp h2
  have hf3 : 2 ≤ f3 := Nat.ble_eq.mp h3
  have ho : o1 + o2 + o3 = B2 := Nat.beq_eq.mp h4
  have hc1 : ((f1 - 1 : ℕ) : ℤ) = (f1 : ℤ) - 1 := by omega
  have hc2 : ((f2 - 3 : ℕ) : ℤ) = (f2 : ℤ) - 3 := by omega
  have hc3 : ((f3 - 1 : ℕ) : ℤ) = (f3 : ℤ) - 1 := by omega
  have hnb : ((B3 + B2 + B1 : ℕ) : ℤ) = (B3 : ℤ) + (B2 : ℤ) + (B1 : ℤ) := by push_cast; rfl
  simp only [nat_add_eq, nat_sub_eq] at hok
  unfold ch3DirectOk; rw [if_neg (by omega)]; dsimp only
  rcases hmode with rfl | rfl | rfl | rfl
  · have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 1) (E1 := 0) (M1 := ((f1 - 1 : ℕ) : ℤ))
      (A2 := -1) (E2 := 1) (M2 := ((f2 - 3 : ℕ) : ℤ) - 1) (A3 := 1) (E3 := 0) (M3 := ((f3 - 1 : ℕ) : ℤ))
      rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
      rfl rfl (by omega) (by decide) (by decide) hs3 hok
    rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; exact h
  · have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 1) (E1 := 0) (M1 := ((f1 - 1 : ℕ) : ℤ))
      (A2 := 0) (E2 := 0) (M2 := ((f2 - 3 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((f3 - 1 : ℕ) : ℤ) - 1)
      rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
      rfl rfl (by omega) (by decide) (by decide) hs3 hok
    rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; simpa [sub_sub] using h
  · have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 0) (E1 := 1) (M1 := ((f1 - 1 : ℕ) : ℤ) - 1)
      (A2 := 0) (E2 := 0) (M2 := ((f2 - 3 : ℕ) : ℤ)) (A3 := 1) (E3 := 0) (M3 := ((f3 - 1 : ℕ) : ℤ))
      rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
      rfl rfl (by omega) (by decide) (by decide) hs3 hok
    rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; simpa [sub_sub] using h
  · have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 0) (E1 := 1) (M1 := ((f1 - 1 : ℕ) : ℤ) - 1)
      (A2 := 1) (E2 := -1) (M2 := ((f2 - 3 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((f3 - 1 : ℕ) : ℤ) - 1)
      rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
      rfl rfl (by omega) (by decide) (by decide) hs3 hok
    rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; simpa [sub_sub] using h

private def c4BDirectOkN (fa fb fc s1 s2 s3 B3 B2 B1 dm o1 o2 o3 : ℕ) : Bool :=
  cond (Nat.ble 4 fa) (cond (Nat.ble 4 fb) (cond (Nat.ble 2 fc) (cond (Nat.beq (Nat.add (Nat.add o1 o2) o3) B2)
    (let nB18 := Nat.add (Nat.add (Nat.add B3 B2) B1) 18
     match dm with
     | 0 => check3BinsN (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 4) 1 1 0 0 (Nat.sub fc 1) 1 2 0 1 B3 B1 nB18 s1 s2 s3 o1 o2 o3
     | _ => check3BinsN (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 4) 0 2 0 1 (Nat.sub fc 1) 2 1 1 0 B3 B1 nB18 s1 s2 s3 o1 o2 o3)
    false) false) false) false

private lemma c4BDirectOkN_to_orig {fa fb fc s1 s2 s3 B3 B2 B1 dm o1 o2 o3 : ℕ}
    (hdm : dm = 0 ∨ dm = 1) (hs1 : s1 ≤ 14) (hs2 : s2 ≤ 14) (hs3 : s3 ≤ 14)
    (hok : c4BDirectOkN fa fb fc s1 s2 s3 B3 B2 B1 dm o1 o2 o3 = true) :
    c4BDirectOk fa fb fc s1 s2 s3 B3 B2 B1 dm o1 o2 o3 = true := by
  unfold c4BDirectOkN at hok; dsimp only at hok
  rcases cond_false_true hok with ⟨h1, hok⟩
  rcases cond_false_true hok with ⟨h2, hok⟩
  rcases cond_false_true hok with ⟨h3, hok⟩
  rcases cond_false_true hok with ⟨h4, hok⟩
  have hfa : 4 ≤ fa := Nat.ble_eq.mp h1
  have hfb : 4 ≤ fb := Nat.ble_eq.mp h2
  have hfc : 2 ≤ fc := Nat.ble_eq.mp h3
  have ho : o1 + o2 + o3 = B2 := Nat.beq_eq.mp h4
  have hc1 : ((fa - 2 : ℕ) : ℤ) = (fa : ℤ) - 2 := by omega
  have hc2 : ((fb - 4 : ℕ) : ℤ) = (fb : ℤ) - 4 := by omega
  have hc3 : ((fc - 1 : ℕ) : ℤ) = (fc : ℤ) - 1 := by omega
  have hnb : ((B3 + B2 + B1 : ℕ) : ℤ) = (B3 : ℤ) + (B2 : ℤ) + (B1 : ℤ) := by push_cast; rfl
  simp only [nat_add_eq, nat_sub_eq] at hok
  unfold c4BDirectOk; rw [if_neg (by omega)]; dsimp only
  rcases hdm with rfl | rfl
  · have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 0) (E1 := 1) (M1 := ((fa - 2 : ℕ) : ℤ) - 1)
      (A2 := 0) (E2 := 0) (M2 := ((fb - 4 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((fc - 1 : ℕ) : ℤ) - 1)
      rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
      rfl rfl (by omega) (by decide) (by decide) hs3 hok
    rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; simpa [sub_sub] using h
  · have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 0) (E1 := 1) (M1 := ((fa - 2 : ℕ) : ℤ) - 1)
      (A2 := -1) (E2 := 1) (M2 := ((fb - 4 : ℕ) : ℤ) - 1) (A3 := 1) (E3 := 0) (M3 := ((fc - 1 : ℕ) : ℤ))
      rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
      rfl rfl (by omega) (by decide) (by decide) hs3 hok
    rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; exact h

private def c432DirectOkN (fa fb fc s1 s2 s3 B3 B2 B1 o1 o2 o3 : ℕ) : Bool :=
  cond (Nat.ble 4 fa) (cond (Nat.ble 5 fb) (cond (Nat.ble 2 fc) (cond (Nat.beq (Nat.add (Nat.add o1 o2) o3) B2)
    (check3BinsN (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 5) 1 1 0 0 (Nat.sub fc 1) 1 2 0 1 B3 B1 (Nat.add (Nat.add (Nat.add B3 B2) B1) 18) s1 s2 s3 o1 o2 o3)
    false) false) false) false

private lemma c432DirectOkN_to_orig {fa fb fc s1 s2 s3 B3 B2 B1 o1 o2 o3 : ℕ}
    (hs1 : s1 ≤ 14) (hs2 : s2 ≤ 14) (hs3 : s3 ≤ 14)
    (hok : c432DirectOkN fa fb fc s1 s2 s3 B3 B2 B1 o1 o2 o3 = true) :
    c432DirectOk fa fb fc s1 s2 s3 B3 B2 B1 o1 o2 o3 = true := by
  unfold c432DirectOkN at hok
  rcases cond_false_true hok with ⟨h1, hok⟩
  rcases cond_false_true hok with ⟨h2, hok⟩
  rcases cond_false_true hok with ⟨h3, hok⟩
  rcases cond_false_true hok with ⟨h4, hok⟩
  have hfa : 4 ≤ fa := Nat.ble_eq.mp h1
  have hfb : 5 ≤ fb := Nat.ble_eq.mp h2
  have hfc : 2 ≤ fc := Nat.ble_eq.mp h3
  have ho : o1 + o2 + o3 = B2 := Nat.beq_eq.mp h4
  have hc1 : ((fa - 2 : ℕ) : ℤ) = (fa : ℤ) - 2 := by omega
  have hc2 : ((fb - 5 : ℕ) : ℤ) = (fb : ℤ) - 5 := by omega
  have hc3 : ((fc - 1 : ℕ) : ℤ) = (fc : ℤ) - 1 := by omega
  have hnb : ((B3 + B2 + B1 : ℕ) : ℤ) = (B3 : ℤ) + (B2 : ℤ) + (B1 : ℤ) := by push_cast; rfl
  simp only [nat_add_eq, nat_sub_eq] at hok
  unfold c432DirectOk; rw [if_neg (by omega)]; dsimp only
  have h := check3BinsN_sound (nB := B3 + B2 + B1) (A1 := 0) (E1 := 1) (M1 := ((fa - 2 : ℕ) : ℤ) - 1)
    (A2 := 0) (E2 := 0) (M2 := ((fb - 5 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((fc - 1 : ℕ) : ℤ) - 1)
    rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
    rfl rfl (by omega) (by decide) (by decide) hs3 hok
  rw [hc1, hc2, hc3, hnb] at h; norm_num at h ⊢; simpa [sub_sub] using h

private def s3dTupleOkN (p q t s b3 b2 b1 : ℕ) : Bool :=
  cond (anyList [(p, t, q), (p, q, t)] (fun perm =>
    anyList [1, 2, 3, 4] (fun mode =>
      anyList (s3Splits s) (fun sp =>
        anyList (s3Offs b2) (fun o =>
          ch3DirectOkN perm.1 perm.2.1 perm.2.2 sp.1 sp.2.1 sp.2.2 (Nat.sub b3 2) b2 b1 mode o.1 o.2.1 o.2.2)))))
    true
    (cond (cond (Nat.ble 3 b3)
        (anyList [(p, t, q), (q, t, p), (p, q, t)] (fun perm =>
          anyList [0, 1] (fun dm =>
            anyList (s3Splits s) (fun sp =>
              anyList (s3Offs b2) (fun o =>
                c4BDirectOkN perm.1 perm.2.1 perm.2.2 sp.1 sp.2.1 sp.2.2 (Nat.sub b3 3) b2 b1 dm o.1 o.2.1 o.2.2))))) false)
      true
      (cond (Nat.ble 3 b3) (cond (Nat.ble 1 b1)
        (anyList [(p, t, q), (q, t, p), (p, q, t)] (fun perm =>
          anyList (s3Splits s) (fun sp =>
            anyList (s3Offs b2) (fun o =>
              c432DirectOkN perm.1 perm.2.1 perm.2.2 sp.1 sp.2.1 sp.2.2 (Nat.sub b3 3) b2 (Nat.sub b1 1) o.1 o.2.1 o.2.2)))) false) false))

private lemma s3dTupleOkN_to_orig {p q t s b3 b2 b1 : ℕ}
    (hs : s = 1 ∨ s = 2 ∨ s = 3) (hb2 : b2 ≤ 1)
    (hok : s3dTupleOkN p q t s b3 b2 b1 = true) :
    s3dTupleOk p q t s b3 b2 b1 = true := by
  unfold s3dTupleOkN at hok; simp only [nat_sub_eq] at hok
  set offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)] with hoffs_def
  unfold s3dTupleOk; dsimp only; rw [← hoffs_def]
  rcases cond_true_true hok with h1 | hrest
  · rcases anyList_true h1 with ⟨perm, hpm, h1⟩
    rcases anyList_true h1 with ⟨mode, hmm, h1⟩
    rcases anyList_true h1 with ⟨sp, hspm, h1⟩
    rcases anyList_true h1 with ⟨o, hom, h1⟩
    have hm : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by simp at hmm; omega
    have hspl := s3Splits_le hs sp hspm
    have hch := ch3DirectOkN_to_orig hm hspl.1 hspl.2.1 hspl.2.2 h1
    rw [if_pos]
    rw [List.any_eq_true]; exact ⟨perm, hpm, List.any_eq_true.mpr ⟨mode, hmm,
      List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm, List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, hch⟩⟩⟩⟩
  · split_ifs with h1' h2'
    · rfl
    · rfl
    · rcases cond_true_true hrest with h2 | h3
      · exfalso
        rcases cond_false_true h2 with ⟨hb3, h2⟩
        rcases anyList_true h2 with ⟨perm, hpm, h2⟩
        rcases anyList_true h2 with ⟨dm, hdmm, h2⟩
        rcases anyList_true h2 with ⟨sp, hspm, h2⟩
        rcases anyList_true h2 with ⟨o, hom, h2⟩
        have hdm : dm = 0 ∨ dm = 1 := by simp at hdmm; omega
        have hspl := s3Splits_le hs sp hspm
        have hc4 := c4BDirectOkN_to_orig hdm hspl.1 hspl.2.1 hspl.2.2 h2
        apply h2'
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.ble_eq.mp hb3, List.any_eq_true.mpr ⟨perm, hpm, List.any_eq_true.mpr ⟨dm, hdmm,
          List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm, List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, hc4⟩⟩⟩⟩⟩
      · rcases cond_false_true h3 with ⟨hb3, h3⟩
        rcases cond_false_true h3 with ⟨hb1, h3⟩
        rcases anyList_true h3 with ⟨perm, hpm, h3⟩
        rcases anyList_true h3 with ⟨sp, hspm, h3⟩
        rcases anyList_true h3 with ⟨o, hom, h3⟩
        have hspl := s3Splits_le hs sp hspm
        have hc43 := c432DirectOkN_to_orig hspl.1 hspl.2.1 hspl.2.2 h3
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨⟨Nat.ble_eq.mp hb3, Nat.ble_eq.mp hb1⟩, List.any_eq_true.mpr ⟨perm, hpm,
          List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm, List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, hc43⟩⟩⟩⟩

private def s3dCheckRangeN (s dLo len : ℕ) : Bool :=
  allNat len fun d0 =>
    let d := Nat.add dLo d0
    allNat 2 fun b2 =>
      allNat (Nat.add (Nat.div d 3) 1) fun b3 =>
        cond (Nat.ble b3 s) true
        (cond (Nat.ble (Nat.add (Nat.add (Nat.mul 3 b3) (Nat.mul 2 b2)) 2) d)
          (let b1 := Nat.sub (Nat.sub d (Nat.mul 3 b3)) (Nat.mul 2 b2)
           let bc := Nat.add (Nat.add b3 b2) b1
           cond (Nat.ble (Nat.add s 3) bc)
             (cond (Nat.ble (Nat.add bc 6) d)
               (cond (Nat.ble (Nat.add (Nat.add (Nat.mul 2 s) b1) 2) (Nat.add b3 s)) true
                 (let c3 := Nat.sub (Nat.add (Nat.add (Nat.mul 2 s) b1) 2) b3
                  cond (Nat.ble (Nat.mul 3 c3) d)
                    (cond (Nat.beq (Nat.mod (Nat.sub d (Nat.mul 3 c3)) 2) 0)
                      (let c2 := Nat.div (Nat.sub d (Nat.mul 3 c3)) 2
                       let cc := Nat.add c3 c2
                       cond (Nat.ble 2 c2)
                         (cond (Nat.ble (Nat.add s 3) cc)
                           (cond (Nat.ble (Nat.add cc 6) d)
                             (let C3 := Nat.sub c3 2
                              let rem := Nat.sub d s
                              cond (Nat.ble c2 9)
                                (allNat (Nat.add (Nat.div rem 3) 1) fun p =>
                                  cond (Nat.ble 2 p)
                                    (allNat (Nat.add (Nat.div (Nat.sub rem p) 2) 1) fun q =>
                                      cond (Nat.ble p q)
                                        (cond (cond (Nat.beq p 2) (Nat.beq q 2) false) true
                                          (let t := Nat.sub (Nat.sub rem p) q
                                           cond (Nat.ble q t)
                                             (cond (Nat.ble C3 7)
                                               (s3dTupleOkN p q t s b3 b2 b1)
                                               (cond (Nat.ble (Nat.add (Nat.mul 3 b1) 1) t)
                                                 (s3dTupleOkN p q t s b3 b2 b1) true)) true)) true) true)
                                (cond (Nat.ble C3 5)
                                  (cond (Nat.ble c2 15)
                                    (allNat (Nat.add (Nat.div rem 3) 1) fun p =>
                                      cond (Nat.ble 2 p)
                                        (allNat (Nat.add (Nat.div (Nat.sub rem p) 2) 1) fun q =>
                                          cond (Nat.ble p q)
                                            (cond (cond (Nat.beq p 2) (Nat.beq q 2) false) true
                                              (let t := Nat.sub (Nat.sub rem p) q
                                               cond (Nat.ble q t) (s3dTupleOkN p q t s b3 b2 b1) true)) true) true) true) true)) true) true) true) true) true)) true) true) true)

private lemma s3dCheckRangeN_at {s dLo len d p q t b3 b2 b1 c3 c2 : ℕ}
    (hchk : s3dCheckRangeN s dLo len = true)
    (hdLo : dLo ≤ d) (hdHi : d < dLo + len)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hbc_ge : s + 3 ≤ b3 + b2 + b1) (hbc_le : b3 + b2 + b1 + 6 ≤ d)
    (hcc_ge : s + 3 ≤ c3 + c2) (hcc_le : c3 + c2 + 6 ≤ d)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hin3D : (c3 - 2 ≤ 7 ∧ c2 ≤ 9) ∨ (c3 - 2 ≤ 5 ∧ c2 ≤ 15) ∨ (8 ≤ c3 - 2 ∧ c2 ≤ 9 ∧ 3 * b1 + 1 ≤ t)) :
    s3dTupleOkN p q t s b3 b2 b1 = true := by
  unfold s3dCheckRangeN at hchk
  have h1 := allNat_true hchk (d - dLo) (by omega)
  dsimp only at h1; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at h1
  rw [show dLo + (d - dLo) = d by omega] at h1
  have h2 := allNat_true h1 b2 (by omega)
  have h3 := allNat_true h2 b3 (by omega)
  rw [nble_false (by omega), cond_false, nble_true (by omega), cond_true,
    show d - 3 * b3 - 2 * b2 = b1 by omega,
    nble_true (by omega), cond_true, nble_true (by omega), cond_true,
    nble_false (by omega), cond_false, show 2 * s + b1 + 2 - b3 = c3 by omega,
    nble_true (by omega), cond_true, nbeq_true (by omega), cond_true,
    show (d - 3 * c3) / 2 = c2 by omega,
    nble_true (by omega), cond_true, nble_true (by omega), cond_true, nble_true (by omega), cond_true] at h3
  by_cases hc29 : c2 ≤ 9
  · rw [nble_true hc29, cond_true] at h3
    have h4 := allNat_true h3 p (by omega)
    rw [nble_true hp2, cond_true] at h4
    have h5 := allNat_true h4 q (by omega)
    rw [nble_true hpq, cond_true, show cond (Nat.beq p 2) (Nat.beq q 2) false = false by
      rw [nbeq_false (a := q) (b := 2) (by omega)]; cases Nat.beq p 2 <;> rfl, cond_false,
      show d - s - p - q = t by omega, nble_true hqt, cond_true] at h5
    by_cases hC3 : c3 - 2 ≤ 7
    · rw [nble_true hC3, cond_true] at h5; exact h5
    · have ht3 : 3 * b1 + 1 ≤ t := by rcases hin3D with h | h | h <;> omega
      rw [nble_false hC3, cond_false, nble_true ht3, cond_true] at h5; exact h5
  · have hC3 : c3 - 2 ≤ 5 ∧ c2 ≤ 15 := by rcases hin3D with h | h | h <;> omega
    rw [nble_false hc29, cond_false, nble_true hC3.1, cond_true, nble_true hC3.2, cond_true] at h3
    have h4 := allNat_true h3 p (by omega)
    rw [nble_true hp2, cond_true] at h4
    have h5 := allNat_true h4 q (by omega)
    rw [nble_true hpq, cond_true, show cond (Nat.beq p 2) (Nat.beq q 2) false = false by
      rw [nbeq_false (a := q) (b := 2) (by omega)]; cases Nat.beq p 2 <;> rfl, cond_false,
      show d - s - p - q = t by omega, nble_true hqt, cond_true] at h5
    exact h5

private lemma s3dCheck_1a : s3dCheckRangeN 1 10 26 = true := by decide +kernel

private lemma s3dCheck_1b : s3dCheckRangeN 1 36 16 = true := by decide +kernel

private lemma s3dCheck_2a : s3dCheckRangeN 2 10 26 = true := by decide +kernel

private lemma s3dCheck_2b : s3dCheckRangeN 2 36 16 = true := by decide +kernel

private lemma s3dCheck_3a : s3dCheckRangeN 3 10 26 = true := by decide +kernel

private lemma s3dCheck_3b : s3dCheckRangeN 3 36 16 = true := by decide +kernel

private lemma s3dTupleOk_sound {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hs1 : 1 ≤ s) (_hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hok : s3dTupleOk p q t s b3 b2 b1 = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb3_ge2 : 2 ≤ b3 := by omega
  have hc3_ge2 : 2 ≤ c3 := by omega
  set offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)] with hoffs_def
  set splits : List (ℕ × ℕ × ℕ) :=
    (List.range (s + 1)).flatMap (fun s1 => (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)) with hsplits_def
  have hoffs_mem : ∀ o ∈ offs, o.1 ≤ 1 ∧ o.2.1 ≤ 1 ∧ o.2.2 ≤ 1 ∧ o.1 + o.2.1 + o.2.2 = b2 := by
    intro o ho; rw [hoffs_def] at ho
    split_ifs at ho with hb0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; dsimp only; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl <;> (dsimp only; omega)
  have hsp_mem : ∀ sp ∈ splits, sp.1 + sp.2.1 + sp.2.2 = s := by
    intro sp hsp; rw [hsplits_def] at hsp
    rw [List.mem_flatMap] at hsp; rcases hsp with ⟨s1, hs1m, hs3m⟩
    rw [List.mem_map] at hs3m; rcases hs3m with ⟨s3, hs3r, rfl⟩
    rw [List.mem_range] at hs1m hs3r; dsimp; omega
  unfold s3dTupleOk at hok
  dsimp only at hok
  rw [← hoffs_def, ← hsplits_def] at hok
  split_ifs at hok with h1 h2
  · rw [List.any_eq_true] at h1; rcases h1 with ⟨perm, hpm, h1⟩
    rw [List.any_eq_true] at h1; rcases h1 with ⟨mode, hmm, h1⟩
    rw [List.any_eq_true] at h1; rcases h1 with ⟨sp, hspm, h1⟩
    rw [List.any_eq_true] at h1; rcases h1 with ⟨o, hom, h1⟩
    have ho_b := hoffs_mem o hom
    have hsp_s := hsp_mem sp hspm
    have hmode_c : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by simp at hmm; omega
    have hf_ge : 2 ≤ perm.1 ∧ 3 ≤ perm.2.1 ∧ 2 ≤ perm.2.2 := by
      by_contra hbad; push Not at hbad; unfold ch3DirectOk at h1
      rw [if_pos (by omega)] at h1; cases h1
    simp at hpm; rcases hpm with rfl | rfl
    · dsimp only at hf_ge h1
      rcases ch3DirectOk_sound hmode_c ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
        (by omega) hsp_s (by omega) (by omega) (by omega) h1 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy, show b3 - 2 + 2 = b3 by omega], by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩
    · dsimp only at hf_ge h1
      rcases ch3DirectOk_sound hmode_c ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
        (by omega) hsp_s (by omega) (by omega) (by omega) h1 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 2 + 2 = b3 by omega],
        by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩
  · rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
    rcases h2 with ⟨hb3_ge3, perm, hpm, h2⟩
    rw [List.any_eq_true] at h2; rcases h2 with ⟨dm, hdmm, h2⟩
    rw [List.any_eq_true] at h2; rcases h2 with ⟨sp, hspm, h2⟩
    rw [List.any_eq_true] at h2; rcases h2 with ⟨o, hom, h2⟩
    have ho_b := hoffs_mem o hom; have hsp_s := hsp_mem sp hspm
    have hdm_c : dm = 0 ∨ dm = 1 := by simp at hdmm; omega
    have hf_ge : 4 ≤ perm.1 ∧ 4 ≤ perm.2.1 ∧ 2 ≤ perm.2.2 := by
      by_contra hbad; push Not at hbad; unfold c4BDirectOk at h2
      rw [if_pos (by omega)] at h2; cases h2
    simp at hpm; rcases hpm with rfl | rfl | rfl
    · dsimp only at hf_ge h2
      rcases c4BDirectOk_sound hdm_c ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 3) (B2 := b2) (B1 := b1) (C3 := c3 - 1) (C2 := c2 - 2)
        (by omega) hsp_s (by omega) (by omega) (by omega) h2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy, show b3 - 3 + 3 = b3 by omega],
        by rw [hfz, show c3 - 1 + 1 = c3 by omega, show c2 - 2 + 2 = c2 by omega], hxyz, htr⟩
    · dsimp only at hf_ge h2
      rcases c4BDirectOk_sound hdm_c ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 3) (B2 := b2) (B1 := b1) (C3 := c3 - 1) (C2 := c2 - 2)
        (by omega) hsp_s (by omega) (by omega) (by omega) h2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy, show b3 - 3 + 3 = b3 by omega],
        by rw [hfz, show c3 - 1 + 1 = c3 by omega, show c2 - 2 + 2 = c2 by omega], hxyz, htr⟩
    · dsimp only at hf_ge h2
      rcases c4BDirectOk_sound hdm_c ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 3) (B2 := b2) (B1 := b1) (C3 := c3 - 1) (C2 := c2 - 2)
        (by omega) hsp_s (by omega) (by omega) (by omega) h2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 3 + 3 = b3 by omega],
        by rw [hfz, show c3 - 1 + 1 = c3 by omega, show c2 - 2 + 2 = c2 by omega], hxyz, htr⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.any_eq_true] at hok
    rcases hok with ⟨⟨hb3_ge3, _⟩, perm, hpm, h3⟩
    rw [List.any_eq_true] at h3; rcases h3 with ⟨sp, hspm, h3⟩
    rw [List.any_eq_true] at h3; rcases h3 with ⟨o, hom, h3⟩
    have ho_b := hoffs_mem o hom; have hsp_s := hsp_mem sp hspm
    have hf_ge : 4 ≤ perm.1 ∧ 5 ≤ perm.2.1 ∧ 2 ≤ perm.2.2 := by
      by_contra hbad; push Not at hbad; unfold c432DirectOk at h3
      rw [if_pos (by omega)] at h3; cases h3
    simp at hpm; rcases hpm with rfl | rfl | rfl
    · dsimp only at hf_ge h3
      rcases c432DirectOk_sound ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 3) (B2 := b2) (B1 := b1 - 1) (C3 := c3 - 2) (C2 := c2 - 1)
        (by omega) hsp_s (by omega) (by omega) (by omega) h3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy, show b3 - 3 + 3 = b3 by omega, show b1 - 1 + 1 = b1 by omega],
        by rw [hfz, show c3 - 2 + 2 = c3 by omega, show c2 - 1 + 1 = c2 by omega], hxyz, htr⟩
    · dsimp only at hf_ge h3
      rcases c432DirectOk_sound ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 3) (B2 := b2) (B1 := b1 - 1) (C3 := c3 - 2) (C2 := c2 - 1)
        (by omega) hsp_s (by omega) (by omega) (by omega) h3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy, show b3 - 3 + 3 = b3 by omega, show b1 - 1 + 1 = b1 by omega],
        by rw [hfz, show c3 - 2 + 2 = c3 by omega, show c2 - 1 + 1 = c2 by omega], hxyz, htr⟩
    · dsimp only at hf_ge h3
      rcases c432DirectOk_sound ho_b.1 ho_b.2.1 ho_b.2.2.1
        (d := d) (s := s) (B3 := b3 - 3) (B2 := b2) (B1 := b1 - 1) (C3 := c3 - 2) (C2 := c2 - 1)
        (by omega) hsp_s (by omega) (by omega) (by omega) h3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 3 + 3 = b3 by omega, show b1 - 1 + 1 = b1 by omega],
        by rw [hfz, show c3 - 2 + 2 = c3 by omega, show c2 - 1 + 1 = c2 by omega], hxyz, htr⟩

private lemma realizable_h1_3D {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hd10 : 10 ≤ d) (hd51 : d ≤ 51) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hbc_ge : s + 3 ≤ b3 + b2 + b1) (hbc_le : b3 + b2 + b1 + 6 ≤ d)
    (hcc_ge : s + 3 ≤ c3 + c2) (hcc_le : c3 + c2 + 6 ≤ d)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hin3D : (c3 - 2 ≤ 7 ∧ c2 ≤ 9) ∨ (c3 - 2 ≤ 5 ∧ c2 ≤ 15) ∨ (8 ≤ c3 - 2 ∧ c2 ≤ 9 ∧ 3 * b1 + 1 ≤ t)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hchk : ∃ dLo len, dLo ≤ d ∧ d < dLo + len ∧ s3dCheckRangeN s dLo len = true := by
    by_cases h35 : d ≤ 35
    · rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
      · exact ⟨10, 26, hd10, by omega, s3dCheck_1a⟩
      · exact ⟨10, 26, hd10, by omega, s3dCheck_2a⟩
      · exact ⟨10, 26, hd10, by omega, s3dCheck_3a⟩
    · rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
      · exact ⟨36, 16, by omega, by omega, s3dCheck_1b⟩
      · exact ⟨36, 16, by omega, by omega, s3dCheck_2b⟩
      · exact ⟨36, 16, by omega, by omega, s3dCheck_3b⟩
  rcases hchk with ⟨dLo, len, hdLo, hdHi, hchk⟩
  have h5 := s3dTupleOkN_to_orig (by omega) hb2
    (s3dCheckRangeN_at hchk hdLo hdHi hp2 hpq hqt hq3 hb3_gt hb2 hb1 hc3_gt hc2
      hbc_ge hbc_le hcc_ge hcc_le hd_a hd_b hd_c hbc3 hin3D)
  exact s3dTupleOk_sound hs1 hb3_gt hb2 hb1 hc3_gt hc2 hd_a hd_b hd_c hbc3 h5

/-- Universal single-bin lower bound `binRp >= min((2N+A-u-5)/3, (N+u-E+B1-3)/2)` when `L <= R`. -/
private lemma binRp_min_R1_R3 {N A E mn mx B3 B1 o u : ℤ}
    (hN : 0 ≤ N) (hu : 0 ≤ u)
    (hAE : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N))
    (hLR : binLp N A E mn B3 o u ≤ binRp N A E mx B1 o u) :
    2 * N + A - u - 5 ≤ 3 * binRp N A E mx B1 o u ∨
    N + u - E + B1 - 3 ≤ 2 * binRp N A E mx B1 o u := by
  have hraw := (binLp_le_binRp_iff.mp hLR).1
  simp only [binRp, binL, binR] at hraw ⊢
  rcases hAE with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    (split_ifs <;> omega)

private lemma binLp_le_binRp_of_strict {N A E mn mx B3 B1 o u : ℤ}
    (hL0 : mn + 1 ≤ mx) (hL01 : mn + 1 ≤ (2 * N + A - u) / 3)
    (hL02 : mn + 1 ≤ N + u - E) (hL03 : mn + 1 ≤ (N + u - E + B1) / 2)
    (hL10 : (N + A - u + 1) / 2 + 1 ≤ mx) (hL11 : (N + A - u + 1) / 2 + 1 ≤ (2 * N + A - u) / 3)
    (hL12 : (N + A - u + 1) / 2 + 1 ≤ N + u - E) (hL13 : (N + A - u + 1) / 2 + 1 ≤ (N + u - E + B1) / 2)
    (hL20 : (N + u - E + 2) / 3 + 1 ≤ mx) (hL21 : (N + u - E + 2) / 3 + 1 ≤ (2 * N + A - u) / 3)
    (hL22 : (N + u - E + 2) / 3 + 1 ≤ N + u - E) (hL23 : (N + u - E + 2) / 3 + 1 ≤ (N + u - E + B1) / 2)
    (hL30 : (N + u - E - B3 + 1) / 2 + 1 ≤ mx) (hL31 : (N + u - E - B3 + 1) / 2 + 1 ≤ (2 * N + A - u) / 3)
    (hL32 : (N + u - E - B3 + 1) / 2 + 1 ≤ N + u - E) (hL33 : (N + u - E - B3 + 1) / 2 + 1 ≤ (N + u - E + B1) / 2) :
    binLp N A E mn B3 o u ≤ binRp N A E mx B1 o u := by
  have hst : binL N A E mn B3 u + 1 ≤ binR N A E mx B1 u := by
    simp only [binR]
    repeat apply le_min
    all_goals (apply le_sub_iff_add_le.mp; simp only [binL]; repeat apply max_le)
    all_goals omega
  have hp := binLp_props N A E mn B3 o u
  have hr := binRp_props N A E mx B1 o u
  clear * - hst hp hr; omega

private lemma bin3A_outer_ok {f B3 B1 : ℕ} (hf : 2 ≤ f) (hB3 : 8 ≤ B3) (hB1 : 11 ≤ B1) :
    let d1 : ℤ := if f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 9 then -1 else 1
    let u : ℕ := if f = 5 then 1 else 0
    binLp (f - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) B3 0 u ≤
      binRp (f - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then f - 1 else f - 2) B1 0 u ∧
    2 * binLp (f - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) B3 0 u ≤
      (f - 1 : ℤ) + (if d1 = 1 then 1 else 0) - u + 3 := by
  dsimp only
  by_cases h10 : 10 ≤ f
  · have hnd : ¬(f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 9) := by omega
    have hnf5 : f ≠ 5 := by omega
    rw [if_neg hnd, if_neg hnf5]
    simp only [↓reduceIte, Nat.cast_zero]
    have hLR : binLp (f - 1) 1 0 1 B3 0 0 ≤ binRp (f - 1) 1 0 (f - 1) B1 0 0 :=
      binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    have hL : binL (f - 1) 1 0 1 B3 0 ≤ ((f : ℤ) + 1) / 2 := by
      simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hp := binLp_props (f - 1) 1 0 1 B3 0 0
    exact ⟨hLR, by clear * - hL hp; omega⟩
  · have hf_cases : f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by omega
    rcases hf_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
      have ht : binLp 1 1 0 1 B3 0 0 ≤ 1 ∧ 1 ≤ binRp 1 1 0 1 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 2 0 1 0 B3 0 0 ≤ 1 ∧ 1 ≤ binRp 2 0 1 1 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 3 0 1 0 B3 0 0 ≤ 2 ∧ 2 ≤ binRp 3 0 1 2 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 4 0 1 0 B3 0 1 ≤ 2 ∧ 2 ≤ binRp 4 0 1 3 B1 0 1 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 5 1 0 1 B3 0 0 ≤ 3 ∧ 3 ≤ binRp 5 1 0 5 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 6 1 0 1 B3 0 0 ≤ 4 ∧ 4 ≤ binRp 6 1 0 6 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 7 1 0 1 B3 0 0 ≤ 5 ∧ 5 ≤ binRp 7 1 0 7 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩
    · norm_num
      have ht : binLp 8 0 1 0 B3 0 0 ≤ 5 ∧ 5 ≤ binRp 8 0 1 7 B1 0 0 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨le_trans ht.1 ht.2, by clear * - ht; omega⟩

private lemma bin3A_mid_ok {t B3 B1 b2 u : ℕ} {d2 : ℤ}
    (ht : 14 ≤ t) (hB3 : 8 ≤ B3) (hB1 : 11 ≤ B1) (hb2 : b2 ≤ 1) (hu : u ≤ 3)
    (ht16 : 16 ≤ t ∨ u ≤ 1) (ht17 : b2 = 1 → u = 3 → 17 ≤ t) (ht18 : b2 = 1 → u = 3 → d2 = -2 → 18 ≤ t)
    (hd2 : d2 = -2 ∨ d2 = 0 ∨ d2 = 2) :
    binLp (t - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) B3 b2 u ≤
      binRp (t - 3) (d2 / 2) (-(d2 / 2)) ((t - 3) - (if d2 = -2 then 1 else 0)) B1 b2 u ∧
    2 * binLp (t - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) B3 b2 u ≤
      (t - 3 : ℤ) + d2 / 2 - u + 3 := by
  rcases hd2 with rfl | rfl | rfl
  · norm_num
    have hLR : binLp (t - 3) (-1) 1 0 B3 b2 u ≤ binRp (t - 3) (-1) 1 ((t - 3) - 1) B1 b2 u :=
      binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    refine ⟨hLR, ?_⟩
    by_cases hsp : t = 17 ∧ u = 3
    · rcases hsp with ⟨rfl, rfl⟩
      have hb2_0 : b2 = 0 := by by_contra h; have := ht18 (by omega) rfl rfl; omega
      subst hb2_0; norm_num
      have hT : binLp 14 (-1) 1 0 B3 0 3 ≤ 6 ∧ 6 ≤ binRp 14 (-1) 1 13 B1 0 3 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      clear * - hT; omega
    · have hL : binL (t - 3) (-1) 1 0 B3 u ≤ ((t : ℤ) - 3 + (-1) - u + 1) / 2 := by
        simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hp := binLp_props (t - 3) (-1) 1 0 B3 b2 u
      clear * - hL hp; omega
  · norm_num
    have hLR : binLp (t - 3) 0 0 0 B3 b2 u ≤ binRp (t - 3) 0 0 (t - 3) B1 b2 u :=
      binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    refine ⟨hLR, ?_⟩
    by_cases hsp : t = 16 ∧ u = 3
    · rcases hsp with ⟨rfl, rfl⟩
      have hb2_0 : b2 = 0 := by by_contra h; have := ht17 (by omega) rfl; omega
      subst hb2_0; norm_num
      have hT : binLp 13 0 0 0 B3 0 3 ≤ 6 ∧ 6 ≤ binRp 13 0 0 13 B1 0 3 :=
        binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      clear * - hT; omega
    · have hL : binL (t - 3) 0 0 0 B3 u ≤ ((t : ℤ) - 3 + 0 - u + 1) / 2 := by
        simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hp := binLp_props (t - 3) 0 0 0 B3 b2 u
      clear * - hL hp; omega
  · norm_num
    have hLR : binLp (t - 3) 1 (-1) 1 B3 b2 u ≤ binRp (t - 3) 1 (-1) (t - 3) B1 b2 u :=
      binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    have hL : binL (t - 3) 1 (-1) 1 B3 u ≤ ((t : ℤ) - 3 + 1 - u + 1) / 2 := by
      simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hp := binLp_props (t - 3) 1 (-1) 1 B3 b2 u
    exact ⟨hLR, by clear * - hL hp; omega⟩

private lemma del3_sum_AE {d1 d2 d3 : ℤ}
    (hd1 : d1 = 1 ∨ d1 = -1) (hd3 : d3 = 1 ∨ d3 = -1) (hd2 : d1 + d2 + d3 = 0) :
    (if d1 = 1 then (1 : ℤ) else 0) + d2 / 2 + (if d3 = 1 then (1 : ℤ) else 0) = 1 ∧
    (if d1 = 1 then (0 : ℤ) else 1) + (-(d2 / 2)) + (if d3 = 1 then (0 : ℤ) else 1) = 1 ∧
    -1 ≤ d2 / 2 ∧ d2 / 2 ≤ 1 ∧
    0 ≤ (if d1 = 1 then (1 : ℤ) else 0) ∧ (if d1 = 1 then (1 : ℤ) else 0) ≤ 1 ∧
    0 ≤ (if d3 = 1 then (1 : ℤ) else 0) ∧ (if d3 = 1 then (1 : ℤ) else 0) ≤ 1 ∧
    (if d1 = 1 then (0 : ℤ) else 1) = 1 - (if d1 = 1 then (1 : ℤ) else 0) ∧
    (if d3 = 1 then (0 : ℤ) else 1) = 1 - (if d3 = 1 then (1 : ℤ) else 0) := by
  rcases hd1 with rfl | rfl <;> rcases hd3 with rfl | rfl
  · have : d2 = -2 := by omega
    subst this; norm_num
  · have : d2 = 0 := by omega
    subst this; norm_num
  · have : d2 = 0 := by omega
    subst this; norm_num
  · have : d2 = 2 := by omega
    subst this; norm_num

private lemma add3_mod2_eq {x1 x2 x3 y1 y2 y3 z : ℤ}
    (h1 : x1 % 2 = y1 % 2) (h2 : x2 % 2 = y2 % 2) (h3 : x3 % 2 = y3 % 2)
    (hsum : (y1 + y2 + y3 - z) % 2 = 0) : (x1 + x2 + x3) % 2 = z % 2 := by
  have h12 : (x1 + x2) % 2 = (y1 + y2) % 2 := by omega
  have h123 : (x1 + x2 + x3) % 2 = (y1 + y2 + y3) % 2 := by omega
  omega

private lemma le_of_mul6_sub11_par {N S : ℤ}
    (h6 : 6 * N - 11 ≤ 6 * S) (hpar : S % 2 = N % 2) : N ≤ S := by omega

private lemma le_of_mul3_sub5_par {N S : ℤ}
    (h3 : 3 * N - 5 ≤ 3 * S) (hpar : S % 2 = N % 2) : N ≤ S := by omega

private lemma le_of_mul2_add3_par {S N : ℤ}
    (h2 : 2 * S ≤ 2 * N + 3) (hpar : S % 2 = N % 2) : S ≤ N := by omega

private lemma fr_3A_arith {p q t s b3 b2 b1 c3 c2 s1 s2 s3 : ℕ}
    {A1 E1 A2 E2 A3 E3 R1 R2 R3 : ℤ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (ht14 : 14 ≤ t) (hs3 : s ≤ 3) (hb2 : b2 ≤ 1)
    (hc3_ge : 8 ≤ c3) (hc2_ge : 10 ≤ c2) (hB1_ge : 11 ≤ b1) (hB3_ge : 8 ≤ b3 - 2)
    (hd_a : p + q + t + s = 3 * b3 + 2 * b2 + b1)
    (hd_c : 3 * c3 + 2 * c2 = 3 * b3 + 2 * b2 + b1)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) (hs_sum : s1 + s2 + s3 = s)
    (hA : A1 + A2 + A3 = 1) (hE : E1 + E2 + E3 = 1)
    (hA1_lo : 0 ≤ A1) (hA1_hi : A1 ≤ 1) (hA2_lo : -1 ≤ A2) (hA2_hi : A2 ≤ 1) (hA3_lo : 0 ≤ A3) (hA3_hi : A3 ≤ 1)
    (hE1 : E1 = 1 - A1) (hE2 : E2 = -A2) (_hE3 : E3 = 1 - A3)
    (hp1 : R1 % 2 = ((p : ℤ) - 1 + s1 + E1 + 0) % 2)
    (hp2' : R2 % 2 = ((t : ℤ) - 3 + s2 + E2 + b2) % 2)
    (hp3 : R3 % 2 = ((q : ℤ) - 1 + s3 + E3 + 0) % 2)
    (hr1 : 2 * ((p : ℤ) - 1) + A1 - s1 - 5 ≤ 3 * R1 ∨ (p : ℤ) - 1 + s1 - E1 + b1 - 3 ≤ 2 * R1)
    (hr2 : 2 * ((t : ℤ) - 3) + A2 - s2 - 5 ≤ 3 * R2 ∨ (t : ℤ) - 3 + s2 - E2 + b1 - 3 ≤ 2 * R2)
    (hr3 : 2 * ((q : ℤ) - 1) + A3 - s3 - 5 ≤ 3 * R3 ∨ (q : ℤ) - 1 + s3 - E3 + b1 - 3 ≤ 2 * R3) :
    ((b3 - 2 : ℕ) + b2 + b1 : ℤ) ≤ R1 + R2 + R3 := by
  have hpar : (R1 + R2 + R3) % 2 = ((b3 - 2 : ℕ) + b2 + b1 : ℤ) % 2 :=
    add3_mod2_eq hp1 hp2' hp3 (by clear * - hE hs_sum hd_a hB3_ge; omega)
  apply le_of_mul6_sub11_par _ hpar
  rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2 <;> rcases hr3 with hr3 | hr3 <;>
    (clear * - hr1 hr2 hr3 hA hE hA1_lo hA1_hi hA2_lo hA2_hi hA3_lo hA3_hi hE1 hE2 hs_sum hs3 hp2 hq3 ht14 hc3_ge hc2_ge hB1_ge hB3_ge hb2 hd_a hd_c hbc3; omega)

private lemma fl_3A_arith {p q t s b3 b2 b1 c3 c2 s1 s2 s3 : ℕ}
    {A1 E1 A2 E2 A3 E3 L1 L2 L3 : ℤ}
    (hc3_ge : 8 ≤ c3) (hB3_ge : 8 ≤ b3 - 2)
    (hd_a : p + q + t + s = 3 * b3 + 2 * b2 + b1)
    (hd_c : 3 * c3 + 2 * c2 = 3 * b3 + 2 * b2 + b1)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) (hs_sum : s1 + s2 + s3 = s)
    (hA : A1 + A2 + A3 = 1) (hE : E1 + E2 + E3 = 1)
    (hp1 : L1 % 2 = ((p : ℤ) - 1 + s1 + E1 + 0) % 2)
    (hp2' : L2 % 2 = ((t : ℤ) - 3 + s2 + E2 + b2) % 2)
    (hp3 : L3 % 2 = ((q : ℤ) - 1 + s3 + E3 + 0) % 2)
    (h1b : 2 * L1 ≤ (p : ℤ) - 1 + A1 - s1 + 3)
    (h2b : 2 * L2 ≤ (t : ℤ) - 3 + A2 - s2 + 3)
    (h3b : 2 * L3 ≤ (q : ℤ) - 1 + A3 - s3 + 3) :
    L1 + L2 + L3 ≤ ((b3 - 2 : ℕ) + b2 + b1 : ℤ) := by
  have hpar : (L1 + L2 + L3) % 2 = ((b3 - 2 : ℕ) + b2 + b1 : ℤ) % 2 :=
    add3_mod2_eq hp1 hp2' hp3 (by clear * - hE hs_sum hd_a hB3_ge; omega)
  apply le_of_mul2_add3_par _ hpar
  clear * - h1b h2b h3b hA hs_sum hc3_ge hB3_ge hd_a hd_c hbc3; omega

private lemma close_3A_small {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 : ℕ} {d1 d2 d3 : ℤ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (ht14 : 14 ≤ t) (hs3 : s ≤ 3) (hb2 : b2 ≤ 1)
    (hc3_ge : 8 ≤ c3) (hc2_ge : 10 ≤ c2) (hB1_ge : 11 ≤ b1) (hB3_ge : 8 ≤ b3 - 2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hs_sum : s1 + s2 + s3 = s) (hd1 : d1 = 1 ∨ d1 = -1) (hd3 : d3 = 1 ∨ d3 = -1) (hd2 : d1 + d2 + d3 = 0)
    (h1_all : binLp (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s1 ≤
      binRp (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then p - 1 else p - 2) b1 0 s1 ∧
      2 * binLp (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s1 ≤
        (p - 1 : ℤ) + (if d1 = 1 then 1 else 0) - s1 + 3)
    (h2_all : binLp (t - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) b2 s2 ≤
      binRp (t - 3) (d2 / 2) (-(d2 / 2)) ((t - 3) - (if d2 = -2 then 1 else 0)) b1 b2 s2 ∧
      2 * binLp (t - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) b2 s2 ≤
        (t - 3 : ℤ) + d2 / 2 - s2 + 3)
    (h3_all : binLp (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s3 ≤
      binRp (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then q - 1 else q - 2) b1 0 s3 ∧
      2 * binLp (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s3 ≤
        (q - 1 : ℤ) + (if d3 = 1 then 1 else 0) - s3 + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd2_cases : d2 = -2 ∨ d2 = 0 ∨ d2 = 2 := by clear * - hd1 hd3 hd2; omega
  have hAE_all := del3_sum_AE hd1 hd3 hd2
  have hA_sum := hAE_all.1
  have hE_sum := hAE_all.2.1
  have hFL : binLp (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s1 +
      binLp (t - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) b2 s2 +
      binLp (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s3 ≤
      ((b3 - 2 : ℕ) + b2 + b1 : ℤ) := by
    have hlp1 := (binLp_props (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s1).2.2
    have hlp2 := (binLp_props (t - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) b2 s2).2.2
    have hlp3 := (binLp_props (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) 0 s3).2.2
    exact fl_3A_arith hc3_ge hB3_ge (hd_a.trans hd_b.symm) (hd_c.trans hd_b.symm) hbc3 hs_sum hA_sum hE_sum
      hlp1 hlp2 hlp3 h1_all.2 h2_all.2 h3_all.2
  have hFR : ((b3 - 2 : ℕ) + b2 + b1 : ℤ) ≤
      binRp (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then p - 1 else p - 2) b1 0 s1 +
      binRp (t - 3) (d2 / 2) (-(d2 / 2)) ((t - 3) - (if d2 = -2 then 1 else 0)) b1 b2 s2 +
      binRp (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then q - 1 else q - 2) b1 0 s3 := by
    have hAE1 : ((if d1 = 1 then (1 : ℤ) else 0) = 1 ∧ (if d1 = 1 then (0 : ℤ) else 1) = 0 ∧
          (if d1 = 1 then (1 : ℤ) else 0) = 1 ∧ (if d1 = 1 then (p : ℤ) - 1 else (p : ℤ) - 2) = (p : ℤ) - 1) ∨
        ((if d1 = 1 then (1 : ℤ) else 0) = 0 ∧ (if d1 = 1 then (0 : ℤ) else 1) = 1 ∧
          (if d1 = 1 then (1 : ℤ) else 0) = 0 ∧ (if d1 = 1 then (p : ℤ) - 1 else (p : ℤ) - 2) = ((p : ℤ) - 1) - 1) := by
      rcases hd1 with rfl | rfl
      · left; simp
      · right; simp; omega
    have hAE3 : ((if d3 = 1 then (1 : ℤ) else 0) = 1 ∧ (if d3 = 1 then (0 : ℤ) else 1) = 0 ∧
          (if d3 = 1 then (1 : ℤ) else 0) = 1 ∧ (if d3 = 1 then (q : ℤ) - 1 else (q : ℤ) - 2) = (q : ℤ) - 1) ∨
        ((if d3 = 1 then (1 : ℤ) else 0) = 0 ∧ (if d3 = 1 then (0 : ℤ) else 1) = 1 ∧
          (if d3 = 1 then (1 : ℤ) else 0) = 0 ∧ (if d3 = 1 then (q : ℤ) - 1 else (q : ℤ) - 2) = ((q : ℤ) - 1) - 1) := by
      rcases hd3 with rfl | rfl
      · left; simp
      · right; simp; omega
    have hAE2 : (d2 / 2 = -1 ∧ -(d2 / 2) = 1 ∧ (if d2 = 2 then (1 : ℤ) else 0) = 0 ∧
          ((t : ℤ) - 3) - (if d2 = -2 then (1 : ℤ) else 0) = ((t : ℤ) - 3) - 1) ∨
        (d2 / 2 = 0 ∧ -(d2 / 2) = 0 ∧ (if d2 = 2 then (1 : ℤ) else 0) = 0 ∧
          ((t : ℤ) - 3) - (if d2 = -2 then (1 : ℤ) else 0) = (t : ℤ) - 3) ∨
        (d2 / 2 = 1 ∧ -(d2 / 2) = -1 ∧ (if d2 = 2 then (1 : ℤ) else 0) = 1 ∧
          ((t : ℤ) - 3) - (if d2 = -2 then (1 : ℤ) else 0) = (t : ℤ) - 3) := by
      rcases hd2_cases with rfl | rfl | rfl
      · left; norm_num
      · right; left; norm_num
      · right; right; norm_num
    have hr1 := binRp_min_R1_R3 (by omega) (Int.natCast_nonneg s1)
      (by rcases hAE1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) h1_all.1
    have hr2 := binRp_min_R1_R3 (by omega) (Int.natCast_nonneg s2)
      (by rcases hAE2 with h | h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))) h2_all.1
    have hr3 := binRp_min_R1_R3 (by omega) (Int.natCast_nonneg s3)
      (by rcases hAE3 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) h3_all.1
    have hrp1 := (binRp_props (p - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then p - 1 else p - 2) b1 0 s1).2.2
    have hrp2 := (binRp_props (t - 3) (d2 / 2) (-(d2 / 2)) ((t - 3) - (if d2 = -2 then 1 else 0)) b1 b2 s2).2.2
    have hrp3 := (binRp_props (q - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then q - 1 else q - 2) b1 0 s3).2.2
    exact fr_3A_arith hp2 hq3 ht14 hs3 hb2 hc3_ge hc2_ge hB1_ge hB3_ge (hd_a.trans hd_b.symm) (hd_c.trans hd_b.symm) hbc3 hs_sum
      hA_sum hE_sum
      hAE_all.2.2.2.2.1 hAE_all.2.2.2.2.2.1 hAE_all.2.2.1 hAE_all.2.2.2.1
      hAE_all.2.2.2.2.2.2.1 hAE_all.2.2.2.2.2.2.2.1
      hAE_all.2.2.2.2.2.2.2.2.1 rfl hAE_all.2.2.2.2.2.2.2.2.2
      hrp1 hrp2 hrp3 hr1 hr2 hr3
  rcases chain3_of_3bin_bounds_b2_01 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2) (s1 := s1) (s2 := s2) (s3 := s3)
    (del1 := d1) (del2 := d2) (del3 := d3) (o1 := 0) (o2 := b2) (o3 := 0)
    hd1 hd3 hd2 (Or.inl rfl) (by omega) (Or.inl rfl) (by omega)
    hp2 (by omega) (by omega) (by omega) hs_sum (by omega) (by omega) (by omega)
    h1_all.1 h2_all.1 h3_all.1 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
    by rw [hfy, show b3 - 2 + 2 = b3 by omega], by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩

-- =====================================================================
-- Case 3A (`s in {1, 2, 3}`, `6 <= C3`, `10 <= c2`)
-- =====================================================================

private lemma realizable_h1_3A {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb2 : b2 ≤ 1)
    (hc3_ge : 8 ≤ c3) (hc2_ge : 10 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd44 : 44 ≤ d := by omega
  have hB1_ge : 11 ≤ b1 := by omega
  have hB3_ge : 8 ≤ b3 - 2 := by omega
  have ht14 : 14 ≤ t := by omega
  by_cases h551 : p = 5 ∧ q = 5 ∧ s = 1
  · rcases h551 with ⟨rfl, rfl, rfl⟩
    have ht33 : 33 ≤ t := by omega
    have h1 : binLp ((5 : ℕ) - 2) 0 1 0 (b3 - 3 : ℕ) 0 (0 : ℕ) ≤ 2 ∧
        2 ≤ binRp ((5 : ℕ) - 2) 0 1 (((5 : ℕ) - 2) - 1) b1 0 (0 : ℕ) :=
      binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 : binLp ((5 : ℕ) - 1) 0 1 0 (b3 - 3 : ℕ) 0 (1 : ℕ) ≤ 2 ∧
        2 ≤ binRp ((5 : ℕ) - 1) 0 1 ((5 : ℕ) - 2) b1 0 (1 : ℕ) :=
      binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 : binLp (t - 4) 0 0 0 (b3 - 3 : ℕ) b2 (0 : ℕ) ≤ binRp (t - 4) 0 0 (t - 4) b1 b2 (0 : ℕ) :=
      binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    have hFL : binLp ((5 : ℕ) - 2) 0 1 0 (b3 - 3 : ℕ) 0 (0 : ℕ) +
        binLp (t - 4) 0 0 0 (b3 - 3 : ℕ) b2 (0 : ℕ) +
        binLp ((5 : ℕ) - 1) 0 1 0 (b3 - 3 : ℕ) 0 (1 : ℕ) ≤ ((b3 - 3 : ℕ) + b2 + b1 : ℤ) := by
      have hL2 : binL (t - 4) 0 0 0 (b3 - 3 : ℕ) (0 : ℕ) ≤ ((t : ℤ) - 3) / 2 := by
        simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hp2' := binLp_props (t - 4) 0 0 0 (b3 - 3 : ℕ) b2 (0 : ℕ)
      clear * - h1 h3 hL2 hp2' ht33 hb2 hc3_ge hd_a hd_b hd_c hbc3; omega
    have hFR : ((b3 - 3 : ℕ) + b2 + b1 : ℤ) ≤
        binRp ((5 : ℕ) - 2) 0 1 (((5 : ℕ) - 2) - 1) b1 0 (0 : ℕ) +
        binRp (t - 4) 0 0 (t - 4) b1 b2 (0 : ℕ) +
        binRp ((5 : ℕ) - 1) 0 1 ((5 : ℕ) - 2) b1 0 (1 : ℕ) := by
      have hr2 := binRp_min_R1_R3 (N := (t : ℤ) - 4) (A := 0) (E := 0) (mn := 0) (mx := (t : ℤ) - 4)
        (B3 := (b3 - 3 : ℕ)) (B1 := b1) (o := b2) (u := (0 : ℕ)) (by omega) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) h2
      rcases hr2 with hr2 | hr2 <;>
        (clear * - h1 h3 hr2 ht33 hb2 hc3_ge hc2_ge hB1_ge hB3_ge hd_a hd_b hd_c hbc3; omega)
    have hz0 : (0 : ℤ) / 2 = 0 := by decide
    have hne2 : (0 : ℤ) ≠ -2 := by decide
    have hne1 : (-1 : ℤ) ≠ 1 := by decide
    rcases c4B_of_3bin_bounds_b2_01 (d := d) (fa := 5) (fb := t) (fc := 5) (s := 1)
      (B3 := b3 - 3) (B2 := b2) (B1 := b1) (C3 := c3 - 1) (C2 := c2 - 2) (sA := 0) (sB := 0) (sC := 1)
      (delB := 0) (delC := -1) (o1 := 0) (o2 := b2) (o3 := 0)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) (by omega) (Or.inl rfl) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (le_trans h1.1 h1.2)
      (by simp only [hz0, neg_zero, hne2, ↓reduceIte, sub_zero]; exact h2)
      (by simp only [hne1, ↓reduceIte]; exact le_trans h3.1 h3.2)
      (by simp only [hz0, neg_zero, hne1, ↓reduceIte]; exact hFL)
      (by simp only [hz0, neg_zero, hne2, hne1, ↓reduceIte, sub_zero]; exact hFR) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
      by rw [hfy, show b3 - 3 + 3 = b3 by omega],
      by rw [hfz, show c3 - 1 + 1 = c3 by omega, show c2 - 2 + 2 = c2 by omega], hxyz, htr⟩
  · by_cases hbig : 10 ≤ p ∧ 10 ≤ q ∧ 2 ≤ s
    · rcases hbig with ⟨hp10, hq10, hs2⟩
      have h1 : binLp (p - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ) ≤ binRp (p - 1) 1 0 (p - 1) b1 0 (1 : ℕ) :=
        binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      have h2 : binLp (t - 3) (-1) 1 0 (b3 - 2 : ℕ) b2 (s - 2 : ℕ) ≤ binRp (t - 3) (-1) 1 ((t - 3) - 1) b1 b2 (s - 2 : ℕ) :=
        binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      have h3 : binLp (q - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ) ≤ binRp (q - 1) 1 0 (q - 1) b1 0 (1 : ℕ) :=
        binLp_le_binRp_of_strict (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      have hFL : binLp (p - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ) +
          binLp (t - 3) (-1) 1 0 (b3 - 2 : ℕ) b2 (s - 2 : ℕ) +
          binLp (q - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ) ≤ ((b3 - 2 : ℕ) + b2 + b1 : ℤ) := by
        have hL1 : binL (p - 1) 1 0 1 (b3 - 2 : ℕ) (1 : ℕ) ≤ ((p : ℤ) - 1 + 1 - 1 + 1) / 2 := by
          simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hL2 : binL (t - 3) (-1) 1 0 (b3 - 2 : ℕ) (s - 2 : ℕ) ≤ ((t : ℤ) - 3 + (-1) - (s - 2 : ℕ) + 1) / 2 := by
          simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hL3 : binL (q - 1) 1 0 1 (b3 - 2 : ℕ) (1 : ℕ) ≤ ((q : ℤ) - 1 + 1 - 1 + 1) / 2 := by
          simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hp1' := binLp_props (p - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ)
        have hp2' := binLp_props (t - 3) (-1) 1 0 (b3 - 2 : ℕ) b2 (s - 2 : ℕ)
        have hp3' := binLp_props (q - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ)
        have hpar : (binLp (p - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ) +
            binLp (t - 3) (-1) 1 0 (b3 - 2 : ℕ) b2 (s - 2 : ℕ) +
            binLp (q - 1) 1 0 1 (b3 - 2 : ℕ) 0 (1 : ℕ)) % 2 = ((b3 - 2 : ℕ) + b2 + b1 : ℤ) % 2 :=
          add3_mod2_eq hp1'.2.2 hp2'.2.2 hp3'.2.2 (by clear * - hs2 hd_a hd_b hB3_ge; omega)
        apply le_of_mul2_add3_par _ hpar
        have hb1 := hp1'.2.1; have hb2' := hp2'.2.1; have hb3 := hp3'.2.1
        clear * - hL1 hL2 hL3 hb1 hb2' hb3 hs2 hs3 hb2 hc3_ge hB3_ge hd_a hd_b hd_c hbc3; omega
      have hFR : ((b3 - 2 : ℕ) + b2 + b1 : ℤ) ≤
          binRp (p - 1) 1 0 (p - 1) b1 0 (1 : ℕ) +
          binRp (t - 3) (-1) 1 ((t - 3) - 1) b1 b2 (s - 2 : ℕ) +
          binRp (q - 1) 1 0 (q - 1) b1 0 (1 : ℕ) := by
        have hr1 := binRp_min_R1_R3 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h1
        have hr2 := binRp_min_R1_R3 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) h2
        have hr3 := binRp_min_R1_R3 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h3
        have hp1' := (binRp_props (p - 1) 1 0 (p - 1) b1 0 (1 : ℕ)).2.2
        have hp2' := (binRp_props (t - 3) (-1) 1 ((t - 3) - 1) b1 b2 (s - 2 : ℕ)).2.2
        have hp3' := (binRp_props (q - 1) 1 0 (q - 1) b1 0 (1 : ℕ)).2.2
        have hsum_par : (binRp (p - 1) 1 0 (p - 1) b1 0 (1 : ℕ) +
            binRp (t - 3) (-1) 1 ((t - 3) - 1) b1 b2 (s - 2 : ℕ) +
            binRp (q - 1) 1 0 (q - 1) b1 0 (1 : ℕ)) % 2 = ((b3 - 2 : ℕ) + b2 + b1 : ℤ) % 2 :=
          add3_mod2_eq hp1' hp2' hp3' (by clear * - hs2 hd_a hd_b hB3_ge; omega)
        apply le_of_mul6_sub11_par _ hsum_par
        rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2 <;> rcases hr3 with hr3 | hr3 <;>
          (clear * - hr1 hr2 hr3 hp10 hq10 ht14 hs2 hs3 hb2 hc3_ge hc2_ge hB1_ge hB3_ge hd_a hd_b hd_c hbc3; omega)
      rcases chain3_mode1_bounds (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
        (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2) (s1 := 1) (s2 := s - 2) (s3 := 1)
        (o1 := 0) (o2 := b2) (o3 := 0) (Or.inl rfl) (by omega) (Or.inl rfl) (by omega)
        hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        h1 h2 h3 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
        by rw [hfy, show b3 - 2 + 2 = b3 by omega], by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩
    · obtain ⟨d1, hd1_def⟩ : ∃ x : ℤ, x = (if p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 9 then -1 else 1) := ⟨_, rfl⟩
      obtain ⟨d3, hd3_def⟩ : ∃ x : ℤ, x = (if q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 9 then -1 else 1) := ⟨_, rfl⟩
      obtain ⟨d2, hd2_def⟩ : ∃ x : ℤ, x = -(d1 + d3) := ⟨_, rfl⟩
      obtain ⟨s1, hs1_def⟩ : ∃ x : ℕ, x = (if p = 5 then 1 else 0) := ⟨_, rfl⟩
      obtain ⟨s3, hs3_def⟩ : ∃ x : ℕ, x = (if q = 5 then 1 else 0) := ⟨_, rfl⟩
      obtain ⟨s2, hs2_def⟩ : ∃ x : ℕ, x = s - s1 - s3 := ⟨_, rfl⟩
      have hd1_c : d1 = 1 ∨ d1 = -1 := by rw [hd1_def]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
      have hd3_c : d3 = 1 ∨ d3 = -1 := by rw [hd3_def]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
      have hd2_sum : d1 + d2 + d3 = 0 := by omega
      have hd2_cases : d2 = -2 ∨ d2 = 0 ∨ d2 = 2 := by clear * - hd1_c hd3_c hd2_sum; omega
      have hs13 : s1 + s3 ≤ s := by
        by_cases hp5 : p = 5 <;> by_cases hq5 : q = 5
        · have hs2 : 2 ≤ s := by clear * - hp5 hq5 h551 hs1; omega
          rw [hs1_def, hs3_def, if_pos hp5, if_pos hq5]; exact hs2
        · rw [hs1_def, hs3_def, if_pos hp5, if_neg hq5]; omega
        · rw [hs1_def, hs3_def, if_neg hp5, if_pos hq5]; omega
        · rw [hs1_def, hs3_def, if_neg hp5, if_neg hq5]; omega
      have hs_sum : s1 + s2 + s3 = s := by clear * - hs13 hs2_def; omega
      have h1_all := bin3A_outer_ok (f := p) (B3 := b3 - 2) (B1 := b1) hp2 hB3_ge hB1_ge
      have h3_all := bin3A_outer_ok (f := q) (B3 := b3 - 2) (B1 := b1) (by omega) hB3_ge hB1_ge
      dsimp only at h1_all h3_all
      rw [← hd1_def, ← hs1_def] at h1_all
      rw [← hd3_def, ← hs3_def] at h3_all
      have ht_ge16_or : 16 ≤ t ∨ s2 ≤ 1 := by
        by_contra h; push Not at h
        have hp9 : p ≤ 9 := by clear * - h hbig hs_sum hpq; omega
        clear * - h hp9 hpq hqt hd_a hd44 hs3; omega
      have ht17_c : b2 = 1 → s2 = 3 → 17 ≤ t := by
        intro hb2_1 hs2_3
        have hs_3 : s = 3 := by clear * - hs2_3 hs3 hs_sum; omega
        have hb3_11 : 11 ≤ b3 := by clear * - hb2_1 hs_3 hd_b hd_c hbc3 hc3_ge hc2_ge; omega
        have hp9 : p ≤ 9 := by clear * - hs2_3 hbig hs_sum hs3 hpq; omega
        clear * - hb2_1 hs_3 hb3_11 hp9 hpq hqt hd_a hd_b hd_c hbc3 hc3_ge hc2_ge; omega
      have ht18_c : b2 = 1 → s2 = 3 → d2 = -2 → 18 ≤ t := by
        intro hb2_1 hs2_3 hd2_m2
        have hs_3 : s = 3 := by clear * - hs2_3 hs3 hs_sum; omega
        have hb3_11 : 11 ≤ b3 := by clear * - hb2_1 hs_3 hd_b hd_c hbc3 hc3_ge hc2_ge; omega
        have hd1_1 : d1 = 1 := by clear * - hd1_c hd3_c hd2_sum hd2_m2; omega
        have hp8 : p ≤ 8 := by
          have hnot : ¬ (p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 9) := by
            intro h; rw [if_pos h] at hd1_def; omega
          clear * - hnot hbig hs2_3 hs3 hs_sum hpq; omega
        clear * - hb2_1 hs_3 hb3_11 hp8 hpq hqt hd_a hd_b hd_c hbc3 hc3_ge hc2_ge; omega
      have h2_all := bin3A_mid_ok (t := t) (B3 := b3 - 2) (B1 := b1) (b2 := b2) (u := s2) (d2 := d2)
        ht14 hB3_ge hB1_ge hb2 (by omega) ht_ge16_or ht17_c ht18_c hd2_cases
      exact close_3A_small hp2 hq3 ht14 hs3 hb2 hc3_ge hc2_ge hB1_ge hB3_ge hd_a hd_b hd_c hbc3
        hs_sum hd1_c hd3_c hd2_sum h1_all h2_all h3_all

-- =====================================================================
-- Case 3B (`s in {1, 2, 3}`, `8 <= C3`, `2 <= c2 <= 9`, `t <= 3 * b1`)
-- =====================================================================

private def r1LossI (N A E o u : ℤ) : ℤ :=
  let par := (N + A - E + o) % 2
  let r := (2 * N + A - u) % 3
  if par = 0 then (if r = 0 then 0 else if r = 1 then 4 else 2)
  else (if r = 0 then 3 else if r = 1 then 1 else 5)

private lemma r1LossI_spec (N A E o u : ℤ) :
    3 * (if ((2 * N + A - u) / 3) % 2 = (N + u + E + o) % 2
         then (2 * N + A - u) / 3 else (2 * N + A - u) / 3 - 1) =
      (2 * N + A - u) - r1LossI N A E o u := by
  unfold r1LossI; dsimp only; split_ifs <;> omega

private lemma r1LossI_nonneg (N A E o u : ℤ) : 0 ≤ r1LossI N A E o u := by
  unfold r1LossI; dsimp only; split_ifs <;> omega

private lemma r1LossI_add6 (N A E o u k : ℤ) :
    r1LossI (N + 6 * k) A E o u = r1LossI N A E o u := by
  unfold r1LossI
  have h1 : (N + 6 * k + A - E + o) % 2 = (N + A - E + o) % 2 := by omega
  have h2 : (2 * (N + 6 * k) + A - u) % 3 = (2 * N + A - u) % 3 := by omega
  simp only [h1, h2]

/-- Single-bin check for Case 3B (`R = R1`, strict `Lr + 1 <= Rr` when clamped mod 6). -/
private def bin3BOk (N A E mn mx B3min o u : ℤ) (clamped : Bool) : Bool :=
  let Lr := max (max mn ((N + A - u + 1) / 2)) (max ((N + u - E + 2) / 3) ((N + u - E - B3min + 1) / 2))
  let R1 := (2 * N + A - u) / 3
  let Rr := min (min mx R1) (N + u - E)
  let L := if Lr % 2 = (N + u + E + o) % 2 then Lr else Lr + 1
  let R := if Rr % 2 = (N + u + E + o) % 2 then Rr else Rr - 1
  decide (Rr = R1 ∧ if clamped then Lr + 1 ≤ Rr else L ≤ R)

/-- Transfer `bin3BOk` from representative `Nc` to `N = Nc + 6 * k` (`B3 >= B3min`, `R1 <= R3`). -/
private lemma bin3BOk_transfer {Nc A E mn mxc B3min o u : ℤ} {B3 B1 k : ℕ} {clamped : Bool}
    (hB3 : B3min ≤ B3) (hk0 : clamped = false → k = 0)
    (hR3 : (2 * (Nc + 6 * k) + A - u) / 3 ≤ (Nc + 6 * k + u - E + B1) / 2)
    (hmx_r1 : (2 * (Nc + 6 * k) + A - u) / 3 ≤ mxc + 6 * k)
    (hR2_r1 : (2 * (Nc + 6 * k) + A - u) / 3 ≤ Nc + 6 * k + u - E)
    (hok : bin3BOk Nc A E mn mxc B3min o u clamped = true) :
    binLp (Nc + 6 * k) A E mn B3 o u ≤ binRp (Nc + 6 * k) A E (mxc + 6 * k) B1 o u ∧
    3 * binRp (Nc + 6 * k) A E (mxc + 6 * k) B1 o u = (2 * (Nc + 6 * k) + A - u) - r1LossI Nc A E o u := by
  unfold bin3BOk at hok; dsimp only at hok; have hok := of_decide_eq_true hok
  rcases hok with ⟨hRr, hLR⟩
  have hR_eq : binR (Nc + 6 * k) A E (mxc + 6 * k) B1 u = (2 * (Nc + 6 * k) + A - u) / 3 := by
    simp only [binR]; omega
  have hRp_eq : 3 * binRp (Nc + 6 * k) A E (mxc + 6 * k) B1 o u =
      (2 * (Nc + 6 * k) + A - u) - r1LossI Nc A E o u := by
    rw [binRp, hR_eq, r1LossI_spec, r1LossI_add6]
  refine ⟨?_, hRp_eq⟩
  cases clamped
  · have hk : k = 0 := hk0 rfl
    subst hk
    simp only [Nat.cast_zero, mul_zero, add_zero, Bool.false_eq_true, ↓reduceIte] at hLR hR_eq ⊢
    rw [binRp, hR_eq, binLp, binL]
    rw [hRr] at hLR
    split_ifs at hLR ⊢ <;> omega
  · simp only [↓reduceIte] at hLR
    have hL1 : binL (Nc + 6 * k) A E mn B3 u + 1 ≤ (2 * (Nc + 6 * k) + A - u) / 3 := by
      simp only [binL]; omega
    have hLp := binLp_props (Nc + 6 * k) A E mn B3 o u
    have hRp := binRp_props (Nc + 6 * k) A E (mxc + 6 * k) B1 o u
    rw [hR_eq] at hRp
    clear * - hL1 hLp hRp; omega

/-- Universal single-bin `L1`-gap bound for `B3 >= 4` and `0 <= u <= 3`. -/
private lemma l1Gap_le_of_B3_ge4 {N A E mn B3 o u : ℤ}
    (hB3 : 4 ≤ B3) (_hN : 0 ≤ N) (hu0 : 0 ≤ u) (hu3 : u ≤ 3)
    (hAE : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 1 ∧ mn = 0) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨ (A = 1 ∧ E = -1 ∧ mn = 1))
    (hLR : binLp N A E mn B3 o u ≤ (2 * N + A - u) / 3) :
    2 * binLp N A E mn B3 o u - (N + A - u) ≤
      (if u ≤ 1 then 3 else if u = 2 then 4 else 5) := by
  have hp := binLp_props N A E mn B3 o u
  by_cases hR1 : 2 * ((2 * N + A - u) / 3) ≤ (N + A - u) + (if u ≤ 1 then 3 else if u = 2 then 4 else 5)
  · clear * - hLR hR1; omega
  · have hL_le : binL N A E mn B3 u ≤ ((N + A - u) + (if u ≤ 1 then 3 else if u = 2 then 4 else 5) - 2) / 2 := by
      simp only [binL, max_le_iff]
      rcases hAE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (clear * - hB3 hu0 hu3 hR1; split_ifs at hR1 ⊢ <;> omega))
    clear * - hp hL_le; omega

/-- Automatic `FL_p <= nB` for Case 3B (`C3 >= 8`, `B3 >= 4`, `s <= 3`, `L_i <= R1_i`). -/
private lemma auto_FL_3B {N1 A1 E1 m1 o1 N2 A2 E2 m2 o2 N3 A3 E3 m3 o3 B3 B2 B1 C3 C2 : ℤ}
    {s1 s2 s3 : ℕ}
    (hB3 : 4 ≤ B3) (hs3 : s1 + s2 + s3 ≤ 3) (hC3 : 8 ≤ C3)
    (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hN3 : 0 ≤ N3)
    (hAE1 : (A1 = 1 ∧ E1 = 0 ∧ m1 = 1) ∨ (A1 = 0 ∧ E1 = 1 ∧ m1 = 0) ∨
      (A1 = -1 ∧ E1 = 1 ∧ m1 = 0) ∨ (A1 = 0 ∧ E1 = 0 ∧ m1 = 0) ∨ (A1 = 1 ∧ E1 = -1 ∧ m1 = 1))
    (hAE2 : (A2 = 1 ∧ E2 = 0 ∧ m2 = 1) ∨ (A2 = 0 ∧ E2 = 1 ∧ m2 = 0) ∨
      (A2 = -1 ∧ E2 = 1 ∧ m2 = 0) ∨ (A2 = 0 ∧ E2 = 0 ∧ m2 = 0) ∨ (A2 = 1 ∧ E2 = -1 ∧ m2 = 1))
    (hAE3 : (A3 = 1 ∧ E3 = 0 ∧ m3 = 1) ∨ (A3 = 0 ∧ E3 = 1 ∧ m3 = 0) ∨
      (A3 = -1 ∧ E3 = 1 ∧ m3 = 0) ∨ (A3 = 0 ∧ E3 = 0 ∧ m3 = 0) ∨ (A3 = 1 ∧ E3 = -1 ∧ m3 = 1))
    (hL1_sum : (N1 + A1 - s1) + (N2 + A2 - s2) + (N3 + A3 - s3) = 2 * (B3 + B2 + B1) - C3)
    (hpar : (N1 + N2 + N3 + (s1 + s2 + s3 : ℕ) + E1 + E2 + E3 + o1 + o2 + o3) % 2 = (B3 + B2 + B1) % 2)
    (hLR1 : binLp N1 A1 E1 m1 B3 o1 s1 ≤ (2 * N1 + A1 - s1) / 3)
    (hLR2 : binLp N2 A2 E2 m2 B3 o2 s2 ≤ (2 * N2 + A2 - s2) / 3)
    (hLR3 : binLp N3 A3 E3 m3 B3 o3 s3 ≤ (2 * N3 + A3 - s3) / 3) :
    binLp N1 A1 E1 m1 B3 o1 s1 + binLp N2 A2 E2 m2 B3 o2 s2 + binLp N3 A3 E3 m3 B3 o3 s3 ≤
      B3 + B2 + B1 := by
  let _ := C2
  have hg1 := l1Gap_le_of_B3_ge4 hB3 hN1 (Int.natCast_nonneg s1) (by omega) hAE1 hLR1
  have hg2 := l1Gap_le_of_B3_ge4 hB3 hN2 (Int.natCast_nonneg s2) (by omega) hAE2 hLR2
  have hg3 := l1Gap_le_of_B3_ge4 hB3 hN3 (Int.natCast_nonneg s3) (by omega) hAE3 hLR3
  have hsum_ub : (if (s1 : ℤ) ≤ 1 then (3 : ℤ) else if (s1 : ℤ) = 2 then 4 else 5) +
      (if (s2 : ℤ) ≤ 1 then (3 : ℤ) else if (s2 : ℤ) = 2 then 4 else 5) +
      (if (s3 : ℤ) ≤ 1 then (3 : ℤ) else if (s3 : ℤ) = 2 then 4 else 5) ≤ 11 := by
    split_ifs <;> omega
  have hp1 := (binLp_props N1 A1 E1 m1 B3 o1 s1).2.2
  have hp2 := (binLp_props N2 A2 E2 m2 B3 o2 s2).2.2
  have hp3 := (binLp_props N3 A3 E3 m3 B3 o3 s3).2.2
  have hsum_par : (binLp N1 A1 E1 m1 B3 o1 s1 + binLp N2 A2 E2 m2 B3 o2 s2 + binLp N3 A3 E3 m3 B3 o3 s3) % 2 =
      (B3 + B2 + B1) % 2 :=
    add3_mod2_eq hp1 hp2 hp3 (by clear * - hpar; omega)
  apply le_of_mul2_add3_par _ hsum_par
  clear * - hg1 hg2 hg3 hsum_ub hL1_sum hC3; omega

private def s3bTupleOk (s b2 pc qc tc : ℕ) : Bool :=
  let offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)]
  let splits : List (ℕ × ℕ × ℕ) :=
    (List.range (s + 1)).flatMap fun s1 =>
      (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)
  let okCh3 := [(pc, tc, qc, decide (10 ≤ pc), decide (11 ≤ tc), decide (10 ≤ qc)),
                (pc, qc, tc, decide (10 ≤ pc), decide (10 ≤ qc), decide (11 ≤ tc))].any
    fun cfg : ℕ × ℕ × ℕ × Bool × Bool × Bool =>
      let f1 := cfg.1; let f2 := cfg.2.1; let f3 := cfg.2.2.1
      let c1 := cfg.2.2.2.1; let c2' := cfg.2.2.2.2.1; let c3 := cfg.2.2.2.2.2
      if f2 < 3 then false else
      [1, 2, 3, 4].any fun mode =>
        let d1 : ℤ := if mode = 1 ∨ mode = 2 then 1 else -1
        let d3 : ℤ := if mode = 1 ∨ mode = 3 then 1 else -1
        let d2 : ℤ := -(d1 + d3)
        let A1 : ℤ := if d1 = 1 then 1 else 0; let E1 : ℤ := if d1 = 1 then 0 else 1
        let m1 : ℤ := if d1 = 1 then 1 else 0; let M1 : ℤ := if d1 = 1 then (f1 : ℤ) - 1 else (f1 : ℤ) - 2
        let A2 : ℤ := d2 / 2; let E2 : ℤ := -(d2 / 2)
        let m2 : ℤ := if d2 = 2 then 1 else 0; let M2 : ℤ := ((f2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)
        let A3 : ℤ := if d3 = 1 then 1 else 0; let E3 : ℤ := if d3 = 1 then 0 else 1
        let m3 : ℤ := if d3 = 1 then 1 else 0; let M3 : ℤ := if d3 = 1 then (f3 : ℤ) - 1 else (f3 : ℤ) - 2
        splits.any fun sp : ℕ × ℕ × ℕ =>
          offs.any fun o : ℕ × ℕ × ℕ =>
            bin3BOk ((f1 : ℤ) - 1) A1 E1 m1 M1 5 o.1 sp.1 c1 &&
            bin3BOk ((f2 : ℤ) - 3) A2 E2 m2 M2 5 o.2.1 sp.2.1 c2' &&
            bin3BOk ((f3 : ℤ) - 1) A3 E3 m3 M3 5 o.2.2 sp.2.2 c3 &&
            decide (r1LossI ((f1 : ℤ) - 1) A1 E1 o.1 sp.1 + r1LossI ((f2 : ℤ) - 3) A2 E2 o.2.1 sp.2.1 +
              r1LossI ((f3 : ℤ) - 1) A3 E3 o.2.2 sp.2.2 ≤ 7)
  if okCh3 then true else
  let okC4B := [(pc, tc, qc, decide (10 ≤ pc), decide (11 ≤ tc), decide (10 ≤ qc)),
                (qc, tc, pc, decide (10 ≤ qc), decide (11 ≤ tc), decide (10 ≤ pc)),
                (pc, qc, tc, decide (10 ≤ pc), decide (10 ≤ qc), decide (11 ≤ tc))].any
    fun cfg : ℕ × ℕ × ℕ × Bool × Bool × Bool =>
      let fa := cfg.1; let fb := cfg.2.1; let fc := cfg.2.2.1
      let c1 := cfg.2.2.2.1; let c2' := cfg.2.2.2.2.1; let c3 := cfg.2.2.2.2.2
      if fa < 4 ∨ fb < 4 ∨ fc < 2 then false else
      [0, 1].any fun dm =>
        let delB : ℤ := if dm = 0 then 0 else -2
        let delC : ℤ := if dm = 0 then -1 else 1
        let A2 : ℤ := delB / 2; let E2 : ℤ := -(delB / 2)
        let M2 : ℤ := ((fb : ℤ) - 4) - (if delB = -2 then 1 else 0)
        let A3 : ℤ := if delC = 1 then 1 else 0; let E3 : ℤ := if delC = 1 then 0 else 1
        let m3 : ℤ := if delC = 1 then 1 else 0; let M3 : ℤ := if delC = 1 then (fc : ℤ) - 1 else (fc : ℤ) - 2
        splits.any fun sp : ℕ × ℕ × ℕ =>
          offs.any fun o : ℕ × ℕ × ℕ =>
            bin3BOk ((fa : ℤ) - 2) 0 1 0 (((fa : ℤ) - 2) - 1) 4 o.1 sp.1 c1 &&
            bin3BOk ((fb : ℤ) - 4) A2 E2 0 M2 4 o.2.1 sp.2.1 c2' &&
            bin3BOk ((fc : ℤ) - 1) A3 E3 m3 M3 4 o.2.2 sp.2.2 c3 &&
            decide (r1LossI ((fa : ℤ) - 2) 0 1 o.1 sp.1 + r1LossI ((fb : ℤ) - 4) A2 E2 o.2.1 sp.2.1 +
              r1LossI ((fc : ℤ) - 1) A3 E3 o.2.2 sp.2.2 ≤ 5)
  if okC4B then true else
  decide (s = 1) && decide (b2 = 0) && decide (4 ≤ pc) && decide (5 ≤ tc) && decide (2 ≤ qc) &&
    bin3BOk ((pc : ℤ) - 2) 0 1 0 (((pc : ℤ) - 2) - 1) 4 0 0 (decide (10 ≤ pc)) &&
    bin3BOk ((tc : ℤ) - 5) 0 0 0 ((tc : ℤ) - 5) 4 0 0 (decide (11 ≤ tc)) &&
    bin3BOk ((qc : ℤ) - 1) 0 1 0 ((qc : ℤ) - 2) 4 0 1 (decide (10 ≤ qc)) &&
    decide (r1LossI ((pc : ℤ) - 2) 0 1 0 0 + r1LossI ((tc : ℤ) - 5) 0 0 0 0 +
      r1LossI ((qc : ℤ) - 1) 0 1 0 1 ≤ 6)

private def r1LossN (N a1 e1 o u : ℕ) : ℕ :=
  let r := Nat.mod (Nat.sub (Nat.add (Nat.add (Nat.mul 2 N) a1) 17) u) 3
  cond (Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.add N a1) e1) o) 2) 0)
    (cond (Nat.beq r 0) 0 (cond (Nat.beq r 1) 4 2))
    (cond (Nat.beq r 0) 3 (cond (Nat.beq r 1) 1 5))

private lemma r1LossN_eq {N a1 e1 o u : ℕ} {A E : ℤ}
    (ha1 : A = (a1 : ℤ) - 1) (he1 : E = (e1 : ℤ) - 1) (hu : u ≤ 14) :
    (r1LossN N a1 e1 o u : ℤ) = r1LossI N A E o u := by
  unfold r1LossN r1LossI; dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_mod_eq]
  subst ha1; subst he1
  have hp_eq : (((N + a1 + e1 + o) % 2 : ℕ) : ℤ) = ((N : ℤ) + ((a1 : ℤ) - 1) - ((e1 : ℤ) - 1) + o) % 2 := by omega
  have hr_eq : (((2 * N + a1 + 17 - u) % 3 : ℕ) : ℤ) = (2 * (N : ℤ) + ((a1 : ℤ) - 1) - u) % 3 := by omega
  rw [← hp_eq, ← hr_eq]
  generalize hp : (N + a1 + e1 + o) % 2 = p
  generalize hr : (2 * N + a1 + 17 - u) % 3 = r
  have hp' : p = 0 ∨ p = 1 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hp' with rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;> decide

private def bin3BOkN (N a1 e1 mn mxd B3min o u : ℕ) (clamped : Bool) : Bool :=
  let R1 := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul 2 N) a1) 17) u) 3
  cond (Nat.ble R1 (Nat.sub (Nat.add N 6) mxd))
    (cond (Nat.ble R1 (Nat.sub (Nat.add (Nat.add N u) 7) e1))
      (let Lr := binL6 N a1 e1 mn B3min u
       cond clamped (Nat.ble (Nat.add Lr 1) R1)
         (Nat.ble (Nat.add Lr (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add Lr N) u) e1) o) 1) 2))
                  (Nat.sub R1 (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add R1 N) u) e1) o) 1) 2))))
      false) false

private lemma bin3BOkN_sound {N a1 e1 mn mxd B3min o u : ℕ} {A E mx : ℤ} {clamped : Bool}
    (ha1 : A = (a1 : ℤ) - 1) (he1 : E = (e1 : ℤ) - 1) (hmxd : mx = (N : ℤ) - mxd)
    (he1_le : e1 ≤ 2) (_hmxd_le : mxd ≤ 1) (hu : u ≤ 14)
    (hok : bin3BOkN N a1 e1 mn mxd B3min o u clamped = true) :
    bin3BOk N A E mn mx B3min o u clamped = true := by
  unfold bin3BOkN at hok; dsimp only at hok
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at hok
  cases h1 : Nat.ble ((2 * N + a1 + 17 - u) / 3) (N + 6 - mxd)
  · simp [h1] at hok
  simp only [h1, cond_true] at hok
  cases h2 : Nat.ble ((2 * N + a1 + 17 - u) / 3) (N + u + 7 - e1)
  · simp [h2] at hok
  simp only [h2, cond_true] at hok
  have h1' := Nat.ble_eq.mp h1; have h2' := Nat.ble_eq.mp h2
  have hL := binL6_eq (N := N) (a1 := a1) (e1 := e1) (mn := mn) (B3 := B3min) (u := u) ha1 he1 he1_le
  unfold binL at hL
  unfold bin3BOk; dsimp only; apply decide_eq_true
  obtain ⟨Ln, hLn⟩ : ∃ x : ℕ, x = binL6 N a1 e1 mn B3min u := ⟨_, rfl⟩
  rw [← hLn] at hL hok
  obtain ⟨Li, hLi⟩ : ∃ x : ℤ, x = max (max (mn : ℤ) ((N + A - u + 1) / 2)) (max ((N + u - E + 2) / 3) ((N + u - E - B3min + 1) / 2)) := ⟨_, rfl⟩
  rw [← hLi] at hL ⊢
  obtain ⟨R1n, hR1n⟩ : ∃ x : ℕ, x = (2 * N + a1 + 17 - u) / 3 := ⟨_, rfl⟩
  rw [← hR1n] at h1' h2' hok
  obtain ⟨R1i, hR1i⟩ : ∃ x : ℤ, x = (2 * N + A - u) / 3 := ⟨_, rfl⟩
  rw [← hR1i]
  have hR1_eq : (R1n : ℤ) = R1i + 6 ∧ 1 ≤ R1n := by clear * - hR1n hR1i ha1 hu; subst ha1; omega
  have hR1_le : R1i ≤ mx ∧ R1i ≤ N + u - E := by clear * - h1' h2' hR1_eq he1 hmxd he1_le _hmxd_le; subst he1; subst hmxd; omega
  have hRr_eq : min (min mx R1i) (N + u - E) = R1i := by clear * - hR1_le; omega
  rw [hRr_eq]
  refine ⟨rfl, ?_⟩
  cases clamped <;> simp only [cond_false, cond_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  · have h3' := Nat.ble_eq.mp hok
    clear * - h3' hL hR1_eq he1; subst he1; split_ifs <;> omega
  · have h3' := Nat.ble_eq.mp hok
    clear * - h3' hL hR1_eq; omega

private def check3BStep (N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3min lim : ℕ)
    (c1 c2 c3 : Bool) (s1 s2 s3 o1 o2 o3 : ℕ) : Bool :=
  cond (bin3BOkN N1 a11 e11 m11 d11 B3min o1 s1 c1)
    (cond (bin3BOkN N2 a12 e12 m12 d12 B3min o2 s2 c2)
      (cond (bin3BOkN N3 a13 e13 m13 d13 B3min o3 s3 c3)
        (Nat.ble (Nat.add (Nat.add (r1LossN N1 a11 e11 o1 s1) (r1LossN N2 a12 e12 o2 s2)) (r1LossN N3 a13 e13 o3 s3)) lim)
        false) false) false

private lemma check3BStep_sound {N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3min lim : ℕ}
    {A1 E1 M1 A2 E2 M2 A3 E3 M3 : ℤ} {c1 c2 c3 : Bool} {s1 s2 s3 o1 o2 o3 : ℕ}
    (ha1 : A1 = (a11 : ℤ) - 1) (he1 : E1 = (e11 : ℤ) - 1) (hd1 : M1 = (N1 : ℤ) - d11) (he1l : e11 ≤ 2) (hd1l : d11 ≤ 1) (hs1 : s1 ≤ 14)
    (ha2 : A2 = (a12 : ℤ) - 1) (he2 : E2 = (e12 : ℤ) - 1) (hd2 : M2 = (N2 : ℤ) - d12) (he2l : e12 ≤ 2) (hd2l : d12 ≤ 1) (hs2 : s2 ≤ 14)
    (ha3 : A3 = (a13 : ℤ) - 1) (he3 : E3 = (e13 : ℤ) - 1) (hd3 : M3 = (N3 : ℤ) - d13) (he3l : e13 ≤ 2) (hd3l : d13 ≤ 1) (hs3 : s3 ≤ 14)
    (hok : check3BStep N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3min lim c1 c2 c3 s1 s2 s3 o1 o2 o3 = true) :
    bin3BOk N1 A1 E1 m11 M1 B3min o1 s1 c1 = true ∧
    bin3BOk N2 A2 E2 m12 M2 B3min o2 s2 c2 = true ∧
    bin3BOk N3 A3 E3 m13 M3 B3min o3 s3 c3 = true ∧
    r1LossI N1 A1 E1 o1 s1 + r1LossI N2 A2 E2 o2 s2 + r1LossI N3 A3 E3 o3 s3 ≤ (lim : ℤ) := by
  unfold check3BStep at hok; simp only [nat_add_eq] at hok
  rcases cond_false_true hok with ⟨h1, hok⟩
  rcases cond_false_true hok with ⟨h2, hok⟩
  rcases cond_false_true hok with ⟨h3, h4⟩
  have h4' := Nat.ble_eq.mp h4
  have e1 := r1LossN_eq (N := N1) (a1 := a11) (e1 := e11) (o := o1) (u := s1) ha1 he1 hs1
  have e2 := r1LossN_eq (N := N2) (a1 := a12) (e1 := e12) (o := o2) (u := s2) ha2 he2 hs2
  have e3 := r1LossN_eq (N := N3) (a1 := a13) (e1 := e13) (o := o3) (u := s3) ha3 he3 hs3
  exact ⟨bin3BOkN_sound ha1 he1 hd1 he1l hd1l hs1 h1,
    bin3BOkN_sound ha2 he2 hd2 he2l hd2l hs2 h2,
    bin3BOkN_sound ha3 he3 hd3 he3l hd3l hs3 h3, by clear * - h4' e1 e2 e3; omega⟩

private def s3bTupleOkN (s b2 pc qc tc : ℕ) : Bool :=
  cond (anyList [(pc, tc, qc, Nat.ble 10 pc, Nat.ble 11 tc, Nat.ble 10 qc),
                 (pc, qc, tc, Nat.ble 10 pc, Nat.ble 10 qc, Nat.ble 11 tc)]
    fun cfg =>
      let f1 := cfg.1; let f2 := cfg.2.1; let f3 := cfg.2.2.1
      let c1 := cfg.2.2.2.1; let c2' := cfg.2.2.2.2.1; let c3 := cfg.2.2.2.2.2
      cond (Nat.ble 3 f2)
        (anyList [1, 2, 3, 4] fun mode =>
          anyList (s3Splits s) fun sp =>
            anyList (s3Offs b2) fun o =>
              match mode with
              | 1 => check3BStep (Nat.sub f1 1) 2 1 1 0 (Nat.sub f2 3) 0 2 0 1 (Nat.sub f3 1) 2 1 1 0 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
              | 2 => check3BStep (Nat.sub f1 1) 2 1 1 0 (Nat.sub f2 3) 1 1 0 0 (Nat.sub f3 1) 1 2 0 1 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
              | 3 => check3BStep (Nat.sub f1 1) 1 2 0 1 (Nat.sub f2 3) 1 1 0 0 (Nat.sub f3 1) 2 1 1 0 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
              | _ => check3BStep (Nat.sub f1 1) 1 2 0 1 (Nat.sub f2 3) 2 0 1 0 (Nat.sub f3 1) 1 2 0 1 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2)
        false)
    true
    (cond (anyList [(pc, tc, qc, Nat.ble 10 pc, Nat.ble 11 tc, Nat.ble 10 qc),
                    (qc, tc, pc, Nat.ble 10 qc, Nat.ble 11 tc, Nat.ble 10 pc),
                    (pc, qc, tc, Nat.ble 10 pc, Nat.ble 10 qc, Nat.ble 11 tc)]
      fun cfg =>
        let fa := cfg.1; let fb := cfg.2.1; let fc := cfg.2.2.1
        let c1 := cfg.2.2.2.1; let c2' := cfg.2.2.2.2.1; let c3 := cfg.2.2.2.2.2
        cond (Nat.ble 4 fa) (cond (Nat.ble 4 fb) (cond (Nat.ble 2 fc)
          (anyList [0, 1] fun dm =>
            anyList (s3Splits s) fun sp =>
              anyList (s3Offs b2) fun o =>
                match dm with
                | 0 => check3BStep (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 4) 1 1 0 0 (Nat.sub fc 1) 1 2 0 1 4 5 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
                | _ => check3BStep (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 4) 0 2 0 1 (Nat.sub fc 1) 2 1 1 0 4 5 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2)
          false) false) false)
      true
      (cond (Nat.beq s 1) (cond (Nat.beq b2 0) (cond (Nat.ble 4 pc) (cond (Nat.ble 5 tc) (cond (Nat.ble 2 qc)
        (check3BStep (Nat.sub pc 2) 1 2 0 1 (Nat.sub tc 5) 1 1 0 0 (Nat.sub qc 1) 1 2 0 1 4 6
          (Nat.ble 10 pc) (Nat.ble 11 tc) (Nat.ble 10 qc) 0 0 1 0 0 0)
        false) false) false) false) false))

private lemma s3bTupleOkN_to_orig {s b2 pc qc tc : ℕ}
    (hs : s = 1 ∨ s = 2 ∨ s = 3) (hb2 : b2 ≤ 1)
    (hpc : 2 ≤ pc) (hqc : 2 ≤ qc) (htc : 9 ≤ tc)
    (hok : s3bTupleOkN s b2 pc qc tc = true) :
    s3bTupleOk s b2 pc qc tc = true := by
  unfold s3bTupleOkN at hok; simp only [nat_sub_eq, nble_eq_decide] at hok
  set offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)] with hoffs_def
  unfold s3bTupleOk; dsimp only; rw [← hoffs_def]
  have h1_conv : ∀ {f1 f2 f3 : ℕ} {c1 c2' c3 : Bool} {mode : ℕ} {sp o : ℕ × ℕ × ℕ},
      1 ≤ f1 → 3 ≤ f2 → 1 ≤ f3 → (mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) →
      sp.1 ≤ 14 → sp.2.1 ≤ 14 → sp.2.2 ≤ 14 →
      (match mode with
       | 1 => check3BStep (f1 - 1) 2 1 1 0 (f2 - 3) 0 2 0 1 (f3 - 1) 2 1 1 0 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
       | 2 => check3BStep (f1 - 1) 2 1 1 0 (f2 - 3) 1 1 0 0 (f3 - 1) 1 2 0 1 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
       | 3 => check3BStep (f1 - 1) 1 2 0 1 (f2 - 3) 1 1 0 0 (f3 - 1) 2 1 1 0 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
       | _ => check3BStep (f1 - 1) 1 2 0 1 (f2 - 3) 2 0 1 0 (f3 - 1) 1 2 0 1 5 7 c1 c2' c3 sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2) = true →
      let d1 : ℤ := if mode = 1 ∨ mode = 2 then 1 else -1
      let d3 : ℤ := if mode = 1 ∨ mode = 3 then 1 else -1
      let d2 : ℤ := -(d1 + d3)
      let A1 : ℤ := if d1 = 1 then 1 else 0; let E1 : ℤ := if d1 = 1 then 0 else 1
      let m1 : ℤ := if d1 = 1 then 1 else 0; let M1 : ℤ := if d1 = 1 then (f1 : ℤ) - 1 else (f1 : ℤ) - 2
      let A2 : ℤ := d2 / 2; let E2 : ℤ := -(d2 / 2)
      let m2 : ℤ := if d2 = 2 then 1 else 0; let M2 : ℤ := ((f2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)
      let A3 : ℤ := if d3 = 1 then 1 else 0; let E3 : ℤ := if d3 = 1 then 0 else 1
      let m3 : ℤ := if d3 = 1 then 1 else 0; let M3 : ℤ := if d3 = 1 then (f3 : ℤ) - 1 else (f3 : ℤ) - 2
      (bin3BOk ((f1 : ℤ) - 1) A1 E1 m1 M1 5 o.1 sp.1 c1 &&
       bin3BOk ((f2 : ℤ) - 3) A2 E2 m2 M2 5 o.2.1 sp.2.1 c2' &&
       bin3BOk ((f3 : ℤ) - 1) A3 E3 m3 M3 5 o.2.2 sp.2.2 c3 &&
       decide (r1LossI ((f1 : ℤ) - 1) A1 E1 o.1 sp.1 + r1LossI ((f2 : ℤ) - 3) A2 E2 o.2.1 sp.2.1 +
         r1LossI ((f3 : ℤ) - 1) A3 E3 o.2.2 sp.2.2 ≤ 7)) = true := by
    intro f1 f2 f3 c1 c2' c3 mode sp o hf1 hf2 hf3 hm hs1 hs2 hs3 h
    have hc1 : ((f1 - 1 : ℕ) : ℤ) = (f1 : ℤ) - 1 := by omega
    have hc2 : ((f2 - 3 : ℕ) : ℤ) = (f2 : ℤ) - 3 := by omega
    have hc3 : ((f3 - 1 : ℕ) : ℤ) = (f3 : ℤ) - 1 := by omega
    rcases hm with rfl | rfl | rfl | rfl
    · have r := check3BStep_sound (A1 := 1) (E1 := 0) (M1 := ((f1 - 1 : ℕ) : ℤ))
        (A2 := -1) (E2 := 1) (M2 := ((f2 - 3 : ℕ) : ℤ) - 1) (A3 := 1) (E3 := 0) (M3 := ((f3 - 1 : ℕ) : ℤ))
        rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
        rfl rfl (by omega) (by decide) (by decide) hs3 h
      rw [hc1, hc2, hc3] at r; dsimp only; norm_num at r ⊢; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    · have r := check3BStep_sound (A1 := 1) (E1 := 0) (M1 := ((f1 - 1 : ℕ) : ℤ))
        (A2 := 0) (E2 := 0) (M2 := ((f2 - 3 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((f3 - 1 : ℕ) : ℤ) - 1)
        rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
        rfl rfl (by omega) (by decide) (by decide) hs3 h
      rw [hc1, hc2, hc3] at r; dsimp only; norm_num at r ⊢; simp only [sub_sub] at r; norm_num at r; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    · have r := check3BStep_sound (A1 := 0) (E1 := 1) (M1 := ((f1 - 1 : ℕ) : ℤ) - 1)
        (A2 := 0) (E2 := 0) (M2 := ((f2 - 3 : ℕ) : ℤ)) (A3 := 1) (E3 := 0) (M3 := ((f3 - 1 : ℕ) : ℤ))
        rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
        rfl rfl (by omega) (by decide) (by decide) hs3 h
      rw [hc1, hc2, hc3] at r; dsimp only; norm_num at r ⊢; simp only [sub_sub] at r; norm_num at r; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    · have r := check3BStep_sound (A1 := 0) (E1 := 1) (M1 := ((f1 - 1 : ℕ) : ℤ) - 1)
        (A2 := 1) (E2 := -1) (M2 := ((f2 - 3 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((f3 - 1 : ℕ) : ℤ) - 1)
        rfl rfl (by omega) (by decide) (by decide) hs1 rfl rfl (by omega) (by decide) (by decide) hs2
        rfl rfl (by omega) (by decide) (by decide) hs3 h
      rw [hc1, hc2, hc3] at r; dsimp only; norm_num at r ⊢; simp only [sub_sub] at r; norm_num at r; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
  rcases cond_true_true hok with h1 | hrest
  · rcases anyList_true h1 with ⟨cfg, hcm, h1⟩
    rcases cond_false_true h1 with ⟨hf2d, h1⟩
    have hf2 : 3 ≤ cfg.2.1 := of_decide_eq_true hf2d
    have hf13 : 1 ≤ cfg.1 ∧ 1 ≤ cfg.2.2.1 := by simp at hcm; rcases hcm with rfl | rfl <;> (dsimp only; omega)
    rcases anyList_true h1 with ⟨mode, hmm, h1⟩
    rcases anyList_true h1 with ⟨sp, hspm, h1⟩
    rcases anyList_true h1 with ⟨o, hom, h1⟩
    have hm : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by simp at hmm; omega
    have hspl := s3Splits_le hs sp hspm
    have hr := h1_conv hf13.1 hf2 hf13.2 hm hspl.1 hspl.2.1 hspl.2.2 h1
    rw [if_pos]
    rw [List.any_eq_true]; refine ⟨cfg, hcm, ?_⟩
    rw [if_neg (by omega)]
    exact List.any_eq_true.mpr ⟨mode, hmm, List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm,
      List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, hr⟩⟩⟩
  · split_ifs with h1' h2'
    · rfl
    · rfl
    · rcases cond_true_true hrest with h2 | h3
      · exfalso; apply h2'
        rcases anyList_true h2 with ⟨cfg, hcm, h2⟩
        rcases cond_false_true h2 with ⟨hfa, h2⟩
        rcases cond_false_true h2 with ⟨hfb, h2⟩
        rcases cond_false_true h2 with ⟨hfc, h2⟩
        have hfa' : 4 ≤ cfg.1 := of_decide_eq_true hfa
        have hfb' : 4 ≤ cfg.2.1 := of_decide_eq_true hfb
        have hfc' : 2 ≤ cfg.2.2.1 := of_decide_eq_true hfc
        rcases anyList_true h2 with ⟨dm, hdmm, h2⟩
        rcases anyList_true h2 with ⟨sp, hspm, h2⟩
        rcases anyList_true h2 with ⟨o, hom, h2⟩
        have hdm : dm = 0 ∨ dm = 1 := by simp at hdmm; omega
        have hspl := s3Splits_le hs sp hspm
        rw [List.any_eq_true]; refine ⟨cfg, hcm, ?_⟩
        rw [if_neg (by omega)]
        refine List.any_eq_true.mpr ⟨dm, hdmm, List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm,
          List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, ?_⟩⟩⟩
        have hc1 : ((cfg.1 - 2 : ℕ) : ℤ) = (cfg.1 : ℤ) - 2 := by omega
        have hc2 : ((cfg.2.1 - 4 : ℕ) : ℤ) = (cfg.2.1 : ℤ) - 4 := by omega
        have hc3 : ((cfg.2.2.1 - 1 : ℕ) : ℤ) = (cfg.2.2.1 : ℤ) - 1 := by omega
        rcases hdm with rfl | rfl
        · have r := check3BStep_sound (A1 := 0) (E1 := 1) (M1 := ((cfg.1 - 2 : ℕ) : ℤ) - 1)
            (A2 := 0) (E2 := 0) (M2 := ((cfg.2.1 - 4 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((cfg.2.2.1 - 1 : ℕ) : ℤ) - 1)
            rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
            rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h2
          rw [hc1, hc2, hc3] at r; norm_num at r ⊢
          have hr3 : bin3BOk ((cfg.2.2.1 : ℤ) - 1) 0 1 0 ((cfg.2.2.1 : ℤ) - 2) 4 o.2.2 sp.2.2 cfg.2.2.2.2.2 = true := by
            simpa [sub_sub] using r.2.2.1
          simp [r.1, r.2.1, hr3, r.2.2.2]
        · have r := check3BStep_sound (A1 := 0) (E1 := 1) (M1 := ((cfg.1 - 2 : ℕ) : ℤ) - 1)
            (A2 := -1) (E2 := 1) (M2 := ((cfg.2.1 - 4 : ℕ) : ℤ) - 1) (A3 := 1) (E3 := 0) (M3 := ((cfg.2.2.1 - 1 : ℕ) : ℤ))
            rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
            rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h2
          rw [hc1, hc2, hc3] at r; norm_num at r ⊢; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
      · rcases cond_false_true h3 with ⟨hs1, h3⟩
        rcases cond_false_true h3 with ⟨hb20, h3⟩
        rcases cond_false_true h3 with ⟨hpc4, h3⟩
        rcases cond_false_true h3 with ⟨htc5, h3⟩
        rcases cond_false_true h3 with ⟨hqc2, h3⟩
        have hs1' : s = 1 := Nat.beq_eq.mp hs1
        have hb20' : b2 = 0 := Nat.beq_eq.mp hb20
        have hpc4' : 4 ≤ pc := of_decide_eq_true hpc4
        have htc5' : 5 ≤ tc := of_decide_eq_true htc5
        have hqc2' : 2 ≤ qc := of_decide_eq_true hqc2
        have hc1 : ((pc - 2 : ℕ) : ℤ) = (pc : ℤ) - 2 := by omega
        have hc2 : ((tc - 5 : ℕ) : ℤ) = (tc : ℤ) - 5 := by omega
        have hc3 : ((qc - 1 : ℕ) : ℤ) = (qc : ℤ) - 1 := by omega
        have r := check3BStep_sound (A1 := 0) (E1 := 1) (M1 := ((pc - 2 : ℕ) : ℤ) - 1)
          (A2 := 0) (E2 := 0) (M2 := ((tc - 5 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((qc - 1 : ℕ) : ℤ) - 1)
          rfl rfl (by omega) (by decide) (by decide) (by decide) rfl rfl (by omega) (by decide) (by decide) (by decide)
          rfl rfl (by omega) (by decide) (by decide) (by decide) h3
        rw [hc1, hc2, hc3] at r; norm_num at r ⊢
        have hr3 : bin3BOk ((qc : ℤ) - 1) 0 1 0 ((qc : ℤ) - 2) 4 0 1 (decide (10 ≤ qc)) = true := by
          simpa [sub_sub] using r.2.2.1
        simp [hs1', hb20', hpc4', htc5', hqc2', r.1, r.2.1, hr3, r.2.2.2]

private def s3bCheckSN (s : ℕ) : Bool :=
  allNat 2 fun b2 =>
    allNat 14 fun pc0 =>
      let pc := Nat.add pc0 2
      allNat 14 fun qc0 =>
        let qc := Nat.add qc0 2
        cond (cond (Nat.beq pc 2) (Nat.beq qc 2) false) true
          (cond (cond (Nat.ble pc 9) (cond (Nat.ble qc 9) (Nat.ble (Nat.add qc 1) pc) false) false) true
            (allNat 8 fun tc0 =>
              let tc := Nat.add tc0 9
              cond (cond (Nat.ble qc 9) (cond (Nat.ble tc 10) (Nat.ble (Nat.add tc 1) qc) false) false) true
                (cond (cond (Nat.ble pc 9) (cond (Nat.ble qc 9) (cond (Nat.ble tc 10)
                        (Nat.ble (Nat.add (Nat.add (Nat.add pc qc) tc) s) 27) false) false) false) true
                  (s3bTupleOkN s b2 pc qc tc))))

private lemma s3bCheckSN_at {s b2 pc qc tc : ℕ}
    (hchk : s3bCheckSN s = true)
    (hb2 : b2 ≤ 1) (hpc : 2 ≤ pc ∧ pc < 16) (hqc : 2 ≤ qc ∧ qc < 16) (htc : 11 ≤ tc ∧ tc < 17)
    (hnot_pq : ¬ ((pc = 2 ∧ qc = 2) ∨ (pc < 10 ∧ qc < 10 ∧ qc < pc))) :
    s3bTupleOkN s b2 pc qc tc = true := by
  unfold s3bCheckSN at hchk
  have h1 := allNat_true hchk b2 (by omega)
  have h2 := allNat_true h1 (pc - 2) (by omega)
  have h3 := allNat_true h2 (qc - 2) (by omega)
  dsimp only at h3; simp only [nat_add_eq] at h3
  rw [show pc - 2 + 2 = pc by omega, show qc - 2 + 2 = qc by omega] at h3
  have hf1 : cond (Nat.beq pc 2) (Nat.beq qc 2) false = false := by
    by_cases h : pc = 2
    · rw [nbeq_true h, cond_true, nbeq_false (by omega)]
    · rw [nbeq_false h, cond_false]
  have hf2 : cond (Nat.ble pc 9) (cond (Nat.ble qc 9) (Nat.ble (qc + 1) pc) false) false = false := by
    by_cases hp9 : pc ≤ 9
    · rw [nble_true hp9, cond_true]
      by_cases hq9 : qc ≤ 9
      · rw [nble_true hq9, cond_true, nble_false (by omega)]
      · rw [nble_false hq9, cond_false]
    · rw [nble_false hp9, cond_false]
  rw [hf1, cond_false, hf2, cond_false] at h3
  have h4 := allNat_true h3 (tc - 9) (by omega)
  rw [show tc - 9 + 9 = tc by omega] at h4
  have htc10 : Nat.ble tc 10 = false := nble_false (by omega)
  rw [htc10] at h4
  have hf3 : cond (Nat.ble qc 9) (cond false (Nat.ble (tc + 1) qc) false) false = false := by
    cases Nat.ble qc 9 <;> rfl
  have hf4 : cond (Nat.ble pc 9) (cond (Nat.ble qc 9) (cond false (Nat.ble (pc + qc + tc + s) 27) false) false) false = false := by
    cases Nat.ble pc 9 <;> cases Nat.ble qc 9 <;> rfl
  rw [hf3, cond_false, hf4, cond_false] at h4
  exact h4

private lemma s3bCheckS_1 : s3bCheckSN 1 = true := by decide +kernel

private lemma s3bCheckS_2 : s3bCheckSN 2 = true := by decide +kernel

private lemma s3bCheckS_3 : s3bCheckSN 3 = true := by decide +kernel

private def clampMod (f base m : ℕ) : ℕ :=
  if f < base then f else base + (f - base) % m

private lemma clampMod_props {f base m : ℕ} (hm : 0 < m) :
    clampMod f base m ≤ f ∧
    (f < base → clampMod f base m = f) ∧
    (base ≤ f → base ≤ clampMod f base m ∧ clampMod f base m < base + m) ∧
    ∃ k : ℕ, f = clampMod f base m + m * k ∧ (clampMod f base m < base → k = 0) := by
  unfold clampMod
  split_ifs with hlt
  · exact ⟨le_rfl, fun _ => rfl, fun h => by omega, 0, by omega, fun _ => rfl⟩
  · have hmod := Nat.mod_lt (f - base) hm
    have hdiv := Nat.div_add_mod (f - base) m
    refine ⟨by omega, fun h => by omega, fun _ => ⟨by omega, by omega⟩, (f - base) / m, by omega, fun h => by omega⟩

private lemma close_3B_ch3 {d p q t s b3 b2 b1 c3 c2 f1 f2 f3 fc1 fc2 fc3 k1 k2 k3 s1 s2 s3 o1 o2 o3 : ℕ}
    {c1 c2' c3' : Bool} {d1 d2 d3 : ℤ}
    (hs3 : s ≤ 3) (hb2 : b2 ≤ 1) (hc3_ge : 10 ≤ c3) (hc2_ge : 2 ≤ c2) (ht_le : t ≤ 3 * b1)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hb3_ge7 : 7 ≤ b3) (_hb1_ge9 : 9 ≤ b1)
    (hd1 : d1 = 1 ∨ d1 = -1) (hd3 : d3 = 1 ∨ d3 = -1) (hd2 : d1 + d2 + d3 = 0)
    (_ho1 : o1 = 0 ∨ o1 = 1) (_ho2 : o2 = 0 ∨ o2 = 1) (_ho3 : o3 = 0 ∨ o3 = 1) (hosum : o1 + o2 + o3 = b2)
    (hsp_s : s1 + s2 + s3 = s)
    (hf1k : f1 = fc1 + 6 * k1) (hf2k : f2 = fc2 + 6 * k2) (hf3k : f3 = fc3 + 6 * k3)
    (hk10 : c1 = false → k1 = 0) (hk20 : c2' = false → k2 = 0) (hk30 : c3' = false → k3 = 0)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3) (hf1t : f1 ≤ t) (hf2t : f2 ≤ t) (hf3t : f3 ≤ t)
    (hfsum : f1 + f2 + f3 = p + q + t)
    (hok1 : bin3BOk ((fc1 : ℤ) - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1)
      (if d1 = 1 then 1 else 0) (if d1 = 1 then (fc1 : ℤ) - 1 else (fc1 : ℤ) - 2) 5 o1 s1 c1 = true)
    (hok2 : bin3BOk ((fc2 : ℤ) - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0)
      (((fc2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)) 5 o2 s2 c2' = true)
    (hok3 : bin3BOk ((fc3 : ℤ) - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1)
      (if d3 = 1 then 1 else 0) (if d3 = 1 then (fc3 : ℤ) - 1 else (fc3 : ℤ) - 2) 5 o3 s3 c3' = true)
    (hls : r1LossI ((fc1 : ℤ) - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) o1 s1 +
      r1LossI ((fc2 : ℤ) - 3) (d2 / 2) (-(d2 / 2)) o2 s2 +
      r1LossI ((fc3 : ℤ) - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) o3 s3 ≤ 7) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hN1_eq : ((f1 : ℤ) - 1) = ((fc1 : ℤ) - 1) + 6 * k1 := by omega
  have hN2_eq : ((f2 : ℤ) - 3) = ((fc2 : ℤ) - 3) + 6 * k2 := by omega
  have hN3_eq : ((f3 : ℤ) - 1) = ((fc3 : ℤ) - 1) + 6 * k3 := by omega
  have hm1_eq : (if d1 = 1 then (f1 : ℤ) - 1 else (f1 : ℤ) - 2) =
      (if d1 = 1 then (fc1 : ℤ) - 1 else (fc1 : ℤ) - 2) + 6 * k1 := by split_ifs <;> omega
  have hm2_eq : (((f2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)) =
      (((fc2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)) + 6 * k2 := by split_ifs <;> omega
  have hm3_eq : (if d3 = 1 then (f3 : ℤ) - 1 else (f3 : ℤ) - 2) =
      (if d3 = 1 then (fc3 : ℤ) - 1 else (fc3 : ℤ) - 2) + 6 * k3 := by split_ifs <;> omega
  have hd2_cases : d2 = -2 ∨ d2 = 0 ∨ d2 = 2 := by clear * - hd1 hd3 hd2; omega
  have ht1 := bin3BOk_transfer (B3 := b3 - 2) (B1 := b1) (k := k1) (by omega) hk10
    (by rcases hd1 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]; omega))
    (by rcases hd1 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]; omega))
    (by rcases hd1 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]; omega)) hok1
  have ht2 := bin3BOk_transfer (B3 := b3 - 2) (B1 := b1) (k := k2) (by omega) hk20
    (by rcases hd2_cases with rfl | rfl | rfl <;> (norm_num; omega))
    (by rcases hd2_cases with rfl | rfl | rfl <;> (norm_num; omega))
    (by rcases hd2_cases with rfl | rfl | rfl <;> (norm_num; omega)) hok2
  have ht3 := bin3BOk_transfer (B3 := b3 - 2) (B1 := b1) (k := k3) (by omega) hk30
    (by rcases hd3 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]; omega))
    (by rcases hd3 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]; omega))
    (by rcases hd3 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]; omega)) hok3
  rw [← hN1_eq, ← hm1_eq] at ht1
  rw [← hN2_eq, ← hm2_eq] at ht2
  rw [← hN3_eq, ← hm3_eq] at ht3
  have hnn1 := r1LossI_nonneg ((fc1 : ℤ) - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) o1 s1
  have hnn2 := r1LossI_nonneg ((fc2 : ℤ) - 3) (d2 / 2) (-(d2 / 2)) o2 s2
  have hnn3 := r1LossI_nonneg ((fc3 : ℤ) - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) o3 s3
  have hAE_all := del3_sum_AE hd1 hd3 hd2
  have hA_sum := hAE_all.1
  have hE_sum := hAE_all.2.1
  have hFL : binLp (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) o1 s1 +
      binLp (f2 - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) o2 s2 +
      binLp (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) o3 s3 ≤
      ((b3 - 2 : ℕ) + b2 + b1 : ℤ) :=
    auto_FL_3B (C3 := (c3 - 2 : ℕ)) (C2 := c2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by rcases hd1 with rfl | rfl <;> simp)
      (by rcases hd2_cases with rfl | rfl | rfl <;> norm_num)
      (by rcases hd3 with rfl | rfl <;> simp)
      (by clear * - hA_sum hfsum hsp_s hd_a hd_b hd_c hbc3 hb3_ge7 hc3_ge; omega)
      (by clear * - hE_sum hfsum hsp_s hosum hd_a hd_b hd_c hbc3 hb3_ge7 hc3_ge; omega)
      (by clear * - ht1 hnn1; omega) (by clear * - ht2 hnn2; omega) (by clear * - ht3 hnn3; omega)
  have hFR : ((b3 - 2 : ℕ) + b2 + b1 : ℤ) ≤
      binRp (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then f1 - 1 else f1 - 2) b1 o1 s1 +
      binRp (f2 - 3) (d2 / 2) (-(d2 / 2)) ((f2 - 3) - (if d2 = -2 then 1 else 0)) b1 o2 s2 +
      binRp (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then f3 - 1 else f3 - 2) b1 o3 s3 := by
    have hr1 := (binRp_props (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then f1 - 1 else f1 - 2) b1 o1 s1).2.2
    have hr2 := (binRp_props (f2 - 3) (d2 / 2) (-(d2 / 2)) ((f2 - 3) - (if d2 = -2 then 1 else 0)) b1 o2 s2).2.2
    have hr3 := (binRp_props (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then f3 - 1 else f3 - 2) b1 o3 s3).2.2
    have hsum_par : (binRp (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then f1 - 1 else f1 - 2) b1 o1 s1 +
        binRp (f2 - 3) (d2 / 2) (-(d2 / 2)) ((f2 - 3) - (if d2 = -2 then 1 else 0)) b1 o2 s2 +
        binRp (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then f3 - 1 else f3 - 2) b1 o3 s3) % 2 =
        ((b3 - 2 : ℕ) + b2 + b1 : ℤ) % 2 :=
      add3_mod2_eq hr1 hr2 hr3 (by clear * - hE_sum hfsum hsp_s hosum hd_a hd_b hb3_ge7; omega)
    apply le_of_mul3_sub5_par _ hsum_par
    have he1 := ht1.2; have he2 := ht2.2; have he3 := ht3.2
    clear * - he1 he2 he3 hls hA_sum hf1 hf2 hf3 hfsum hsp_s hd_a hd_b hd_c hbc3 hc2_ge hb3_ge7; omega
  rcases chain3_of_3bin_bounds_b2_01 (d := d) (f1 := f1) (f2 := f2) (f3 := f3) (s := s)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
    (s1 := s1) (s2 := s2) (s3 := s3) (del1 := d1) (del2 := d2) (del3 := d3) (o1 := o1) (o2 := o2) (o3 := o3)
    hd1 hd3 hd2 (by omega) (by omega) (by omega) (by omega)
    hf1 hf2 hf3 (by omega) hsp_s (by omega) (by omega) (by omega)
    ht1.1 ht2.1 ht3.1 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 2 + 2 = b3 by omega],
    by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩

private lemma close_3B_c4b {d p q t s b3 b2 b1 c3 c2 fa fb fc fac fbc fcc k1 k2 k3 s1 s2 s3 o1 o2 o3 : ℕ}
    {c1 c2' c3' : Bool} {delB delC : ℤ}
    (hs3 : s ≤ 3) (hb2 : b2 ≤ 1) (hc3_ge : 10 ≤ c3) (hc2_ge : 2 ≤ c2) (ht_le : t ≤ 3 * b1)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hb3_ge7 : 7 ≤ b3) (_hb1_ge9 : 9 ≤ b1)
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (_ho1 : o1 = 0 ∨ o1 = 1) (_ho2 : o2 = 0 ∨ o2 = 1) (_ho3 : o3 = 0 ∨ o3 = 1) (hosum : o1 + o2 + o3 = b2)
    (hsp_s : s1 + s2 + s3 = s)
    (hfak : fa = fac + 6 * k1) (hfbk : fb = fbc + 6 * k2) (hfck : fc = fcc + 6 * k3)
    (hk10 : c1 = false → k1 = 0) (hk20 : c2' = false → k2 = 0) (hk30 : c3' = false → k3 = 0)
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hfc : 2 ≤ fc) (hfat : fa ≤ t) (hfbt : fb ≤ t) (hfct : fc ≤ t)
    (hfsum : fa + fb + fc = p + q + t)
    (hok1 : bin3BOk ((fac : ℤ) - 2) 0 1 0 (((fac : ℤ) - 2) - 1) 4 o1 s1 c1 = true)
    (hok2 : bin3BOk ((fbc : ℤ) - 4) (delB / 2) (-(delB / 2)) 0
      (((fbc : ℤ) - 4) - (if delB = -2 then 1 else 0)) 4 o2 s2 c2' = true)
    (hok3 : bin3BOk ((fcc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1)
      (if delC = 1 then 1 else 0) (if delC = 1 then (fcc : ℤ) - 1 else (fcc : ℤ) - 2) 4 o3 s3 c3' = true)
    (hls : r1LossI ((fac : ℤ) - 2) 0 1 o1 s1 +
      r1LossI ((fbc : ℤ) - 4) (delB / 2) (-(delB / 2)) o2 s2 +
      r1LossI ((fcc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) o3 s3 ≤ 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hN1_eq : ((fa : ℤ) - 2) = ((fac : ℤ) - 2) + 6 * k1 := by omega
  have hN2_eq : ((fb : ℤ) - 4) = ((fbc : ℤ) - 4) + 6 * k2 := by omega
  have hN3_eq : ((fc : ℤ) - 1) = ((fcc : ℤ) - 1) + 6 * k3 := by omega
  have hm1_eq : (((fa : ℤ) - 2) - 1) = (((fac : ℤ) - 2) - 1) + 6 * k1 := by omega
  have hm2_eq : (((fb : ℤ) - 4) - (if delB = -2 then 1 else 0)) =
      (((fbc : ℤ) - 4) - (if delB = -2 then 1 else 0)) + 6 * k2 := by split_ifs <;> omega
  have hm3_eq : (if delC = 1 then (fc : ℤ) - 1 else (fc : ℤ) - 2) =
      (if delC = 1 then (fcc : ℤ) - 1 else (fcc : ℤ) - 2) + 6 * k3 := by split_ifs <;> omega
  have ht1 := bin3BOk_transfer (B3 := b3 - 3) (B1 := b1) (k := k1) (by omega) hk10
    (by omega) (by omega) (by omega) hok1
  have ht2 := bin3BOk_transfer (B3 := b3 - 3) (B1 := b1) (k := k2) (by omega) hk20
    (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; omega))
    (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; omega))
    (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; omega)) hok2
  have ht3 := bin3BOk_transfer (B3 := b3 - 3) (B1 := b1) (k := k3) (by omega) hk30
    (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; omega))
    (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; omega))
    (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; omega)) hok3
  rw [← hN1_eq, ← hm1_eq] at ht1
  rw [← hN2_eq, ← hm2_eq] at ht2
  rw [← hN3_eq, ← hm3_eq] at ht3
  have hnn1 := r1LossI_nonneg ((fac : ℤ) - 2) 0 1 o1 s1
  have hnn2 := r1LossI_nonneg ((fbc : ℤ) - 4) (delB / 2) (-(delB / 2)) o2 s2
  have hnn3 := r1LossI_nonneg ((fcc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) o3 s3
  have hA_sum : (0 : ℤ) + delB / 2 + (if delC = 1 then (1 : ℤ) else 0) = 0 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hE_sum : (1 : ℤ) + (-(delB / 2)) + (if delC = 1 then (0 : ℤ) else 1) = 2 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hFL : binLp (fa - 2) 0 1 0 (b3 - 3 : ℕ) o1 s1 +
      binLp (fb - 4) (delB / 2) (-(delB / 2)) 0 (b3 - 3 : ℕ) o2 s2 +
      binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) (b3 - 3 : ℕ) o3 s3 ≤
      ((b3 - 3 : ℕ) + b2 + b1 : ℤ) :=
    auto_FL_3B (C3 := (c3 - 1 : ℕ)) (C2 := (c2 - 2 : ℕ)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp)
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num)
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num)
      (by clear * - hA_sum hfsum hsp_s hd_a hd_b hd_c hbc3 hb3_ge7 hc3_ge; omega)
      (by clear * - hE_sum hfsum hsp_s hosum hd_a hd_b hd_c hbc3 hb3_ge7 hc3_ge; omega)
      (by clear * - ht1 hnn1; omega) (by clear * - ht2 hnn2; omega) (by clear * - ht3 hnn3; omega)
  have hFR : ((b3 - 3 : ℕ) + b2 + b1 : ℤ) ≤
      binRp (fa - 2) 0 1 ((fa - 2) - 1) b1 o1 s1 +
      binRp (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) b1 o2 s2 +
      binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then fc - 1 else fc - 2) b1 o3 s3 := by
    have hr1 := (binRp_props (fa - 2) 0 1 ((fa - 2) - 1) b1 o1 s1).2.2
    have hr2 := (binRp_props (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) b1 o2 s2).2.2
    have hr3 := (binRp_props (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then fc - 1 else fc - 2) b1 o3 s3).2.2
    have hsum_par : (binRp (fa - 2) 0 1 ((fa - 2) - 1) b1 o1 s1 +
        binRp (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) b1 o2 s2 +
        binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then fc - 1 else fc - 2) b1 o3 s3) % 2 =
        ((b3 - 3 : ℕ) + b2 + b1 : ℤ) % 2 :=
      add3_mod2_eq hr1 hr2 hr3 (by clear * - hE_sum hfsum hsp_s hosum hd_a hd_b hb3_ge7; omega)
    apply le_of_mul3_sub5_par _ hsum_par
    have he1 := ht1.2; have he2 := ht2.2; have he3 := ht3.2
    clear * - he1 he2 he3 hls hA_sum hfa hfb hfc hfsum hsp_s hd_a hd_b hd_c hbc3 hc2_ge hb3_ge7; omega
  rcases c4B_of_3bin_bounds_b2_01 (d := d) (fa := fa) (fb := fb) (fc := fc) (s := s)
    (B3 := b3 - 3) (B2 := b2) (B1 := b1) (C3 := c3 - 1) (C2 := c2 - 2)
    (sA := s1) (sB := s2) (sC := s3) (delB := delB) (delC := delC) (o1 := o1) (o2 := o2) (o3 := o3)
    hdel (by omega) (by omega) (by omega) (by omega) hfa hfb hfc (by omega) hsp_s
    (by omega) (by omega) (by omega) ht1.1 ht2.1 ht3.1 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 3 + 3 = b3 by omega],
    by rw [hfz, show c3 - 1 + 1 = c3 by omega, show c2 - 2 + 2 = c2 by omega], hxyz, htr⟩

private lemma close_3B_c432 {d p q t b3 b1 c3 c2 pc qc tc kp kq kt : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (ht11 : 11 ≤ t) (ht_le : t ≤ 3 * b1)
    (hpq : p ≤ q) (hqt : q ≤ t)
    (hc3_ge : 10 ≤ c3) (hc2_ge : 2 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * 0 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * 1 + b1 + 2)
    (hb3_ge7 : 7 ≤ b3) (hb1_ge9 : 9 ≤ b1)
    (hkp_eq : p = pc + 6 * kp) (hkq_eq : q = qc + 6 * kq) (hkt_eq : t = tc + 6 * kt)
    (hkp0 : pc < 10 → kp = 0) (hkq0 : qc < 10 → kq = 0) (hkt0 : tc < 11 → kt = 0)
    (hpc4 : 4 ≤ pc) (_htc5 : 5 ≤ tc) (_hqc2 : 2 ≤ qc)
    (hok1 : bin3BOk ((pc : ℤ) - 2) 0 1 0 (((pc : ℤ) - 2) - 1) 4 0 0 (decide (10 ≤ pc)) = true)
    (hok2 : bin3BOk ((tc : ℤ) - 5) 0 0 0 ((tc : ℤ) - 5) 4 0 0 (decide (11 ≤ tc)) = true)
    (hok3 : bin3BOk ((qc : ℤ) - 1) 0 1 0 ((qc : ℤ) - 2) 4 0 1 (decide (10 ≤ qc)) = true)
    (hls : r1LossI ((pc : ℤ) - 2) 0 1 0 0 + r1LossI ((tc : ℤ) - 5) 0 0 0 0 +
      r1LossI ((qc : ℤ) - 1) 0 1 0 1 ≤ 6) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate 0 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hN1_eq : ((p : ℤ) - 2) = ((pc : ℤ) - 2) + 6 * kp := by omega
  have hm1_eq : (((p : ℤ) - 2) - 1) = (((pc : ℤ) - 2) - 1) + 6 * kp := by omega
  have hN2_eq : (((t - 3 : ℕ) : ℤ) - 2) = ((tc : ℤ) - 5) + 6 * kt := by omega
  have hN3_eq : ((q : ℤ) - 1) = ((qc : ℤ) - 1) + 6 * kq := by omega
  have hm3_eq : ((q : ℤ) - 2) = ((qc : ℤ) - 2) + 6 * kq := by omega
  have ht1 := bin3BOk_transfer (B3 := b3 - 3) (B1 := b1 - 1) (k := kp) (by omega)
    (fun h => hkp0 (by clear * - h; simp at h; omega))
    (by clear * - hpq hqt hd_a hd_b hbc3 hc3_ge hkp_eq hb1_ge9; omega)
    (by clear * - hp2 hpc4 hkp_eq; omega) (by clear * - hp2 hpc4 hkp_eq; omega) hok1
  have ht2 := bin3BOk_transfer (B3 := b3 - 3) (B1 := b1 - 1) (k := kt) (by omega)
    (fun h => hkt0 (by clear * - h; simp at h; omega))
    (by clear * - ht_le hkt_eq hb1_ge9 ht11; omega)
    (by clear * - ht11 hkt_eq; omega) (by clear * - ht11 hkt_eq; omega) hok2
  have ht3 := bin3BOk_transfer (B3 := b3 - 3) (B1 := b1 - 1) (k := kq) (by omega)
    (fun h => hkq0 (by clear * - h; simp at h; omega))
    (by clear * - hqt ht_le hkq_eq hb1_ge9 hq3; omega)
    (by clear * - hq3 hkq_eq; omega) (by clear * - hq3 hkq_eq; omega) hok3
  clear hok1 hok2 hok3
  rw [← hN1_eq, ← hm1_eq] at ht1; rw [← hN2_eq] at ht2; rw [← hN3_eq, ← hm3_eq] at ht3
  have hnn1 := r1LossI_nonneg ((pc : ℤ) - 2) 0 1 0 0
  have hnn2 := r1LossI_nonneg ((tc : ℤ) - 5) 0 0 0 0
  have hnn3 := r1LossI_nonneg ((qc : ℤ) - 1) 0 1 0 1
  have hFL : binLp (p - 2) 0 1 0 (b3 - 3 : ℕ) 0 (0 : ℕ) +
      binLp (((t - 3 : ℕ) : ℤ) - 2) 0 0 0 (b3 - 3 : ℕ) 0 (0 : ℕ) +
      binLp (q - 1) 0 1 0 (b3 - 3 : ℕ) 0 (1 : ℕ) ≤ ((b3 - 3 : ℕ) + (0 : ℕ) + (b1 - 1 : ℕ) : ℤ) :=
    auto_FL_3B (C3 := (c3 - 2 : ℕ)) (C2 := (c2 - 1 : ℕ))
      (by clear * - hb3_ge7; omega) (by decide) (by clear * - hc3_ge; omega)
      (by clear * - hp2 hpc4 hkp_eq; omega) (by clear * - ht11; omega) (by clear * - hq3; omega)
      (by simp) (by simp) (by simp)
      (by clear * - hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9 hc3_ge ht11 hp2 hq3; omega)
      (by clear * - hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9 hc3_ge ht11 hp2 hq3; omega)
      (by simp only [Nat.cast_zero]; clear * - ht1 hnn1; omega)
      (by simp only [Nat.cast_zero]; clear * - ht2 hnn2; omega)
      (by simp only [Nat.cast_one]; clear * - ht3 hnn3; omega)
  have hFR : ((b3 - 3 : ℕ) + (0 : ℕ) + (b1 - 1 : ℕ) : ℤ) ≤
      binRp (p - 2) 0 1 ((p - 2) - 1) (b1 - 1 : ℕ) 0 (0 : ℕ) +
      binRp (((t - 3 : ℕ) : ℤ) - 2) 0 0 (((t - 3 : ℕ) : ℤ) - 2) (b1 - 1 : ℕ) 0 (0 : ℕ) +
      binRp (q - 1) 0 1 (q - 2) (b1 - 1 : ℕ) 0 (1 : ℕ) := by
    have hr1 := (binRp_props (p - 2) 0 1 ((p - 2) - 1) (b1 - 1 : ℕ) 0 (0 : ℕ)).2.2
    have hr2 := (binRp_props (((t - 3 : ℕ) : ℤ) - 2) 0 0 (((t - 3 : ℕ) : ℤ) - 2) (b1 - 1 : ℕ) 0 (0 : ℕ)).2.2
    have hr3 := (binRp_props (q - 1) 0 1 (q - 2) (b1 - 1 : ℕ) 0 (1 : ℕ)).2.2
    have hsum_par : (binRp (p - 2) 0 1 ((p - 2) - 1) (b1 - 1 : ℕ) 0 (0 : ℕ) +
        binRp (((t - 3 : ℕ) : ℤ) - 2) 0 0 (((t - 3 : ℕ) : ℤ) - 2) (b1 - 1 : ℕ) 0 (0 : ℕ) +
        binRp (q - 1) 0 1 (q - 2) (b1 - 1 : ℕ) 0 (1 : ℕ)) % 2 =
        ((b3 - 3 : ℕ) + (0 : ℕ) + (b1 - 1 : ℕ) : ℤ) % 2 :=
      add3_mod2_eq hr1 hr2 hr3 (by clear * - ht11 hd_a hd_b hb3_ge7 hb1_ge9; omega)
    apply le_of_mul3_sub5_par _ hsum_par
    have he1 := ht1.2; have he2 := ht2.2; have he3 := ht3.2
    simp only [Nat.cast_zero, Nat.cast_one]
    clear * - he1 he2 he3 hls hp2 hq3 ht11 hd_a hd_b hd_c hbc3 hc2_ge hb3_ge7 hb1_ge9; omega
  have hz0 : (0 : ℤ) / 2 = 0 := by decide
  have hne2 : (0 : ℤ) ≠ -2 := by decide
  have hne1 : (-1 : ℤ) ≠ 1 := by decide
  rcases c4_32_of_3bin_bounds_b2_01 (d := d) (fa := p) (fb := t) (fc := q) (s := 1)
    (B3 := b3 - 3) (B2 := 0) (B1 := b1 - 1) (C3 := c3 - 2) (C2 := c2 - 1)
    (sA := 0) (sB := 0) (sC := 1) (offA := 2) (offB := 3) (delB := 0) (delC := -1)
    (o1 := 0) (o2 := 0) (o3 := 0) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by decide)
    (by clear * - hpc4 hkp_eq; omega) (by clear * - ht11; omega) (by clear * - hq3; omega)
    (by clear * - hd_a; omega) (by decide)
    (by clear * - hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9 hc3_ge hc2_ge hpc4 hkp_eq ht11 hq3; omega)
    (by clear * - hbc3 hb3_ge7 hb1_ge9 hc3_ge; omega)
    (by clear * - hd_b hd_c hbc3 hb3_ge7 hb1_ge9 hc3_ge hc2_ge; omega)
    (by simp only [Nat.cast_zero]; exact ht1.1)
    (by simp only [hz0, neg_zero, hne2, ↓reduceIte, sub_zero, Nat.cast_zero]; exact ht2.1)
    (by simp only [hne1, ↓reduceIte, Nat.cast_one]; exact ht3.1)
    (by simp only [hz0, neg_zero, hne1, ↓reduceIte]; exact hFL)
    (by simp only [hz0, neg_zero, hne2, hne1, ↓reduceIte, sub_zero]; exact hFR) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
    by rw [hfy, show b3 - 3 + 3 = b3 by clear * - hb3_ge7; omega, show b1 - 1 + 1 = b1 by clear * - hb1_ge9; omega],
    by rw [hfz, show c3 - 2 + 2 = c3 by clear * - hc3_ge; omega, show c2 - 1 + 1 = c2 by clear * - hc2_ge; omega],
    hxyz, htr⟩

private lemma realizable_h1_3B {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb2 : b2 ≤ 1)
    (hc3_ge : 10 ≤ c3) (hc2_ge : 2 ≤ c2) (hc2_le : c2 ≤ 9) (ht_le : t ≤ 3 * b1)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd34 : 34 ≤ d := by omega
  have ht11 : 11 ≤ t := by omega
  have hb3_ge7 : 7 ≤ b3 := by omega
  have hb1_ge9 : 9 ≤ b1 := by omega
  set pc := clampMod p 10 6
  set qc := clampMod q 10 6
  set tc := clampMod t 11 6
  have hpc := clampMod_props (f := p) (base := 10) (m := 6) (by decide)
  have hqc := clampMod_props (f := q) (base := 10) (m := 6) (by decide)
  have htc := clampMod_props (f := t) (base := 11) (m := 6) (by decide)
  rcases hpc.2.2.2 with ⟨kp, hkp_eq, hkp0⟩
  rcases hqc.2.2.2 with ⟨kq, hkq_eq, hkq0⟩
  rcases htc.2.2.2 with ⟨kt, hkt_eq, hkt0⟩
  have hpc_b : 2 ≤ pc ∧ pc < 16 := by
    by_cases h : p < 10
    · have := hpc.2.1 h; omega
    · have := hpc.2.2.1 (by omega); omega
  have hqc_b : 2 ≤ qc ∧ qc < 16 := by
    by_cases h : q < 10
    · have := hqc.2.1 h; omega
    · have := hqc.2.2.1 (by omega); omega
  have htc_b : 11 ≤ tc ∧ tc < 17 := htc.2.2.1 ht11
  have hchk : s3bCheckSN s = true := by
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
    · exact s3bCheckS_1
    · exact s3bCheckS_2
    · exact s3bCheckS_3
  have hnot_pq : ¬ ((pc = 2 ∧ qc = 2) ∨ (pc < 10 ∧ qc < 10 ∧ qc < pc)) := by
    intro hbad; rcases hbad with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
    · have : q = 2 := by have := hkq0 (by omega); omega
      omega
    · have : p = pc := by have := hkp0 h1'; omega
      have : q = qc := by have := hkq0 h2'; omega
      omega
  have h4 := s3bTupleOkN_to_orig (by omega) hb2 hpc_b.1 hqc_b.1 (by clear * - htc_b; omega)
    (s3bCheckSN_at hchk hb2 hpc_b hqc_b htc_b hnot_pq)
  set offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)] with hoffs_def
  set splits : List (ℕ × ℕ × ℕ) :=
    (List.range (s + 1)).flatMap (fun s1 => (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)) with hsplits_def
  have hoffs_mem : ∀ o ∈ offs,
      (o.1 = 0 ∨ o.1 = 1) ∧ (o.2.1 = 0 ∨ o.2.1 = 1) ∧ (o.2.2 = 0 ∨ o.2.2 = 1) ∧ o.1 + o.2.1 + o.2.2 = b2 := by
    intro o ho; rw [hoffs_def] at ho
    split_ifs at ho with hb0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; dsimp only; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl <;> (dsimp only; omega)
  have hsp_mem : ∀ sp ∈ splits, sp.1 + sp.2.1 + sp.2.2 = s := by
    intro sp hsp; rw [hsplits_def] at hsp
    rw [List.mem_flatMap] at hsp; rcases hsp with ⟨s1, hs1m, hs3m⟩
    rw [List.mem_map] at hs3m; rcases hs3m with ⟨s3, hs3r, rfl⟩
    rw [List.mem_range] at hs1m hs3r; dsimp; omega
  unfold s3bTupleOk at h4; dsimp only at h4
  rw [← hoffs_def, ← hsplits_def] at h4
  clear hchk hpc hqc htc
  split_ifs at h4 with hCh3 hC4B
  · clear h4
    rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨cfg, hcfg_m, hCh3⟩
    by_cases hbad : cfg.2.1 < 3
    · rw [if_pos hbad] at hCh3; cases hCh3
    · rw [if_neg hbad] at hCh3
      rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨mode, hmode_m, hCh3⟩
      rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨sp, hsp_m, hCh3⟩
      rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨o, ho_m, hCh3⟩
      have ho_p := hoffs_mem o ho_m; have hsp_s := hsp_mem sp hsp_m
      have hmode_c : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by simp at hmode_m; omega
      simp only [Bool.and_eq_true] at hCh3
      rcases hCh3 with ⟨⟨⟨hb1_ok, hb2_ok⟩, hb3_ok⟩, hloss⟩
      have hloss := of_decide_eq_true hloss
      have hrun : ∀ (f1 f2 f3 fc1 fc2 fc3 k1 k2 k3 : ℕ) (c1 c2' c3' : Bool),
          cfg = (fc1, fc2, fc3, c1, c2', c3') →
          f1 = fc1 + 6 * k1 → f2 = fc2 + 6 * k2 → f3 = fc3 + 6 * k3 →
          (c1 = false → k1 = 0) → (c2' = false → k2 = 0) → (c3' = false → k3 = 0) →
          2 ≤ f1 → 3 ≤ f2 → 2 ≤ f3 → f1 ≤ t → f2 ≤ t → f3 ≤ t → f1 + f2 + f3 = p + q + t →
          ∃ x y z : Perm (Fin d),
            fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
            fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
            fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
            x * y * z = 1 ∧ Transitive x y z := by
        intro f1 f2 f3 fc1 fc2 fc3 k1 k2 k3 c1 c2' c3' hcfg hf1k hf2k hf3k hk10 hk20 hk30
          hf1 hf2 hf3 hf1t hf2t hf3t hfsum
        subst hcfg
        rcases hmode_c with rfl | rfl | rfl | rfl
        · norm_num at hb1_ok hb2_ok hb3_ok hloss
          exact close_3B_ch3 (d1 := 1) (d2 := -2) (d3 := 1) hs3 hb2 hc3_ge hc2_ge ht_le hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
            (Or.inl rfl) (Or.inl rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hk10 hk20 hk30 hf1 hf2 hf3 hf1t hf2t hf3t hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hloss)
        · norm_num at hb1_ok hb2_ok hb3_ok hloss
          exact close_3B_ch3 (d1 := 1) (d2 := 0) (d3 := -1) hs3 hb2 hc3_ge hc2_ge ht_le hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
            (Or.inl rfl) (Or.inr rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hk10 hk20 hk30 hf1 hf2 hf3 hf1t hf2t hf3t hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hloss)
        · norm_num at hb1_ok hb2_ok hb3_ok hloss
          exact close_3B_ch3 (d1 := -1) (d2 := 0) (d3 := 1) hs3 hb2 hc3_ge hc2_ge ht_le hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
            (Or.inr rfl) (Or.inl rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hk10 hk20 hk30 hf1 hf2 hf3 hf1t hf2t hf3t hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hloss)
        · norm_num at hb1_ok hb2_ok hb3_ok hloss
          exact close_3B_ch3 (d1 := -1) (d2 := 2) (d3 := -1) hs3 hb2 hc3_ge hc2_ge ht_le hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
            (Or.inr rfl) (Or.inr rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hk10 hk20 hk30 hf1 hf2 hf3 hf1t hf2t hf3t hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hloss)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcfg_m; rcases hcfg_m with hcfg | hcfg
      · rcases hrun p t q pc tc qc kp kt kq (decide (10 ≤ pc)) (decide (11 ≤ tc)) (decide (10 ≤ qc)) hcfg
            hkp_eq hkt_eq hkq_eq (fun h => hkp0 (by clear * - h; simp at h; omega))
            (fun h => hkt0 (by clear * - h; simp at h; omega))
            (fun h => hkq0 (by clear * - h; simp at h; omega))
            hp2 (by clear * - ht11; omega) (by clear * - hq3; omega)
            (by clear * - hpq hqt; omega) le_rfl (by clear * - hqt; omega) (by clear * -; omega) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
      · exact hrun p q t pc qc tc kp kq kt (decide (10 ≤ pc)) (decide (10 ≤ qc)) (decide (11 ≤ tc)) hcfg
            hkp_eq hkq_eq hkt_eq (fun h => hkp0 (by clear * - h; simp at h; omega))
            (fun h => hkq0 (by clear * - h; simp at h; omega))
            (fun h => hkt0 (by clear * - h; simp at h; omega))
            hp2 hq3 (by clear * - ht11; omega) (by clear * - hpq hqt; omega) (by clear * - hqt; omega) le_rfl (by clear * -; omega)
  · clear h4 hCh3
    rw [List.any_eq_true] at hC4B; rcases hC4B with ⟨cfg, hcfg_m, hC4B⟩
    by_cases hbad : cfg.1 < 4 ∨ cfg.2.1 < 4 ∨ cfg.2.2.1 < 2
    · rw [if_pos hbad] at hC4B; cases hC4B
    · rw [if_neg hbad] at hC4B
      push Not at hbad
      rw [List.any_eq_true] at hC4B; rcases hC4B with ⟨dm, hdm_m, hC4B⟩
      rw [List.any_eq_true] at hC4B; rcases hC4B with ⟨sp, hsp_m, hC4B⟩
      rw [List.any_eq_true] at hC4B; rcases hC4B with ⟨o, ho_m, hC4B⟩
      have ho_p := hoffs_mem o ho_m; have hsp_s := hsp_mem sp hsp_m
      have hdm_c : dm = 0 ∨ dm = 1 := by simp at hdm_m; omega
      simp only [Bool.and_eq_true] at hC4B
      rcases hC4B with ⟨⟨⟨hb1_ok, hb2_ok⟩, hb3_ok⟩, hloss⟩
      have hloss := of_decide_eq_true hloss
      have hrun_c4b : ∀ (fa fb fc fac fbc fcc k1 k2 k3 : ℕ) (c1 c2' c3' : Bool),
          cfg = (fac, fbc, fcc, c1, c2', c3') →
          fa = fac + 6 * k1 → fb = fbc + 6 * k2 → fc = fcc + 6 * k3 →
          (c1 = false → k1 = 0) → (c2' = false → k2 = 0) → (c3' = false → k3 = 0) →
          4 ≤ fa → 4 ≤ fb → 2 ≤ fc → fa ≤ t → fb ≤ t → fc ≤ t → fa + fb + fc = p + q + t →
          ∃ x y z : Perm (Fin d),
            fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
            fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
            fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
            x * y * z = 1 ∧ Transitive x y z := by
        intro fa fb fc fac fbc fcc k1 k2 k3 c1 c2' c3' hcfg hfak hfbk hfck hk10 hk20 hk30
          hfa hfb hfc hfat hfbt hfct hfsum
        subst hcfg
        rcases hdm_c with rfl | rfl
        · norm_num at hb1_ok hb2_ok hb3_ok hloss
          exact close_3B_c4b (delB := 0) (delC := -1) hs3 hb2 hc3_ge hc2_ge ht_le hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
            (Or.inl ⟨rfl, rfl⟩) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hfak hfbk hfck hk10 hk20 hk30 hfa hfb hfc hfat hfbt hfct hfsum
            hb1_ok (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hloss)
        · norm_num at hb1_ok hb2_ok hb3_ok hloss
          exact close_3B_c4b (delB := -2) (delC := 1) hs3 hb2 hc3_ge hc2_ge ht_le hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
            (Or.inr ⟨rfl, rfl⟩) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hfak hfbk hfck hk10 hk20 hk30 hfa hfb hfc hfat hfbt hfct hfsum
            hb1_ok (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hloss)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcfg_m; rcases hcfg_m with hcfg | hcfg | hcfg
      · rcases hrun_c4b p t q pc tc qc kp kt kq (decide (10 ≤ pc)) (decide (11 ≤ tc)) (decide (10 ≤ qc)) hcfg
            hkp_eq hkt_eq hkq_eq (fun h => hkp0 (by clear * - h; simp at h; omega))
            (fun h => hkt0 (by clear * - h; simp at h; omega))
            (fun h => hkq0 (by clear * - h; simp at h; omega))
            (by clear * - hcfg hbad hkp_eq; rw [hcfg] at hbad; dsimp only at hbad; omega)
            (by clear * - ht11; omega) (by clear * - hq3; omega)
            (by clear * - hpq hqt; omega) le_rfl (by clear * - hqt; omega) (by clear * -; omega) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
      · rcases hrun_c4b q t p qc tc pc kq kt kp (decide (10 ≤ qc)) (decide (11 ≤ tc)) (decide (10 ≤ pc)) hcfg
            hkq_eq hkt_eq hkp_eq (fun h => hkq0 (by clear * - h; simp at h; omega))
            (fun h => hkt0 (by clear * - h; simp at h; omega))
            (fun h => hkp0 (by clear * - h; simp at h; omega))
            (by clear * - hcfg hbad hkq_eq; rw [hcfg] at hbad; dsimp only at hbad; omega)
            (by clear * - ht11; omega) hp2
            (by clear * - hqt; omega) le_rfl (by clear * - hpq hqt; omega) (by clear * -; omega) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
      · exact hrun_c4b p q t pc qc tc kp kq kt (decide (10 ≤ pc)) (decide (10 ≤ qc)) (decide (11 ≤ tc)) hcfg
            hkp_eq hkq_eq hkt_eq (fun h => hkp0 (by clear * - h; simp at h; omega))
            (fun h => hkq0 (by clear * - h; simp at h; omega))
            (fun h => hkt0 (by clear * - h; simp at h; omega))
            (by clear * - hcfg hbad hkp_eq; rw [hcfg] at hbad; dsimp only at hbad; omega)
            (by clear * - hcfg hbad hkq_eq; rw [hcfg] at hbad; dsimp only at hbad; omega)
            (by clear * - ht11; omega) (by clear * - hpq hqt; omega) (by clear * - hqt; omega) le_rfl (by clear * -; omega)
  · clear hCh3 hC4B hoffs_def hsplits_def hoffs_mem hsp_mem
    simp only [Bool.and_eq_true] at h4
    rcases h4 with ⟨⟨⟨⟨⟨⟨⟨⟨hs_1, hb2_0⟩, hpc4⟩, htc5⟩, hqc2⟩, hok1⟩, hok2⟩, hok3⟩, hls⟩
    have hs_1 := of_decide_eq_true hs_1; have hb2_0 := of_decide_eq_true hb2_0
    have hpc4 := of_decide_eq_true hpc4; have htc5 := of_decide_eq_true htc5
    have hqc2 := of_decide_eq_true hqc2; have hls := of_decide_eq_true hls
    subst hs_1; subst hb2_0
    exact close_3B_c432 hp2 hq3 ht11 ht_le hpq hqt hc3_ge hc2_ge hd_a hd_b hd_c hbc3 hb3_ge7 hb1_ge9
      hkp_eq hkq_eq hkt_eq hkp0 hkq0 hkt0 hpc4 htc5 hqc2 hok1 hok2 hok3 hls

-- =====================================================================
-- Case 3C (`s in {1, 2, 3}`, `C3 <= 5`, `16 <= c2`)
-- =====================================================================

private def l1GapI (N A E mn B3 o u : ℤ) : ℤ :=
  2 * binLpN N A E mn B3 o u - (N + A - u)

/-- Unconditional mod-4 transfer for Case 3C: adding `4 * k` to `N` and increasing `B3, B1`
    preserves `binLp <= binRp` and keeps `2 * binLp - (N + A - u)` non-increasing! -/
private lemma bin3C_transfer {Nc A E mn mxc B3min B1min o u : ℤ} {B3 B1 k : ℕ}
    (hB3 : B3min ≤ B3) (hB1 : B1min ≤ B1)
    (hok : binLp Nc A E mn B3min o u ≤ binRp Nc A E mxc B1min o u) :
    binLp (Nc + 4 * k) A E mn B3 o u ≤ binRp (Nc + 4 * k) A E (mxc + 4 * k) B1 o u ∧
    2 * binLp (Nc + 4 * k) A E mn B3 o u - (Nc + 4 * k + A - u) ≤ l1GapI Nc A E mn B3min o u := by
  have hL_le : binL (Nc + 4 * k) A E mn B3 u ≤ binL Nc A E mn B3min u + 2 * k := by
    simp only [binL]; omega
  have hR_ge : binR Nc A E mxc B1min u + 2 * k ≤ binR (Nc + 4 * k) A E (mxc + 4 * k) B1 u := by
    simp only [binR]; omega
  have hLp_le : binLp (Nc + 4 * k) A E mn B3 o u ≤ binLp Nc A E mn B3min o u + 2 * k := by
    have hp1 := binLp_props (Nc + 4 * k) A E mn B3 o u
    have hp0 := binLp_props Nc A E mn B3min o u
    clear * - hL_le hp1 hp0; omega
  have hRp_ge : binRp Nc A E mxc B1min o u + 2 * k ≤ binRp (Nc + 4 * k) A E (mxc + 4 * k) B1 o u := by
    have hr1 := binRp_props (Nc + 4 * k) A E (mxc + 4 * k) B1 o u
    have hr0 := binRp_props Nc A E mxc B1min o u
    clear * - hR_ge hr1 hr0; omega
  refine ⟨by clear * - hLp_le hRp_ge hok; omega, ?_⟩
  unfold l1GapI; rw [binLpN_eq]; clear * - hLp_le; omega

/-- Automatic `nB <= FR_p` for Case 3C (`16 <= c2`, covering all 8 `{R1, R3}^3` combinations). -/
private lemma auto_FR_3C {N1 A1 E1 m1 M1 o1 N2 A2 E2 m2 M2 o2 N3 A3 E3 m3 M3 o3 B3 B2 B1 : ℤ}
    {s1 s2 s3 : ℕ}
    (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hN3 : 0 ≤ N3)
    (hAE1 : (A1 = 1 ∧ E1 = 0 ∧ m1 = 1 ∧ M1 = N1) ∨ (A1 = 0 ∧ E1 = 1 ∧ m1 = 0 ∧ M1 = N1 - 1) ∨
      (A1 = -1 ∧ E1 = 1 ∧ m1 = 0 ∧ M1 = N1 - 1) ∨ (A1 = 0 ∧ E1 = 0 ∧ m1 = 0 ∧ M1 = N1) ∨
      (A1 = 1 ∧ E1 = -1 ∧ m1 = 1 ∧ M1 = N1))
    (hAE2 : (A2 = 1 ∧ E2 = 0 ∧ m2 = 1 ∧ M2 = N2) ∨ (A2 = 0 ∧ E2 = 1 ∧ m2 = 0 ∧ M2 = N2 - 1) ∨
      (A2 = -1 ∧ E2 = 1 ∧ m2 = 0 ∧ M2 = N2 - 1) ∨ (A2 = 0 ∧ E2 = 0 ∧ m2 = 0 ∧ M2 = N2) ∨
      (A2 = 1 ∧ E2 = -1 ∧ m2 = 1 ∧ M2 = N2))
    (hAE3 : (A3 = 1 ∧ E3 = 0 ∧ m3 = 1 ∧ M3 = N3) ∨ (A3 = 0 ∧ E3 = 1 ∧ m3 = 0 ∧ M3 = N3 - 1) ∨
      (A3 = -1 ∧ E3 = 1 ∧ m3 = 0 ∧ M3 = N3 - 1) ∨ (A3 = 0 ∧ E3 = 0 ∧ m3 = 0 ∧ M3 = N3) ∨
      (A3 = 1 ∧ E3 = -1 ∧ m3 = 1 ∧ M3 = N3))
    (hpar : (N1 + N2 + N3 + (s1 + s2 + s3 : ℕ) + E1 + E2 + E3 + o1 + o2 + o3) % 2 = (B3 + B2 + B1) % 2)
    (hLR1 : binLp N1 A1 E1 m1 B3 o1 s1 ≤ binRp N1 A1 E1 M1 B1 o1 s1)
    (hLR2 : binLp N2 A2 E2 m2 B3 o2 s2 ≤ binRp N2 A2 E2 M2 B1 o2 s2)
    (hLR3 : binLp N3 A3 E3 m3 B3 o3 s3 ≤ binRp N3 A3 E3 M3 B1 o3 s3)
    (hv0 : 6 * (B3 + B2 + B1) - 11 ≤ 2 * ((2 * N1 + A1 - s1) + (2 * N2 + A2 - s2) + (2 * N3 + A3 - s3) - 15))
    (hv10 : 6 * (B3 + B2 + B1) - 11 ≤ 3 * (N1 + s1 - E1 + B1 - 3) + 2 * (2 * N2 + A2 - s2 - 5) + 2 * (2 * N3 + A3 - s3 - 5))
    (hv11 : 6 * (B3 + B2 + B1) - 11 ≤ 2 * (2 * N1 + A1 - s1 - 5) + 3 * (N2 + s2 - E2 + B1 - 3) + 2 * (2 * N3 + A3 - s3 - 5))
    (hv12 : 6 * (B3 + B2 + B1) - 11 ≤ 2 * (2 * N1 + A1 - s1 - 5) + 2 * (2 * N2 + A2 - s2 - 5) + 3 * (N3 + s3 - E3 + B1 - 3))
    (hv20 : 6 * (B3 + B2 + B1) - 11 ≤ 2 * (2 * N1 + A1 - s1 - 5) + 3 * (N2 + s2 - E2 + B1 - 3) + 3 * (N3 + s3 - E3 + B1 - 3))
    (hv21 : 6 * (B3 + B2 + B1) - 11 ≤ 3 * (N1 + s1 - E1 + B1 - 3) + 2 * (2 * N2 + A2 - s2 - 5) + 3 * (N3 + s3 - E3 + B1 - 3))
    (hv22 : 6 * (B3 + B2 + B1) - 11 ≤ 3 * (N1 + s1 - E1 + B1 - 3) + 3 * (N2 + s2 - E2 + B1 - 3) + 2 * (2 * N3 + A3 - s3 - 5))
    (hv3 : 6 * (B3 + B2 + B1) - 11 ≤ 3 * ((N1 + s1 - E1 + B1) + (N2 + s2 - E2 + B1) + (N3 + s3 - E3 + B1) - 9)) :
    B3 + B2 + B1 ≤ binRp N1 A1 E1 M1 B1 o1 s1 + binRp N2 A2 E2 M2 B1 o2 s2 + binRp N3 A3 E3 M3 B1 o3 s3 := by
  have h1 := binRp_min_R1_R3 hN1 (Int.natCast_nonneg s1) hAE1 hLR1
  have h2 := binRp_min_R1_R3 hN2 (Int.natCast_nonneg s2) hAE2 hLR2
  have h3 := binRp_min_R1_R3 hN3 (Int.natCast_nonneg s3) hAE3 hLR3
  have hp1 := (binRp_props N1 A1 E1 M1 B1 o1 s1).2.2
  have hp2 := (binRp_props N2 A2 E2 M2 B1 o2 s2).2.2
  have hp3 := (binRp_props N3 A3 E3 M3 B1 o3 s3).2.2
  have hsum_par : (binRp N1 A1 E1 M1 B1 o1 s1 + binRp N2 A2 E2 M2 B1 o2 s2 + binRp N3 A3 E3 M3 B1 o3 s3) % 2 =
      (B3 + B2 + B1) % 2 :=
    add3_mod2_eq hp1 hp2 hp3 (by clear * - hpar; omega)
  apply le_of_mul6_sub11_par _ hsum_par
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · clear * - h1 h2 h3 hv0; omega
  · clear * - h1 h2 h3 hv12; omega
  · clear * - h1 h2 h3 hv11; omega
  · clear * - h1 h2 h3 hv20; omega
  · clear * - h1 h2 h3 hv10; omega
  · clear * - h1 h2 h3 hv21; omega
  · clear * - h1 h2 h3 hv22; omega
  · clear * - h1 h2 h3 hv3; omega

private def s3cTupleOk (s C3 b2 pc qc tc : ℕ) : Bool :=
  let offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)]
  let splits : List (ℕ × ℕ × ℕ) :=
    (List.range (s + 1)).flatMap fun s1 =>
      (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)
  let okCh3 := [(pc, tc, qc), (pc, qc, tc)].any fun perm : ℕ × ℕ × ℕ =>
    let f1 := perm.1; let f2 := perm.2.1; let f3 := perm.2.2
    if f2 < 3 then false else
    [1, 2, 3, 4].any fun mode =>
      let d1 : ℤ := if mode = 1 ∨ mode = 2 then 1 else -1
      let d3 : ℤ := if mode = 1 ∨ mode = 3 then 1 else -1
      let d2 : ℤ := -(d1 + d3)
      let A1 : ℤ := if d1 = 1 then 1 else 0; let E1 : ℤ := if d1 = 1 then 0 else 1
      let m1 : ℤ := if d1 = 1 then 1 else 0; let M1 : ℤ := if d1 = 1 then (f1 : ℤ) - 1 else (f1 : ℤ) - 2
      let A2 : ℤ := d2 / 2; let E2 : ℤ := -(d2 / 2)
      let m2 : ℤ := if d2 = 2 then 1 else 0; let M2 : ℤ := ((f2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)
      let A3 : ℤ := if d3 = 1 then 1 else 0; let E3 : ℤ := if d3 = 1 then 0 else 1
      let m3 : ℤ := if d3 = 1 then 1 else 0; let M3 : ℤ := if d3 = 1 then (f3 : ℤ) - 1 else (f3 : ℤ) - 2
      splits.any fun sp : ℕ × ℕ × ℕ =>
        offs.any fun o : ℕ × ℕ × ℕ =>
          decide (binLpN ((f1 : ℤ) - 1) A1 E1 m1 8 o.1 sp.1 ≤ binRpN ((f1 : ℤ) - 1) A1 E1 M1 8 o.1 sp.1) &&
          decide (binLpN ((f2 : ℤ) - 3) A2 E2 m2 8 o.2.1 sp.2.1 ≤ binRpN ((f2 : ℤ) - 3) A2 E2 M2 8 o.2.1 sp.2.1) &&
          decide (binLpN ((f3 : ℤ) - 1) A3 E3 m3 8 o.2.2 sp.2.2 ≤ binRpN ((f3 : ℤ) - 1) A3 E3 M3 8 o.2.2 sp.2.2) &&
          decide (l1GapI ((f1 : ℤ) - 1) A1 E1 m1 8 o.1 sp.1 + l1GapI ((f2 : ℤ) - 3) A2 E2 m2 8 o.2.1 sp.2.1 +
            l1GapI ((f3 : ℤ) - 1) A3 E3 m3 8 o.2.2 sp.2.2 ≤ (C3 : ℤ) + 3)
  if okCh3 then true else
  let c4Perms : List (ℕ × ℕ × ℕ) :=
    if s = 1 then [(pc, tc, qc), (qc, tc, pc), (pc, qc, tc)] else [(pc, tc, qc), (qc, tc, pc)]
  c4Perms.any fun perm : ℕ × ℕ × ℕ =>
    let fa := perm.1; let fb := perm.2.1; let fc := perm.2.2
    if fa < 4 ∨ fb < 4 ∨ fc < 2 then false else
    [0, 1].any fun dm =>
      let delB : ℤ := if dm = 0 then 0 else -2
      let delC : ℤ := if dm = 0 then -1 else 1
      let A2 : ℤ := delB / 2; let E2 : ℤ := -(delB / 2)
      let M2 : ℤ := ((fb : ℤ) - 4) - (if delB = -2 then 1 else 0)
      let A3 : ℤ := if delC = 1 then 1 else 0; let E3 : ℤ := if delC = 1 then 0 else 1
      let m3 : ℤ := if delC = 1 then 1 else 0; let M3 : ℤ := if delC = 1 then (fc : ℤ) - 1 else (fc : ℤ) - 2
      splits.any fun sp : ℕ × ℕ × ℕ =>
        offs.any fun o : ℕ × ℕ × ℕ =>
          decide (binLpN ((fa : ℤ) - 2) 0 1 0 7 o.1 sp.1 ≤ binRpN ((fa : ℤ) - 2) 0 1 (((fa : ℤ) - 2) - 1) 8 o.1 sp.1) &&
          decide (binLpN ((fb : ℤ) - 4) A2 E2 0 7 o.2.1 sp.2.1 ≤ binRpN ((fb : ℤ) - 4) A2 E2 M2 8 o.2.1 sp.2.1) &&
          decide (binLpN ((fc : ℤ) - 1) A3 E3 m3 7 o.2.2 sp.2.2 ≤ binRpN ((fc : ℤ) - 1) A3 E3 M3 8 o.2.2 sp.2.2) &&
          decide (l1GapI ((fa : ℤ) - 2) 0 1 0 7 o.1 sp.1 + l1GapI ((fb : ℤ) - 4) A2 E2 0 7 o.2.1 sp.2.1 +
            l1GapI ((fc : ℤ) - 1) A3 E3 m3 7 o.2.2 sp.2.2 ≤ (C3 : ℤ) + 4)

private def check3CStep (N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3min rhsBase s1 s2 s3 o1 o2 o3 : ℕ) : Bool :=
  let L1 := binLp6 N1 a11 e11 m11 B3min o1 s1
  cond (Nat.ble L1 (binRp6 N1 a11 e11 d11 8 o1 s1))
    (let L2 := binLp6 N2 a12 e12 m12 B3min o2 s2
     cond (Nat.ble L2 (binRp6 N2 a12 e12 d12 8 o2 s2))
       (let L3 := binLp6 N3 a13 e13 m13 B3min o3 s3
        cond (Nat.ble L3 (binRp6 N3 a13 e13 d13 8 o3 s3))
          (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul 2 (Nat.add (Nat.add L1 L2) L3)) s1) s2) s3)
                   (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add rhsBase N1) a11) N2) a12) N3) a13))
          false) false) false

private lemma check3CStep_sound {N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3min rhs s1 s2 s3 o1 o2 o3 : ℕ}
    {A1 E1 M1 A2 E2 M2 A3 E3 M3 : ℤ}
    (ha1 : A1 = (a11 : ℤ) - 1) (he1 : E1 = (e11 : ℤ) - 1) (hd1 : M1 = (N1 : ℤ) - d11) (he1l : e11 ≤ 2) (hd1l : d11 ≤ 1) (hs1 : s1 ≤ 14)
    (ha2 : A2 = (a12 : ℤ) - 1) (he2 : E2 = (e12 : ℤ) - 1) (hd2 : M2 = (N2 : ℤ) - d12) (he2l : e12 ≤ 2) (hd2l : d12 ≤ 1) (hs2 : s2 ≤ 14)
    (ha3 : A3 = (a13 : ℤ) - 1) (he3 : E3 = (e13 : ℤ) - 1) (hd3 : M3 = (N3 : ℤ) - d13) (he3l : e13 ≤ 2) (hd3l : d13 ≤ 1) (hs3 : s3 ≤ 14)
    (hok : check3CStep N1 a11 e11 m11 d11 N2 a12 e12 m12 d12 N3 a13 e13 m13 d13 B3min (rhs + 33) s1 s2 s3 o1 o2 o3 = true) :
    binLpN N1 A1 E1 m11 B3min o1 s1 ≤ binRpN N1 A1 E1 M1 8 o1 s1 ∧
    binLpN N2 A2 E2 m12 B3min o2 s2 ≤ binRpN N2 A2 E2 M2 8 o2 s2 ∧
    binLpN N3 A3 E3 m13 B3min o3 s3 ≤ binRpN N3 A3 E3 M3 8 o3 s3 ∧
    l1GapI N1 A1 E1 m11 B3min o1 s1 + l1GapI N2 A2 E2 m12 B3min o2 s2 + l1GapI N3 A3 E3 m13 B3min o3 s3 ≤ (rhs : ℤ) := by
  unfold check3CStep at hok; dsimp only at hok; simp only [nat_add_eq, nat_mul_eq] at hok
  cases h1 : Nat.ble (binLp6 N1 a11 e11 m11 B3min o1 s1) (binRp6 N1 a11 e11 d11 8 o1 s1)
  · simp [h1] at hok
  simp only [h1, cond_true] at hok
  cases h2 : Nat.ble (binLp6 N2 a12 e12 m12 B3min o2 s2) (binRp6 N2 a12 e12 d12 8 o2 s2)
  · simp [h2] at hok
  simp only [h2, cond_true] at hok
  cases h3 : Nat.ble (binLp6 N3 a13 e13 m13 B3min o3 s3) (binRp6 N3 a13 e13 d13 8 o3 s3)
  · simp [h3] at hok
  simp only [h3, cond_true] at hok
  have h1' := Nat.ble_eq.mp h1; have h2' := Nat.ble_eq.mp h2; have h3' := Nat.ble_eq.mp h3
  have h4' := Nat.ble_eq.mp hok
  have eL1 := binLp6_eq (N := N1) (a1 := a11) (e1 := e11) (mn := m11) (B3 := B3min) (o := o1) (u := s1) ha1 he1 he1l
  have eR1 := binRp6_eq (N := N1) (a1 := a11) (e1 := e11) (mxd := d11) (B1 := 8) (o := o1) (u := s1) ha1 he1 hd1 he1l hd1l hs1
  have eL2 := binLp6_eq (N := N2) (a1 := a12) (e1 := e12) (mn := m12) (B3 := B3min) (o := o2) (u := s2) ha2 he2 he2l
  have eR2 := binRp6_eq (N := N2) (a1 := a12) (e1 := e12) (mxd := d12) (B1 := 8) (o := o2) (u := s2) ha2 he2 hd2 he2l hd2l hs2
  have eL3 := binLp6_eq (N := N3) (a1 := a13) (e1 := e13) (mn := m13) (B3 := B3min) (o := o3) (u := s3) ha3 he3 he3l
  have eR3 := binRp6_eq (N := N3) (a1 := a13) (e1 := e13) (mxd := d13) (B1 := 8) (o := o3) (u := s3) ha3 he3 hd3 he3l hd3l hs3
  simp only [Nat.cast_ofNat] at eR1 eR2 eR3
  unfold l1GapI
  clear * - ha1 ha2 ha3 h1' h2' h3' h4' eL1 eR1 eL2 eR2 eL3 eR3; omega

private def s3cTupleOkN (s C3 b2 pc qc tc : ℕ) : Bool :=
  cond (anyList [(pc, tc, qc), (pc, qc, tc)] fun perm =>
    let f1 := perm.1; let f2 := perm.2.1; let f3 := perm.2.2
    cond (Nat.ble 3 f2)
      (anyList [1, 2, 3, 4] fun mode =>
        anyList (s3Splits s) fun sp =>
          anyList (s3Offs b2) fun o =>
            match mode with
            | 1 => check3CStep (Nat.sub f1 1) 2 1 1 0 (Nat.sub f2 3) 0 2 0 1 (Nat.sub f3 1) 2 1 1 0 8 (Nat.add C3 36) sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
            | 2 => check3CStep (Nat.sub f1 1) 2 1 1 0 (Nat.sub f2 3) 1 1 0 0 (Nat.sub f3 1) 1 2 0 1 8 (Nat.add C3 36) sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
            | 3 => check3CStep (Nat.sub f1 1) 1 2 0 1 (Nat.sub f2 3) 1 1 0 0 (Nat.sub f3 1) 2 1 1 0 8 (Nat.add C3 36) sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
            | _ => check3CStep (Nat.sub f1 1) 1 2 0 1 (Nat.sub f2 3) 2 0 1 0 (Nat.sub f3 1) 1 2 0 1 8 (Nat.add C3 36) sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2)
      false)
    true
    (anyList (cond (Nat.beq s 1) [(pc, tc, qc), (qc, tc, pc), (pc, qc, tc)] [(pc, tc, qc), (qc, tc, pc)]) fun perm =>
      let fa := perm.1; let fb := perm.2.1; let fc := perm.2.2
      cond (Nat.ble 4 fa) (cond (Nat.ble 4 fb) (cond (Nat.ble 2 fc)
        (anyList [0, 1] fun dm =>
          anyList (s3Splits s) fun sp =>
            anyList (s3Offs b2) fun o =>
              match dm with
              | 0 => check3CStep (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 4) 1 1 0 0 (Nat.sub fc 1) 1 2 0 1 7 (Nat.add C3 37) sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2
              | _ => check3CStep (Nat.sub fa 2) 1 2 0 1 (Nat.sub fb 4) 0 2 0 1 (Nat.sub fc 1) 2 1 1 0 7 (Nat.add C3 37) sp.1 sp.2.1 sp.2.2 o.1 o.2.1 o.2.2)
        false) false) false)

private lemma s3cTupleOkN_to_orig {s C3 b2 pc qc tc : ℕ}
    (hs : s = 1 ∨ s = 2 ∨ s = 3) (hb2 : b2 ≤ 1)
    (hpc : 2 ≤ pc) (hqc : 2 ≤ qc) (htc : 10 ≤ tc)
    (hok : s3cTupleOkN s C3 b2 pc qc tc = true) :
    s3cTupleOk s C3 b2 pc qc tc = true := by
  unfold s3cTupleOkN at hok; simp only [nat_sub_eq, nat_add_eq] at hok
  set offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)] with hoffs_def
  set c4Perms : List (ℕ × ℕ × ℕ) :=
    if s = 1 then [(pc, tc, qc), (qc, tc, pc), (pc, qc, tc)] else [(pc, tc, qc), (qc, tc, pc)] with hc4p_def
  unfold s3cTupleOk; dsimp only; rw [← hoffs_def, ← hc4p_def]
  rcases cond_true_true hok with h1 | h2
  · rcases anyList_true h1 with ⟨perm, hpm, h1⟩
    rcases cond_false_true h1 with ⟨hf2, h1⟩
    have hf2' : 3 ≤ perm.2.1 := Nat.ble_eq.mp hf2
    have hf13 : 1 ≤ perm.1 ∧ 1 ≤ perm.2.2 := by simp at hpm; rcases hpm with rfl | rfl <;> (dsimp only; omega)
    rcases anyList_true h1 with ⟨mode, hmm, h1⟩
    rcases anyList_true h1 with ⟨sp, hspm, h1⟩
    rcases anyList_true h1 with ⟨o, hom, h1⟩
    have hm : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by simp at hmm; omega
    have hspl := s3Splits_le hs sp hspm
    rw [if_pos]
    rw [List.any_eq_true]; refine ⟨perm, hpm, ?_⟩
    rw [if_neg (by omega)]
    refine List.any_eq_true.mpr ⟨mode, hmm, List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm,
      List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, ?_⟩⟩⟩
    have hc1 : ((perm.1 - 1 : ℕ) : ℤ) = (perm.1 : ℤ) - 1 := by omega
    have hc2 : ((perm.2.1 - 3 : ℕ) : ℤ) = (perm.2.1 : ℤ) - 3 := by omega
    have hc3 : ((perm.2.2 - 1 : ℕ) : ℤ) = (perm.2.2 : ℤ) - 1 := by omega
    have hrhs : ((C3 + 3 : ℕ) : ℤ) = (C3 : ℤ) + 3 := by push_cast; rfl
    have h36 : C3 + 36 = C3 + 3 + 33 := by omega
    rw [h36] at h1
    rcases hm with rfl | rfl | rfl | rfl
    · have r := check3CStep_sound (rhs := C3 + 3) (A1 := 1) (E1 := 0) (M1 := ((perm.1 - 1 : ℕ) : ℤ))
        (A2 := -1) (E2 := 1) (M2 := ((perm.2.1 - 3 : ℕ) : ℤ) - 1) (A3 := 1) (E3 := 0) (M3 := ((perm.2.2 - 1 : ℕ) : ℤ))
        rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
        rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h1
      rw [hc1, hc2, hc3, hrhs] at r; norm_num at r ⊢; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    · have r := check3CStep_sound (rhs := C3 + 3) (A1 := 1) (E1 := 0) (M1 := ((perm.1 - 1 : ℕ) : ℤ))
        (A2 := 0) (E2 := 0) (M2 := ((perm.2.1 - 3 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((perm.2.2 - 1 : ℕ) : ℤ) - 1)
        rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
        rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h1
      rw [hc1, hc2, hc3, hrhs] at r; norm_num at r ⊢; simp only [sub_sub] at r; norm_num at r; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    · have r := check3CStep_sound (rhs := C3 + 3) (A1 := 0) (E1 := 1) (M1 := ((perm.1 - 1 : ℕ) : ℤ) - 1)
        (A2 := 0) (E2 := 0) (M2 := ((perm.2.1 - 3 : ℕ) : ℤ)) (A3 := 1) (E3 := 0) (M3 := ((perm.2.2 - 1 : ℕ) : ℤ))
        rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
        rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h1
      rw [hc1, hc2, hc3, hrhs] at r; norm_num at r ⊢; simp only [sub_sub] at r; norm_num at r; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
    · have r := check3CStep_sound (rhs := C3 + 3) (A1 := 0) (E1 := 1) (M1 := ((perm.1 - 1 : ℕ) : ℤ) - 1)
        (A2 := 1) (E2 := -1) (M2 := ((perm.2.1 - 3 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((perm.2.2 - 1 : ℕ) : ℤ) - 1)
        rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
        rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h1
      rw [hc1, hc2, hc3, hrhs] at r; norm_num at r ⊢; simp only [sub_sub] at r; norm_num at r; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]
  · split_ifs with h1'
    · rfl
    · have hlist_eq : cond (Nat.beq s 1) [(pc, tc, qc), (qc, tc, pc), (pc, qc, tc)] [(pc, tc, qc), (qc, tc, pc)] = c4Perms := by
        rw [hc4p_def]
        by_cases hs1 : s = 1
        · rw [nbeq_true hs1, cond_true, if_pos hs1]
        · rw [nbeq_false hs1, cond_false, if_neg hs1]
      rw [hlist_eq] at h2
      rcases anyList_true h2 with ⟨perm, hpm, h2⟩
      rcases cond_false_true h2 with ⟨hfa, h2⟩
      rcases cond_false_true h2 with ⟨hfb, h2⟩
      rcases cond_false_true h2 with ⟨hfc, h2⟩
      have hfa' : 4 ≤ perm.1 := Nat.ble_eq.mp hfa
      have hfb' : 4 ≤ perm.2.1 := Nat.ble_eq.mp hfb
      have hfc' : 2 ≤ perm.2.2 := Nat.ble_eq.mp hfc
      rcases anyList_true h2 with ⟨dm, hdmm, h2⟩
      rcases anyList_true h2 with ⟨sp, hspm, h2⟩
      rcases anyList_true h2 with ⟨o, hom, h2⟩
      have hdm : dm = 0 ∨ dm = 1 := by simp at hdmm; omega
      have hspl := s3Splits_le hs sp hspm
      rw [List.any_eq_true]; refine ⟨perm, hpm, ?_⟩
      rw [if_neg (by omega)]
      refine List.any_eq_true.mpr ⟨dm, hdmm, List.any_eq_true.mpr ⟨sp, s3Splits_sub hs sp hspm,
        List.any_eq_true.mpr ⟨o, hoffs_def ▸ s3Offs_sub hb2 o hom, ?_⟩⟩⟩
      have hc1 : ((perm.1 - 2 : ℕ) : ℤ) = (perm.1 : ℤ) - 2 := by omega
      have hc2 : ((perm.2.1 - 4 : ℕ) : ℤ) = (perm.2.1 : ℤ) - 4 := by omega
      have hc3 : ((perm.2.2 - 1 : ℕ) : ℤ) = (perm.2.2 : ℤ) - 1 := by omega
      have hrhs : ((C3 + 4 : ℕ) : ℤ) = (C3 : ℤ) + 4 := by push_cast; rfl
      have h37 : C3 + 37 = C3 + 4 + 33 := by omega
      rw [h37] at h2
      rcases hdm with rfl | rfl
      · have r := check3CStep_sound (rhs := C3 + 4) (A1 := 0) (E1 := 1) (M1 := ((perm.1 - 2 : ℕ) : ℤ) - 1)
          (A2 := 0) (E2 := 0) (M2 := ((perm.2.1 - 4 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (M3 := ((perm.2.2 - 1 : ℕ) : ℤ) - 1)
          rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
          rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h2
        rw [hc1, hc2, hc3, hrhs] at r; norm_num at r ⊢
        have hr3 : binLpN ((perm.2.2 : ℤ) - 1) 0 1 0 7 o.2.2 sp.2.2 ≤
            binRpN ((perm.2.2 : ℤ) - 1) 0 1 ((perm.2.2 : ℤ) - 2) 8 o.2.2 sp.2.2 := by
          simpa [sub_sub] using r.2.2.1
        simp [r.1, r.2.1, hr3, r.2.2.2]
      · have r := check3CStep_sound (rhs := C3 + 4) (A1 := 0) (E1 := 1) (M1 := ((perm.1 - 2 : ℕ) : ℤ) - 1)
          (A2 := -1) (E2 := 1) (M2 := ((perm.2.1 - 4 : ℕ) : ℤ) - 1) (A3 := 1) (E3 := 0) (M3 := ((perm.2.2 - 1 : ℕ) : ℤ))
          rfl rfl (by omega) (by decide) (by decide) hspl.1 rfl rfl (by omega) (by decide) (by decide) hspl.2.1
          rfl rfl (by omega) (by decide) (by decide) hspl.2.2 h2
        rw [hc1, hc2, hc3, hrhs] at r; norm_num at r ⊢; simp [r.1, r.2.1, r.2.2.1, r.2.2.2]

private def s3cCheckSN (s : ℕ) : Bool :=
  allNat 6 fun C3 =>
    cond (Nat.ble s (Nat.add C3 1))
      (allNat 2 fun b2 =>
        allNat 12 fun pc0 =>
          let pc := Nat.add pc0 2
          allNat 12 fun qc0 =>
            let qc := Nat.add qc0 2
            cond (cond (Nat.beq pc 2) (Nat.beq qc 2) false) true
              (cond (cond (Nat.ble pc 9) (cond (Nat.ble qc 9) (Nat.ble (Nat.add qc 1) pc) false) false) true
                (allNat 4 fun tc0 =>
                  let tc := Nat.add tc0 10
                  cond (Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.add pc qc) tc) s) 2) (Nat.mod C3 2))
                    (s3cTupleOkN s C3 b2 pc qc tc) true))) true

private lemma s3cCheckSN_at {s C3 b2 pc qc tc : ℕ}
    (hchk : s3cCheckSN s = true)
    (hC3 : C3 < 6) (hsC3 : s ≤ C3 + 1) (hb2 : b2 ≤ 1)
    (hpc : 2 ≤ pc ∧ pc < 14) (hqc : 2 ≤ qc ∧ qc < 14) (htc : 10 ≤ tc ∧ tc < 14)
    (hnot_pq : ¬ ((pc = 2 ∧ qc = 2) ∨ (pc < 10 ∧ qc < 10 ∧ qc < pc)))
    (hpar : (pc + qc + tc + s) % 2 = C3 % 2) :
    s3cTupleOkN s C3 b2 pc qc tc = true := by
  unfold s3cCheckSN at hchk
  have h0 := allNat_true hchk C3 hC3
  dsimp only at h0; simp only [nat_add_eq] at h0
  rw [nble_true hsC3, cond_true] at h0
  have h1 := allNat_true h0 b2 (by omega)
  have h2 := allNat_true h1 (pc - 2) (by omega)
  have h3 := allNat_true h2 (qc - 2) (by omega)
  rw [show pc - 2 + 2 = pc by omega, show qc - 2 + 2 = qc by omega] at h3
  have hf1 : cond (Nat.beq pc 2) (Nat.beq qc 2) false = false := by
    by_cases h : pc = 2
    · rw [nbeq_true h, cond_true, nbeq_false (by omega)]
    · rw [nbeq_false h, cond_false]
  have hf2 : cond (Nat.ble pc 9) (cond (Nat.ble qc 9) (Nat.ble (qc + 1) pc) false) false = false := by
    by_cases hp9 : pc ≤ 9
    · rw [nble_true hp9, cond_true]
      by_cases hq9 : qc ≤ 9
      · rw [nble_true hq9, cond_true, nble_false (by omega)]
      · rw [nble_false hq9, cond_false]
    · rw [nble_false hp9, cond_false]
  rw [hf1, cond_false, hf2, cond_false] at h3
  have h4 := allNat_true h3 (tc - 10) (by omega)
  simp only [nat_mod_eq] at h4
  rw [show tc - 10 + 10 = tc by omega, nbeq_true hpar, cond_true] at h4
  exact h4

private lemma s3cCheckS_1 : s3cCheckSN 1 = true := by decide +kernel

private lemma s3cCheckS_2 : s3cCheckSN 2 = true := by decide +kernel

private lemma s3cCheckS_3 : s3cCheckSN 3 = true := by decide +kernel

private lemma close_3C_ch3 {d p q t s b3 b2 b1 c3 c2 f1 f2 f3 fc1 fc2 fc3 k1 k2 k3 s1 s2 s3 o1 o2 o3 : ℕ}
    {d1 d2 d3 : ℤ}
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb2 : b2 ≤ 1) (hc3_gt : s < c3) (hc3_le : c3 ≤ 7) (hc2_ge : 16 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hb3_ge10 : 10 ≤ b3) (hb1_ge8 : 8 ≤ b1)
    (hd1 : d1 = 1 ∨ d1 = -1) (hd3 : d3 = 1 ∨ d3 = -1) (hd2 : d1 + d2 + d3 = 0)
    (_ho1 : o1 = 0 ∨ o1 = 1) (_ho2 : o2 = 0 ∨ o2 = 1) (_ho3 : o3 = 0 ∨ o3 = 1) (hosum : o1 + o2 + o3 = b2)
    (hsp_s : s1 + s2 + s3 = s)
    (hf1k : f1 = fc1 + 4 * k1) (hf2k : f2 = fc2 + 4 * k2) (hf3k : f3 = fc3 + 4 * k3)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3) (hfbig : 12 ≤ f2 ∨ 12 ≤ f3)
    (hfsum : f1 + f2 + f3 = p + q + t)
    (hok1 : binLp ((fc1 : ℤ) - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) 8 o1 s1 ≤
      binRp ((fc1 : ℤ) - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then (fc1 : ℤ) - 1 else (fc1 : ℤ) - 2) 8 o1 s1)
    (hok2 : binLp ((fc2 : ℤ) - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) 8 o2 s2 ≤
      binRp ((fc2 : ℤ) - 3) (d2 / 2) (-(d2 / 2)) (((fc2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)) 8 o2 s2)
    (hok3 : binLp ((fc3 : ℤ) - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) 8 o3 s3 ≤
      binRp ((fc3 : ℤ) - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then (fc3 : ℤ) - 1 else (fc3 : ℤ) - 2) 8 o3 s3)
    (hgp : l1GapI ((fc1 : ℤ) - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) 8 o1 s1 +
      l1GapI ((fc2 : ℤ) - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) 8 o2 s2 +
      l1GapI ((fc3 : ℤ) - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) 8 o3 s3 ≤ ((c3 - 2 : ℕ) : ℤ) + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hN1_eq : ((f1 : ℤ) - 1) = ((fc1 : ℤ) - 1) + 4 * k1 := by omega
  have hN2_eq : ((f2 : ℤ) - 3) = ((fc2 : ℤ) - 3) + 4 * k2 := by omega
  have hN3_eq : ((f3 : ℤ) - 1) = ((fc3 : ℤ) - 1) + 4 * k3 := by omega
  have hm1_eq : (if d1 = 1 then (f1 : ℤ) - 1 else (f1 : ℤ) - 2) =
      (if d1 = 1 then (fc1 : ℤ) - 1 else (fc1 : ℤ) - 2) + 4 * k1 := by split_ifs <;> omega
  have hm2_eq : (((f2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)) =
      (((fc2 : ℤ) - 3) - (if d2 = -2 then 1 else 0)) + 4 * k2 := by split_ifs <;> omega
  have hm3_eq : (if d3 = 1 then (f3 : ℤ) - 1 else (f3 : ℤ) - 2) =
      (if d3 = 1 then (fc3 : ℤ) - 1 else (fc3 : ℤ) - 2) + 4 * k3 := by split_ifs <;> omega
  have hd2_cases : d2 = -2 ∨ d2 = 0 ∨ d2 = 2 := by clear * - hd1 hd3 hd2; omega
  have ht1 := bin3C_transfer (B3 := b3 - 2) (B1 := b1) (k := k1) (by omega) (by omega) hok1
  have ht2 := bin3C_transfer (B3 := b3 - 2) (B1 := b1) (k := k2) (by omega) (by omega) hok2
  have ht3 := bin3C_transfer (B3 := b3 - 2) (B1 := b1) (k := k3) (by omega) (by omega) hok3
  clear hok1 hok2 hok3
  rw [← hN1_eq, ← hm1_eq] at ht1
  rw [← hN2_eq, ← hm2_eq] at ht2
  rw [← hN3_eq, ← hm3_eq] at ht3
  have hAE_all := del3_sum_AE hd1 hd3 hd2
  have hA_sum := hAE_all.1
  have hE_sum := hAE_all.2.1
  have hFL : binLp (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) o1 s1 +
      binLp (f2 - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) o2 s2 +
      binLp (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) o3 s3 ≤
      ((b3 - 2 : ℕ) + b2 + b1 : ℤ) := by
    have hp1 := (binLp_props (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) o1 s1).2.2
    have hp2 := (binLp_props (f2 - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) o2 s2).2.2
    have hp3 := (binLp_props (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) o3 s3).2.2
    have hsum_par : (binLp (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then 1 else 0) (b3 - 2 : ℕ) o1 s1 +
        binLp (f2 - 3) (d2 / 2) (-(d2 / 2)) (if d2 = 2 then 1 else 0) (b3 - 2 : ℕ) o2 s2 +
        binLp (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then 1 else 0) (b3 - 2 : ℕ) o3 s3) % 2 =
        ((b3 - 2 : ℕ) + b2 + b1 : ℤ) % 2 :=
      add3_mod2_eq hp1 hp2 hp3 (by clear * - hE_sum hfsum hsp_s hosum hd_a hd_b hb3_ge10; omega)
    apply le_of_mul2_add3_par _ hsum_par
    have hg1 := ht1.2; have hg2 := ht2.2; have hg3 := ht3.2
    clear * - hg1 hg2 hg3 hgp hA_sum hf1 hf2 hf3 hfsum hsp_s hd_a hd_b hd_c hbc3 hb3_ge10 hs1 hc3_gt; omega
  clear hgp
  have hFR : ((b3 - 2 : ℕ) + b2 + b1 : ℤ) ≤
      binRp (f1 - 1) (if d1 = 1 then 1 else 0) (if d1 = 1 then 0 else 1) (if d1 = 1 then f1 - 1 else f1 - 2) b1 o1 s1 +
      binRp (f2 - 3) (d2 / 2) (-(d2 / 2)) ((f2 - 3) - (if d2 = -2 then 1 else 0)) b1 o2 s2 +
      binRp (f3 - 1) (if d3 = 1 then 1 else 0) (if d3 = 1 then 0 else 1) (if d3 = 1 then f3 - 1 else f3 - 2) b1 o3 s3 := by
    obtain ⟨A1, hA1⟩ : ∃ x : ℤ, x = (if d1 = 1 then 1 else 0) := ⟨_, rfl⟩
    obtain ⟨E1, hE1⟩ : ∃ x : ℤ, x = (if d1 = 1 then 0 else 1) := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ x : ℤ, x = d2 / 2 := ⟨_, rfl⟩
    obtain ⟨A3, hA3⟩ : ∃ x : ℤ, x = (if d3 = 1 then 1 else 0) := ⟨_, rfl⟩
    obtain ⟨E3, hE3⟩ : ∃ x : ℤ, x = (if d3 = 1 then 0 else 1) := ⟨_, rfl⟩
    rw [← hA1, ← hE1, ← hA2, ← hA3, ← hE3] at hAE_all
    rw [← hA1, ← hA2, ← hA3] at hA_sum
    rw [← hE1, ← hA2, ← hE3] at hE_sum
    have hfd : f1 + f2 + f3 + s = 3 * b3 + 2 * b2 + b1 := by clear * - hfsum hd_a hd_b; omega
    have hcd : 3 * c3 + 2 * c2 = 3 * b3 + 2 * b2 + b1 := hd_c.trans hd_b.symm
    refine auto_FR_3C (by clear * - hf1; omega) (by clear * - hf2; omega) (by clear * - hf3; omega)
      (by
        rcases hd1 with rfl | rfl
        · left; simp
        · right; left; simp; omega)
      (by rcases hd2_cases with rfl | rfl | rfl <;> norm_num)
      (by
        rcases hd3 with rfl | rfl
        · left; simp
        · right; left; simp; omega)
      (by rw [← hE1, ← hA2, ← hE3]; clear * - hE_sum hfd hsp_s hosum hb3_ge10; omega)
      ht1.1 ht2.1 ht3.1
      (by rw [← hA1, ← hA2, ← hA3]; clear * - hA_sum hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hb3_ge10 hc3_gt hb1_ge8; omega)
      (by rw [← hE1, ← hA2, ← hA3]; clear * - hAE_all hf1 hf2 hf3 hfbig hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | h <;> omega)
      (by rw [← hA1, ← hA2, ← hA3]; clear * - hAE_all hf1 hf2 hf3 hfbig hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | h <;> omega)
      (by rw [← hA1, ← hA2, ← hE3]; clear * - hAE_all hf1 hf2 hf3 hfbig hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | h <;> omega)
      (by rw [← hA1, ← hA2, ← hE3]; clear * - hAE_all hf1 hf2 hf3 hfbig hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | h <;> omega)
      (by rw [← hE1, ← hA2, ← hE3]; clear * - hAE_all hf1 hf2 hf3 hfbig hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | h <;> omega)
      (by rw [← hE1, ← hA2, ← hA3]; clear * - hAE_all hf1 hf2 hf3 hfbig hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | h <;> omega)
      (by rw [← hE1, ← hA2, ← hE3]; clear * - hE_sum hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; omega)
  rcases chain3_of_3bin_bounds_b2_01 (d := d) (f1 := f1) (f2 := f2) (f3 := f3) (s := s)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
    (s1 := s1) (s2 := s2) (s3 := s3) (del1 := d1) (del2 := d2) (del3 := d3) (o1 := o1) (o2 := o2) (o3 := o3)
    hd1 hd3 hd2 (by clear * - hosum hb2; omega) (by clear * - hosum hb2; omega)
    (by clear * - hosum hb2; omega) (by clear * - hosum; omega)
    hf1 hf2 hf3 (by clear * - hfsum hd_a; omega) hsp_s
    (by clear * - hfsum hd_a hd_b hd_c hbc3 hb3_ge10 hs1 hc3_gt hf1 hf2 hf3; omega)
    (by clear * - hbc3 hb3_ge10 hs1 hc3_gt; omega)
    (by clear * - hd_b hd_c hbc3 hb3_ge10 hs1 hc3_gt; omega)
    ht1.1 ht2.1 ht3.1 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 2 + 2 = b3 by clear * - hb3_ge10; omega],
    by rw [hfz, show c3 - 2 + 2 = c3 by clear * - hs1 hc3_gt; omega], hxyz, htr⟩

private lemma close_3C_c4b {d p q t s b3 b2 b1 c3 c2 fa fb fc fac fbc fcc k1 k2 k3 s1 s2 s3 o1 o2 o3 : ℕ}
    {delB delC : ℤ}
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb2 : b2 ≤ 1) (hc3_gt : s < c3) (hc3_le : c3 ≤ 7) (hc2_ge : 16 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hb3_ge10 : 10 ≤ b3) (hb1_ge8 : 8 ≤ b1)
    (hdel : (delB = 0 ∧ delC = -1) ∨ (delB = -2 ∧ delC = 1))
    (_ho1 : o1 = 0 ∨ o1 = 1) (_ho2 : o2 = 0 ∨ o2 = 1) (_ho3 : o3 = 0 ∨ o3 = 1) (hosum : o1 + o2 + o3 = b2)
    (hsp_s : s1 + s2 + s3 = s)
    (hfak : fa = fac + 4 * k1) (hfbk : fb = fbc + 4 * k2) (hfck : fc = fcc + 4 * k3)
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hfc : 2 ≤ fc) (hfbig : 12 ≤ fb ∨ (s = 1 ∧ 12 ≤ fc))
    (hfsum : fa + fb + fc = p + q + t)
    (hok1 : binLp ((fac : ℤ) - 2) 0 1 0 7 o1 s1 ≤ binRp ((fac : ℤ) - 2) 0 1 (((fac : ℤ) - 2) - 1) 8 o1 s1)
    (hok2 : binLp ((fbc : ℤ) - 4) (delB / 2) (-(delB / 2)) 0 7 o2 s2 ≤
      binRp ((fbc : ℤ) - 4) (delB / 2) (-(delB / 2)) (((fbc : ℤ) - 4) - (if delB = -2 then 1 else 0)) 8 o2 s2)
    (hok3 : binLp ((fcc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) 7 o3 s3 ≤
      binRp ((fcc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then (fcc : ℤ) - 1 else (fcc : ℤ) - 2) 8 o3 s3)
    (hgp : l1GapI ((fac : ℤ) - 2) 0 1 0 7 o1 s1 +
      l1GapI ((fbc : ℤ) - 4) (delB / 2) (-(delB / 2)) 0 7 o2 s2 +
      l1GapI ((fcc : ℤ) - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) 7 o3 s3 ≤ ((c3 - 2 : ℕ) : ℤ) + 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hN1_eq : ((fa : ℤ) - 2) = ((fac : ℤ) - 2) + 4 * k1 := by omega
  have hN2_eq : ((fb : ℤ) - 4) = ((fbc : ℤ) - 4) + 4 * k2 := by omega
  have hN3_eq : ((fc : ℤ) - 1) = ((fcc : ℤ) - 1) + 4 * k3 := by omega
  have hm1_eq : (((fa : ℤ) - 2) - 1) = (((fac : ℤ) - 2) - 1) + 4 * k1 := by omega
  have hm2_eq : (((fb : ℤ) - 4) - (if delB = -2 then 1 else 0)) =
      (((fbc : ℤ) - 4) - (if delB = -2 then 1 else 0)) + 4 * k2 := by split_ifs <;> omega
  have hm3_eq : (if delC = 1 then (fc : ℤ) - 1 else (fc : ℤ) - 2) =
      (if delC = 1 then (fcc : ℤ) - 1 else (fcc : ℤ) - 2) + 4 * k3 := by split_ifs <;> omega
  have ht1 := bin3C_transfer (B3 := b3 - 3) (B1 := b1) (k := k1) (by omega) (by omega) hok1
  have ht2 := bin3C_transfer (B3 := b3 - 3) (B1 := b1) (k := k2) (by omega) (by omega) hok2
  have ht3 := bin3C_transfer (B3 := b3 - 3) (B1 := b1) (k := k3) (by omega) (by omega) hok3
  clear hok1 hok2 hok3
  rw [← hN1_eq, ← hm1_eq] at ht1
  rw [← hN2_eq, ← hm2_eq] at ht2
  rw [← hN3_eq, ← hm3_eq] at ht3
  have hA_sum : (0 : ℤ) + delB / 2 + (if delC = 1 then (1 : ℤ) else 0) = 0 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hE_sum : (1 : ℤ) + (-(delB / 2)) + (if delC = 1 then (0 : ℤ) else 1) = 2 := by
    rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hFL : binLp (fa - 2) 0 1 0 (b3 - 3 : ℕ) o1 s1 +
      binLp (fb - 4) (delB / 2) (-(delB / 2)) 0 (b3 - 3 : ℕ) o2 s2 +
      binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) (b3 - 3 : ℕ) o3 s3 ≤
      ((b3 - 3 : ℕ) + b2 + b1 : ℤ) := by
    have hp1 := (binLp_props (fa - 2) 0 1 0 (b3 - 3 : ℕ) o1 s1).2.2
    have hp2 := (binLp_props (fb - 4) (delB / 2) (-(delB / 2)) 0 (b3 - 3 : ℕ) o2 s2).2.2
    have hp3 := (binLp_props (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) (b3 - 3 : ℕ) o3 s3).2.2
    have hsum_par : (binLp (fa - 2) 0 1 0 (b3 - 3 : ℕ) o1 s1 +
        binLp (fb - 4) (delB / 2) (-(delB / 2)) 0 (b3 - 3 : ℕ) o2 s2 +
        binLp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then 1 else 0) (b3 - 3 : ℕ) o3 s3) % 2 =
        ((b3 - 3 : ℕ) + b2 + b1 : ℤ) % 2 :=
      add3_mod2_eq hp1 hp2 hp3 (by clear * - hE_sum hfsum hsp_s hosum hd_a hd_b hb3_ge10; omega)
    apply le_of_mul2_add3_par _ hsum_par
    have hg1 := ht1.2; have hg2 := ht2.2; have hg3 := ht3.2
    clear * - hg1 hg2 hg3 hgp hA_sum hfa hfb hfc hfsum hsp_s hd_a hd_b hd_c hbc3 hb3_ge10 hs1 hc3_gt; omega
  clear hgp
  have hFR : ((b3 - 3 : ℕ) + b2 + b1 : ℤ) ≤
      binRp (fa - 2) 0 1 ((fa - 2) - 1) b1 o1 s1 +
      binRp (fb - 4) (delB / 2) (-(delB / 2)) ((fb - 4) - (if delB = -2 then 1 else 0)) b1 o2 s2 +
      binRp (fc - 1) (if delC = 1 then 1 else 0) (if delC = 1 then 0 else 1) (if delC = 1 then fc - 1 else fc - 2) b1 o3 s3 := by
    have hfd : fa + fb + fc + s = 3 * b3 + 2 * b2 + b1 := by clear * - hfsum hd_a hd_b; omega
    have hcd : 3 * c3 + 2 * c2 = 3 * b3 + 2 * b2 + b1 := hd_c.trans hd_b.symm
    exact auto_FR_3C (by clear * - hfa; omega) (by clear * - hfb; omega) (by clear * - hfc; omega)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num)
      (by
        rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; left; norm_num; omega
        · left; norm_num)
      (by clear * - hE_sum hfd hsp_s hosum hb3_ge10; omega)
      ht1.1 ht2.1 ht3.1
      (by clear * - hA_sum hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hb3_ge10 hb1_ge8; omega)
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; clear * - hfa hfb hfc hfbig hfd hcd hbc3 hsp_s hosum hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | ⟨hs1', h⟩ <;> omega))
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; clear * - hfa hfb hfc hfbig hfd hcd hbc3 hsp_s hosum hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | ⟨hs1', h⟩ <;> omega))
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; clear * - hfa hfb hfc hfbig hfd hcd hbc3 hsp_s hosum hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | ⟨hs1', h⟩ <;> omega))
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; clear * - hfa hfb hfc hfbig hfd hcd hbc3 hsp_s hosum hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | ⟨hs1', h⟩ <;> omega))
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; clear * - hfa hfb hfc hfbig hfd hcd hbc3 hsp_s hosum hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | ⟨hs1', h⟩ <;> omega))
      (by rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; clear * - hfa hfb hfc hfbig hfd hcd hbc3 hsp_s hosum hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; rcases hfbig with h | ⟨hs1', h⟩ <;> omega))
      (by clear * - hE_sum hfd hcd hbc3 hsp_s hc2_ge hs1 hs3 hc3_gt hc3_le hb3_ge10 hb1_ge8 hb2; omega)
  rcases c4B_of_3bin_bounds_b2_01 (d := d) (fa := fa) (fb := fb) (fc := fc) (s := s)
    (B3 := b3 - 3) (B2 := b2) (B1 := b1) (C3 := c3 - 1) (C2 := c2 - 2)
    (sA := s1) (sB := s2) (sC := s3) (delB := delB) (delC := delC) (o1 := o1) (o2 := o2) (o3 := o3)
    hdel (by clear * - hosum hb2; omega) (by clear * - hosum hb2; omega)
    (by clear * - hosum hb2; omega) (by clear * - hosum; omega) hfa hfb hfc (by clear * - hfsum hd_a; omega) hsp_s
    (by clear * - hfsum hd_a hd_b hd_c hbc3 hb3_ge10 hs1 hc3_gt hc2_ge hfa hfb hfc; omega)
    (by clear * - hbc3 hb3_ge10 hs1 hc3_gt; omega)
    (by clear * - hd_b hd_c hbc3 hb3_ge10 hs1 hc3_gt hc2_ge; omega) ht1.1 ht2.1 ht3.1 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 3 + 3 = b3 by clear * - hb3_ge10; omega],
    by rw [hfz, show c3 - 1 + 1 = c3 by clear * - hs1 hc3_gt; omega,
      show c2 - 2 + 2 = c2 by clear * - hc2_ge; omega], hxyz, htr⟩

private lemma realizable_h1_3C {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb3_gt : s < b3) (hb2 : b2 ≤ 1)
    (hc3_gt : s < c3) (hc3_le : c3 ≤ 7) (hc2_ge : 16 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd38 : 38 ≤ d := by omega
  have ht12 : 12 ≤ t := by omega
  have hb3_ge10 : 10 ≤ b3 := by omega
  have hb1_ge8 : 8 ≤ b1 := by omega
  obtain ⟨pc, hpc_def⟩ : ∃ x, x = clampMod p 10 4 := ⟨_, rfl⟩
  obtain ⟨qc, hqc_def⟩ : ∃ x, x = clampMod q 10 4 := ⟨_, rfl⟩
  obtain ⟨tc, htc_def⟩ : ∃ x, x = clampMod t 10 4 := ⟨_, rfl⟩
  have hpc := clampMod_props (f := p) (base := 10) (m := 4) (by decide)
  have hqc := clampMod_props (f := q) (base := 10) (m := 4) (by decide)
  have htc := clampMod_props (f := t) (base := 10) (m := 4) (by decide)
  rw [← hpc_def] at hpc; rw [← hqc_def] at hqc; rw [← htc_def] at htc
  clear hpc_def hqc_def htc_def
  rcases hpc.2.2.2 with ⟨kp, hkp_eq, hkp0⟩
  rcases hqc.2.2.2 with ⟨kq, hkq_eq, hkq0⟩
  rcases htc.2.2.2 with ⟨kt, hkt_eq, hkt0⟩
  have hpc_b : 2 ≤ pc ∧ pc < 14 := by
    by_cases h : p < 10
    · have := hpc.2.1 h; omega
    · have := hpc.2.2.1 (by omega); omega
  have hqc_b : 2 ≤ qc ∧ qc < 14 := by
    by_cases h : q < 10
    · have := hqc.2.1 h; omega
    · have := hqc.2.2.1 (by omega); omega
  have htc_b : 10 ≤ tc ∧ tc < 14 := htc.2.2.1 (by omega)
  have hchk : s3cCheckSN s = true := by
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
    · exact s3cCheckS_1
    · exact s3cCheckS_2
    · exact s3cCheckS_3
  have hnot_pq : ¬ ((pc = 2 ∧ qc = 2) ∨ (pc < 10 ∧ qc < 10 ∧ qc < pc)) := by
    intro hbad; rcases hbad with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
    · have := hkq0 (by clear * - h2'; omega); clear * - this hkq_eq h2' hq3; omega
    · have hp0 := hkp0 h1'; have hq0 := hkq0 h2'; clear * - hp0 hq0 hkp_eq hkq_eq hpq h3'; omega
  have h4 := s3cTupleOkN_to_orig (by omega) hb2 hpc_b.1 hqc_b.1 htc_b.1
    (s3cCheckSN_at (C3 := c3 - 2) hchk (by clear * - hc3_le; omega) (by clear * - hs1 hc3_gt; omega) hb2 hpc_b hqc_b htc_b hnot_pq
      (by clear * - hkp_eq hkq_eq hkt_eq hd_a hd_c hs1 hc3_gt; omega))
  set offs : List (ℕ × ℕ × ℕ) := if b2 = 0 then [(0, 0, 0)] else [(0, 1, 0), (1, 0, 0), (0, 0, 1)] with hoffs_def
  set splits : List (ℕ × ℕ × ℕ) :=
    (List.range (s + 1)).flatMap (fun s1 => (List.range (s + 1 - s1)).map fun s3 => (s1, s - s1 - s3, s3)) with hsplits_def
  set c4Perms : List (ℕ × ℕ × ℕ) :=
    if s = 1 then [(pc, tc, qc), (qc, tc, pc), (pc, qc, tc)] else [(pc, tc, qc), (qc, tc, pc)] with hc4p_def
  have hoffs_mem : ∀ o ∈ offs,
      (o.1 = 0 ∨ o.1 = 1) ∧ (o.2.1 = 0 ∨ o.2.1 = 1) ∧ (o.2.2 = 0 ∨ o.2.2 = 1) ∧ o.1 + o.2.1 + o.2.2 = b2 := by
    intro o ho; rw [hoffs_def] at ho
    split_ifs at ho with hb0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; dsimp only; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl <;> (dsimp only; omega)
  have hsp_mem : ∀ sp ∈ splits, sp.1 + sp.2.1 + sp.2.2 = s := by
    intro sp hsp; rw [hsplits_def] at hsp
    rw [List.mem_flatMap] at hsp; rcases hsp with ⟨s1, hs1m, hs3m⟩
    rw [List.mem_map] at hs3m; rcases hs3m with ⟨s3, hs3r, rfl⟩
    rw [List.mem_range] at hs1m hs3r; dsimp; omega
  unfold s3cTupleOk at h4; dsimp only at h4
  rw [← hoffs_def, ← hsplits_def, ← hc4p_def] at h4
  clear hchk hpc hqc htc
  split_ifs at h4 with hCh3
  · clear h4
    rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨perm, hpm, hCh3⟩
    by_cases hbad : perm.2.1 < 3
    · rw [if_pos hbad] at hCh3; cases hCh3
    · rw [if_neg hbad] at hCh3
      rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨mode, hmode_m, hCh3⟩
      rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨sp, hsp_m, hCh3⟩
      rw [List.any_eq_true] at hCh3; rcases hCh3 with ⟨o, ho_m, hCh3⟩
      have ho_p := hoffs_mem o ho_m; have hsp_s := hsp_mem sp hsp_m
      have hmode_c : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by simp at hmode_m; omega
      simp only [Bool.and_eq_true] at hCh3
      rcases hCh3 with ⟨⟨⟨hb1_ok, hb2_ok⟩, hb3_ok⟩, hgap⟩
      have hb1_ok := of_decide_eq_true hb1_ok; have hb2_ok := of_decide_eq_true hb2_ok
      have hb3_ok := of_decide_eq_true hb3_ok; have hgap := of_decide_eq_true hgap
      simp only [binLpN_eq, binRpN_eq] at hb1_ok hb2_ok hb3_ok
      have hrun_ch3 : ∀ (f1 f2 f3 fc1 fc2 fc3 k1 k2 k3 : ℕ),
          perm = (fc1, fc2, fc3) →
          f1 = fc1 + 4 * k1 → f2 = fc2 + 4 * k2 → f3 = fc3 + 4 * k3 →
          2 ≤ f1 → 3 ≤ f2 → 2 ≤ f3 → (12 ≤ f2 ∨ 12 ≤ f3) → f1 + f2 + f3 = p + q + t →
          ∃ x y z : Perm (Fin d),
            fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
            fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
            fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
            x * y * z = 1 ∧ Transitive x y z := by
        intro f1 f2 f3 fc1 fc2 fc3 k1 k2 k3 hperm hf1k hf2k hf3k hf1 hf2 hf3 hfbig hfsum
        subst hperm
        rcases hmode_c with rfl | rfl | rfl | rfl
        · norm_num at hb1_ok hb2_ok hb3_ok hgap
          exact close_3C_ch3 (d1 := 1) (d2 := -2) (d3 := 1) hs1 hs3 hb2 hc3_gt hc3_le hc2_ge hd_a hd_b hd_c hbc3 hb3_ge10 hb1_ge8
            (Or.inl rfl) (Or.inl rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hf1 hf2 hf3 hfbig hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hgap)
        · norm_num at hb1_ok hb2_ok hb3_ok hgap
          exact close_3C_ch3 (d1 := 1) (d2 := 0) (d3 := -1) hs1 hs3 hb2 hc3_gt hc3_le hc2_ge hd_a hd_b hd_c hbc3 hb3_ge10 hb1_ge8
            (Or.inl rfl) (Or.inr rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hf1 hf2 hf3 hfbig hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hgap)
        · norm_num at hb1_ok hb2_ok hb3_ok hgap
          exact close_3C_ch3 (d1 := -1) (d2 := 0) (d3 := 1) hs1 hs3 hb2 hc3_gt hc3_le hc2_ge hd_a hd_b hd_c hbc3 hb3_ge10 hb1_ge8
            (Or.inr rfl) (Or.inl rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hf1 hf2 hf3 hfbig hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hgap)
        · norm_num at hb1_ok hb2_ok hb3_ok hgap
          exact close_3C_ch3 (d1 := -1) (d2 := 2) (d3 := -1) hs1 hs3 hb2 hc3_gt hc3_le hc2_ge hd_a hd_b hd_c hbc3 hb3_ge10 hb1_ge8
            (Or.inr rfl) (Or.inr rfl) (by norm_num) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hf1k hf2k hf3k hf1 hf2 hf3 hfbig hfsum
            (by norm_num; exact hb1_ok) (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hgap)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm; rcases hpm with hpm | hpm
      · rcases hrun_ch3 p t q pc tc qc kp kt kq hpm hkp_eq hkt_eq hkq_eq hp2 (by omega) (by omega)
            (Or.inl ht12) (by omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
      · exact hrun_ch3 p q t pc qc tc kp kq kt hpm hkp_eq hkq_eq hkt_eq hp2 hq3 (by omega)
            (Or.inr ht12) (by omega)
  · clear hCh3
    rw [List.any_eq_true] at h4; rcases h4 with ⟨perm, hpm, h4⟩
    by_cases hbad : perm.1 < 4 ∨ perm.2.1 < 4 ∨ perm.2.2 < 2
    · rw [if_pos hbad] at h4; cases h4
    · rw [if_neg hbad] at h4
      push Not at hbad
      rw [List.any_eq_true] at h4; rcases h4 with ⟨dm, hdm_m, h4⟩
      rw [List.any_eq_true] at h4; rcases h4 with ⟨sp, hsp_m, h4⟩
      rw [List.any_eq_true] at h4; rcases h4 with ⟨o, ho_m, h4⟩
      have ho_p := hoffs_mem o ho_m; have hsp_s := hsp_mem sp hsp_m
      have hdm_c : dm = 0 ∨ dm = 1 := by simp at hdm_m; omega
      simp only [Bool.and_eq_true] at h4
      rcases h4 with ⟨⟨⟨hb1_ok, hb2_ok⟩, hb3_ok⟩, hgap⟩
      have hb1_ok := of_decide_eq_true hb1_ok; have hb2_ok := of_decide_eq_true hb2_ok
      have hb3_ok := of_decide_eq_true hb3_ok; have hgap := of_decide_eq_true hgap
      simp only [binLpN_eq, binRpN_eq] at hb1_ok hb2_ok hb3_ok
      have hrun_c4b : ∀ (fa fb fc fac fbc fcc k1 k2 k3 : ℕ),
          perm = (fac, fbc, fcc) →
          fa = fac + 4 * k1 → fb = fbc + 4 * k2 → fc = fcc + 4 * k3 →
          4 ≤ fa → 4 ≤ fb → 2 ≤ fc → (12 ≤ fb ∨ (s = 1 ∧ 12 ≤ fc)) → fa + fb + fc = p + q + t →
          ∃ x y z : Perm (Fin d),
            fullCycleType x = fa ::ₘ fb ::ₘ fc ::ₘ Multiset.replicate s 1 ∧
            fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
            fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
            x * y * z = 1 ∧ Transitive x y z := by
        intro fa fb fc fac fbc fcc k1 k2 k3 hperm hfak hfbk hfck hfa hfb hfc hfbig hfsum
        subst hperm
        rcases hdm_c with rfl | rfl
        · norm_num at hb1_ok hb2_ok hb3_ok hgap
          exact close_3C_c4b (delB := 0) (delC := -1) hs1 hs3 hb2 hc3_gt hc3_le hc2_ge hd_a hd_b hd_c hbc3 hb3_ge10 hb1_ge8
            (Or.inl ⟨rfl, rfl⟩) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hfak hfbk hfck hfa hfb hfc hfbig hfsum
            hb1_ok (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hgap)
        · norm_num at hb1_ok hb2_ok hb3_ok hgap
          exact close_3C_c4b (delB := -2) (delC := 1) hs1 hs3 hb2 hc3_gt hc3_le hc2_ge hd_a hd_b hd_c hbc3 hb3_ge10 hb1_ge8
            (Or.inr ⟨rfl, rfl⟩) ho_p.1 ho_p.2.1 ho_p.2.2.1 ho_p.2.2.2 hsp_s
            hfak hfbk hfck hfa hfb hfc hfbig hfsum
            hb1_ok (by norm_num; exact hb2_ok) (by norm_num; exact hb3_ok) (by norm_num; exact hgap)
      rw [hc4p_def] at hpm
      split_ifs at hpm with hs_1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm; rcases hpm with hpm | hpm | hpm
        · rcases hrun_c4b p t q pc tc qc kp kt kq hpm hkp_eq hkt_eq hkq_eq
              (by clear * - hpm hbad hkp_eq; rw [hpm] at hbad; dsimp only at hbad; omega)
              (by clear * - ht12; omega) (by clear * - hq3; omega)
              (Or.inl ht12) (by clear * -; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
        · rcases hrun_c4b q t p qc tc pc kq kt kp hpm hkq_eq hkt_eq hkp_eq
              (by clear * - hpm hbad hkq_eq; rw [hpm] at hbad; dsimp only at hbad; omega)
              (by clear * - ht12; omega) hp2
              (Or.inl ht12) (by clear * -; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
        · exact hrun_c4b p q t pc qc tc kp kq kt hpm hkp_eq hkq_eq hkt_eq
              (by clear * - hpm hbad hkp_eq; rw [hpm] at hbad; dsimp only at hbad; omega)
              (by clear * - hpm hbad hkq_eq; rw [hpm] at hbad; dsimp only at hbad; omega)
              (by clear * - ht12; omega) (Or.inr ⟨hs_1, ht12⟩) (by clear * -; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm; rcases hpm with hpm | hpm
        · rcases hrun_c4b p t q pc tc qc kp kt kq hpm hkp_eq hkt_eq hkq_eq
              (by clear * - hpm hbad hkp_eq; rw [hpm] at hbad; dsimp only at hbad; omega)
              (by clear * - ht12; omega) (by clear * - hq3; omega)
              (Or.inl ht12) (by clear * -; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩
        · rcases hrun_c4b q t p qc tc pc kq kt kp hpm hkq_eq hkt_eq hkp_eq
              (by clear * - hpm hbad hkq_eq; rw [hpm] at hbad; dsimp only at hbad; omega)
              (by clear * - ht12; omega) hp2
              (Or.inl ht12) (by clear * -; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel, hfy, hfz, hxyz, htr⟩

/-- Complete Section 3 dispatcher for `s in {1, 2, 3}`, `2 <= b1`, `2 <= c2`. -/
private lemma realizable_h1_s123_b2_01 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hd10 : 10 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hbc_ge : s + 3 ≤ b3 + b2 + b1) (hbc_le : b3 + b2 + b1 + 6 ≤ d)
    (hcc_ge : s + 3 ≤ c3 + c2) (hcc_le : c3 + c2 + 6 ≤ d)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hc2_le9 : c2 ≤ 9
  · by_cases hc3_le9 : c3 ≤ 9
    · exact realizable_h1_3D hd10 (by omega) hp2 hpq hqt hq3 hs1 hs3 hb3_gt hb2 hb1 hc3_gt hc2
        hbc_ge hbc_le hcc_ge hcc_le hd_a hd_b hd_c hbc3 (Or.inl ⟨by omega, hc2_le9⟩)
    · by_cases ht_gt : 3 * b1 + 1 ≤ t
      · exact realizable_h1_3D hd10 (by omega) hp2 hpq hqt hq3 hs1 hs3 hb3_gt hb2 hb1 hc3_gt hc2
          hbc_ge hbc_le hcc_ge hcc_le hd_a hd_b hd_c hbc3 (Or.inr (Or.inr ⟨by omega, hc2_le9, ht_gt⟩))
      · exact realizable_h1_3B hp2 hpq hqt hq3 hs1 hs3 hb2 (by omega) hc2 hc2_le9 (by omega)
          hd_a hd_b hd_c hbc3
  · by_cases hc3_ge8 : 8 ≤ c3
    · exact realizable_h1_3A hp2 hpq hqt hq3 hs1 hs3 hb2 hc3_ge8 (by omega) hd_a hd_b hd_c hbc3
    · by_cases hc2_le15 : c2 ≤ 15
      · exact realizable_h1_3D hd10 (by omega) hp2 hpq hqt hq3 hs1 hs3 hb3_gt hb2 hb1 hc3_gt hc2
          hbc_ge hbc_le hcc_ge hcc_le hd_a hd_b hd_c hbc3 (Or.inr (Or.inl ⟨by omega, hc2_le15⟩))
      · exact realizable_h1_3C hp2 hpq hqt hq3 hs1 hs3 hb3_gt hb2 hc3_gt (by omega) (by omega)
          hd_a hd_b hd_c hbc3



-- =====================================================================
-- Section 4: `4 <= s`, `2 <= b1`, `2 <= c2` (Cases 4A and 4B)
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

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 _hrb2 _hrc2 ha2 hone hb3 hc3 hlt hb2 hint _hal _hbl _hcl _hlcm
  rcases unpack_r3_a_h3 ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, hs1, ha_card, ha_eq, hd_a⟩
  have hsum_card : (a.count 1 + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  rcases unpack_b3c3_h3 hb hc hone.1 hone.2 hb3 hc3 hsum_card with
    ⟨_hb1, _hc3_pos, _hc2_pos, hb_card, hc_card, hb_eq, hc_eq, hd_b, hd_c, hbc3⟩
  rw [ha_eq, hb_eq, hc_eq]
  exact realizable_h1_s123_b2_01 hd10 hp2 hpq_le hqt_le hq3 hs1 hint.2.2 hlt.1 hb2 hint.1 hlt.2 hint.2.1
    (by omega) (by omega) (by omega) (by omega) hd_a hd_b hd_c hbc3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2.solution_impl
