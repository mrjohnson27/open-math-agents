import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- H1.R1.H3.R1.H3.R1.H3: Bounded-3 residual (b2 <= 1, 2 <= b1, 2 <= c2, 4 <= s)
-- Credit: @pokemonlover1234
--
-- Proves H1.R1.H3.R1.H3.R1.H3 (genus-0 r(a) = 3 one-sided-leaf Zieve covers with b <= 3, c <= 3, s < min(b3, c3), b2 <= 1, 2 <= b1, 2 <= c2, 4 <= s) via 4A finite checks (d <= 37) and 4B analytic Mode 1 parity IVT with Strip 1 and Strip 2.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3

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

private lemma max_le_max_add_one {a1 a2 b1 b2 : ℤ} (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) :
    max a1 a2 ≤ max b1 b2 + 1 := by omega

private lemma min_le_min_add_one {a1 a2 b1 b2 : ℤ} (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) :
    min a1 a2 ≤ min b1 b2 + 1 := by omega

private lemma binL_step_le_add_one (N A E mn B3 s : ℤ) :
    binL N A E mn B3 (s + 1) ≤ binL N A E mn B3 s + 1 :=
  max_le_max_add_one
    (max_le_max_add_one (by omega) (by omega))
    (max_le_max_add_one (by omega) (by omega))

private lemma binR_step_le_add_one (N A E mx B1 s : ℤ) :
    binR N A E mx B1 s ≤ binR N A E mx B1 (s + 1) + 1 :=
  min_le_min_add_one
    (min_le_min_add_one (by omega) (by omega))
    (min_le_min_add_one (by omega) (by omega))

/-- Convexity of `{s ≥ 0 : binL s ≤ binR s}` for `B3 + B1 ≥ 1`, `-1 ≤ A ≤ 1`, `E ≤ 1`. -/
private lemma binL_le_binR_convex {N A E mn mx B3 B1 s0 s1 s : ℤ}
    (_hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (hB : 1 ≤ B3 + B1)
    (hs0 : 0 ≤ s0) (_hA1 : -1 ≤ A) (hA2 : A ≤ 1) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s0 ≤ binR N A E mx B1 s0)
    (h1 : binL N A E mn B3 s1 ≤ binR N A E mx B1 s1)
    (hle0 : s0 ≤ s) (hle1 : s ≤ s1) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, max_le_iff] at h0 h1 ⊢
  simp only [le_min_iff] at h0 h1 ⊢
  rcases h0 with ⟨⟨⟨⟨h0_00, _⟩, ⟨h0_02, h0_03⟩⟩, ⟨⟨h0_10, h0_11⟩, ⟨h0_12, h0_13⟩⟩⟩,
    ⟨⟨⟨_, _⟩, ⟨h0_22, h0_23⟩⟩, ⟨⟨_, _⟩, ⟨h0_32, _⟩⟩⟩⟩
  rcases h1 with ⟨⟨⟨⟨_, h1_01⟩, ⟨_, _⟩⟩, ⟨⟨_, h1_11⟩, ⟨_, _⟩⟩⟩,
    ⟨⟨⟨h1_20, h1_21⟩, ⟨_, h1_23⟩⟩, ⟨⟨h1_30, h1_31⟩, ⟨_, _⟩⟩⟩⟩
  refine ⟨⟨⟨⟨h0_00, by clear * - h1_01 hle1; omega⟩,
      ⟨by clear * - h0_02 hle0; omega, by clear * - h0_03 hle0; omega⟩⟩,
    ⟨⟨by clear * - h0_10 hle0; omega,
      by
        by_cases hs0_eq : s = s0
        · rw [hs0_eq]; exact h0_11
        · by_cases hN2 : 2 ≤ N
          · clear * - hN2 hs0 hA2 hle0 hs0_eq; omega
          · by_cases hs1_eq : s = s1
            · rw [hs1_eq]; exact h1_11
            · clear * - hN2 hs0 hA2 hE hle0 hle1 hs0_eq hs1_eq h1_21; omega⟩,
     ⟨by clear * - h0_12 hle0; omega, by clear * - h0_13 hle0; omega⟩⟩⟩,
    ⟨⟨⟨by clear * - h1_20 hle1; omega, by clear * - h1_21 hle1; omega⟩,
      ⟨by clear * - h0_22 hle0; omega,
       by
         have hM0 : 0 ≤ N + s0 - E := by clear * - h0_22; omega
         by_cases hM2 : 2 ≤ N + s - E
         · clear * - hM2 hB1; omega
         · by_cases hs0_eq : s = s0
           · rw [hs0_eq]; exact h0_23
           · by_cases hs1_eq : s = s1
             · rw [hs1_eq]; exact h1_23
             · have hNA : N + A - s0 ≤ 0 := by clear * - h0_12 hM0 hM2 hle0 hs0_eq; omega
               have h2NA : 3 ≤ 2 * N + A - s1 := by clear * - h1_21 hM0 hM2 hle0 hle1 hs0_eq hs1_eq; omega
               clear * - hM0 hM2 hle0 hle1 hs0_eq hs1_eq hs0 hE hNA h2NA; omega⟩⟩,
     ⟨⟨by clear * - h1_30 hle1; omega, by clear * - h1_31 hle1; omega⟩,
      ⟨by clear * - h0_32 hle0; omega, by clear * - hB; omega⟩⟩⟩⟩

/-- Step inequalities for 3-bin discrete IVT:
    - For `B3 + B1 ≥ 2`: `binL(s + 1) ≤ binR(s)` and `binL(s) ≤ binR(s + 1) + 1`.
    - For `B3 + B1 = 1`: `binL(s + 1) ≤ binR(s) + 1` and `binL(s) ≤ binR(s + 1)`. -/
private lemma binL_step_ge2 {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1) (hs : 0 ≤ s) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s ≤ binR N A E mx B1 s)
    (h1 : binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 (s + 1)) :
    binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 s ∧
    binL N A E mn B3 s ≤ binR N A E mx B1 (s + 1) + 1 := by
  refine ⟨?_, le_trans h0 (binR_step_le_add_one N A E mx B1 s)⟩
  simp only [binL, binR, max_le_iff] at h0 h1 ⊢
  simp only [le_min_iff] at h0 h1 ⊢
  rcases h0 with ⟨⟨⟨⟨h0_00, h0_01⟩, ⟨h0_02, h0_03⟩⟩, ⟨⟨h0_10, h0_11⟩, ⟨h0_12, h0_13⟩⟩⟩,
    ⟨⟨⟨_, _⟩, ⟨h0_22, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩
  rcases h1 with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩,
    ⟨⟨⟨h1_20, h1_21⟩, ⟨_, _⟩⟩, ⟨⟨h1_30, h1_31⟩, ⟨_, _⟩⟩⟩⟩
  have hM0 : 0 ≤ N + s - E := by clear * - h0_22; omega
  have hM1 : 1 ≤ N + s - E := by
    by_cases hm : 1 ≤ N + s - E
    · exact hm
    · have hNA : N + A - s ≤ 0 := by clear * - h0_12 hM0 hm; omega
      have h2NA : 3 ≤ 2 * N + A - (s + 1) := by clear * - h1_21 hM0 hm; omega
      clear * - hM0 hm hs hE hNA h2NA; omega
  refine ⟨⟨⟨⟨h0_00, h0_01⟩, ⟨h0_02, h0_03⟩⟩,
      ⟨⟨by clear * - h0_10; omega, by clear * - h0_11; omega⟩,
       ⟨by clear * - h0_12; omega, by clear * - h0_13; omega⟩⟩⟩,
    ⟨⟨⟨h1_20, by clear * - h1_21; omega⟩,
      ⟨by clear * - hM1; omega,
       by
         by_cases hok : (N + (s + 1) - E + 2) / 3 ≤ (N + s - E + B1) / 2
         · exact hok
         · have hMs : (N + s - E = 1 ∨ N + s - E = 3) ∧ B1 = 0 := by clear * - hM1 hB1 hok; omega
           rcases hMs with ⟨hMeq | hMeq, hB1_0⟩
           · have hNA : N + A - s ≤ 0 := by clear * - h0_13 hMeq hB1_0; omega
             have h2NA : 3 ≤ 2 * N + A - (s + 1) := by clear * - h1_21 hMeq; omega
             clear * - hMeq hs hE hNA h2NA; omega
           · have hNA : N + A - s ≤ 2 := by clear * - h0_13 hMeq hB1_0; omega
             have h2NA : 6 ≤ 2 * N + A - (s + 1) := by clear * - h1_21 hMeq; omega
             clear * - hMeq hs hE hNA h2NA; omega⟩⟩,
     ⟨⟨h1_30, by clear * - h1_31; omega⟩,
      ⟨by clear * - hM1 hB3; omega,
       by clear * - h2; omega⟩⟩⟩⟩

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

private lemma binL_pred_le_add_one (N A E mn B3 s : ℤ) :
    binL N A E mn B3 s ≤ binL N A E mn B3 (s + 1) + 1 :=
  max_le_max_add_one
    (max_le_max_add_one (by omega) (by omega))
    (max_le_max_add_one (by omega) (by omega))

private lemma binR_succ_le_add_one (N A E mx B1 s : ℤ) :
    binR N A E mx B1 (s + 1) ≤ binR N A E mx B1 s + 1 :=
  min_le_min_add_one
    (min_le_min_add_one (by omega) (by omega))
    (min_le_min_add_one (by omega) (by omega))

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

/-- Unconditional 1-step Lipschitz bounds for `binLp` and `binRp` (valid even at holes). -/
private lemma binLp_step_mono (N A E mn mx B3 B1 off s : ℤ) :
    binLp N A E mn B3 off (s + 1) ≤ binLp N A E mn B3 off s + 1 ∧
    binLp N A E mn B3 off s ≤ binLp N A E mn B3 off (s + 1) + 1 ∧
    binRp N A E mx B1 off s - 1 ≤ binRp N A E mx B1 off (s + 1) ∧
    binRp N A E mx B1 off (s + 1) - 1 ≤ binRp N A E mx B1 off s := by
  have hL0 := binLp_props N A E mn B3 off s
  have hL1 := binLp_props N A E mn B3 off (s + 1)
  have hR0 := binRp_props N A E mx B1 off s
  have hR1 := binRp_props N A E mx B1 off (s + 1)
  have hLs := binL_step_le_add_one N A E mn B3 s
  have hLp := binL_pred_le_add_one N A E mn B3 s
  have hRs := binR_step_le_add_one N A E mx B1 s
  have hRp := binR_succ_le_add_one N A E mx B1 s
  exact ⟨by clear * - hL0 hL1 hLs; omega, by clear * - hL0 hL1 hLp; omega,
    by clear * - hR0 hR1 hRs; omega, by clear * - hR0 hR1 hRp; omega⟩

/-- No consecutive width-0 drop by `1` at `s1 ≥ 1`: rules out two consecutive parity holes. -/
private lemma binL_no_consec_width0_drop {N A E mn mx B3 B1 s1 x : ℤ}
    (hs1 : 1 ≤ s1) (hA : A ≤ 1) (hE : E ≤ 1)
    (hL1 : binL N A E mn B3 s1 = x) (hR1 : binR N A E mx B1 s1 = x)
    (hL2 : binL N A E mn B3 (s1 + 1) = x - 1) (hR2 : binR N A E mx B1 (s1 + 1) = x - 1) :
    False := by
  have hR1_le : x ≤ (2 * N + A - s1) / 3 := by
    have : binR N A E mx B1 s1 ≤ (2 * N + A - s1) / 3 := by simp [binR]
    omega
  have hL2_ge : (N + (s1 + 1) - E + 2) / 3 ≤ x - 1 := by
    have : (N + (s1 + 1) - E + 2) / 3 ≤ binL N A E mn B3 (s1 + 1) := by simp [binL]
    omega
  have hL1_eq : (N + A - s1 + 1) / 2 = x := by
    have hmn : mn ≤ x - 1 := by
      have : mn ≤ binL N A E mn B3 (s1 + 1) := by simp [binL]
      omega
    have hl2 : (N + s1 - E + 2) / 3 ≤ x - 1 := by clear * - hL2_ge; omega
    have hl3 : (N + s1 - E - B3 + 1) / 2 ≤ x - 1 := by
      have : (N + (s1 + 1) - E - B3 + 1) / 2 ≤ binL N A E mn B3 (s1 + 1) := by simp [binL]
      clear * - this hL2; omega
    have hle : (N + A - s1 + 1) / 2 ≤ x := by
      have : (N + A - s1 + 1) / 2 ≤ binL N A E mn B3 s1 := by simp [binL]
      omega
    have hmax : binL N A E mn B3 s1 = max (max mn ((N + A - s1 + 1) / 2))
        (max ((N + s1 - E + 2) / 3) ((N + s1 - E - B3 + 1) / 2)) := rfl
    clear * - hL1 hmax hmn hl2 hl3 hle; omega
  have hR2_eq : (2 * N + A - (s1 + 1)) / 3 = x - 1 := by
    have hmx : x ≤ mx := by
      have : binR N A E mx B1 s1 ≤ mx := by simp [binR]
      omega
    have hr2 : x ≤ N + (s1 + 1) - E := by
      have : binR N A E mx B1 s1 ≤ N + s1 - E := by simp [binR]
      clear * - this hR1; omega
    have hr3 : x ≤ (N + (s1 + 1) - E + B1) / 2 := by
      have : binR N A E mx B1 s1 ≤ (N + s1 - E + B1) / 2 := by simp [binR]
      clear * - this hR1; omega
    have hge : x - 1 ≤ (2 * N + A - (s1 + 1)) / 3 := by
      have : binR N A E mx B1 (s1 + 1) ≤ (2 * N + A - (s1 + 1)) / 3 := by simp [binR]
      omega
    have hmin : binR N A E mx B1 (s1 + 1) = min (min mx ((2 * N + A - (s1 + 1)) / 3))
        (min (N + (s1 + 1) - E) ((N + (s1 + 1) - E + B1) / 2)) := rfl
    clear * - hR2 hmin hmx hr2 hr3 hge; omega
  clear * - hs1 hA hE hR1_le hL2_ge hL1_eq hR2_eq; omega

/-- Raw-domain 1-step overlap `≤ 1` for `binLp`/`binRp` (valid EVEN across holes when `B3 + B1 ≥ 2`). -/
private lemma binLp_step_raw {N A E mn mx B3 B1 off s : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1) (hs : 0 ≤ s) (hA : A ≤ 1) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s ≤ binR N A E mx B1 s)
    (h1 : binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 (s + 1))
    (hz : s = 0 → binLp N A E mn B3 off 0 ≤ binRp N A E mx B1 off 0) :
    binLp N A E mn B3 off (s + 1) ≤ binRp N A E mx B1 off s + 1 ∧
    binLp N A E mn B3 off s ≤ binRp N A E mx B1 off (s + 1) + 1 := by
  have hstep := binL_step_ge2 hB3 hB1 h2 hs hE h0 h1
  have hL0 := binLp_props N A E mn B3 off s
  have hR0 := binRp_props N A E mx B1 off s
  have hL1 := binLp_props N A E mn B3 off (s + 1)
  have hR1 := binRp_props N A E mx B1 off (s + 1)
  refine ⟨by clear * - hstep hL1 hR0; omega, ?_⟩
  by_cases hle : binL N A E mn B3 s ≤ binR N A E mx B1 (s + 1)
  · clear * - hle hL0 hR1; omega
  · have hEq : binL N A E mn B3 s = binR N A E mx B1 (s + 1) + 1 := by
      clear * - hstep hle; omega
    have hRs := binR_step_le_add_one N A E mx B1 s
    have hLp := binL_pred_le_add_one N A E mn B3 s
    have h0eq : binL N A E mn B3 s = binR N A E mx B1 s := by clear * - h0 hEq hRs; omega
    have h1eq : binL N A E mn B3 (s + 1) = binR N A E mx B1 (s + 1) := by clear * - h1 hEq hLp; omega
    by_cases hs0 : s = 0
    · subst hs0
      have hv0 := (binLp_le_binRp_iff.mp (hz rfl)).2 h0eq
      clear * - hL0 hR1 hEq h0eq hv0; omega
    · exfalso
      exact binL_no_consec_width0_drop (by omega) hA hE rfl h0eq.symm
        (by clear * - hEq h1eq; omega) (by clear * - hEq; omega)

/-- Stepping out of a parity hole strictly shrinks `binLp` by `≥ 1` and grows `binRp` by `≥ 1`. -/
private lemma binLp_hole_step_up {N A E mn mx B3 B1 off s : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1) (hs : 1 ≤ s) (hA : A ≤ 1) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s ≤ binR N A E mx B1 s)
    (h1 : binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 (s + 1))
    (hhole : binRp N A E mx B1 off s < binLp N A E mn B3 off s) :
    binLp N A E mn B3 off (s + 1) ≤ binLp N A E mn B3 off s - 1 ∧
    binRp N A E mx B1 off s + 1 ≤ binRp N A E mx B1 off (s + 1) := by
  have hL0 := binLp_props N A E mn B3 off s
  have hR0 := binRp_props N A E mx B1 off s
  have hL1 := binLp_props N A E mn B3 off (s + 1)
  have hR1 := binRp_props N A E mx B1 off (s + 1)
  have h0eq : binL N A E mn B3 s = binR N A E mx B1 s ∧
      binL N A E mn B3 s % 2 ≠ (N + s + E + off) % 2 := by
    by_contra hneg; push Not at hneg
    have := binLp_le_binRp_iff.mpr ⟨h0, hneg⟩; omega
  have hstep := binL_step_ge2 hB3 hB1 h2 (by omega) hE h0 h1
  refine ⟨by clear * - hstep h0eq hL0 hL1; omega, ?_⟩
  by_cases hdrop : binR N A E mx B1 (s + 1) = binL N A E mn B3 s - 1
  · exfalso
    have hLp := binL_pred_le_add_one N A E mn B3 s
    exact binL_no_consec_width0_drop hs hA hE rfl h0eq.1.symm
      (by clear * - h1 hdrop hLp; omega) hdrop
  · have hRs := binR_step_le_add_one N A E mx B1 s
    clear * - hRs h0eq hdrop hR0 hR1; omega

private lemma binLp_hole_step_dn {N A E mn mx B3 B1 off s : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1) (hs : 1 ≤ s) (hA : A ≤ 1) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s ≤ binR N A E mx B1 s)
    (hm : binL N A E mn B3 (s - 1) ≤ binR N A E mx B1 (s - 1))
    (hz : s = 1 → binLp N A E mn B3 off 0 ≤ binRp N A E mx B1 off 0)
    (hhole : binRp N A E mx B1 off s < binLp N A E mn B3 off s) :
    binLp N A E mn B3 off (s - 1) ≤ binLp N A E mn B3 off s - 1 ∧
    binRp N A E mx B1 off s + 1 ≤ binRp N A E mx B1 off (s - 1) := by
  have hL0 := binLp_props N A E mn B3 off s
  have hR0 := binRp_props N A E mx B1 off s
  have hLm := binLp_props N A E mn B3 off (s - 1)
  have hRm := binRp_props N A E mx B1 off (s - 1)
  have h0eq : binL N A E mn B3 s = binR N A E mx B1 s ∧
      binL N A E mn B3 s % 2 ≠ (N + s + E + off) % 2 := by
    by_contra hneg; push Not at hneg
    have := binLp_le_binRp_iff.mpr ⟨h0, hneg⟩; omega
  have hstep := binL_step_ge2 hB3 hB1 h2 (by omega : 0 ≤ s - 1) hE hm (by simpa [sub_add_cancel] using h0)
  simp only [sub_add_cancel] at hstep
  refine ⟨?_, by clear * - hstep h0eq hR0 hRm; omega⟩
  by_cases hup : binL N A E mn B3 (s - 1) = binL N A E mn B3 s + 1
  · exfalso
    have hRs := binR_step_le_add_one N A E mx B1 (s - 1)
    simp only [sub_add_cancel] at hRs
    have hmeq : binR N A E mx B1 (s - 1) = binL N A E mn B3 s + 1 := by
      clear * - hm hup hRs h0eq; omega
    by_cases hs1 : s = 1
    · subst hs1
      have hv0 := (binLp_le_binRp_iff.mp (hz rfl)).2 (by simpa using hup.trans hmeq.symm)
      have h11 : (1 - 1 : ℤ) = 0 := rfl
      rw [h11] at hup
      clear * - hup h0eq hv0; omega
    · exact binL_no_consec_width0_drop (by omega : 1 ≤ s - 1) hA hE hup hmeq
        (by simp only [sub_add_cancel]; omega) (by simp only [sub_add_cancel]; omega)
  · have hLp := binL_pred_le_add_one N A E mn B3 (s - 1)
    simp only [sub_add_cancel] at hLp
    clear * - hLp h0eq hup hL0 hLm; omega

private lemma ivt_par_raw_pair {Ni Ai Ei mi Mi oi Nj Aj Ej mj Mj oj B3 B1 : ℤ} {pi qi pj qj : ℕ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAEi : -1 ≤ Ai ∧ Ai ≤ 1 ∧ Ei ≤ 1) (hAEj : -1 ≤ Aj ∧ Aj ≤ 1 ∧ Ej ≤ 1)
    (hpi : binL Ni Ai Ei mi B3 pi ≤ binR Ni Ai Ei Mi B1 pi)
    (hqi : binL Ni Ai Ei mi B3 qi ≤ binR Ni Ai Ei Mi B1 qi)
    (hpj : binL Nj Aj Ej mj B3 pj ≤ binR Nj Aj Ej Mj B1 pj)
    (hqj : binL Nj Aj Ej mj B3 qj ≤ binR Nj Aj Ej Mj B1 qj)
    (hzi : pi = 0 → binLp Ni Ai Ei mi B3 oi 0 ≤ binRp Ni Ai Ei Mi B1 oi 0)
    (hzqj : qj = 0 → binLp Nj Aj Ej mj B3 oj 0 ≤ binRp Nj Aj Ej Mj B1 oj 0)
    (hlti : pi < qi) (hltj : qj < pj) :
    binL Ni Ai Ei mi B3 (pi + 1 : ℕ) ≤ binR Ni Ai Ei Mi B1 (pi + 1 : ℕ) ∧
    binL Nj Aj Ej mj B3 (pj - 1 : ℕ) ≤ binR Nj Aj Ej Mj B1 (pj - 1 : ℕ) ∧
    ((pj - 1 : ℕ) = 0 → binLp Nj Aj Ej mj B3 oj 0 ≤ binRp Nj Aj Ej Mj B1 oj 0) ∧
    binLp Ni Ai Ei mi B3 oi (pi + 1 : ℕ) + binLp Nj Aj Ej mj B3 oj (pj - 1 : ℕ) ≤
      binRp Ni Ai Ei Mi B1 oi pi + binRp Nj Aj Ej Mj B1 oj pj + 2 := by
  have hi' : binL Ni Ai Ei mi B3 (pi + 1 : ℕ) ≤ binR Ni Ai Ei Mi B1 (pi + 1 : ℕ) :=
    binL_le_binR_convex hB3 hB1 (by omega) (Int.natCast_nonneg pi) hAEi.1 hAEi.2.1 hAEi.2.2
      hpi hqi (by omega) (by omega)
  have hj' : binL Nj Aj Ej mj B3 (pj - 1 : ℕ) ≤ binR Nj Aj Ej Mj B1 (pj - 1 : ℕ) :=
    binL_le_binR_convex hB3 hB1 (by omega) (Int.natCast_nonneg qj) hAEj.1 hAEj.2.1 hAEj.2.2
      hqj hpj (by omega) (by omega)
  have hz_j' : (pj - 1 : ℕ) = 0 → binLp Nj Aj Ej mj B3 oj 0 ≤ binRp Nj Aj Ej Mj B1 oj 0 := by
    intro h0; exact hzqj (by omega)
  have hsi := binLp_step_raw hB3 hB1 h2 (Int.natCast_nonneg pi) hAEi.2.1 hAEi.2.2
    hpi (by push_cast at hi'; exact hi') (fun h0 => hzi (by exact_mod_cast h0))
  have hcastj : ((pj - 1 : ℕ) : ℤ) + 1 = (pj : ℤ) := by omega
  have hsj := binLp_step_raw hB3 hB1 h2 (Int.natCast_nonneg (pj - 1)) hAEj.2.1 hAEj.2.2
    hj' (by rw [hcastj]; exact hpj) (fun h0 => hz_j' (by exact_mod_cast h0))
  rw [hcastj] at hsj
  refine ⟨hi', hj', hz_j', ?_⟩
  have hcasti : ((pi + 1 : ℕ) : ℤ) = (pi : ℤ) + 1 := by push_cast; omega
  rw [hcasti]; clear * - hsi hsj; omega

/-- Paired hole step (`ui < qi`, `qj < uj`): steps `ui → ui + 1` out of a hole and `uj → uj - 1`,
    keeping `FL_p` non-increasing and `FR_p` non-decreasing! -/
private lemma ivt_par_hole_up_pair {Ni Ai Ei mi Mi oi Nj Aj Ej mj Mj oj B3 B1 : ℤ} {ui qi uj qj : ℕ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAEi : -1 ≤ Ai ∧ Ai ≤ 1 ∧ Ei ≤ 1) (hAEj : -1 ≤ Aj ∧ Aj ≤ 1 ∧ Ej ≤ 1)
    (hui : binL Ni Ai Ei mi B3 ui ≤ binR Ni Ai Ei Mi B1 ui)
    (hqi : binL Ni Ai Ei mi B3 qi ≤ binR Ni Ai Ei Mi B1 qi)
    (huj : binL Nj Aj Ej mj B3 uj ≤ binR Nj Aj Ej Mj B1 uj)
    (hqj : binL Nj Aj Ej mj B3 qj ≤ binR Nj Aj Ej Mj B1 qj)
    (hzi : ui = 0 → binLp Ni Ai Ei mi B3 oi 0 ≤ binRp Ni Ai Ei Mi B1 oi 0)
    (hzqj : qj = 0 → binLp Nj Aj Ej mj B3 oj 0 ≤ binRp Nj Aj Ej Mj B1 oj 0)
    (hhole : binRp Ni Ai Ei Mi B1 oi ui < binLp Ni Ai Ei mi B3 oi ui)
    (hlti : ui < qi) (hltj : qj < uj) :
    binL Ni Ai Ei mi B3 (ui + 1 : ℕ) ≤ binR Ni Ai Ei Mi B1 (ui + 1 : ℕ) ∧
    binL Nj Aj Ej mj B3 (uj - 1 : ℕ) ≤ binR Nj Aj Ej Mj B1 (uj - 1 : ℕ) ∧
    ((uj - 1 : ℕ) = 0 → binLp Nj Aj Ej mj B3 oj 0 ≤ binRp Nj Aj Ej Mj B1 oj 0) ∧
    binLp Ni Ai Ei mi B3 oi (ui + 1 : ℕ) + binLp Nj Aj Ej mj B3 oj (uj - 1 : ℕ) ≤
      binLp Ni Ai Ei mi B3 oi ui + binLp Nj Aj Ej mj B3 oj uj ∧
    binRp Ni Ai Ei Mi B1 oi ui + binRp Nj Aj Ej Mj B1 oj uj ≤
      binRp Ni Ai Ei Mi B1 oi (ui + 1 : ℕ) + binRp Nj Aj Ej Mj B1 oj (uj - 1 : ℕ) := by
  have hui_pos : 1 ≤ ui := by
    by_contra h0; have h0' : ui = 0 := by omega
    subst h0'; have := hzi rfl; simp only [Nat.cast_zero] at hhole; omega
  have hi' : binL Ni Ai Ei mi B3 (ui + 1 : ℕ) ≤ binR Ni Ai Ei Mi B1 (ui + 1 : ℕ) :=
    binL_le_binR_convex hB3 hB1 (by omega) (Int.natCast_nonneg ui) hAEi.1 hAEi.2.1 hAEi.2.2
      hui hqi (by omega) (by omega)
  have hj' : binL Nj Aj Ej mj B3 (uj - 1 : ℕ) ≤ binR Nj Aj Ej Mj B1 (uj - 1 : ℕ) :=
    binL_le_binR_convex hB3 hB1 (by omega) (Int.natCast_nonneg qj) hAEj.1 hAEj.2.1 hAEj.2.2
      hqj huj (by omega) (by omega)
  have hup := binLp_hole_step_up hB3 hB1 h2 (by omega) hAEi.2.1 hAEi.2.2 hui
    (by push_cast at hi'; exact hi') hhole
  have hmj := binLp_step_mono Nj Aj Ej mj Mj B3 B1 oj (uj - 1 : ℕ)
  have hcj : ((uj - 1 : ℕ) : ℤ) + 1 = (uj : ℤ) := by omega
  rw [hcj] at hmj
  have hci : ((ui + 1 : ℕ) : ℤ) = (ui : ℤ) + 1 := by push_cast; omega
  refine ⟨hi', hj', fun h0 => hzqj (by omega), ?_, ?_⟩
  · rw [hci]; clear * - hup hmj; omega
  · rw [hci]; clear * - hup hmj; omega

/-- Paired hole step (`qi < ui`, `uj < qj`): steps `ui → ui - 1` out of a hole and `uj → uj + 1`,
    keeping `FL_p` non-increasing and `FR_p` non-decreasing! -/
private lemma ivt_par_hole_dn_pair {Ni Ai Ei mi Mi oi Nj Aj Ej mj Mj oj B3 B1 : ℤ} {ui qi uj qj : ℕ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAEi : -1 ≤ Ai ∧ Ai ≤ 1 ∧ Ei ≤ 1) (hAEj : -1 ≤ Aj ∧ Aj ≤ 1 ∧ Ej ≤ 1)
    (hui : binL Ni Ai Ei mi B3 ui ≤ binR Ni Ai Ei Mi B1 ui)
    (hqi : binL Ni Ai Ei mi B3 qi ≤ binR Ni Ai Ei Mi B1 qi)
    (huj : binL Nj Aj Ej mj B3 uj ≤ binR Nj Aj Ej Mj B1 uj)
    (hqj : binL Nj Aj Ej mj B3 qj ≤ binR Nj Aj Ej Mj B1 qj)
    (hzi : ui = 0 → binLp Ni Ai Ei mi B3 oi 0 ≤ binRp Ni Ai Ei Mi B1 oi 0)
    (hzqi : qi = 0 → binLp Ni Ai Ei mi B3 oi 0 ≤ binRp Ni Ai Ei Mi B1 oi 0)
    (hhole : binRp Ni Ai Ei Mi B1 oi ui < binLp Ni Ai Ei mi B3 oi ui)
    (hgti : qi < ui) (hltj : uj < qj) :
    binL Ni Ai Ei mi B3 (ui - 1 : ℕ) ≤ binR Ni Ai Ei Mi B1 (ui - 1 : ℕ) ∧
    binL Nj Aj Ej mj B3 (uj + 1 : ℕ) ≤ binR Nj Aj Ej Mj B1 (uj + 1 : ℕ) ∧
    ((ui - 1 : ℕ) = 0 → binLp Ni Ai Ei mi B3 oi 0 ≤ binRp Ni Ai Ei Mi B1 oi 0) ∧
    binLp Ni Ai Ei mi B3 oi (ui - 1 : ℕ) + binLp Nj Aj Ej mj B3 oj (uj + 1 : ℕ) ≤
      binLp Ni Ai Ei mi B3 oi ui + binLp Nj Aj Ej mj B3 oj uj ∧
    binRp Ni Ai Ei Mi B1 oi ui + binRp Nj Aj Ej Mj B1 oj uj ≤
      binRp Ni Ai Ei Mi B1 oi (ui - 1 : ℕ) + binRp Nj Aj Ej Mj B1 oj (uj + 1 : ℕ) := by
  have hui_pos : 1 ≤ ui := by
    by_contra h0; have h0' : ui = 0 := by omega
    subst h0'; have := hzi rfl; simp only [Nat.cast_zero] at hhole; omega
  have hi' : binL Ni Ai Ei mi B3 (ui - 1 : ℕ) ≤ binR Ni Ai Ei Mi B1 (ui - 1 : ℕ) :=
    binL_le_binR_convex hB3 hB1 (by omega) (Int.natCast_nonneg qi) hAEi.1 hAEi.2.1 hAEi.2.2
      hqi hui (by omega) (by omega)
  have hj' : binL Nj Aj Ej mj B3 (uj + 1 : ℕ) ≤ binR Nj Aj Ej Mj B1 (uj + 1 : ℕ) :=
    binL_le_binR_convex hB3 hB1 (by omega) (Int.natCast_nonneg uj) hAEj.1 hAEj.2.1 hAEj.2.2
      huj hqj (by omega) (by omega)
  have hci : ((ui - 1 : ℕ) : ℤ) = (ui : ℤ) - 1 := by omega
  have hdn := binLp_hole_step_dn hB3 hB1 h2 (by omega) hAEi.2.1 hAEi.2.2 hui
    (by rw [← hci]; exact hi') (fun h1 => hzqi (by omega)) hhole
  have hmj := binLp_step_mono Nj Aj Ej mj Mj B3 B1 oj uj
  have hcj : ((uj + 1 : ℕ) : ℤ) = (uj : ℤ) + 1 := by push_cast; omega
  refine ⟨hi', hj', fun h0 => hzqi (by omega), ?_, ?_⟩
  · rw [hci, hcj]; clear * - hdn hmj; omega
  · rw [hci, hcj]; clear * - hdn hmj; omega

/-- Single hole-elimination step: given a hole on bin 1 (`u1`) and hole-free `(q1, q2, q3)`,
    moves `u` one step closer to `q` in L1 distance while preserving raw validity, `hz`,
    `FL_p' ≤ FL_p`, and `FR_p ≤ FR_p'`. -/
private lemma ivt_par_dehole_step {N1 A1 E1 m1 M1 o1 N2 A2 E2 m2 M2 o2 N3 A3 E3 m3 M3 o3 B3 B1 : ℤ}
    {s D u1 u2 u3 q1 q2 q3 : ℕ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAE1 : -1 ≤ A1 ∧ A1 ≤ 1 ∧ E1 ≤ 1)
    (hAE2 : -1 ≤ A2 ∧ A2 ≤ 1 ∧ E2 ≤ 1)
    (hAE3 : -1 ≤ A3 ∧ A3 ≤ 1 ∧ E3 ≤ 1)
    (hu : u1 + u2 + u3 = s) (hq : q1 + q2 + q3 = s)
    (hD : (u1 - q1 : ℤ).natAbs + (u2 - q2 : ℤ).natAbs + (u3 - q3 : ℤ).natAbs ≤ D + 1)
    (hu1 : binL N1 A1 E1 m1 B3 u1 ≤ binR N1 A1 E1 M1 B1 u1)
    (hu2 : binL N2 A2 E2 m2 B3 u2 ≤ binR N2 A2 E2 M2 B1 u2)
    (hu3 : binL N3 A3 E3 m3 B3 u3 ≤ binR N3 A3 E3 M3 B1 u3)
    (hz1 : u1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0)
    (hz2 : u2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0)
    (hz3 : u3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0)
    (hq1 : binLp N1 A1 E1 m1 B3 o1 q1 ≤ binRp N1 A1 E1 M1 B1 o1 q1)
    (hq2 : binLp N2 A2 E2 m2 B3 o2 q2 ≤ binRp N2 A2 E2 M2 B1 o2 q2)
    (hq3 : binLp N3 A3 E3 m3 B3 o3 q3 ≤ binRp N3 A3 E3 M3 B1 o3 q3)
    (h1h : binRp N1 A1 E1 M1 B1 o1 u1 < binLp N1 A1 E1 m1 B3 o1 u1) :
    ∃ u1' u2' u3' : ℕ, u1' + u2' + u3' = s ∧
      (u1' - q1 : ℤ).natAbs + (u2' - q2 : ℤ).natAbs + (u3' - q3 : ℤ).natAbs ≤ D ∧
      binL N1 A1 E1 m1 B3 u1' ≤ binR N1 A1 E1 M1 B1 u1' ∧
      binL N2 A2 E2 m2 B3 u2' ≤ binR N2 A2 E2 M2 B1 u2' ∧
      binL N3 A3 E3 m3 B3 u3' ≤ binR N3 A3 E3 M3 B1 u3' ∧
      (u1' = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0) ∧
      (u2' = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0) ∧
      (u3' = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0) ∧
      binLp N1 A1 E1 m1 B3 o1 u1' + binLp N2 A2 E2 m2 B3 o2 u2' + binLp N3 A3 E3 m3 B3 o3 u3' ≤
        binLp N1 A1 E1 m1 B3 o1 u1 + binLp N2 A2 E2 m2 B3 o2 u2 + binLp N3 A3 E3 m3 B3 o3 u3 ∧
      binRp N1 A1 E1 M1 B1 o1 u1 + binRp N2 A2 E2 M2 B1 o2 u2 + binRp N3 A3 E3 M3 B1 o3 u3 ≤
        binRp N1 A1 E1 M1 B1 o1 u1' + binRp N2 A2 E2 M2 B1 o2 u2' + binRp N3 A3 E3 M3 B1 o3 u3' := by
  have hq1r := (binLp_le_binRp_iff.mp hq1).1
  have hq2r := (binLp_le_binRp_iff.mp hq2).1
  have hq3r := (binLp_le_binRp_iff.mp hq3).1
  have hzq1 : q1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0 :=
    fun h0 => by rw [h0] at hq1; simpa only [Nat.cast_zero] using hq1
  have hzq2 : q2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0 :=
    fun h0 => by rw [h0] at hq2; simpa only [Nat.cast_zero] using hq2
  have hzq3 : q3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0 :=
    fun h0 => by rw [h0] at hq3; simpa only [Nat.cast_zero] using hq3
  have hne1 : u1 ≠ q1 := fun heq => absurd hq1 (not_le.mpr (heq ▸ h1h))
  by_cases h1lt : u1 < q1
  · rcases (by clear * - hu hq h1lt; omega : q2 < u2 ∨ q3 < u3) with h2gt | h3gt
    · rcases ivt_par_hole_up_pair hB3 hB1 h2 hAE1 hAE2 hu1 hq1r hu2 hq2r hz1 hzq2 h1h h1lt h2gt with ⟨ha, hb, hzb, hL, hR⟩
      exact ⟨u1 + 1, u2 - 1, u3, by omega, by clear * - hD h1lt h2gt; omega,
        ha, hb, hu3, fun h0 => by omega, hzb, hz3, by clear * - hL; omega, by clear * - hR; omega⟩
    · rcases ivt_par_hole_up_pair hB3 hB1 h2 hAE1 hAE3 hu1 hq1r hu3 hq3r hz1 hzq3 h1h h1lt h3gt with ⟨ha, hc, hzc, hL, hR⟩
      exact ⟨u1 + 1, u2, u3 - 1, by omega, by clear * - hD h1lt h3gt; omega,
        ha, hu2, hc, fun h0 => by omega, hz2, hzc, by clear * - hL; omega, by clear * - hR; omega⟩
  · have h1gt : q1 < u1 := by omega
    rcases (by clear * - hu hq h1gt; omega : u2 < q2 ∨ u3 < q3) with h2lt | h3lt
    · rcases ivt_par_hole_dn_pair (oj := o2) hB3 hB1 h2 hAE1 hAE2 hu1 hq1r hu2 hq2r hz1 hzq1 h1h h1gt h2lt with ⟨ha, hb, hza, hL, hR⟩
      exact ⟨u1 - 1, u2 + 1, u3, by omega, by clear * - hD h1gt h2lt; omega,
        ha, hb, hu3, hza, fun h0 => by omega, hz3, by clear * - hL; omega, by clear * - hR; omega⟩
    · rcases ivt_par_hole_dn_pair (oj := o3) hB3 hB1 h2 hAE1 hAE3 hu1 hq1r hu3 hq3r hz1 hzq1 h1h h1gt h3lt with ⟨ha, hc, hza, hL, hR⟩
      exact ⟨u1 - 1, u2, u3 + 1, by omega, by clear * - hD h1gt h3lt; omega,
        ha, hu2, hc, hza, hz2, fun h0 => by omega, by clear * - hL; omega, by clear * - hR; omega⟩

/-- Stage 1 of 2-stage parity IVT: walks 1 step at a time on the raw convex domain to trap `nB`
    inside `[FL_p(u), FR_p(u)]`. -/
private lemma exists_3bin_ivt_par_raw {N1 A1 E1 m1 M1 o1 N2 A2 E2 m2 M2 o2 N3 A3 E3 m3 M3 o3 B3 B1 nB : ℤ}
    {s : ℕ} (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAE1 : -1 ≤ A1 ∧ A1 ≤ 1 ∧ E1 ≤ 1)
    (hAE2 : -1 ≤ A2 ∧ A2 ≤ 1 ∧ E2 ≤ 1)
    (hAE3 : -1 ≤ A3 ∧ A3 ≤ 1 ∧ E3 ≤ 1)
    (hpar : (N1 + N2 + N3 + (s : ℤ) + E1 + E2 + E3 + o1 + o2 + o3) % 2 = nB % 2) :
    ∀ (D : ℕ) (p1 p2 p3 q1 q2 q3 : ℕ),
      p1 + p2 + p3 = s → q1 + q2 + q3 = s →
      (p1 - q1 : ℤ).natAbs + (p2 - q2 : ℤ).natAbs + (p3 - q3 : ℤ).natAbs ≤ D →
      binL N1 A1 E1 m1 B3 p1 ≤ binR N1 A1 E1 M1 B1 p1 →
      binL N2 A2 E2 m2 B3 p2 ≤ binR N2 A2 E2 M2 B1 p2 →
      binL N3 A3 E3 m3 B3 p3 ≤ binR N3 A3 E3 M3 B1 p3 →
      (p1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0) →
      (p2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0) →
      (p3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0) →
      binLp N1 A1 E1 m1 B3 o1 q1 ≤ binRp N1 A1 E1 M1 B1 o1 q1 →
      binLp N2 A2 E2 m2 B3 o2 q2 ≤ binRp N2 A2 E2 M2 B1 o2 q2 →
      binLp N3 A3 E3 m3 B3 o3 q3 ≤ binRp N3 A3 E3 M3 B1 o3 q3 →
      binLp N1 A1 E1 m1 B3 o1 p1 + binLp N2 A2 E2 m2 B3 o2 p2 + binLp N3 A3 E3 m3 B3 o3 p3 ≤ nB →
      nB ≤ binRp N1 A1 E1 M1 B1 o1 q1 + binRp N2 A2 E2 M2 B1 o2 q2 + binRp N3 A3 E3 M3 B1 o3 q3 →
      ∃ u1 u2 u3 : ℕ, u1 + u2 + u3 = s ∧
        binL N1 A1 E1 m1 B3 u1 ≤ binR N1 A1 E1 M1 B1 u1 ∧
        binL N2 A2 E2 m2 B3 u2 ≤ binR N2 A2 E2 M2 B1 u2 ∧
        binL N3 A3 E3 m3 B3 u3 ≤ binR N3 A3 E3 M3 B1 u3 ∧
        (u1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0) ∧
        (u2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0) ∧
        (u3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0) ∧
        binLp N1 A1 E1 m1 B3 o1 u1 + binLp N2 A2 E2 m2 B3 o2 u2 + binLp N3 A3 E3 m3 B3 o3 u3 ≤ nB ∧
        nB ≤ binRp N1 A1 E1 M1 B1 o1 u1 + binRp N2 A2 E2 M2 B1 o2 u2 + binRp N3 A3 E3 M3 B1 o3 u3 := by
  intro D
  induction D with
  | zero =>
    intro p1 p2 p3 q1 q2 q3 hp _ hD hp1 hp2 hp3 hz1 hz2 hz3 _ _ _ hFL hFR
    have heq : p1 = q1 ∧ p2 = q2 ∧ p3 = q3 := by clear * - hD; omega
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨p1, p2, p3, hp, hp1, hp2, hp3, hz1, hz2, hz3, hFL, hFR⟩
  | succ D ih =>
    intro p1 p2 p3 q1 q2 q3 hp hq hD hp1 hp2 hp3 hz1 hz2 hz3 hq1 hq2 hq3 hFL hFR
    by_cases hdone : nB ≤ binRp N1 A1 E1 M1 B1 o1 p1 + binRp N2 A2 E2 M2 B1 o2 p2 + binRp N3 A3 E3 M3 B1 o3 p3
    · exact ⟨p1, p2, p3, hp, hp1, hp2, hp3, hz1, hz2, hz3, hFL, hdone⟩
    · -- If any bin is currently a hole, step out of that hole first (keeping `FL_p` non-increasing).
      by_cases h1h : binRp N1 A1 E1 M1 B1 o1 p1 < binLp N1 A1 E1 m1 B3 o1 p1
      · rcases ivt_par_dehole_step hB3 hB1 h2 hAE1 hAE2 hAE3 hp hq hD hp1 hp2 hp3 hz1 hz2 hz3 hq1 hq2 hq3 h1h with
          ⟨u1, u2, u3, hu, hD', ha, hb, hc, hza, hzb, hzc, hL, _⟩
        exact ih u1 u2 u3 q1 q2 q3 hu hq hD' ha hb hc hza hzb hzc hq1 hq2 hq3 (le_trans hL hFL) hFR
      by_cases h2h : binRp N2 A2 E2 M2 B1 o2 p2 < binLp N2 A2 E2 m2 B3 o2 p2
      · rcases ivt_par_dehole_step (s := s) (D := D) (u1 := p2) (u2 := p1) (u3 := p3) (q1 := q2) (q2 := q1) (q3 := q3)
            hB3 hB1 h2 hAE2 hAE1 hAE3 (by omega) (by omega) (by omega)
            hp2 hp1 hp3 hz2 hz1 hz3 hq2 hq1 hq3 h2h with
          ⟨u2, u1, u3, hu, hD', hb, ha, hc, hzb, hza, hzc, hL, _⟩
        exact ih u1 u2 u3 q1 q2 q3 (by omega) hq (by omega) ha hb hc hza hzb hzc hq1 hq2 hq3
          (by clear * - hL hFL; omega) hFR
      by_cases h3h : binRp N3 A3 E3 M3 B1 o3 p3 < binLp N3 A3 E3 m3 B3 o3 p3
      · rcases ivt_par_dehole_step (s := s) (D := D) (u1 := p3) (u2 := p1) (u3 := p2) (q1 := q3) (q2 := q1) (q3 := q2)
            hB3 hB1 h2 hAE3 hAE1 hAE2 (by omega) (by omega) (by omega)
            hp3 hp1 hp2 hz3 hz1 hz2 hq3 hq1 hq2 h3h with
          ⟨u3, u1, u2, hu, hD', hc, ha, hb, hzc, hza, hzb, hL, _⟩
        exact ih u1 u2 u3 q1 q2 q3 (by omega) hq (by omega) ha hb hc hza hzb hzc hq1 hq2 hq3
          (by clear * - hL hFL; omega) hFR
      -- All 3 bins at `p` are hole-free (`binLp ≤ binRp`), so any 1-step move satisfies `FL_p(p') ≤ FR_p(p) + 2 ≤ nB`.
      have hFR_lt : binRp N1 A1 E1 M1 B1 o1 p1 + binRp N2 A2 E2 M2 B1 o2 p2 + binRp N3 A3 E3 M3 B1 o3 p3 + 2 ≤ nB := by
        have h1 := (binRp_props N1 A1 E1 M1 B1 o1 p1).2.2
        have h2' := (binRp_props N2 A2 E2 M2 B1 o2 p2).2.2
        have h3 := (binRp_props N3 A3 E3 M3 B1 o3 p3).2.2
        clear * - hdone h1 h2' h3 hp hpar; omega
      have hq1r := (binLp_le_binRp_iff.mp hq1).1
      have hq2r := (binLp_le_binRp_iff.mp hq2).1
      have hq3r := (binLp_le_binRp_iff.mp hq3).1
      have hzq1 : q1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0 :=
        fun h0 => by rw [h0] at hq1; simpa only [Nat.cast_zero] using hq1
      have hzq2 : q2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0 :=
        fun h0 => by rw [h0] at hq2; simpa only [Nat.cast_zero] using hq2
      have hzq3 : q3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0 :=
        fun h0 => by rw [h0] at hq3; simpa only [Nat.cast_zero] using hq3
      have hv1 : binLp N1 A1 E1 m1 B3 o1 p1 ≤ binRp N1 A1 E1 M1 B1 o1 p1 := not_lt.mp h1h
      have hv2 : binLp N2 A2 E2 m2 B3 o2 p2 ≤ binRp N2 A2 E2 M2 B1 o2 p2 := not_lt.mp h2h
      have hv3 : binLp N3 A3 E3 m3 B3 o3 p3 ≤ binRp N3 A3 E3 M3 B1 o3 p3 := not_lt.mp h3h
      have hne : p1 ≠ q1 ∨ p2 ≠ q2 ∨ p3 ≠ q3 := by
        by_contra hall; push Not at hall
        rcases hall with ⟨rfl, rfl, rfl⟩; exact hdone hFR
      have hdir : (p1 < q1 ∧ q2 < p2) ∨ (p1 < q1 ∧ q3 < p3) ∨
          (p2 < q2 ∧ q1 < p1) ∨ (p2 < q2 ∧ q3 < p3) ∨
          (p3 < q3 ∧ q1 < p1) ∨ (p3 < q3 ∧ q2 < p2) := by
        clear * - hp hq hne; omega
      rcases hdir with ⟨h1, h2'⟩ | ⟨h1, h3⟩ | ⟨h2', h1⟩ | ⟨h2', h3⟩ | ⟨h3, h1⟩ | ⟨h3, h2'⟩
      · rcases ivt_par_raw_pair hB3 hB1 h2 hAE1 hAE2 hp1 hq1r hp2 hq2r hz1 hzq2 h1 h2' with ⟨ha, hb, hzb, hsum⟩
        exact ih (p1 + 1) (p2 - 1) p3 q1 q2 q3 (by omega) hq (by clear * - hD h1 h2'; omega)
          ha hb hp3 (fun h0 => by omega) hzb hz3 hq1 hq2 hq3 (by clear * - hsum hv3 hFR_lt; omega) hFR
      · rcases ivt_par_raw_pair hB3 hB1 h2 hAE1 hAE3 hp1 hq1r hp3 hq3r hz1 hzq3 h1 h3 with ⟨ha, hc, hzc, hsum⟩
        exact ih (p1 + 1) p2 (p3 - 1) q1 q2 q3 (by omega) hq (by clear * - hD h1 h3; omega)
          ha hp2 hc (fun h0 => by omega) hz2 hzc hq1 hq2 hq3 (by clear * - hsum hv2 hFR_lt; omega) hFR
      · rcases ivt_par_raw_pair hB3 hB1 h2 hAE2 hAE1 hp2 hq2r hp1 hq1r hz2 hzq1 h2' h1 with ⟨hb, ha, hza, hsum⟩
        exact ih (p1 - 1) (p2 + 1) p3 q1 q2 q3 (by omega) hq (by clear * - hD h2' h1; omega)
          ha hb hp3 hza (fun h0 => by omega) hz3 hq1 hq2 hq3 (by clear * - hsum hv3 hFR_lt; omega) hFR
      · rcases ivt_par_raw_pair hB3 hB1 h2 hAE2 hAE3 hp2 hq2r hp3 hq3r hz2 hzq3 h2' h3 with ⟨hb, hc, hzc, hsum⟩
        exact ih p1 (p2 + 1) (p3 - 1) q1 q2 q3 (by omega) hq (by clear * - hD h2' h3; omega)
          hp1 hb hc hz1 (fun h0 => by omega) hzc hq1 hq2 hq3 (by clear * - hsum hv1 hFR_lt; omega) hFR
      · rcases ivt_par_raw_pair hB3 hB1 h2 hAE3 hAE1 hp3 hq3r hp1 hq1r hz3 hzq1 h3 h1 with ⟨hc, ha, hza, hsum⟩
        exact ih (p1 - 1) p2 (p3 + 1) q1 q2 q3 (by omega) hq (by clear * - hD h3 h1; omega)
          ha hp2 hc hza hz2 (fun h0 => by omega) hq1 hq2 hq3 (by clear * - hsum hv2 hFR_lt; omega) hFR
      · rcases ivt_par_raw_pair hB3 hB1 h2 hAE3 hAE2 hp3 hq3r hp2 hq2r hz3 hzq2 h3 h2' with ⟨hc, hb, hzb, hsum⟩
        exact ih p1 (p2 - 1) (p3 + 1) q1 q2 q3 (by omega) hq (by clear * - hD h3 h2'; omega)
          hp1 hb hc hz1 hzb (fun h0 => by omega) hq1 hq2 hq3 (by clear * - hsum hv1 hFR_lt; omega) hFR

/-- Stage 2 of 2-stage parity IVT: eliminates any holes at `u` by walking 1 step at a time toward
    hole-free `q`, keeping `FL_p(u) ≤ nB ≤ FR_p(u)` invariant while shrinking `L1(u, q)`. -/
private lemma exists_3bin_ivt_par_dehole {N1 A1 E1 m1 M1 o1 N2 A2 E2 m2 M2 o2 N3 A3 E3 m3 M3 o3 B3 B1 nB : ℤ}
    {s : ℕ} (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAE1 : -1 ≤ A1 ∧ A1 ≤ 1 ∧ E1 ≤ 1)
    (hAE2 : -1 ≤ A2 ∧ A2 ≤ 1 ∧ E2 ≤ 1)
    (hAE3 : -1 ≤ A3 ∧ A3 ≤ 1 ∧ E3 ≤ 1) :
    ∀ (D : ℕ) (u1 u2 u3 q1 q2 q3 : ℕ),
      u1 + u2 + u3 = s → q1 + q2 + q3 = s →
      (u1 - q1 : ℤ).natAbs + (u2 - q2 : ℤ).natAbs + (u3 - q3 : ℤ).natAbs ≤ D →
      binL N1 A1 E1 m1 B3 u1 ≤ binR N1 A1 E1 M1 B1 u1 →
      binL N2 A2 E2 m2 B3 u2 ≤ binR N2 A2 E2 M2 B1 u2 →
      binL N3 A3 E3 m3 B3 u3 ≤ binR N3 A3 E3 M3 B1 u3 →
      (u1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0) →
      (u2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0) →
      (u3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0) →
      binLp N1 A1 E1 m1 B3 o1 q1 ≤ binRp N1 A1 E1 M1 B1 o1 q1 →
      binLp N2 A2 E2 m2 B3 o2 q2 ≤ binRp N2 A2 E2 M2 B1 o2 q2 →
      binLp N3 A3 E3 m3 B3 o3 q3 ≤ binRp N3 A3 E3 M3 B1 o3 q3 →
      binLp N1 A1 E1 m1 B3 o1 u1 + binLp N2 A2 E2 m2 B3 o2 u2 + binLp N3 A3 E3 m3 B3 o3 u3 ≤ nB →
      nB ≤ binRp N1 A1 E1 M1 B1 o1 u1 + binRp N2 A2 E2 M2 B1 o2 u2 + binRp N3 A3 E3 M3 B1 o3 u3 →
      ∃ v1 v2 v3 : ℕ, v1 + v2 + v3 = s ∧
        binLp N1 A1 E1 m1 B3 o1 v1 ≤ binRp N1 A1 E1 M1 B1 o1 v1 ∧
        binLp N2 A2 E2 m2 B3 o2 v2 ≤ binRp N2 A2 E2 M2 B1 o2 v2 ∧
        binLp N3 A3 E3 m3 B3 o3 v3 ≤ binRp N3 A3 E3 M3 B1 o3 v3 ∧
        binLp N1 A1 E1 m1 B3 o1 v1 + binLp N2 A2 E2 m2 B3 o2 v2 + binLp N3 A3 E3 m3 B3 o3 v3 ≤ nB ∧
        nB ≤ binRp N1 A1 E1 M1 B1 o1 v1 + binRp N2 A2 E2 M2 B1 o2 v2 + binRp N3 A3 E3 M3 B1 o3 v3 := by
  intro D
  induction D with
  | zero =>
    intro u1 u2 u3 q1 q2 q3 hu _ hD _ _ _ _ _ _ hq1 hq2 hq3 hFL hFR
    have heq : u1 = q1 ∧ u2 = q2 ∧ u3 = q3 := by clear * - hD; omega
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨u1, u2, u3, hu, hq1, hq2, hq3, hFL, hFR⟩
  | succ D ih =>
    intro u1 u2 u3 q1 q2 q3 hu hq hD hu1 hu2 hu3 hz1 hz2 hz3 hq1 hq2 hq3 hFL hFR
    by_cases h1h : binRp N1 A1 E1 M1 B1 o1 u1 < binLp N1 A1 E1 m1 B3 o1 u1
    · rcases ivt_par_dehole_step hB3 hB1 h2 hAE1 hAE2 hAE3 hu hq hD hu1 hu2 hu3 hz1 hz2 hz3 hq1 hq2 hq3 h1h with
        ⟨v1, v2, v3, hv, hD', ha, hb, hc, hza, hzb, hzc, hL, hR⟩
      exact ih v1 v2 v3 q1 q2 q3 hv hq hD' ha hb hc hza hzb hzc hq1 hq2 hq3
        (le_trans hL hFL) (le_trans hFR hR)
    by_cases h2h : binRp N2 A2 E2 M2 B1 o2 u2 < binLp N2 A2 E2 m2 B3 o2 u2
    · rcases ivt_par_dehole_step (s := s) (D := D) (u1 := u2) (u2 := u1) (u3 := u3) (q1 := q2) (q2 := q1) (q3 := q3)
          hB3 hB1 h2 hAE2 hAE1 hAE3 (by omega) (by omega) (by omega)
          hu2 hu1 hu3 hz2 hz1 hz3 hq2 hq1 hq3 h2h with
        ⟨v2, v1, v3, hv, hD', hb, ha, hc, hzb, hza, hzc, hL, hR⟩
      exact ih v1 v2 v3 q1 q2 q3 (by omega) hq (by omega) ha hb hc hza hzb hzc hq1 hq2 hq3
        (by clear * - hL hFL; omega) (by clear * - hR hFR; omega)
    by_cases h3h : binRp N3 A3 E3 M3 B1 o3 u3 < binLp N3 A3 E3 m3 B3 o3 u3
    · rcases ivt_par_dehole_step (s := s) (D := D) (u1 := u3) (u2 := u1) (u3 := u2) (q1 := q3) (q2 := q1) (q3 := q2)
          hB3 hB1 h2 hAE3 hAE1 hAE2 (by omega) (by omega) (by omega)
          hu3 hu1 hu2 hz3 hz1 hz2 hq3 hq1 hq2 h3h with
        ⟨v3, v1, v2, hv, hD', hc, ha, hb, hzc, hza, hzb, hL, hR⟩
      exact ih v1 v2 v3 q1 q2 q3 (by omega) hq (by omega) ha hb hc hza hzb hzc hq1 hq2 hq3
        (by clear * - hL hFL; omega) (by clear * - hR hFR; omega)
    exact ⟨u1, u2, u3, hu, not_lt.mp h1h, not_lt.mp h2h, not_lt.mp h3h, hFL, hFR⟩

/-- Unconditional 2-stage Parity-Constrained 3-Bin Discrete IVT (`B3 + B1 ≥ 2`). -/
private lemma exists_3bin_ivt_par {N1 A1 E1 m1 M1 o1 N2 A2 E2 m2 M2 o2 N3 A3 E3 m3 M3 o3 B3 B1 nB : ℤ}
    {s : ℕ} (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1)
    (hAE1 : -1 ≤ A1 ∧ A1 ≤ 1 ∧ E1 ≤ 1)
    (hAE2 : -1 ≤ A2 ∧ A2 ≤ 1 ∧ E2 ≤ 1)
    (hAE3 : -1 ≤ A3 ∧ A3 ≤ 1 ∧ E3 ≤ 1)
    (hpar : (N1 + N2 + N3 + (s : ℤ) + E1 + E2 + E3 + o1 + o2 + o3) % 2 = nB % 2)
    {p1 p2 p3 q1 q2 q3 : ℕ}
    (hp_sum : p1 + p2 + p3 = s) (hq_sum : q1 + q2 + q3 = s)
    (hp1 : binL N1 A1 E1 m1 B3 p1 ≤ binR N1 A1 E1 M1 B1 p1)
    (hp2 : binL N2 A2 E2 m2 B3 p2 ≤ binR N2 A2 E2 M2 B1 p2)
    (hp3 : binL N3 A3 E3 m3 B3 p3 ≤ binR N3 A3 E3 M3 B1 p3)
    (hz1 : p1 = 0 → binLp N1 A1 E1 m1 B3 o1 0 ≤ binRp N1 A1 E1 M1 B1 o1 0)
    (hz2 : p2 = 0 → binLp N2 A2 E2 m2 B3 o2 0 ≤ binRp N2 A2 E2 M2 B1 o2 0)
    (hz3 : p3 = 0 → binLp N3 A3 E3 m3 B3 o3 0 ≤ binRp N3 A3 E3 M3 B1 o3 0)
    (hq1 : binLp N1 A1 E1 m1 B3 o1 q1 ≤ binRp N1 A1 E1 M1 B1 o1 q1)
    (hq2 : binLp N2 A2 E2 m2 B3 o2 q2 ≤ binRp N2 A2 E2 M2 B1 o2 q2)
    (hq3 : binLp N3 A3 E3 m3 B3 o3 q3 ≤ binRp N3 A3 E3 M3 B1 o3 q3)
    (hFL : binLp N1 A1 E1 m1 B3 o1 p1 + binLp N2 A2 E2 m2 B3 o2 p2 + binLp N3 A3 E3 m3 B3 o3 p3 ≤ nB)
    (hFR : nB ≤ binRp N1 A1 E1 M1 B1 o1 q1 + binRp N2 A2 E2 M2 B1 o2 q2 + binRp N3 A3 E3 M3 B1 o3 q3) :
    ∃ v1 v2 v3 : ℕ, v1 + v2 + v3 = s ∧
      binLp N1 A1 E1 m1 B3 o1 v1 ≤ binRp N1 A1 E1 M1 B1 o1 v1 ∧
      binLp N2 A2 E2 m2 B3 o2 v2 ≤ binRp N2 A2 E2 M2 B1 o2 v2 ∧
      binLp N3 A3 E3 m3 B3 o3 v3 ≤ binRp N3 A3 E3 M3 B1 o3 v3 ∧
      binLp N1 A1 E1 m1 B3 o1 v1 + binLp N2 A2 E2 m2 B3 o2 v2 + binLp N3 A3 E3 m3 B3 o3 v3 ≤ nB ∧
      nB ≤ binRp N1 A1 E1 M1 B1 o1 v1 + binRp N2 A2 E2 M2 B1 o2 v2 + binRp N3 A3 E3 M3 B1 o3 v3 := by
  rcases exists_3bin_ivt_par_raw hB3 hB1 h2 hAE1 hAE2 hAE3 hpar
      ((p1 - q1 : ℤ).natAbs + (p2 - q2 : ℤ).natAbs + (p3 - q3 : ℤ).natAbs)
      p1 p2 p3 q1 q2 q3 hp_sum hq_sum le_rfl hp1 hp2 hp3 hz1 hz2 hz3 hq1 hq2 hq3 hFL hFR with
    ⟨u1, u2, u3, hus, hu1, hu2, hu3, huz1, huz2, huz3, huFL, huFR⟩
  exact exists_3bin_ivt_par_dehole hB3 hB1 h2 hAE1 hAE2 hAE3
    ((u1 - q1 : ℤ).natAbs + (u2 - q2 : ℤ).natAbs + (u3 - q3 : ℤ).natAbs)
    u1 u2 u3 q1 q2 q3 hus hq_sum le_rfl hu1 hu2 hu3 huz1 huz2 huz3 hq1 hq2 hq3 huFL huFR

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

private def binLo (N A E mn mx B3 B1 : ℤ) : ℕ :=
  if binL N A E mn B3 0 ≤ binR N A E mx B1 0 then 0 else 1

private def binHiRaw (N A E mn mx B3 : ℤ) (smax : ℕ) : ℤ :=
  min (smax : ℤ) (min (2 * N + A - 3 * mn) (min (3 * mx + E - N)
    (min (2 * mx + E + B3 - N) (min ((N + A + E) / 2) ((N + 2 * A + 3 * E + 3 * B3) / 5)))))

private def binHi (N A E mn mx B3 B1 : ℤ) (smax : ℕ) : ℕ :=
  let h0 := binHiRaw N A E mn mx B3 smax
  if 0 ≤ h0 ∧ binL N A E mn B3 h0 ≤ binR N A E mx B1 h0 then h0.toNat
  else (h0 - 1).toNat

/-- 2-stage water-fill on 3 bins `[l1, h1] × [l2, h2] × [l3, h3]` with target `(t1, t2, t3)`. -/
private def waterfill3 (l1 h1 l2 h2 l3 h3 t1 t2 t3 s : ℕ) : ℕ × ℕ × ℕ :=
  let c1 := max l1 (min h1 t1)
  let c2 := max l2 (min h2 t2)
  let c3 := max l3 (min h3 t3)
  let r0 := s - (l1 + l2 + l3)
  let a2 := min r0 (c2 - l2)
  let r1 := r0 - a2
  let a3 := min r1 (c3 - l3)
  let r2 := r1 - a3
  let a1 := min r2 (c1 - l1)
  let r3 := r2 - a1
  let s1' := l1 + a1; let s2' := l2 + a2; let s3' := l3 + a3
  let b2 := min r3 (h2 - s2')
  let r4 := r3 - b2
  let b3 := min r4 (h3 - s3')
  let r5 := r4 - b3
  let b1 := min r5 (h1 - s1')
  (s1' + b1, s2' + b2, s3' + b3)

private lemma wf_pass (x1 y1 x2 y2 x3 y3 r : ℕ) :
    let a2 := min r (y2 - x2)
    let a3 := min (r - a2) (y3 - x3)
    let a1 := min (r - a2 - a3) (y1 - x1)
    let rem := r - a2 - a3 - a1
    a1 ≤ y1 - x1 ∧ a2 ≤ y2 - x2 ∧ a3 ≤ y3 - x3 ∧
    a1 + a2 + a3 + rem = r ∧
    (r ≤ (y1 - x1) + (y2 - x2) + (y3 - x3) → rem = 0) ∧
    ((y1 - x1) + (y2 - x2) + (y3 - x3) ≤ r → a1 = y1 - x1 ∧ a2 = y2 - x2 ∧ a3 = y3 - x3) := by
  dsimp only; omega

private lemma waterfill3_core {l1 h1 l2 h2 l3 h3 c1 c2 c3 s r0 a1 a2 a3 r3 b1 b2 b3 rem2 : ℕ}
    (hlo : l1 + l2 + l3 ≤ s) (hhi : s ≤ h1 + h2 + h3) (hr0 : r0 = s - (l1 + l2 + l3))
    (hc1 : l1 ≤ c1 ∧ c1 ≤ h1) (hc2 : l2 ≤ c2 ∧ c2 ≤ h2) (hc3 : l3 ≤ c3 ∧ c3 ≤ h3)
    (hp1 : a1 ≤ c1 - l1 ∧ a2 ≤ c2 - l2 ∧ a3 ≤ c3 - l3 ∧
      a1 + a2 + a3 + r3 = r0 ∧
      (r0 ≤ (c1 - l1) + (c2 - l2) + (c3 - l3) → r3 = 0) ∧
      ((c1 - l1) + (c2 - l2) + (c3 - l3) ≤ r0 → a1 = c1 - l1 ∧ a2 = c2 - l2 ∧ a3 = c3 - l3))
    (hp2 : b1 ≤ h1 - (l1 + a1) ∧ b2 ≤ h2 - (l2 + a2) ∧ b3 ≤ h3 - (l3 + a3) ∧
      b1 + b2 + b3 + rem2 = r3 ∧
      (r3 ≤ (h1 - (l1 + a1)) + (h2 - (l2 + a2)) + (h3 - (l3 + a3)) → rem2 = 0) ∧
      ((h1 - (l1 + a1)) + (h2 - (l2 + a2)) + (h3 - (l3 + a3)) ≤ r3 →
        b1 = h1 - (l1 + a1) ∧ b2 = h2 - (l2 + a2) ∧ b3 = h3 - (l3 + a3))) :
    (l1 + a1 + b1) + (l2 + a2 + b2) + (l3 + a3 + b3) = s ∧
    l1 ≤ l1 + a1 + b1 ∧ l1 + a1 + b1 ≤ h1 ∧
    l2 ≤ l2 + a2 + b2 ∧ l2 + a2 + b2 ≤ h2 ∧
    l3 ≤ l3 + a3 + b3 ∧ l3 + a3 + b3 ≤ h3 ∧
    ((l1 + a1 + b1 ≤ c1 ∧ l2 + a2 + b2 ≤ c2 ∧ l3 + a3 + b3 ≤ c3) ∨
     (c1 ≤ l1 + a1 + b1 ∧ c2 ≤ l2 + a2 + b2 ∧ c3 ≤ l3 + a3 + b3)) := by
  omega

private lemma waterfill3_spec {l1 h1 l2 h2 l3 h3 t1 t2 t3 s : ℕ}
    (hl1 : l1 ≤ h1) (hl2 : l2 ≤ h2) (hl3 : l3 ≤ h3)
    (hlo : l1 + l2 + l3 ≤ s) (hhi : s ≤ h1 + h2 + h3) :
    let w := waterfill3 l1 h1 l2 h2 l3 h3 t1 t2 t3 s
    let c1 := max l1 (min h1 t1)
    let c2 := max l2 (min h2 t2)
    let c3 := max l3 (min h3 t3)
    w.1 + w.2.1 + w.2.2 = s ∧
    l1 ≤ w.1 ∧ w.1 ≤ h1 ∧ l2 ≤ w.2.1 ∧ w.2.1 ≤ h2 ∧ l3 ≤ w.2.2 ∧ w.2.2 ≤ h3 ∧
    ((w.1 ≤ c1 ∧ w.2.1 ≤ c2 ∧ w.2.2 ≤ c3) ∨ (c1 ≤ w.1 ∧ c2 ≤ w.2.1 ∧ c3 ≤ w.2.2)) :=
  waterfill3_core hlo hhi rfl
    ⟨le_max_left _ _, max_le hl1 (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hl2 (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hl3 (min_le_left _ _)⟩
    (wf_pass l1 (max l1 (min h1 t1)) l2 (max l2 (min h2 t2)) l3 (max l3 (min h3 t3)) (s - (l1 + l2 + l3)))
    (wf_pass _ h1 _ h2 _ h3 _)

private lemma binL_le_binR_of_raw_succ {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N) (hs : 1 ≤ s)
    (hA1 : -1 ≤ A) (hA2 : A ≤ 1) (hE2 : E ≤ 1)
    (hmn1 : mn ≤ 1) (hmn_mx : mn ≤ mx) (hmx1 : N - 1 ≤ mx)
    (hb1 : s + 1 ≤ 2 * N + A - 3 * mn)
    (hb2 : s + 1 ≤ 3 * mx + E - N)
    (hb3 : s + 1 ≤ 2 * mx + E + B3 - N)
    (hb4 : 2 * (s + 1) ≤ N + A + E)
    (hb5 : 5 * (s + 1) ≤ N + 2 * A + 3 * E + 3 * B3) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, max_le_iff]
  simp only [le_min_iff]
  refine ⟨⟨⟨⟨hmn_mx, by clear * - hb1; omega⟩,
      ⟨by clear * - hN hs hE2 hmn1; omega, by clear * - hN hs hE2 hB1 hmn1; omega⟩⟩,
    ⟨⟨by clear * - hs hA2 hE2 hmx1 hb4; omega, by clear * - hs hA1 hA2 hE2 hb4; omega⟩,
     ⟨by clear * - hs hA2 hE2 hb4; omega, by clear * - hs hA2 hE2 hB1; omega⟩⟩⟩,
    ⟨⟨⟨by clear * - hb2; omega, by clear * - hb4; omega⟩,
      ⟨by clear * - hN hs hE2; omega, by clear * - hN hs hE2 hB1 hb4; omega⟩⟩,
     ⟨⟨by clear * - hb3; omega, by clear * - hb5; omega⟩,
      ⟨by clear * - hN hs hE2 hB3; omega, by clear * - hB3 hB1; omega⟩⟩⟩⟩

/-- Generic `3-chain` single-bin validity at `binLo` and `binHi` for standard bin parameters. -/
private lemma binLo_binHi_valid {N A E mn mx B3 B1 : ℤ} {smax : ℕ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hlo_le_hi : binLo N A E mn mx B3 B1 ≤ binHi N A E mn mx B3 B1 smax) :
    binHi N A E mn mx B3 B1 smax ≤ smax ∧
    binL N A E mn B3 (binLo N A E mn mx B3 B1) ≤ binR N A E mx B1 (binLo N A E mn mx B3 B1) ∧
    binL N A E mn B3 (binHi N A E mn mx B3 B1 smax) ≤ binR N A E mx B1 (binHi N A E mn mx B3 B1 smax) := by
  have hgen : -1 ≤ A ∧ A ≤ 1 ∧ -1 ≤ E ∧ E ≤ 1 ∧ 0 ≤ mn ∧ mn ≤ 1 ∧ N - 1 ≤ mx ∧ mx ≤ N ∧
      0 ≤ A + E ∧ -1 ≤ 2 * A + 3 * E := by
    rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  have hhi_le : binHi N A E mn mx B3 B1 smax ≤ smax := by
    have hle : binHiRaw N A E mn mx B3 smax ≤ (smax : ℤ) := min_le_left _ _
    dsimp only [binHi]; split_ifs <;> omega
  have hhi_ok : binL N A E mn B3 (binHi N A E mn mx B3 B1 smax) ≤
      binR N A E mx B1 (binHi N A E mn mx B3 B1 smax) := by
    dsimp only [binHi] at hlo_le_hi ⊢
    split_ifs at hlo_le_hi ⊢ with hh0
    · have hcast : ((binHiRaw N A E mn mx B3 smax).toNat : ℤ) = binHiRaw N A E mn mx B3 smax := by omega
      rw [hcast]; exact hh0.2
    · set h0 := binHiRaw N A E mn mx B3 smax
      have hh0_pos : 1 ≤ h0 := by
        by_contra hlt
        have h0_le : h0 ≤ 0 := by omega
        have hto : (h0 - 1).toNat = 0 := by omega
        rw [hto] at hlo_le_hi
        have hlo0 : binLo N A E mn mx B3 B1 = 0 := by omega
        have h0v : binL N A E mn B3 0 ≤ binR N A E mx B1 0 := by
          dsimp only [binLo] at hlo0; by_contra hc; simp [hc] at hlo0
        by_cases heq0 : h0 = 0
        · exact hh0 ⟨by omega, by rw [heq0]; exact h0v⟩
        · -- `h0 < 0` impossible when `binL 0 ≤ binR 0`!
          have hm1 : mn ≤ (2 * N + A - 0) / 3 :=
            le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans h0v (le_trans (min_le_left _ _) (min_le_right _ _)))
          have hm2 : (N + 0 - E + 2) / 3 ≤ mx :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
              (le_trans h0v (le_trans (min_le_left _ _) (min_le_left _ _)))
          have hm3 : (N + 0 - E - B3 + 1) / 2 ≤ mx :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
              (le_trans h0v (le_trans (min_le_left _ _) (min_le_left _ _)))
          have h0_ge : 0 ≤ h0 := by
            dsimp only [h0, binHiRaw]
            refine le_min (Int.natCast_nonneg smax) (le_min (by clear * - hm1; omega)
              (le_min (by clear * - hm2; omega) (le_min (by clear * - hm3; omega)
                (le_min (by clear * - hN hgen; omega) (by clear * - hN hB3 hgen; omega)))))
          omega
      have hcast : ((h0 - 1).toNat : ℤ) = h0 - 1 := by omega
      rw [hcast]
      by_cases hh0_1 : h0 = 1
      · have hlo0 : binLo N A E mn mx B3 B1 = 0 := by omega
        have h0v : binL N A E mn B3 0 ≤ binR N A E mx B1 0 := by
          dsimp only [binLo] at hlo0; by_contra hc; simp [hc] at hlo0
        rw [hh0_1]; exact h0v
      · have hh0_ge2 : 2 ≤ h0 := by omega
        have hraw : h0 ≤ 2 * N + A - 3 * mn ∧ h0 ≤ 3 * mx + E - N ∧ h0 ≤ 2 * mx + E + B3 - N ∧
            2 * h0 ≤ N + A + E ∧ 5 * h0 ≤ N + 2 * A + 3 * E + 3 * B3 := by
          dsimp only [h0, binHiRaw]
          have hle1 : binHiRaw N A E mn mx B3 smax ≤ 2 * N + A - 3 * mn :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hle2 : binHiRaw N A E mn mx B3 smax ≤ 3 * mx + E - N :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hle3 : binHiRaw N A E mn mx B3 smax ≤ 2 * mx + E + B3 - N :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          have hle4 : binHiRaw N A E mn mx B3 smax ≤ (N + A + E) / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
          have hle5 : binHiRaw N A E mn mx B3 smax ≤ (N + 2 * A + 3 * E + 3 * B3) / 5 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
          exact ⟨hle1, hle2, hle3, by clear * - hle4; omega, by clear * - hle5; omega⟩
        exact binL_le_binR_of_raw_succ hB3 hB1 hN (by omega)
          hgen.1 hgen.2.1 hgen.2.2.2.1 hgen.2.2.2.2.2.1
          hmn_mx hgen.2.2.2.2.2.2.1
          (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlo_ok : binL N A E mn B3 (binLo N A E mn mx B3 B1) ≤ binR N A E mx B1 (binLo N A E mn mx B3 B1) := by
    dsimp only [binLo] at hlo_le_hi ⊢
    split_ifs at hlo_le_hi ⊢ with h0
    · exact h0
    · by_cases hhi1 : binHi N A E mn mx B3 B1 smax = 1
      · rw [← hhi1]; exact hhi_ok
      · have hhi_ge2 : 2 ≤ binHi N A E mn mx B3 B1 smax := by omega
        have hh2 : 2 ≤ binHiRaw N A E mn mx B3 smax := by
          dsimp only [binHi] at hhi_ge2; split_ifs at hhi_ge2 <;> omega
        have hle1 : 2 ≤ 2 * N + A - 3 * mn :=
          le_trans hh2 (le_trans (min_le_right _ _) (min_le_left _ _))
        have hle2 : 2 ≤ 3 * mx + E - N :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hle3 : 2 ≤ 2 * mx + E + B3 - N :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
        have hle4 : 2 ≤ (N + A + E) / 2 :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
        have hle5 : 2 ≤ (N + 2 * A + 3 * E + 3 * B3) / 5 :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
        exact binL_le_binR_of_raw_succ hB3 hB1 hN (le_refl 1)
          hgen.1 hgen.2.1 hgen.2.2.2.1 hgen.2.2.2.2.2.1
          hmn_mx hgen.2.2.2.2.2.2.1
          hle1 hle2 hle3 (by clear * - hle4; omega) (by clear * - hle5; omega)
  exact ⟨hhi_le, hlo_ok, hhi_ok⟩

private lemma bin_valid_of_lo_hi {N A E mn mx B3 B1 : ℤ} {smax u : ℕ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hlo : binLo N A E mn mx B3 B1 ≤ u)
    (hhi : u ≤ binHi N A E mn mx B3 B1 smax) :
    binL N A E mn B3 u ≤ binR N A E mx B1 u := by
  have hv := binLo_binHi_valid hB3 hB1 hN htype hmn_mx (le_trans hlo hhi)
  have hAE : -1 ≤ A ∧ A ≤ 1 ∧ E ≤ 1 := by
    rcases htype with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega
  exact binL_le_binR_convex (by omega) (by omega) (by omega)
    (Int.natCast_nonneg _) hAE.1 hAE.2.1 hAE.2.2 hv.2.1 hv.2.2 (by omega) (by omega)



-- =====================================================================
-- Section 1: Exact Leaf/Edge Lift Engine (`HasLeafTriple`) for `c2 = 1`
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

private def anyNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => cond (f n) true (anyNat n f)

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

private lemma anyNat_true {n : ℕ} {f : ℕ → Bool} (h : anyNat n f = true) : ∃ i < n, f i = true := by
  induction n with
  | zero => cases h
  | succ n ih =>
    unfold anyNat at h
    cases hfn : f n <;> simp [hfn] at h
    · rcases ih h with ⟨i, hi, hfi⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · exact ⟨n, Nat.lt_succ_self n, hfn⟩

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

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) : b = true ∧ t = true := by
  cases b <;> simp at h ⊢; exact h

private lemma add3_mod2_eq {x1 x2 x3 y1 y2 y3 z : ℤ}
    (h1 : x1 % 2 = y1 % 2) (h2 : x2 % 2 = y2 % 2) (h3 : x3 % 2 = y3 % 2)
    (hsum : (y1 + y2 + y3 - z) % 2 = 0) : (x1 + x2 + x3) % 2 = z % 2 := by
  have h12 : (x1 + x2) % 2 = (y1 + y2) % 2 := by omega
  have h123 : (x1 + x2 + x3) % 2 = (y1 + y2 + y3) % 2 := by omega
  omega

private lemma le_of_mul6_sub11_par {N S : ℤ}
    (h6 : 6 * N - 11 ≤ 6 * S) (hpar : S % 2 = N % 2) : N ≤ S := by omega

private lemma le_of_mul2_add3_par {S N : ℤ}
    (h2 : 2 * S ≤ 2 * N + 3) (hpar : S % 2 = N % 2) : S ≤ N := by omega

private lemma le_of_mul3_add5_par {S N : ℤ}
    (h3 : 3 * S ≤ 3 * N + 5) (hpar : S % 2 = N % 2) : S ≤ N := by omega

private lemma le_of_mul6_add11_par {S N : ℤ}
    (h6 : 6 * S ≤ 6 * N + 11) (hpar : S % 2 = N % 2) : S ≤ N := by omega

/-- Fast Mode 1 witness checker for finite `d <= 37`, `s in 4..9` (`o = (0, b2, 0)`). -/
private def s4aTupleOk (p q t s b3 b2 b1 : ℕ) : Bool :=
  let B3 := b3 - 2
  let nB : ℤ := (B3 : ℤ) + (b2 : ℤ) + (b1 : ℤ)
  [(p, t, q), (p, q, t)].any fun perm : ℕ × ℕ × ℕ =>
    let f1 := perm.1; let f2 := perm.2.1; let f3 := perm.2.2
    if f1 < 2 ∨ f2 < 3 ∨ f3 < 2 then false else
    (List.range (s + 1)).any fun u1 =>
      let L1 := binLpN ((f1 : ℤ) - 1) 1 0 1 B3 0 u1
      let R1 := binRpN ((f1 : ℤ) - 1) 1 0 ((f1 : ℤ) - 1) b1 0 u1
      if L1 > R1 then false else
      (List.range (s + 1 - u1)).any fun u3 =>
        let u2 := s - u1 - u3
        let L3 := binLpN ((f3 : ℤ) - 1) 1 0 1 B3 0 u3
        let R3 := binRpN ((f3 : ℤ) - 1) 1 0 ((f3 : ℤ) - 1) b1 0 u3
        if L3 > R3 then false else
        let L2 := binLpN ((f2 : ℤ) - 3) (-1) 1 0 B3 b2 u2
        let R2 := binRpN ((f2 : ℤ) - 3) (-1) 1 (((f2 : ℤ) - 3) - 1) b1 b2 u2
        decide (L2 ≤ R2 ∧ L1 + L2 + L3 ≤ nB ∧ nB ≤ R1 + R2 + R3)

private def s4aTupleOkN (p q t s b3 b2 b1 : ℕ) : Bool :=
  let B3 := Nat.sub b3 2
  let nB18 := Nat.add (Nat.add (Nat.add B3 b2) b1) 18
  anyList [(p, t, q), (p, q, t)] fun perm =>
    let f1 := perm.1; let f2 := perm.2.1; let f3 := perm.2.2
    cond (Nat.ble 2 f1) (cond (Nat.ble 3 f2) (cond (Nat.ble 2 f3)
      (anyNat (Nat.add s 1) fun u1 =>
        let L1 := binLp6 (Nat.sub f1 1) 2 1 1 B3 0 u1
        let R1 := binRp6 (Nat.sub f1 1) 2 1 0 b1 0 u1
        cond (Nat.ble L1 R1)
          (anyNat (Nat.sub (Nat.add s 1) u1) fun u3 =>
            let u2 := Nat.sub (Nat.sub s u1) u3
            let L3 := binLp6 (Nat.sub f3 1) 2 1 1 B3 0 u3
            let R3 := binRp6 (Nat.sub f3 1) 2 1 0 b1 0 u3
            cond (Nat.ble L3 R3)
              (let L2 := binLp6 (Nat.sub f2 3) 0 2 0 B3 b2 u2
               let R2 := binRp6 (Nat.sub f2 3) 0 2 1 b1 b2 u2
               cond (Nat.ble L2 R2)
                 (cond (Nat.ble (Nat.add (Nat.add L1 L2) L3) nB18)
                   (Nat.ble nB18 (Nat.add (Nat.add R1 R2) R3)) false) false) false) false)
      false) false) false

private lemma s4aTupleOkN_to_orig {p q t s b3 b2 b1 : ℕ}
    (hs14 : s ≤ 14) (hok : s4aTupleOkN p q t s b3 b2 b1 = true) :
    s4aTupleOk p q t s b3 b2 b1 = true := by
  unfold s4aTupleOkN at hok; dsimp only at hok; simp only [nat_add_eq, nat_sub_eq] at hok
  rcases anyList_true hok with ⟨perm, hpm, hok⟩
  rcases cond_false_true hok with ⟨hf1, hok⟩
  rcases cond_false_true hok with ⟨hf2, hok⟩
  rcases cond_false_true hok with ⟨hf3, hok⟩
  have hf1' : 2 ≤ perm.1 := Nat.ble_eq.mp hf1
  have hf2' : 3 ≤ perm.2.1 := Nat.ble_eq.mp hf2
  have hf3' : 2 ≤ perm.2.2 := Nat.ble_eq.mp hf3
  rcases anyNat_true hok with ⟨u1, hu1, hok⟩
  rcases cond_false_true hok with ⟨hLR1, hok⟩
  rcases anyNat_true hok with ⟨u3, hu3, hok⟩
  rcases cond_false_true hok with ⟨hLR3, hok⟩
  rcases cond_false_true hok with ⟨hLR2, hok⟩
  rcases cond_false_true hok with ⟨hLsum, hRsum⟩
  have h1' := Nat.ble_eq.mp hLR1; have h2' := Nat.ble_eq.mp hLR2; have h3' := Nat.ble_eq.mp hLR3
  have h4' := Nat.ble_eq.mp hLsum; have h5' := Nat.ble_eq.mp hRsum
  have hc1 : ((perm.1 - 1 : ℕ) : ℤ) = (perm.1 : ℤ) - 1 := by omega
  have hc2 : ((perm.2.1 - 3 : ℕ) : ℤ) = (perm.2.1 : ℤ) - 3 := by omega
  have hc3 : ((perm.2.2 - 1 : ℕ) : ℤ) = (perm.2.2 : ℤ) - 1 := by omega
  have eL1 := binLp6_eq (N := perm.1 - 1) (a1 := 2) (e1 := 1) (mn := 1) (B3 := b3 - 2) (o := 0) (u := u1) (A := 1) (E := 0) rfl rfl (by decide)
  have eR1 := binRp6_eq (N := perm.1 - 1) (a1 := 2) (e1 := 1) (mxd := 0) (B1 := b1) (o := 0) (u := u1) (A := 1) (E := 0) (mx := ((perm.1 - 1 : ℕ) : ℤ)) rfl rfl (by omega) (by decide) (by decide) (by omega)
  have eL2 := binLp6_eq (N := perm.2.1 - 3) (a1 := 0) (e1 := 2) (mn := 0) (B3 := b3 - 2) (o := b2) (u := s - u1 - u3) (A := -1) (E := 1) rfl rfl (by decide)
  have eR2 := binRp6_eq (N := perm.2.1 - 3) (a1 := 0) (e1 := 2) (mxd := 1) (B1 := b1) (o := b2) (u := s - u1 - u3) (A := -1) (E := 1) (mx := ((perm.2.1 - 3 : ℕ) : ℤ) - 1) rfl rfl (by omega) (by decide) (by decide) (by omega)
  have eL3 := binLp6_eq (N := perm.2.2 - 1) (a1 := 2) (e1 := 1) (mn := 1) (B3 := b3 - 2) (o := 0) (u := u3) (A := 1) (E := 0) rfl rfl (by decide)
  have eR3 := binRp6_eq (N := perm.2.2 - 1) (a1 := 2) (e1 := 1) (mxd := 0) (B1 := b1) (o := 0) (u := u3) (A := 1) (E := 0) (mx := ((perm.2.2 - 1 : ℕ) : ℤ)) rfl rfl (by omega) (by decide) (by decide) (by omega)
  rw [hc1] at eL1 eR1; rw [hc2] at eL2 eR2; rw [hc3] at eL3 eR3
  norm_num at eL1 eR1 eL2 eR2 eL3 eR3
  unfold s4aTupleOk; dsimp only
  rw [List.any_eq_true]; refine ⟨perm, hpm, ?_⟩
  rw [if_neg (by omega)]
  rw [List.any_eq_true]; refine ⟨u1, List.mem_range.mpr hu1, ?_⟩
  rw [if_neg (by clear * - h1' eL1 eR1; omega)]
  rw [List.any_eq_true]; refine ⟨u3, List.mem_range.mpr hu3, ?_⟩
  rw [if_neg (by clear * - h3' eL3 eR3; omega)]
  apply decide_eq_true
  clear * - h2' h4' h5' eL1 eR1 eL2 eR2 eL3 eR3; omega

private def s4aCheckSN (s : ℕ) : Bool :=
  allNat 28 fun d0 =>
    let d := Nat.add d0 10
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
                             (let rem := Nat.sub d s
                              allNat (Nat.add (Nat.div rem 3) 1) fun p =>
                                cond (Nat.ble 2 p)
                                  (allNat (Nat.add (Nat.div (Nat.sub rem p) 2) 1) fun q =>
                                    cond (Nat.ble p q)
                                      (cond (cond (Nat.beq p 2) (Nat.beq q 2) false) true
                                        (let t := Nat.sub (Nat.sub rem p) q
                                         cond (Nat.ble q t) (s4aTupleOkN p q t s b3 b2 b1) true)) true) true)
                             true) true) true) true) true)) true) true) true)

private lemma s4aCheckSN_at {s d p q t b3 b2 b1 c3 c2 : ℕ}
    (hchk : s4aCheckSN s = true)
    (hd10 : 10 ≤ d) (hd37 : d ≤ 37)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hbc_ge : s + 3 ≤ b3 + b2 + b1) (hbc_le : b3 + b2 + b1 + 6 ≤ d)
    (hcc_ge : s + 3 ≤ c3 + c2) (hcc_le : c3 + c2 + 6 ≤ d)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    s4aTupleOkN p q t s b3 b2 b1 = true := by
  unfold s4aCheckSN at hchk
  have h1 := allNat_true hchk (d - 10) (by omega)
  dsimp only at h1; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at h1
  rw [show d - 10 + 10 = d by omega] at h1
  have h2 := allNat_true h1 b2 (by omega)
  have h3 := allNat_true h2 b3 (by omega)
  rw [nble_false (by omega), cond_false, nble_true (by omega), cond_true,
    show d - 3 * b3 - 2 * b2 = b1 by omega,
    nble_true (by omega), cond_true, nble_true (by omega), cond_true,
    nble_false (by omega), cond_false, show 2 * s + b1 + 2 - b3 = c3 by omega,
    nble_true (by omega), cond_true, nbeq_true (by omega), cond_true,
    show (d - 3 * c3) / 2 = c2 by omega,
    nble_true (by omega), cond_true, nble_true (by omega), cond_true, nble_true (by omega), cond_true] at h3
  have h4 := allNat_true h3 p (by omega)
  rw [nble_true hp2, cond_true] at h4
  have h5 := allNat_true h4 q (by omega)
  rw [nble_true hpq, cond_true, show cond (Nat.beq p 2) (Nat.beq q 2) false = false by
    rw [nbeq_false (a := q) (b := 2) (by omega)]; cases Nat.beq p 2 <;> rfl, cond_false,
    show d - s - p - q = t by omega, nble_true hqt, cond_true] at h5
  exact h5

private lemma s4aCheckS_4 : s4aCheckSN 4 = true := by decide +kernel

private lemma s4aCheckS_5 : s4aCheckSN 5 = true := by decide +kernel

private lemma s4aCheckS_6 : s4aCheckSN 6 = true := by decide +kernel

private lemma s4aCheckS_7 : s4aCheckSN 7 = true := by decide +kernel

private lemma s4aCheckS_8 : s4aCheckSN 8 = true := by decide +kernel

private lemma s4aCheckS_9 : s4aCheckSN 9 = true := by decide +kernel

private lemma realizable_h1_4A {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hd10 : 10 ≤ d) (hd37 : d ≤ 37) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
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
  have hs9 : s ≤ 9 := by omega
  have hchk : s4aCheckSN s = true := by
    rcases (by omega : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact s4aCheckS_4
    · exact s4aCheckS_5
    · exact s4aCheckS_6
    · exact s4aCheckS_7
    · exact s4aCheckS_8
    · exact s4aCheckS_9
  have h5 := s4aTupleOkN_to_orig (by omega)
    (s4aCheckSN_at hchk hd10 hd37 hp2 hpq hqt hq3 hb3_gt hb2 hb1 hc3_gt hc2
      hbc_ge hbc_le hcc_ge hcc_le hd_a hd_b hd_c hbc3)
  unfold s4aTupleOk at h5; dsimp only at h5
  rw [List.any_eq_true] at h5; rcases h5 with ⟨perm, hpm, h5⟩
  by_cases hbad : perm.1 < 2 ∨ perm.2.1 < 3 ∨ perm.2.2 < 2
  · rw [if_pos hbad] at h5; cases h5
  · rw [if_neg hbad] at h5
    push Not at hbad; rcases hbad with ⟨hf1, hf2, hf3⟩
    rw [List.any_eq_true] at h5; rcases h5 with ⟨u1, hu1m, h5⟩
    by_cases hgt1 : binLpN ((perm.1 : ℤ) - 1) 1 0 1 (b3 - 2 : ℕ) 0 u1 >
        binRpN ((perm.1 : ℤ) - 1) 1 0 ((perm.1 : ℤ) - 1) b1 0 u1
    · rw [if_pos hgt1] at h5; cases h5
    · rw [if_neg hgt1] at h5
      rw [List.any_eq_true] at h5; rcases h5 with ⟨u3, hu3m, h5⟩
      by_cases hgt3 : binLpN ((perm.2.2 : ℤ) - 1) 1 0 1 (b3 - 2 : ℕ) 0 u3 >
          binRpN ((perm.2.2 : ℤ) - 1) 1 0 ((perm.2.2 : ℤ) - 1) b1 0 u3
      · rw [if_pos hgt3] at h5; cases h5
      · rw [if_neg hgt3] at h5
        rw [List.mem_range] at hu1m hu3m
        have h5' := of_decide_eq_true h5
        simp only [binLpN_eq, binRpN_eq] at h5' hgt1 hgt3
        push Not at hgt1 hgt3
        rcases h5' with ⟨h2ok, hFL, hFR⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm; rcases hpm with rfl | rfl
        · rcases chain3_mode1_bounds (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
            (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
            (s1 := u1) (s2 := s - u1 - u3) (s3 := u3) (o1 := 0) (o2 := b2) (o3 := 0)
            (Or.inl rfl) (by omega) (Or.inl rfl) (by omega)
            hf1 hf2 hf3 (by omega) (by omega) (by omega) (by omega) (by omega)
            hgt1 h2ok hgt3 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
            by rw [hfy, show b3 - 2 + 2 = b3 by omega], by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩
        · rcases chain3_mode1_bounds (d := d) (f1 := p) (f2 := q) (f3 := t) (s := s)
            (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
            (s1 := u1) (s2 := s - u1 - u3) (s3 := u3) (o1 := 0) (o2 := b2) (o3 := 0)
            (Or.inl rfl) (by omega) (Or.inl rfl) (by omega)
            hf1 hf2 hf3 (by omega) (by omega) (by omega) (by omega) (by omega)
            hgt1 h2ok hgt3 hFL hFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, hfx, by rw [hfy, show b3 - 2 + 2 = b3 by omega],
            by rw [hfz, show c3 - 2 + 2 = c3 by omega], hxyz, htr⟩

-- =====================================================================
-- Case 4B (`4 <= s`, `38 <= d`, Mode 1 on `(p, t, q)`, `o = (0, b2, 0)`)
-- =====================================================================

/-- Hole-free lower endpoint at `0`: `0` if `binLp 0 <= binRp 0`, else `1`. -/
private def binLoP (N A E mn mx B3 B1 o : ℤ) : ℕ :=
  if binLp N A E mn B3 o 0 ≤ binRp N A E mx B1 o 0 then 0 else 1

private lemma binLo_le_binLoP (N A E mn mx B3 B1 o : ℤ) :
    binLo N A E mn mx B3 B1 ≤ binLoP N A E mn mx B3 B1 o := by
  unfold binLo binLoP
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exfalso; exact h1 (binLp_le_binRp_iff.mp h2).1
  · exact le_rfl

private lemma binLoP_zero_ok {N A E mn mx B3 B1 o : ℤ} {u : ℕ}
    (hlo : binLoP N A E mn mx B3 B1 o ≤ u) (hu0 : u = 0) :
    binLp N A E mn B3 o 0 ≤ binRp N A E mx B1 o 0 := by
  subst hu0; unfold binLoP at hlo
  split_ifs at hlo with h
  · exact h
  · omega

/-- Exact outer `binHi` characterization (`A = 1, E = 0, mn = 1, mx = N, o = 0`). -/
private lemma outer_binHi_char {N B3 B1 : ℤ} {s : ℕ}
    (hN : 1 ≤ N) (hB3 : 3 ≤ B3) (hB1 : 2 ≤ B1) (hs4 : 4 ≤ s) (hsB : (s : ℤ) ≤ B3 + 1) :
    (N < 2 * B3 → (binHi N 1 0 1 N B3 B1 s : ℤ) = min (s : ℤ) (N / 2)) ∧
    (2 * B3 ≤ N → (s : ℤ) - 1 ≤ (binHi N 1 0 1 N B3 B1 s : ℤ) ∧ (binHi N 1 0 1 N B3 B1 s : ℤ) ≤ s) ∧
    binLoP N 1 0 1 N B3 B1 0 ≤ binHi N 1 0 1 N B3 B1 s := by
  have hraw : binHiRaw N 1 0 1 N B3 s =
      min (s : ℤ) (min (2 * N - 2) (min ((N + 1) / 2) ((N + 2 + 3 * B3) / 5))) := by
    unfold binHiRaw; omega
  have h1 : N < 2 * B3 → (binHi N 1 0 1 N B3 B1 s : ℤ) = min (s : ℤ) (N / 2) := by
    intro hlt
    by_cases hN1 : N = 1
    · subst hN1
      have hr : binHiRaw 1 1 0 1 1 B3 s = 0 := by rw [hraw]; omega
      simp only [binHi, hr, binL, binR]; split_ifs <;> omega
    · have hr : binHiRaw N 1 0 1 N B3 s = min (s : ℤ) ((N + 1) / 2) := by rw [hraw]; omega
      obtain ⟨h0, hh0⟩ : ∃ x : ℤ, x = binHiRaw N 1 0 1 N B3 s := ⟨_, rfl⟩
      dsimp only [binHi]; rw [← hh0]; rw [hr] at hh0
      by_cases hok : 0 ≤ h0 ∧ binL N 1 0 1 B3 h0 ≤ binR N 1 0 N B1 h0
      · rw [if_pos hok]; simp only [binL, binR] at hok; omega
      · rw [if_neg hok]
        have hlt_s : (N + 1) / 2 ≤ (s : ℤ) ∧ N % 2 = 1 := by
          by_contra hbad
          apply hok
          refine ⟨by omega, ?_⟩
          simp only [binR]; repeat apply le_min
          all_goals (simp only [binL]; repeat apply max_le)
          all_goals omega
        omega
  have h2 : 2 * B3 ≤ N → (s : ℤ) - 1 ≤ (binHi N 1 0 1 N B3 B1 s : ℤ) ∧ (binHi N 1 0 1 N B3 B1 s : ℤ) ≤ s := by
    intro hge
    have hr : (s : ℤ) - 1 ≤ binHiRaw N 1 0 1 N B3 s ∧ binHiRaw N 1 0 1 N B3 s ≤ s := by rw [hraw]; omega
    obtain ⟨h0, hh0⟩ : ∃ x : ℤ, x = binHiRaw N 1 0 1 N B3 s := ⟨_, rfl⟩
    dsimp only [binHi]; rw [← hh0]; rw [← hh0] at hr
    split_ifs with hok
    · omega
    · have hle : h0 = s := by
        by_contra hne
        have heq : h0 = (s : ℤ) - 1 := by omega
        apply hok; refine ⟨by omega, ?_⟩
        rw [heq]; simp only [binL, binR]; omega
      omega
  have h3 : binLoP N 1 0 1 N B3 B1 0 ≤ binHi N 1 0 1 N B3 B1 s := by
    by_cases hN1 : N = 1
    · subst hN1
      have h1' := h1 (by omega)
      have hlo0 : binLoP 1 1 0 1 1 B3 B1 0 = 0 := by
        unfold binLoP
        have hT : binLp 1 1 0 1 B3 0 0 ≤ 1 ∧ 1 ≤ binRp 1 1 0 1 B1 0 0 :=
          binLp_le_target_le_binRp (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [if_pos (le_trans hT.1 hT.2)]
      omega
    · by_cases hlt : N < 2 * B3
      · have := h1 hlt; unfold binLoP; split_ifs <;> omega
      · have := h2 (by omega); unfold binLoP; split_ifs <;> omega
  exact ⟨h1, h2, h3⟩

/-- Bin-1 `binLoP <= binHi`, lower bound on `binHi`, and strict interior `binL + 1 <= binR` for `1 <= u <= binHi - 2`. -/
private lemma mid_binHi_props {N B3 B1 o : ℤ} {s : ℕ}
    (hN : 7 ≤ N) (hB3 : 3 ≤ B3) (hB1 : 2 ≤ B1) (hs4 : 4 ≤ s) (hsB : (s : ℤ) ≤ B3 + 1) :
    binLoP N (-1) 1 0 (N - 1) B3 B1 o ≤ binHi N (-1) 1 0 (N - 1) B3 B1 s ∧
    min (s : ℤ) (min ((N - 1) / 2) ((N + 1 + 3 * B3) / 5)) - 1 ≤ (binHi N (-1) 1 0 (N - 1) B3 B1 s : ℤ) ∧
    (∀ u : ℕ, 1 ≤ u → u + 2 ≤ binHi N (-1) 1 0 (N - 1) B3 B1 s →
      binL N (-1) 1 0 B3 u + 1 ≤ binR N (-1) 1 (N - 1) B1 u) := by
  have hraw : binHiRaw N (-1) 1 0 (N - 1) B3 s = min (s : ℤ) (min (N / 2) ((N + 1 + 3 * B3) / 5)) := by
    unfold binHiRaw; omega
  have hhi_ge : min (s : ℤ) (min ((N - 1) / 2) ((N + 1 + 3 * B3) / 5)) - 1 ≤ (binHi N (-1) 1 0 (N - 1) B3 B1 s : ℤ) := by
    obtain ⟨h0, hh0⟩ : ∃ x : ℤ, x = binHiRaw N (-1) 1 0 (N - 1) B3 s := ⟨_, rfl⟩
    dsimp only [binHi]; rw [← hh0]; rw [hraw] at hh0; split_ifs <;> omega
  have hhi_ge2 : 2 ≤ binHi N (-1) 1 0 (N - 1) B3 B1 s := by
    obtain ⟨h0, hh0⟩ : ∃ x : ℤ, x = binHiRaw N (-1) 1 0 (N - 1) B3 s := ⟨_, rfl⟩
    dsimp only [binHi]; rw [← hh0]; rw [hraw] at hh0
    have hh0_ge3 : 3 ≤ h0 := by omega
    split_ifs <;> omega
  have hlo_le : binLoP N (-1) 1 0 (N - 1) B3 B1 o ≤ binHi N (-1) 1 0 (N - 1) B3 B1 s := by
    unfold binLoP; split_ifs <;> omega
  have hint : ∀ u : ℕ, 1 ≤ u → u + 2 ≤ binHi N (-1) 1 0 (N - 1) B3 B1 s →
      binL N (-1) 1 0 B3 u + 1 ≤ binR N (-1) 1 (N - 1) B1 u := by
    intro u hu1 hu2
    have hur : (u : ℤ) + 2 ≤ binHiRaw N (-1) 1 0 (N - 1) B3 s := by
      obtain ⟨h0, hh0⟩ : ∃ x : ℤ, x = binHiRaw N (-1) 1 0 (N - 1) B3 s := ⟨_, rfl⟩
      dsimp only [binHi] at hu2; rw [← hh0] at hu2 ⊢; split_ifs at hu2 <;> omega
    rw [hraw] at hur
    simp only [binR]; repeat apply le_min
    all_goals (apply le_sub_iff_add_le.mp; simp only [binL]; repeat apply max_le)
    all_goals omega
  exact ⟨hlo_le, hhi_ge, hint⟩

private lemma binLoP_eq_zero_iff (N A E mn mx B3 B1 o : ℤ) :
    binLoP N A E mn mx B3 B1 o = 0 ↔
      binL N A E mn B3 0 ≤ binR N A E mx B1 0 ∧
      (binL N A E mn B3 0 = binR N A E mx B1 0 → binL N A E mn B3 0 % 2 = (N + 0 + E + o) % 2) := by
  unfold binLoP
  split_ifs with h
  · exact ⟨fun _ => binLp_le_binRp_iff.mp h, fun _ => rfl⟩
  · exact Iff.intro (fun h0 => nomatch h0) (fun hc => absurd (binLp_le_binRp_iff.mpr hc) h)

private lemma binLoP_eq_zero_of_lt {N A E mn mx B3 B1 o : ℤ}
    (h : binL N A E mn B3 0 < binR N A E mx B1 0) :
    binLoP N A E mn mx B3 B1 o = 0 :=
  (binLoP_eq_zero_iff _ _ _ _ _ _ _ _).mpr ⟨le_of_lt h, fun heq => absurd heq (ne_of_lt h)⟩

/-- Zero-penalty hole-free lemma: if `binL <= binR` and `binRp = binR`, then `binLp <= binRp`. -/
private lemma binLp_le_binRp_of_eq_binR {N A E mn mx B3 B1 o u : ℤ}
    (hraw : binL N A E mn B3 u ≤ binR N A E mx B1 u)
    (heq : binRp N A E mx B1 o u = binR N A E mx B1 u) :
    binLp N A E mn B3 o u ≤ binRp N A E mx B1 o u := by
  have hp := binRp_props N A E mx B1 o u
  rw [binLp_le_binRp_iff]
  refine ⟨hraw, fun h => ?_⟩
  rw [h, ← heq]; exact hp.2.2

/-- Exact `r1Loss <= 1` residue on outer bin (`A = 1, E = 0, o = 0`) ensures `binLp <= binRp` (even if `R3 < R1`)
    and `3 * binRp >= 2*N + 1 - u - 1` whenever `R = R1`. -/
private lemma outer_ap_ok {N B3 B1 : ℤ} {s u : ℕ}
    (hN : 1 ≤ N) (hB3 : 3 ≤ B3) (hB1 : 2 ≤ B1) (_hs4 : 4 ≤ s) (_hsB : (s : ℤ) ≤ B3 + 1)
    (hlo : binLoP N 1 0 1 N B3 B1 0 ≤ u) (hhi : u ≤ binHi N 1 0 1 N B3 B1 s)
    (hmod : (u : ℤ) % 3 = (2 * N + 1 - (N + 1) % 2) % 3) :
    binLp N 1 0 1 B3 0 u ≤ binRp N 1 0 N B1 0 u ∧
    (2 * N + 1 - u - 1 ≤ 3 * binRp N 1 0 N B1 0 u ∨
      (N + u + B1 - 3 ≤ 2 * binRp N 1 0 N B1 0 u ∧ 5 * (u : ℤ) + 3 * B1 + 1 ≤ N)) := by
  have hraw : binL N 1 0 1 B3 u ≤ binR N 1 0 N B1 u :=
    bin_valid_of_lo_hi (by omega) (by omega) hN (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega)
      (le_trans (binLo_le_binLoP _ _ _ _ _ _ _ _) hlo) hhi
  have hR_min : binR N 1 0 N B1 u = min ((2 * N + 1 - u) / 3) ((N + u + B1) / 2) := by
    simp only [binR]; omega
  by_cases hr1 : (2 * N + 1 - u) / 3 ≤ (N + u + B1) / 2
  · have hReq : binR N 1 0 N B1 u = (2 * N + 1 - u) / 3 := by rw [hR_min]; omega
    have hRpeq : binRp N 1 0 N B1 0 u = binR N 1 0 N B1 u ∧ 2 * N + 1 - u - 1 ≤ 3 * binRp N 1 0 N B1 0 u := by
      unfold binRp; dsimp only; rw [hReq]
      by_cases hN2 : N % 2 = 0 <;> (split_ifs with hpar <;> (clear * - hmod hN2 hpar; omega))
    exact ⟨binLp_le_binRp_of_eq_binR hraw hRpeq.1, Or.inl hRpeq.2⟩
  · have hReq : binR N 1 0 N B1 u = (N + u + B1) / 2 := by rw [hR_min]; omega
    have hLR : binLp N 1 0 1 B3 0 u ≤ binRp N 1 0 N B1 0 u := by
      by_cases hu0 : u = 0
      · subst hu0; exact binLoP_zero_ok hlo rfl
      · have hstrict : binL N 1 0 1 B3 u + 1 ≤ binR N 1 0 N B1 u := by
          rw [hReq]; simp only [binL]; omega
        have hp := binLp_props N 1 0 1 B3 0 u; have hr := binRp_props N 1 0 N B1 0 u
        clear * - hstrict hp hr; omega
    have hr3_lb : N + u + B1 - 3 ≤ 2 * binRp N 1 0 N B1 0 u := by
      have hr := binRp_props N 1 0 N B1 0 u; rw [hReq] at hr; omega
    exact ⟨hLR, Or.inr ⟨hr3_lb, by clear * - hr1; omega⟩⟩

/-- Outer-bin AP endpoint bounds (`r1Loss <= 1` arithmetic progression `[a, b] ⊆ [lo, hi]`). -/
private lemma outer_ap_bounds {N B3 B1 : ℤ} {s : ℕ}
    (hN : 1 ≤ N) (hB3 : 3 ≤ B3) (hB1 : 2 ≤ B1) (hs4 : 4 ≤ s) (hsB : (s : ℤ) ≤ B3 + 1) :
    let l := binLoP N 1 0 1 N B3 B1 0
    let h := binHi N 1 0 1 N B3 B1 s
    let r : ℕ := ((2 * N + 1 - (N + 1) % 2) % 3).toNat
    let a := l + (3 + r - l % 3) % 3
    let b := h - (3 + h % 3 - r) % 3
    l ≤ a ∧ a ≤ b ∧ b ≤ h ∧ (a ≤ 3 ∧ (4 ≤ B1 → a ≤ 2)) ∧ a % 3 = r ∧ b % 3 = r ∧ r < 3 ∧
    (2 ≤ N → 1 ≤ b) ∧
    (N < 2 * B3 → h < s → b = h ∧ N + 1 - 2 * (b : ℤ) ≤ 2) := by
  dsimp only
  obtain ⟨l, hl⟩ : ∃ l, l = binLoP N 1 0 1 N B3 B1 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = binHi N 1 0 1 N B3 B1 s := ⟨_, rfl⟩
  rw [← hl, ← hh]
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = ((2 * N + 1 - (N + 1) % 2) % 3).toNat := ⟨_, rfl⟩
  rw [← hr_def]
  have hr_lt : r < 3 := by clear * - hr_def; omega
  have hr_eq : (r : ℤ) = (N / 2) % 3 := by
    clear * - hN hr_def; by_cases hN2 : N % 2 = 0 <;> omega
  have hl_le1 : l ≤ 1 := by rw [hl]; unfold binLoP; split_ifs <;> omega
  have ho := outer_binHi_char hN hB3 hB1 hs4 hsB
  rw [← hl, ← hh] at ho
  have ha_b : l + (3 + r - l % 3) % 3 ≤ 3 ∧ (4 ≤ B1 → l + (3 + r - l % 3) % 3 ≤ 2) := by
    refine ⟨by omega, fun hB1_4 => ?_⟩
    by_cases hl0 : l = 0
    · omega
    · have hl_ne : binLoP N 1 0 1 N B3 B1 0 ≠ 0 := by omega
      rw [ne_eq, binLoP_eq_zero_iff] at hl_ne
      by_cases hN9 : 9 ≤ N
      · exfalso; apply hl_ne
        have hlt : binL N 1 0 1 B3 0 < binR N 1 0 N B1 0 := by simp only [binL, binR]; clear * - hN9 hB3 hB1_4; omega
        exact ⟨le_of_lt hlt, fun heq => by omega⟩
      · have hL_eq : binL N 1 0 1 B3 0 = (N + 2) / 2 := by simp only [binL]; clear * - hN hB3; omega
        have hR_eq : binR N 1 0 N B1 0 = (2 * N + 1) / 3 := by simp only [binR]; clear * - hN hN9 hB1_4; omega
        rw [hL_eq, hR_eq] at hl_ne
        rcases (by clear * - hN hN9; omega : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (clear * - hl_ne hl_le1 hl0 hr_eq hr_lt; omega)
  have ha_le_b : l + (3 + r - l % 3) % 3 ≤ h - (3 + h % 3 - r) % 3 := by
    by_cases hlt : N < 2 * B3
    · have hh1 := ho.1 hlt
      by_cases hN6 : N < 6
      · have hN_cases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
        have hL_eq : binL N 1 0 1 B3 0 = (N + 2) / 2 := by simp only [binL]; clear * - hN hB3; omega
        have hR_eq : binR N 1 0 N B1 0 = min ((2 * N + 1) / 3) ((N + B1) / 2) := by simp only [binR]; clear * - hN hB1; omega
        by_cases hl0 : l = 0
        · have hl_eq : binLoP N 1 0 1 N B3 B1 0 = 0 := by omega
          rw [binLoP_eq_zero_iff, hL_eq, hR_eq] at hl_eq
          rcases hN_cases with rfl | rfl | rfl | rfl | rfl <;>
            (clear * - hl_eq hl0 hh1 hr_eq hr_lt hB1 hs4; omega)
        · have hl_ne : binLoP N 1 0 1 N B3 B1 0 ≠ 0 := by omega
          rw [ne_eq, binLoP_eq_zero_iff, hL_eq, hR_eq] at hl_ne
          rcases hN_cases with rfl | rfl | rfl | rfl | rfl <;>
            (clear * - hl_ne hl_le1 hl0 hh1 hr_eq hr_lt hB1 hs4; omega)
      · clear * - hh1 hl_le1 hr_eq hr_lt hN6 hs4; omega
    · have := ho.2.1 (by omega); clear * - this hl_le1 hr_lt hs4; omega
  have hb_ge1 : 2 ≤ N → 1 ≤ h - (3 + h % 3 - r) % 3 := by
    intro hN2
    by_cases hlt : N < 2 * B3
    · have hh1 := ho.1 hlt; clear * - hh1 hr_eq hr_lt hN2 hs4; omega
    · have := ho.2.1 (by omega); clear * - this hr_lt hs4; omega
  refine ⟨by omega, ha_le_b, by omega, ha_b, by omega, by omega, hr_lt, hb_ge1, ?_⟩
  intro hlt hhs
  have hh1 := ho.1 hlt
  have hmod : h % 3 = r := by clear * - hh1 hhs hr_eq hr_lt; omega
  exact ⟨by clear * - hmod hr_lt; omega, by clear * - hh1 hhs hmod hr_lt; omega⟩

/-- Given hole-free `q1` in `[qlo, qhi]` with `(q1 + a0 + a2) % 3 = s % 3`, produce the full FR witness. -/
private lemma mode1_fr_finish {d p q t s b3 b2 b1 c3 c2 a0 b0 a2 b2_ q1 : ℕ}
    (hd38 : 38 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (_hqt : q ≤ t) (hq3 : 3 ≤ q) (ht10 : 10 ≤ t) (hs4 : 4 ≤ s)
    (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1) (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (ha0_lo : binLoP (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 0 ≤ a0)
    (hb0_hi : b0 ≤ binHi (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (ha2_lo : binLoP (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0 ≤ a2)
    (hb2_hi : b2_ ≤ binHi (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (ha0b0 : a0 ≤ b0) (ha2b2 : a2 ≤ b2_)
    (hr0 : (a0 : ℤ) % 3 = (2 * (p - 1 : ℕ) + 1 - ((p - 1 : ℕ) + 1) % 2) % 3)
    (hr0b : (b0 : ℤ) % 3 = (a0 : ℤ) % 3)
    (hr2 : (a2 : ℤ) % 3 = (2 * (q - 1 : ℕ) + 1 - ((q - 1 : ℕ) + 1) % 2) % 3)
    (hr2b : (b2_ : ℤ) % 3 = (a2 : ℤ) % 3)
    (hq1_lo : s ≤ b0 + b2_ + q1) (hq1_hi : a0 + a2 + q1 ≤ s) (hq1_m : (q1 + a0 + a2) % 3 = s % 3)
    (h1ok : binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 q1 ≤ binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1) :
    ∃ q0 q1' q2 : ℕ, q0 + q1' + q2 = s ∧
      binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 q0 ≤ binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 q0 ∧
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 q1' ≤ binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1' ∧
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 q2 ≤ binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 q2 ∧
      ((b3 - 2) + b2 + b1 : ℕ) ≤
        binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 q0 +
        binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1' +
        binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 q2 := by
  have hB3_3 : (3 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hs4 hb3_gt; omega
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = max a0 (s - q1 - b2_) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = s - q1 - u0 := ⟨_, rfl⟩
  have hu_b : a0 ≤ u0 ∧ u0 ≤ b0 ∧ a2 ≤ u2 ∧ u2 ≤ b2_ ∧ u0 + q1 + u2 = s ∧
      (u0 : ℤ) % 3 = (a0 : ℤ) % 3 ∧ (u2 : ℤ) % 3 = (a2 : ℤ) % 3 := by
    clear * - hu0 hu2 ha0b0 ha2b2 hr0b hr2b hq1_lo hq1_hi hq1_m; omega
  have hu_sum : u0 + q1 + u2 = s := hu_b.2.2.2.2.1
  have h0ok := outer_ap_ok (N := (p - 1 : ℕ)) (B3 := (b3 - 2 : ℕ)) (B1 := b1) (s := s) (u := u0)
    (by clear * - hp2; omega) hB3_3 (by clear * - hb1; omega) hs4 (by clear * - hb3_gt; omega)
    (le_trans ha0_lo hu_b.1) (le_trans hu_b.2.1 hb0_hi) (by rw [hu_b.2.2.2.2.2.1, hr0])
  have h2ok := outer_ap_ok (N := (q - 1 : ℕ)) (B3 := (b3 - 2 : ℕ)) (B1 := b1) (s := s) (u := u2)
    (by clear * - hq3; omega) hB3_3 (by clear * - hb1; omega) hs4 (by clear * - hb3_gt; omega)
    (le_trans ha2_lo hu_b.2.2.1) (le_trans hu_b.2.2.2.1 hb2_hi) (by rw [hu_b.2.2.2.2.2.2, hr2])
  clear ha0_lo hb0_hi ha2_lo hb2_hi hr0 hr0b hr2 hr2b ha0b0 ha2b2 hq1_lo hq1_hi hq1_m hu0 hu2 hu_b
  have h1_min : 2 * ((t - 3 : ℕ) : ℤ) - 1 - q1 - 5 ≤ 3 * binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1 ∨
      ((((t - 3 : ℕ) : ℤ) + q1 - 1 + b1 - 3 ≤ 2 * binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1) ∧
        5 * (q1 : ℤ) + 3 * b1 + 2 ≤ ((t - 3 : ℕ) : ℤ)) := by
    have hr1p := binRp_props (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1
    have hR_min : binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 q1 =
        min ((2 * ((t - 3 : ℕ) : ℤ) - 1 - q1) / 3) ((((t - 3 : ℕ) : ℤ) + q1 - 1 + b1) / 2) := by
      simp only [binR]; clear * - ht10 hb1; omega
    by_cases hle : (2 * ((t - 3 : ℕ) : ℤ) - 1 - q1) / 3 ≤ (((t - 3 : ℕ) : ℤ) + q1 - 1 + b1) / 2
    · left; rw [hR_min] at hr1p; clear * - hr1p hle; omega
    · right; rw [hR_min] at hr1p; exact ⟨by clear * - hr1p hle; omega, by clear * - hle; omega⟩
  have hpar0 := (binRp_props (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 u0).2.2
  have hpar1 := (binRp_props (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1).2.2
  have hpar2 := (binRp_props (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 u2).2.2
  have hu0_hi : 2 * (u0 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by
    have h := (binLp_le_binRp_iff.mp h0ok.1).1; simp only [binL, binR] at h; clear * - h; omega
  have hu2_hi : 2 * (u2 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by
    have h := (binLp_le_binRp_iff.mp h2ok.1).1; simp only [binL, binR] at h; clear * - h; omega
  have hq1_hi' : 2 * (q1 : ℤ) + 1 + b2 ≤ ((t - 3 : ℕ) : ℤ) := by
    have h := binLp_le_binRp_iff.mp h1ok
    have hle : 2 * (q1 : ℤ) + 1 ≤ ((t - 3 : ℕ) : ℤ) := by
      have h1 := h.1; simp only [binL, binR] at h1; clear * - h1; omega
    by_cases hb2_0 : b2 = 0
    · clear * - hle hb2_0; omega
    · have hb2_1 : b2 = 1 := by clear * - hb2 hb2_0; omega
      by_contra hlt
      have heq : ((t - 3 : ℕ) : ℤ) = 2 * (q1 : ℤ) + 1 := by clear * - hle hb2_1 hlt; omega
      have hL_ge : (q1 : ℤ) ≤ binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q1 := by
        simp only [binL]; clear * - heq; omega
      have hR_le : binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 q1 ≤ (q1 : ℤ) := by
        simp only [binR]; clear * - heq; omega
      have hL_eq : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q1 = (q1 : ℤ) := by
        have h1 := h.1; clear * - h1 hL_ge hR_le; omega
      have hR_eq : binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 q1 = (q1 : ℤ) := by
        have h1 := h.1; clear * - h1 hL_ge hR_le; omega
      have hpar := h.2 (hL_eq.trans hR_eq.symm)
      rw [hL_eq] at hpar; clear * - hpar heq hb2_1; omega
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 u0 +
      binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1 +
      binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 u2 := by
    have hsum_par : (binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 u0 +
        binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1 +
        binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 u2) % 2 = (((b3 - 2) + b2 + b1 : ℕ) : ℤ) % 2 :=
      add3_mod2_eq hpar0 hpar1 hpar2 (by clear * - hu_sum hd_a hd_b hb3_gt hs4 hp2 hq3 ht10; omega)
    apply le_of_mul6_sub11_par _ hsum_par
    obtain ⟨R0, hR0⟩ : ∃ x, x = binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 u0 := ⟨_, rfl⟩
    obtain ⟨R1, hR1⟩ : ∃ x, x = binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1 := ⟨_, rfl⟩
    obtain ⟨R2, hR2⟩ : ∃ x, x = binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 u2 := ⟨_, rfl⟩
    rw [← hR0] at h0ok ⊢
    rw [← hR1] at h1_min ⊢
    rw [← hR2] at h2ok ⊢
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by clear * - hp2; omega
    have hq1_c : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by clear * - hq3; omega
    have ht3 : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by clear * - ht10; omega
    have hnB6 : 6 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - 11 = 2 * ((p : ℤ) + q + t + s) + 2 * b2 + 4 * b1 - 23 := by
      clear * - hd_a hd_b hb3_gt hs4; omega
    have hnB6_c : 6 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - 11 = 4 * ((p : ℤ) + q + t) - 2 * s - 2 * c2 - 29 := by
      clear * - hd_a hd_b hd_c hbc3 hb3_gt hs4; omega
    have hsp : 2 * (u0 : ℤ) + 1 ≤ (p : ℤ) := by clear * - hu0_hi hp1; omega
    have hsq : 2 * (u2 : ℤ) + 1 ≤ (q : ℤ) := by clear * - hu2_hi hq1_c; omega
    have hst : 2 * (q1 : ℤ) + b2 + 4 ≤ (t : ℤ) := by clear * - hq1_hi' ht3; omega
    have hsum_z : (u0 : ℤ) + q1 + u2 = s := by exact_mod_cast hu_sum
    have hb1_z : (2 : ℤ) ≤ b1 := by exact_mod_cast hb1
    have hb2_z : (b2 : ℤ) ≤ 1 := by exact_mod_cast hb2
    have hc2_z : (2 : ℤ) ≤ c2 := by exact_mod_cast hc2
    have hu0_z : (0 : ℤ) ≤ u0 := Nat.cast_nonneg _
    have hq1_z : (0 : ℤ) ≤ q1 := Nat.cast_nonneg _
    have hu2_z : (0 : ℤ) ≤ u2 := Nat.cast_nonneg _
    have h0_6 : 4 * (p : ℤ) - 2 * u0 - 4 ≤ 6 * R0 ∨
        (3 * (p : ℤ) + 3 * u0 + 3 * b1 - 12 ≤ 6 * R0 ∧ 5 * (u0 : ℤ) + 3 * b1 + 2 ≤ p) := by
      rcases h0ok.2 with h | ⟨h, hlt⟩
      · left; clear * - h hp1; omega
      · right; exact ⟨by clear * - h hp1; omega, by clear * - hlt hp1; omega⟩
    have h1_6 : 4 * (t : ℤ) - 2 * q1 - 24 ≤ 6 * R1 ∨
        (3 * (t : ℤ) + 3 * q1 + 3 * b1 - 21 ≤ 6 * R1 ∧ 5 * (q1 : ℤ) + 3 * b1 + 5 ≤ t) := by
      rcases h1_min with h | ⟨h, hlt⟩
      · left; clear * - h ht3; omega
      · right; exact ⟨by clear * - h ht3; omega, by clear * - hlt ht3; omega⟩
    have h2_6 : 4 * (q : ℤ) - 2 * u2 - 4 ≤ 6 * R2 ∨
        (3 * (q : ℤ) + 3 * u2 + 3 * b1 - 12 ≤ 6 * R2 ∧ 5 * (u2 : ℤ) + 3 * b1 + 2 ≤ q) := by
      rcases h2ok.2 with h | ⟨h, hlt⟩
      · left; clear * - h hq1_c; omega
      · right; exact ⟨by clear * - h hq1_c; omega, by clear * - hlt hq1_c; omega⟩
    rcases h0_6 with hr0' | ⟨hr0', hr0_lt⟩ <;> rcases h1_6 with hr1' | ⟨hr1', hr1_lt⟩ <;> rcases h2_6 with hr2' | ⟨hr2', hr2_lt⟩
    · rw [hnB6_c]; linarith
    · rw [hnB6]
      by_cases hbad : u2 = 0 ∧ b1 = 2 ∧ (q : ℤ) = 8 ∧ (p : ℤ) = 2 * u0 + 1 ∧ (t : ℤ) = 2 * q1 + b2 + 4
      · exfalso; rcases hbad with ⟨rfl, rfl, hq8, hp_e, ht_e⟩
        clear * - hq8 hp_e ht_e hu_sum hd_a hd_b hb2; omega
      · have hpos : (0 : ℤ) ≤ ((q : ℤ) - 5 * u2 - 3 * b1 - 2) + 2 * ((p : ℤ) - 2 * u0 - 1) +
            2 * ((t : ℤ) - 2 * q1 - b2 - 4) + 6 * u2 + 2 * b1 - 5 := by
          clear * - hbad hr2_lt hsp hst hb1; omega
        linarith
    · rw [hnB6]; linarith
    · rw [hnB6]; linarith
    · rw [hnB6]
      by_cases hbad : u0 = 0 ∧ b1 = 2 ∧ (p : ℤ) = 8 ∧ (q : ℤ) = 2 * u2 + 1 ∧ (t : ℤ) = 2 * q1 + b2 + 4
      · exfalso; rcases hbad with ⟨rfl, rfl, hp8, hq_e, ht_e⟩
        clear * - hp8 hq_e ht_e hu_sum hd_a hd_b hb2; omega
      · have hpos : (0 : ℤ) ≤ ((p : ℤ) - 5 * u0 - 3 * b1 - 2) + 2 * ((q : ℤ) - 2 * u2 - 1) +
            2 * ((t : ℤ) - 2 * q1 - b2 - 4) + 6 * u0 + 2 * b1 - 5 := by
          clear * - hbad hr0_lt hsq hst hb1; omega
        linarith
    · rw [hnB6]; linarith
    · rw [hnB6]; linarith
    · rw [hnB6]; linarith
  exact ⟨u0, q1, u2, hu_sum, h0ok.1, h1ok, h2ok.1, hFR⟩

/-- Helper for `mode1_fr_b2_01`: when `q_top` hits a bin-1 parity hole, dropping to `q_top - 3` succeeds. -/
private lemma mode1_fr_drop3 {d p q t s b3 b2 b1 c3 c2 l0 h0 l1 h1 l2 h2 r0 r2 a0 b0 a2 b2_ qlo qhi q_top : ℕ}
    (hd38 : 38 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (ht10 : 10 ≤ t)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1) (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hd_ge_3s9 : 3 * s + 9 ≤ d) (hB3_3 : (3 : ℤ) ≤ (b3 - 2 : ℕ))
    (hl0 : l0 = binLoP (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 0)
    (hh0 : h0 = binHi (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (hl1 : l1 = binLoP (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 b2)
    (hh1 : h1 = binHi (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 s)
    (hl2 : l2 = binLoP (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0)
    (hh2 : h2 = binHi (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (hr0 : r0 = ((2 * ((p - 1 : ℕ) : ℤ) + 1 - (((p - 1 : ℕ) : ℤ) + 1) % 2) % 3).toNat)
    (hr2 : r2 = ((2 * ((q - 1 : ℕ) : ℤ) + 1 - (((q - 1 : ℕ) : ℤ) + 1) % 2) % 3).toNat)
    (ha0 : a0 = l0 + (3 + r0 - l0 % 3) % 3) (ha2 : a2 = l2 + (3 + r2 - l2 % 3) % 3)
    (hl0_le1 : l0 ≤ 1) (hl1_le1 : l1 ≤ 1) (hl2_le1 : l2 ≤ 1)
    (hb0_lb : h0 - 2 ≤ b0) (hb2_lb : h2 - 2 ≤ b2_)
    (ho0_2 : 2 * (b3 - 2 : ℕ) ≤ ((p - 1 : ℕ) : ℤ) → (s : ℤ) - 1 ≤ (h0 : ℤ) ∧ (h0 : ℤ) ≤ s)
    (ho2_2 : 2 * (b3 - 2 : ℕ) ≤ ((q - 1 : ℕ) : ℤ) → (s : ℤ) - 1 ≤ (h2 : ℤ) ∧ (h2 : ℤ) ≤ s)
    (hm1_int : ∀ u : ℕ, 1 ≤ u → u + 2 ≤ h1 →
      binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) u + 1 ≤ binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 u)
    (hap0 : l0 ≤ a0 ∧ a0 ≤ b0 ∧ b0 ≤ h0 ∧ (a0 ≤ 3 ∧ (4 ≤ (b1 : ℤ) → a0 ≤ 2)) ∧ a0 % 3 = r0 ∧ b0 % 3 = r0 ∧ r0 < 3 ∧
      (2 ≤ ((p - 1 : ℕ) : ℤ) → 1 ≤ b0) ∧
      (((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) → h0 < s → b0 = h0 ∧ ((p - 1 : ℕ) : ℤ) + 1 - 2 * (b0 : ℤ) ≤ 2))
    (hap2 : l2 ≤ a2 ∧ a2 ≤ b2_ ∧ b2_ ≤ h2 ∧ (a2 ≤ 3 ∧ (4 ≤ (b1 : ℤ) → a2 ≤ 2)) ∧ a2 % 3 = r2 ∧ b2_ % 3 = r2 ∧ r2 < 3 ∧
      (2 ≤ ((q - 1 : ℕ) : ℤ) → 1 ≤ b2_) ∧
      (((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) → h2 < s → b2_ = h2 ∧ ((q - 1 : ℕ) : ℤ) + 1 - 2 * (b2_ : ℤ) ≤ 2))
    (hqlo : qlo = max l1 (s - b0 - b2_)) (hqhi : qhi = min h1 (s - a0 - a2))
    (hq_top : q_top = qhi - (3 + qhi % 3 - (s - a0 - a2) % 3) % 3)
    (ha0a2l1 : a0 + a2 + l1 ≤ s)
    (hqtop_b : qlo ≤ q_top ∧ q_top ≤ qhi ∧ (q_top + a0 + a2) % 3 = s % 3)
    (hr0_z : (a0 : ℤ) % 3 = (2 * ((p - 1 : ℕ) : ℤ) + 1 - (((p - 1 : ℕ) : ℤ) + 1) % 2) % 3)
    (hr2_z : (a2 : ℤ) % 3 = (2 * ((q - 1 : ℕ) : ℤ) + 1 - (((q - 1 : ℕ) : ℤ) + 1) % 2) % 3)
    (htop_ok : ¬ (binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 q_top ≤
      binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q_top)) :
    ∃ q0 q1 q2 : ℕ, q0 + q1 + q2 = s ∧
      binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 q0 ≤ binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 q0 ∧
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 q1 ≤ binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1 ∧
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 q2 ≤ binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 q2 ∧
      ((b3 - 2) + b2 + b1 : ℕ) ≤
        binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 q0 +
        binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q1 +
        binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 q2 := by
  have hl1_le_qtop : l1 ≤ q_top := by clear * - hqlo hqtop_b; omega
  have hqtop_le_h1 : q_top ≤ h1 := by clear * - hqhi hqtop_b; omega
  have hqtop_raw : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q_top ≤
      binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 q_top :=
    bin_valid_of_lo_hi (by clear * - hB3_3; omega) (by clear * - hb1; omega) (by clear * - ht10; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) (by clear * - ht10; omega)
      (le_trans (binLo_le_binLoP _ _ _ _ _ _ _ _) (hl1 ▸ hl1_le_qtop))
      (hh1 ▸ hqtop_le_h1)
  have hqtop_eq : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q_top =
        binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 q_top ∧
      binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q_top % 2 ≠ (((t - 3 : ℕ) : ℤ) + q_top + 1 + b2) % 2 := by
    by_contra hc; push Not at hc; exact htop_ok (binLp_le_binRp_iff.mpr ⟨hqtop_raw, hc⟩)
  have hqtop_pos : 1 ≤ q_top := by
    by_contra h0'
    have h0_eq : q_top = 0 := by clear * - h0'; omega
    rw [h0_eq] at htop_ok
    exact htop_ok (binLoP_zero_ok (u := q_top) (hl1 ▸ hl1_le_qtop) h0_eq)
  have hqtop_ge_h1m1 : h1 ≤ q_top + 1 := by
    by_contra hlt; have := hm1_int q_top hqtop_pos (by clear * - hlt; omega); clear * - this hqtop_eq; omega
  have hb3_s2 : s + 2 ≤ b3 := by clear * - hd_b hd_c hbc3 hb1 hb2 hc2; omega
  have hB3_4 : (4 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hs4 hb3_s2; omega
  have hqtop_ge3 : 3 ≤ q_top := by
    by_contra hlt
    rcases (by clear * - hqtop_pos hlt; omega : q_top = 1 ∨ q_top = 2) with hq1 | hq2
    · have hlt_lr : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) (1 : ℕ) <
          binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 (1 : ℕ) := by
        simp only [binL, binR]; repeat apply lt_min
        all_goals (repeat apply max_lt)
        all_goals (clear * - ht10 hB3_3 hb1; omega)
      have h1 := hqtop_eq.1; rw [hq1] at h1; clear * - h1 hlt_lr; omega
    · have ht_10 : t = 10 := by
        by_contra hne
        have ht11 : 11 ≤ t := by clear * - ht10 hne; omega
        have hlt_lr : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) (2 : ℕ) <
            binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 (2 : ℕ) := by
          simp only [binL, binR]; repeat apply lt_min
          all_goals (repeat apply max_lt)
          all_goals (clear * - ht11 hB3_3 hb1; omega)
        have h1 := hqtop_eq.1; rw [hq2] at h1; clear * - h1 hlt_lr; omega
      have hb2_0 : b2 = 0 := by
        have hL3 : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) (2 : ℕ) = 3 := by
          rw [ht_10]; simp only [binL]; clear * - hB3_3; omega
        rw [hq2, hL3] at hqtop_eq; rw [ht_10] at hqtop_eq; clear * - hqtop_eq hb2; omega
      have hs89 : s = 9 := by
        have hs_rng : s = 8 ∨ s = 9 ∨ s = 10 := by
          clear * - hd38 ht_10 hb2_0 hpq hqt hd_a hd_b hd_c hbc3 hb1 hc2; omega
        rcases hs_rng with h8 | h9 | h10
        · clear * - hd38 ht_10 hb2_0 hpq hqt hd_a hd_b hd_c hbc3 hb3_gt hc3_gt hb1 hc2 h8; omega
        · exact h9
        · clear * - hd38 ht_10 hb2_0 hpq hqt hd_a hd_b hd_c hbc3 hb3_gt hc3_gt hb1 hc2 h10; omega
      have hpq10 : (p = 9 ∨ p = 10) ∧ q = 10 := by
        clear * - hd38 ht_10 hs89 hpq hqt hd_a; omega
      rcases hpq10 with ⟨hp910, hq10⟩
      have ha0_1 : a0 = 1 := by
        have hr0_1 : r0 = 1 := by rcases hp910 with rfl | rfl <;> (rw [hr0]; decide)
        rw [ha0, hr0_1]; clear * - hl0_le1; omega
      have ha2_1 : a2 = 1 := by
        have hr2_1 : r2 = 1 := by rw [hr2, hq10]; decide
        rw [ha2, hr2_1]; clear * - hl2_le1; omega
      have hh1_3 : h1 = 3 := by
        have hraw3 : binHiRaw (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) s = 3 := by
          rw [ht_10]; unfold binHiRaw; clear * - hs89 hB3_3 hb3_gt; omega
        rw [hh1, binHi]; rw [hraw3, if_pos]
        · rfl
        · refine ⟨by decide, ?_⟩; rw [ht_10]; simp only [binL, binR]
          repeat apply le_min
          all_goals (repeat apply max_le)
          all_goals (clear * - hB3_3 hb1; omega)
      clear * - ha0_1 ha2_1 hh1_3 hqhi hq_top hq2 hs89; omega
  have hq3_ge_l1 : l1 ≤ q_top - 3 := by
    by_cases h4 : 4 ≤ q_top
    · clear * - h4 hl1_le1; omega
    · have hq3_eq : q_top = 3 := by clear * - hqtop_ge3 h4; omega
      by_contra hlt
      have hl1_ne : binLoP (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 b2 ≠ 0 := by
        rw [← hl1]; clear * - hq3_eq hlt hl1_le1; omega
      have hL0 : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) 0 = ((t - 3 : ℕ) : ℤ) / 2 := by
        simp only [binL]; clear * - ht10 hB3_3; omega
      have hR0 : binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 0 =
          min ((2 * ((t - 3 : ℕ) : ℤ) - 1) / 3) ((((t - 3 : ℕ) : ℤ) - 1 + b1) / 2) := by
        simp only [binR]; clear * - ht10 hb1; omega
      rw [ne_eq, binLoP_eq_zero_iff, hL0, hR0] at hl1_ne
      have hb1_even : b1 = 2 ∧ ((t - 3 : ℕ) : ℤ) % 2 = 0 ∧ (((t - 3 : ℕ) : ℤ) / 2) % 2 = (b2 : ℤ) % 2 := by
        clear * - hl1_ne ht10 hb1 hb2; omega
      have ht11 : t = 11 := by
        by_contra hne
        have ht13 : 13 ≤ t := by clear * - ht10 hb1_even hne; omega
        have hlt_lr : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) (3 : ℕ) <
            binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 (3 : ℕ) := by
          simp only [binL, binR]; repeat apply lt_min
          all_goals (repeat apply max_lt)
          all_goals (clear * - ht13 hB3_4 hb1; omega)
        have h1 := hqtop_eq.1; rw [hq3_eq] at h1; clear * - h1 hlt_lr; omega
      have hR3 : binR ((11 - 3 : ℕ) : ℤ) (-1) 1 (((11 - 3 : ℕ) : ℤ) - 1) b1 (3 : ℕ) = 4 := by
        simp only [binR]; clear * - hb1; omega
      rw [hq3_eq, ht11] at hqtop_eq
      have hL3 : binL ((11 - 3 : ℕ) : ℤ) (-1) 1 0 (b3 - 2 : ℕ) (3 : ℕ) = 4 := hqtop_eq.1.trans hR3
      rw [hL3] at hqtop_eq; rw [ht11] at hb1_even
      clear * - hqtop_eq hb1_even hb2; omega
  have hneq_s : b0 + b2_ + q_top ≠ s := by
    intro heq_s
    by_cases hlt0 : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
    · by_cases hlt2 : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
      · by_cases h0s : h0 < s
        · by_cases h2s : h2 < s
          · have hp2b0 := (hap0.2.2.2.2.2.2.2.2 hlt0 h0s).2
            have hq2b2 := (hap2.2.2.2.2.2.2.2.2 hlt2 h2s).2
            have h1b2 : 1 ≤ b2_ := hap2.2.2.2.2.2.2.2.1 (by clear * - hq3; omega)
            have hgap : ((t - 3 : ℕ) : ℤ) - 2 * q_top ≥ 2 := by
              clear * - hp2b0 hq2b2 heq_s hd_a hd_ge_3s9 hp2 hq3 ht10; omega
            have hq_le_B3 : (q_top : ℤ) + 1 ≤ (b3 - 2 : ℕ) := by clear * - heq_s h1b2 hb3_s2; omega
            have hN1_23 : ((t - 3 : ℕ) : ℤ) - 2 * q_top = 2 ∨ ((t - 3 : ℕ) : ℤ) - 2 * q_top = 3 := by
              by_contra hnot
              have hge4 : 2 * (q_top : ℤ) + 4 ≤ ((t - 3 : ℕ) : ℤ) := by clear * - hgap hnot; omega
              have hlt_lr : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q_top <
                  binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 q_top := by
                simp only [binL, binR]; repeat apply lt_min
                all_goals (repeat apply max_lt)
                all_goals (clear * - hge4 hq_le_B3 hqtop_ge3 ht10 hb1; omega)
              have h1 := hqtop_eq.1; clear * - h1 hlt_lr; omega
            rcases hN1_23 with h2' | h3'
            · have hb2_0 : b2 = 0 := by clear * - h2' hp2b0 hq2b2 heq_s hd_a hd_b hd_c hbc3 hb1 hc2 hb2 hp2 hq3 ht10; omega
              have hL_eq : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q_top = (q_top : ℤ) + 1 := by
                simp only [binL]; clear * - h2' hq_le_B3 ht10; omega
              rw [hL_eq, hb2_0] at hqtop_eq; clear * - hqtop_eq h2'; omega
            · have hb2_1 : b2 = 1 := by clear * - h3' hp2b0 hq2b2 heq_s hd_a hd_b hd_c hbc3 hb1 hc2 hb2 hp2 hq3 ht10; omega
              have hL_eq : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) q_top = (q_top : ℤ) + 1 := by
                simp only [binL]; clear * - h3' hq_le_B3 ht10; omega
              rw [hL_eq, hb2_1] at hqtop_eq; clear * - hqtop_eq h3'; omega
          · clear * - hb2_lb heq_s h2s hqtop_ge3; omega
        · clear * - hb0_lb heq_s h0s hqtop_ge3; omega
      · have hh2' := ho2_2 (by clear * - hlt2; omega)
        have hq_eq3 : q_top = 3 := by clear * - hh2' hb2_lb heq_s hqtop_ge3; omega
        have ht_13 : 13 ≤ t := by clear * - hlt2 hd38 hpq hqt hd_a hd_b hd_c hbc3 hb2 hc2 hs4; omega
        have hlt_lr : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) (3 : ℕ) <
            binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 (3 : ℕ) := by
          simp only [binL, binR]; repeat apply lt_min
          all_goals (repeat apply max_lt)
          all_goals (clear * - ht_13 hB3_4 hb1; omega)
        have h1 := hqtop_eq.1; rw [hq_eq3] at h1; clear * - h1 hlt_lr; omega
    · have hh0' := ho0_2 (by clear * - hlt0; omega)
      have hq_eq3 : q_top = 3 := by clear * - hh0' hb0_lb heq_s hqtop_ge3; omega
      have ht_13 : 13 ≤ t := by clear * - hlt0 hd38 hpq hqt hd_a hd_b hd_c hbc3 hb2 hc2 hs4; omega
      have hlt_lr : binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) (3 : ℕ) <
          binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 (3 : ℕ) := by
        simp only [binL, binR]; repeat apply lt_min
        all_goals (repeat apply max_lt)
        all_goals (clear * - ht_13 hB3_4 hb1; omega)
      have h1 := hqtop_eq.1; rw [hq_eq3] at h1; clear * - h1 hlt_lr; omega
  have hq3_ge_qlo : qlo ≤ q_top - 3 := by
    clear * - hqlo hq3_ge_l1 hneq_s hqtop_b hap0 hap2 hqtop_ge3; omega
  have hq3_ok : binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 (q_top - 3 : ℕ) ≤
      binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 (q_top - 3 : ℕ) := by
    by_cases h0' : q_top - 3 = 0
    · rw [h0']; exact binLoP_zero_ok (u := q_top - 3) (hl1 ▸ hq3_ge_l1) h0'
    · have hstrict := hm1_int (q_top - 3) (by clear * - h0'; omega) (by clear * - hqtop_ge_h1m1 hqtop_b hqhi hqtop_ge3; omega)
      have hp := binLp_props (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 (q_top - 3 : ℕ)
      have hr := binRp_props (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 (q_top - 3 : ℕ)
      clear * - hstrict hp hr; omega
  exact mode1_fr_finish hd38 hp2 hpq hqt hq3 ht10 hs4 hb3_gt hb2 hb1 hc3_gt hc2 hd_a hd_b hd_c hbc3
    (hl0 ▸ hap0.1) (hh0 ▸ hap0.2.2.1) (hl2 ▸ hap2.1) (hh2 ▸ hap2.2.2.1) hap0.2.1 hap2.2.1
    hr0_z (by clear * - hap0; omega) hr2_z (by clear * - hap2; omega)
    (by clear * - hqlo hq3_ge_qlo; omega) (by clear * - hqhi hqtop_b ha0a2l1; omega)
    (by clear * - hqtop_b hqtop_ge3; omega) hq3_ok

/-- Complete Mode 1 FR witness (`mode1_fr_b2_01`) for `4 <= s`, `38 <= d`, `b2 <= 1`, `2 <= b1`, `2 <= c2`. -/
private lemma mode1_fr_b2_01 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hd38 : 38 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    let B3 : ℤ := (b3 - 2 : ℕ)
    let N0 : ℤ := (p - 1 : ℕ); let N1 : ℤ := (t - 3 : ℕ); let N2 : ℤ := (q - 1 : ℕ)
    ∃ q0 q1 q2 : ℕ, q0 + q1 + q2 = s ∧
      binLp N0 1 0 1 B3 0 q0 ≤ binRp N0 1 0 N0 b1 0 q0 ∧
      binLp N1 (-1) 1 0 B3 b2 q1 ≤ binRp N1 (-1) 1 (N1 - 1) b1 b2 q1 ∧
      binLp N2 1 0 1 B3 0 q2 ≤ binRp N2 1 0 N2 b1 0 q2 ∧
      ((b3 - 2) + b2 + b1 : ℕ) ≤
        binRp N0 1 0 N0 b1 0 q0 + binRp N1 (-1) 1 (N1 - 1) b1 b2 q1 + binRp N2 1 0 N2 b1 0 q2 := by
  dsimp only
  have hd_ge_3s9 : 3 * s + 9 ≤ d := by clear * - hs4 hb3_gt hc3_gt hd_b hd_c hbc3 hb2 hb1 hc2; omega
  have ht10 : 10 ≤ t := by clear * - hd38 hpq hqt hd_a hs4 hd_ge_3s9; omega
  have hB3_3 : (3 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hs4 hb3_gt; omega
  have hp1_ge : (1 : ℤ) ≤ (p - 1 : ℕ) := by clear * - hp2; omega
  have hq1_ge : (1 : ℤ) ≤ (q - 1 : ℕ) := by clear * - hq3; omega
  have ht7_ge : (7 : ℤ) ≤ (t - 3 : ℕ) := by clear * - ht10; omega
  have hb1_z : (2 : ℤ) ≤ b1 := by clear * - hb1; omega
  have hsB_z : (s : ℤ) ≤ (b3 - 2 : ℕ) + 1 := by clear * - hb3_gt; omega
  obtain ⟨l0, hl0⟩ : ∃ x, x = binLoP (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 0 := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = binHi (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 s := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = binLoP (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 b2 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = binHi (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 s := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ x, x = binLoP (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0 := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x, x = binHi (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 s := ⟨_, rfl⟩
  have ho0 := outer_binHi_char hp1_ge hB3_3 hb1_z hs4 hsB_z
  have ho2 := outer_binHi_char hq1_ge hB3_3 hb1_z hs4 hsB_z
  have hm1 := mid_binHi_props (o := (b2 : ℤ)) ht7_ge hB3_3 hb1_z hs4 hsB_z
  have hap0 := outer_ap_bounds hp1_ge hB3_3 hb1_z hs4 hsB_z
  have hap2 := outer_ap_bounds hq1_ge hB3_3 hb1_z hs4 hsB_z
  dsimp only at hap0 hap2
  rw [← hl0, ← hh0] at ho0 hap0
  rw [← hl2, ← hh2] at ho2 hap2
  rw [← hl1, ← hh1] at hm1
  obtain ⟨r0, hr0⟩ : ∃ x, x = ((2 * ((p - 1 : ℕ) : ℤ) + 1 - (((p - 1 : ℕ) : ℤ) + 1) % 2) % 3).toNat := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ x, x = ((2 * ((q - 1 : ℕ) : ℤ) + 1 - (((q - 1 : ℕ) : ℤ) + 1) % 2) % 3).toNat := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x, x = l0 + (3 + r0 - l0 % 3) % 3 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ x, x = h0 - (3 + h0 % 3 - r0) % 3 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, x = l2 + (3 + r2 - l2 % 3) % 3 := ⟨_, rfl⟩
  obtain ⟨b2_, hb2_⟩ : ∃ x, x = h2 - (3 + h2 % 3 - r2) % 3 := ⟨_, rfl⟩
  rw [← hr0, ← ha0, ← hb0] at hap0
  rw [← hr2, ← ha2, ← hb2_] at hap2
  have hl0_le1 : l0 ≤ 1 := by rw [hl0]; unfold binLoP; split_ifs <;> omega
  have hl1_le1 : l1 ≤ 1 := by rw [hl1]; unfold binLoP; split_ifs <;> omega
  have hl2_le1 : l2 ≤ 1 := by rw [hl2]; unfold binLoP; split_ifs <;> omega
  have hh1_ge3 : 3 ≤ h1 := by
    have hraw_ge3 : 3 ≤ binHiRaw (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) s := by
      unfold binHiRaw; clear * - ht10 hB3_3 hs4; omega
    obtain ⟨hr, hhr⟩ : ∃ x : ℤ, x = binHiRaw (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) s := ⟨_, rfl⟩
    rw [hh1, binHi]; rw [← hhr] at hraw_ge3 ⊢
    by_cases h4 : 4 ≤ hr
    · split_ifs <;> (clear * - h4; omega)
    · have hr3 : hr = 3 := by clear * - hraw_ge3 h4; omega
      rw [if_pos]
      · clear * - hr3; omega
      · refine ⟨by clear * - hr3; omega, ?_⟩
        rw [hr3]; simp only [binL, binR]
        repeat apply le_min
        all_goals (repeat apply max_le)
        all_goals (clear * - ht10 hB3_3 hb1; omega)
  have hb0_lb : h0 - 2 ≤ b0 := by clear * - hb0 hap0; omega
  have hb2_lb : h2 - 2 ≤ b2_ := by clear * - hb2_ hap2; omega
  have hb02h1_ge_s : s ≤ b0 + b2_ + h1 := by
    by_cases hlt0 : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
    · by_cases hlt2 : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
      · by_cases h0s : h0 < s
        · by_cases h2s : h2 < s
          · have h1' := (hap0.2.2.2.2.2.2.2.2 hlt0 h0s).2
            have h2' := (hap2.2.2.2.2.2.2.2.2 hlt2 h2s).2
            have hh1_ge := hm1.2.1
            clear * - h1' h2' hh1_ge hd_a hd_b hd_c hbc3 hd_ge_3s9 hb2 hb1 hc2 hp2 hq3 ht10 hb3_gt hs4; omega
          · clear * - hb2_lb hh1_ge3 h2s; omega
        · clear * - hb0_lb hh1_ge3 h0s; omega
      · have := ho2.2.1 (by clear * - hlt2; omega); clear * - this hb2_lb hh1_ge3; omega
    · have := ho0.2.1 (by clear * - hlt0; omega); clear * - this hb0_lb hh1_ge3; omega
  have ha0a2l1 : a0 + a2 + l1 ≤ s := by
    by_cases hb4 : 4 ≤ b1
    · have hl1_0 : l1 = 0 := by
        rw [hl1]; apply binLoP_eq_zero_of_lt; simp only [binL, binR]
        repeat apply lt_min
        all_goals (repeat apply max_lt)
        all_goals (clear * - ht10 hB3_3 hb4; omega)
      have h0_le2 := hap0.2.2.2.1.2 (by clear * - hb4; omega)
      have h2_le2 := hap2.2.2.2.1.2 (by clear * - hb4; omega)
      clear * - hl1_0 h0_le2 h2_le2 hs4; omega
    · have hs7 : 7 ≤ s := by clear * - hd38 hb4 hb2 hd_b hbc3 hc3_gt; omega
      clear * - hap0 hap2 hl1_le1 hs7; omega
  obtain ⟨qlo, hqlo⟩ : ∃ x, x = max l1 (s - b0 - b2_) := ⟨_, rfl⟩
  obtain ⟨qhi, hqhi⟩ : ∃ x, x = min h1 (s - a0 - a2) := ⟨_, rfl⟩
  have hqlo_le_qhi : qlo ≤ qhi := by clear * - hqlo hqhi hm1 hap0 hap2 ha0a2l1 hb02h1_ge_s; omega
  obtain ⟨q_top, hq_top⟩ : ∃ x, x = qhi - (3 + qhi % 3 - (s - a0 - a2) % 3) % 3 := ⟨_, rfl⟩
  have hqtop_b : qlo ≤ q_top ∧ q_top ≤ qhi ∧ (q_top + a0 + a2) % 3 = s % 3 := by
    clear * - hqlo hqhi hq_top hqlo_le_qhi hl1_le1 hh1_ge3 hap0 hap2 ha0a2l1; omega
  have hr0_z : (a0 : ℤ) % 3 = (2 * ((p - 1 : ℕ) : ℤ) + 1 - (((p - 1 : ℕ) : ℤ) + 1) % 2) % 3 := by
    clear * - hap0 hr0; omega
  have hr2_z : (a2 : ℤ) % 3 = (2 * ((q - 1 : ℕ) : ℤ) + 1 - (((q - 1 : ℕ) : ℤ) + 1) % 2) % 3 := by
    clear * - hap2 hr2; omega
  by_cases htop_ok : binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 q_top ≤
      binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 q_top
  · exact mode1_fr_finish hd38 hp2 hpq hqt hq3 ht10 hs4 hb3_gt hb2 hb1 hc3_gt hc2 hd_a hd_b hd_c hbc3
      (hl0 ▸ hap0.1) (hh0 ▸ hap0.2.2.1) (hl2 ▸ hap2.1) (hh2 ▸ hap2.2.2.1) hap0.2.1 hap2.2.1
      hr0_z (by clear * - hap0; omega) hr2_z (by clear * - hap2; omega)
      (by clear * - hqlo hqtop_b; omega) (by clear * - hqhi hqtop_b ha0a2l1; omega) hqtop_b.2.2 htop_ok
  · exact mode1_fr_drop3 hd38 hp2 hpq hqt hq3 ht10 hs4 hb3_gt hb2 hb1 hc3_gt hc2 hd_a hd_b hd_c hbc3
      hd_ge_3s9 hB3_3 hl0 hh0 hl1 hh1 hl2 hh2 hr0 hr2 ha0 ha2 hl0_le1 hl1_le1 hl2_le1 hb0_lb hb2_lb
      ho0.2.1 ho2.2.1 hm1.2.2 hap0 hap2 hqlo hqhi hq_top ha0a2l1 hqtop_b hr0_z hr2_z htop_ok

-- =====================================================================
-- Mode 1 FL Witness (`mode1_fl_b2_01`): Main + Strip 1 + Strip 2
-- =====================================================================

private def v0CF (N A E B3 : ℤ) : ℕ :=
  (min ((N + 3 * A + 2 * E) / 5) ((B3 + A + E) / 2)).toNat

/-- Single-bin `v1` left/right upper bounds (`u <= v1 -> L1p`, `u >= v1 -> max(L2p, L3p)`). -/
private lemma v1_binLp_bounds {N A E mn mx B3 B1 o : ℤ} {s u : ℕ}
    (hB3 : 3 ≤ B3) (hB1 : 2 ≤ B1) (hs4 : 4 ≤ s) (hsB : (s : ℤ) ≤ B3 + 1)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N ∧ 1 ≤ N ∧ o = 0) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ 7 ≤ N ∧ (o = 0 ∨ o = 1)))
    (hlo : binLoP N A E mn mx B3 B1 o ≤ u) (hhi : u ≤ binHi N A E mn mx B3 B1 s) :
    let lo := binLoP N A E mn mx B3 B1 o
    let hi := binHi N A E mn mx B3 B1 s
    let v0 := max lo (min hi (v0CF N A E B3))
    let v1 := if v0 < hi ∧ binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 then v0 + 1 else v0
    (u ≤ v1 → 2 * binLp N A E mn B3 o u ≤ N + A - u + 3) ∧
    (u ≤ v1 → 2 * binLp N A E mn B3 o u - (N + A - u) = ((N + A - u) % 2 + 2 * (if ((N + A - u + 1) / 2) % 2 = (N + u + E + o) % 2 then 0 else 1)) ∨ u = v1) ∧
    (v1 < s → v1 ≤ u → binLp N A E mn B3 o u ≤ max ((N + u - E + (if o = 0 then 4 else 5)) / 3) ((N + u - E - B3 + 3) / 2)) := by
  dsimp only
  obtain ⟨lo, hlo_d⟩ : ∃ x, x = binLoP N A E mn mx B3 B1 o := ⟨_, rfl⟩
  obtain ⟨hi, hhi_d⟩ : ∃ x, x = binHi N A E mn mx B3 B1 s := ⟨_, rfl⟩
  obtain ⟨v0, hv0_d⟩ : ∃ x, x = max lo (min hi (v0CF N A E B3)) := ⟨_, rfl⟩
  obtain ⟨v1, hv1_d⟩ : ∃ x, x = (if v0 < hi ∧ binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 then v0 + 1 else v0) := ⟨_, rfl⟩
  rw [← hlo_d] at hlo ⊢
  rw [← hhi_d] at hhi ⊢
  rw [← hv0_d, ← hv1_d]
  have hlo_le_hi : lo ≤ hi := by
    rw [hlo_d, hhi_d]
    rcases htype with ⟨rfl, rfl, rfl, rfl, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
    · exact (outer_binHi_char hN hB3 hB1 hs4 hsB).2.2
    · exact (mid_binHi_props hN hB3 hB1 hs4 hsB).1
  have hv0_le_hi : v0 ≤ hi := by rw [hv0_d]; exact max_le hlo_le_hi (min_le_left _ _)
  have hL1_le : ∀ w : ℕ, lo ≤ w → w ≤ v0 →
      binL N A E mn B3 w = (N + A - w + 1) / 2 := by
    intro w hw_lo hw
    have hw_cf : (w : ℤ) ≤ min ((N + 3 * A + 2 * E) / 5) ((B3 + A + E) / 2) ∨ w = lo := by
      by_cases h1 : lo ≤ min hi (v0CF N A E B3)
      · have hle : min hi (v0CF N A E B3) ≤ v0CF N A E B3 := min_le_right _ _
        have : w ≤ v0CF N A E B3 := by rw [hv0_d] at hw; exact le_trans hw (max_le (le_trans h1 hle) hle)
        left; unfold v0CF at this; rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;> omega
      · right; rw [hv0_d] at hw; have hmax : max lo (min hi (v0CF N A E B3)) = lo := max_eq_left (le_of_not_ge h1)
        rw [hmax] at hw; omega
    rcases hw_cf with hcf | hw_eq
    · rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;>
        (simp only [binL]; omega)
    · rw [hw_eq]
      have hlo_le1 : lo ≤ 1 := by rw [hlo_d]; unfold binLoP; split_ifs <;> omega
      by_cases hlo0 : lo = 0
      · rw [hlo0]; rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;>
          (simp only [binL]; omega)
      · have hlo1 : lo = 1 := by omega
        have hl_ne : binLoP N A E mn mx B3 B1 o ≠ 0 := by rw [← hlo_d]; omega
        rw [hlo1]
        rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
        · subst mx
          have hN_ne1 : N ≠ 1 := by
            rintro rfl
            apply hl_ne; rw [binLoP_eq_zero_iff]
            have hL : binL 1 1 0 1 B3 0 = 1 := by simp only [binL]; clear * - hB3; omega
            have hR : binR 1 1 0 1 B1 0 = 1 := by simp only [binR]; clear * - hB1; omega
            rw [hL, hR]; decide
          simp only [binL]; clear * - hN hN_ne1 hB3; omega
        · simp only [binL]; clear * - hN hB3; omega
  have hL23_ge : ∀ w : ℕ, v0 + 1 ≤ w → w ≤ hi →
      binL N A E mn B3 w = max ((N + w - E + 2) / 3) ((N + w - E - B3 + 1) / 2) := by
    intro w hw1 hwh
    have hcf : min ((N + 3 * A + 2 * E) / 5) ((B3 + A + E) / 2) < (w : ℤ) := by
      have : v0CF N A E B3 < w := by rw [hv0_d] at hw1; omega
      unfold v0CF at this; rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;> omega
    rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;>
      (simp only [binL]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro huv1
    by_cases huv0 : u ≤ v0
    · have hEq := hL1_le u hlo huv0
      unfold binLp; dsimp only; rw [hEq]; split_ifs <;> omega
    · have hv1_eq : v1 = v0 + 1 ∧ binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 := by
        rw [hv1_d] at huv1 ⊢
        split_ifs at huv1 ⊢ with h
        · exact ⟨rfl, h.2⟩
        · omega
      have hu_eq : u = v0 + 1 := by omega
      rw [hu_eq]
      have hp0 := (binLp_props N A E mn B3 o v0).2.2
      have hp1 := (binLp_props N A E mn B3 o (v0 + 1 : ℕ)).2.2
      have h0_ub : 2 * binLp N A E mn B3 o v0 ≤ N + A - v0 + 3 := by
        have hEq := hL1_le v0 (by rw [hv0_d]; exact le_max_left _ _) le_rfl
        unfold binLp; dsimp only; rw [hEq]; split_ifs <;> omega
      clear * - hv1_eq hp0 hp1 h0_ub; omega
  · intro huv1
    by_cases huv0 : u ≤ v0
    · left; have hEq := hL1_le u hlo huv0; unfold binLp; dsimp only; rw [hEq]; split_ifs <;> omega
    · right; rw [hv1_d] at huv1 ⊢; split_ifs at huv1 ⊢ <;> omega
  · intro hv1_lt hv1u
    by_cases hgt : v0 + 1 ≤ u
    · have hEq := hL23_ge u hgt hhi
      by_cases hcmp : (N + u - E + 2) / 3 ≤ (N + u - E - B3 + 1) / 2
      · have hL_eq : binL N A E mn B3 u = (N + u - E - B3 + 1) / 2 := by rw [hEq]; exact max_eq_right hcmp
        have hp := (binLp_props N A E mn B3 o u).2.1
        rw [hL_eq] at hp; clear * - hp; omega
      · have hL_eq : binL N A E mn B3 u = (N + u - E + 2) / 3 := by rw [hEq]; exact max_eq_left (le_of_not_ge hcmp)
        have hLp_ub : binLp N A E mn B3 o u ≤ (N + u - E + (if o = 0 then 4 else 5)) / 3 := by
          unfold binLp; dsimp only; rw [hL_eq]
          rcases htype with ⟨rfl, rfl, rfl, _, _, rfl⟩ | ⟨rfl, rfl, rfl, _, _, ho⟩
          · clear * -; split_ifs <;> omega
          · rcases ho with rfl | rfl <;> (clear * -; split_ifs <;> omega)
        exact le_trans hLp_ub (le_max_left _ _)
    · have hu_eq : u = v0 := by rw [hv1_d] at hv1u; split_ifs at hv1u <;> omega
      rw [hu_eq]
      by_cases hlt : v0 < hi
      · have hnot : binLp N A E mn B3 o v0 < binLp N A E mn B3 o (v0 + 1 : ℕ) := by
          rw [hv1_d] at hv1u
          split_ifs at hv1u with h
          · omega
          · push Not at h; exact h hlt
        have hEq := hL23_ge (v0 + 1) le_rfl (by omega)
        have hp1 := binLp_props N A E mn B3 o (v0 + 1 : ℕ)
        rw [hEq] at hp1
        rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
        · omega
        · rcases ho with rfl | rfl <;> omega
      · have hv0_hi : v0 = hi := by omega
        rw [hv0_hi]
        rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
        · subst mx
          have hhi_lt_s : hi < s := by
            rw [hv1_d] at hv1_lt; split_ifs at hv1_lt <;> omega
          have hlo1 : lo ≤ 1 := by rw [hlo_d]; unfold binLoP; split_ifs <;> omega
          have hcf : (hi : ℤ) ≤ min ((N + 3) / 5) ((B3 + 1) / 2) ∨ hi = lo := by
            rw [hv0_d] at hv0_hi
            by_cases h1 : lo ≤ min hi (v0CF N 1 0 B3)
            · left; have : hi ≤ v0CF N 1 0 B3 := by omega
              unfold v0CF at this; omega
            · right; omega
          have hhi_c := outer_binHi_char hN hB3 hB1 hs4 hsB
          rw [← hhi_d] at hhi_c
          have hN_lt : N < 2 * B3 := by
            by_contra hge; push Not at hge
            have hh := hhi_c.2.1 hge
            have hhi_s1 : hi = s - 1 := by clear * - hh hhi_lt_s; omega
            have h2s_le : 2 * (s : ℤ) ≤ B3 + 3 := by clear * - hcf hhi_s1 hlo1 hs4; omega
            have hraw_s : binHiRaw N 1 0 1 N B3 s = s := by
              unfold binHiRaw; clear * - hge h2s_le hs4; omega
            have hhi_s : hi = s := by
              rw [hhi_d]; dsimp only [binHi]; rw [hraw_s, if_pos]
              · omega
              · refine ⟨by omega, ?_⟩
                simp only [binR]; repeat apply le_min
                all_goals (simp only [binL]; repeat apply max_le)
                all_goals (clear * - hge h2s_le hB1 hs4; omega)
            clear * - hhi_lt_s hhi_s; omega
          have hhi_eq := hhi_c.1 hN_lt
          have hN_small : N ≤ 3 := by clear * - hcf hhi_eq hhi_lt_s hlo1 hs4; omega
          have hL_eq : binL N 1 0 1 B3 hi = (N + 1 - hi + 1) / 2 := by
            simp only [binL]; clear * - hN hN_small hB3 hs4 hhi_eq; omega
          unfold binLp; dsimp only; rw [hL_eq]
          clear * - hN hN_small hs4 hhi_eq; split_ifs <;> omega
        · have hhi_lt_s : hi < s := by
            rw [hv1_d] at hv1_lt; split_ifs at hv1_lt <;> omega
          have hhi_ge := (mid_binHi_props hN hB3 hB1 hs4 hsB (o := o)).2.1
          rw [← hhi_d] at hhi_ge
          have hlo1 : lo ≤ 1 := by rw [hlo_d]; unfold binLoP; split_ifs <;> omega
          have hhi_ge2 : 2 ≤ hi := by clear * - hhi_ge hN hB3 hs4; omega
          have hhi_cf : (hi : ℤ) ≤ min ((N - 1) / 5) (B3 / 2) := by
            have : hi ≤ v0CF N (-1) 1 B3 := by rw [hv0_d] at hv0_hi; clear * - hv0_hi hlo1 hhi_ge2; omega
            unfold v0CF at this; clear * - this hN hB3; omega
          have hhi_s1 : hi + 1 = s := by clear * - hhi_ge hhi_lt_s hhi_cf hN hB3 hs4; omega
          have hraw_s : binHiRaw N (-1) 1 0 (N - 1) B3 s = s := by
            unfold binHiRaw; clear * - hhi_cf hhi_s1 hN hB3 hs4; omega
          have hcases : N ≤ 5 * (hi : ℤ) + 3 ∨ B3 = 2 * (hi : ℤ) := by
            by_contra hnot; push Not at hnot
            have hhi_s : hi = s := by
              rw [hhi_d]; dsimp only [binHi]; rw [hraw_s, if_pos]
              · clear * - hs4; omega
              · refine ⟨by clear * - hs4; omega, ?_⟩
                simp only [binL, binR]; repeat apply le_min
                all_goals (repeat apply max_le)
                all_goals (clear * - hnot hhi_cf hhi_s1 hN hB3 hB1 hs4; omega)
            clear * - hhi_lt_s hhi_s; omega
          have hL_eq : binL N (-1) 1 0 B3 hi = (N - hi) / 2 := by
            have h1 := hL1_le hi (by clear * - hlo1 hhi_ge2; omega) (by rw [hv0_hi])
            clear * - h1; omega
          rcases hcases with hN5 | hB3_2
          · apply le_trans _ (le_max_left _ _)
            unfold binLp; dsimp only; rw [hL_eq]
            rcases ho with rfl | rfl <;>
              (simp only [↓reduceIte, one_ne_zero]; split_ifs with h <;> (clear * - h hN5 hhi_cf hN hs4 hhi_s1; omega))
          · apply le_trans _ (le_max_right _ _)
            have hp := (binLp_props N (-1) 1 0 B3 o hi).2.1
            rw [hL_eq] at hp; clear * - hp hB3_2; omega

/-- Exact `g1` cyclic formula on `[lo, v1]` for Strip 1 (`C3 <= 5`, `4 <= B1`, `6 <= B3`). -/
private lemma strip1_g1_props {N A E mn mx B3 B1 o : ℤ} {s : ℕ}
    (hB3 : 6 ≤ B3) (hB1 : 4 ≤ B1) (hs4 : 4 ≤ s) (hsB : (s : ℤ) ≤ B3 + 1)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N ∧ 1 ≤ N ∧ o = 0) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ 7 ≤ N ∧ (o = 0 ∨ o = 1))) :
    let lo := binLoP N A E mn mx B3 B1 o
    let hi := binHi N A E mn mx B3 B1 s
    let v0 := max lo (min hi (v0CF N A E B3))
    let v1 := if v0 < hi ∧ binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 then v0 + 1 else v0
    ∃ c : ℤ,
      (∀ u : ℕ, lo ≤ u → u ≤ v1 → 2 * binLp N A E mn B3 o u - (N + A - u) ≤ (c - u) % 4) ∧
      (∀ u : ℕ, lo ≤ u → u ≤ v0 → 2 * binLp N A E mn B3 o u - (N + A - u) = (c - u) % 4) ∧
      (v1 < s → (c - v1) % 4 ≤ 2) ∧
      (A = 1 → v1 = lo → (c - lo) % 4 ≤ 1) ∧
      (A = 1 → (c - lo) % 4 = 3 → lo = 0 ∧ 2 ≤ v1) ∧
      c = 2 * (N + E + o) + 3 * (N + A) := by
  dsimp only
  obtain ⟨lo, hlo_d⟩ : ∃ x, x = binLoP N A E mn mx B3 B1 o := ⟨_, rfl⟩
  obtain ⟨hi, hhi_d⟩ : ∃ x, x = binHi N A E mn mx B3 B1 s := ⟨_, rfl⟩
  obtain ⟨v0, hv0_d⟩ : ∃ x, x = max lo (min hi (v0CF N A E B3)) := ⟨_, rfl⟩
  obtain ⟨v1, hv1_d⟩ : ∃ x, x = (if v0 < hi ∧ binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 then v0 + 1 else v0) := ⟨_, rfl⟩
  rw [← hlo_d, ← hhi_d, ← hv0_d, ← hv1_d]
  have hlo_le1 : lo ≤ 1 := by rw [hlo_d]; unfold binLoP; split_ifs <;> omega
  have hlo_char : (A = 1 → lo = if N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 8 then 1 else 0) ∧
      (A = -1 → lo = 0) := by
    refine ⟨fun hA1 => ?_, fun hAm1 => ?_⟩
    · rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨hA, _, _, _, _, _⟩
      · subst mx
        by_cases hN9 : 9 ≤ N
        · rw [if_neg (by clear * - hN9; omega), hlo_d]
          exact binLoP_eq_zero_of_lt (by
            simp only [binL, binR]; repeat apply lt_min
            all_goals (repeat apply max_lt)
            all_goals (clear * - hN9 hB3 hB1; omega))
        · have hL : binL N 1 0 1 B3 0 = (N + 2) / 2 := by simp only [binL]; clear * - hN hN9 hB3; omega
          have hR : binR N 1 0 N B1 0 = (2 * N + 1) / 3 := by simp only [binR]; clear * - hN hN9 hB1; omega
          have hiff := binLoP_eq_zero_iff N 1 0 1 N B3 B1 0
          rw [← hlo_d, hL, hR] at hiff
          split_ifs with hsp
          · by_contra hne; have h0 : lo = 0 := by clear * - hlo_le1 hne; omega
            have h0' := hiff.mp h0
            rcases hsp with rfl | rfl | rfl | rfl <;> (clear * - h0'; omega)
          · apply hiff.mpr
            rcases (by clear * - hN hN9 hsp; omega : N = 1 ∨ N = 5 ∨ N = 6 ∨ N = 7) with rfl | rfl | rfl | rfl <;>
              exact ⟨by decide, fun h => by omega⟩
      · omega
    · rcases htype with ⟨hA, _, _, _, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
      · omega
      · rw [hlo_d]
        exact binLoP_eq_zero_of_lt (by
          simp only [binL, binR]; repeat apply lt_min
          all_goals (repeat apply max_lt)
          all_goals (clear * - hN hB3 hB1; omega))
  have hlo_le_hi : lo ≤ hi := by
    rw [hlo_d, hhi_d]
    rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
    · subst mx; exact (outer_binHi_char (B1 := B1) hN (by omega) (by omega) hs4 hsB).2.2
    · exact (mid_binHi_props (B1 := B1) hN (by omega) (by omega) hs4 hsB).1
  have hv0_le_cf : (v0 : ℤ) ≤ min ((N + 3 * A + 2 * E) / 5) ((B3 + A + E) / 2) := by
    have hlo_cf : lo ≤ v0CF N A E B3 := by
      rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
      · subst mx; have hlc := hlo_char.1 rfl; unfold v0CF; split_ifs at hlc <;> omega
      · have hlc := hlo_char.2 rfl; omega
    have hle : v0 ≤ v0CF N A E B3 := by rw [hv0_d]; exact max_le hlo_cf (min_le_right _ _)
    unfold v0CF at hle
    rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;> omega
  have hL_eq_v0 : ∀ u : ℕ, lo ≤ u → u ≤ v0 → binL N A E mn B3 u = (N + A - u + 1) / 2 := by
    intro u _ huv0
    have hucf : (u : ℤ) ≤ min ((N + 3 * A + 2 * E) / 5) ((B3 + A + E) / 2) := by omega
    rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;>
      (simp only [binL]; omega)
  refine ⟨2 * (N + E + o) + 3 * (N + A), ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro u hlo' huv1
    by_cases huv0 : u ≤ v0
    · have hL := hL_eq_v0 u hlo' huv0; unfold binLp; dsimp only; rw [hL]; split_ifs <;> omega
    · have hv1_eq : v1 = v0 + 1 ∧ binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 := by
        rw [hv1_d] at huv1 ⊢
        split_ifs at huv1 ⊢ with h
        · exact ⟨rfl, h.2⟩
        · omega
      have hu_eq : u = v0 + 1 := by omega
      rw [hu_eq]
      have hL0 := hL_eq_v0 v0 (by rw [hv0_d]; exact le_max_left _ _) le_rfl
      have hp0 := (binLp_props N A E mn B3 o v0).2.2
      have hp1 := (binLp_props N A E mn B3 o (v0 + 1 : ℕ)).2.2
      have h0_eq : 2 * binLp N A E mn B3 o v0 - (N + A - v0) = (2 * (N + E + o) + 3 * (N + A) - v0) % 4 := by
        unfold binLp; dsimp only; rw [hL0]; split_ifs <;> omega
      clear * - hv1_eq hp0 hp1 h0_eq; omega
  · intro u hlo' huv0
    have hL := hL_eq_v0 u hlo' huv0; unfold binLp; dsimp only; rw [hL]; split_ifs <;> omega
  · intro hv1_lt_s
    have hv0_lt_s : v0 < s := by rw [hv1_d] at hv1_lt_s; split_ifs at hv1_lt_s <;> omega
    by_cases h3 : (2 * (N + E + o) + 3 * (N + A) - v0) % 4 = 3
    · have hv0_lt_hi : v0 < hi := by
        rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩
        · subst mx
          have hlc := hlo_char.1 rfl
          have hhi_c := outer_binHi_char (B1 := B1) hN (by omega) (by omega) hs4 hsB
          rw [← hhi_d] at hhi_c
          by_cases hlt : N < 2 * B3
          · have hh := hhi_c.1 hlt
            by_cases hN6 : 6 ≤ N
            · clear * - hh hv0_lt_s hv0_le_cf hN6; omega
            · have hN15 : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
              rcases hN15 with rfl | rfl | rfl | rfl | rfl
              · have hhi0 : hi = 0 := by omega
                have hv0_0 : v0 = 0 := by rw [hv0_d, hhi0]; split_ifs at hlc <;> omega
                rw [hv0_0] at h3; omega
              · have hhi1 : hi = 1 := by omega
                have hlo1 : lo = 1 := by simp at hlc; exact hlc
                have hv0_1 : v0 = 1 := by rw [hv0_d, hhi1, hlo1]; unfold v0CF; omega
                rw [hv0_1] at h3; omega
              · have hhi1 : hi = 1 := by omega
                have hlo1 : lo = 1 := by simp at hlc; exact hlc
                have hv0_1 : v0 = 1 := by rw [hv0_d, hhi1, hlo1]; unfold v0CF; omega
                rw [hv0_1] at h3; omega
              · have hhi2 : hi = 2 := by omega
                have hlo1 : lo = 1 := by simp at hlc; exact hlc
                have hv0_1 : v0 = 1 := by rw [hv0_d, hhi2, hlo1]; unfold v0CF; clear * - hB3; omega
                omega
              · have hhi2 : hi = 2 := by omega
                have hlo0 : lo = 0 := by simp at hlc; exact hlc
                have hv0_1 : v0 = 1 := by rw [hv0_d, hhi2, hlo0]; unfold v0CF; clear * - hB3; omega
                omega
          · have hh := hhi_c.2.1 (by omega)
            by_cases hv0_sm : v0 + 1 < s
            · clear * - hh hv0_sm; omega
            · have hv0_s1 : v0 = s - 1 := by omega
              have hraw_s : binHiRaw N 1 0 1 N B3 s = s := by
                unfold binHiRaw; clear * - hlt hv0_le_cf hv0_s1 hB3 hs4; omega
              have hhi_s : hi = s := by
                rw [hhi_d]; dsimp only [binHi]; rw [hraw_s, if_pos]
                · omega
                · refine ⟨by omega, ?_⟩
                  simp only [binR]; repeat apply le_min
                  all_goals (simp only [binL]; repeat apply max_le)
                  all_goals (clear * - hlt hv0_le_cf hv0_s1 hB3 hB1 hs4; omega)
              omega
        · have hh := (mid_binHi_props (B1 := B1) hN (by omega) (by omega) hs4 hsB (o := o)).2.1
          rw [← hhi_d] at hh
          by_cases hv0_sm : v0 + 1 < s
          · clear * - hh hv0_sm hv0_le_cf hN hB3 hs4; omega
          · have hv0_s1 : v0 = s - 1 := by omega
            have hraw_s : binHiRaw N (-1) 1 0 (N - 1) B3 s = s := by
              unfold binHiRaw; clear * - hv0_le_cf hv0_s1 hN hB3 hs4; omega
            have hhi_s : hi = s := by
              rw [hhi_d]; dsimp only [binHi]; rw [hraw_s, if_pos]
              · omega
              · refine ⟨by omega, ?_⟩
                simp only [binR]; repeat apply le_min
                all_goals (simp only [binL]; repeat apply max_le)
                all_goals (clear * - hv0_le_cf hv0_s1 hN hB3 hB1 hs4; omega)
            omega
      have hstep : binLp N A E mn B3 o (v0 + 1 : ℕ) ≤ binLp N A E mn B3 o v0 := by
        have hL0 := hL_eq_v0 v0 (by rw [hv0_d]; exact le_max_left _ _) le_rfl
        have hLp0 : 2 * binLp N A E mn B3 o v0 - (N + A - v0) = 3 := by
          unfold binLp; dsimp only; rw [hL0]; split_ifs with hpar <;> (clear * - h3 hpar; omega)
        have hL1_le : binL N A E mn B3 (v0 + 1 : ℕ) ≤ (N + A - v0 + 1) / 2 := by
          simp only [binL]; repeat apply max_le
          all_goals (rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN, ho⟩ <;>
            (clear * - h3 hv0_le_cf hN hB3 hLp0; omega))
        have hp1 := binLp_props N A E mn B3 o (v0 + 1 : ℕ)
        clear * - hLp0 hL1_le hp1; omega
      have hv1_eq : v1 = v0 + 1 := by rw [hv1_d, if_pos ⟨hv0_lt_hi, hstep⟩]
      rw [hv1_eq]; clear * - h3; omega
    · rw [hv1_d]
      split_ifs with h
      · have hL0 := hL_eq_v0 v0 (by rw [hv0_d]; exact le_max_left _ _) le_rfl
        have h0_eq : 2 * binLp N A E mn B3 o v0 - (N + A - v0) = (2 * (N + E + o) + 3 * (N + A) - v0) % 4 := by
          unfold binLp; dsimp only; rw [hL0]; split_ifs <;> omega
        have hp0 := (binLp_props N A E mn B3 o v0).2.2
        have hp1 := binLp_props N A E mn B3 o (v0 + 1 : ℕ)
        have hL1_lb : (N + A - ((v0 + 1 : ℕ) : ℤ) + 1) / 2 ≤ binL N A E mn B3 (v0 + 1 : ℕ) := by
          simp only [binL]; omega
        have hstep := h.2
        clear * - h3 h0_eq hp0 hp1 hL1_lb hstep; omega
      · clear * - h3; omega
  · intro hA1 hv1_lo
    rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨hA, _, _, _, _, _⟩
    · subst mx
      have hlc := hlo_char.1 rfl
      have hhi_c := outer_binHi_char (B1 := B1) hN (by omega) (by omega) hs4 hsB
      rw [← hhi_d] at hhi_c
      have hv0_ge_lo : lo ≤ v0 := by rw [hv0_d]; exact le_max_left _ _
      have hv0_eq_lo : v0 = lo := by
        rw [hv1_d] at hv1_lo; split_ifs at hv1_lo <;> (clear * - hv1_lo hv0_ge_lo; omega)
      have hN4 : N ≤ 4 := by
        by_cases hlt : N < 2 * B3
        · have hh := hhi_c.1 hlt
          rw [hv0_d] at hv0_eq_lo; unfold v0CF at hv0_eq_lo
          clear * - hh hlc hv0_eq_lo hlo_le1 hN hB3 hs4; split_ifs at hlc <;> omega
        · exfalso
          have hh := hhi_c.2.1 (by omega)
          rw [hv0_d] at hv0_eq_lo; unfold v0CF at hv0_eq_lo
          clear * - hh hlc hv0_eq_lo hlo_le1 hlt hB3 hs4; omega
      rcases (by clear * - hN hN4; omega : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4) with rfl | rfl | rfl | rfl
      · have hlo0 : lo = 0 := by simp at hlc; exact hlc
        rw [hlo0]; omega
      · have hlo1 : lo = 1 := by simp at hlc; exact hlc
        rw [hlo1]; omega
      · have hlo1 : lo = 1 := by simp at hlc; exact hlc
        rw [hlo1]; omega
      · exfalso
        have hlo1 : lo = 1 := by simp at hlc; exact hlc
        have hhi2 : hi = 2 := by have := hhi_c.1 (by clear * - hB3; omega); clear * - this hs4; omega
        have hv0_1 : v0 = 1 := by rw [hv0_eq_lo, hlo1]
        have hstep : binLp 4 1 0 1 B3 0 (1 + 1 : ℕ) ≤ binLp 4 1 0 1 B3 0 (1 : ℕ) := by
          have hL2 : binL 4 1 0 1 B3 (1 + 1 : ℕ) = 2 := by simp only [binL]; clear * - hB3; omega
          have hL1 : binL 4 1 0 1 B3 (1 : ℕ) = 2 := by simp only [binL]; clear * - hB3; omega
          unfold binLp; rw [hL2, hL1]; decide
        rw [hv1_d, hv0_1, hhi2, hlo1, if_pos ⟨by decide, hstep⟩] at hv1_lo
        omega
    · omega
  · intro hA1 h3
    rcases htype with ⟨rfl, rfl, rfl, hmx, hN, rfl⟩ | ⟨hA, _, _, _, _, _⟩
    · subst mx
      have hlc := hlo_char.1 rfl
      have hlo0 : lo = 0 := by split_ifs at hlc <;> omega
      have hN12 : 12 ≤ N := by
        rw [hlo0] at h3 hlc
        have hne : ¬ (N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 8) := fun h => by rw [if_pos h] at hlc; omega
        clear * - hN h3 hne; omega
      have hhi_c := outer_binHi_char (B1 := B1) hN (by omega) (by omega) hs4 hsB
      rw [← hhi_d] at hhi_c
      have hhi_ge2 : 2 ≤ hi := by
        by_cases hlt : N < 2 * B3
        · have hh := hhi_c.1 hlt; clear * - hh hN12 hs4; omega
        · have hh := hhi_c.2.1 (by omega); clear * - hh hs4; omega
      have hv0_ge2 : 2 ≤ v0 := by
        rw [hv0_d]; unfold v0CF; clear * - hhi_ge2 hN12 hB3; omega
      have hv1_2 : 2 ≤ v1 := by
        rw [hv1_d]; split_ifs <;> (clear * - hv0_ge2; omega)
      exact ⟨hlo0, hv1_2⟩
    · omega

/-- Pure abstract Strip 1 selector (`pickMin4` twice) proving `g0 + g1 + g2 <= C3 + 3`. -/
private def pickMin4 (c A B : ℤ) : ℤ :=
  if A + (c - A) % 4 ≤ B then A + (c - A) % 4 else B

private lemma strip1_box_exists {l0 h0 l1 h1 l2 h2 s C3 : ℕ} {c0 c1 c2 : ℤ}
    (hl0 : l0 ≤ h0) (hl1 : l1 ≤ h1) (hl1_0 : l1 = 0) (hl2 : l2 ≤ h2) (hh1 : 1 ≤ h1) (hh2 : 1 ≤ h2)
    (hlo_sum : l0 + l1 + l2 ≤ 2) (hs4 : 4 ≤ s) (hs_hi : s ≤ h0 + h1 + h2)
    (hC3_lo : 3 ≤ C3) (hC3_hi : C3 ≤ 5) (hs_C3 : s ≤ C3 + 1)
    (hC3_3 : C3 = 3 → 2 ≤ h1 ∨ 3 ≤ h0 ∨ 3 ≤ h2)
    (hmod : (c0 + c1 + c2 - s) % 4 = (C3 : ℤ) % 4)
    (hg0_h : h0 < s → (c0 - h0) % 4 ≤ 2) (hg1_h : h1 < s → (c1 - h1) % 4 ≤ 2)
    (hg2_h : h2 < s → (c2 - h2) % 4 ≤ 2)
    (hg0_lo : h0 = l0 → (c0 - l0) % 4 ≤ 1) (hg2_lo : h2 = l2 → (c2 - l2) % 4 ≤ 1)
    (hg0_3 : (c0 - l0) % 4 = 3 → l0 = 0 ∧ 2 ≤ h0)
    (hg2_3 : (c2 - l2) % 4 = 3 → l2 = 0 ∧ 2 ≤ h2) :
    ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
      u0 + u1 + u2 = s ∧
      (c0 - u0) % 4 + (c1 - u1) % 4 + (c2 - u2) % 4 ≤ (C3 : ℤ) + 3 := by
  obtain ⟨A1, hA1⟩ : ∃ x : ℤ, x = max (l1 : ℤ) ((s : ℤ) - h0 - h2) := ⟨_, rfl⟩
  obtain ⟨B1_, hB1_⟩ : ∃ x : ℤ, x = min (h1 : ℤ) ((s : ℤ) - l0 - l2) := ⟨_, rfl⟩
  obtain ⟨u1z, hu1z⟩ : ∃ x : ℤ, x = pickMin4 c1 A1 B1_ := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x : ℤ, x = max (l2 : ℤ) ((s : ℤ) - u1z - h0) := ⟨_, rfl⟩
  obtain ⟨B2_, hB2_⟩ : ∃ x : ℤ, x = min (h2 : ℤ) ((s : ℤ) - u1z - l0) := ⟨_, rfl⟩
  obtain ⟨u2z, hu2z⟩ : ∃ x : ℤ, x = pickMin4 c2 A2 B2_ := ⟨_, rfl⟩
  obtain ⟨u0z, hu0z⟩ : ∃ x : ℤ, x = (s : ℤ) - u1z - u2z := ⟨_, rfl⟩
  have h1b : A1 ≤ u1z ∧ u1z ≤ B1_ := by
    rw [hu1z]; unfold pickMin4; split_ifs with h <;> (clear * - h hA1 hB1_ hl0 hl1 hl2 hs_hi hlo_sum hs4; omega)
  have h2b : A2 ≤ u2z ∧ u2z ≤ B2_ := by
    rw [hu2z]; unfold pickMin4; split_ifs with h <;> (clear * - h h1b hA1 hB1_ hA2 hB2_ hl0 hl1 hl2 hs_hi; omega)
  refine ⟨u0z.toNat, u1z.toNat, u2z.toNat,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega, ?_⟩
  have hc0 : (u0z.toNat : ℤ) = u0z := by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega
  have hc1 : (u1z.toNat : ℤ) = u1z := by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega
  have hc2 : (u2z.toNat : ℤ) = u2z := by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega
  rw [hc0, hc1, hc2]
  have h1p : (c1 - u1z) % 4 = 0 ∨ (u1z = B1_ ∧ (c1 - u1z) % 4 ≤ 3 - (B1_ - A1)) := by
    rw [hu1z]; unfold pickMin4; split_ifs with h
    · left; clear * - h; omega
    · right; exact ⟨rfl, by clear * - h; omega⟩
  have h2p : (c2 - u2z) % 4 = 0 ∨ (u2z = B2_ ∧ (c2 - u2z) % 4 ≤ 3 - (B2_ - A2)) := by
    rw [hu2z]; unfold pickMin4; split_ifs with h
    · left; clear * - h; omega
    · right; exact ⟨rfl, by clear * - h; omega⟩
  clear hu1z hu2z hc0 hc1 hc2
  obtain ⟨g0, hg0⟩ : ∃ g : ℤ, g = (c0 - u0z) % 4 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℤ, g = (c1 - u1z) % 4 := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℤ, g = (c2 - u2z) % 4 := ⟨_, rfl⟩
  rw [← hg0]; rw [← hg1] at h1p ⊢; rw [← hg2] at h2p ⊢
  have hg_rng : 0 ≤ g0 ∧ g0 ≤ 3 ∧ 0 ≤ g1 ∧ g1 ≤ 3 ∧ 0 ≤ g2 ∧ g2 ≤ 3 := by
    clear * - hg0 hg1 hg2; omega
  have hg_mod : (g0 + g1 + g2) % 4 = (C3 : ℤ) % 4 := by
    clear * - hg0 hg1 hg2 hu0z hmod; omega
  have h0_h : u0z = h0 → h0 < s → g0 ≤ 2 := fun hu hl => by rw [hg0, hu]; exact hg0_h hl
  have h1_h : u1z = h1 → h1 < s → g1 ≤ 2 := fun hu hl => by rw [hg1, hu]; exact hg1_h hl
  have h2_h : u2z = h2 → h2 < s → g2 ≤ 2 := fun hu hl => by rw [hg2, hu]; exact hg2_h hl
  have h0_lo : u0z = l0 → h0 = l0 → g0 ≤ 1 := fun hu hl => by rw [hg0, hu]; exact hg0_lo hl
  have h2_lo : u2z = l2 → h2 = l2 → g2 ≤ 1 := fun hu hl => by rw [hg2, hu]; exact hg2_lo hl
  have h0_3 : u0z = l0 → g0 = 3 → l0 = 0 ∧ 2 ≤ h0 := fun hu h3 => hg0_3 (by rw [← hu, ← hg0]; exact h3)
  have h2_3 : u2z = l2 → g2 = 3 → l2 = 0 ∧ 2 ≤ h2 := fun hu h3 => hg2_3 (by rw [← hu, ← hg2]; exact h3)
  have h2_m1 : u2z = l2 + 1 → g2 = 2 → l2 = 0 ∧ 2 ≤ h2 := fun hu h2 => hg2_3 (by clear * - hu h2 hg2; omega)
  clear hg0 hg1 hg2 hmod hg0_h hg1_h hg2_h hg0_lo hg2_lo hg0_3 hg2_3
  rcases h1p with hg1_0 | ⟨hu1_B, hg1_le⟩
  · clear * - hg1_0 hg_rng hC3_lo; omega
  · rcases h2p with hg2_0 | ⟨hu2_B, hg2_le⟩
    · clear * - hg2_0 hg_rng hC3_lo; omega
    · by_cases hgt : g0 + g1 + g2 ≤ (C3 : ℤ) + 3
      · exact hgt
      · exfalso
        have hsum : g0 + g1 + g2 = C3 + 4 := by clear * - hg_rng hg_mod hC3_lo hC3_hi hgt; omega
        by_cases hB1_c : (s : ℤ) - l0 - l2 ≤ h1
        · have hu1_eq : u1z = (s : ℤ) - l0 - l2 := by clear * - hu1_B hB1_ hB1_c; omega
          have hu2_eq : u2z = l2 := by clear * - hu2_B hB2_ hu1_eq hl2; omega
          have hu0_eq : u0z = l0 := by clear * - hu0z hu1_eq hu2_eq; omega
          by_cases hA1_c : (s : ℤ) - h0 - h2 ≤ l1
          · have hA1_0 : A1 = 0 := by clear * - hA1 hA1_c hl1_0; omega
            have hvals : g0 = 3 ∧ g1 = 1 ∧ g2 = 3 := by
              clear * - hg1_le hu1_B hu1_eq hA1_0 hlo_sum hl1_0 hs4 hg_rng hsum hC3_lo; omega
            have h0p := h0_3 hu0_eq hvals.1
            have h2p := h2_3 hu2_eq hvals.2.2
            clear * - hg1_le hu1_B hu1_eq hA1_0 h0p h2p hs4 hvals; omega
          · have hgap : (h0 - l0 : ℤ) + (h2 - l2 : ℤ) ≤ 3 - g1 := by clear * - hg1_le hu1_B hu1_eq hA1 hA1_c; omega
            by_cases h0e : h0 = l0
            · have hg0_1 := h0_lo hu0_eq h0e
              by_cases h2e : h2 = l2
              · have hg2_1 := h2_lo hu2_eq h2e; clear * - hg0_1 hg2_1 hg_rng hsum hC3_lo; omega
              · by_cases h2_1 : h2 = l2 + 1
                · by_cases hg2_3 : g2 = 3
                  · have := h2_3 hu2_eq hg2_3; clear * - this h2_1; omega
                  · clear * - hg0_1 hg2_3 hgap h0e h2_1 hg_rng hsum hC3_lo; omega
                · clear * - hg0_1 hgap h0e h2e h2_1 hl2 hg_rng hsum hC3_lo; omega
            · by_cases h2e : h2 = l2
              · have hg2_1 := h2_lo hu2_eq h2e
                by_cases h0_1 : h0 = l0 + 1
                · by_cases hg0_3 : g0 = 3
                  · have := h0_3 hu0_eq hg0_3; clear * - this h0_1; omega
                  · clear * - hg2_1 hg0_3 hgap h2e h0_1 hg_rng hsum hC3_lo; omega
                · clear * - hg2_1 hgap h2e h0e h0_1 hl0 hg_rng hsum hC3_lo; omega
              · by_cases hg0_3 : g0 = 3
                · have := h0_3 hu0_eq hg0_3; clear * - this hgap h2e hl2 hg_rng hsum hC3_lo; omega
                · by_cases hg2_3 : g2 = 3
                  · have := h2_3 hu2_eq hg2_3; clear * - this hgap h0e hl0 hg_rng hsum hC3_lo; omega
                  · clear * - hg0_3 hg2_3 hgap h0e h2e hl0 hl2 hg_rng hsum hC3_lo; omega
        · have hu1_eq : u1z = h1 := by clear * - hu1_B hB1_ hB1_c; omega
          have hg1_2 : g1 ≤ 2 := h1_h hu1_eq (by clear * - hB1_c; omega)
          by_cases hB2_c : (s : ℤ) - u1z - l0 ≤ h2
          · have hu2_eq : u2z = (s : ℤ) - u1z - l0 := by clear * - hu2_B hB2_ hB2_c; omega
            have hu0_eq : u0z = l0 := by clear * - hu0z hu2_eq; omega
            by_cases hA2_c : (s : ℤ) - u1z - h0 ≤ l2
            · have hA2_eq : A2 = l2 := by clear * - hA2 hA2_c; omega
              have hvals : g0 = 3 ∧ g1 = 2 ∧ g2 = 2 ∧ C3 = 3 ∧ s = 4 ∧ u2z = l2 + 1 := by
                clear * - hg2_le hu2_B hu2_eq hA2_eq hB1_c hu1_eq hg1_2 hg_rng hsum hC3_lo hs4 hs_C3; omega
              have h0p := h0_3 hu0_eq hvals.1
              have h2p := h2_m1 hvals.2.2.2.2.2 hvals.2.2.1
              have hA1_0 : A1 = 0 := by clear * - hA1 hl1_0 h0p h2p hvals; omega
              clear * - hg1_le hu1_B hu1_eq hA1_0 h0p h2p hvals hu2_eq; omega
            · have hgap0 : (h0 - l0 : ℤ) ≤ 3 - g2 := by clear * - hg2_le hu2_B hu2_eq hA2 hA2_c; omega
              by_cases h0e : h0 = l0
              · have hg0_1 := h0_lo hu0_eq h0e; clear * - hg0_1 hg1_2 hg_rng hsum hC3_lo; omega
              · by_cases h0_1 : h0 = l0 + 1
                · by_cases hg0_3 : g0 = 3
                  · have := h0_3 hu0_eq hg0_3; clear * - this h0_1; omega
                  · clear * - hg0_3 hg1_2 hgap0 h0_1 hg_rng hsum hC3_lo; omega
                · clear * - hg1_2 hgap0 h0e h0_1 hl0 hg_rng hsum hC3_lo; omega
          · have hu2_eq : u2z = h2 := by clear * - hu2_B hB2_ hB2_c; omega
            have hg2_2 : g2 ≤ 2 := h2_h hu2_eq (by clear * - hB2_c hu1_eq hh1; omega)
            have hvals : g0 = 3 ∧ g1 = 2 ∧ g2 = 2 ∧ C3 = 3 ∧ s = 4 := by
              clear * - hg1_2 hg2_2 hg_rng hsum hC3_lo hs4 hs_C3; omega
            by_cases hA2_c : (s : ℤ) - u1z - h0 ≤ l2
            · have hgap2 : (h2 - l2 : ℤ) ≤ 1 := by clear * - hg2_le hu2_B hu2_eq hA2 hA2_c hvals; omega
              by_cases h2e : h2 = l2
              · have := h2_lo (by clear * - hu2_eq h2e; omega) h2e; clear * - this hvals; omega
              · have h2_eq : u2z = l2 + 1 := by clear * - hu2_eq hgap2 h2e hl2; omega
                have := h2_m1 h2_eq hvals.2.2.1; clear * - this hu2_eq h2_eq; omega
            · have hsum5 : (h0 : ℤ) + h1 + h2 ≤ 5 := by clear * - hg2_le hu2_B hu2_eq hu1_eq hA2 hA2_c hvals; omega
              have hu0_ne_h0 : u0z ≠ h0 := fun heq => by
                have := h0_h heq (by clear * - heq hu0z hu1_eq hu2_eq hh1 hh2; omega)
                clear * - this hvals; omega
              have h0_ge2 : 2 ≤ h0 := by
                by_cases hge : 2 ≤ h0
                · exact hge
                · exfalso
                  have hu0_lo : (l0 : ℤ) ≤ u0z := by clear * - hu0z h2b hB2_; omega
                  have h0_1 : h0 = 1 ∧ l0 = 0 ∧ u0z = 0 := by
                    clear * - hge hu0_lo hu0z hu1_eq hu2_eq hsum5 hu0_ne_h0 hvals hl0 hs_hi; omega
                  have := h0_3 (by clear * - h0_1; omega) hvals.1
                  clear * - this h0_1; omega
              have h3c := hC3_3 hvals.2.2.2.1
              clear * - hA2_c hu1_eq hsum5 h0_ge2 h3c hh1 hh2 hvals; omega

/-- Pure abstract Strip 2 selector (`pickMin3` twice) proving `g0 + g1 + g2 <= 9`. -/
private def pickMin3 (c A B : ℤ) : ℤ :=
  let k0 := (3 - (A + c) % 3) % 3
  if A + k0 ≤ B then A + k0 else A

private lemma strip2_box_exists {l0 h0 l1 h1 l2 h2 s : ℕ} {c0 c1 c2 : ℤ}
    (hl0 : l0 ≤ h0) (hl1 : l1 < h1) (hl2 : l2 ≤ h2)
    (hlo_lt : l0 + l1 + l2 < s) (hs_lt : s < h0 + h1 + h2)
    (hg0_eq : h0 = l0 → 2 * ((h0 + c0) % 3) ≤ 2)
    (hg2_eq : h2 = l2 → 2 * ((h2 + c2) % 3) ≤ 2)
    (hno444 : h0 + h1 + h2 = s + 1 →
      ¬ (2 * ((h0 + c0) % 3) = 4 ∧ 2 * ((h1 + c1) % 3) = 4 ∧ 2 * ((h2 + c2) % 3) = 4)) :
    ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
      u0 + u1 + u2 = s ∧
      2 * ((u0 + c0) % 3) + 2 * ((u1 + c1) % 3) + 2 * ((u2 + c2) % 3) ≤ 9 := by
  obtain ⟨A1, hA1⟩ : ∃ x : ℤ, x = max (l1 : ℤ) ((s : ℤ) - h0 - h2) := ⟨_, rfl⟩
  obtain ⟨B1_, hB1_⟩ : ∃ x : ℤ, x = min (h1 : ℤ) ((s : ℤ) - l0 - l2) := ⟨_, rfl⟩
  obtain ⟨u1z, hu1z⟩ : ∃ x : ℤ, x = pickMin3 c1 A1 B1_ := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x : ℤ, x = max (l2 : ℤ) ((s : ℤ) - u1z - h0) := ⟨_, rfl⟩
  obtain ⟨B2_, hB2_⟩ : ∃ x : ℤ, x = min (h2 : ℤ) ((s : ℤ) - u1z - l0) := ⟨_, rfl⟩
  obtain ⟨u2z, hu2z⟩ : ∃ x : ℤ, x = pickMin3 c2 A2 B2_ := ⟨_, rfl⟩
  obtain ⟨u0z, hu0z⟩ : ∃ x : ℤ, x = (s : ℤ) - u1z - u2z := ⟨_, rfl⟩
  have h1b : A1 ≤ u1z ∧ u1z ≤ B1_ := by
    rw [hu1z]; unfold pickMin3; dsimp only; split_ifs with h <;> (clear * - h hA1 hB1_ hl0 hl1 hl2 hlo_lt hs_lt; omega)
  have h2b : A2 ≤ u2z ∧ u2z ≤ B2_ := by
    rw [hu2z]; unfold pickMin3; dsimp only; split_ifs with h <;> (clear * - h h1b hA1 hB1_ hA2 hB2_ hl0 hl1 hl2 hlo_lt hs_lt; omega)
  refine ⟨u0z.toNat, u1z.toNat, u2z.toNat,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega,
    by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega, ?_⟩
  have hc0 : (u0z.toNat : ℤ) = u0z := by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega
  have hc1 : (u1z.toNat : ℤ) = u1z := by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega
  have hc2 : (u2z.toNat : ℤ) = u2z := by clear * - h1b h2b hA1 hB1_ hA2 hB2_ hu0z hl0 hl1 hl2; omega
  rw [hc0, hc1, hc2]
  have h1p : (u1z + c1) % 3 = 0 ∨ (B1_ ≤ A1 + 1 ∧ u1z = A1 ∧ (u1z + c1) % 3 = 1) ∨
      (B1_ = A1 ∧ u1z = A1 ∧ (u1z + c1) % 3 = 2) := by
    rw [hu1z]; unfold pickMin3; dsimp only; split_ifs with h <;> (clear * - h h1b hA1 hB1_ hl0 hl1 hl2 hlo_lt hs_lt; omega)
  have h2p : (u2z + c2) % 3 = 0 ∨ (B2_ ≤ A2 + 1 ∧ u2z = A2 ∧ (u2z + c2) % 3 = 1) ∨
      (B2_ = A2 ∧ u2z = A2 ∧ (u2z + c2) % 3 = 2) := by
    rw [hu2z]; unfold pickMin3; dsimp only; split_ifs with h <;> (clear * - h h1b h2b hA1 hB1_ hA2 hB2_ hl0 hl1 hl2 hlo_lt hs_lt; omega)
  clear hu1z hu2z hc0 hc1 hc2
  rcases h1p with h10 | ⟨h1sp, hu1A, h11⟩ | ⟨h1sp, hu1A, h12⟩
  · clear * - h10; omega
  · rcases h2p with h20 | ⟨h2sp, hu2A, h21⟩ | ⟨h2sp, hu2A, h22⟩
    · clear * - h11 h20; omega
    · clear * - h11 h21; omega
    · by_cases heq0 : h0 = l0
      · have hu0_eq : u0z = h0 := by clear * - hu0z h2b hA2 hB2_ heq0; omega
        have := hg0_eq heq0; rw [hu0_eq]; clear * - this h11 h22; omega
      by_cases heq2 : h2 = l2
      · have hu2_eq : u2z = h2 := by clear * - h2b hA2 hB2_ heq2; omega
        have := hg2_eq heq2; rw [hu2_eq] at h22; clear * - this h22; omega
      have hhi1 : h0 + h1 + h2 = s + 1 ∧ u0z = h0 ∧ u2z = h2 ∧ u1z + 1 = h1 := by
        clear * - h1sp hu1A h2sp hu2A hA1 hB1_ hA2 hB2_ hu0z h1b h2b hl0 hl1 hl2 hlo_lt hs_lt heq0 heq2; omega
      have hno := hno444 hhi1.1
      rw [hhi1.2.1]
      rw [hhi1.2.2.1] at h22
      have h1_4 : 2 * (((h1 : ℤ) + c1) % 3) = 4 := by clear * - h11 hhi1; omega
      clear * - hno h1_4 h22 h11; omega
  · have heq02 : h0 = l0 ∧ h2 = l2 := by
      clear * - h1sp hA1 hB1_ hl0 hl1 hl2 hlo_lt hs_lt; omega
    have hu0_eq : u0z = h0 := by clear * - hu0z h2b hA2 hB2_ heq02; omega
    have hu2_eq : u2z = h2 := by clear * - h2b hA2 hB2_ heq02; omega
    have h0_le := hg0_eq heq02.1
    have h2_le := hg2_eq heq02.2
    rw [hu0_eq, hu2_eq]; clear * - h0_le h2_le h12; omega

/-- Strip 1 (`c3 <= 7`, `s <= v10 + v11 + v12`) FL witness helper. -/
private lemma mode1_fl_strip1 {d p q t s b3 b2 b1 c3 c2 l0 h0 l1 h1 l2 h2 v00 v01 v02 v10 v11 v12 : ℕ}
    (hd38 : 38 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (ht10 : 10 ≤ t)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (_hb1 : 2 ≤ b1) (hc3_gt : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hc3_le7 : c3 ≤ 7) (hsv1 : s ≤ v10 + v11 + v12)
    (hl0 : l0 = binLoP (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 0)
    (hh0 : h0 = binHi (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (hl1 : l1 = binLoP (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 b2)
    (hh1 : h1 = binHi (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 s)
    (hl2 : l2 = binLoP (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0)
    (hh2 : h2 = binHi (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (hv00 : v00 = max l0 (min h0 (v0CF (p - 1 : ℕ) 1 0 (b3 - 2 : ℕ))))
    (hv01 : v01 = max l1 (min h1 (v0CF (t - 3 : ℕ) (-1) 1 (b3 - 2 : ℕ))))
    (hv02 : v02 = max l2 (min h2 (v0CF (q - 1 : ℕ) 1 0 (b3 - 2 : ℕ))))
    (hv10 : v10 = if v00 < h0 ∧ binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 (v00 + 1 : ℕ) ≤ binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 v00 then v00 + 1 else v00)
    (hv11 : v11 = if v01 < h1 ∧ binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 (v01 + 1 : ℕ) ≤ binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 v01 then v01 + 1 else v01)
    (hv12 : v12 = if v02 < h2 ∧ binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 (v02 + 1 : ℕ) ≤ binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 v02 then v02 + 1 else v02)
    (ho0_1 : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) → (h0 : ℤ) = min (s : ℤ) (((p - 1 : ℕ) : ℤ) / 2))
    (_ho0_2 : 2 * (b3 - 2 : ℕ) ≤ ((p - 1 : ℕ) : ℤ) → (s : ℤ) - 1 ≤ (h0 : ℤ) ∧ (h0 : ℤ) ≤ s)
    (ho2_1 : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) → (h2 : ℤ) = min (s : ℤ) (((q - 1 : ℕ) : ℤ) / 2))
    (ho2_2 : 2 * (b3 - 2 : ℕ) ≤ ((q - 1 : ℕ) : ℤ) → (s : ℤ) - 1 ≤ (h2 : ℤ) ∧ (h2 : ℤ) ≤ s)
    (hm1_ge : min (s : ℤ) (min ((((t - 3 : ℕ) : ℤ) - 1) / 2) ((((t - 3 : ℕ) : ℤ) + 1 + 3 * (b3 - 2 : ℕ)) / 5)) - 1 ≤ (h1 : ℤ))
    (hv_b : l0 ≤ v10 ∧ v10 ≤ h0 ∧ l1 ≤ v11 ∧ v11 ≤ h1 ∧ l2 ≤ v12 ∧ v12 ≤ h2)
    (hl_le1 : l0 ≤ 1 ∧ l1 ≤ 1 ∧ l2 ≤ 1) :
    ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
      u0 + u1 + u2 = s ∧
      binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
  have hb1_4 : 4 ≤ b1 := by clear * - hd38 hc3_le7 hd_b hd_c hbc3 hb2 hc3_gt hs4; omega
  have hB3_6 : (6 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hd38 hc3_le7 hd_b hd_c hbc3 hb2 hc3_gt hs4; omega
  have hb1_z4 : (4 : ℤ) ≤ b1 := by clear * - hb1_4; omega
  have hsB_z : (s : ℤ) ≤ (b3 - 2 : ℕ) + 1 := by clear * - hb3_gt; omega
  rcases strip1_g1_props (N := ((p - 1 : ℕ) : ℤ)) (o := 0) hB3_6 hb1_z4 hs4 hsB_z
      (Or.inl ⟨rfl, rfl, rfl, rfl, by clear * - hp2; omega, rfl⟩) with
    ⟨c0, hc0_le, _hc0_eq, hc0_v1, hc0_lo, hc0_3, hc0_def⟩
  rcases strip1_g1_props (N := ((t - 3 : ℕ) : ℤ)) (o := (b2 : ℤ)) hB3_6 hb1_z4 hs4 hsB_z
      (Or.inr ⟨rfl, rfl, rfl, rfl, by clear * - ht10; omega, by clear * - hb2; omega⟩) with
    ⟨c1, hc1_le, _hc1_eq, hc1_v1, _, _, hc1_def⟩
  rcases strip1_g1_props (N := ((q - 1 : ℕ) : ℤ)) (o := 0) hB3_6 hb1_z4 hs4 hsB_z
      (Or.inl ⟨rfl, rfl, rfl, rfl, by clear * - hq3; omega, rfl⟩) with
    ⟨c2', hc2_le, _hc2_eq, hc2_v1, hc2_lo, hc2_3, hc2_def⟩
  rw [← hl0, ← hh0, ← hv00, ← hv10] at hc0_le hc0_v1 hc0_lo hc0_3
  rw [← hl1, ← hh1, ← hv01, ← hv11] at hc1_le hc1_v1
  rw [← hl2, ← hh2, ← hv02, ← hv12] at hc2_le hc2_v1 hc2_lo hc2_3
  have hl1_0 : l1 = 0 := by
    rw [hl1]; exact binLoP_eq_zero_of_lt (by
      simp only [binL, binR]; repeat apply lt_min
      all_goals (repeat apply max_lt)
      all_goals (clear * - ht10 hB3_6 hb1_4; omega))
  have hv11_1 : 1 ≤ v11 := by
    rw [hv11, hv01]; unfold v0CF; split_ifs <;> (clear * - hm1_ge ht10 hB3_6 hs4; omega)
  have hv12_1 : 1 ≤ v12 := by
    by_cases hq6 : 6 ≤ q
    · have hh2_1 : 1 ≤ h2 := by
        by_cases hlt : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
        · have := ho2_1 hlt; clear * - this hq6 hs4; omega
        · have := ho2_2 (by clear * - hlt; omega); clear * - this hs4; omega
      rw [hv12, hv02]; unfold v0CF; split_ifs <;> (clear * - hh2_1 hq6 hB3_6; omega)
    · have hl2_1 : l2 = 1 := by
        have hiff := binLoP_eq_zero_iff (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0
        rw [← hl2] at hiff
        by_contra hne
        have hl2_0 : l2 = 0 := by clear * - hl_le1 hne; omega
        have h0 := hiff.mp hl2_0
        rcases (by clear * - hq3 hq6; omega : q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl
        · have hL : binL ((3 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 = 2 := by simp only [binL]; clear * - hB3_6; omega
          have hR : binR ((3 - 1 : ℕ) : ℤ) 1 0 ((3 - 1 : ℕ) : ℤ) b1 0 = 1 := by simp only [binR]; clear * - hb1_4; omega
          rw [hL, hR] at h0; exact absurd h0.1 (by decide)
        · have hL : binL ((4 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 = 2 := by simp only [binL]; clear * - hB3_6; omega
          have hR : binR ((4 - 1 : ℕ) : ℤ) 1 0 ((4 - 1 : ℕ) : ℤ) b1 0 = 2 := by simp only [binR]; clear * - hb1_4; omega
          rw [hL, hR] at h0; exact absurd (h0.2 rfl) (by decide)
        · have hL : binL ((5 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 = 3 := by simp only [binL]; clear * - hB3_6; omega
          have hR : binR ((5 - 1 : ℕ) : ℤ) 1 0 ((5 - 1 : ℕ) : ℤ) b1 0 = 3 := by simp only [binR]; clear * - hb1_4; omega
          rw [hL, hR] at h0; exact absurd (h0.2 rfl) (by decide)
      clear * - hv_b hl2_1; omega
  have hC3_3_cond : c3 - 2 = 3 → 2 ≤ v11 ∨ 3 ≤ v10 ∨ 3 ≤ v12 := by
    intro hc3_5
    have hs_4 : s = 4 := by clear * - hc3_5 hc3_gt hs4; omega
    have hB3_7 : (7 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hb1_4 hc3_5 hbc3 hs_4; omega
    have hd_39 : 39 ≤ d := by clear * - hd38 hc3_5 hd_c; omega
    have ht_12 : 12 ≤ t := by clear * - hd_39 hs_4 hpq hqt hd_a; omega
    have h11_step : binLp ((11 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 (2 + 1 : ℕ) ≤
        binLp ((11 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 (2 : ℕ) := by
      have hL3 : binL ((11 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) (2 + 1 : ℕ) = 5 := by
        simp only [binL]; clear * - hB3_6; omega
      have hL2 : binL ((11 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) (2 : ℕ) = 5 := by
        simp only [binL]; clear * - hB3_6; omega
      unfold binLp; rw [hL3, hL2]; decide
    have h10_step : binLp ((10 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 (2 + 1 : ℕ) ≤
        binLp ((10 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 (2 : ℕ) := by
      have hL3 : binL ((10 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) (2 + 1 : ℕ) = 4 := by
        simp only [binL]; clear * - hB3_6; omega
      have hL2 : binL ((10 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) (2 : ℕ) = 4 := by
        simp only [binL]; clear * - hB3_6; omega
      unfold binLp; rw [hL3, hL2]; decide
    by_cases ht14 : 14 ≤ t
    · left
      have hv0_ge2 : 2 ≤ v01 := by rw [hv01]; unfold v0CF; clear * - hm1_ge ht14 hB3_6 hs_4; omega
      rw [hv11]; split_ifs <;> (clear * - hv0_ge2; omega)
    · by_cases ht12 : t = 12
      · right; left
        have hp11 : p = 11 := by clear * - hd_39 hs_4 hpq hqt ht12 hd_a hd_c hc3_5; omega
        have hl0_0 : l0 = 0 := by
          rw [hl0, hp11]; exact binLoP_eq_zero_of_lt (by
            simp only [binL, binR]; repeat apply lt_min
            all_goals (repeat apply max_lt)
            all_goals (clear * - hB3_6 hb1_4; omega))
        have hh0_4 : h0 = 4 := by
          have hlt : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) := by clear * - hp11 hB3_7; omega
          have := ho0_1 hlt; clear * - this hp11 hs_4; omega
        have hv0_eq : v00 = 2 := by rw [hv00, hh0_4, hl0_0, hp11]; unfold v0CF; clear * - hB3_6; omega
        rw [hv10, hv0_eq, hh0_4, hp11, if_pos ⟨by decide, h11_step⟩]
      · have ht13 : t = 13 := by clear * - ht_12 ht14 ht12; omega
        by_cases hq11 : q = 11 ∨ q = 13
        · right; right
          have hh2_4 : h2 = 4 := by
            have hlt : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) := by clear * - hq11 hB3_7; omega
            have := ho2_1 hlt; clear * - this hq11 hs_4; omega
          rcases hq11 with hq11' | hq13'
          · have hl2_0 : l2 = 0 := by
              rw [hl2, hq11']; exact binLoP_eq_zero_of_lt (by
                simp only [binL, binR]; repeat apply lt_min
                all_goals (repeat apply max_lt)
                all_goals (clear * - hB3_6 hb1_4; omega))
            have hv0_eq : v02 = 2 := by rw [hv02, hh2_4, hl2_0, hq11']; unfold v0CF; clear * - hB3_6; omega
            rw [hv12, hv0_eq, hh2_4, hq11', if_pos ⟨by decide, h11_step⟩]
          · have hl2_0 : l2 = 0 := by
              rw [hl2, hq13']; exact binLoP_eq_zero_of_lt (by
                simp only [binL, binR]; repeat apply lt_min
                all_goals (repeat apply max_lt)
                all_goals (clear * - hB3_6 hb1_4; omega))
            have hv0_eq : v02 = 3 := by rw [hv02, hh2_4, hl2_0, hq13']; unfold v0CF; clear * - hB3_6; omega
            rw [hv12, hv0_eq]; split_ifs <;> (clear * -; omega)
        · rcases (by clear * - hd_39 hs_4 hpq hqt ht13 hd_a hd_c hc3_5 hq11; omega :
              p = 10 ∨ p = 11 ∨ (p = 12 ∧ q = 12)) with hp10 | hp11 | ⟨hp12, hq12⟩
          · right; left
            have hl0_0 : l0 = 0 := by
              rw [hl0, hp10]; exact binLoP_eq_zero_of_lt (by
                simp only [binL, binR]; repeat apply lt_min
                all_goals (repeat apply max_lt)
                all_goals (clear * - hB3_6 hb1_4; omega))
            have hh0_4 : h0 = 4 := by
              have hlt : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) := by clear * - hp10 hB3_7; omega
              have := ho0_1 hlt; clear * - this hp10 hs_4; omega
            have hv0_eq : v00 = 2 := by rw [hv00, hh0_4, hl0_0, hp10]; unfold v0CF; clear * - hB3_6; omega
            rw [hv10, hv0_eq, hh0_4, hp10, if_pos ⟨by decide, h10_step⟩]
          · right; left
            have hl0_0 : l0 = 0 := by
              rw [hl0, hp11]; exact binLoP_eq_zero_of_lt (by
                simp only [binL, binR]; repeat apply lt_min
                all_goals (repeat apply max_lt)
                all_goals (clear * - hB3_6 hb1_4; omega))
            have hh0_4 : h0 = 4 := by
              have hlt : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) := by clear * - hp11 hB3_7; omega
              have := ho0_1 hlt; clear * - this hp11 hs_4; omega
            have hv0_eq : v00 = 2 := by rw [hv00, hh0_4, hl0_0, hp11]; unfold v0CF; clear * - hB3_6; omega
            rw [hv10, hv0_eq, hh0_4, hp11, if_pos ⟨by decide, h11_step⟩]
          · left
            have hb2_1 : b2 = 1 := by clear * - hd_a hd_b hd_c hbc3 hp12 hq12 ht13 hs_4 hc3_5 hb2; omega
            have hh1_3 : 3 ≤ h1 := by clear * - hm1_ge ht13 hB3_6 hs_4; omega
            have hv0_eq : v01 = 1 := by rw [hv01, hl1_0, ht13]; unfold v0CF; clear * - hh1_3 hB3_6; omega
            have h13_step : binLp ((13 - 3 : ℕ) : ℤ) (-1) 1 0 (b3 - 2 : ℕ) (1 : ℕ) (1 + 1 : ℕ) ≤
                binLp ((13 - 3 : ℕ) : ℤ) (-1) 1 0 (b3 - 2 : ℕ) (1 : ℕ) (1 : ℕ) := by
              have hL2 : binL ((13 - 3 : ℕ) : ℤ) (-1) 1 0 (b3 - 2 : ℕ) (1 + 1 : ℕ) = 4 := by
                simp only [binL]; clear * - hB3_6; omega
              have hL1 : binL ((13 - 3 : ℕ) : ℤ) (-1) 1 0 (b3 - 2 : ℕ) (1 : ℕ) = 4 := by
                simp only [binL]; clear * - hB3_6; omega
              unfold binLp; rw [hL2, hL1]; decide
            rw [hv11, hv0_eq, ht13, hb2_1, if_pos ⟨by clear * - hh1_3; omega, h13_step⟩]
  have hmod_c : (c0 + c1 + c2' - s) % 4 = ((c3 - 2 : ℕ) : ℤ) % 4 := by
    clear * - hc0_def hc1_def hc2_def hd_a hd_b hbc3 hp2 hq3 ht10 hc3_gt hs4; omega
  rcases strip1_box_exists hv_b.1 hv_b.2.2.1 hl1_0 hv_b.2.2.2.2.1 hv11_1 hv12_1 (by clear * - hl_le1 hl1_0; omega)
      hs4 hsv1 (by clear * - hs4 hc3_gt; omega) (by clear * - hc3_le7; omega) (by clear * - hc3_gt; omega)
      hC3_3_cond hmod_c hc0_v1 hc1_v1 hc2_v1 (hc0_lo rfl) (hc2_lo rfl) (hc0_3 rfl) (hc2_3 rfl) with
    ⟨u0, u1, u2, h0l, h0h, h1l, h1h, h2l, h2h, hsum, hg_sum⟩
  have hFL : binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
    have hb0 := hc0_le u0 h0l h0h; have hb1' := hc1_le u1 h1l h1h; have hb2' := hc2_le u2 h2l h2h
    have hpar0 := (binLp_props (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0).2.2
    have hpar1 := (binLp_props (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1).2.2
    have hpar2 := (binLp_props (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2).2.2
    have hsum_par : (binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2) % 2 = (((b3 - 2) + b2 + b1 : ℕ) : ℤ) % 2 :=
      add3_mod2_eq hpar0 hpar1 hpar2 (by clear * - hsum hd_a hd_b hb3_gt hs4 hp2 hq3 ht10; omega)
    apply le_of_mul2_add3_par _ hsum_par
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by clear * - hp2; omega
    have hq1_c : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by clear * - hq3; omega
    have ht3 : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by clear * - ht10; omega
    have hsum_z : (u0 : ℤ) + u1 + u2 = s := by exact_mod_cast hsum
    have htot : (p : ℤ) + q + t - s - 4 + ((c3 - 2 : ℕ) : ℤ) + 3 ≤
        2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + 3 := by
      clear * - hd_a hd_b hbc3 hb3_gt hc3_gt hs4; omega
    linarith
  exact ⟨u0, u1, u2, h0l, le_trans h0h hv_b.2.1, h1l, le_trans h1h hv_b.2.2.2.1,
    h2l, le_trans h2h hv_b.2.2.2.2.2, hsum, hFL⟩

private lemma mul3_le_of_le_div3_par {x W : ℤ}
    (hle : x ≤ (W + 4) / 3) (hpar : x % 2 = W % 2) :
    3 * x ≤ W + 2 * (W % 3) := by omega

private lemma mul6_le_of_le_max_div32 {x W B3 k : ℤ}
    (h : x ≤ max ((W + k) / 3) ((W - B3 + 3) / 2)) :
    6 * x ≤ 2 * (W + k) ∨ 6 * x ≤ 3 * (W - B3 + 3) := by
  rcases le_max_iff.mp h with h1 | h2
  · left; omega
  · right; omega

/-- Strip 2 (`b1 <= 3`, `v10 + v11 + v12 < s`) FL witness helper. -/
private lemma mode1_fl_strip2 {d p q t s b3 b2 b1 c3 l0 h0 l1 h1 l2 h2 v00 v01 v02 v10 v11 v12 : ℕ}
    (hd38 : 38 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (ht10 : 10 ≤ t)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1) (hb1_le3 : b1 ≤ 3) (hc3_ge8 : 8 ≤ c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hB3_3 : (3 : ℤ) ≤ (b3 - 2 : ℕ))
    (hsv1 : v10 + v11 + v12 < s) (hhi_sum_ge : s ≤ h0 + h1 + h2)
    (hl0 : l0 = binLoP (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 0)
    (hh0 : h0 = binHi (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (hl1 : l1 = binLoP (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 b2)
    (hh1 : h1 = binHi (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 s)
    (hl2 : l2 = binLoP (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0)
    (hh2 : h2 = binHi (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 s)
    (hv00 : v00 = max l0 (min h0 (v0CF (p - 1 : ℕ) 1 0 (b3 - 2 : ℕ))))
    (hv01 : v01 = max l1 (min h1 (v0CF (t - 3 : ℕ) (-1) 1 (b3 - 2 : ℕ))))
    (hv02 : v02 = max l2 (min h2 (v0CF (q - 1 : ℕ) 1 0 (b3 - 2 : ℕ))))
    (hv10 : v10 = if v00 < h0 ∧ binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 (v00 + 1 : ℕ) ≤ binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 v00 then v00 + 1 else v00)
    (hv11 : v11 = if v01 < h1 ∧ binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 (v01 + 1 : ℕ) ≤ binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 v01 then v01 + 1 else v01)
    (hv12 : v12 = if v02 < h2 ∧ binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 (v02 + 1 : ℕ) ≤ binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 v02 then v02 + 1 else v02)
    (ho0_1 : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) → (h0 : ℤ) = min (s : ℤ) (((p - 1 : ℕ) : ℤ) / 2))
    (ho2_1 : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) → (h2 : ℤ) = min (s : ℤ) (((q - 1 : ℕ) : ℤ) / 2))
    (hm1_ge : min (s : ℤ) (min ((((t - 3 : ℕ) : ℤ) - 1) / 2) ((((t - 3 : ℕ) : ℤ) + 1 + 3 * (b3 - 2 : ℕ)) / 5)) - 1 ≤ (h1 : ℤ))
    (hv_b : l0 ≤ v10 ∧ v10 ≤ h0 ∧ l1 ≤ v11 ∧ v11 ≤ h1 ∧ l2 ≤ v12 ∧ v12 ≤ h2)
    (hl_le1 : l0 ≤ 1 ∧ l1 ≤ 1 ∧ l2 ≤ 1) :
    ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
      u0 + u1 + u2 = s ∧
      binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
  have hB3_9 : (9 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hd38 hb1_le3 hb2 hd_b; omega
  have hs_ge : (b3 - 2 : ℕ) + 5 ≤ 2 * s := by clear * - hbc3 hc3_ge8 hb1_le3 hB3_9; omega
  have hN0_lt : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) := by clear * - hd38 hb1_le3 hb2 hpq hqt hd_a hd_b hs4; omega
  have hN2_lt : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ) := by clear * - hd38 hb1_le3 hb2 hpq hqt hd_a hd_b hs4; omega
  have hh0_eq := ho0_1 hN0_lt
  have hh2_eq := ho2_1 hN2_lt
  have hv11_lt_h1 : v11 < h1 := by
    have hh1_ge3 : 3 ≤ h1 := by
      by_cases ht12 : 12 ≤ t
      · clear * - hm1_ge ht12 hB3_9 hs_ge; omega
      · have hraw_ge3 : 3 ≤ binHiRaw (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) s := by
          unfold binHiRaw; clear * - ht10 hB3_9 hs_ge; omega
        obtain ⟨hr, hhr⟩ : ∃ x : ℤ, x = binHiRaw (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) s := ⟨_, rfl⟩
        rw [hh1]; dsimp only [binHi]; rw [← hhr] at hraw_ge3 ⊢
        by_cases h4 : 4 ≤ hr
        · split_ifs <;> (clear * - h4; omega)
        · have hr3 : hr = 3 := by clear * - hraw_ge3 h4; omega
          rw [if_pos]
          · clear * - hr3; omega
          · refine ⟨by clear * - hr3; omega, ?_⟩
            rw [hr3]; simp only [binL, binR]
            repeat apply le_min
            all_goals (repeat apply max_le)
            all_goals (clear * - ht10 hB3_9 hb1; omega)
    have hv01_lt : v01 + 1 < h1 := by
      rw [hv01]; unfold v0CF; clear * - hm1_ge hh1_ge3 hl_le1 ht10 hB3_9 hs_ge; omega
    rw [hv11]; split_ifs <;> (clear * - hv01_lt; omega)
  have hg0_hi_le2 : h0 < s → 2 * (((h0 : ℤ) + (p - 1 : ℕ)) % 3) ≤ 2 := by intro hhs; clear * - hh0_eq hhs; omega
  have hg2_hi_le2 : h2 < s → 2 * (((h2 : ℤ) + (q - 1 : ℕ)) % 3) ≤ 2 := by intro hhs; clear * - hh2_eq hhs; omega
  obtain ⟨u0, u1, u2, h0l, h0h, h1l, h1h, h2l, h2h, hsum, hg_sum⟩ :
      ∃ u0 u1 u2 : ℕ, v10 ≤ u0 ∧ u0 ≤ h0 ∧ v11 ≤ u1 ∧ u1 ≤ h1 ∧ v12 ≤ u2 ∧ u2 ≤ h2 ∧
        u0 + u1 + u2 = s ∧
        2 * (((u0 : ℤ) + (p - 1 : ℕ)) % 3) + 2 * (((u1 : ℤ) + (((t - 3 : ℕ) : ℤ) - 1 + b2)) % 3) +
        2 * (((u2 : ℤ) + (q - 1 : ℕ)) % 3) ≤ 9 := by
    by_cases heq_s : h0 + h1 + h2 = s
    · refine ⟨h0, h1, h2, hv_b.2.1, le_rfl, le_of_lt hv11_lt_h1, le_rfl, hv_b.2.2.2.2.2, le_rfl, heq_s, ?_⟩
      have h0le := hg0_hi_le2 (by clear * - heq_s hv11_lt_h1; omega)
      have h2le := hg2_hi_le2 (by clear * - heq_s hv11_lt_h1; omega)
      clear * - h0le h2le; omega
    · exact strip2_box_exists hv_b.2.1 hv11_lt_h1 hv_b.2.2.2.2.2 hsv1 (by clear * - hhi_sum_ge heq_s; omega)
        (fun heq => hg0_hi_le2 (by clear * - heq hsv1; omega))
        (fun heq => hg2_hi_le2 (by clear * - heq hsv1; omega))
        (fun hhi1 _ => by
          by_cases h0s : h0 < s
          · have := hg0_hi_le2 h0s; omega
          · have h1_2 : 2 ≤ h1 := by clear * - hm1_ge ht10 hB3_9 hs4; omega
            clear * - hhi1 h0s h1_2; omega)
  have hb1_z : (2 : ℤ) ≤ b1 := by clear * - hb1; omega
  have hsB_z : (s : ℤ) ≤ (b3 - 2 : ℕ) + 1 := by clear * - hb3_gt; omega
  have hb0 : 3 * binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 ≤
      ((p - 1 : ℕ) : ℤ) + u0 + 2 * (((u0 : ℤ) + (p - 1 : ℕ)) % 3) := by
    have hvb := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inl ⟨rfl, rfl, rfl, rfl, by clear * - hp2; omega, rfl⟩)
      (hl0 ▸ le_trans hv_b.1 h0l) (hh0 ▸ h0h)).2.2 (by rw [← hl0, ← hh0, ← hv00, ← hv10]; clear * - hsv1; omega)
      (by rw [← hl0, ← hh0, ← hv00, ← hv10]; exact h0l)
    have hp := (binLp_props (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0).2.2
    simp only [↓reduceIte] at hvb
    have hle : binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 ≤ (((p - 1 : ℕ) : ℤ) + u0 + 4) / 3 := by
      clear * - hvb hh0_eq h0h hN0_lt hB3_9 hp2; omega
    have hres := mul3_le_of_le_div3_par hle (by clear * - hp; omega)
    clear * - hres; omega
  have hb2' : 3 * binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤
      ((q - 1 : ℕ) : ℤ) + u2 + 2 * (((u2 : ℤ) + (q - 1 : ℕ)) % 3) := by
    have hvb := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inl ⟨rfl, rfl, rfl, rfl, by clear * - hq3; omega, rfl⟩)
      (hl2 ▸ le_trans hv_b.2.2.2.2.1 h2l) (hh2 ▸ h2h)).2.2 (by rw [← hl2, ← hh2, ← hv02, ← hv12]; clear * - hsv1; omega)
      (by rw [← hl2, ← hh2, ← hv02, ← hv12]; exact h2l)
    have hp := (binLp_props (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2).2.2
    simp only [↓reduceIte] at hvb
    have hle : binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ (((q - 1 : ℕ) : ℤ) + u2 + 4) / 3 := by
      clear * - hvb hh2_eq h2h hN2_lt hB3_9 hq3; omega
    have hres := mul3_le_of_le_div3_par hle (by clear * - hp; omega)
    clear * - hres; omega
  have hb1' : 3 * binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 ≤
      ((t - 3 : ℕ) : ℤ) + u1 - 1 + (b2 : ℤ) + 2 * (((u1 : ℤ) + (((t - 3 : ℕ) : ℤ) - 1 + b2)) % 3) := by
    have hvb := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inr ⟨rfl, rfl, rfl, rfl, by clear * - ht10; omega, by clear * - hb2; omega⟩)
      (hl1 ▸ le_trans hv_b.2.2.1 h1l) (hh1 ▸ h1h)).2.2 (by rw [← hl1, ← hh1, ← hv01, ← hv11]; clear * - hsv1; omega)
      (by rw [← hl1, ← hh1, ← hv01, ← hv11]; exact h1l)
    have hp := (binLp_props (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1).2.2
    have hW_le : ((t - 3 : ℕ) : ℤ) + u1 - 1 ≤ 3 * (b3 - 2 : ℕ) + 2 * (b2 : ℤ) := by
      clear * - hsum hd_a hd_b hb1_le3 hb2 hp2 hq3 ht10 hb3_gt; omega
    have hle : binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 ≤
        ((((t - 3 : ℕ) : ℤ) + u1 - 1 + (b2 : ℤ)) + 4) / 3 := by
      rcases (by clear * - hb2; omega : b2 = 0 ∨ b2 = 1) with hb0' | hb1''
      · rw [hb0'] at hvb hW_le ⊢; simp only [Nat.cast_zero, ↓reduceIte] at hvb ⊢; clear * - hvb hW_le; omega
      · rw [hb1''] at hvb hW_le ⊢; simp only [Nat.cast_one, one_ne_zero, ↓reduceIte] at hvb ⊢; clear * - hvb hW_le; omega
    have hres := mul3_le_of_le_div3_par hle (by clear * - hp; omega)
    clear * - hres; omega
  have hpar0 := (binLp_props (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0).2.2
  have hpar1 := (binLp_props (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1).2.2
  have hpar2 := (binLp_props (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2).2.2
  have hsum_par : (binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2) % 2 = (((b3 - 2) + b2 + b1 : ℕ) : ℤ) % 2 :=
    add3_mod2_eq hpar0 hpar1 hpar2 (by clear * - hsum hd_a hd_b hb3_gt hs4 hp2 hq3 ht10; omega)
  exact ⟨u0, u1, u2, le_trans hv_b.1 h0l, h0h, le_trans hv_b.2.2.1 h1l, h1h,
    le_trans hv_b.2.2.2.2.1 h2l, h2h, hsum,
    le_of_mul3_add5_par (by
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by clear * - hp2; omega
      have hq1_c : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by clear * - hq3; omega
      have ht3 : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by clear * - ht10; omega
      have hsum_z : (u0 : ℤ) + u1 + u2 = s := by exact_mod_cast hsum
      have htot : (p : ℤ) + q + t + s - 6 + b2 + 9 ≤ 3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + 5 := by
        clear * - hd_a hd_b hb1 hb2 hb3_gt hs4; omega
      linarith) hsum_par⟩

/-- Complete Mode 1 FL witness (`mode1_fl_b2_01`) for `4 <= s`, `38 <= d`, `b2 <= 1`, `2 <= b1`, `2 <= c2`. -/
private lemma mode1_fl_b2_01 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hd38 : 38 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
    (hc3_gt : s < c3) (hc2 : 2 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    let B3 : ℤ := (b3 - 2 : ℕ)
    let N0 : ℤ := (p - 1 : ℕ); let N1 : ℤ := (t - 3 : ℕ); let N2 : ℤ := (q - 1 : ℕ)
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = s ∧
      binL N0 1 0 1 B3 p0 ≤ binR N0 1 0 N0 b1 p0 ∧
      binL N1 (-1) 1 0 B3 p1 ≤ binR N1 (-1) 1 (N1 - 1) b1 p1 ∧
      binL N2 1 0 1 B3 p2 ≤ binR N2 1 0 N2 b1 p2 ∧
      (p0 = 0 → binLp N0 1 0 1 B3 0 0 ≤ binRp N0 1 0 N0 b1 0 0) ∧
      (p1 = 0 → binLp N1 (-1) 1 0 B3 b2 0 ≤ binRp N1 (-1) 1 (N1 - 1) b1 b2 0) ∧
      (p2 = 0 → binLp N2 1 0 1 B3 0 0 ≤ binRp N2 1 0 N2 b1 0 0) ∧
      binLp N0 1 0 1 B3 0 p0 + binLp N1 (-1) 1 0 B3 b2 p1 + binLp N2 1 0 1 B3 0 p2 ≤
        ((b3 - 2) + b2 + b1 : ℕ) := by
  dsimp only
  have hd_ge_3s9 : 3 * s + 9 ≤ d := by clear * - hs4 hb3_gt hc3_gt hd_b hd_c hbc3 hb2 hb1 hc2; omega
  have ht10 : 10 ≤ t := by clear * - hd38 hpq hqt hd_a hs4 hd_ge_3s9; omega
  have hB3_3 : (3 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hs4 hb3_gt; omega
  have hp1_ge : (1 : ℤ) ≤ (p - 1 : ℕ) := by clear * - hp2; omega
  have hq1_ge : (1 : ℤ) ≤ (q - 1 : ℕ) := by clear * - hq3; omega
  have ht7_ge : (7 : ℤ) ≤ (t - 3 : ℕ) := by clear * - ht10; omega
  have hb1_z : (2 : ℤ) ≤ b1 := by clear * - hb1; omega
  have hsB_z : (s : ℤ) ≤ (b3 - 2 : ℕ) + 1 := by clear * - hb3_gt; omega
  have hB3_1 : (1 : ℤ) ≤ (b3 - 2 : ℕ) := by clear * - hB3_3; omega
  have hb1_1 : (1 : ℤ) ≤ b1 := by clear * - hb1; omega
  obtain ⟨l0, hl0⟩ : ∃ x, x = binLoP (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 0 := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = binHi (p - 1 : ℕ) 1 0 1 (p - 1 : ℕ) (b3 - 2 : ℕ) b1 s := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = binLoP (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 b2 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = binHi (t - 3 : ℕ) (-1) 1 0 (((t - 3 : ℕ) : ℤ) - 1) (b3 - 2 : ℕ) b1 s := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ x, x = binLoP (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0 := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x, x = binHi (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 s := ⟨_, rfl⟩
  obtain ⟨v00, hv00⟩ : ∃ x, x = max l0 (min h0 (v0CF (p - 1 : ℕ) 1 0 (b3 - 2 : ℕ))) := ⟨_, rfl⟩
  obtain ⟨v01, hv01⟩ : ∃ x, x = max l1 (min h1 (v0CF (t - 3 : ℕ) (-1) 1 (b3 - 2 : ℕ))) := ⟨_, rfl⟩
  obtain ⟨v02, hv02⟩ : ∃ x, x = max l2 (min h2 (v0CF (q - 1 : ℕ) 1 0 (b3 - 2 : ℕ))) := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ x, x = (if v00 < h0 ∧ binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 (v00 + 1 : ℕ) ≤ binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 v00 then v00 + 1 else v00) := ⟨_, rfl⟩
  obtain ⟨v11, hv11⟩ : ∃ x, x = (if v01 < h1 ∧ binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 (v01 + 1 : ℕ) ≤ binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 v01 then v01 + 1 else v01) := ⟨_, rfl⟩
  obtain ⟨v12, hv12⟩ : ∃ x, x = (if v02 < h2 ∧ binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 (v02 + 1 : ℕ) ≤ binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 v02 then v02 + 1 else v02) := ⟨_, rfl⟩
  have ho0 := outer_binHi_char hp1_ge hB3_3 hb1_z hs4 hsB_z
  have ho2 := outer_binHi_char hq1_ge hB3_3 hb1_z hs4 hsB_z
  have hm1 := mid_binHi_props (o := (b2 : ℤ)) ht7_ge hB3_3 hb1_z hs4 hsB_z
  rw [← hl0, ← hh0] at ho0; rw [← hl2, ← hh2] at ho2; rw [← hl1, ← hh1] at hm1
  have hv_b : l0 ≤ v10 ∧ v10 ≤ h0 ∧ l1 ≤ v11 ∧ v11 ≤ h1 ∧ l2 ≤ v12 ∧ v12 ≤ h2 := by
    have h0' := ho0.2.2; have h1' := hm1.1; have h2' := ho2.2.2
    have hb0' : l0 ≤ v10 ∧ v10 ≤ h0 := by rw [hv10]; split_ifs with h <;> (clear * - h h0' hv00; omega)
    have hb1' : l1 ≤ v11 ∧ v11 ≤ h1 := by rw [hv11]; split_ifs with h <;> (clear * - h h1' hv01; omega)
    have hb2' : l2 ≤ v12 ∧ v12 ≤ h2 := by rw [hv12]; split_ifs with h <;> (clear * - h h2' hv02; omega)
    exact ⟨hb0'.1, hb0'.2, hb1'.1, hb1'.2, hb2'.1, hb2'.2⟩
  have hl_le1 : l0 ≤ 1 ∧ l1 ≤ 1 ∧ l2 ≤ 1 := by
    refine ⟨by rw [hl0]; unfold binLoP; split_ifs <;> omega,
      by rw [hl1]; unfold binLoP; split_ifs <;> omega,
      by rw [hl2]; unfold binLoP; split_ifs <;> omega⟩
  have hlo_sum : l0 + l1 + l2 ≤ s := by clear * - hl_le1 hs4; omega
  have hhi_sum_ge : s ≤ h0 + h1 + h2 := by
    have hd_ge_3s10 : 3 * s + 10 ≤ d := by
      by_contra hlt
      have h9 : d = 3 * s + 9 ∧ b1 = 2 ∧ b2 = 0 ∧ c2 = 2 := by
        clear * - hlt hd_b hd_c hbc3 hb2 hb1 hc2; omega
      clear * - h9 hd_b hd_c; omega
    have hb3_s2 : s + 2 ≤ b3 := by clear * - hd_b hd_c hbc3 hb2 hb1 hc2; omega
    by_cases hlt0 : ((p - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
    · by_cases hlt2 : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
      · have hh0' := ho0.1 hlt0; have hh2' := ho2.1 hlt2; have hh1' := hm1.2.1
        by_cases h0s : h0 < s
        · by_cases h2s : h2 < s
          · have hh0_val : (h0 : ℤ) = ((p - 1 : ℕ) : ℤ) / 2 := by clear * - hh0' h0s; omega
            have hh2_val : (h2 : ℤ) = ((q - 1 : ℕ) : ℤ) / 2 := by clear * - hh2' h2s; omega
            rcases (by clear * - hh1'; omega :
                (s : ℤ) - 1 ≤ h1 ∨
                (((t - 3 : ℕ) : ℤ) - 1) / 2 - 1 ≤ h1 ∨
                (((t - 3 : ℕ) : ℤ) + 1 + 3 * (b3 - 2 : ℕ)) / 5 - 1 ≤ h1) with hbr1 | hbr2 | hbr3
            · clear * - hh2_val hbr1 hq3; omega
            · clear * - hh0_val hh2_val hbr2 hd_a hd_ge_3s10 hp2 hq3 ht10; omega
            · clear * - hh0_val hh2_val hbr3 hd_a hd_ge_3s10 hb3_s2 hp2 hq3 ht10 hs4; omega
          · clear * - hh1' h2s ht10 hs4 hB3_3; omega
        · clear * - hh1' h0s ht10 hs4 hB3_3; omega
      · have h_o2 := ho2.2.1 (by clear * - hlt2; omega); have h_m1 := hm1.2.1
        clear * - h_o2 h_m1 ht10 hs4 hB3_3; omega
    · have h_o0 := ho0.2.1 (by clear * - hlt0; omega); have h_m1 := hm1.2.1
      clear * - h_o0 h_m1 ht10 hs4 hB3_3; omega
  have hwrap : ∀ u0 u1 u2 : ℕ, l0 ≤ u0 → u0 ≤ h0 → l1 ≤ u1 → u1 ≤ h1 → l2 ≤ u2 → u2 ≤ h2 →
      u0 + u1 + u2 = s →
      binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
      binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
      binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) →
      ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = s ∧
        binL (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) p0 ≤ binR (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 p0 ∧
        binL (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) p1 ≤ binR (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 p1 ∧
        binL (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) p2 ≤ binR (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 p2 ∧
        (p0 = 0 → binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 0 ≤ binRp (p - 1 : ℕ) 1 0 (p - 1 : ℕ) b1 0 0) ∧
        (p1 = 0 → binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 0 ≤ binRp (t - 3 : ℕ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) b1 b2 0) ∧
        (p2 = 0 → binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 0 ≤ binRp (q - 1 : ℕ) 1 0 (q - 1 : ℕ) b1 0 0) ∧
        binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 p0 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 p1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 p2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
    intro u0 u1 u2 h0l h0h h1l h1h h2l h2h hsum hFL
    exact ⟨u0, u1, u2, hsum,
      bin_valid_of_lo_hi hB3_1 hb1_1 hp1_ge (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by clear * - hp2; omega)
        (le_trans (binLo_le_binLoP _ _ _ _ _ _ _ _) (hl0 ▸ h0l)) (hh0 ▸ h0h),
      bin_valid_of_lo_hi hB3_1 hb1_1 (by clear * - ht10; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) (by clear * - ht10; omega)
        (le_trans (binLo_le_binLoP _ _ _ _ _ _ _ _) (hl1 ▸ h1l)) (hh1 ▸ h1h),
      bin_valid_of_lo_hi hB3_1 hb1_1 hq1_ge (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by clear * - hq3; omega)
        (le_trans (binLo_le_binLoP _ _ _ _ _ _ _ _) (hl2 ▸ h2l)) (hh2 ▸ h2h),
      binLoP_zero_ok (hl0 ▸ h0l), binLoP_zero_ok (hl1 ▸ h1l), binLoP_zero_ok (hl2 ▸ h2l), hFL⟩
  have hleft_C3ge6 : 8 ≤ c3 → s ≤ v10 + v11 + v12 →
      ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
        u0 + u1 + u2 = s ∧
        binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
    intro hc3_8 hsv1
    have hw := waterfill3_spec (t1 := v10) (t2 := v11) (t3 := v12) hv_b.1 hv_b.2.2.1 hv_b.2.2.2.2.1 hlo_sum hsv1
    obtain ⟨w, hw_d⟩ : ∃ x, x = waterfill3 l0 v10 l1 v11 l2 v12 v10 v11 v12 s := ⟨_, rfl⟩
    rw [← hw_d] at hw
    have hb0 := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inl ⟨rfl, rfl, rfl, rfl, hp1_ge, rfl⟩)
      (hl0 ▸ hw.2.1) (hh0 ▸ le_trans hw.2.2.1 hv_b.2.1)).1 (by rw [← hl0, ← hh0, ← hv00, ← hv10]; exact hw.2.2.1)
    have hb1' := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inr ⟨rfl, rfl, rfl, rfl, ht7_ge, by clear * - hb2; omega⟩)
      (hl1 ▸ hw.2.2.2.1) (hh1 ▸ le_trans hw.2.2.2.2.1 hv_b.2.2.2.1)).1 (by rw [← hl1, ← hh1, ← hv01, ← hv11]; exact hw.2.2.2.2.1)
    have hb2' := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inl ⟨rfl, rfl, rfl, rfl, hq1_ge, rfl⟩)
      (hl2 ▸ hw.2.2.2.2.2.1) (hh2 ▸ le_trans hw.2.2.2.2.2.2.1 hv_b.2.2.2.2.2)).1 (by rw [← hl2, ← hh2, ← hv02, ← hv12]; exact hw.2.2.2.2.2.2.1)
    have hpar0 := (binLp_props (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.1).2.2
    have hpar1 := (binLp_props (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 w.2.1).2.2
    have hpar2 := (binLp_props (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.2.2).2.2
    have hw_sum : w.1 + w.2.1 + w.2.2 = s := hw.1
    have hsum_par : (binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.1 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 w.2.1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.2.2) % 2 = (((b3 - 2) + b2 + b1 : ℕ) : ℤ) % 2 :=
      add3_mod2_eq hpar0 hpar1 hpar2 (by clear * - hw_sum hd_a hd_b hb3_gt hs4 hp2 hq3 ht10; omega)
    exact ⟨w.1, w.2.1, w.2.2, hw.2.1, le_trans hw.2.2.1 hv_b.2.1, hw.2.2.2.1, le_trans hw.2.2.2.2.1 hv_b.2.2.2.1,
      hw.2.2.2.2.2.1, le_trans hw.2.2.2.2.2.2.1 hv_b.2.2.2.2.2, hw_sum,
      le_of_mul2_add3_par (by clear * - hb0 hb1' hb2' hw_sum hd_a hd_b hd_c hbc3 hc3_8 hb2 hp2 hq3 ht10 hb3_gt hs4; omega) hsum_par⟩
  have hright_B1ge4 : 4 ≤ b1 → v10 + v11 + v12 ≤ s →
      ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
        u0 + u1 + u2 = s ∧
        binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
    intro hb1_4 hv1s
    have hv11_ge1 : 1 ≤ v11 := by
      have hm1_ge := hm1.2.1
      rw [hv11, hv01]; unfold v0CF; split_ifs <;> (clear * - hm1_ge ht10 hB3_3 hs4; omega)
    have hv12_ge1 : 1 ≤ v12 := by
      by_cases hq6 : 6 ≤ q
      · have hh2_1 : 1 ≤ h2 := by
          by_cases hlt : ((q - 1 : ℕ) : ℤ) < 2 * (b3 - 2 : ℕ)
          · have := ho2.1 hlt; clear * - this hq6 hs4; omega
          · have := ho2.2.1 (by clear * - hlt; omega); clear * - this hs4; omega
        rw [hv12, hv02]; unfold v0CF; split_ifs <;> (clear * - hh2_1 hq6 hB3_3; omega)
      · have hl2_1 : l2 = 1 := by
          have hiff := binLoP_eq_zero_iff (q - 1 : ℕ) 1 0 1 (q - 1 : ℕ) (b3 - 2 : ℕ) b1 0
          rw [← hl2] at hiff
          by_contra hne
          have hl2_0 : l2 = 0 := by clear * - hl_le1 hne; omega
          have h0 := hiff.mp hl2_0
          rcases (by clear * - hq3 hq6; omega : q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl
          · have hL : binL ((3 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 = 2 := by simp only [binL]; clear * - hB3_3; omega
            have hR : binR ((3 - 1 : ℕ) : ℤ) 1 0 ((3 - 1 : ℕ) : ℤ) b1 0 = 1 := by simp only [binR]; clear * - hb1_4; omega
            rw [hL, hR] at h0; exact absurd h0.1 (by decide)
          · have hL : binL ((4 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 = 2 := by simp only [binL]; clear * - hB3_3; omega
            have hR : binR ((4 - 1 : ℕ) : ℤ) 1 0 ((4 - 1 : ℕ) : ℤ) b1 0 = 2 := by simp only [binR]; clear * - hb1_4; omega
            rw [hL, hR] at h0; exact absurd (h0.2 rfl) (by decide)
          · have hL : binL ((5 - 1 : ℕ) : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 = 3 := by simp only [binL]; clear * - hB3_3; omega
            have hR : binR ((5 - 1 : ℕ) : ℤ) 1 0 ((5 - 1 : ℕ) : ℤ) b1 0 = 3 := by simp only [binR]; clear * - hb1_4; omega
            rw [hL, hR] at h0; exact absurd (h0.2 rfl) (by decide)
        clear * - hv_b hl2_1; omega
    have hw := waterfill3_spec (t1 := v10) (t2 := v11) (t3 := v12) hv_b.2.1 hv_b.2.2.2.1 hv_b.2.2.2.2.2 hv1s hhi_sum_ge
    obtain ⟨w, hw_d⟩ : ∃ x, x = waterfill3 v10 h0 v11 h1 v12 h2 v10 v11 v12 s := ⟨_, rfl⟩
    rw [← hw_d] at hw
    have hb0 := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inl ⟨rfl, rfl, rfl, rfl, hp1_ge, rfl⟩)
      (hl0 ▸ le_trans hv_b.1 hw.2.1) (hh0 ▸ hw.2.2.1)).2.2 (by rw [← hl0, ← hh0, ← hv00, ← hv10]; clear * - hv1s hv11_ge1; omega)
      (by rw [← hl0, ← hh0, ← hv00, ← hv10]; exact hw.2.1)
    have hb1' := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inr ⟨rfl, rfl, rfl, rfl, ht7_ge, by clear * - hb2; omega⟩)
      (hl1 ▸ le_trans hv_b.2.2.1 hw.2.2.2.1) (hh1 ▸ hw.2.2.2.2.1)).2.2 (by rw [← hl1, ← hh1, ← hv01, ← hv11]; clear * - hv1s hv12_ge1; omega)
      (by rw [← hl1, ← hh1, ← hv01, ← hv11]; exact hw.2.2.2.1)
    have hb2' := (v1_binLp_bounds hB3_3 hb1_z hs4 hsB_z (Or.inl ⟨rfl, rfl, rfl, rfl, hq1_ge, rfl⟩)
      (hl2 ▸ le_trans hv_b.2.2.2.2.1 hw.2.2.2.2.2.1) (hh2 ▸ hw.2.2.2.2.2.2.1)).2.2 (by rw [← hl2, ← hh2, ← hv02, ← hv12]; clear * - hv1s hv11_ge1; omega)
      (by rw [← hl2, ← hh2, ← hv02, ← hv12]; exact hw.2.2.2.2.2.1)
    simp only [↓reduceIte, sub_zero] at hb0 hb2'
    have h0_6 := mul6_le_of_le_max_div32 hb0
    have h1_6 := mul6_le_of_le_max_div32 hb1'
    have h2_6 := mul6_le_of_le_max_div32 hb2'
    have h1_k : (if (b2 : ℤ) = 0 then (4 : ℤ) else 5) = 4 + b2 := by
      rcases (by clear * - hb2; omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;> simp
    rw [h1_k] at h1_6
    have hpar0 := (binLp_props (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.1).2.2
    have hpar1 := (binLp_props (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 w.2.1).2.2
    have hpar2 := (binLp_props (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.2.2).2.2
    have hw_sum : w.1 + w.2.1 + w.2.2 = s := hw.1
    have hsum_par : (binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.1 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 w.2.1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 w.2.2) % 2 = (((b3 - 2) + b2 + b1 : ℕ) : ℤ) % 2 :=
      add3_mod2_eq hpar0 hpar1 hpar2 (by clear * - hw_sum hd_a hd_b hb3_gt hs4 hp2 hq3 ht10; omega)
    exact ⟨w.1, w.2.1, w.2.2, le_trans hv_b.1 hw.2.1, hw.2.2.1, le_trans hv_b.2.2.1 hw.2.2.2.1, hw.2.2.2.2.1,
      le_trans hv_b.2.2.2.2.1 hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw_sum,
      le_of_mul6_add11_par (by
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by clear * - hp2; omega
        have hq1_c : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by clear * - hq3; omega
        have ht3 : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by clear * - ht10; omega
        have hb3s : ((b3 - 2 : ℕ) : ℤ) = (b3 : ℤ) - 2 := by clear * - hb3_gt hs4; omega
        have hnB6 : 6 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + 11 = 2 * ((p : ℤ) + q + t + s) + 2 * b2 + 4 * b1 - 1 := by
          clear * - hd_a hd_b hb3_gt hs4; omega
        have h3b3 : 3 * (b3 : ℤ) = (p : ℤ) + q + t + s - 2 * b2 - b1 := by clear * - hd_a hd_b; omega
        have hwz : (w.1 : ℤ) + w.2.1 + w.2.2 = s := by exact_mod_cast hw_sum
        have hp2z : (2 : ℤ) ≤ p := by exact_mod_cast hp2
        have hq3z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
        have ht10z : (10 : ℤ) ≤ t := by exact_mod_cast ht10
        have hb1_4z : (4 : ℤ) ≤ b1 := by exact_mod_cast hb1_4
        have hb2z : (b2 : ℤ) ≤ 1 := by exact_mod_cast hb2
        have hb2nn : (0 : ℤ) ≤ b2 := Nat.cast_nonneg _
        have hw0nn : (0 : ℤ) ≤ w.1 := Nat.cast_nonneg _
        have hw1nn : (0 : ℤ) ≤ w.2.1 := Nat.cast_nonneg _
        have hw2nn : (0 : ℤ) ≤ w.2.2 := Nat.cast_nonneg _
        have hd38z : (38 : ℤ) ≤ (p : ℤ) + q + t + s := by clear * - hd38 hd_a; omega
        rw [hnB6]
        rcases h0_6 with h0_6 | h0_6 <;> rcases h1_6 with h1_6 | h1_6 <;> rcases h2_6 with h2_6 | h2_6 <;> linarith) hsum_par⟩
  obtain ⟨u0, u1, u2, h0l, h0h, h1l, h1h, h2l, h2h, hsum, hFL⟩ :
      ∃ u0 u1 u2 : ℕ, l0 ≤ u0 ∧ u0 ≤ h0 ∧ l1 ≤ u1 ∧ u1 ≤ h1 ∧ l2 ≤ u2 ∧ u2 ≤ h2 ∧
        u0 + u1 + u2 = s ∧
        binLp (p - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u0 +
        binLp (t - 3 : ℕ) (-1) 1 0 (b3 - 2 : ℕ) b2 u1 +
        binLp (q - 1 : ℕ) 1 0 1 (b3 - 2 : ℕ) 0 u2 ≤ ((b3 - 2) + b2 + b1 : ℕ) := by
    by_cases hc3_le7 : c3 ≤ 7
    · have hb1_4 : 4 ≤ b1 := by clear * - hd38 hc3_le7 hd_b hd_c hbc3 hb2 hc3_gt hs4; omega
      by_cases hsv1 : v10 + v11 + v12 < s
      · exact hright_B1ge4 hb1_4 (by clear * - hsv1; omega)
      · exact mode1_fl_strip1 hd38 hp2 hpq hqt hq3 ht10 hs4 hb3_gt hb2 hb1 hc3_gt hd_a hd_b hd_c hbc3
          hc3_le7 (by clear * - hsv1; omega) hl0 hh0 hl1 hh1 hl2 hh2 hv00 hv01 hv02 hv10 hv11 hv12
          ho0.1 ho0.2.1 ho2.1 ho2.2.1 hm1.2.1 hv_b hl_le1
    · by_cases hb1_4 : 4 ≤ b1
      · by_cases hsv1 : s ≤ v10 + v11 + v12
        · exact hleft_C3ge6 (by clear * - hc3_le7; omega) hsv1
        · exact hright_B1ge4 hb1_4 (by clear * - hsv1; omega)
      · by_cases hsv1 : s ≤ v10 + v11 + v12
        · exact hleft_C3ge6 (by clear * - hc3_le7; omega) hsv1
        · exact mode1_fl_strip2 hd38 hp2 hpq hqt hq3 ht10 hs4 hb3_gt hb2 hb1 (by clear * - hb1_4; omega)
            (by clear * - hc3_le7; omega) hd_a hd_b hbc3 hB3_3 (by clear * - hsv1; omega) hhi_sum_ge
            hl0 hh0 hl1 hh1 hl2 hh2 hv00 hv01 hv02 hv10 hv11 hv12 ho0.1 ho2.1 hm1.2.1 hv_b hl_le1
  exact hwrap u0 u1 u2 h0l h0h h1l h1h h2l h2h hsum hFL

/-- Complete Section 4 dispatcher for `4 <= s`, `2 <= b1`, `2 <= c2`. -/
private lemma realizable_h1_s_ge4_b2_01 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hd10 : 10 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs4 : 4 ≤ s) (hb3_gt : s < b3) (hb2 : b2 ≤ 1) (hb1 : 2 ≤ b1)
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
  by_cases hd37 : d ≤ 37
  · exact realizable_h1_4A hd10 hd37 hp2 hpq hqt hq3 hs4 hb3_gt hb2 hb1 hc3_gt hc2
      hbc_ge hbc_le hcc_ge hcc_le hd_a hd_b hd_c hbc3
  · have hd38 : 38 ≤ d := by omega
    have ht3 : 3 ≤ t := by omega
    have hq2 : 2 ≤ q := by omega
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have ht_sub : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
    have hq_sub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hptq_d : p + t + q + s = d := by omega
    have hN_sum : (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) := by
      clear * - hd_a hd_b hd_c hbc3 hp2 hq3 ht3 hb3_gt hc3_gt hs4; omega
    have h2s : 2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 := by
      clear * - hbc3 hb3_gt hc3_gt hs4; omega
    have h2diff : 2 * ((((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) - (((c3 - 2 : ℕ) : ℤ) + (c2 : ℤ))) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
      clear * - hd_b hd_c hb3_gt hc3_gt hs4; omega
    have hb2_01 : (b2 : ℤ) = 0 ∨ (b2 : ℤ) = 1 := by omega
    have hb2_sum : (0 : ℤ) + (b2 : ℤ) + (0 : ℤ) = (b2 : ℤ) := by omega
    have hb3_back : b3 - 2 + 2 = b3 := by omega
    have hc3_back : c3 - 2 + 2 = c3 := by omega
    rcases mode1_fr_b2_01 hd38 hp2 hpq hqt hq3 hs4 hb3_gt hb2 hb1 hc3_gt hc2 hd_a hd_b hd_c hbc3 with
      ⟨q0, q1, q2, hq_sum, hq0, hq1, hq2', hFR⟩
    rcases mode1_fl_b2_01 hd38 hp2 hpq hqt hq3 hs4 hb3_gt hb2 hb1 hc3_gt hc2 hd_a hd_b hd_c hbc3 with
      ⟨p0, p1, p2, hp_sum, hp0, hp1, hp2', hz0, hz1, hz2, hFL⟩
    rcases exists_3bin_ivt_par (N1 := (p - 1 : ℕ)) (A1 := 1) (E1 := 0) (m1 := 1) (M1 := (p - 1 : ℕ)) (o1 := 0)
        (N2 := (t - 3 : ℕ)) (A2 := -1) (E2 := 1) (m2 := 0) (M2 := ((t - 3 : ℕ) : ℤ) - 1) (o2 := b2)
        (N3 := (q - 1 : ℕ)) (A3 := 1) (E3 := 0) (m3 := 1) (M3 := (q - 1 : ℕ)) (o3 := 0)
        (B3 := (b3 - 2 : ℕ)) (B1 := b1) (nB := ((b3 - 2) + b2 + b1 : ℕ)) (s := s)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by clear * - hb3_gt hs4 hb1; omega)
        ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        (by clear * - hd_a hd_b hb3_gt hs4 hp2 hq3 ht3; omega)
        hp_sum hq_sum hp0 hp1 hp2' hz0 hz1 hz2 hq0 hq1 hq2' hFL hFR with
      ⟨v0, v1, v2, hv_sum, hv0, hv1, hv2, hvFL, hvFR⟩
    rw [hp_sub] at hv0 hvFL hvFR
    rw [ht_sub] at hv1 hvFL hvFR
    rw [hq_sub] at hv2 hvFL hvFR
    rw [Nat.cast_add, Nat.cast_add] at hvFL hvFR
    rcases chain3_mode1_bounds (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
        (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
        (s1 := v0) (s2 := v1) (s3 := v2) (o1 := 0) (o2 := b2) (o3 := 0)
        (Or.inl rfl) hb2_01 (Or.inl rfl) hb2_sum
        hp2 ht3 hq2 hptq_d hv_sum hN_sum h2s h2diff
        hv0 hv1 hv2 hvFL hvFR with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; simp only [← Multiset.singleton_add]; abel,
      by rw [hfy, hb3_back], by rw [hfz, hc3_back], hxyz, htr⟩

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

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 _hrb2 _hrc2 ha2 hone hb3 hc3 hlt hb2 hint _hal _hbl _hcl _hlcm
  rcases unpack_r3_a_h3 ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, hs1, ha_card, ha_eq, hd_a⟩
  have hsum_card : (a.count 1 + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  rcases unpack_b3c3_h3 hb hc hone.1 hone.2 hb3 hc3 hsum_card with
    ⟨_hb1, _hc3_pos, _hc2_pos, hb_card, hc_card, hb_eq, hc_eq, hd_b, hd_c, hbc3⟩
  rw [ha_eq, hb_eq, hc_eq]
  exact realizable_h1_s_ge4_b2_01 hd10 hp2 hpq_le hqt_le hq3 hint.2.2 hlt.1 hb2 hint.1 hlt.2 hint.2.1
    (by omega) (by omega) (by omega) (by omega) hd_a hd_b hd_c hbc3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3.solution_impl
