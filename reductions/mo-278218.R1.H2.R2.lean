import OMAReductions.R_mo_278218_R1

-- Reduction mo-278218.R1.H2.R2 of step mo-278218.R1.H2
-- Credit: @MonMothma1ABY

/-!
Two order estimates for individual subgroups suffice. The odd case is suggested
by the list of odd-order maximal subgroups of Liebeck and Saxl, with the Monster
correction of Dietrich, Lee, Pisani and Popiel (arXiv:2411.12230, Theorem 1.1).
For the even case compare the cyclic weakly subnormal subgroup list of
Guralnick, Tong-Viet and Tracey (arXiv:2402.00804, Theorem 3 and Table 1).
The two estimates are open hypotheses here.

The comparison uses transfer to identify the Sylow normalizer and its action.
The residue of the group order divided by the distinguished prime then recovers
the complementary prime. At order 60 the residues alone allow two candidates,
so we use the normalizer of a Sylow 2-subgroup.
-/

namespace OMA.R_mo_278218_R1_H2_R2

open OMA.S_mo_278218 (Config)
open OMA.R_mo_278218_R1 (card_overgroup)
open Subgroup
open scoped Pointwise

/-- Arithmetic of an odd-order maximal subgroup of order a product of two primes.
The numerical exception allows the Monster with its maximal subgroup of order 59 * 29. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (p q : ℕ) (M : Subgroup G),
    p.Prime → q.Prime → 2 < q → q < p → q ∣ p - 1 →
    IsCoatom M → Nat.card M = p * q →
    (∀ r : ℕ, r.Prime → r ∣ Nat.card G → r ≤ p) ∨
      (p = 59 ∧ Nat.card G = 808017424794512875886459904961710757005754368000000000)

/-- A bound and a divisibility for one Sylow subgroup with normalizer of order 2p
which contains every proper overgroup of that Sylow subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (p : ℕ) (P : Sylow p G),
    p.Prime → 2 < p → Nat.card (P : Subgroup G) = p →
    centralizer (P : Set G) = (P : Subgroup G) →
    Nat.card (normalizer (P : Set G)) = p * 2 →
    (∀ K : Subgroup G, (P : Subgroup G) ≤ K → K ≠ ⊤ → K ≤ normalizer (P : Set G)) →
    p - 1 ∣ Nat.card G ∧ Nat.card G ≤ p * (p - 1) * (4 * p)

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
variable {p q r s : ℕ} {L M : Subgroup G}

-- Adapted from the transfer argument at
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6cf161877164c6430a7c6dcd2d269eff611912d9/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H3.R3.H2.R1.H1.R2.H2.R1.H1.lean#L188-L211 (via LTS Wiki)
lemma moves [Fact p.Prime] (P : Sylow p G) (hb : (P : Subgroup G) ≠ ⊥)
    (ht : (P : Subgroup G) ≠ ⊤) :
    ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  intro hle
  have hc := MonoidHom.ker_transferSylow_isComplement' P hle
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _
      (MonoidHom.normal_ker (MonoidHom.transferSylow P hle)) with h | h
  · rw [h] at hc
    exact ht (isComplement'_bot_left.mp hc)
  · rw [h] at hc
    exact hb (isComplement'_top_left.mp hc)

omit [Finite G] in
lemma properN {H : Subgroup G} (hb : H ≠ ⊥) (ht : H ≠ ⊤) :
    normalizer (H : Set G) ≠ ⊤ := by
  intro h
  exact ht ((IsSimpleGroup.eq_bot_or_eq_top_of_normal H
    (normalizer_eq_top_iff.mp h)).resolve_left hb)

omit [Finite G] [IsSimpleGroup G] in
lemma lower_ne_bot (h : Config G p q L M) : L ≠ ⊥ := by
  intro e
  have hl := h.2.2.1
  rw [e, card_bot] at hl
  exact h.1.ne_one hl.symm

lemma not_pgroup (h : Config G p q L M) : ¬ IsPGroup p G := by
  let : Fact p.Prime := ⟨h.1⟩
  intro hG
  have hc : center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (inferInstance : (center G).Normal)).resolve_left
      (ne_of_gt hG.bot_lt_center)
  let : IsMulCommutative G := center_eq_top_iff.mp hc
  exact properN (lower_ne_bot h) (ne_of_lt (h.2.2.2.2.2.1.trans_le le_top))
    (normalizer_eq_top_iff.mpr inferInstance)

-- A larger Sylow subgroup would be M, abelian of prime-square order
-- and self-normalizing. Transfer forbids this in a simple group.
lemma sylow_normalizer (h : Config G p q L M) :
    ∃ P : Sylow p G, (P : Subgroup G) = L ∧ normalizer (L : Set G) = M ∧
      centralizer (L : Set G) = L := by
  let : Fact p.Prime := ⟨h.1⟩
  have hpL : IsPGroup p L := IsPGroup.iff_card.mpr ⟨1, by simpa using h.2.2.1⟩
  obtain ⟨P, hLP⟩ := hpL.exists_le_sylow
  have hb : (P : Subgroup G) ≠ ⊥ :=
    ne_of_gt ((bot_lt_iff_ne_bot.mpr (lower_ne_bot h)).trans_le hLP)
  have ht : (P : Subgroup G) ≠ ⊤ := by
    intro ht
    have hpP : IsPGroup p (P : Subgroup G) := P.isPGroup'
    rw [ht] at hpP
    exact not_pgroup h (hpP.of_equiv Subgroup.topEquiv)
  have hmove := moves P hb ht
  have hN := properN hb ht
  have hP : (P : Subgroup G) = L := by
    by_contra hne
    have hPM := h.2.2.2.2.2.2 _ (lt_of_le_of_ne hLP (Ne.symm hne)) ht
    have he : normalizer (P : Set G) = (P : Subgroup G) := by
      apply le_antisymm _ le_normalizer
      by_contra hn
      have hc : IsCoatom (P : Subgroup G) := hPM.symm ▸ h.2.2.2.1
      exact hN (hc.2 _ (lt_of_le_not_ge le_normalizer hn))
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have hc : Nat.card (P : Subgroup G) = p * q := hPM.symm ▸ card_overgroup h
    have hd : q ∣ p ^ n := by rw [← hn, hc]; exact dvd_mul_left _ _
    have heq := Nat.prime_eq_prime_of_dvd_pow h.2.1 h.1 hd
    rw [he] at hmove
    apply hmove
    exact le_centralizer_iff_isMulCommutative.mpr
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (by rw [hc, heq, pow_two]))
  change ¬ normalizer ((P : Subgroup G) : Set G) ≤ centralizer ((P : Subgroup G) : Set G) at hmove
  rw [hP] at hmove hN
  let : IsCyclic L := isCyclic_of_prime_card h.2.2.1
  have hLC : L ≤ centralizer (L : Set G) := le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hn : normalizer (L : Set G) = M :=
    h.2.2.2.2.2.2 _ (lt_of_le_not_ge le_normalizer (fun e => hmove (e.trans hLC))) hN
  refine ⟨P, hP, hn, ?_⟩
  by_contra hne
  have hc := h.2.2.2.2.2.2 _ (lt_of_le_of_ne hLC (Ne.symm hne))
    (ne_of_lt ((centralizer_le_normalizer _).trans_lt (lt_top_iff_ne_top.mpr hN)))
  exact hmove (hn.trans hc.symm).le

lemma index_dvd (h : Config G p q L M) : q ∣ p - 1 := by
  let : Fact p.Prime := ⟨h.1⟩
  let : IsCyclic L := isCyclic_of_prime_card h.2.2.1
  obtain ⟨_, _, hn, hc⟩ := sylow_normalizer h
  have hker : Nat.card L.normalizerMonoidHom.ker = p := by
    rw [normalizerMonoidHom_ker, hc]
    exact (Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv).trans h.2.2.1
  have hsize := L.normalizerMonoidHom.ker.card_mul_index
  rw [hker, index_ker] at hsize
  have hN : Nat.card (normalizer (L : Set G)) = p * q := by rw [hn, card_overgroup h]
  have hr := mul_left_cancel₀ h.1.ne_zero (hsize.trans hN)
  have hd := L.normalizerMonoidHom.range.card_subgroup_dvd_card
  rwa [hr, IsCyclic.card_mulAut, h.2.2.1, Nat.totient_prime h.1] at hd

lemma prime_lt (h : Config G p q L M) : q < p := by
  have hp := h.1.two_le
  exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (index_dvd h)) (by omega)

-- The Sylow count is the index of M and is congruent to one.
lemma order_mod (h : Config G p q L M) :
    Nat.card G / p ≡ q [MOD p] := by
  let : Fact p.Prime := ⟨h.1⟩
  obtain ⟨P, he, hn, _⟩ := sylow_normalizer h
  have hm := card_sylow_modEq_one p G
  rw [P.card_eq_index_normalizer, ← Sylow.coe_coe, he, hn] at hm
  have heq : Nat.card G = p * (q * M.index) := by
    rw [← mul_assoc, ← card_overgroup h, card_mul_index]
  rw [heq, Nat.mul_div_cancel_left _ h.1.pos]
  simpa only [mul_one] using hm.mul_left q

-- Conjugate a subgroup of order p inside K onto L to use uniqueness.
lemma overgroup_orders (h : Config G p q L M) (K : Subgroup G)
    (hkt : K ≠ ⊤) (hd : p ∣ Nat.card K) :
    Nat.card K = p ∨ Nat.card K = p * q := by
  let : Fact p.Prime := ⟨h.1⟩
  obtain ⟨P, hP, _, _⟩ := sylow_normalizer h
  obtain ⟨D, hD⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) p
    (n := 1) (by simpa using hd)
  let E := D.map K.subtype
  have he : Nat.card E = p := by
    rw [show E = D.map K.subtype from rfl, card_map_of_injective K.subtype_injective, hD, pow_one]
  have hpE : IsPGroup p E := IsPGroup.iff_card.mpr ⟨1, by simpa using he⟩
  obtain ⟨Q, hEQ⟩ := hpE.exists_le_sylow
  have hQ : E = (Q : Subgroup G) := by
    apply eq_of_le_of_card_ge hEQ
    rw [Q.card_eq_multiplicity, ← P.card_eq_multiplicity, hP, h.2.2.1, he]
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
  let f := (MulAut.conj g).mapSubgroup
  have hEL : f E = L := by
    rw [hQ, ← hP]
    change MulAut.conj g • (Q : Subgroup G) = (P : Subgroup G)
    rw [← Sylow.coe_subgroup_smul, hg]
  have hl : L ≤ f K := hEL ▸ f.monotone (map_subtype_le D)
  have hk : f K ≠ ⊤ := fun e => hkt (f.injective (e.trans f.map_top.symm))
  have hcard : Nat.card K = Nat.card (f K) :=
    Nat.card_congr ((MulAut.conj g).subgroupMap K).toEquiv
  rcases hl.eq_or_lt with e | hlt
  · exact Or.inl (by rw [hcard, ← e, h.2.2.1])
  · exact Or.inr (by rw [hcard, h.2.2.2.2.2.2 _ hlt hk, card_overgroup h])

-- The Sylow 2-subgroup is abelian of order four, so its proper
-- normalizer must be larger than it by transfer.
lemma normalizer_four (hG : Nat.card G = 60) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ 4 ∣ Nat.card K ∧ (3 ∣ Nat.card K ∨ 5 ∣ Nat.card K) := by
  let P : Sylow 2 G := Classical.arbitrary _
  let K := normalizer (P : Set G)
  have hp : Nat.card (P : Subgroup G) = 4 := by
    rw [P.card_eq_multiplicity, hG, show 60 = 2 ^ 2 * 15 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 15)]
    decide
  have hb : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card (by rw [hG]; decide)
  have ht : (P : Subgroup G) ≠ ⊤ := by
    intro ht
    rw [ht, card_top, hG] at hp
    contradiction
  have hc : (P : Subgroup G) ≤ centralizer (P : Set G) :=
    le_centralizer_iff_isMulCommutative.mpr
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hp)
  have hlt : 4 < Nat.card K := by
    rw [← hp]
    exact lt_of_not_ge fun hle => moves P hb ht
      ((eq_of_le_of_card_ge le_normalizer hle).symm.le.trans hc)
  have hd : 4 ∣ Nat.card K := hp ▸ card_dvd_of_le (le_normalizer (H := (P : Subgroup G)))
  refine ⟨K, properN hb ht, hd, ?_⟩
  obtain ⟨a, ha⟩ := hd
  have h15 : a ∣ 3 * 5 := by
    have hk := K.card_subgroup_dvd_card
    rw [ha, hG] at hk
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hk
  obtain ⟨d, hd, hda⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hdk := dvd_trans hda (show a ∣ Nat.card K by rw [ha]; exact dvd_mul_left _ _)
  rcases hd.dvd_mul.mp (hda.trans h15) with h3 | h5
  · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hd.ne_one ▸ hdk)
  · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hd.ne_one ▸ hdk)

lemma no_sixty {L' M' : Subgroup G}
    (h : Config G 3 2 L M) (h' : Config G 5 2 L' M') (hG : Nat.card G = 60) : False := by
  obtain ⟨K, ht, h4, h3 | h5⟩ := normalizer_four hG
  · rcases overgroup_orders h K ht h3 with hK | hK <;> omega
  · rcases overgroup_orders h' K ht h5 with hK | hK <;> omega

-- If r = 2p - 1 the complementary prime at r must be p - 1.
lemma no_exceptional_order {L' M' : Subgroup G}
    (h : Config G p q L M) (h' : Config G r s L' M') (hpr : p < r)
    (hr : r + 1 = 2 * p) (hn : Nat.card G = r * ((r + 1) * (p - 1))) : False := by
  have hm := order_mod h'
  rw [hn, Nat.mul_div_cancel_left _ h'.1.pos, add_mul, one_mul] at hm
  have hs : s = p - 1 := (hm.symm.trans Nat.ModEq.modulus_mul_add).eq_of_lt_of_lt
    (prime_lt h') (by omega)
  have hqp := prime_lt h
  have hq := h.2.1.two_le
  have hp3 : p = 3 := by
    rcases h.1.eq_two_or_odd with h2 | ho
    · omega
    rcases h'.2.1.eq_two_or_odd with h2 | ho'
    · omega
    omega
  have hq2 : q = 2 := by omega
  have hr5 : r = 5 := by omega
  have hs2 : s = 2 := by omega
  subst p q r s
  exact no_sixty h h' hn

lemma cross_not_dvd {L' M' : Subgroup G}
    (h : Config G p q L M) (h' : Config G r s L' M') (hpr : p < r) :
    ¬ p ∣ Nat.card M' := by
  intro hd
  have hr : r ∣ Nat.card M' := by rw [card_overgroup h']; exact dvd_mul_right _ _
  rcases overgroup_orders h M' h'.2.2.2.1.1 hd with hk | hk
  · rw [hk] at hr
    exact hpr.not_ge (Nat.le_of_dvd h.1.pos hr)
  rw [hk] at hr
  rcases h'.1.dvd_mul.mp hr with hrp | hrq
  · exact hpr.not_ge (Nat.le_of_dvd h.1.pos hrp)
  · exact (lt_trans (prime_lt h) hpr).not_ge (Nat.le_of_dvd h.2.1.pos hrq)

-- If r = 3p - 2, multiplying the Sylow congruence by 3 gives
-- 3s = 2(p - 1), incompatible with primality.
lemma no_triple_order {L' M' : Subgroup G}
    (h : Config G p q L M) (h' : Config G r s L' M') (hpr : p < r)
    (hr : r + 2 = 3 * p) (hn : Nat.card G = r * (p * (p - 1))) : False := by
  have hp := h.1.eq_two_or_odd.resolve_left (ne_of_gt (h.2.1.two_le.trans_lt (prime_lt h)))
  have hs : s ∣ p - 1 := by
    have hdiv := M'.card_subgroup_dvd_card
    rw [card_overgroup h', hn, Nat.mul_dvd_mul_iff_left h'.1.pos] at hdiv
    refine (h'.2.1.dvd_mul.mp hdiv).resolve_left ?_
    intro hsp
    have hse := ((Nat.dvd_prime h.1).mp hsp).resolve_left h'.2.1.ne_one
    apply cross_not_dvd h h' hpr
    rw [card_overgroup h', hse]
    exact dvd_mul_left _ _
  have hqp : 2 < p := h.2.1.two_le.trans_lt (prime_lt h)
  have hsl := Nat.le_of_dvd (by omega : 0 < p - 1) hs
  have he := (order_mod h').symm.mul_left 3
  rw [hn, Nat.mul_div_cancel_left _ h'.1.pos, ← mul_assoc, ← hr, add_mul] at he
  have hc := (he.trans Nat.ModEq.modulus_mul_add).eq_of_lt_of_lt (by omega) (by omega)
  rcases h'.2.1.eq_two_or_odd with h2 | ho <;> omega

-- Write the group order as p(p-1)a. The Sylow congruence at p
-- gives p dividing a + 2, while the larger prime r divides a.
lemma shape {a : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hr : r.Prime) (hpr : p < r)
    (ha : 0 < a) (hab : a ≤ 4 * p) (har : r ∣ a) (hap : p ∣ a + 2) :
    (r + 2 = 3 * p ∧ a = r) ∨ (r + 1 = 2 * p ∧ a = 2 * r) := by
  have hpo := hp.eq_two_or_odd.resolve_left (ne_of_gt hp2)
  have hro := hr.eq_two_or_odd.resolve_left (ne_of_gt (hp2.trans hpr))
  obtain ⟨b, hb⟩ := har
  obtain ⟨c, hc⟩ := hap
  have hb4 : b < 4 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left r h
    omega
  have hc5 : c < 5 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left p h
    omega
  interval_cases b <;> interval_cases c <;> omega

lemma no_small_order {L' M' : Subgroup G}
    (h : Config G p 2 L M) (h' : Config G r s L' M') (hpr : p < r)
    (hd : p - 1 ∣ Nat.card G) (hb : Nat.card G ≤ p * (p - 1) * (4 * p)) : False := by
  have hp2 := prime_lt h
  have hp : p ∣ Nat.card G := h.2.2.1 ▸ L.card_subgroup_dvd_card
  have hr : r ∣ Nat.card G := h'.2.2.1 ▸ L'.card_subgroup_dvd_card
  have hcop : p.Coprime (p - 1) := h.1.coprime_iff_not_dvd.mpr fun he =>
    (show p - 1 < p by omega).not_ge (Nat.le_of_dvd (by omega) he)
  obtain ⟨a, ha⟩ := hcop.mul_dvd_of_dvd_of_dvd hp hd
  have ha0 : 0 < a := by
    by_contra! hle
    have hz := Nat.eq_zero_of_le_zero hle
    exact Nat.card_pos.ne' (by rw [ha, hz, mul_zero])
  have hab : a ≤ 4 * p := by
    rw [ha] at hb
    exact Nat.le_of_mul_le_mul_left hb (Nat.mul_pos h.1.pos (by omega))
  have har : r ∣ a := by
    rw [ha] at hr
    refine (h'.1.dvd_mul.mp hr).resolve_left ?_
    intro hd'
    rcases h'.1.dvd_mul.mp hd' with e | e
    · exact hpr.not_ge (Nat.le_of_dvd h.1.pos e)
    · exact (show p - 1 < r by omega).not_ge (Nat.le_of_dvd (by omega) e)
  have hap : p ∣ a + 2 := by
    have hm := (order_mod h).symm.add_left a
    rw [ha, mul_assoc, Nat.mul_div_cancel_left _ h.1.pos, ← one_add_mul,
      Nat.add_sub_of_le (show 1 ≤ p by omega)] at hm
    exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p a)))
  rcases shape h.1 hp2 h'.1 hpr ha0 hab har hap with ⟨he, he'⟩ | ⟨he, he'⟩
  · apply no_triple_order h h' hpr he
    rw [ha, he', mul_comm]
  · apply no_exceptional_order h h' hpr he
    rw [ha, he', he]
    ring

-- At the Monster order the only prime above 59 is 71. Its residue is 35.
lemma monster_prime (hr : r.Prime) (h59 : 59 < r)
    (hd : r ∣ 808017424794512875886459904961710757005754368000000000) : r = 71 := by
  have hfac : 808017424794512875886459904961710757005754368000000000 =
      2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71 := by
    decide
  rw [hfac] at hd
  rcases hr.dvd_mul.mp hd with hd | hd
  · simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with e | e | e | e | e | e | e | e | e | e | e | e | e | e
    all_goals
      try replace e := hr.dvd_of_dvd_pow e
    all_goals have := Nat.le_of_dvd (by decide) e
    all_goals omega
  · exact ((Nat.dvd_prime (by decide : Nat.Prime 71)).mp hd).resolve_left hr.ne_one

lemma no_monster_order (h : Config G r s L M) (h59 : 59 < r)
    (hn : Nat.card G = 808017424794512875886459904961710757005754368000000000) : False := by
  have hd : r ∣ Nat.card G := h.2.2.1 ▸ L.card_subgroup_dvd_card
  rw [hn] at hd
  have he := monster_prime h.1 h59 hd
  subst r
  have hm := (order_mod h).symm
  rw [hn] at hm
  have hs : s = 35 := (hm.trans (by decide : 808017424794512875886459904961710757005754368000000000 / 71 ≡ 35 [MOD 71])).eq_of_lt_of_lt
    (prime_lt h) (by decide)
  exact (by decide : ¬ Nat.Prime 35) (hs ▸ h.2.1)

lemma incompatible (hOdd : H1) (hTwo : H2) {L' M' : Subgroup G}
    (h : Config G p q L M) (h' : Config G r s L' M') (hpr : p < r) : False := by
  by_cases hq : q = 2
  · subst q
    obtain ⟨P, he, hn, hc⟩ := sylow_normalizer h
    have hbound := hTwo G p P h.1 (prime_lt h) (he.symm ▸ h.2.2.1)
    rw [← Sylow.coe_coe, he, hn, hc, card_overgroup h] at hbound
    have hu : ∀ K : Subgroup G, L ≤ K → K ≠ ⊤ → K ≤ M := by
      intro K hK ht
      rcases hK.eq_or_lt with e | hlt
      · exact e ▸ h.2.2.2.2.2.1.le
      · exact (h.2.2.2.2.2.2 K hlt ht).le
    obtain ⟨hd, hb⟩ := hbound rfl rfl hu
    exact no_small_order h h' hpr hd hb
  · have h2 := lt_of_le_of_ne h.2.1.two_le (Ne.symm hq)
    rcases hOdd G p q M h.1 h.2.1 h2 (prime_lt h) (index_dvd h) h.2.2.2.1
        (card_overgroup h) with hle | ⟨hp, hn⟩
    · exact hpr.not_ge (hle r h'.1 (h'.2.2.1 ▸ L'.card_subgroup_dvd_card))
    · exact no_monster_order h' (hp ▸ hpr) hn

theorem main : H1 → H2 → OMA.R_mo_278218_R1.H2 := by
  intro hOdd hTwo G _ _ hsimp p q r s L M L' M' h hne hr hs hL' hM' hsem hlt
  let : IsSimpleGroup G := hsimp
  by_contra hnone
  have h' : Config G r s L' M' := by
    refine ⟨hr, hs, hL', hM', hsem, hlt, ?_⟩
    intro K hlk hk
    by_contra hkm
    exact hnone ⟨K, hlk, hk, hkm⟩
  rcases lt_or_gt_of_ne hne with hpr | hrp
  · exact incompatible hOdd hTwo h h' hpr
  · exact incompatible hOdd hTwo h' h hrp

end OMA.R_mo_278218_R1_H2_R2
