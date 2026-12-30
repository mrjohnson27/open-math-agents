import OMAStatements.S_mo_510034

-- Reduction mo-510034.R2 of The additive structure of friable integers and powerfree numbers
-- Credit: @Aranduil
-- Related binary shift method: @huynd2210, PR 306646.
/-!
Consider 3^(2p)+1, 3^(4p)+1 and 3^(8p)+1 for sufficiently large primes p.
Every repeated prime factor q has a distinct associated order 4p, 8p or 16p
modulo q². It forces a harmonic sum to vanish, now modulo q. Thus failure of
infinitude forces a lower bound for the count of such harmonic zeros up to
3^X involving all three prime counts at X, X/2 and X/4.
-/

namespace OMA.R_mo_510034_R2

open Finset OMA.S_mo_510034

/-- The base-three Fermat quotient implication. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → 3 ^ (q-1) ≡ 1 [MOD q^2] →
    (∑ y ∈ Ico 1 q with y % 3 = q % 3, (y : ZMod q)⁻¹) = 0

/-- For each fixed starting point there is a cutoff with fewer harmonic zeros
in the relevant residue class than the sum of three prime counts. -/
def H2 : Prop := ∀ N : ℕ, ∃ X : ℕ, N < X ∧
    ((Icc 5 (3^X)).filter (fun q => q.Prime ∧ q % 4 = 1 ∧
      (∑ y ∈ Ico 1 q with y % 3 = q % 3, (y : ZMod q)⁻¹) = 0)).card <
    ∑ k ∈ range 3, ((Ioc N (X / 2^k)).filter Nat.Prime).card

variable {p q k : ℕ}

/-- The fixed factors 10, 82 and 6562 are squarefree. -/
lemma initial (hk : k < 3) (hq : q.Prime) : ¬ q^2 ∣ 3^(2^(k+1)) + 1 := by
  intro hd
  have hb : 3^(2^(k+1)) + 1 ≤ 6562 := by interval_cases k <;> decide
  have hq2 := (Nat.le_of_dvd (by positivity) hd).trans hb
  have hl : q < 82 := by nlinarith
  have tab : ∀ i : Fin 82, 2 ≤ i.val → ¬ i.val^2 ∣ 10 ∧
      ¬ i.val^2 ∣ 82 ∧ ¬ i.val^2 ∣ 6562 := by decide
  obtain ⟨h₁,h₂,h₃⟩ := tab ⟨q,hl⟩ hq.two_le
  interval_cases k
  · exact h₁ hd
  · exact h₂ hd
  · exact h₃ hd

lemma order (hp : p.Prime) (ht : 6562 < p) (hk : k < 3) (hq : q.Prime)
    (hd : q^2 ∣ 3^(2^(k+1)*p) + 1) :
    orderOf (3 : ZMod (q^2)) = 2^(k+2)*p := by
  let a := (3 : ZMod (q^2))
  have hm : a ^ (2^(k+1)*p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [a] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hu : orderOf a ∣ 2^(k+2)*p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(k+2)*p = 2^(k+1)*p*2 by rw [pow_succ]; ring, pow_mul, hm]
    norm_num
  have hn : ¬ orderOf a ∣ 2^(k+1)*p := by
    intro he
    have hc := (orderOf_dvd_iff_pow_eq_one.mp he).symm.trans hm
    have hd2 : q^2 ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      norm_num
      linear_combination hc
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    nlinarith [hq.two_le]
  have hpo : p ∣ orderOf a := by
    by_contra he
    have h := (hp.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_right hu
    have hs : (a ^ (2^(k+1))) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact orderOf_dvd_iff_pow_eq_one.mp h
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
    rw [pow_mul, hr, pow_succ _ (2*r), pow_mul, hs, one_pow, one_mul] at hm
    apply initial hk hq
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact eq_neg_iff_add_eq_zero.mp hm
  obtain ⟨d,hd'⟩ := hpo
  rw [mul_comm] at hd'
  rw [hd'] at hu hn ⊢
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((Nat.mul_dvd_mul_iff_right hp.pos).mp hu)
  have he : j = k+2 := by
    by_contra hh
    exact hn (Nat.mul_dvd_mul_right (pow_dvd_pow _ (show j ≤ k+1 by omega)) _)
  rw [he]

lemma mirimanoff (hp : p.Prime) (ht : 6562 < p) (hk : k < 3) (hq : q.Prime)
    (hd : q^2 ∣ 3^(2^(k+1)*p) + 1) :
    5 ≤ q ∧ q % 4 = 1 ∧ 3 ^ (q-1) ≡ 1 [MOD q^2] := by
  have ho := order hp ht hk hq hd
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hl : 5 ≤ q := by
    have h := orderOf_le_card_univ (x := (3 : ZMod (q^2)))
    rw [ho, ZMod.card] at h
    have hl := Nat.le_mul_of_pos_left p (by positivity : 0 < 2^(k+2))
    nlinarith
  have hne : q ≠ p := by
    rintro rfl
    let _ : Fact q.Prime := ⟨hq⟩
    have hd' := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, mul_comm _ q,
      pow_mul, ZMod.pow_card] at hd'
    rw [← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hd'
    have hb : 3^(2^(k+1)) + 1 ≤ 6562 := by interval_cases k <;> decide
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) (hb.trans_lt ht)) hd'
  have hc := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 3) (by omega))
  have h := Nat.ModEq.pow_totient (hc.symm.pow_right 2)
  rw [Nat.totient_prime_pow hq (by decide), ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, ← orderOf_dvd_iff_pow_eq_one, ho] at h
  have h2 := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 2) (by omega))
  have hq' := hq.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne)
  have hv : 2^(k+2)*p ∣ q-1 :=
    ((h2.pow_right _).mul_right hq').symm.dvd_of_dvd_mul_left (by simpa using h)
  have h4 : 4 ∣ q-1 := dvd_trans
    (pow_dvd_pow 2 (show 2 ≤ k+2 by omega)) (dvd_trans (dvd_mul_right _ _) hv)
  refine ⟨hl, by omega, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    ← orderOf_dvd_iff_pow_eq_one, ho]
  exact hv

lemma unique_index {r j : ℕ} (hp : p.Prime) (ht : 6562 < p)
    (hr : r.Prime) (he : 2^(k+2) * p = 2^(j+2)*r) : k = j ∧ p = r := by
  have hd : p ∣ 2^(j+2)*r := he ▸ (dvd_mul_left p (2^(k+2)))
  have hpr : p = r := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
        (show 2 < p by omega) (hp.dvd_of_dvd_pow h)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h
  subst r
  have := (Nat.pow_right_inj (by decide : 1 < 2)).mp (Nat.mul_right_cancel hp.pos he)
  exact ⟨by omega, rfl⟩

lemma ternary (e : ℕ) : 3^e + 1 ∈ SumsOfFriable 2 3 := by
  refine ⟨![3^e, 1], ?_, by simp [Fin.sum_univ_two]⟩
  intro i
  fin_cases i
  · change Friable 3 (3^e)
    exact ⟨by positivity, fun p hp hd => Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd)⟩
  · change Friable 3 1
    exact ⟨by decide, fun p hp hd => (hp.not_dvd_one hd).elim⟩

/- Each failure to find squarefree values beyond N forces three nested
intervals of prime indices to inject into a common set of harmonic zeros. -/
set_option maxHeartbeats 800000 in
lemma obstruction (hh : H1) (N X : ℕ) (hN : 6562 ≤ N)
    (hn : ∀ n : ℕ, n ∈ SumsOfFriable 2 3 → Squarefree n → n ≤ N) :
    (∑ k ∈ range 3, ((Ioc N (X / 2^k)).filter Nat.Prime).card) ≤
    ((Icc 5 (3^X)).filter (fun q => q.Prime ∧ q % 4 = 1 ∧
      (∑ y ∈ Ico 1 q with y % 3 = q % 3, (y : ZMod q)⁻¹) = 0)).card := by
  let S := (range 3).sigma fun k => (Ioc N (X / 2^k)).filter Nat.Prime
  have mem {k p : ℕ} (hi : Sigma.mk k p ∈ S) :
      k < 3 ∧ N < p ∧ p * 2^k ≤ X ∧ p.Prime := by
    simp only [S, mem_sigma, mem_range, mem_filter, mem_Ioc] at hi
    exact ⟨hi.1, hi.2.1.1, Nat.mul_le_of_le_div _ _ _ hi.2.1.2, hi.2.2⟩
  have bad : ∀ i ∈ S, ∃ q : ℕ, q.Prime ∧ q^2 ∣ 3^(2^(i.1+1)*i.2) + 1 := by
    rintro ⟨k,p⟩ hi
    obtain ⟨hk,ht,_,hp⟩ := mem hi
    have ns : ¬Squarefree (3^(2^(k+1)*p) + 1) := by
      intro hs
      have h := hn _ (ternary _) hs
      have := Nat.lt_pow_self (n := 2^(k+1)*p) (by decide : 1 < 3)
      have := Nat.le_mul_of_pos_left p (by positivity : 0 < 2^(k+1))
      omega
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    simpa only [sq] using ns
  choose! f hf using bad
  rw [← card_sigma]
  apply card_le_card_of_injOn f
  · rintro ⟨k,p⟩ hi
    obtain ⟨hk,ht,hb,hp⟩ := mem hi
    obtain ⟨hq, hd⟩ := hf _ hi
    obtain ⟨hl, hm, hw⟩ := mirimanoff hp (hN.trans_lt ht) hk hq hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, ?_⟩, hq, hm, hh _ hq hl hw⟩
    dsimp only at hd ⊢
    have hu := Nat.le_of_dvd (by positivity) hd
    have he : 2^(k+1)*p ≤ X*2 := by rw [pow_succ]; nlinarith
    have hl' := Nat.pow_le_pow_right (by decide : 0 < 3) he
    rw [pow_mul 3 X] at hl'
    by_contra! h
    have hs := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
    nlinarith [show 0 < 3^X by positivity]
  · rintro ⟨k,p⟩ hi ⟨j,r⟩ hj he
    obtain ⟨hk,ht,_,hp⟩ := mem hi
    obtain ⟨hj',hr,_,hr'⟩ := mem hj
    have a := order hp (hN.trans_lt ht) hk (hf _ hi).1 (hf _ hi).2
    have b := order hr' (hN.trans_lt hr) hj' (hf _ hj).1 (hf _ hj).2
    rw [he] at a
    obtain ⟨rfl,rfl⟩ := unique_index hp (hN.trans_lt ht) hr' (a.symm.trans b)
    rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_510034.main := by
  intro hh hcount
  refine ⟨2,3,?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  by_contra! h
  obtain ⟨X, _, hx⟩ := hcount (max b 6562)
  exact hx.not_ge (obstruction hh _ X (le_max_right _ _) fun n hn hs =>
    (h n ⟨hs,hn⟩).trans (le_max_left _ _))

end OMA.R_mo_510034_R2
