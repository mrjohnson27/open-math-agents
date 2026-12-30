import OMAStatements.S_oeis_a391805

-- Reduction oeis-a391805.R1 of A391805: a(n) = greatest prime less than prime(n)*prime(n+1).
-- Credit: @Aranduil
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a391805_R1

open OMA.S_oeis_a391805

-- The prime-values approach was suggested in @wzwzwz9394's note of
-- 2026-12-12, using a factor gap of 12. Here the factors themselves
-- need no sieve. We use cousin primes once and twins thereafter.

/-- A single four-polynomial instance of Schinzel's hypothesis H.
The factors are p and p+4. The other forms are (p+2)²−8 and (p+2)²−2. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p+4).Prime ∧
    (p*(p+4)-4).Prime ∧ (p*(p+4)+2).Prime

/-- A family of four-polynomial instances with finitely many
compatible congruences. The factors are p and p+2. The other two
forms are (p+1)²−(1+b) and (p+1)²+(c−1), irreducible since
1+b ∈ {5,7,11} and c ≥ 2. At 2 take p odd, at 3 take p ≡ 2.
At 5 the products 3,4 are both available, and at least one avoids
b and −c. No prime ≥ 7 can cover all classes by six roots.
The imposed classes must avoid all four forms' roots. -/
def H2 : Prop :=
  ∀ b c : ℕ, (b = 4 ∨ b = 6 ∨ b = 10) → 2 ≤ c → Even c →
    c % 3 ≠ 1 → (b = 4 → c % 5 ≠ 2) →
    ∀ (S : Finset ℕ) (q : ℕ → ℕ) (r : ℕ → ℤ),
      Set.InjOn q (S : Set ℕ) →
      (∀ j ∈ S, (q j).Prime ∧
        let v := r j * (r j + 2)
        ¬ (q j : ℤ) ∣ v ∧ ¬ (q j : ℤ) ∣ v - b ∧ ¬ (q j : ℤ) ∣ v + c) →
      ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p+2).Prime ∧
        (p*(p+2)-b).Prime ∧ (p*(p+2)+c).Prime ∧
        ∀ j ∈ S, (p : ℤ) ≡ r j [ZMOD (q j : ℤ)]

lemma not_three {p : ℕ} (h : p.Prime) (hp : 3 < p) : p % 3 ≠ 0 := by
  intro he
  have := (Nat.dvd_prime h).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
  omega

lemma adjacent (p d : ℕ) (hp : p.Prime) (hp' : 3 < p)
    (hd : d=2 ∨ d=4) (hq : (p+d).Prime) :
    primeProduct (Nat.count Nat.Prime p) = p*(p+d) := by
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let i := Nat.count Nat.Prime p
  let t := Nat.nth Nat.Prime (i + 1)
  have he : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have ht : t.Prime := Nat.prime_nth_prime _
  have lt : p < t := he.symm.trans_lt (sm (Nat.lt_succ_self _))
  have hi : i < Nat.count Nat.Prime (p+d) := by
    apply sm.lt_iff_lt.mp
    rw [he, Nat.nth_count hq]
    omega
  have le : t ≤ p+d := (sm.monotone hi).trans_eq (Nat.nth_count hq)
  have hpt := hp.eq_two_or_odd
  have htt := ht.eq_two_or_odd
  have hp3 := not_three hp hp'
  have ht3 := not_three ht (by omega)
  have hq3 := not_three hq (by omega)
  have et : t = p+d := by
    by_contra ht'
    have h : d = 4 := by omega
    have e : t = p + 2 := by omega
    rw [e, Nat.add_mod] at ht3
    rw [h, Nat.add_mod] at hq3
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with u|u <;>
      rw [u] at ht3 hq3 <;> omega
  change Nat.nth Nat.Prime i * t = _
  rw [he, et]

/-- Every translate of the product has a root modulo arbitrarily
large primes. Substitute x=aL, with L divisible by all small primes. -/
lemma root (a : ℤ) (ha : a ≠ 0) (N : ℕ) :
    ∃ (q : ℕ) (r : ℤ), N < q ∧ q.Prime ∧ (q : ℤ) ∣ r*(r+2)+a := by
  let L : ℤ := 5 * (N.factorial : ℤ)
  let v : ℤ := a*L^2 + 2*L + 1
  have hL : 5 ≤ L := by
    have h := Nat.factorial_pos N
    dsimp [L]
    omega
  have hv : v.natAbs ≠ 1 := by
    have hs : 5*L ≤ L^2 := by nlinarith
    have av : 1 < v ∨ v < -1 := by
      dsimp [v]
      rcases (show 1 ≤ a ∨ a ≤ -1 by omega) with h|h
      · left; nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
      · right; nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
    omega
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd hv
  have hvq : (q : ℤ) ∣ v := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hdiv
  refine ⟨q,a*L,?_,hq,?_⟩
  · by_contra! h
    have hd : (q : ℤ) ∣ L :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hq.pos h)) 5
    have ho : (q : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = v - L*(a*L+2) by dsimp [v]; ring]
      exact dvd_sub hvq (dvd_mul_of_dvd_left hd _)
    have hq1 : q ∣ 1 := by exact_mod_cast ho
    exact hq.ne_one (Nat.dvd_one.mp hq1)
  · rw [show a*L*(a*L+2)+a = v*a by dsimp [v]; ring]
    exact dvd_mul_of_dvd_left hvq _

/-- Use a different large prime for each undesired intermediate
value, excluding the product itself, which is already composite. -/
lemma choose_moduli (b k : ℕ) (S : Finset ℕ) (hne : b ∉ S) :
    ∃ (q : ℕ → ℕ) (r : ℕ → ℤ), Set.InjOn q (S : Set ℕ) ∧
      ∀ j ∈ S, k < q j ∧ (q j).Prime ∧
        (q j : ℤ) ∣ r j * (r j + 2) + ((j : ℤ) - b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨q,r,hq,hr⟩ := ih (by simp at hne; exact hne.2)
    have hne' : (i : ℤ) - b ≠ 0 := by simp at hne; omega
    obtain ⟨p,x,hp,hpr,hx⟩ := root _ hne' (k + S.sup q)
    have hlt : ∀ j ∈ S, q j < p := by
      intro j hj
      have := Finset.le_sup (f:=q) hj
      omega
    refine ⟨fun j => if j = i then p else q j, fun j => if j = i then x else r j, ?_, ?_⟩
    · intro u hu v hv he
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl|hu
      · rcases hv with rfl|hv
        · rfl
        · have e := hlt v hv
          dsimp only at he
          split_ifs at he <;> omega
      · rcases hv with rfl|hv
        · have e := hlt u hu
          dsimp only at he
          split_ifs at he <;> omega
        · have eu : u ≠ i := by rintro rfl; contradiction
          have ev : v ≠ i := by rintro rfl; contradiction
          simp only [if_neg eu, if_neg ev] at he
          exact hq hu hv he
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa only [if_true] using And.intro (show k < p by omega) (And.intro hpr hx)
      · have ej : j ≠ i := by rintro rfl; contradiction
        simpa only [if_neg ej] using hr j hj

lemma small_nondvd {q : ℕ} {a : ℤ} (ha : a ≠ 0) (h : a.natAbs < q) :
    ¬ (q : ℤ) ∣ a := by
  intro hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
  exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)

/-- No imposed residue kills any of the four prime candidates. -/
lemma good_class {b c j q : ℕ} {v : ℤ} (hj : 0 < j) (hk : j < b+c)
    (hne : j ≠ b) (hq : b+c < q) (h : (q : ℤ) ∣ v + ((j : ℤ)-b)) :
    ¬ (q : ℤ) ∣ v ∧ ¬ (q : ℤ) ∣ v - b ∧ ¬ (q : ℤ) ∣ v + c := by
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · have hh := dvd_sub h hd
    exact small_nondvd (by omega) (by omega) hh
  · have hh := dvd_sub h hd
    exact small_nondvd (by omega) (by omega) hh
  · have hh := dvd_sub h hd
    exact small_nondvd (by omega) (by omega) hh

lemma choose_offsets (k : ℕ) (hk : 8 ≤ k) (he : Even k) :
    ∃ b c : ℕ, b + c = k ∧ (b = 4 ∨ b = 6 ∨ b = 10) ∧
      2 ≤ c ∧ Even c ∧ c % 3 ≠ 1 ∧ (b = 4 → c % 5 ≠ 2) := by
  rw [Nat.even_iff] at he
  by_cases h : k % 3 = 2
  · exact ⟨6,k-6,by rw [Nat.even_iff]; omega⟩
  by_cases h' : k % 5 = 1
  · exact ⟨10,k-10,by rw [Nat.even_iff]; omega⟩
  exact ⟨4,k-4,by rw [Nat.even_iff]; omega⟩

lemma twin_sieve (h : H2) (k N : ℕ) (hk : 8 ≤ k) (he : Even k) :
    ∃ p : ℕ, N < p ∧ 3 < p ∧ p.Prime ∧ (p+2).Prime ∧
      hasBracketingGap (p*(p+2)) k := by
  obtain ⟨b,c,rfl,hb,hc,he,h3,h5⟩ := choose_offsets k hk he
  let S := (Finset.Ico 1 (b+c)).erase b
  obtain ⟨q,r,hinj,hr⟩ := choose_moduli b (b+c) S (Finset.notMem_erase _ _)
  have cond : ∀ j ∈ S, (q j).Prime ∧
        let v := r j * (r j + 2)
        ¬ (q j : ℤ) ∣ v ∧ ¬ (q j : ℤ) ∣ v - b ∧ ¬ (q j : ℤ) ∣ v + c := by
    intro j hj
    obtain ⟨hlt,hq,hd⟩ := hr j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj'
    exact ⟨hq,good_class h1 h2 hne hlt hd⟩
  obtain ⟨p,hp,hpp,hpp',hleft,hright,hres⟩ :=
    h b c hb hc he h3 h5 S q r hinj cond (N + b + S.sup q)
  have hbig : 2*p ≤ p*(p+2) := by nlinarith
  refine ⟨p, by omega, by omega, hpp,hpp',_,_,hleft,hright,by omega,by omega,?_,by omega⟩
  intro t ht ht' htpr
  let j := t - (p*(p+2)-b)
  have hj : 0 < j := by dsimp [j]; omega
  have hj' : j < b+c := by dsimp [j]; omega
  have et : (t : ℤ) = (p : ℤ)*((p : ℤ)+2) + ((j : ℤ)-b) := by
    have hu : t + b = p*(p+2) + j := by dsimp [j]; omega
    have heq := congrArg (Nat.cast : ℕ → ℤ) hu
    push_cast at heq
    omega
  by_cases e : j = b
  · have eq : t = p*(p+2) := by dsimp [j] at e; omega
    have hd : p ∣ t := eq.symm ▸ dvd_mul_right p (p+2)
    have := (Nat.dvd_prime htpr).mp hd
    omega
  have hmem : j ∈ S := Finset.mem_erase.mpr ⟨e,Finset.mem_Ico.mpr ⟨hj,hj'⟩⟩
  have hq := Finset.le_sup (f:=q) hmem
  have hmod := hres j hmem
  have hprod := (hmod.mul (hmod.add_right 2)).add_right ((j : ℤ)-b)
  have hd : (q j : ℤ) ∣ t := by
    rw [et]
    exact hprod.dvd_iff.mpr (hr j hmem).2.2
  have := (Nat.dvd_prime htpr).mp (Int.natCast_dvd_natCast.mp hd)
  have hq' := (hr j hmem).2.1.two_le
  omega

lemma six_sieve (h : H1) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ 3 < p ∧ p.Prime ∧ (p+4).Prime ∧
      hasBracketingGap (p*(p+4)) 6 := by
  obtain ⟨p,hp,hpr,hpr',hl,hr⟩ := h (N+5)
  have hb : 2*p ≤ p*(p+4) := by nlinarith
  refine ⟨p,by omega,by omega,hpr,hpr',_,_,hl,hr,by omega,by omega,?_,by omega⟩
  intro t ht ht' htp
  have hp3 := not_three hpr (by omega)
  have hq3 := not_three hpr' (by omega)
  have ht3 := not_three htp (by omega)
  have hv : p*(p+4) % 3 = 2 := by
    rw [Nat.mul_mod]
    have h1 : p % 3 = 1 := by omega
    have h2 : (p+4) % 3 = 2 := by omega
    rw [h1,h2]
  have hl2 := hl.eq_two_or_odd
  have ht2 := htp.eq_two_or_odd
  have eq : t = p*(p+4) := by omega
  have hd : p ∣ t := eq.symm ▸ dvd_mul_right p (p+4)
  have := (Nat.dvd_prime htp).mp hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391805.main := by
  intro h1 h2 k he hk
  apply Set.infinite_of_forall_exists_gt
  intro n
  let N := Nat.nth Nat.Prime n
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ex : ∃ p d : ℕ, N < p ∧ 3 < p ∧ p.Prime ∧ (d=2 ∨ d=4) ∧
      (p+d).Prime ∧ hasBracketingGap (p*(p+d)) k := by
    by_cases h : k = 6
    · obtain ⟨p,hp,hp',hpr,hq,hg⟩ := six_sieve h1 N
      exact ⟨p,4,hp,hp',hpr,Or.inr rfl,hq,h ▸ hg⟩
    · obtain ⟨u,hu⟩ := he
      have hu' : Even k.toNat := ⟨u.toNat,by omega⟩
      obtain ⟨p,hp,hp',hpr,hq,hg⟩ := twin_sieve h2 k.toNat N (by omega) hu'
      rw [Int.toNat_of_nonneg (by omega)] at hg
      exact ⟨p,2,hp,hp',hpr,Or.inl rfl,hq,hg⟩
  obtain ⟨p,d,hp,hp',hpr,hd,hq,hg⟩ := ex
  refine ⟨Nat.count Nat.Prime p, ?_, sm.lt_iff_lt.mp ?_⟩
  · change hasBracketingGap _ _
    rwa [adjacent p d hpr hp' hd hq]
  · rwa [Nat.nth_count hpr]

end OMA.R_oeis_a391805_R1
