import OMAReductions.R_oeis_a089654_R1_H2_R1

-- Reduction oeis-a089654.R1.H2.R1.H2.R1 of step oeis-a089654.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a089654_R1_H2_R1_H2_R1

open OMA.S_oeis_a089654

/-!
Write N = 2n+1 and let m be its largest admissible exponent.
We rule out N ≤ 2^86+86 and prove 46386460035477705 ∣ N by a sieve.
For a progression b + d*j, the bit for j modulo p is set when
j ≡ d⁻¹ (2^k - b) mod p for a certified exponent k. Repeated shifts
copy these bits across the progression. All witnesses are checked here.

For larger N, put F = ∏_{1 ≤ j < m} (N - 2^j). H1 asks for a common
factor of F and the product of 2^s-1 for 1 ≤ s ≤ m². This allows even
a whole prime entry as the common factor. At the first such s the
order of 2 modulo that entry p is s and p > 2^(m-1). A cofactor estimate
eliminates short periods. Only the remaining large prime factors are
tested in H2, at most 2m per s and at most m-1 shifts per factor.

The modular obstruction builds on @muhuuh's parent reduction.
The progression and bit mask methods are related to the following
earlier finite proofs. Here the masks are built from inverse residues.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a089654.R1.H2.R2.H1.lean#L58
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a089654.R1.H1.R2.H1.lean#L62

/-- Does every remaining block point have an earlier entry sharing a factor
    with a Mersenne number of exponent at most m²? No primality test is
    part of this gcd question. -/
def H1 : Prop := ∀ m N : ℕ, 86 ≤ m → 2^m + m < N → N < 2^(m+1) →
    46386460035477705 ∣ N → N%2 = 1 → (N%7 = 3 ∨ N%7 = 5 ∨ N%7 = 6) →
    ¬ Nat.Coprime (∏ s ∈ Finset.Icc 1 (m^2), (2^s - 1))
      (∏ j ∈ Finset.Icc 1 (m-1), (N - 2^j))

/-- Check just the large prime factors that can account for a first common
    divisor by being an entire entry. The list limit is justified by fewLarge. -/
def H2 : Prop := ∀ m s : ℕ, 86 ≤ m → m ≤ s → s ≤ m^2 → s < 2^(s+1-m) →
    ∀ p ∈ ((((2^s-1 : ℕ).primeFactors.filter (fun p => 2^(m-1) < p)).sort (· ≤ ·)).take (2*m)),
    s ∣ p-1 → ∀ j ∈ Finset.Icc 1 (m-1),
    let N := p + 2^j
    2^m + m < N → N < 2^(m+1) → 46386460035477705 ∣ N →
    (N%7 = 3 ∨ N%7 = 5 ∨ N%7 = 6) →
    (∀ r : ℕ, 1 ≤ r → r < s → Nat.Coprime (2^r-1)
      (∏ i ∈ Finset.Icc 1 (m-1), (N-2^i))) →
    ∃ k ∈ Finset.Icc 1 m, ¬ (N-2^k).Prime

theorem noHit {n k d : ℕ} (row : RowAllPrime n) (hk : 0 < k) (hd : 1 < d)
    (hl : 2 ^ k + d < 2 * n + 1) :
    (2 * n + 1) % d ≠ 2 ^ k % d := by
  intro he
  have hdiv : d ∣ 2 * n + 1 - 2 ^ k :=
    (Nat.modEq_iff_dvd' (show 2 ^ k ≤ 2 * n + 1 by omega)).mp (Nat.ModEq.symm he)
  exact OMA.R_oeis_a089654_R1_H2_R1.np' (Nat.mod_eq_zero_of_dvd hdiv) hd (by omega)
    (row k hk (by omega))

theorem periodAvoid {n d s : ℕ} (row : RowAllPrime n)
    (hd : 1 < d) (hs : 0 < s) (hpow : 2 ^ s ≡ 1 [MOD d])
    (hb : 2 ^ s + d < 2 * n + 1) (t : ℕ) :
    (2 * n + 1) % d ≠ 2 ^ t % d := by
  have hh : 2 ^ t ≡ 2 ^ (t % s) [MOD d] := by
    calc
      2 ^ t = 2 ^ (t % s + s * (t / s)) := by rw [Nat.mod_add_div]
      _ = 2 ^ (t % s) * (2 ^ s) ^ (t / s) := by rw [pow_add, pow_mul]
      _ ≡ 2 ^ (t % s) * 1 ^ (t / s) [MOD d] := (hpow.pow _).mul_left _
      _ = 2 ^ (t % s) := by simp
  intro h
  have he : 2 * n + 1 ≡ 2 ^ (t % s) [MOD d] := Nat.ModEq.trans h hh
  by_cases hz : t % s = 0
  · rw [hz, pow_zero] at he
    exact noHit row hs hd hb (he.trans hpow.symm)
  · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mod_lt t hs).le
    exact noHit row (Nat.pos_of_ne_zero hz) hd (by omega) he

theorem mersenneAvoid {n s : ℕ} (row : RowAllPrime n) (hs : 0 < s)
    (hb : 2 ^ (s+1) ≤ 2 * n + 1) (t : ℕ) (ht : 2 ^ t ≤ 2 * n + 1) :
    Nat.gcd (2 ^ s - 1) ((2 * n + 1) - 2 ^ t) = 1 := by
  let d := Nat.gcd (2 ^ s - 1) (2 * n + 1 - 2 ^ t)
  have ha : d ∣ 2 ^ s - 1 := Nat.gcd_dvd_left _ _
  have hc : d ∣ 2 * n + 1 - 2 ^ t := Nat.gcd_dvd_right _ _
  have hp : 1 < (2:ℕ) ^ s := one_lt_pow₀ (by decide) (by omega)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos ha (by omega)
  have hdle : d ≤ 2 ^ s - 1 := Nat.le_of_dvd (by omega) ha
  change d = 1
  by_contra hne
  have hpow : 2 ^ s ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp.le).mpr ha).symm
  rw [pow_succ] at hb
  exact periodAvoid row (show 1 < d by omega) hs hpow (by omega) t
    ((Nat.modEq_iff_dvd' ht).mpr hc).symm

theorem topGap {n m : ℕ} (row : RowAllPrime n) (hm : 2 ^ m < 2 * n + 1)
    (hbig : 2 ≤ m) : m < 2 * n + 1 - 2 ^ m := by
  let p := 2 * n + 1 - 2 ^ m
  have hp : Nat.Prime p := row m (by omega) hm
  have hc : Nat.Coprime 2 p := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have h2 : 2 ∣ (2:ℕ) ^ m := dvd_pow_self 2 (by omega)
    unfold p
    omega
  by_contra! h
  change p ≤ m at h
  have hlt : 1 < p := hp.one_lt
  have hb : 2 ^ (p - 1 + 1) ≤ 2 * n + 1 := by
    apply le_trans _ hm.le
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e := mersenneAvoid row (s := p-1) (by omega) hb m hm.le
  have hd : p ∣ 2 ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide))).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp hc).symm
  have hdp := Nat.dvd_gcd hd (dvd_refl p)
  rw [show Nat.gcd (2 ^ (p - 1) - 1) p = 1 from e] at hdp
  exact hlt.ne' (Nat.eq_one_of_dvd_one hdp)

theorem hitFromOr {α : Type} (f : α → ℕ) (l : List α) (i : ℕ)
    (h : (l.foldr (fun x acc => f x ||| acc) 0).testBit i = true) :
    ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hb⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hb⟩

theorem shrinkMask {p mask r j : ℕ}
    (h : ((List.range r).foldl (fun v a => v ||| (v <<< (p * 2^a))) mask).testBit j = true) :
    ∃ i : ℕ, mask.testBit i = true ∧ j ≡ i [MOD p] := by
  induction r generalizing j with
  | zero => exact ⟨j, h, Nat.ModEq.refl _⟩
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨i, hi, he⟩ := ih h.2
      refine ⟨i, hi, Nat.ModEq.trans ?_ he⟩
      have hj : p * 2 ^ r ≤ j := h.1
      change j % p = (j - p * 2 ^ r) % p
      exact (congrArg (fun x => x % p) (Nat.sub_add_cancel hj).symm).trans
        (Nat.add_mul_mod_self_left _ _ _)

theorem noSeed {n base step j p u K : ℕ}
    (row : RowAllPrime n) (eqn : 2 * n + 1 = base + step * j)
    (hp : 1 < p) (hu : step * u ≡ 1 [MOD p]) (hb : 2 ^ K + p < base)
    {i : ℕ} (hij : j ≡ i [MOD p])
    (h : ((List.range K).foldr (fun k v =>
        2 ^ ((u * (2 ^ (k+1) + (p - base % p))) % p) ||| v) (0 : ℕ)).testBit i = true) :
    False := by
  obtain ⟨k, hkm, he⟩ := hitFromOr (fun k => 2 ^ ((u * (2 ^ (k+1) + (p - base % p))) % p))
    (List.range K) i h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
  have hk := List.mem_range.mp hkm
  have hs : 2 ^ (k+1) ≤ (2:ℕ) ^ K := Nat.pow_le_pow_right (by decide) hk
  apply noHit row (show 0 < k+1 by omega) hp (by omega)
  rw [eqn]
  have hj : j ≡ u * (2 ^ (k+1) + (p - base % p)) [MOD p] := hij.trans (by
    rw [← he]
    exact Nat.mod_modEq _ _)
  have hb0 : base + (p - base % p) ≡ 0 [MOD p] := by
    have hie := Nat.mod_lt base (by omega : 0 < p)
    exact ((Nat.mod_modEq base p).symm.add_right _).trans (by
      rw [Nat.add_sub_of_le hie.le]
      exact (dvd_refl p).modEq_zero_nat)
  calc
    base + step * j ≡ base + step * (u * (2 ^ (k+1) + (p - base % p))) [MOD p] :=
      (hj.mul_left _).add_left _
    _ = base + step * u * (2 ^ (k+1) + (p - base % p)) := by rw [mul_assoc]
    _ ≡ base + 1 * (2 ^ (k+1) + (p - base % p)) [MOD p] := (hu.mul_right _).add_left _
    _ = (base + (p - base % p)) + 2 ^ (k+1) := by rw [one_mul, add_comm (2 ^ _), add_assoc]
    _ ≡ 0 + 2 ^ (k+1) [MOD p] := hb0.add_right _
    _ = 2 ^ (k+1) := zero_add _

theorem sieve {base step W K : ℕ} (ps : List (ℕ × ℕ × ℕ))
    (valid : (ps.all fun a => decide (1 < a.1 ∧ (step * a.2.1) % a.1 = 1 ∧
      2 ^ K + a.1 < base)) = true)
    (cover : (ps.foldr (fun a b =>
      ((List.range a.2.2).foldl (fun v r => v ||| (v <<< (a.1 * 2^r)))
        ((List.range K).foldr (fun k v =>
          2 ^ ((a.2.1 * (2 ^ (k+1) + (a.1 - base % a.1))) % a.1) ||| v) (0 : ℕ))) ||| b)
      (0 : ℕ)) % 2 ^ W = 2 ^ W - 1) :
    ∀ n j : ℕ, j < W → 2 * n + 1 = base + step * j → RowAllPrime n → False := by
  intro n j hj he row
  have h := congrArg (fun x : ℕ => x.testBit j) cover
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hj,
    Bool.true_and] at h
  obtain ⟨a, ha, ht⟩ := hitFromOr (fun a : ℕ × ℕ × ℕ =>
      ((List.range a.2.2).foldl (fun v r => v ||| (v <<< (a.1 * 2^r)))
        ((List.range K).foldr (fun k v =>
          2 ^ ((a.2.1 * (2 ^ (k+1) + (a.1 - base % a.1))) % a.1) ||| v) (0 : ℕ)))) ps j h
  obtain ⟨i, hi, hji⟩ := shrinkMask ht
  obtain ⟨hp, hu, hb⟩ := of_decide_eq_true (List.all_eq_true.mp valid a ha)
  exact noSeed (u := a.2.1) (K := K) row he hp
    (hu.trans (Nat.mod_eq_of_lt hp).symm) hb hji hi

theorem forceFactor {n p : ℕ} (row : RowAllPrime n)
    (hp : 1 < p) (hbound : 2 ^ (p - 1) + p < 2 * n + 1)
    (hc : ((List.range (p - 1)).all fun i =>
      (List.range (p - 1)).any fun j => decide (2 ^ (j+1) % p = i+1)) = true) :
    p ∣ 2 * n + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have hr := Nat.mod_lt (2*n+1) (show 0 < p by omega)
  have hi : (2*n+1) % p - 1 ∈ List.range (p-1) := List.mem_range.mpr (by omega)
  obtain ⟨j, hj, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hi)
  have hj' := List.mem_range.mp hj
  have hjb : 2 ^ (j+1) ≤ (2:ℕ) ^ (p-1) := Nat.pow_le_pow_right (by decide) hj'
  have hev := of_decide_eq_true he
  exact noHit row (show 0 < j+1 by omega) hp (by omega) (by omega)

theorem classes {n D A B C : ℕ} (dv : D ∣ 2*n+1)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (table : ∀ i : Fin 14, (D*i.val)%2 = 1 →
      ((D*i.val)%7 = 3 ∨ (D*i.val)%7 = 5 ∨ (D*i.val)%7 = 6) →
      D*i.val ≡ A [MOD 14*D] ∨ D*i.val ≡ B [MOD 14*D] ∨ D*i.val ≡ C [MOD 14*D]) :
    (2*n+1) ≡ A [MOD 14*D] ∨ (2*n+1) ≡ B [MOD 14*D] ∨ (2*n+1) ≡ C [MOD 14*D] := by
  obtain ⟨u, hu⟩ := dv
  let i : Fin 14 := ⟨u % 14, Nat.mod_lt _ (by decide)⟩
  have e : D*i.val ≡ 2*n+1 [MOD 14*D] := by
    rw [hu, mul_comm 14 D]
    exact (Nat.mod_modEq u 14).mul_left' D
  have e2 := e.of_dvd (show 2 ∣ 14*D from dvd_mul_of_dvd_left (by decide) D)
  have e7 := e.of_dvd (show 7 ∣ 14*D from dvd_mul_of_dvd_left (by decide) D)
  change D*i.val % 2 = (2*n+1)%2 at e2
  change D*i.val % 7 = (2*n+1)%7 at e7
  rcases table i (by omega) (by omega) with h | h | h
  · exact Or.inl (e.symm.trans h)
  · exact Or.inr (Or.inl (e.symm.trans h))
  · exact Or.inr (Or.inr (e.symm.trans h))

theorem inBlock {n base step L H W : ℕ} (row : RowAllPrime n)
    (lo : L < 2*n+1) (hi : 2*n+1 ≤ H)
    (ap : ∀ n j : ℕ, j < W → 2*n+1 = base + step*j → RowAllPrime n → False)
    (start : base ≤ L + step) (stop : H < base + step * W)
    (he : 2*n+1 ≡ base [MOD step]) : False := by
  have hle : base ≤ 2*n+1 := by
    by_contra! h
    have hdiv := (Nat.modEq_iff_dvd' h.le).mp he
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp he.symm
  have hlt : j < W := by
    by_contra! hc
    have := Nat.mul_le_mul_left step hc
    omega
  exact ap n j hlt (by omega) row

-- Each block groups several certified progressions to limit parallel memory use.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch1 :
    (∀ n j : ℕ, j < 8 → 2 * n + 1 = 32175 + 30030 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 9 → 2 * n + 1 = 19305 + 30030 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 8 → 2 * n + 1 = 23595 + 30030 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 470 → 2 * n + 1 = 692835 + 570570 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 470 → 2 * n + 1 = 774345 + 570570 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 14)
      [(19,2,0), (29,2,0), (17,15,0)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 14)
      [(19,2,0), (29,2,0), (23,20,0)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 14)
      [(19,2,0), (29,2,0), (23,20,0)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 19)
      [(29,23,5), (37,21,4), (23,18,5), (17,16,5), (41,3,4), (47,14,4),
       (53,17,4), (59,31,3), (61,33,3)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 19)
      [(29,23,5), (37,21,4), (23,18,5), (17,16,5), (41,3,4), (47,14,4),
       (53,17,4), (59,31,3), (79,42,3)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch2 :
    (∀ n j : ℕ, j < 470 → 2 * n + 1 = 529815 + 570570 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 4136 → 2 * n + 1 = 284836695 + 16546530 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 4137 → 2 * n + 1 = 270653955 + 16546530 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 4137 → 2 * n + 1 = 280109115 + 16546530 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7356046 → 2 * n + 1 = 69312232275 + 612221610 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 19)
      [(29,23,5), (37,21,4), (23,18,5), (17,16,5), (41,3,4), (47,14,4),
       (53,17,4), (59,31,3), (67,33,3)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 28)
      [(37,2,7), (53,28,7), (47,41,7), (41,10,7), (23,3,8), (59,56,7),
       (17,7,8), (61,39,7), (67,15,6), (71,39,6), (79,75,6), (101,34,6),
       (103,90,6)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 28)
      [(37,2,7), (53,28,7), (47,41,7), (41,10,7), (23,3,8), (59,56,7),
       (17,7,8), (61,39,7), (67,15,6), (71,39,6), (83,23,6)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 28)
      [(37,2,7), (53,28,7), (47,41,7), (41,10,7), (23,3,8), (59,56,7),
       (17,7,8), (61,39,7), (67,15,6), (71,39,6), (79,75,6), (83,23,6),
       (103,90,6)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 36)
      [(53,38,18), (59,35,17), (61,6,17), (67,33,17), (71,26,17), (47,10,18),
       (41,18,18), (23,15,19), (17,8,19), (79,49,17), (83,41,17), (97,96,17),
       (101,91,17), (103,8,17), (107,38,17), (109,55,17), (43,7,18), (131,89,16),
       (137,8,16), (139,70,16), (113,65,16), (149,67,16), (157,10,16), (163,79,16),
       (167,164,16), (173,38,16), (179,155,16), (181,6,16), (191,152,16), (193,157,16),
       (197,186,16), (199,2,16), (211,78,16), (223,153,16), (277,85,15)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch3 :
    (∀ n j : ℕ, j < 7356047 → 2 * n + 1 = 68787470895 + 612221610 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7356047 → 2 * n + 1 = 69137311815 + 612221610 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 8744114 → 2 * n + 1 = 4503624213910965 + 32447745330 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 8744113 → 2 * n + 1 = 4503628849303155 + 32447745330 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 8744114 → 2 * n + 1 = 4503614943126585 + 32447745330 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 36)
      [(53,38,18), (59,35,17), (61,6,17), (67,33,17), (71,26,17), (47,10,18),
       (41,18,18), (23,15,19), (17,8,19), (79,49,17), (83,41,17), (97,96,17),
       (101,91,17), (103,8,17), (107,38,17), (109,55,17), (43,7,18), (131,89,16),
       (137,8,16), (139,70,16), (113,65,16), (149,67,16), (157,10,16), (163,79,16),
       (167,164,16), (173,38,16), (181,6,16), (191,152,16), (197,186,16), (199,2,16),
       (229,213,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 36)
      [(53,38,18), (59,35,17), (61,6,17), (67,33,17), (71,26,17), (47,10,18),
       (41,18,18), (23,15,19), (17,8,19), (79,49,17), (83,41,17), (97,96,17),
       (101,91,17), (103,8,17), (107,38,17), (109,55,17), (43,7,18), (131,89,16),
       (137,8,16), (139,70,16), (113,65,16), (149,67,16), (157,10,16), (163,79,16),
       (167,164,16), (173,38,16), (179,155,16), (191,152,16), (199,2,16), (227,225,15),
       (281,259,15), (311,108,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 52)
      [(59,4,18), (61,45,18), (67,12,17), (83,18,17), (101,97,17), (103,74,17),
       (97,86,17), (79,68,17), (71,38,17), (47,33,18), (41,22,18), (107,31,17),
       (23,12,19), (17,4,19), (131,61,17), (137,26,16), (139,80,16), (149,35,16),
       (173,66,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 52)
      [(59,4,18), (61,45,18), (67,12,17), (83,18,17), (101,97,17), (103,74,17),
       (97,86,17), (79,68,17), (71,38,17), (47,33,18), (41,22,18), (107,31,17),
       (23,12,19), (17,4,19), (131,61,17), (137,26,16), (139,80,16), (149,35,16),
       (109,36,17)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 52)
      [(59,4,18), (61,45,18), (67,12,17), (83,18,17), (101,97,17), (103,74,17),
       (97,86,17), (79,68,17), (71,38,17), (47,33,18), (41,22,18), (107,31,17),
       (23,12,19), (17,4,19), (131,61,17), (137,26,16), (139,80,16), (149,35,16),
       (157,15,16), (163,63,16)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch4 :
    (∀ n j : ℕ, j < 451674 → 2 * n + 1 = 288230927586323865 + 1914416974470 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 451673 → 2 * n + 1 = 288232021538880705 + 1914416974470 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 451674 → 2 * n + 1 = 288230380610045445 + 1914416974470 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 621976 → 2 * n + 1 = 1152988390290218625 + 116779435442670 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 621976 → 2 * n + 1 = 1153005073066710435 + 116779435442670 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 58)
      [(61,8,13), (67,32,13), (83,20,13), (101,53,13), (107,64,13), (103,3,13),
       (97,59,13), (79,44,13), (71,56,13), (47,38,14), (41,24,14), (17,9,15),
       (131,41,12), (163,95,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 58)
      [(61,8,13), (67,32,13), (83,20,13), (101,53,13), (107,64,13), (103,3,13),
       (97,59,13), (79,44,13), (71,56,13), (47,38,14), (41,24,14), (23,8,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 58)
      [(61,8,13), (67,32,13), (83,20,13), (101,53,13), (107,64,13), (103,3,13),
       (97,59,13), (79,44,13), (71,56,13), (47,38,14), (41,24,14), (17,9,15),
       (131,41,12), (139,138,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 60)
      [(67,17,14), (83,67,13), (101,82,13), (107,87,13), (103,22,13), (97,28,13),
       (79,59,13), (71,37,14), (47,43,14), (41,34,14), (23,22,15), (17,6,16),
       (131,20,13), (137,134,13), (139,41,13), (181,40,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 60)
      [(67,17,14), (83,67,13), (101,82,13), (107,87,13), (103,22,13), (97,28,13),
       (79,59,13), (71,37,14), (47,43,14), (41,34,14), (23,22,15), (17,6,16),
       (131,20,13), (137,134,13), (139,41,13), (179,166,12)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch5 :
    (∀ n j : ℕ, j < 621977 → 2 * n + 1 = 1152955024737235005 + 116779435442670 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 9647486 → 2 * n + 1 = 73791915948245418495 + 7824222174658890 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 9647486 → 2 * n + 1 = 73793033694270369765 + 7824222174658890 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 9647487 → 2 * n + 1 = 73789680456195515955 + 7824222174658890 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7329949 → 2 * n + 1 = 75558116181969030553515 + 649410440496687870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 60)
      [(67,17,14), (83,67,13), (101,82,13), (107,87,13), (103,22,13), (97,28,13),
       (79,59,13), (71,37,14), (47,43,14), (41,34,14), (23,22,15), (17,6,16),
       (131,20,13), (139,41,13), (167,91,12), (173,110,12), (109,18,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 66)
      [(83,1,17), (101,57,17), (107,54,17), (131,57,17), (103,28,17), (97,12,17),
       (79,28,17), (71,44,18), (47,28,18), (41,36,18), (137,2,17), (23,12,19),
       (139,67,17), (17,11,20), (149,138,16), (163,103,16), (167,121,16), (173,123,16),
       (179,104,16), (181,6,16), (191,35,16), (193,179,16), (227,49,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 66)
      [(83,1,17), (101,57,17), (107,54,17), (131,57,17), (103,28,17), (97,12,17),
       (79,28,17), (71,44,18), (47,28,18), (41,36,18), (137,2,17), (23,12,19),
       (139,67,17), (17,11,20), (149,138,16), (163,103,16), (167,121,16), (173,123,16),
       (179,104,16), (181,6,16), (191,35,16), (193,179,16), (197,136,16), (157,24,16),
       (43,23,18), (229,26,16), (263,251,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 66)
      [(83,1,17), (101,57,17), (107,54,17), (131,57,17), (103,28,17), (97,12,17),
       (79,28,17), (71,44,18), (47,28,18), (41,36,18), (137,2,17), (23,12,19),
       (139,67,17), (17,11,20), (149,138,16), (163,103,16), (167,121,16), (173,123,16),
       (179,104,16), (181,6,16), (191,35,16), (197,136,16), (199,91,16), (157,24,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (137,71,16),
       (103,81,17), (97,13,17), (79,7,17), (71,51,17), (47,6,18), (41,36,18),
       (23,14,19), (17,3,19), (163,123,16), (167,92,16), (173,39,16), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16), (197,23,16)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch6 :
    (∀ n j : ℕ, j < 116348 → 2 * n + 1 = 75558217896857301119085 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 349045 → 2 * n + 1 = 75558319611745571684655 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 814439 → 2 * n + 1 = 75557873631081616127925 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 1745226 → 2 * n + 1 = 75558280490634698390205 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 3606800 → 2 * n + 1 = 75558444799300366226895 + 649410440496687870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 76)
      [(101,81,11), (107,78,11), (131,7,10), (139,41,10), (149,25,10), (137,71,10),
       (103,81,11), (97,13,11), (79,7,11), (71,51,11), (47,6,12), (41,36,12),
       (23,14,13), (17,3,13), (167,92,10), (173,39,10)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,12), (107,78,12), (131,7,12), (139,41,12), (149,25,12), (137,71,12),
       (103,81,12), (97,13,12), (79,7,13), (71,51,13), (47,6,13), (41,36,14),
       (23,14,14), (17,3,15), (163,123,12), (167,92,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,13), (107,78,13), (131,7,13), (139,41,13), (149,25,13), (137,71,13),
       (103,81,13), (97,13,14), (79,7,14), (71,51,14), (47,6,15), (41,36,15),
       (23,14,16), (17,3,16), (163,123,13), (167,92,13), (179,163,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,15), (107,78,14), (131,7,14), (139,41,14), (149,25,14), (137,71,14),
       (103,81,15), (97,13,15), (79,7,15), (71,51,15), (47,6,16), (41,36,16),
       (23,14,17), (17,3,17), (163,123,14), (167,92,14), (173,39,14), (179,163,14),
       (191,150,14)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,16), (107,78,16), (131,7,15), (139,41,15), (149,25,15), (137,71,15),
       (103,81,16), (97,13,16), (79,7,16), (71,51,16), (47,6,17), (41,36,17),
       (23,14,18), (17,3,18), (163,123,15), (167,92,15), (173,39,15), (179,163,15),
       (181,144,15), (191,150,15), (193,144,15), (199,97,15)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch7 :
    (∀ n j : ℕ, j < 7329949 → 2 * n + 1 = 75558124006191205212405 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7329949 → 2 * n + 1 = 75558023409048959598105 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 116348 → 2 * n + 1 = 75558125123937230163675 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 349045 → 2 * n + 1 = 75558226838825500729245 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 814438 → 2 * n + 1 = 75558430268602041860385 + 649410440496687870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 76)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (137,71,16),
       (103,81,17), (97,13,17), (79,7,17), (71,51,17), (47,6,18), (41,36,18),
       (23,14,19), (17,3,19), (163,123,16), (167,92,16), (173,39,16), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16), (197,23,16), (211,96,16), (229,210,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (137,71,16),
       (103,81,17), (97,13,17), (79,7,17), (71,51,17), (47,6,18), (41,36,18),
       (23,14,19), (17,3,19), (163,123,16), (167,92,16), (173,39,16), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16), (199,97,16), (109,9,17)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,11), (107,78,11), (131,7,10), (139,41,10), (149,25,10), (137,71,10),
       (103,81,11), (97,13,11), (79,7,11), (71,51,11), (47,6,12), (41,36,12),
       (23,14,13), (17,3,13), (163,123,10), (173,39,10)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,12), (107,78,12), (131,7,12), (139,41,12), (149,25,12), (137,71,12),
       (103,81,12), (97,13,12), (79,7,13), (71,51,13), (47,6,13), (41,36,14),
       (23,14,14), (17,3,15), (163,123,12), (167,92,12), (173,39,11)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,13), (107,78,13), (131,7,13), (139,41,13), (149,25,13), (137,71,13),
       (103,81,13), (97,13,14), (79,7,14), (71,51,14), (47,6,15), (41,36,15),
       (23,14,16), (17,3,16), (163,123,13), (167,92,13), (173,39,13), (191,150,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch8 :
    (∀ n j : ℕ, j < 1745226 → 2 * n + 1 = 75558187717714627434795 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 3606800 → 2 * n + 1 = 75558352026380295271485 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7329949 → 2 * n + 1 = 75558031233271134256995 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7329949 → 2 * n + 1 = 75558301727809172464335 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 116348 → 2 * n + 1 = 75558403442697443029905 + 649410440496687870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 76)
      [(101,81,15), (107,78,14), (131,7,14), (139,41,14), (149,25,14), (137,71,14),
       (103,81,15), (97,13,15), (79,7,15), (71,51,15), (47,6,16), (41,36,16),
       (23,14,17), (17,3,17), (163,123,14), (167,92,14), (173,39,14), (181,144,14)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,16), (107,78,16), (131,7,15), (139,41,15), (149,25,15), (137,71,15),
       (103,81,16), (97,13,16), (79,7,16), (71,51,16), (47,6,17), (41,36,17),
       (23,14,18), (17,3,18), (163,123,15), (167,92,15), (173,39,15), (179,163,15),
       (181,144,15), (191,150,15), (199,97,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (137,71,16),
       (103,81,17), (97,13,17), (79,7,17), (71,51,17), (47,6,18), (41,36,18),
       (23,14,19), (17,3,19), (163,123,16), (167,92,16), (173,39,16), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16), (197,23,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (137,71,16),
       (103,81,17), (97,13,17), (79,7,17), (71,51,17), (47,6,18), (41,36,18),
       (23,14,19), (17,3,19), (163,123,16), (167,92,16), (173,39,16), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16), (199,97,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,11), (107,78,11), (131,7,10), (139,41,10), (149,25,10), (137,71,10),
       (103,81,11), (97,13,11), (79,7,11), (71,51,11), (47,6,12), (41,36,12),
       (23,14,13), (17,3,13), (163,123,10), (181,144,10), (193,144,10)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch9 :
    (∀ n j : ℕ, j < 349045 → 2 * n + 1 = 75558505157585713595475 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 814439 → 2 * n + 1 = 75558059176921758038745 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 1745226 → 2 * n + 1 = 75558466036474840301025 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 3606801 → 2 * n + 1 = 75557980934700011449845 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7329949 → 2 * n + 1 = 75558309552031347123225 + 649410440496687870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 76)
      [(101,81,12), (107,78,12), (131,7,12), (139,41,12), (149,25,12), (137,71,12),
       (103,81,12), (97,13,12), (79,7,13), (71,51,13), (47,6,13), (41,36,14),
       (23,14,14), (17,3,15), (163,123,12), (167,92,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,13), (107,78,13), (131,7,13), (139,41,13), (149,25,13), (137,71,13),
       (103,81,13), (97,13,14), (79,7,14), (71,51,14), (47,6,15), (41,36,15),
       (23,14,16), (17,3,16), (163,123,13), (167,92,13), (173,39,13), (179,163,13),
       (181,144,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,15), (107,78,14), (131,7,14), (139,41,14), (149,25,14), (137,71,14),
       (103,81,15), (97,13,15), (79,7,15), (71,51,15), (47,6,16), (41,36,16),
       (23,14,17), (17,3,17), (163,123,14), (167,92,14), (173,39,14), (179,163,14),
       (181,144,14), (193,144,14), (239,101,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,16), (107,78,16), (131,7,15), (139,41,15), (149,25,15), (137,71,15),
       (103,81,16), (97,13,16), (79,7,16), (71,51,16), (47,6,17), (41,36,17),
       (23,14,18), (17,3,18), (163,123,15), (167,92,15), (173,39,15), (179,163,15),
       (181,144,15), (191,150,15), (193,144,15), (197,23,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 76)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (137,71,16),
       (103,81,17), (97,13,17), (79,7,17), (71,51,17), (47,6,18), (41,36,18),
       (23,14,19), (17,3,19), (163,123,16), (167,92,16), (173,39,16), (179,163,16),
       (181,144,16), (229,210,15)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch10 :
    (∀ n j : ℕ, j < 7446297 → 2 * n + 1 = 4835703710636065928482965 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7446298 → 2 * n + 1 = 4835703432317305715616735 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7446298 → 2 * n + 1 = 4835703525090225786572145 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7900000 → 2 * n + 1 = 9671406725475231324800355 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 6992595 → 2 * n + 1 = 14801749205399065497800355 + 649410440496687870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 82)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17), (167,92,16),
       (47,6,18), (41,36,18), (23,14,19), (173,39,16), (17,3,19), (179,163,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 82)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17), (167,92,16),
       (47,6,18), (41,36,18), (23,14,19), (173,39,16), (17,3,19), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 82)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17), (167,92,16),
       (47,6,18), (41,36,18), (23,14,19), (173,39,16), (17,3,19), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16), (229,210,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 83)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (167,92,16), (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17),
       (47,6,18), (41,36,18), (173,39,16), (23,14,19), (17,3,19), (179,163,16),
       (181,144,16), (191,150,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 83)
      [(101,81,17), (107,78,16), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (167,92,16), (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17),
       (47,6,18), (41,36,18), (173,39,16), (23,14,19), (17,3,19), (179,163,16),
       (181,144,16), (199,97,16)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch11 :
    (∀ n j : ℕ, j < 7900000 → 2 * n + 1 = 9671407096566911608621995 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 6992594 → 2 * n + 1 = 14801749576490745781621995 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 7900000 → 2 * n + 1 = 9671407189339831679577405 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 6992594 → 2 * n + 1 = 14801749669263665852577405 + 649410440496687870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342845225675586951828635 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 83)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (167,92,16), (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17),
       (47,6,18), (41,36,18), (173,39,16), (23,14,19), (17,3,19), (179,163,16),
       (181,144,16), (191,150,16), (193,144,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 83)
      [(101,81,17), (107,78,16), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (167,92,16), (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17),
       (47,6,18), (41,36,18), (173,39,16), (23,14,19), (17,3,19), (179,163,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 83)
      [(101,81,17), (107,78,17), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (167,92,16), (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17),
       (47,6,18), (41,36,18), (173,39,16), (23,14,19), (17,3,19), (179,163,16),
       (181,144,16), (197,23,16), (211,96,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 83)
      [(101,81,17), (107,78,16), (131,7,16), (139,41,16), (149,25,16), (163,123,16),
       (167,92,16), (137,71,16), (103,81,17), (97,13,17), (79,7,17), (71,51,17),
       (47,6,18), (41,36,18), (173,39,16), (23,14,19), (17,3,19), (179,163,16),
       (181,144,16), (199,97,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch12 :
    (∀ n j : ℕ, j < 294903 → 2 * n + 1 = 19342827042183253044568275 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342874449145409302782785 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342838082160741488262065 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342830938645896024695495 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342816651616205097562355 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,12), (131,74,12), (139,105,12), (149,15,11), (163,69,11), (167,115,11),
       (137,116,12), (103,11,12), (97,76,12), (79,47,12), (71,23,13), (47,21,13),
       (41,17,13), (173,122,11), (23,22,14), (17,14,15)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (197,88,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (181,143,13), (211,49,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch13 :
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342853668011313408770945 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342862110347039865713255 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342813404564002614123005 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342847173906908441892245 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342849122138229931955855 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (193,32,13), (199,131,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch14 :
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342853018600872912083075 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342860811526158872337515 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342876397376730792846395 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342841978623384468389285 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342838731571181984949935 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (193,32,13),
       (227,153,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch15 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342832237466777018071235 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342835855610659785332225 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 294903 → 2 * n + 1 = 19342817672118325878071865 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342865079080482136286375 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342828712095814321765655 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (181,143,13), (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,12), (131,74,12), (139,105,12), (149,15,11), (163,69,11), (167,115,11),
       (137,116,12), (103,11,12), (97,76,12), (79,47,12), (71,23,13), (47,21,13),
       (41,17,13), (173,122,11), (23,22,14)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (181,143,13), (211,49,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (193,32,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch16 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342821568580968858199085 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342872872005768096540815 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342844297946386242274535 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342852740282112699216845 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342869624953565613101465 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13),
       (197,88,13), (211,49,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13),
       (211,49,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch17 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342837803841981275395835 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342839752073302765459445 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342843648535945745586665 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342851441461231705841105 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342867027311803626349985 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13),
       (193,32,13), (227,153,12)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (197,88,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch18 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342832608558457301892875 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342829361506254818453525 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342822867401849851574825 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342817115480805452339405 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 294903 → 2 * n + 1 = 19342864522442961710553915 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (193,32,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,12), (131,74,12), (139,105,12), (149,15,11), (163,69,11), (167,115,11),
       (137,116,12), (103,11,12), (97,76,12), (79,47,12), (71,23,13), (47,21,13),
       (41,17,13), (173,122,11), (23,22,14), (17,14,15), (179,92,11)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch19 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342846338950627803293555 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342875562420450154247705 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342868418905604690681135 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342854131875913763547995 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342825557816531909281715 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13), (193,32,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13),
       (197,88,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (199,131,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (193,32,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch20 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342834000152258366224025 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342850884823711280108645 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342819063712126942403015 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342821011943448432466625 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342824908406091412593845 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (193,32,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (193,32,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (199,131,13)]
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem batch21 :
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342832701331377372848285 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342848287181949293357165 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884709 → 2 * n + 1 = 19342813868428602968900055 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342876211830890650935575 + 65590454490165474870 * j → RowAllPrime n → False) ∧
    (∀ n j : ℕ, j < 884708 → 2 * n + 1 = 19342869717726485684056875 + 65590454490165474870 * j → RowAllPrime n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (181,143,13),
       (191,62,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (181,143,13)]
      (by decide +kernel) (by decide +kernel)
  · exact sieve (K := 84)
      [(107,94,14), (131,74,13), (139,105,13), (149,15,13), (163,69,13), (167,115,13),
       (137,116,13), (103,11,14), (97,76,14), (79,47,14), (71,23,14), (47,21,15),
       (41,17,15), (173,122,13), (23,22,16), (17,14,16), (179,92,13), (191,62,13),
       (193,32,13)]
      (by decide +kernel) (by decide +kernel)

theorem band19 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^12 + 13 < 2*n+1 ∧ 2145 ∣ 2*n+1) :
    2^18 + 19 < 2*n+1 ∧ 40755 ∣ 2*n+1 := by
  have high : 2^18 + 19 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 32175) (B := 19305) (C := 23595) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch1.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch1.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch1.2.2.1 (by decide) (by decide) e
  have hp : 19 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 2145 19 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem band29 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^18 + 19 < 2*n+1 ∧ 40755 ∣ 2*n+1) :
    2^28 + 29 < 2*n+1 ∧ 1181895 ∣ 2*n+1 := by
  have high : 2^28 + 29 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 692835) (B := 774345) (C := 529815) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch1.2.2.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch1.2.2.2.2 (by decide) (by decide) e
    · exact inBlock row h.1 low batch2.1 (by decide) (by decide) e
  have hp : 29 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 40755 29 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem band37 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^28 + 29 < 2*n+1 ∧ 1181895 ∣ 2*n+1) :
    2^36 + 37 < 2*n+1 ∧ 43730115 ∣ 2*n+1 := by
  have high : 2^36 + 37 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 284836695) (B := 270653955) (C := 280109115) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch2.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch2.2.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch2.2.2.2.1 (by decide) (by decide) e
  have hp : 37 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 1181895 37 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem band53 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^36 + 37 < 2*n+1 ∧ 43730115 ∣ 2*n+1) :
    2^52 + 53 < 2*n+1 ∧ 2317696095 ∣ 2*n+1 := by
  have high : 2^52 + 53 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 69312232275) (B := 68787470895) (C := 69137311815) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch2.2.2.2.2 (by decide) (by decide) e
    · exact inBlock row h.1 low batch3.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch3.2.1 (by decide) (by decide) e
  have hp : 53 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 43730115 53 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem band59 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^52 + 53 < 2*n+1 ∧ 2317696095 ∣ 2*n+1) :
    2^58 + 59 < 2*n+1 ∧ 136744069605 ∣ 2*n+1 := by
  have high : 2^58 + 59 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 4503624213910965) (B := 4503628849303155) (C := 4503614943126585) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch3.2.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch3.2.2.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch3.2.2.2.2 (by decide) (by decide) e
  have hp : 59 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 2317696095 59 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem band61 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^58 + 59 < 2*n+1 ∧ 136744069605 ∣ 2*n+1) :
    2^60 + 61 < 2*n+1 ∧ 8341388245905 ∣ 2*n+1 := by
  have high : 2^60 + 61 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 288230927586323865) (B := 288232021538880705) (C := 288230380610045445) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch4.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch4.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch4.2.2.1 (by decide) (by decide) e
  have hp : 61 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 136744069605 61 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem band67 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^60 + 61 < 2*n+1 ∧ 8341388245905 ∣ 2*n+1) :
    2^66 + 67 < 2*n+1 ∧ 558873012475635 ∣ 2*n+1 := by
  have high : 2^66 + 67 < 2*n+1 := by
    by_contra! low
    rcases classes (A := 1152988390290218625) (B := 1153005073066710435) (C := 1152955024737235005) h.2 h7
      (by decide +kernel) with e | e | e
    · exact inBlock row h.1 low batch4.2.2.2.1 (by decide) (by decide) e
    · exact inBlock row h.1 low batch4.2.2.2.2 (by decide) (by decide) e
    · exact inBlock row h.1 low batch5.1 (by decide) (by decide) e
  have hp : 67 ∣ 2*n+1 := forceFactor row (by decide) high (by decide +kernel)
  exact ⟨high, (show Nat.Coprime 8341388245905 67 by decide).mul_dvd_of_dvd_of_dvd h.2 hp⟩

theorem lastClasses {n p K : ℕ} (row : RowAllPrime n) (hp : 1 < p)
    (hbound : 2 ^ K + p < 2*n+1)
    (hc : ((List.range (p - 1)).all fun i =>
      (List.range (p - 1)).any fun j => decide (2 ^ (j+1) % p = i+1)) = true) :
    (2*n+1) % p = 0 ∨
    ∃ k : ℕ, K < k ∧ k ≤ p-1 ∧ 2*n+1 ≤ 2^k + p ∧ 2*n+1 ≡ 2^k [MOD p] := by
  by_cases h : (2*n+1) % p = 0
  · exact Or.inl h
  right
  have hr := Nat.mod_lt (2*n+1) (show 0 < p by omega)
  have hi : (2*n+1) % p - 1 ∈ List.range (p-1) := List.mem_range.mpr (by omega)
  obtain ⟨j, hj, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hi)
  have hev := of_decide_eq_true he
  have hm : (2*n+1) % p = 2 ^ (j+1) % p := by omega
  have hmax : 2*n+1 ≤ 2^(j+1)+p := le_of_not_gt fun hle =>
    noHit row (Nat.succ_pos j) hp hle hm
  refine ⟨j+1, ?_, List.mem_range.mp hj, hmax, hm⟩
  by_contra! lt
  have hlt := Nat.pow_le_pow_right (show 0 < 2 by decide) lt
  omega

theorem joinClasses {n A B step p r : ℕ}
    (h1 : 2*n+1 ≡ A [MOD step]) (h2 : 2*n+1 ≡ r [MOD p])
    (cop : Nat.Coprime step p)
    (e1 : A ≡ B [MOD step]) (e2 : r ≡ B [MOD p]) :
    2*n+1 ≡ B [MOD step*p] :=
  (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h1.trans e1, h2.trans e2⟩

theorem band76 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^66 + 67 < 2*n+1 ∧ 558873012475635 ∣ 2*n+1) :
    2^76 + 83 < 2*n+1 := by
  by_contra! low
  rcases classes (A := 73791915948245418495) (B := 73793033694270369765) (C := 73789680456195515955) h.2 h7
    (by decide +kernel) with e | e | e
  · exact inBlock row h.1 low batch5.2.1 (by decide) (by decide) e
  · exact inBlock row h.1 low batch5.2.2.1 (by decide) (by decide) e
  · exact inBlock row h.1 low batch5.2.2.2.1 (by decide) (by decide) e

set_option maxHeartbeats 1000000 in
theorem finish73791915948245418495 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^76 + 83 < 2*n+1)
    (he : 2*n+1 ≡ 73791915948245418495 [MOD 7824222174658890]) :
    2^82 + 83 < 2*n+1 ∧ 83 ∣ 2*n+1 := by
  have cop : Nat.Coprime 7824222174658890 83 := by decide
  rcases lastClasses row (by decide : 1 < 83) lo (by decide +kernel)
    with z | ⟨k, k1, k2, hi, eqn⟩
  · refine ⟨?_, Nat.dvd_of_mod_eq_zero z⟩
    by_contra! hi
    have e0 : 2*n+1 ≡ 0 [MOD 83] := z.trans (by decide)
    exact inBlock row lo hi batch5.2.2.2.2 (by decide) (by decide)
      (joinClasses he e0 cop (by decide) (by decide))
  · interval_cases k
    · exact (inBlock row lo hi batch6.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch6.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch6.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch6.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch6.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch7.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim

set_option maxHeartbeats 1000000 in
theorem finish73793033694270369765 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^76 + 83 < 2*n+1)
    (he : 2*n+1 ≡ 73793033694270369765 [MOD 7824222174658890]) :
    2^82 + 83 < 2*n+1 ∧ 83 ∣ 2*n+1 := by
  have cop : Nat.Coprime 7824222174658890 83 := by decide
  rcases lastClasses row (by decide : 1 < 83) lo (by decide +kernel)
    with z | ⟨k, k1, k2, hi, eqn⟩
  · refine ⟨?_, Nat.dvd_of_mod_eq_zero z⟩
    by_contra! hi
    have e0 : 2*n+1 ≡ 0 [MOD 83] := z.trans (by decide)
    exact inBlock row lo hi batch7.2.1 (by decide) (by decide)
      (joinClasses he e0 cop (by decide) (by decide))
  · interval_cases k
    · exact (inBlock row lo hi batch7.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch7.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch7.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch8.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch8.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch8.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim

set_option maxHeartbeats 1000000 in
theorem finish73789680456195515955 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^76 + 83 < 2*n+1)
    (he : 2*n+1 ≡ 73789680456195515955 [MOD 7824222174658890]) :
    2^82 + 83 < 2*n+1 ∧ 83 ∣ 2*n+1 := by
  have cop : Nat.Coprime 7824222174658890 83 := by decide
  rcases lastClasses row (by decide : 1 < 83) lo (by decide +kernel)
    with z | ⟨k, k1, k2, hi, eqn⟩
  · refine ⟨?_, Nat.dvd_of_mod_eq_zero z⟩
    by_contra! hi
    have e0 : 2*n+1 ≡ 0 [MOD 83] := z.trans (by decide)
    exact inBlock row lo hi batch8.2.2.2.1 (by decide) (by decide)
      (joinClasses he e0 cop (by decide) (by decide))
  · interval_cases k
    · exact (inBlock row lo hi batch8.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch9.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch9.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch9.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch9.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim
    · exact (inBlock row lo hi batch9.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))).elim

theorem band83 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h : 2^66 + 67 < 2*n+1 ∧ 558873012475635 ∣ 2*n+1) :
    2^82 + 83 < 2*n+1 ∧ 46386460035477705 ∣ 2*n+1 := by
  have lo := band76 row h7 h
  have hp : 2^82 + 83 < 2*n+1 ∧ 83 ∣ 2*n+1 := by
    rcases classes (A := 73791915948245418495) (B := 73793033694270369765) (C := 73789680456195515955) h.2 h7
      (by decide +kernel) with e | e | e
    · exact finish73791915948245418495 row lo e
    · exact finish73793033694270369765 row lo e
    · exact finish73789680456195515955 row lo e
  exact ⟨hp.1, (show Nat.Coprime 558873012475635 83 by decide).mul_dvd_of_dvd_of_dvd h.2 hp.2⟩

theorem range4835703710636065928482965 {n : ℕ} (row : RowAllPrime n) (lo : 2^82 + 83 < 2*n+1)
    (hi : 2^83 + 83 ≥ 2*n+1) (e : 2*n+1 ≡ 4835703710636065928482965 [MOD 649410440496687870]) : False := by
  exact inBlock row lo hi batch10.1 (by decide) (by decide) e

theorem range4835703432317305715616735 {n : ℕ} (row : RowAllPrime n) (lo : 2^82 + 83 < 2*n+1)
    (hi : 2^83 + 83 ≥ 2*n+1) (e : 2*n+1 ≡ 4835703432317305715616735 [MOD 649410440496687870]) : False := by
  exact inBlock row lo hi batch10.2.1 (by decide) (by decide) e

theorem range4835703525090225786572145 {n : ℕ} (row : RowAllPrime n) (lo : 2^82 + 83 < 2*n+1)
    (hi : 2^83 + 83 ≥ 2*n+1) (e : 2*n+1 ≡ 4835703525090225786572145 [MOD 649410440496687870]) : False := by
  exact inBlock row lo hi batch10.2.2.1 (by decide) (by decide) e

theorem through83 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (dv : 46386460035477705 ∣ 2*n+1) (lo : 2^82 + 83 < 2*n+1) :
    2^83 + 83 < 2*n+1 := by
  by_contra! hi
  rcases classes (A := 4835703710636065928482965) (B := 4835703432317305715616735) (C := 4835703525090225786572145) dv h7
    (by decide +kernel) with e | e | e
  · exact range4835703710636065928482965 row lo hi e
  · exact range4835703432317305715616735 row lo hi e
  · exact range4835703525090225786572145 row lo hi e

theorem range9671406725475231324800355 {n : ℕ} (row : RowAllPrime n) (lo : 2^83 + 83 < 2*n+1)
    (hi : 2^84 + 101 ≥ 2*n+1) (e : 2*n+1 ≡ 9671406725475231324800355 [MOD 649410440496687870]) : False := by
  by_cases h0 : 2*n+1 ≤ 14801749205399065497800354
  · exact inBlock row lo h0 batch10.2.2.2.1 (by decide) (by decide) e
  exact inBlock row (lt_of_not_ge h0) hi batch10.2.2.2.2 (by decide) (by decide) (e.trans (by decide : 9671406725475231324800355 ≡ 14801749205399065497800355 [MOD 649410440496687870]))

theorem range9671407096566911608621995 {n : ℕ} (row : RowAllPrime n) (lo : 2^83 + 83 < 2*n+1)
    (hi : 2^84 + 101 ≥ 2*n+1) (e : 2*n+1 ≡ 9671407096566911608621995 [MOD 649410440496687870]) : False := by
  by_cases h0 : 2*n+1 ≤ 14801749576490745781621994
  · exact inBlock row lo h0 batch11.1 (by decide) (by decide) e
  exact inBlock row (lt_of_not_ge h0) hi batch11.2.1 (by decide) (by decide) (e.trans (by decide : 9671407096566911608621995 ≡ 14801749576490745781621995 [MOD 649410440496687870]))

theorem range9671407189339831679577405 {n : ℕ} (row : RowAllPrime n) (lo : 2^83 + 83 < 2*n+1)
    (hi : 2^84 + 101 ≥ 2*n+1) (e : 2*n+1 ≡ 9671407189339831679577405 [MOD 649410440496687870]) : False := by
  by_cases h0 : 2*n+1 ≤ 14801749669263665852577404
  · exact inBlock row lo h0 batch11.2.2.1 (by decide) (by decide) e
  exact inBlock row (lt_of_not_ge h0) hi batch11.2.2.2.1 (by decide) (by decide) (e.trans (by decide : 9671407189339831679577405 ≡ 14801749669263665852577405 [MOD 649410440496687870]))

theorem through84 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (dv : 46386460035477705 ∣ 2*n+1) (lo : 2^83 + 83 < 2*n+1) :
    2^84 + 101 < 2*n+1 := by
  by_contra! hi
  rcases classes (A := 9671406725475231324800355) (B := 9671407096566911608621995) (C := 9671407189339831679577405) dv h7
    (by decide +kernel) with e | e | e
  · exact range9671406725475231324800355 row lo hi e
  · exact range9671407096566911608621995 row lo hi e
  · exact range9671407189339831679577405 row lo hi e

set_option maxHeartbeats 1500000 in
theorem last19342813404564002614123005 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^84 + 101 < 2*n+1) (hi : 2*n+1 ≤ 2^86+86)
    (he : 2*n+1 ≡ 19342813404564002614123005 [MOD 649410440496687870]) : False := by
  have cop : Nat.Coprime 649410440496687870 101 := by decide
  rcases lastClasses row (by decide : 1 < 101) lo (by decide +kernel)
    with z | ⟨k, k1, k2, cut, eqn⟩
  · have e0 : 2*n+1 ≡ 0 [MOD 101] := z.trans (by decide)
    exact inBlock row lo hi batch11.2.2.2.2 (by decide) (by decide)
      (joinClasses he e0 cop (by decide) (by decide))
  · interval_cases k
    · exact inBlock row lo cut batch12.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch12.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch12.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch12.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch12.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch13.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch13.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch13.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch13.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch13.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch14.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch14.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch14.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch14.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch14.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch15.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))

set_option maxHeartbeats 1500000 in
theorem last19342813126245242401256775 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^84 + 101 < 2*n+1) (hi : 2*n+1 ≤ 2^86+86)
    (he : 2*n+1 ≡ 19342813126245242401256775 [MOD 649410440496687870]) : False := by
  have cop : Nat.Coprime 649410440496687870 101 := by decide
  rcases lastClasses row (by decide : 1 < 101) lo (by decide +kernel)
    with z | ⟨k, k1, k2, cut, eqn⟩
  · have e0 : 2*n+1 ≡ 0 [MOD 101] := z.trans (by decide)
    exact inBlock row lo hi batch15.2.1 (by decide) (by decide)
      (joinClasses he e0 cop (by decide) (by decide))
  · interval_cases k
    · exact inBlock row lo cut batch15.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch15.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch15.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch16.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch16.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch16.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch16.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch16.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch17.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch17.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch17.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch17.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch17.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch18.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch18.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch18.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))

set_option maxHeartbeats 1500000 in
theorem last19342813219018162472212185 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^84 + 101 < 2*n+1) (hi : 2*n+1 ≤ 2^86+86)
    (he : 2*n+1 ≡ 19342813219018162472212185 [MOD 649410440496687870]) : False := by
  have cop : Nat.Coprime 649410440496687870 101 := by decide
  rcases lastClasses row (by decide : 1 < 101) lo (by decide +kernel)
    with z | ⟨k, k1, k2, cut, eqn⟩
  · have e0 : 2*n+1 ≡ 0 [MOD 101] := z.trans (by decide)
    exact inBlock row lo hi batch18.2.2.2.1 (by decide) (by decide)
      (joinClasses he e0 cop (by decide) (by decide))
  · interval_cases k
    · exact inBlock row lo cut batch18.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch19.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch19.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch19.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch19.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch19.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch20.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch20.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch20.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch20.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch20.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch21.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch21.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch21.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch21.2.2.2.1 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))
    · exact inBlock row lo hi batch21.2.2.2.2 (by decide) (by decide)
        (joinClasses he eqn cop (by decide) (by decide))

theorem through86 {n : ℕ} (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (dv : 46386460035477705 ∣ 2*n+1) (lo : 2^84 + 101 < 2*n+1) :
    2^86 + 86 < 2*n+1 := by
  by_contra! hi
  rcases classes (A := 19342813404564002614123005) (B := 19342813126245242401256775) (C := 19342813219018162472212185) dv h7
    (by decide +kernel) with e | e | e
  · exact last19342813404564002614123005 row lo hi e
  · exact last19342813126245242401256775 row lo hi e
  · exact last19342813219018162472212185 row lo hi e

set_option maxHeartbeats 800000 in
theorem past82 {n : ℕ} (hn : 2055 ≤ n) (row : RowAllPrime n)
    (h15 : (2*n+1)%15 = 0)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6)
    (h11 : (2*n+1)%11 = 0) (h13 : (2*n+1)%13 = 0) :
    2^82 + 83 < 2*n+1 ∧ 46386460035477705 ∣ 2*n+1 := by
  have h165 := (show Nat.Coprime 15 11 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero h15) (Nat.dvd_of_mod_eq_zero h11)
  have h2145 : 2145 ∣ 2*n+1 := (show Nat.Coprime 165 13 by decide).mul_dvd_of_dvd_of_dvd
    h165 (Nat.dvd_of_mod_eq_zero h13)
  have h19 := band19 row h7 ⟨by norm_num; linarith only [hn], h2145⟩
  have h29 := band29 row h7 h19
  have h37 := band37 row h7 h29
  have h53 := band53 row h7 h37
  have h59 := band59 row h7 h53
  have h61 := band61 row h7 h59
  have h67 := band67 row h7 h61
  exact band83 row h7 h67

/-- Each period up to m² has at most 2m prime divisors large enough to be
    a nonfinal entry in the dyadic block. -/
theorem fewLarge {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m^2) :
    (((2 ^ s - 1 : ℕ).primeFactors).filter fun p => 2 ^ (m-1) < p).card ≤ 2*m := by
  let A := (2 ^ s - 1 : ℕ).primeFactors
  let B := A.filter fun p => 2 ^ (m-1) < p
  have sub : B ⊆ A := Finset.filter_subset _ _
  by_cases hz : s = 0
  · subst s
    simp
  have hupper : (∏ p ∈ B, p) < 2 ^ s := by
    have hp : 1 < (2:ℕ)^s := one_lt_pow₀ (by decide) hz
    have hd : (∏ p ∈ B, p) ∣ 2 ^ s - 1 :=
      dvd_trans (Finset.prod_dvd_prod_of_subset B A (fun p => p) sub) (Nat.prod_primeFactors_dvd _)
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) (by omega)
  have hlow : (2^(m-1))^B.card ≤ ∏ p ∈ B, p :=
    Finset.pow_card_le_prod B (fun p => p) _ fun p hp => (Finset.mem_filter.mp hp).2.le
  rw [← pow_mul] at hlow
  have hsize := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (lt_of_le_of_lt hlow hupper)
  change B.card ≤ 2*m
  by_contra! h
  have he := Nat.mul_le_mul_left (m-1) h.le
  have ht : m^2 ≤ (m-1)*(2*m) := by
    have : m ≤ 2*(m-1) := by omega
    nlinarith
  omega

theorem powers12 (i : ℕ) : 2^i ≡ 2^(i%12) [MOD 1365] := by
  have h : 2^12 ≡ 1 [MOD 1365] := by decide
  calc
    2 ^ i = 2 ^ (i % 12 + 12 * (i / 12)) := by rw [Nat.mod_add_div]
    _ = 2 ^ (i % 12) * (2 ^ 12) ^ (i / 12) := by rw [pow_add, pow_mul]
    _ ≡ 2 ^ (i % 12) * 1 ^ (i / 12) [MOD 1365] := (h.pow _).mul_left _
    _ = 2 ^ (i % 12) := by simp

theorem noMersenne {N : ℕ} (h195 : 195 ∣ N) (h7 : N % 7 ≠ 0) (s k : ℕ) :
    N + 1 ≠ 2^s + 2^k := by
  have table : ∀ a b : Fin 12, (2^a.val + 2^b.val) % 195 = 1 →
      (2^a.val + 2^b.val) % 7 = 1 := by decide +kernel
  intro h
  have he := (powers12 s).add (powers12 k)
  rw [← h] at he
  have e1 := he.of_dvd (show 195 ∣ 1365 by decide)
  have e2 := he.of_dvd (show 7 ∣ 1365 by decide)
  have hg := Nat.mod_eq_zero_of_dvd h195
  change (N+1) % 195 = _ at e1
  change (N+1) % 7 = _ at e2
  have ht := table ⟨s%12, by omega⟩ ⟨k%12, by omega⟩
  dsimp only at ht
  exact h7 (by omega)

theorem squareBelow {a : ℕ} (ha : 5 ≤ a) : a^2 + 1 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2 a]
    nlinarith

/-- A nontrivial cofactor of a large prime factor is at least the period,
    provided the prime exceeds every Mersenne number at a proper subperiod. -/
theorem cofactorLower {s p c : ℕ} (hs : 82 ≤ s) (hp : p.Prime)
    (he : 2^s-1 = p*c) (hc : 1 < c)
    (hbig : ∀ a : ℕ, 2*a ≤ s → 2^a - 1 < p) :
    s ≤ c := by
  have hpow : ∀ a : ℕ, a ∣ s → 2^a - 1 ∣ 2^s - 1 := by
    intro a h
    have hg := Nat.gcd_dvd_right (2^a-1) (2^s-1)
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left h] at hg
  by_cases prime : s.Prime
  · obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hc.ne'
    have hrc := Nat.le_of_dvd (show 0 < c by omega) hd
    have hrs : r ∣ 2^s - 1 := he.symm ▸ dvd_mul_of_dvd_right hd p
    have h2 : Nat.Coprime 2 r := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro h
      have hh := dvd_trans h hrs
      have ev : 2 ∣ (2:ℕ)^s := dvd_pow_self 2 (by omega)
      have hpos : 0 < (2:ℕ)^s := by positivity
      omega
    have hrpow : r ∣ 2^(r-1) - 1 := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hr h2).symm
    have hg := Nat.dvd_gcd hrs hrpow
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
    rcases prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left s (r-1)) with h | h
    · rw [h] at hg
      exact (hr.ne_one (Nat.eq_one_of_dvd_one hg)).elim
    · have dd := Nat.gcd_dvd_right s (r-1)
      rw [h] at dd
      have := Nat.le_of_dvd (show 0 < r-1 by have := hr.one_lt; omega) dd
      omega
  · let a := s / s.minFac
    have hspec : s.minFac * a = s := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hd : 2 ≤ s.minFac := (Nat.minFac_prime (by omega : s ≠ 1)).two_le
    have hle : s.minFac ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < s.minFac by omega)
      rw [hspec, ← pow_two]
      exact Nat.minFac_sq_le_self (by omega) prime
    have ha : s ≤ a^2 := by nlinarith
    have hh : 5 ≤ a := by nlinarith
    have hsmall : 2*a ≤ s := by nlinarith
    have hdvd : 2^a - 1 ∣ p*c := he ▸ hpow a (Nat.div_dvd_of_dvd (Nat.minFac_dvd s))
    have hnd : ¬ p ∣ 2^a - 1 := by
      intro hh'
      have hpos : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) (by omega)
      exact (hbig a hsmall).not_ge (Nat.le_of_dvd (by omega) hh')
    have hdc := (hp.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (show 0 < c by omega) hdc
    have := squareBelow hh
    omega

/-- A nonfinal prime entry dividing 2^s-1 cannot occur in a short cycle. -/
theorem longCycle {m N j s : ℕ} (hm : 82 ≤ m) (lo : 2^m < N)
    (h195 : 195 ∣ N) (h7 : N%7 ≠ 0) (hj : j < m)
    (hp : (N-2^j).Prime) (hs : 0 < s) (hd : N-2^j ∣ 2^s-1) :
    2^(m-1) < N-2^j ∧ m ≤ s ∧ s < 2^(s+1-m) := by
  have hmid : (2:ℕ)^m = 2^(m-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ]
  have hjp : (2:ℕ)^j ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig : 2^(m-1) < N-2^j := by omega
  have hpos : 1 < (2:ℕ)^s := one_lt_pow₀ (by decide) (by omega)
  have hle := Nat.le_of_dvd (by omega) hd
  have hms : m ≤ s := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (show (2:ℕ)^(m-1) < 2^s by omega)
    omega
  refine ⟨hbig, hms, ?_⟩
  by_contra! hsmall
  have hshort : s < 2*m-1 := by
    by_contra! hlong
    have hx : 5 ≤ s+1-m := by omega
    have := squareBelow hx
    nlinarith [show s ≤ 2*(s+1-m) by omega]
  obtain ⟨c, hc⟩ := hd
  have hc1 : 1 < c := by
    by_contra! hu
    have cases : c = 0 ∨ c = 1 := by omega
    rcases cases with rfl | rfl
    · rw [mul_zero] at hc
      omega
    · rw [mul_one] at hc
      exact noMersenne h195 h7 s j (by omega)
  have bound : ∀ a : ℕ, 2*a ≤ s → 2^a-1 < N-2^j := by
    intro a ha
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a ≤ m-1 by omega)
    omega
  have hsc := cofactorLower (by omega : 82 ≤ s) hp hc hc1 bound
  have hmul := Nat.mul_le_mul hbig.le (hsmall.trans hsc)
  rw [← pow_add, show m-1+(s+1-m) = s by omega] at hmul
  omega

theorem firstCollision {m N : ℕ}
    (h : ¬ Nat.Coprime (∏ s ∈ Finset.Icc 1 (m^2), (2^s - 1))
      (∏ j ∈ Finset.Icc 1 (m-1), (N - 2^j))) :
    ∃ s ∈ Finset.Icc 1 (m^2), (∃ j ∈ Finset.Icc 1 (m-1),
      ¬ Nat.Coprime (N-2^j) (2^s-1)) ∧
    ∀ r : ℕ, 1 ≤ r → r < s → Nat.Coprime (2^r-1)
      (∏ i ∈ Finset.Icc 1 (m-1), (N-2^i)) := by
  let F := ∏ i ∈ Finset.Icc 1 (m-1), (N-2^i)
  have ex : ∃ r : ℕ, r ∈ Finset.Icc 1 (m^2) ∧ ¬ Nat.Coprime (2^r-1) F := by
    by_contra! bad
    exact h (Nat.coprime_prod_left_iff.mpr bad)
  obtain ⟨hs, hf⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hs, ?_, ?_⟩
  · by_contra! hall
    exact hf (Nat.coprime_prod_right_iff.mpr fun j hj => (hall j hj).symm)
  · intro r hr hrs
    have hle := (Finset.mem_Icc.mp hs).2
    by_contra hn
    exact Nat.find_min ex hrs ⟨Finset.mem_Icc.mpr ⟨hr, by omega⟩, hn⟩

theorem firstDivides {m N s j : ℕ}
    (hs : 0 < s) (hj : j ∈ Finset.Icc 1 (m-1))
    (hp : (N-2^j).Prime) (hd : N-2^j ∣ 2^s-1)
    (first : ∀ r : ℕ, 1 ≤ r → r < s → Nat.Coprime (2^r-1)
      (∏ i ∈ Finset.Icc 1 (m-1), (N-2^i))) : s ∣ N-2^j-1 := by
  let p := N-2^j
  have h2 : Nat.Coprime 2 p := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hh := dvd_trans h hd
    have ev : 2 ∣ (2:ℕ)^s := dvd_pow_self 2 (by omega)
    have hpos : 0 < (2:ℕ)^s := by positivity
    omega
  have hf : p ∣ 2^(p-1) - 1 := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hp h2).symm
  let r := Nat.gcd s (p-1)
  have hr : p ∣ 2^r - 1 := by
    unfold r
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hd hf
  have hle : r ≤ s := Nat.le_of_dvd hs (Nat.gcd_dvd_left _ _)
  have hrp : 0 < r := Nat.gcd_pos_of_pos_left _ hs
  have heq : r = s := by
    by_contra hn
    have cf := (Nat.coprime_prod_right_iff.mp (first r hrp (by omega)) j hj).symm
    exact (hp.coprime_iff_not_dvd.mp cf) hr
  exact heq ▸ (show r ∣ p-1 from Nat.gcd_dvd_right _ _)

theorem inShortList {p s m : ℕ} (hm : 2 ≤ m) (pos : 1 ≤ s) (hs : s ≤ m^2)
    (big : 2^(m-1) < p) (hp : p.Prime) (hd : p ∣ 2^s-1) :
    p ∈ ((((2^s-1 : ℕ).primeFactors.filter
      (fun q => 2^(m-1) < q)).sort (· ≤ ·)).take (2*m)) := by
  have hpow : 1 < (2:ℕ) ^ s := one_lt_pow₀ (by decide) (by omega)
  let A := (2^s-1 : ℕ).primeFactors.filter (fun q => 2^(m-1) < q)
  have hl : (A.sort (· ≤ ·)).length ≤ 2*m := by
    rw [Finset.length_sort]
    exact fewLarge hm hs
  rw [List.take_of_length_le hl, Finset.mem_sort]
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, big⟩

theorem gapIneq {m x : ℕ} (h : m < x - 2^m) : 2^m + m < x := by omega

theorem notZero7 {x : ℕ} (h : x%7 = 3 ∨ x%7 = 5 ∨ x%7 = 6) : x%7 ≠ 0 := by omega

theorem oddInput (n : ℕ) : (2*n+1)%2 = 1 := by omega

theorem smallIndex {j m : ℕ} (hj : j ≤ m-1) (hm : 86 ≤ m) : j < m := by omega

theorem largeBlock (h1 : H1) (h2 : H2) {n m : ℕ}
    (hm : 86 ≤ m) (lo : 2^m < 2*n+1) (hi : 2*n+1 < 2^(m+1))
    (hd : 46386460035477705 ∣ 2*n+1) (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6) : False := by
  let N := 2*n+1
  have hgap := topGap row lo (le_trans (by decide : 2 ≤ 86) hm)
  have lo' : 2^m + m < N := gapIneq hgap
  have h195 : 195 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero (by decide : 46386460035477705 % 195 = 0)) hd
  have hne : N%7 ≠ 0 := notZero7 h7
  have hh := h1 m N hm lo' hi hd (oddInput n) h7
  obtain ⟨s, hs, ⟨j, hj, hn⟩, first⟩ := firstCollision (m := m) (N := N) hh
  obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hjm : j < m := smallIndex hj2 hm
  have hjpow : 2^j < N := lt_trans (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hjm) lo
  have hp : (N-2^j).Prime := row j hj1 hjpow
  have hdv : N-2^j ∣ 2^s-1 := by
    by_contra hn'
    exact hn (hp.coprime_iff_not_dvd.mpr hn')
  obtain ⟨hbig, hms, hc⟩ := longCycle (le_trans (by decide : 82 ≤ 86) hm) lo h195 hne hjm hp hs1 hdv
  have pd := firstDivides hs1 hj hp hdv first
  have hmem := inShortList (le_trans (by decide : 2 ≤ 86) hm) hs1 hs2 hbig hp hdv
  have hx := h2 m s hm hms hs2 hc (N-2^j) hmem pd j hj
  rw [Nat.sub_add_cancel hjpow.le] at hx
  obtain ⟨k, hk, hkbad⟩ := hx lo' hi hd h7 first
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  exact hkbad (row k hk1 ((Nat.pow_le_pow_right (by decide) hk2).trans_lt lo))

theorem dispatch (h1 : H1) (h2 : H2) {n : ℕ}
    (hl : 2^86+86 < 2*n+1) (hd : 46386460035477705 ∣ 2*n+1)
    (row : RowAllPrime n)
    (h7 : (2*n+1)%7 = 3 ∨ (2*n+1)%7 = 5 ∨ (2*n+1)%7 = 6) : False := by
  have dyad : ∃ m : ℕ, 86 ≤ m ∧ 2^m < 2*n+1 ∧ 2*n+1 < 2^(m+1) := by
    clear h1 h2 hd row h7
    let m := Nat.log 2 (2*n)
    have hpos : 2*n ≠ 0 := by omega
    have hm : 86 ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < (2:ℕ)) hpos).mpr (by omega)
    have lo : 2^m < 2*n+1 := Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hpos)
    have hi : 2*n+1 < 2^(m+1) := by
      have hu : 2*n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [pow_succ] at hu ⊢
      omega
    exact ⟨m, hm, lo, hi⟩
  obtain ⟨m, hm, lo, hi⟩ := dyad
  exact largeBlock h1 h2 hm lo hi hd row h7

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1_H2_R1.H2 := by
  intro h1 h2 n hn row h15 h7 h11 h13
  obtain ⟨lo, hd⟩ := past82 hn row h15 h7 h11 h13
  have h83 := through83 row h7 hd lo
  have h84 := through84 row h7 hd h83
  have h86 := through86 row h7 hd h84
  exact dispatch h1 h2 h86 hd row h7

end OMA.R_oeis_a089654_R1_H2_R1_H2_R1
