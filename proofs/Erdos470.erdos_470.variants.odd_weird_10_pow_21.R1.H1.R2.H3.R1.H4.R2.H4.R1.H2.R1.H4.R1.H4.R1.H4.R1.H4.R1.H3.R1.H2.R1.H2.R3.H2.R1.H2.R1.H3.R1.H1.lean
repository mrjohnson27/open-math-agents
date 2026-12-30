import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1

-- Credit: @seionwon
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)

/-!
Fang, Theorem 1.1. Prefix 3³·7ⁱ·11ʲ·19ᵇ with i ≥ 2 and five primes ≥ 53.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of four small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2079.
open Nat renaming not_le → notLe
open Bool renaming and_eq_true → andTrue
open List renaming mem_cons → inCons
open Nat renaming
  mul_le_mul → mulLE,
  mul_le_mul_left → mulL,
  mul_le_mul_right → mulR,
  pow_le_pow_left → powL,
  pow_le_pow_right → powR,
  le_of_succ_le → leStep,
  le_self_pow → lePow,
  mul_lt_mul_of_pos_right → mulLtR,
  mul_lt_mul_of_pos_left → mulLtL,
  mem_properDivisors → memPD,
  lt_of_mul_lt_mul_right → ltMulR

namespace WeirdSevenPowers

private abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e <;> simp [sigmaPE]

lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [sigmaPE, Finset.sum_range_succ, *]

lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    totalD (p ^ e) = sigmaPE p e := by
  rw [totalD, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    conv_lhs => rw [sigmaPE, ih]
    rw [sigmaPE, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    totalD (a * b) = totalD a * totalD b := by
  simpa [totalD, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    totalD n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [totalD, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < totalD n)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = totalD n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil => simpa [pushIv, ValidIvs] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [ValidIvs, List.forall_mem_cons] at hacc
    rw [pushIv]
    split <;> simp only [ValidIvs, List.forall_mem_cons]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc) := by
  intro fuel
  induction fuel with
  | zero =>
    simp only [mergeIvsRev, ValidIvs, List.forall_mem_append]
    exact λ _ _ _ h k r ↦ ⟨⟨h,k⟩,r⟩
  | succ n ih =>
    intro xs ys a hx hy ha
    cases xs <;> cases ys <;> simp only [mergeIvsRev]
    · exact ha
    all_goals try split
    all_goals
      apply ih <;> first | assumption | refine validIvs_pushIv ?_ ha | skip
    all_goals
      simp only [ValidIvs, List.forall_mem_cons] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [Finset.sum_insert (λ u ↦ hx (hT u)), hs]; omega

def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [subsetSumIvs, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (List.nodup_cons.mp h).1)
      (validIvs_subsetSumIvs xs (List.nodup_cons.mp h).2)

def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [andTrue, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

lemma combine {A q B : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (λ v ↦ q * v), ?_, ?_⟩
  · intro x hx
    rw [memPD]
    rcases Finset.mem_union.mp hx with hx | hx
    · have dx := (Nat.mem_divisors.mp (hU hx)).1.trans hAB
      exact ⟨dx.trans (dvd_mul_left B q),
        (Nat.le_of_dvd hB dx).trans_lt (by simpa using mulLtR hq.one_lt hB)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have h := memPD.mp (hV hv)
      exact ⟨Nat.mul_dvd_mul_left q h.1, mulLtL h.2 hq.pos⟩
  · have hd : Disjoint U (V.image (λ v ↦ q * v)) := by
      rw [Finset.disjoint_left]
      intro x hx hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact hqA ((dvd_mul_right q v).trans (Nat.mem_divisors.mp (hU hx)).1)
    rw [Finset.sum_union hd, Finset.sum_image
      (λ _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    totalD (A * q ^ j) = totalD A * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ totalD A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

def holes : List ℕ := [2, 5, 6, 26]

def bad (b : ℕ) : Bool := holes.contains b
def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

lemma small_rep {B b : ℕ} (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [memPD]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

lemma half_core {A q B : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ totalD A)
    (h2 : totalD A + 54 * q + q * A ≤ q * totalD A)
    (hmono : totalD A + B ≤ totalD B + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ totalD A + q * totalD B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 27 ≤ a ∧ a ≤ 3 * q + 26 ∧
      (b < 27 → bad b = false) ∧ q * b + 27 ≤ t := by
    by_cases hbad : (t - 27) / q < 27 ∧ bad ((t - 27) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 27) / q) ≤ q * 2 := mulL q hb3
      have hqb : q * shf ((t - 27) / q) ≤ q * ((t - 27) / q) := mulL q hb2
      have hsub : q * ((t - 27) / q - shf ((t - 27) / q)) =
          q * ((t - 27) / q) - q * shf ((t - 27) / q) := Nat.mul_sub _ _ _
      exact ⟨27 + (t - 27) % q + q * shf ((t - 27) / q), (t - 27) / q - shf ((t - 27) / q),
        by omega, by omega, by omega, λ _ ↦ hb1, by omega⟩
    · refine ⟨27 + (t - 27) % q, (t - 27) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 27) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * totalD B < q * (b + 27 + B) :=
        mulLtL (by omega) hq.pos
      have e2 : q * (totalD A + B) ≤ q * (totalD B + A) :=
        mulL q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

lemma step {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ totalD A)
    (h2 : totalD A + 54 * q + q * A ≤ q * totalD A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : totalD (A * q ^ (j + 1)) =
        totalD A + q * totalD (A * q ^ j) := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ totalD A := by omega
    have hmono : totalD A + A * q ^ j ≤ (totalD (A * q ^ j)) + A := by
      rw [hσB]
      have k1 : totalD A * q ^ j ≤ totalD A * sigmaPE q j :=
        mulL _ hXY
      have k2 : (totalD A - A) * 1 ≤ (totalD A - A) * q ^ j :=
        mulL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ totalD A * q ^ j := mulR _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        totalD A + q * totalD (A * q ^ j)
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (totalD A + q * (totalD (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

lemma grow' {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 53 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 54 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1800 * A) ≤ q * (1000 * totalD A) := mulL q hr
    have k2 : 13 * totalD A ≤ q * totalD A := mulR _ hlo
    have k3 : q * 2079 ≤ q * A := mulL q hA
    have e1 : q * (1800 * A) = 1800 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1800 * (A * q ^ e) = (1800 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mulR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mulL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

lemma grow {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, andTrue, Nat.blt_eq] at h
    rcases inCons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, andTrue] at h
      exact nodup_of_descB h.2

def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * totalD P := by
  unfold baseOK at hok
  simp only [andTrue, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact memPD.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (A S : ℕ) : Prop where
  lower : 2079 ≤ A
  factor : 2079 ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * totalD A

lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

lemma small_gap {n : ℕ} (hn : 2079 ≤ n) (hd : 2079 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes, totalD n = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := totalD n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ holes := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 45 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 45 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (Nat.le_of_dvd h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, andTrue] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

def residueTest (A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || ((2*A*w % S == t % S) && decide (t * (10^21 / A) < 2*S) &&
    reject A S t (S-m) && reject A S t (2*S-m))

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [Nat.mul_mod, h1, h2]
    · right; rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
  · right; rw [Nat.mul_mod, h1, zero_mul, Nat.zero_mod]

lemma clean_power {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) (i : ℕ) :
    Clean (p^i) (sigmaPE p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ sigmaPE p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ sigmaPE p i % 4 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
        · left
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
    exact aux.imp And.left And.right

lemma residue_false {A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) : residueTest A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / Nat.gcd (2*A) S)
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t (t * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mulL t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      decide_eq_false H, Bool.false_or, ← h, Nat.mul_div_cancel_left _ hs]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    andTrue, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨hco, hc2⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change reject A S t (S-m) = true at h1
  change reject A S t (2*S-m) = true at h2
  have hm0 := Nat.mul_pos ht hr
  have hlim := mulL t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk3 : k < 3 := by
    by_contra! hk'
    have := mulL S hk'
    omega
  have hcases : k = 1 ∨ k = 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hk; omega
    omega
  rcases hcases with rfl | rfl
  · rw [show S - m = t * R by omega, hre] at h1
    contradiction
  · rw [show 2 * S - m = t * R by omega, hre] at h2
    contradiction

def first (i j k b : ℕ) := 27 * 7^i * 11^j * k^b
def firstSum (i j k b : ℕ) :=
  40 * sigmaPE 7 i * sigmaPE 11 j * sigmaPE k b

def seed (i j : ℕ) := 27 * 7^i * 11^j
def seedSum (i j : ℕ) := 40 * sigmaPE 7 i * sigmaPE 11 j

def trial (i j : ℕ) := baseOK (seed i j) (seedSum i j) [(3,3),(7,i),(11,j)]

lemma seed_sum (i j : ℕ) : totalD (seed i j) = seedSum i j := by
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h11' : ¬11 ∣ 27 * 7^i := ndvd_mul2 h11 (by decide) (ndvd_pow h11 h7 (by decide))
  have h27 : totalD (27 : ℕ) = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow h11 h11' j, sig_mul_pow (A := 27) h7 (by decide) i, h27]

lemma seed_free {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (i j : ℕ) :
    ¬ p ∣ seed i j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 11) (by omega))

lemma first_sum {k : ℕ} (hk : k.Prime) (hk0 : 13 ≤ k) (i j b : ℕ) :
    totalD (first i j k b) = firstSum i j k b := by
  change totalD (seed i j * k^b) = seedSum i j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hk hk0 i j) b, seed_sum]

lemma start_covered {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial i j = true) :
    Covered (seed i j) (seedSum i j) := by
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 2079 ∣ seed i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 11 (by omega : j ≠ 0))
  have hpos : 0 < seed i j := by unfold seed; positivity
  exact ⟨Nat.le_of_dvd hpos hd,hd,hs,hp.1,hp.2⟩

def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest A S t

def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The guess is used only if the bound itself is certified.
def guess (A S m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x =>
    if outside A S m (x/2) then guess A S m fuel (x/2) else x

def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := guess A S m 9 8192
  outside A S m cap && scan (λ j ↦
    let p := lo+j
    Nat.gcd wheel p != 1 || outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1))) 6) (cap-lo)

def afterQ (t q A S : ℕ) : Bool :=
  cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ below X Y 2 (r+2) || cut X Y t 2 (r+2))

def afterP (t p A S : ℕ) : Bool :=
  decide (p < 53) || cut A S t 4 (p+2) || expand A S 4 (p+2) (afterQ t)

def row (i j k b : ℕ) : Bool :=
  let A := first i j k b
  let S := firstSum i j k b
  decide (i < 2) || decide (10^21 ≤ A * 45^5) || decide (2*A ≤ S) ||
    (trial i j && holes.all (λ t ↦ residueTest A S t || expand A S 5 45 (afterP t)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
lemma allRows :
    [19].all (λ k ↦ scan (λ a ↦ scan (λ b ↦
      scan (λ c ↦ row (a+1) (b+1) k (c+1)) 8) 8) 10) = true :=
  by decide +kernel

lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : totalD A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (memPD.mpr ⟨dvd_mul_right _ _, by simpa using mulLtL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

lemma cut_false {A S t R T m p : ℕ}
    (hA : Covered A S) (ht : 0 < t) (hR : 1 < R) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : cut A S t m p = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 2079) hA.lower
  have hdef := deficient_prefix hp hR hA.total hd
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  have hsm := lt_of_le_of_lt (mulL A hpow) hc
  simp only [cut, decide_eq_false (notLe.mpr hsm), decide_eq_false (notLe.mpr hdef), hn,
    Bool.or_self]

lemma geom_bound {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * sigmaPE p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [sigmaPE, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * sigmaPE p e) * p := by ring
      _ ≤ p + ((u-1) * sigmaPE p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact mulR p ih

private def RatioCap (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

private lemma capLast (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RatioCap v 1 (p^e) (sigmaPE p e) :=
  ⟨hv, by simpa only [pow_one] using leStep (geom_bound hv hp e)⟩

private lemma capMul (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RatioCap v n N T) :
    RatioCap v (n+1) (p^e * N) (sigmaPE p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mulLE (leStep (geom_bound b.1 hp e)) b.2 using 1 <;> ring

private lemma capLt {A S v n N T : ℕ} (b : RatioCap v n N T) (h : 2*A*N < S*T) :
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := mulLtR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mulL S b.2 using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (ltMulR bound))

private lemma capAdd {A S v n N T t : ℕ} (b : RatioCap v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 45 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 6) : f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := guess A S m 9 8192
  have hcap2 : 2 ≤ cap := by
    have aux : ∀ n x : ℕ, 2^(n+1) ≤ x → 2 ≤ guess A S m n x := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih =>
        intro x hx
        rw [pow_succ] at hx
        rw [guess]
        split
        · exact ih _ (by omega)
        · have : 0 < (2:ℕ)^(n+1) := by positivity
          omega
    exact aux 9 8192 (by decide)
  simp only [expand, andTrue] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := lt_of_le_of_lt (mulL A (powL hvp m)) hs
    simp only [outside, decide_eq_false (notLe.mpr hsm), hgeo v hv hvp, Bool.or_self]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := p-lo) (show p-lo < cap-lo by omega)
  have hw : Nat.gcd wheel p = 1 := wheel_ok hp hl
  simp only [Nat.add_sub_of_le hlo, hout p (by omega) le_rfl,
    hw, bne_self_eq_false, Bool.false_or] at hx
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

lemma choose {i j k b : ℕ} (hk : k ∈ [19])
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : first i j k b * 45^5 < 10^21)
    (hs : firstSum i j k b < 2 * first i j k b) :
    i ≤ 10 ∧ j ≤ 8 ∧ b ≤ 8 ∧ trial i j = true ∧ row i j k b = true := by
  have hk0 : 13 ≤ k := by simp only [inCons, List.not_mem_nil, or_false] at hk; omega
  have h7 := lePow (by omega : i ≠ 0) 7
  have h11 := lePow (by omega : j ≠ 0) 11
  have h13 := hk0.trans (lePow (by omega : b ≠ 0) k)
  have hlim : ∀ x y z, x ≤ 7^i → y ≤ 11^j → z ≤ k^b → 27*x*y*z*45^5 < 10^21 :=
    λ x y z hx hy hz ↦ lt_of_le_of_lt (mulR _
      (mulLE (mulLE (mulL _ hx) hy) hz)) hcap
  have hi' : i ≤ 10 := by
    by_contra! h
    exact absurd (hlim (7^11) 11 13 (powR (by decide) h) h11 h13) (by decide)
  have hj' : j ≤ 8 := by
    by_contra! h
    exact absurd (hlim 7 (11^9) 13 h7 (powR (by decide) h) h13) (by decide)
  have hb' : b ≤ 8 := by
    by_contra! h
    have hu := (powL hk0 9).trans (powR (by omega) h)
    exact absurd (hlim 7 11 (13^9) h7 h11 hu) (by decide)
  have hx := scan_ok (List.all_eq_true.mp allRows k hk) (i := i-1) (by omega)
  have hy := scan_ok hx (i := j-1) (by omega)
  have hz := scan_ok hy (i := b-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel hj, Nat.sub_add_cancel hb] at hz
  refine ⟨hi',hj',hb',?_,hz⟩
  simp only [row, decide_eq_false (Nat.not_lt.mpr hi), decide_eq_false (notLe.mpr hcap), decide_eq_false (notLe.mpr hs),
    Bool.false_or, andTrue] at hz
  exact hz.1

set_option maxHeartbeats 1000000 in
lemma no_row {i j k b p q r d e f t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : 45 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 6) (he' : e ≤ 6) (hf' : f ≤ 6)
    (hi : 2 ≤ i) (hP : 53 ≤ p) (hrow : row i j k b = true) (ht : t ∈ holes)
    (h5 : first i j k b * p^5 < 10^21)
    (h4 : first i j k b * p^d * q^4 < 10^21)
    (h3 : first i j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (first i j k b) (firstSum i j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (first i j k b * p^d)
      (firstSum i j k b * sigmaPE p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (first i j k b * p^d * q^e)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e) 3 v = false)
    (g2 : below (first i j k b * p^d * q^e * r^f)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 (r+2) = false)
    (h0 : cut (first i j k b) (firstSum i j k b) t 5 45 = false)
    (h1 : cut (first i j k b * p^d) (firstSum i j k b * sigmaPE p d) t 4 (p+2) = false)
    (h2 : cut (first i j k b * p^d * q^e)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e) t 3 (q+2) = false)
    (h3' : cut (first i j k b * p^d * q^e * r^f)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (r+2) = false) :
    False := by
  simp only [cut, Bool.or_eq_false_iff] at h0
  simp only [row, decide_eq_false (Nat.not_lt.mpr hi), Bool.false_or, h0.1,
    andTrue] at hrow
  have hbr := List.all_eq_true.mp hrow.2 t ht
  simp only [h0.2, Bool.false_or] at hbr
  have hpc := expand_ok hbr hp hp0 hp0 h5 g5 hd hd'
  simp only [afterP, decide_eq_false (Nat.not_lt.mpr hP), h1, Bool.false_or] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h4 g4 he he'
  simp only [afterQ, h2, Bool.false_or] at hqc
  have hrc := expand_ok hqc hr (by omega) hr0 h3 g3 hf hf'
  simp only [g2, h3', Bool.false_or, Bool.false_eq_true] at hrc

set_option maxHeartbeats 2200000 in
lemma ruled_out {i j k b p q r s u d e f g h : ℕ}
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : k ∈ [19])
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp0 : 45 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hP : 53 ≤ p)
    (hlt : first i j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  have hk0 : 13 ≤ k ∧ k ≤ 19 := by
    simp only [inCons,List.not_mem_nil,or_false] at hks
    omega
  let A := first i j k b
  obtain ⟨freep, freeq, freer, frees, freeu⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) ∧
      (¬ u ∣ A * p^d * q^e * r^f * s^g) := by
    unfold A first
    and_intros
    all_goals
      repeat' first
        | exact seed_free (by assumption) (by omega) i j
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have hA0 : 27027 ≤ A := mulLE (mulLE (mulL 27
    (lePow (by omega : i ≠ 0) 7)) (lePow (by omega : j ≠ 0) 11))
    (hk0.1.trans (lePow (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lePow (by omega) _
  have wp : 45 ≤ p^d := (show 45 ≤ p by omega).trans hpd
  have hqe : q ≤ q^e := lePow (by omega) _
  have wq : 45 ≤ q^e := (show 45 ≤ q by omega).trans hqe
  have hrf : r ≤ r^f := lePow (by omega) _
  have wr : 45 ≤ r^f := (show 45 ≤ r by omega).trans hrf
  have hsg : s ≤ s^g := lePow (by omega) _
  have ws : 45 ≤ s^g := (show 45 ≤ s by omega).trans hsg
  have huh : u ≤ u^h := lePow (by omega) _
  have wu : 45 ≤ u^h := (show 45 ≤ u by omega).trans huh
  have hmin : 45^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show (45:ℕ)^5 = 45*(45*(45*(45*45))) by decide]
    exact mulLE wp (mulLE wq (mulLE wr (mulLE ws wu)))
  have hbound := lt_of_le_of_lt (mulL (first i j k b) hmin) hlt
  have hsm := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by omega) (first_sum hk hk0.1 i j b) hdef
  obtain ⟨-,-,-,hor,hrow⟩ := choose hks hi hj hb hbound hsm
  have hseed := start_covered (by omega : 1 ≤ i) hj hor
  have h0 : Covered A (firstSum i j k b) := extend hseed hk (seed_free hk hk0.1 i j)
    hk0.1 (le_trans (show 4*k+61 ≤ 2079 by omega) hseed.lower) b
  have hd6 : d ≤ 6 := by
    by_contra! hc
    have hz : 45^7 ≤ p^d := (powL (by omega : 45 ≤ p) 7).trans
      (powR hp.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE hz (mulLE wq (mulLE wr (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin5 : p^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show p^5 = (p * (p * (p * (p * p)))) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc5 : A * p^5 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin5) (by simpa only [A,mul_assoc] using hlt)
  have hpmax : p < 2100 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA0 (powL hc 5)) hc5) (by decide)
  have h1 := extend h0 hp freep
    (by omega) (show 4*p+61 ≤ A by omega) d
  have hA1 : 1216215 ≤ A * p^d := mulLE hA0 wp
  have he6 : e ≤ 6 := by
    by_contra! hc
    have hz : 45^7 ≤ q^e := (powL (by omega : 45 ≤ q) 7).trans
      (powR hq.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE wp (mulLE hz (mulLE wr (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin4 : q^4 ≤ (q^e * (r^f * (s^g * u^h))) := by
    rw [show q^4 = (q * (q * (q * q))) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc4 : A * p^d * q^4 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have hqmax : q < 6000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA1 (powL hc 4)) hc4) (by decide)
  have h2 := extend h1 hq freeq
    (by omega) (show 4*q+61 ≤ A * p^d by omega) e
  have hA2 : 54729675 ≤ A * p^d * q^e := mulLE hA1 wq
  have hf6 : f ≤ 6 := by
    by_contra! hc
    have hz : 45^7 ≤ r^f := (powL (by omega : 45 ≤ r) 7).trans
      (powR hr.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE wp (mulLE wq (mulLE hz (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin3 : r^3 ≤ (r^f * (s^g * u^h)) := by
    rw [show r^3 = (r * (r * r)) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have hrmax : r < 30000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA2 (powL hc 3)) hc3) (by decide)
  have h3 := extend h2 hr freer
    (by omega) (show 4*r+61 ≤ A * p^d * q^e by omega) f
  have hA3 : 2462835375 ≤ A * p^d * q^e * r^f := mulLE hA2 wr
  have hmin2 : s^2 ≤ (s^g * u^h) := by
    rw [show s^2 = (s * s) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have hsmax : s < 700000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA3 (powL hc 2)) hc2) (by decide)
  have h4 := extend h3 hs frees
    (by omega) (show 4*s+61 ≤ A * p^d * q^e * r^f by omega) g
  have hA4 : 110827591875 ≤ A * p^d * q^e * r^f * s^g := mulLE hA3 ws
  have hmin1 : u^1 ≤ u^h := by
    rw [show u^1 = u by ring]
    exact huh
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin1) (by simpa only [A,mul_assoc] using hlt)
  have humax : u < 10000000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA4 (powL hc 1)) hc1) (by decide)
  have h5 := extend h4 hu freeu
    (by omega) (show 4*u+61 ≤ A * p^d * q^e * r^f * s^g by omega) h

  obtain ⟨t,ht,hex⟩ := small_gap h5.lower h5.factor
    (by simpa only [A,mul_assoc] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := by
    simp only [holes,inCons,List.not_mem_nil,or_false] at ht
    omega
  have wsu := clean_mul (clean_power hs (by omega) g) (clean_power hu (by omega) h)
  have wrsu := clean_mul (clean_power hr (by omega) f) wsu
  have wqrsu := clean_mul (clean_power hq (by omega) e) wrsu
  have wpqrsu := clean_mul (clean_power hp hp0 d) wqrsu
  refine no_row hp hq hr hp0 hq0 hr0 hd he hf hd6 he6 hf6 hi hP hrow ht
    hc5 hc4 hc3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv hvp
    refine capAdd (capMul p d hvp (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega)))))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · intro v hv hvq
    refine capAdd (capMul q e hvq (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · intro v hv hvr
    refine capAdd (capMul r f hvr (capMul s g (by omega) (capLast u h hv (by omega)))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · refine capAdd (capMul s g hs0 (capLast u h (by omega) (by omega))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · have hl : 45^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := hmin
    have hpos : 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) := lt_of_lt_of_le (by decide : 1 < 45^5)
      (le_trans (powL (by omega) 5) hl)
    refine cut_false h0 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wpqrsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq
  · have hl : (p+2)^4 ≤ (q^e * (r^f * (s^g * u^h))) := (powL hq0 4).trans hmin4
    have hpos : 1 < (q^e * (r^f * (s^g * u^h))) := lt_of_lt_of_le (by decide : 1 < 45^4)
      (le_trans (powL (by omega) 4) hl)
    refine cut_false h1 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wqrsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq
  · have hl : (q+2)^3 ≤ (r^f * (s^g * u^h)) := (powL hr0 3).trans hmin3
    have hpos : 1 < (r^f * (s^g * u^h)) := lt_of_lt_of_le (by decide : 1 < 45^3)
      (le_trans (powL (by omega) 3) hl)
    refine cut_false h2 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wrsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq
  · have hl : (r+2)^2 ≤ (s^g * u^h) := (powL hs0 2).trans hmin2
    have hpos : 1 < (s^g * u^h) := lt_of_lt_of_le (by decide : 1 < 45^2)
      (le_trans (powL (by omega) 2) hl)
    refine cut_false h3 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq

end WeirdSevenPowers

open WeirdSevenPowers

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1]
  intro xs ys hm _
  obtain ⟨hx, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,j⟩,
    _ | ⟨⟨a4,b⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,hj⟩,⟨hk,rfl,hb⟩⟩ := hx
  subst h1
  rcases ys with _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
    _ | ⟨⟨s,g⟩, _ | ⟨⟨u,h⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,hu0,-,hu,-,hh,-⟩ := ht
  suffices H : ∀ n : ℕ, n = first i j 19 b * (p^d * (q^e * (r^f * (s^g * u^h)))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rintro n rfl hlt hw hdef
  exact ruled_out hi hj hb hk (by simp) hp hq hr hs hu (by omega) hq0 hr0 hs0 hu0
    hd he hf hg hh hp0 hlt hw hdef
