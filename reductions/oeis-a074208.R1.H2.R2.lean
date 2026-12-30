import OMAReductions.R_oeis_a074208_R1

/-!
# Counting missed moduli for A074208 using prime pairs

Source: https://oeis.org/A074208 (Benoit Cloitre)
Credit: @winsid96

At the first odd prime index j with gcd(n,2^j−1)=1, test witnesses
m=2^(j−1)pq for distinct odd primes p<q. The class size is bounded by
X times a product of reciprocal sums over prime factors of the earlier
Mersenne numbers. The sieve uses only their pairwise coprimality.
The proof stops at a finite N with t ≤ 2^N and charges every modulus
still unclassified to the last term, without requiring a bound on j.

H1 is an elementary convergence statement. Here is a proof outline
for formalization. For prime i ≥ 3 each prime divisor q of 2^i−1 has
order i for the base 2, so q = 1 mod 2i. There are fewer than i such
divisors, so their reciprocal sum is at most H_i/(2i), with H_i the
harmonic number. This is at most i^(−4/5) for all large i.

For the needed lower bound on θ(x) = ∑_{p≤x} log p, take logs of
⌊x⌋! ⌊x/30⌋! / (⌊x/2⌋! ⌊x/3⌋! ⌊x/5⌋!). Each prime power contributes
zero or one copy of log p, by checking the floor difference modulo 30.
The powers of exponent at least two contribute O(√x log x). Integral
comparison for log factorial gives θ(x) ≥ c x − o(x), where
30 c = log(2^15 3^10 5^6 / 30) > 38 log 2. Thus (4/5)c > log 2
and the terms of H1 decay exponentially.

H2 asks for a mean reciprocal count in these classes. It is the
remaining distribution question. Both inputs are hypotheses in Lean.
-/

namespace OMA.R_oeis_a074208_R1_H2_R2

open Finset
open scoped Classical

section

/-- An odd prime pair gives a polynomial expression for the aliquot
sum. Distinctness matters for multiplicativity. -/
lemma aliquot {j p q : ℕ} (hj : 3 ≤ j) (hp : p.Prime) (hq : q.Prime)
    (lt : 2 < p) (pq : p < q) :
    (∑ d ∈ (2^(j-1)*p*q).divisors, d) - 2^(j-1)*p*q =
      (2^(j-1)-1)*p*q + (2^j-1)*(p+q+1) := by
  have a := ((Nat.coprime_primes Nat.prime_two hp).mpr lt.ne).pow_left (j-1)
  have b := ((Nat.coprime_primes Nat.prime_two hq).mpr (lt.trans pq).ne).pow_left (j-1)
  have c := (Nat.coprime_primes hp hq).mpr pq.ne
  rw [(b.mul_left c).sum_divisors_mul,a.sum_divisors_mul,hp.sum_divisors,hq.sum_divisors,
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide : 2 ≤ 2),
    Nat.sub_add_cancel (by omega : 1 ≤ j),show 2-1 = (1 : ℕ) by decide,Nat.div_one]
  have split : 2^j-1 = (2^(j-1)-1) + (2^(j-1) : ℕ) := by
    have := pow_succ (2 : ℕ) (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
    have : 0 < (2 : ℕ)^(j-1) := by positivity
    omega
  rw [split]
  have h : (2^(j-1)-1 + 2^(j-1)) * (p+1) * (q+1) =
      (2^(j-1)-1)*p*q + (2^(j-1)-1+2^(j-1))*(p+q+1) + 2^(j-1)*p*q := by ring
  rw [h,Nat.add_sub_cancel]

/-- Every missed modulus has zero representations in the entire family. -/
lemma zero_count {t j n : ℕ} (hj : 3 ≤ j) :
    let bad := fun n : ℕ => ∀ m ∈ Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m)
    let W := fun j n t : ℕ =>
      (((range t) ×ˢ (range t)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ 2 < z.1 ∧ z.1 < z.2 ∧
        2^(j-1)*z.1*z.2 < t ∧
        n ∣ (2^(j-1)-1)*z.1*z.2 + (2^j-1)*(z.1+z.2+1)).card
    bad n → W j n t = 0 := by
  intro bad W miss
  by_contra! pos
  obtain ⟨⟨p,q⟩,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  obtain ⟨_,hp,hq,lt,pq,small,dvd⟩ := mem_filter.mp hm
  have low : 2 ≤ 2^(j-1)*p*q := by
    have h : 1 ≤ (2 : ℕ)^(j-1) := by exact pow_pos (by decide : 0 < (2:ℕ)) _
    have big := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p h)
    rw [one_mul] at big
    have := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    omega
  apply miss _ (mem_Ico.mpr ⟨low,small⟩)
  rw [aliquot hj hp hq lt pq]
  exact dvd

end

section

/-- If every earlier prime exponent fails, n must contain at least one
prime factor from each of a family of pairwise coprime Mersenne numbers.
The union bound over choices costs the product of their reciprocal sums. -/
lemma sift (I : Finset ℕ) (hp : ∀ i ∈ I, i.Prime) (X : ℕ) :
    let ρ := fun i : ℕ => ∑ p ∈ (2^i-1 : ℕ).primeFactors, (p : ℝ)⁻¹
    let B := fun (J : Finset ℕ) (Y : ℕ) =>
      (Icc 1 Y).filter (fun n => ∀ i ∈ J, ¬ n.Coprime (2^i-1))
    ((B I X).card : ℝ) ≤ X * ∏ i ∈ I, ρ i := by
  intro ρ B
  induction I using Finset.induction_on generalizing X with
  | empty => simp [B,Nat.card_Icc]
  | @insert j I hj ih =>
    have hjp := hp j (mem_insert_self _ _)
    have hI : ∀ i ∈ I, i.Prime := fun i hi => hp i (mem_insert_of_mem hi)
    let R := (2^j-1 : ℕ).primeFactors
    let A := fun p : ℕ => (B I (X/p)).image (fun m => m*p)
    have cover : B (insert j I) X ⊆ R.biUnion A := by
      intro n hn
      obtain ⟨interval,all⟩ := mem_filter.mp hn
      obtain ⟨lo,up⟩ := mem_Icc.mp interval
      obtain ⟨p,pr,divn,divM⟩ :=
        Nat.Prime.not_coprime_iff_dvd.mp (all j (mem_insert_self _ _))
      have pne : 2^j-1 ≠ (0 : ℕ) := by
        have := Nat.lt_two_pow_self (n := j)
        have := hjp.two_le
        omega
      obtain ⟨m,eq⟩ := divn
      rw [mul_comm] at eq
      refine mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pr,divM,pne⟩,
        mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,eq.symm⟩⟩
      · by_contra! small
        rw [show m=0 by omega,zero_mul] at eq
        omega
      · exact (Nat.le_div_iff_mul_le pr.pos).mpr (by rw [← eq];exact up)
      · intro i hi free
        have cop : (2^j-1 : ℕ).Coprime (2^i-1) := by
          have d := (Nat.coprime_primes hjp (hI i hi)).mpr
            (show j ≠ i by rintro rfl;exact hj hi)
          unfold Nat.Coprime
          rw [Nat.pow_sub_one_gcd_pow_sub_one,d.gcd_eq_one]
          decide
        apply all i (mem_insert_of_mem hi)
        rw [eq]
        exact free.mul_left (cop.coprime_dvd_left divM)
    have pn : 0 ≤ ∏ i ∈ I, ρ i :=
      prod_nonneg fun _ _ => sum_nonneg (fun _ _ => by positivity)
    calc
      _ ≤ (∑ p ∈ R, ((A p).card : ℝ)) := by
        exact_mod_cast (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ p ∈ R, (X : ℝ) * (p : ℝ)⁻¹ * ∏ i ∈ I, ρ i := by
        apply sum_le_sum
        intro p hp
        have pos := (Nat.mem_primeFactors.mp hp).1.pos
        have fl : ((X/p : ℕ) : ℝ) ≤ (X : ℝ) * (p : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (p : ℝ))]
          exact_mod_cast Nat.div_mul_le_self X p
        calc
          _ ≤ ((B I (X/p)).card : ℝ) := by exact_mod_cast card_image_le
          _ ≤ _ := (ih hI (X/p)).trans (mul_le_mul_of_nonneg_right fl pn)
      _ = _ := by
        rw [← sum_mul,← mul_sum,prod_insert hj,mul_assoc]

end

section

/-- Stop the search at N. The last class needs no prime witnesses. -/
lemma layer_cover (X N : ℕ) (U : ℕ → Prop) [DecidablePred U] :
    let P := fun j : ℕ => (Ico 3 j).filter Nat.Prime
    let S := fun j X : ℕ => (Icc 1 X).filter fun n =>
      n.Coprime (2^j-1) ∧ ∀ i ∈ P j, ¬n.Coprime (2^i-1)
    let B := (Icc 1 X).filter (fun n => ∀ i ∈ P N, ¬ n.Coprime (2^i-1))
    ((Icc 1 X).filter U).card ≤ B.card + ∑ j ∈ P N, ((S j X).filter U).card := by
  intro P S B
  let A := fun j => (S j X).filter U
  have cover : (Icc 1 X).filter U ⊆ B ∪ (P N).biUnion A := by
    intro n hn
    obtain ⟨box,un⟩ := mem_filter.mp hn
    let L := (P N).filter (fun i => n.Coprime (2^i-1))
    by_cases h : L.Nonempty
    · let j := L.min' h
      obtain ⟨hj,cop⟩ := mem_filter.mp (L.min'_mem h)
      have jN : j < N := (mem_Ico.mp (mem_filter.mp hj).1).2
      have early : ∀ i ∈ P j, ¬ n.Coprime (2^i-1) := by
        intro i hi free
        obtain ⟨hi,pr⟩ := mem_filter.mp hi
        obtain ⟨lb,ij⟩ := mem_Ico.mp hi
        have before : i ∈ P N := mem_filter.mpr ⟨mem_Ico.mpr ⟨lb,ij.trans jN⟩,pr⟩
        exact ij.not_ge (min'_le L i (mem_filter.mpr ⟨before,free⟩))
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨j,hj,mem_filter.mpr ⟨mem_filter.mpr ⟨box,cop,early⟩,un⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨box,fun i hi free => h ⟨i,mem_filter.mpr ⟨hi,free⟩⟩⟩))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- The reciprocal weight is exactly t on a missed modulus. It also
charges a smaller amount for each positive count. -/
lemma weigh (j t : ℕ) (hj : 3 ≤ j) (F : Finset ℕ) :
    let W := fun j n t : ℕ =>
      (((range t) ×ˢ (range t)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ 2 < z.1 ∧ z.1 < z.2 ∧
        2^(j-1)*z.1*z.2 < t ∧
        n ∣ (2^(j-1)-1)*z.1*z.2 + (2^j-1)*(z.1+z.2+1)).card
    let bad := fun n : ℕ => ∀ m ∈ Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m)
    (t : ℝ) * ((F.filter bad).card : ℝ) ≤
      ∑ n ∈ F, (t : ℝ) / ((W j n t : ℝ) + 1) := by
  intro W bad
  calc
    _ = ∑ n ∈ F.filter bad, (t : ℝ) / ((W j n t : ℝ) + 1) := by
      rw [sum_congr rfl (g := fun _ => (t : ℝ)) (fun n hn => by
        have e : W j n t = 0 := zero_count hj (mem_filter.mp hn).2
        simp [e])]
      simp [mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- Combine a prime-pair estimate for one class with the unconditional
sieve bound for all preceding prime exponents. -/
lemma one_class {X t j : ℕ} {Y : ℝ} (hj : 3 ≤ j) (hy : 0 ≤ Y) :
    let P := fun j : ℕ => (Ico 3 j).filter Nat.Prime
    let S := fun j X : ℕ => (Icc 1 X).filter fun n =>
      n.Coprime (2^j-1) ∧ ∀ i ∈ P j, ¬n.Coprime (2^i-1)
    let W := fun j n t : ℕ =>
      (((range t) ×ˢ (range t)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ 2 < z.1 ∧ z.1 < z.2 ∧
        2^(j-1)*z.1*z.2 < t ∧
        n ∣ (2^(j-1)-1)*z.1*z.2 + (2^j-1)*(z.1+z.2+1)).card
    let ρ := fun i : ℕ => ∑ p ∈ (2^i-1 : ℕ).primeFactors, (p : ℝ)⁻¹
    let bad := fun n : ℕ => ∀ m ∈ Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m)
    (∑ n ∈ S j X, (t : ℝ) / ((W j n t : ℝ) + 1)) ≤
      2^j * Y * ((S j X).card : ℝ) →
    (t : ℝ) * (((S j X).filter bad).card : ℝ) ≤
      (Y * X) * (2^j * ∏ i ∈ P j, ρ i) := by
  intro P S W ρ bad avg
  have subs : S j X ⊆ (Icc 1 X).filter
      (fun n => ∀ i ∈ P j, ¬ n.Coprime (2^i-1)) := by
    intro n hn
    obtain ⟨box,_,earlier⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨box,earlier⟩
  have pr : ∀ i ∈ P j, i.Prime := fun i hi => (mem_filter.mp hi).2
  have ub : ((S j X).card : ℝ) ≤ (X : ℝ) * ∏ i ∈ P j, ρ i :=
    (Nat.cast_le.mpr (card_le_card subs)).trans (sift _ pr _)
  calc
    _ ≤ _ := (weigh j t hj (S j X)).trans avg
    _ ≤ 2^j * Y * ((X : ℝ) * ∏ i ∈ P j, ρ i) :=
      mul_le_mul_of_nonneg_left ub (by positivity)
    _ = _ := by ring

end

section

/-- The cutoff only needs to satisfy t ≤ 2^N. In particular the
argument requires no estimate on the first usable exponent of a
particular n. -/
lemma total_bound {X t N : ℕ} {Y : ℝ} (hN : 3 ≤ N) (ht : t ≤ 2^N)
    (hy : 1 ≤ Y) :
    let P := fun j : ℕ => (Ico 3 j).filter Nat.Prime
    let S := fun j X : ℕ => (Icc 1 X).filter fun n =>
      n.Coprime (2^j-1) ∧ ∀ i ∈ P j, ¬n.Coprime (2^i-1)
    let ρ := fun i : ℕ => ∑ p ∈ (2^i-1 : ℕ).primeFactors, (p : ℝ)⁻¹
    let bad := fun n : ℕ => ∀ m ∈ Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m)
    let w := fun j : ℕ => (2:ℝ)^j * ∏ i ∈ P j, ρ i
    (∀ j ∈ P N, (t : ℝ) * (((S j X).filter bad).card : ℝ) ≤ Y * X * w j) →
    (t : ℝ) * (((Icc 1 X).filter bad).card : ℝ) ≤
      Y * X * ∑ j ∈ Icc 3 N, w j := by
  intro P S ρ bad w classes
  let B := (Icc 1 X).filter (fun n => ∀ i ∈ P N, ¬ n.Coprime (2^i-1))
  have pr : ∀ i ∈ P N, i.Prime := fun i hi => (mem_filter.mp hi).2
  have small : (B.card : ℝ) ≤ (X : ℝ) * ∏ i ∈ P N, ρ i := sift _ pr _
  have hy0 : 0 ≤ Y := le_trans zero_le_one hy
  have last : (t : ℝ) * B.card ≤ Y * X * w N := by
    calc
      _ ≤ ((2:ℝ)^N * Y) * ((X : ℝ) * ∏ i ∈ P N, ρ i) := by
        have e : (t : ℝ) ≤ (2:ℝ)^N := by exact_mod_cast ht
        exact mul_le_mul (e.trans (le_mul_of_one_le_right (by positivity) hy)) small
          (by positivity) (by positivity)
      _ = _ := by unfold w; ring
  have cover : (((Icc 1 X).filter bad).card : ℝ) ≤
      (B.card : ℝ) + ∑ j ∈ P N, (((S j X).filter bad).card : ℝ) := by
    norm_cast
    exact layer_cover X N bad
  have sub : insert N (P N) ⊆ Icc 3 N := by
    intro j hj
    rcases mem_insert.mp hj with rfl|lt
    · exact mem_Icc.mpr ⟨hN,le_rfl⟩
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp lt).1
    exact mem_Icc.mpr ⟨lo,hi.le⟩
  have out : N ∉ P N := fun h => (Nat.lt_irrefl N) (mem_Ico.mp (mem_filter.mp h).1).2
  have pos : ∀ j, 0 ≤ w j := by
    intro j
    unfold w
    exact mul_nonneg (by positivity)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ (t : ℝ) * ((B.card : ℝ) + ∑ j ∈ P N, (((S j X).filter bad).card : ℝ)) :=
      mul_le_mul_of_nonneg_left cover (by positivity)
    _ ≤ Y * X * w N + ∑ j ∈ P N, Y * X * w j := by
      rw [mul_add,mul_sum]
      exact add_le_add last (sum_le_sum classes)
    _ = Y * X * ∑ j ∈ insert N (P N), w j := by rw [sum_insert out,mul_add,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pos i) (by positivity)

end

/-- A convergence question involving only prime divisors of Mersenne
numbers. The summation includes composite cutoff indices as well. -/
def H1 : Prop :=
  let P := fun j : ℕ => (Ico 3 j).filter Nat.Prime
  let ρ := fun i : ℕ => ∑ p ∈ (2^i-1 : ℕ).primeFactors, (p : ℝ)⁻¹
  ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    (∑ j ∈ Icc 3 N, (2:ℝ)^j * ∏ i ∈ P j, ρ i) ≤ A

/-- Mean reciprocal representation count. The polynomial uses
unordered pairs of distinct odd primes. The class S j X selects the
first odd prime exponent whose coefficient 2^j−1 is coprime to n. -/
def H2 : Prop :=
  let P := fun j : ℕ => (Ico 3 j).filter Nat.Prime
  let S := fun j X : ℕ => (Icc 1 X).filter fun n =>
      n.Coprime (2^j-1) ∧ ∀ i ∈ P j, ¬n.Coprime (2^i-1)
  let W := fun j n t : ℕ =>
      (((range t) ×ˢ (range t)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ 2 < z.1 ∧ z.1 < z.2 ∧
        2^(j-1)*z.1*z.2 < t ∧
        n ∣ (2^(j-1)-1)*z.1*z.2 + (2^j-1)*(z.1+z.2+1)).card
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    ∀ X t j : ℕ, 1 ≤ X → 1 ≤ t → t ≤ X^2 → 3 ≤ j → j.Prime →
    (∑ n ∈ S j X, (t : ℝ) / ((W j n t : ℝ) + 1)) ≤
      2^j * (C * (X : ℝ)^(1+ε)) * ((S j X).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a074208_R1.H2 := by
  intro bounds avg ε hε
  obtain ⟨A,ha,cost⟩ := bounds
  obtain ⟨C,hc,mean⟩ := avg ε hε
  have hc0 : 0 ≤ C := le_trans zero_le_one hc
  refine ⟨A*C,by positivity,?_⟩
  intro X t hx ht small
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  let Y := C * (X : ℝ)^(1+ε)
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hx1 (by linarith))
  have hy0 : 0 ≤ Y := le_trans zero_le_one hy
  let N := t+3
  have power : t ≤ 2^N := le_trans (by unfold N;omega : t ≤ N) Nat.lt_two_pow_self.le
  have total := total_bound (X := X) (N := N) (by unfold N;omega) power hy
  have weighted := total (fun j hj => by
    obtain ⟨rangej,pr⟩ := mem_filter.mp hj
    have lo := (mem_Ico.mp rangej).1
    exact one_class lo hy0 (mean X t j hx ht small lo pr))
  apply weighted.trans
  apply (mul_le_mul_of_nonneg_left (cost N) (by positivity : 0 ≤ Y * (X:ℝ))).trans
  unfold Y
  rw [show (2:ℝ)+ε = (1+ε)+1 by ring,Real.rpow_add hx0 (1+ε) 1,Real.rpow_one]
  exact le_of_eq (by ring)

end OMA.R_oeis_a074208_R1_H2_R2
