import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset

/- Let A be the excess number of children and let B be the remaining
base-three logarithm above 243. On an edge p to q, Z is the part of
5*A(p) left after the drop in B. Zero denotes the endpoint after the
last vertex. F connects vertices through any number of zero-cost moves.

The first estimate involves only the initial edge and one later vertex
whose child product exceeds it, with only zero-cost moves in between.
The cutoff is 60*N*3^(6*N)+120 at N=2. -/
def H1 : Prop :=
  ∀ m q r s : ℕ,
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let A := fun p => (K p).card - 1
    let G := fun p => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let B := fun p => Nat.log 3 p - 5
    let Z := fun p q => 5*A p + B q - B p
    let F := Relation.ReflTransGen (fun p q => G p ∧ q ∈ K p ∧ Z p q = 0)
    G m → q ∈ K m → m < (∏ t ∈ K m, t) →
    3*(Nat.log 9 m - Nat.log 9 q) < 4*A m →
    Nat.log 9 m < 63773040 →
    F q r → G r → r < (∏ t ∈ K r, t) → (s = 0 ∨ s ∈ K r ∧ G s) →
    B m + Z m q + Z r s ≤ 5 * (3 * (Nat.log 9 m - 1) / 4) + 4

/- The second estimate only counts positive-cost moves. The edges in E
are separated by zero-cost moves. Remove one largest value x. At a single
threshold t count the k remaining values at least t. The bound depends
only on the two maxima, the length, t and k, without a sum of the actual
costs. The rank argument below selects a threshold maximizing t*k.
The logarithmic range here is bounded for each length of E. -/
def H2 : Prop :=
  ∀ (m q : ℕ) (E : List (ℕ × ℕ)),
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let A := fun p => (K p).card - 1
    let G := fun p => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let B := fun p => Nat.log 3 p - 5
    let Z := fun p q => 5*A p + B q - B p
    let F := Relation.ReflTransGen (fun p q => G p ∧ q ∈ K p ∧ Z p q = 0)
    let w := fun e : ℕ × ℕ => Z e.1 e.2
    G m → q ∈ K m → m < (∏ t ∈ K m, t) →
    3*(Nat.log 9 m - Nat.log 9 q) < 4*A m →
    2 ≤ E.length → Nat.log 9 m < 60*(E.length+1)*3^(6*(E.length+1))+120 →
    ((m,q)::E).IsChain (fun e f => F e.2 f.1) →
    (∀ e ∈ E, G e.1 ∧ e.1 < (∏ t ∈ K e.1, t) ∧
      (e.2 = 0 ∨ e.2 ∈ K e.1 ∧ G e.2) ∧ 0 < w e) →
    let D := E.map w
    ∀ x ∈ D, (∀ y ∈ D, y ≤ x) →
    let m₂ := (D.erase x).toFinset.sup id
    ∀ t ∈ D.erase x,
      let k := ((D.erase x).filter fun y => t ≤ y).length
      B m + Z m q + x + (∑ i ∈ Finset.range (E.length-1), min m₂ (t*k/(i+1))) ≤
        5 * (3 * (Nat.log 9 m - 1) / 4) + 4

-- Two or more children with product at most p can only miss the
-- terminal lower bound in these narrow size ranges. The second table
-- rules out a cofactor formed from two of the six small primes.
set_option maxRecDepth 4096 in
lemma small_table : ∀ S ∈ ({271,409,421,661,673,727} : Finset ℕ).powerset, 2 ≤ S.card →
    let v := ∏ r ∈ S, r
    v < 811 * 243^(S.card-1) →
    (S.card = 2 ∧ 110839 ≤ v) ∨ (S.card = 3 ∧ v = 46663219) := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma root_table : ∀ S ∈ ({271,409,421,661,673,727} : Finset ℕ).powerset, 2 ≤ S.card →
    let v := ∏ r ∈ S, r
    v < 811 * 243^(S.card-1) →
    ∀ r ∈ ({271,409,421,661,673,727} : Finset ℕ), ∀ t ∈ ({271,409,421,661,673,727} : Finset ℕ), let n := 3 * (v * (r*t))
    (Nat.sqrt n)^2 + Nat.sqrt n + 1 ≠ n := by
  decide +kernel
lemma sqrt_poly {p n : ℕ} (hp0 : 0 < p) (he : p^2+p+1 = n) : Nat.sqrt n = p := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  rw [Nat.succ_eq_add_one] at h2
  rcases lt_trichotomy (Nat.sqrt n) p with h|h|h
  · nlinarith [Nat.mul_self_le_mul_self (show Nat.sqrt n + 1 ≤ p by omega)]
  · exact h
  · nlinarith [Nat.mul_self_le_mul_self (show p + 1 ≤ Nat.sqrt n by omega)]

lemma two_factors {u : ℕ} (hl : 727 < u) (hu : u < 271^3)
    (hs : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({271,409,421,661,673,727} : Finset ℕ)) :
    ∃ r ∈ ({271,409,421,661,673,727} : Finset ℕ), ∃ t ∈ ({271,409,421,661,673,727} : Finset ℕ), u = r*t := by
  have bounds {r : ℕ} (hr : r ∈ ({271,409,421,661,673,727} : Finset ℕ)) : 271 ≤ r ∧ r ≤ 727 := by
    simp only [mem_insert,mem_singleton] at hr
    omega
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have hr' := hs r hr hd
  have hrb := bounds hr'
  obtain ⟨v,hv⟩ := hd
  have hv1 : v ≠ 1 := by intro e; rw [e, mul_one] at hv; omega
  obtain ⟨t,ht,htd⟩ := Nat.exists_prime_and_dvd hv1
  have hts := hs t ht (htd.trans (by rw [hv]; exact dvd_mul_left _ _))
  have htb := bounds hts
  obtain ⟨b,hb⟩ := htd
  refine ⟨r,hr',t,hts,?_⟩
  by_cases e : b = 1
  · rw [hv,hb,e,mul_one]
  obtain ⟨z,hz,hzd⟩ := Nat.exists_prime_and_dvd e
  have hd : b ∣ u := by rw [hv,hb]; exact (dvd_mul_left b t).trans (dvd_mul_left (t*b) r)
  have hzb := bounds (hs z hz (hzd.trans hd))
  have hb0 : b ≠ 0 := by
    intro e
    rw [hb,e,mul_zero] at hv
    simp only [mul_zero] at hv
    omega
  have hb' := hzb.1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hzd)
  rw [hv,hb] at hu
  have hh := Nat.mul_le_mul hrb.1 (Nat.mul_le_mul htb.1 hb')
  exact False.elim (hu.not_ge hh)


lemma budget {i j l : ℕ} (h1 : 6*i+5*j+2 ≤ 4*l) (h2 : 5*j+5 ≤ 2*l) :
    4 * (i+j) ≤ 3 * (l-1) := by
  omega

-- An integer rank bound from counts at a common threshold.
lemma rank_bound (n x u : ℕ) (D : List ℕ) (hn : D.length = n)
    (hx : ∀ y ∈ D, y ≤ x)
    (hu : ∀ t ∈ D, t * (D.filter fun y => t ≤ y).length ≤ u) :
    D.sum ≤ ∑ i ∈ range n, min x (u / (i+1)) := by
  induction n generalizing D with
  | zero =>
    have he : D = [] := by simpa using hn
    simp [he]
  | succ n ih =>
    have hne : D ≠ [] := by intro he; simp [he] at hn
    let t := D.min hne
    have ht : t ∈ D := List.min_mem hne
    have he : (D.filter fun y => t ≤ y) = D :=
      List.filter_eq_self.mpr fun y hy => decide_eq_true (List.min_le_of_mem hy)
    have hmul := hu t ht
    rw [he,hn] at hmul
    have ht' : t ≤ min x (u / (n+1)) := le_min (hx t ht)
      ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hmul)
    have hr : (D.erase t).length = n := by rw [List.length_erase_of_mem ht,hn]; omega
    have hsum := ih (D.erase t) hr (fun y hy => hx y (List.mem_of_mem_erase hy)) (by
      intro y hy
      have hsub : (D.erase t).Sublist D := List.erase_sublist
      exact (Nat.mul_le_mul_left y (hsub.filter (fun z => decide (y ≤ z))).length_le).trans
        (hu y (List.mem_of_mem_erase hy)))
    rw [sum_range_succ,(List.perm_cons_erase ht).sum_eq,List.sum_cons,add_comm t]
    exact Nat.add_le_add hsum ht'

lemma rank_witness {D : List ℕ} {x : ℕ} (hx : ∀ y ∈ D, y ≤ x)
    (hne : D ≠ []) :
    ∃ t ∈ D, D.sum ≤ ∑ i ∈ range D.length, min x (t * (D.filter fun y => t ≤ y).length / (i+1)) := by
  let f := fun t => t * (D.filter fun y => t ≤ y).length
  have hne' : D.toFinset.Nonempty := ⟨D.min hne,List.mem_toFinset.mpr (List.min_mem hne)⟩
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup D.toFinset hne' f
  refine ⟨t,List.mem_toFinset.mp ht,rank_bound D.length x (f t) D rfl hx ?_⟩
  intro u hu
  exact (le_sup (f := f) (List.mem_toFinset.mpr hu)).trans_eq he

set_option maxHeartbeats 7500000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  let h (p : ℕ) := (p^2+p+1)/3
  let K (p : ℕ) := (h p).primeFactors.filter (fun q => 3*q ≤ 2*p+1)
  let a (p : ℕ) := (K p).card - 1
  let V (p : ℕ) := ∏ r ∈ K p, r
  let Good (p : ℕ) := 729 ≤ p ∧ p.Prime ∧ p % 3 = 1 ∧ (K p).Nonempty
  let Screen (p : ℕ) := ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
  let small : Finset ℕ := {271,409,421,661,673,727}
  let b (p : ℕ) := Nat.log 3 p - 5
  let cost (p q : ℕ) := 5 * a p + b q - b p
  let charges (p : ℕ) (l : List ℕ) := (p::l).zipWith cost (l ++ [0])
  let G (p : ℕ) := 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧ Screen p
  let F := Relation.ReflTransGen (fun p q => G p ∧ q ∈ K p ∧ cost p q = 0)
  let w (e : ℕ × ℕ) := cost e.1 e.2
  let valid (e : ℕ × ℕ) := G e.1 ∧ e.1 < V e.1 ∧ (e.2 = 0 ∨ e.2 ∈ K e.1 ∧ G e.2) ∧ 0 < w e

  have child_facts {p q : ℕ} (hp : Good p) (hs : Screen p) (hq : q ∈ K p) :
      243 ≤ q ∧ q % 3 = 1 ∧ q.Prime ∧ q < p := by
    obtain ⟨hm,hle⟩ := mem_filter.mp hq
    have hb := hs p (mem_insert_self ..) q hm
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hd : q ∣ (p^2+p+1) := by
      rw [(OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq hp.2.2.1).1]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hm) 3
    exact ⟨hb,OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.split_prime hpr (by omega) hd,hpr,by omega⟩

  have prod_bound {p : ℕ} (hp : Good p) : V p ≤ h p := by
    have hpos : p < h p := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_growth hp.2.2.1 hp.2.1.one_lt).1
    have hd : V p ∣ h p := (prod_dvd_prod_of_subset _ _ (fun r : ℕ => r)
      (show K p ⊆ (h p).primeFactors from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
    exact Nat.le_of_dvd (by omega) hd

  -- The sieve tables and product argument are from @MonMothma1ABY's parent reduction.
  have screened {p : ℕ} (hp : Good p) (hs : Screen p) {q : ℕ} (hq : q ∈ K p)
      (hl : q < 729) : q ∈ small := by
    obtain ⟨hb,h3,hpr,_⟩ := child_facts hp hs hq
    have ho := hpr.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨j,hj⟩ : ∃ j : Fin 81, q = 247 + 6*j.val :=
      ⟨⟨(q-247)/6,by omega⟩,by simp only; omega⟩
    have hc : 7 ∣ h q ∨ 13 ∣ h q ∨ 19 ∣ h q ∨ 31 ∣ h q ∨ 37 ∣ h q ∨ 43 ∣ h q ∨
        61 ∣ h q ∨ 73 ∣ h q ∨ 97 ∣ h q ∨ 163 ∣ h q ∨ 181 ∣ h q ∨ q = 631 ∨ q ∈ small := by
      rw [hj] at hpr ⊢
      exact OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1.smallScreen j ((Nat.dvd_prime hpr).mp (Nat.gcd_dvd_left _ _))
        ((Nat.dvd_prime hpr).mp (Nat.gcd_dvd_left _ _))
    have hx : q ∈ insert p (K p ∪ (K p).biUnion K) :=
      mem_insert_of_mem (mem_union_left _ hq)
    have exclude (v : ℕ) (hv : v.Prime) (hle : v < 243) (hd : v ∣ h q) : False :=
      hle.not_ge (hs q hx v (Nat.mem_primeFactors.mpr
        ⟨hv,hd,(lt_trans hpr.pos (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_growth h3 hpr.one_lt).1).ne'⟩))
    rcases hc with a0|a1|a2|a3|a4|a5|a6|a7|a8|a9|a10|h631|hsmall
    · exact False.elim (exclude 7 (by norm_num) (by decide) a0)
    · exact False.elim (exclude 13 (by norm_num) (by decide) a1)
    · exact False.elim (exclude 19 (by norm_num) (by decide) a2)
    · exact False.elim (exclude 31 (by norm_num) (by decide) a3)
    · exact False.elim (exclude 37 (by norm_num) (by decide) a4)
    · exact False.elim (exclude 43 (by norm_num) (by decide) a5)
    · exact False.elim (exclude 61 (by norm_num) (by decide) a6)
    · exact False.elim (exclude 73 (by norm_num) (by decide) a7)
    · exact False.elim (exclude 97 (by norm_num) (by decide) a8)
    · exact False.elim (exclude 163 (by norm_num) (by decide) a9)
    · exact False.elim (exclude 181 (by norm_num) (by decide) a10)
    · rw [h631] at hq
      have h307 : 307 ∈ K 631 := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨by norm_num,by decide,by decide⟩,by decide⟩
      have hz : 307 ∈ insert p (K p ∪ (K p).biUnion K) :=
        mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨631,hq,h307⟩))
      have hf := hs 307 hz 43 (Nat.mem_primeFactors.mpr ⟨by norm_num,by decide,by decide⟩)
      omega
    · exact hsmall

  have child_low {p : ℕ} (hp : Good p) (hs : Screen p) {q : ℕ} (hq : q ∈ K p) : 271 ≤ q := by
    by_cases hl : q < 729
    · have he := screened hp hs hq hl
      simp only [small,mem_insert,mem_singleton] at he
      omega
    · omega

  have subset_prod {p : ℕ} (hp : Good p) (hs : Screen p) {L : Finset ℕ} (hL : L ⊆ K p) :
      729 ^ L.card ≤ 10 * ∏ r ∈ L, r := by
    let w (r : ℕ) := min r 729
    have hD : (∏ _r ∈ small, 729) ≤ 10 * ∏ r ∈ small, w r := by
      norm_num [small,w,min_def]
    have hsub : L ∩ small ⊆ small := inter_subset_right
    have hq : (∏ _r ∈ L ∩ small, 729) ≤ 10 * ∏ r ∈ L ∩ small, w r := by
      apply Nat.le_of_mul_le_mul_left _
        (show 0 < ∏ _r ∈ small \ (L ∩ small), 729 from prod_pos fun _ _ => by decide)
      rw [prod_sdiff hsub]
      refine hD.trans ?_
      rw [← prod_sdiff hsub (f := w),mul_left_comm _ 10]
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (prod_le_prod' fun r _ => min_le_right _ _)
    rw [← prod_const]
    have hr : L ∩ small ⊆ L := inter_subset_left
    rw [← prod_sdiff hr,← prod_sdiff hr (f := fun r : ℕ => r),mul_left_comm 10]
    apply Nat.mul_le_mul _ (hq.trans (Nat.mul_le_mul_left _ (prod_le_prod' fun r _ => min_le_left _ _)))
    apply prod_le_prod'
    intro r hr'
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hr'
    exact le_of_not_gt fun hl => h2 (mem_inter.mpr ⟨h1,screened hp hs (hL h1) hl⟩)

  have single {p : ℕ} (hp : Good p) (hs : Screen p) :
      4 * a p ≤ 3 * (Nat.log 9 p - 1) := by
    have hb := hp.1
    have hh := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq hp.2.2.1).1
    have hu : 10 * h p ≤ 9 * p^2 := by unfold h; nlinarith
    have hm : 729^(K p).card ≤ 9*p^2 :=
      (subset_prod hp hs (L:=K p) Subset.rfl).trans ((Nat.mul_le_mul_left 10 (prod_bound hp)).trans hu)
    have hx : 9^(3*(K p).card) < 9^(1+(Nat.log 9 p+1)*2) := by
      rw [pow_mul,pow_add,pow_mul]
      exact hm.trans_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 9) p) (by decide)) (by decide))
    have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 9)).mp hx
    have hz := (show 3 ≤ Nat.log 9 729 by decide).trans (Nat.log_mono_right hb)
    unfold a
    omega
  -- If p were too small, every child would belong to the six-element
  -- set. The cofactor u would have all its primes in that set too.
  -- Between 727 and 271^3 it must be a product of exactly two.
  have terminal {p : ℕ} (hp : Good p) (hs : Screen p) (hv : V p ≤ p) (ha : 0 < a p) :
      811 * 243 ^ a p ≤ p := by
    by_contra! hlt
    have hc : 2 ≤ (K p).card := by unfold a at ha; omega
    have hsub : K p ⊆ small := by
      intro q hq
      apply screened hp hs hq
      by_contra! hl
      have hq' : 271 ^ a p * 729 ≤ V p := by
        calc
          _ = (∏ _i ∈ (K p).erase q, 271)*729 := by rw [prod_const,card_erase_of_mem hq]
          _ ≤ (∏ i ∈ (K p).erase q, i)*q := Nat.mul_le_mul
            (prod_le_prod' fun r hr => child_low hp hs (mem_erase.mp hr).2) hl
          _ = V p := prod_erase_mul _ _ hq
      have hu : 811 * 243 ^ a p ≤ 271 ^ a p * 729 := by
        obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        rw [hi,pow_succ,pow_succ]
        have hpow := Nat.pow_le_pow_left (by decide : 243 ≤ 271) i
        nlinarith [Nat.zero_le (243^i)]
      omega
    have ht : V p < 811 * 243 ^ ((K p).card-1) := hv.trans_lt hlt
    have table := small_table (K p) (mem_powerset.mpr hsub) hc ht
    have ht' : (a p = 1 ∧ 110839 ≤ V p) ∨ (a p = 2 ∧ V p = 46663219) := by
      unfold a V
      rcases table with h|h
      · left; rw [h.1]; exact ⟨rfl,h.2⟩
      · right; rw [h.1]; exact ⟨rfl,h.2⟩
    have hd : V p ∣ h p := (prod_dvd_prod_of_subset _ _ (fun r : ℕ => r)
      (show K p ⊆ (h p).primeFactors from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
    obtain ⟨u,hu⟩ := hd
    have he : p^2+p+1 = 3 * (V p * u) := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq hp.2.2.1).1.trans (by rw [← hu])
    have hbounds : p < 2 * V p ∧ 727 < u ∧ u < 271^3 := by
      rcases ht' with ⟨he',hv'⟩|⟨he',hv'⟩
      · rw [he'] at hlt
        refine ⟨by omega,?_,?_⟩
        · by_contra! he''
          nlinarith [Nat.mul_le_mul hv he'']
        · by_contra! he''
          nlinarith [Nat.mul_le_mul hv' he'',Nat.pow_le_pow_left hlt.le 2]
      · rw [he'] at hlt
        rw [hv'] at he hv ⊢
        refine ⟨by omega,?_,?_⟩
        · nlinarith [Nat.pow_le_pow_left hv 2]
        · nlinarith [Nat.pow_le_pow_left hlt.le 2]
    have hsmall : 3*u ≤ 2*p+1 := by
      have hv0 : 0 < V p := by omega
      apply Nat.le_of_mul_le_mul_left _ hv0
      have hb := hbounds.1
      nlinarith [Nat.mul_le_mul_left p (show p+1 ≤ 2*V p by omega)]
    obtain ⟨r,hr,t,htt,hrt⟩ := two_factors hbounds.2.1 hbounds.2.2 (by
      intro v hv' hvd
      have hl := Nat.le_of_dvd (by omega : 0 < u) hvd
      have hd : v ∣ h p := hvd.trans (by rw [hu];exact dvd_mul_left _ _)
      have hpos := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_growth hp.2.2.1 hp.2.1.one_lt).1
      exact hsub (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hv',hd,(lt_trans hp.2.1.pos hpos).ne'⟩,by omega⟩))
    have htab := root_table (K p) (mem_powerset.mpr hsub) hc ht r hr t htt
    rw [hrt] at he
    exact htab (by change (Nat.sqrt (3*(V p*(r*t))))^2 + Nat.sqrt (3*(V p*(r*t))) + 1 = _
                   rw [sqrt_poly hp.2.1.pos he];exact he)

  have light_edge {p q : ℕ} (hp : Good p) (hs : Screen p) (hq : q ∈ K p) (hv : V p ≤ p) :
      243^a p * q ≤ p := by
    calc
      _ = (∏ _r ∈ (K p).erase q, 243)*q := by rw [prod_const,card_erase_of_mem hq]
      _ ≤ (∏ r ∈ (K p).erase q, r)*q := Nat.mul_le_mul_right _
        (prod_le_prod' fun r hr => (child_facts hp hs (mem_erase.mp hr).2).1)
      _ = V p := prod_erase_mul _ _ hq
      _ ≤ _ := hv

  -- Telescope the sibling products until the last branching vertex.
  have light_chain (l : List ℕ) (p : ℕ) (hc : (p::l).IsChain (fun x y => y ∈ K x))
      (hg : ∀ r ∈ p::l, Good r) (hs : ∀ r ∈ p::l, Screen r)
      (hv : ∀ r ∈ p::l, V r ≤ r) :
      ((p::l).map a).sum = 0 ∨ 811 * 243 ^ ((p::l).map a).sum ≤ p := by
    induction l generalizing p with
    | nil =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rcases Nat.eq_zero_or_pos (a p) with he|he
      · exact Or.inl he
      · exact Or.inr (terminal (hg _ (by simp)) (hs _ (by simp)) (hv _ (by simp)) he)
    | cons q l ih =>
      obtain ⟨hq,hc'⟩ := List.isChain_cons_cons.mp hc
      have hp := hg p (by simp)
      have hsp := hs p (by simp)
      have hvp := hv p (by simp)
      rw [List.map_cons,List.sum_cons]
      rcases ih q hc' (fun r hr => hg _ (List.mem_cons_of_mem _ hr))
          (fun r hr => hs _ (List.mem_cons_of_mem _ hr)) (fun r hr => hv _ (List.mem_cons_of_mem _ hr)) with hh|hh
      · rw [hh,add_zero]
        rcases Nat.eq_zero_or_pos (a p) with he|he
        · exact Or.inl he
        · exact Or.inr (terminal hp hsp hvp he)
      · right
        rw [pow_add,mul_left_comm]
        exact (Nat.mul_le_mul_left _ hh).trans (light_edge hp hsp hq hvp)

  have sibling {p q : ℕ} (hp : Good p) (hs : Screen p) (hq : q ∈ K p) :
      729^a p * q ≤ 10 * h p := by
    have hm := subset_prod hp hs (erase_subset q (K p))
    rw [card_erase_of_mem hq] at hm
    have ht := Nat.mul_le_mul_right q hm
    rw [mul_assoc 10,prod_erase_mul _ _ hq] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (prod_bound hp))

  -- The head can use the stronger base 729 for its siblings.
  -- The two resulting exponent inequalities are exactly budget above.
  have use_tail {p q j : ℕ} (hp : Good p) (hs : Screen p) (hq : q ∈ K p)
      (hj : j = 0 ∨ 811 * 243^j ≤ q) :
      4 * (a p + j) ≤ 3 * (Nat.log 9 p - 1) := by
    rcases Nat.eq_zero_or_pos j with he|he
    · rw [he,add_zero]
      exact single hp hs
    have hq' := hj.resolve_left he.ne'
    have hqp := (child_facts hp hs hq).2.2.2
    have hp' : 1000 ≤ p := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 243) he
      omega
    have hh : 243 * (10 * h p) < 811 * p^2 := by
      have hhp : p^2+p+1 = 3*h p := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq hp.2.2.1).1
      nlinarith [Nat.mul_le_mul_left p hp']
    have hlog : p < 3^(2*(Nat.log 9 p+1)) := by
      rw [pow_mul]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 9) p
    have hj' : 3^(5*j+6) < 3^(2*(Nat.log 9 p+1)) := by
      rw [pow_add,pow_mul,mul_comm]
      exact (Nat.mul_le_mul_right _ (by decide : 3^6 ≤ 811)).trans_lt
        (hq'.trans_lt (hqp.trans hlog))
    have hw : 3^(6*a p+5*j+5) < 3^(2*(Nat.log 9 p+1)*2) := by
      rw [pow_mul]
      apply lt_trans _ (Nat.pow_lt_pow_left hlog (by decide : 2 ≠ 0))
      suffices ht : 811 * 3^(6*a p+5*j+5) < 811 * p^2 from lt_of_mul_lt_mul_left' ht
      calc
        _ = 243 * (729^a p * (811 * 243^j)) := by
            rw [pow_add,pow_add,pow_mul,pow_mul]
            ring
        _ ≤ 243 * (729^a p * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq')
        _ ≤ 243 * (10 * h p) := Nat.mul_le_mul_left _ (sibling hp hs hq)
        _ < _ := hh
    have hb1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hw
    have hb2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hj'
    exact budget (by omega) (by omega)

  have one_exception {m q : ℕ} {l : List ℕ} (hc : (m::q::l).IsChain (fun x y => y ∈ K x))
      (hg : ∀ r ∈ m::q::l, Good r) (hs : ∀ r ∈ m::q::l, Screen r)
      (hv : ∀ r ∈ q::l, V r ≤ r) :
      4 * ((m::q::l).map a).sum ≤ 3 * (Nat.log 9 m - 1) := by
    obtain ⟨hq,hc'⟩ := List.isChain_cons_cons.mp hc
    have hh := light_chain l q hc' (fun r hr => hg _ (List.mem_cons_of_mem _ hr))
      (fun r hr => hs _ (List.mem_cons_of_mem _ hr)) hv
    rw [List.map_cons,List.sum_cons]
    exact use_tail (hg m (by simp)) (hs m (by simp)) hq hh
  have b_cap {p : ℕ} (hp : Good p) : b p + 4 ≤ 2 * Nat.log 9 p := by
    have hp0 := hp.1
    have hu : 3^(Nat.log 3 p) < 3^(2 * (Nat.log 9 p+1)) := by
      rw [pow_mul]
      exact (Nat.pow_log_le_self 3 (by omega : p ≠ 0)).trans_lt
        (Nat.lt_pow_succ_log_self (by decide : 1 < 9) p)
    have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hu
    have hh := (show 6 ≤ Nat.log 3 729 by decide).trans (Nat.log_mono_right hp0)
    unfold b
    omega

  have travel (l : List ℕ) (p : ℕ) :
      5 * ((p::l).map a).sum ≤ b p + (charges p l).sum := by
    induction l generalizing p with
    | nil =>
      change 5 * (a p + 0) ≤ b p + (cost p 0 + 0)
      unfold cost
      omega
    | cons q l ih =>
      rw [List.map_cons,List.sum_cons]
      change _ ≤ b p + (cost p q + (charges q l).sum)
      specialize ih q
      unfold cost
      omega

  have pay (l : List ℕ) (p : ℕ) (hp : Good p)
      (h : 4 * (charges p l).sum ≤ 7 * Nat.log 9 p + 1) :
      4 * ((p::l).map a).sum ≤ 3 * (Nat.log 9 p - 1) := by
    have := b_cap hp
    have := travel l p
    omega

  have free_edge {p q : ℕ} (hp : Good p) (hs : Screen p) (hq : q ∈ K p) (hv : V p ≤ p) :
      cost p q = 0 := by
    have hq0 := (child_facts hp hs hq).1
    have hh := (show 5 ≤ Nat.log 3 243 by decide).trans (Nat.log_mono_right hq0)
    have hm : 3^(5 * a p + Nat.log 3 q) ≤ p := by
      rw [pow_add,pow_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 (by omega : q ≠ 0))).trans
        (light_edge hp hs hq hv)
    have := Nat.le_log_of_pow_le (by decide : 1 < 3) hm
    unfold cost b
    omega

  have free_end {p : ℕ} (hp : Good p) (hs : Screen p) (hv : V p ≤ p) :
      cost p 0 = 0 := by
    have h0 : b 0 = 0 := by change Nat.log 3 0 - 5 = 0; decide
    unfold cost
    rw [h0]
    rcases Nat.eq_zero_or_pos (a p) with he|he
    · omega
    have hm : 3^(5 + 5 * a p) ≤ p := by
      rw [pow_add,pow_mul]
      exact (Nat.mul_le_mul_right _ (by decide : 3^5 ≤ 811)).trans (terminal hp hs hv he)
    have := Nat.le_log_of_pow_le (by decide : 1 < 3) hm
    unfold b
    omega
  have bundle {p : ℕ} (hg : Good p) (hs : Screen p) : G p :=
    ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,hs⟩

  -- Retain just the positive charges, preserving the intervening
  -- reachability and the sum. The empty list also records how to
  -- reach a vertex with a large child product if there is one.
  have compress (l : List ℕ) (p : ℕ) (hc : (p::l).IsChain (fun x y => y ∈ K x))
      (hg : ∀ r ∈ p::l, Good r) (hs : ∀ r ∈ p::l, Screen r) :
      ∃ E : List (ℕ × ℕ),
        (∀ u v, F v p → ((u,v)::E).IsChain (fun e f => F e.2 f.1)) ∧
        (∀ e ∈ E, valid e ∧ e.1 ≤ p) ∧ (charges p l).sum = (E.map w).sum ∧
        (E = [] → (∀ r ∈ p::l, V r ≤ r) ∨ ∃ r, F p r ∧ G r ∧ r < V r) := by
    induction l generalizing p with
    | nil =>
      have hp := hg p (by simp)
      have hsp := hs p (by simp)
      have gp := bundle hp hsp
      rcases Nat.eq_zero_or_pos (cost p 0) with he|he
      · refine ⟨[],fun _ _ _ => List.IsChain.singleton _,by simp,?_,?_⟩
        · change cost p 0 + 0 = 0
          omega
        · intro _
          by_cases hv : V p ≤ p
          · left; simpa using hv
          · exact Or.inr ⟨p,Relation.ReflTransGen.refl,gp,by omega⟩
      · have hv : p < V p := lt_of_not_ge fun h => he.ne' (free_end hp hsp h)
        refine ⟨[(p,0)],fun _ _ hf => List.IsChain.cons_cons hf (List.IsChain.singleton _),?_,rfl,by simp⟩
        intro e hem
        obtain rfl := List.mem_singleton.mp hem
        exact ⟨⟨gp,hv,Or.inl rfl,he⟩,le_rfl⟩
    | cons q l ih =>
      have hp := hg p (by simp)
      have hsp := hs p (by simp)
      have gp := bundle hp hsp
      obtain ⟨hq,hc'⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨E,hcE,hvE,hzE,heE⟩ := ih q hc' (fun r hr => hg r (List.mem_cons_of_mem _ hr))
        (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      have hvE' : ∀ e ∈ E, valid e ∧ e.1 ≤ p := fun e hem =>
        ⟨(hvE e hem).1,(hvE e hem).2.trans (child_facts hp hsp hq).2.2.2.le⟩
      rcases Nat.eq_zero_or_pos (cost p q) with he|he
      · have hbridge : G p ∧ q ∈ K p ∧ cost p q = 0 := ⟨gp,hq,he⟩
        refine ⟨E,fun u v hv => hcE u v (Relation.ReflTransGen.tail hv hbridge),hvE',?_,?_⟩
        · change cost p q + (charges q l).sum = _
          rw [he,zero_add,hzE]
        · intro hn
          by_cases hv : V p ≤ p
          · rcases heE hn with hall|⟨r,hr,gr,hrv⟩
            · left
              intro r hr
              rcases List.mem_cons.mp hr with rfl|hr
              · exact hv
              · exact hall r hr
            · exact Or.inr ⟨r,Relation.ReflTransGen.head hbridge hr,gr,hrv⟩
          · exact Or.inr ⟨p,Relation.ReflTransGen.refl,gp,by omega⟩
      · have hv : p < V p := lt_of_not_ge fun h => he.ne' (free_edge hp hsp hq h)
        refine ⟨(p,q)::E,?_,?_,?_,by simp⟩
        · intro u v hf
          exact List.IsChain.cons_cons hf (hcE p q Relation.ReflTransGen.refl)
        · intro e hem
          rcases List.mem_cons.mp hem with rfl|h
          · exact ⟨⟨gp,hv,Or.inr ⟨hq,bundle (hg q (by simp)) (hs q (by simp))⟩,he⟩,le_rfl⟩
          · exact hvE' _ h
        · change cost p q + (charges q l).sum = cost p q + (E.map w).sum
          rw [hzE]

  -- For N marked positions, discard all children below 3^(6*N).
  -- Each other sibling consumes 6*N units of logarithm.
  have large_edge {p q N L : ℕ} (hp : Good p) (hs : Screen p)
      (hl : Nat.log 9 p ≤ L) (hn : 2 ≤ N) (hnext : q = 0 ∨ q ∈ K p) :
      6*N * cost p q ≤ 30*N*3^(6*N) + 10*L + 55 := by
    let C := 3^(6*N)
    let T := (K p).erase q
    let S := T \ range C
    have he : a p ≤ T.card := by
      unfold a T
      by_cases hq : q ∈ K p
      · rw [card_erase_of_mem hq]
      · rw [erase_eq_of_notMem hq]; omega
    have hcov : T ⊆ S ∪ range C := by
      intro r hr
      by_cases h : r ∈ range C
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hr,h⟩)
    have ha : a p ≤ S.card + C := by
      have hh := (he.trans (card_le_card hcov)).trans (card_union_le _ _)
      rwa [card_range] at hh
    have hmul : C^S.card ≤ ∏ r ∈ T, r := by
      have hsub : S ⊆ T := sdiff_subset
      have hx : C^S.card ≤ ∏ r ∈ S, r := by
        rw [← prod_const]
        exact prod_le_prod' fun r hr => le_of_not_gt fun h =>
          (mem_sdiff.mp hr).2 (mem_range.mpr h)
      have hpos : 0 < ∏ r ∈ T, r := prod_pos fun r hr =>
        (child_facts hp hs (mem_erase.mp hr).2).2.2.1.pos
      exact hx.trans (Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ (fun r => r) hsub))
    have hh : 3^(6*N*S.card + b q) ≤ h p := by
      rw [pow_add,pow_mul]
      apply le_trans _ (prod_bound hp)
      rcases hnext with rfl|hq
      · have h0 : b 0 = 0 := by change Nat.log 3 0 - 5 = 0; decide
        rw [h0,pow_zero,mul_one]
        have hz : 0 ∉ K p := fun h => (child_facts hp hs h).2.2.1.ne_zero rfl
        unfold T at hmul
        rw [erase_eq_of_notMem hz] at hmul
        exact hmul
      · have hqq : 3^b q ≤ q := (Nat.pow_le_pow_right (by decide : 0 < 3)
          (show b q ≤ Nat.log 3 q from Nat.sub_le _ _)).trans
            (Nat.pow_log_le_self 3 (child_facts hp hs hq).2.2.1.ne_zero)
        exact (Nat.mul_le_mul hmul hqq).trans_eq (prod_erase_mul _ _ hq)
    have hu : h p < 3^((Nat.log 3 p + 1)*2) := by
      rw [pow_mul]
      exact (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_growth hp.2.2.1 hp.2.1.one_lt).2.trans
        (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 3) p) (by decide))
    have hu' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (hh.trans_lt hu)
    have hb : b q ≤ b p := by
      have hqp : q ≤ p := hnext.elim (fun h => by omega) (fun h => (child_facts hp hs h).2.2.2.le)
      exact Nat.sub_le_sub_right (Nat.log_mono_right hqp) _
    have hw : 6*N*a p + b q ≤ 6*N*C + 2*b p + 11 := by
      have hh' := Nat.mul_le_mul_left (6*N) ha
      rw [mul_add] at hh'
      unfold b at hu' ⊢
      omega
    have hbp := b_cap hp
    have hconv : cost p q = 0 ∨ cost p q + b p = 5*a p + b q := by unfold cost; omega
    change 6*N * cost p q ≤ 30*N*C + 10*L + 55
    rcases hconv with h|h
    · rw [h,mul_zero]; omega
    · have hgap : 5*(b p - b q) ≤ 6*N*(b p - b q) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_sub 5 (b p) (b q),Nat.mul_sub (6*N) (b p) (b q)] at hgap
      have heq := congrArg (fun z : ℕ => 6*N*z) h
      have hg' : 5*b p + 6*N*b q ≤ 6*N*b p + 5*b q := by
        have hb1 := Nat.mul_le_mul_left 5 hb
        have hb2 := Nat.mul_le_mul_left (6*N) hb
        omega
      nlinarith only [hg',heq,hw,hbp,hl]

  have list_estimate {E : List (ℕ × ℕ)} {N U : ℕ}
      (hu : ∀ e ∈ E, 6*N * w e ≤ U) :
      6*N * (E.map w).sum ≤ E.length * U := by
    induction E with
    | nil => simp
    | cons e E ih =>
      rw [List.map_cons,List.sum_cons,mul_add,List.length_cons,add_mul,one_mul,add_comm _ U]
      exact Nat.add_le_add (hu e (by simp)) (ih fun f hf => hu _ (List.mem_cons_of_mem _ hf))

  -- First discharge high inputs relative to the number of charges,
  -- then tails of arbitrary length with every child product at most
  -- its input. Only now use the two arithmetic hypotheses.
  have finish {m q : ℕ} {l : List ℕ}
      (hc : (m::q::l).IsChain (fun x y => y ∈ K x))
      (hg : ∀ r ∈ m::q::l, Good r) (hs : ∀ r ∈ m::q::l, Screen r)
      (hv : m < V m) (hd : 3 * (Nat.log 9 m - Nat.log 9 q) < 4 * a m) :
      4 * ((m::q::l).map a).sum ≤ 3 * (Nat.log 9 m - 1) := by
    have gm := bundle (hg m (by simp)) (hs m (by simp))
    obtain ⟨hq,hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨E,he,hedata,hz,hempty⟩ := compress l q hc'
      (fun r hr => hg _ (List.mem_cons_of_mem _ hr)) (fun r hr => hs _ (List.mem_cons_of_mem _ hr))
    have hlink := he m q Relation.ReflTransGen.refl

    have hvalid : ∀ e ∈ E, valid e := fun e hem => (hedata e hem).1
    let N := max 2 (E.length+1)
    have hn : 2 ≤ N := le_max_left _ _
    by_cases hbig : 60*N*3^(6*N)+120 ≤ Nat.log 9 m
    · let U := 30*N*3^(6*N) + 10*Nat.log 9 m + 55
      have h0 : 6*N*cost m q ≤ U := large_edge (hg m (by simp)) (hs m (by simp)) le_rfl hn (Or.inr hq)
      have hu : ∀ e ∈ E, 6*N*w e ≤ U := by
        intro e hem
        obtain ⟨⟨gp,_,hy,_⟩,hmp⟩ := hedata e hem
        obtain ⟨hp0,hpr,h3,hne,hsc⟩ := gp
        have hp : Good e.1 := ⟨hp0,hpr,h3,hne⟩
        have hl : Nat.log 9 e.1 ≤ Nat.log 9 m := Nat.log_mono_right (hmp.trans (child_facts (hg m (by simp)) (hs m (by simp)) hq).2.2.2.le)
        exact large_edge hp hsc hl hn (hy.imp_right fun h => h.1)
      have hall : 6*N*(charges m (q::l)).sum ≤ N*U := by
        change 6*N*(cost m q + (charges q l).sum) ≤ _
        rw [hz,mul_add,add_comm]
        have hn' : E.length+1 ≤ N := le_max_right _ _
        exact (Nat.add_le_add (list_estimate hu) h0).trans
          (by simpa only [add_mul,one_mul] using Nat.mul_le_mul_right U hn')
      have hsu : 6 * (charges m (q::l)).sum ≤ U := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < N by omega)
        rwa [← mul_assoc,mul_comm N 6]
      apply pay _ m (hg m (by simp))
      unfold U at hsu
      nlinarith only [hsu,hbig]
    have hsmall : Nat.log 9 m < 60*N*3^(6*N)+120 := lt_of_not_ge hbig
    by_cases hlight : ∀ r ∈ q::l, V r ≤ r
    · exact one_exception hc hg hs hlight
    let B := 5 * (3 * (Nat.log 9 m - 1) / 4) + 4
    have pair (hlen : E.length < 2) (r s : ℕ) (hf : F q r) (gr : G r) (hr : r < V r) (hstep : s = 0 ∨ s ∈ K r ∧ G s) :
        b m + cost m q + cost r s ≤ B :=
      h1 m q r s gm hq hv hd (by rw [show N = 2 by unfold N; omega] at hsmall; exact hsmall) hf gr hr hstep
    have aggregate : b m + cost m q + (E.map w).sum ≤ B := by
      by_cases hlen : 2 ≤ E.length
      · let D := E.map w
        have hlength : D.length = E.length := List.length_map w
        have hne : D ≠ [] := by intro e; rw [e,List.length_nil] at hlength; omega
        let x := D.max hne
        have hx : x ∈ D := List.max_mem hne
        have hx' : ∀ y ∈ D, y ≤ x := fun _ hy => List.le_max_of_mem hy
        have hn : (D.erase x).length = E.length-1 := by rw [List.length_erase_of_mem hx,hlength]
        have hn' : D.erase x ≠ [] := by intro e; rw [e,List.length_nil] at hn; omega
        let m₂ := (D.erase x).toFinset.sup id
        obtain ⟨t,ht,ht'⟩ := rank_witness (x := m₂)
          (fun y hy => le_sup (f := id) (List.mem_toFinset.mpr hy)) hn'
        rw [hn] at ht'
        have hest : b m + cost m q + x +
            (∑ i ∈ range (E.length-1), min m₂ (t*((D.erase x).filter fun y => t ≤ y).length/(i+1))) ≤ B :=
          h2 m q E gm hq hv hd hlen (by rw [show N = E.length+1 by unfold N; omega] at hsmall; exact hsmall) hlink hvalid x hx hx' t ht
        change b m + cost m q + D.sum ≤ B
        rw [(List.perm_cons_erase hx).sum_eq,List.sum_cons,← add_assoc]
        exact (Nat.add_le_add_left ht' _).trans hest
      · cases E with
        | nil =>
          obtain ⟨r,hf,gr,hr⟩ := (hempty rfl).resolve_left hlight
          have hb := pair (by simp) r 0 hf gr hr (Or.inl rfl)
          exact (Nat.add_le_add_left (Nat.zero_le (cost r 0)) _).trans hb
        | cons e es =>
          have he : es = [] := by
            by_contra hn
            have hz : es.length ≠ 0 := by simpa using hn
            simp only [List.length_cons] at hlen
            omega
          subst es
          obtain ⟨gr,hr,hstep,_⟩ := hvalid e (by simp)
          rw [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
          exact pair (by simp) e.1 e.2 (List.isChain_cons_cons.mp hlink).1 gr hr hstep
    have hwalk := travel (q::l) m
    change 5 * ((m::q::l).map a).sum ≤ b m + (cost m q + (charges q l).sum) at hwalk
    rw [hz,← add_assoc] at hwalk
    unfold B at aggregate
    omega

  intro m q l _ _ hc hg hs hv hd
  exact finish (m := m) (q := q) (l := l) hc hg hs hv hd

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
