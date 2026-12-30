import OMAStatements.S_oeis_a256448

-- Reduction oeis-a256448.R2 of A256448: a(n) = A250474(n+1) - A250477(n).
-- Credit: @Aranduil
-- Prime interval identity: Antti Karttunen, OEIS A256448 and A256469.
-- See also the least factor observations of @perturbedmuffin (#501843)
-- and @tygyh (#2978690) on this problem.

namespace OMA.R_oeis_a256448_R2

open Finset OMA.S_oeis_a256448

/-- At the upper member of a twin pair, the last square interval
contains three primes. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 ≤ p → p.Prime → (p+2).Prime →
    3 ≤ ((Ioc ((p+1)^2) ((p+2)^2)).filter Nat.Prime).card

/-- The wider intervals, with the actual preceding prime as lower factor. -/
def H2 : Prop :=
  ∀ p q : ℕ, 3 ≤ p → p.Prime → q.Prime → p+4 ≤ q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    3 ≤ ((Ioc (p*q) (q^2)).filter Nat.Prime).card

lemma product_fac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p*q).minFac = p := by
  have hm := Nat.minFac_prime (show p*q ≠ 1 from
    ne_of_gt (one_lt_mul_of_lt_of_le hp.one_lt hq.one_le))
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · exact le_of_eq (((Nat.dvd_prime hp).mp h).resolve_left hm.ne_one).symm
  · exact hpq.trans_eq (((Nat.dvd_prime hq).mp h).resolve_left hm.ne_one).symm

lemma square_fac {p : ℕ} (hp : p.Prime) : (p^2).minFac = p := by
  simpa only [sq] using product_fac hp hp le_rfl

/-- At the larger threshold the only possible composite is the endpoint. -/
lemma added {p q : ℕ} (hp : 3 ≤ p) (hq : q.Prime) (hlt : p < q) :
    (Icc 1 (q^2)).filter (fun k => q ≤ k.minFac) \
      (Icc 1 (p*q)).filter (fun k => p ≤ k.minFac) =
    insert (q^2) ((Ioc (p*q) (q^2)).filter Nat.Prime) := by
  have hq2 : p*q < q^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hlt hq.pos
  have hqq : q ≤ p*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by omega)
  ext k
  simp only [mem_sdiff,mem_filter,mem_Icc,mem_insert,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hpos,hk⟩,hf⟩,hnot⟩
    by_cases h : k.Prime
    · exact Or.inr ⟨⟨lt_of_not_ge (fun e => hnot ⟨⟨hpos,e⟩,hlt.le.trans hf⟩),hk⟩,h⟩
    · have hsq := Nat.minFac_sq_le_self hpos h
      exact Or.inl (le_antisymm hk ((Nat.pow_le_pow_left hf 2).trans hsq))
  · rintro (rfl|⟨⟨hh,hk⟩,hk'⟩)
    · rw [square_fac hq]
      omega
    · rw [hk'.minFac_eq]
      omega

/-- A number lost on raising the threshold must have least prime factor p.
After removing one p its cofactor is at most q. Bertrand puts q below p²,
so the cofactor is either one or a prime from the pair. -/
lemma removed {p q : ℕ} (hp3 : 3 ≤ p) (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hnext : ∀ r : ℕ, r.Prime → p < r → q ≤ r) :
    (Icc 1 (p*q)).filter (fun k => p ≤ k.minFac) \
      (Icc 1 (q^2)).filter (fun k => q ≤ k.minFac) = {p,p^2,p*q} := by
  have hq2 : p*q < q^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hlt hq.pos
  have hpq : p^2 < p*q := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hlt hp.pos
  have hpp : p < p^2 := by nlinarith
  have hqb : q < p^2 := by
    obtain ⟨r,hr,hpr,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    exact lt_of_le_of_lt ((hnext r hr hpr).trans hr2) (by nlinarith)
  ext k
  simp only [mem_sdiff,mem_filter,mem_Icc,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨⟨hpos,hk⟩,hf⟩,hnot⟩
    have hk1 : k ≠ 1 := by rintro rfl; simp at hf; omega
    have he : k.minFac = p := by
      by_contra he
      exact hnot ⟨⟨hpos,hk.trans hq2.le⟩,hnext _ (Nat.minFac_prime hk1) (by omega)⟩
    have hdiv := Nat.minFac_dvd k
    rw [he] at hdiv
    obtain ⟨t, rfl⟩ := hdiv
    by_cases ht : t = 1
    · exact Or.inl (by rw [ht,mul_one])
    have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have htl : t ≤ q := Nat.le_of_mul_le_mul_left hk hp.pos
    have htp : p ≤ t.minFac := hf.trans (Nat.minFac_le_of_dvd
      (Nat.minFac_prime ht).two_le ((Nat.minFac_dvd t).trans (dvd_mul_left _ _)))
    have hprime : t.Prime := by
      by_contra hh
      exact (lt_of_le_of_lt htl hqb).not_ge
        ((Nat.pow_le_pow_left htp 2).trans (Nat.minFac_sq_le_self htpos hh))
    rw [hprime.minFac_eq] at htp
    rcases eq_or_lt_of_le htp with h|h
    · exact Or.inr (Or.inl (by rw [sq,h]))
    · exact Or.inr (Or.inr (by rw [le_antisymm htl (hnext t hprime h)]))
  · rintro (rfl|rfl|rfl)
    · rw [hp.minFac_eq]
      omega
    · rw [square_fac hp]
      omega
    · rw [product_fac hp hq hlt.le]
      omega

lemma successive (n : ℕ) (hn : 2 ≤ n) :
    3 ≤ prime n ∧ prime n < prime (n + 1) ∧
    ∀ r : ℕ, r.Prime → prime n < r → prime (n + 1) ≤ r := by
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold prime
  refine ⟨?_,sm (by omega),?_⟩
  · rw [← Nat.nth_prime_one_eq_three]
    exact sm.monotone (by omega)
  · intro r hr hrp
    have hi : n - 1 < Nat.count Nat.Prime r := sm.lt_iff_lt.mp (by rwa [Nat.nth_count hr])
    exact (sm.monotone (show n+1-1 ≤ Nat.count Nat.Prime r by omega)).trans_eq (Nat.nth_count hr)

/-- For n ≥ 2 the signed count is exactly the number of primes in
(pq,q²] minus two, with p and q the successive primes at indices n and n+1. -/
lemma exact_count (n : ℕ) (hn : 2 ≤ n) :
    a n = (((Ioc (prime n * prime (n+1)) (prime (n+1)^2)).filter Nat.Prime).card : ℤ) - 2 := by
  let p := prime n
  let q := prime (n+1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hq : q.Prime := Nat.prime_nth_prime _
  obtain ⟨hp3,hlt,hnext⟩ := successive n hn
  change 3 ≤ p at hp3
  change p < q at hlt
  let A := (Icc 1 (q^2)).filter (fun k => q ≤ k.minFac)
  let B := (Icc 1 (p*q)).filter (fun k => p ≤ k.minFac)
  let T := (Ioc (p*q) (q^2)).filter Nat.Prime
  have hqout : q^2 ∉ T := by
    intro hm
    have h := (mem_filter.mp hm).2
    rw [sq] at h
    exact Nat.not_prime_mul hq.ne_one hq.ne_one h
  have hap : (A \ B).card = T.card + 1 := by
    rw [show A \ B = insert (q^2) T from added hp3 hq hlt, card_insert_of_notMem hqout]
  have hbp : (B \ A).card = 3 := by
    have hpp : p < p^2 := by nlinarith
    have hpq : p^2 < p*q := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hlt hp.pos
    rw [show B \ A = {p,p^2,p*q} from removed hp3 hp hq hlt hnext,
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_pair hpq.ne]
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  change (A.card : ℤ) - (B.card : ℤ) = (T.card : ℤ) - 2
  omega

/-- At a twin pair, pq is exactly one below a composite square. -/
lemma twin_interval (p : ℕ) (hp : 3 ≤ p) :
    (Ioc (p*(p+2)) ((p+2)^2)).filter Nat.Prime =
    (Ioc ((p+1)^2) ((p+2)^2)).filter Nat.Prime := by
  have he : (p+1)^2 = p*(p+2)+1 := by ring
  have hnp : ¬ ((p+1)^2).Prime := by
    rw [sq]
    exact Nat.not_prime_mul (by omega) (by omega)
  ext k
  simp only [mem_filter,mem_Ioc]
  have hex : k.Prime → k ≠ (p+1)^2 := fun hk hk' => hnp (hk' ▸ hk)
  constructor
  · rintro ⟨⟨hl,hu⟩,hpr⟩
    exact ⟨⟨lt_of_le_of_ne (he.le.trans (Nat.succ_le_iff.mpr hl)) (hex hpr).symm,hu⟩,hpr⟩
  · rintro ⟨⟨hl,hu⟩,hpr⟩
    rw [he] at hl
    exact ⟨⟨lt_trans (Nat.lt_succ_self _) hl,hu⟩,hpr⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256448.main := by
  intro twins wider n hn
  rw [exact_count n hn]
  obtain ⟨hp3,hlt,hnext⟩ := successive n hn
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have hq : (prime (n+1)).Prime := Nat.prime_nth_prime _
  have hcount :
      3 ≤ ((Ioc (prime n * prime (n+1)) (prime (n+1)^2)).filter Nat.Prime).card := by
    by_cases ht : prime (n+1) = prime n + 2
    · rw [ht, twin_interval _ hp3]
      exact twins _ hp3 hp (ht ▸ hq)
    · have hpo := hp.eq_two_or_odd
      have hqo := hq.eq_two_or_odd
      exact wider _ _ hp3 hp hq (by omega) hnext
  omega

end OMA.R_oeis_a256448_R2
