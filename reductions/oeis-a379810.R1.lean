import OMAStatements.S_oeis_a379810

-- Reduction oeis-a379810.R1 of A379810: Composite numbers in A381019 which are immediately followed by another composite number, in order of their appearance.
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A379810 (statement by @max-otc)
-- Source: https://oeis.org/A381019/a381019_1.txt (Russ Cox, eventual occurrence)
-- Earlier notes by @jh005479-sudo, @wzwzwz9394 and @huynd2210 discuss
-- permutation and global density estimates, and interference between candidates.

namespace OMA.R_oeis_a379810_R1

open OMA.S_oeis_a379810

/-- Greedy freshness and positivity, together with Cox's occurrence theorem. -/
def H1 : Prop := Set.BijOn a (Set.Ioi 0) (Set.Ioi 0)

/-- Local lower bounds on the time needed to traverse an interval of prime values.
The witnesses may enclose many primes. No individual gap needs to be located. -/
def H2 : Prop :=
  let pos := fun p : ℕ => sInf {i : ℕ | 0 < i ∧ a i = p}
  ∀ k : ℕ, 1 ≤ k → ∃ p q b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    ((Finset.Ioo p q).filter Nat.Prime).card < b ∧ pos p + b * k < pos q

lemma past {x n : ℕ} (h : x ∈ seqList n) :
    ∃ j, 0 < j ∧ j ≤ n ∧ a j = x := by
  induction n with
  | zero => simp [seqList] at h
  | succ n ih =>
    rw [seqList, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨n + 1, Nat.succ_pos _, le_rfl, h.symm⟩
    · obtain ⟨j, hj, hjn, e⟩ := ih h
      exact ⟨j, hj, by omega, e⟩

/-- A missing prime is eligible. A previous multiple would either be the prime
itself or an earlier term exceeding it, to which the same argument applies. -/
private lemma beforePrime (bij : H1) {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hn : 0 < n) (hpn : p < a n) : ∃ t, 0 < t ∧ t < n ∧ a t = p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra missing
    have free (x : ℕ) (hx : x ∈ seqList (n - 1)) : ¬ p ∣ x := by
      obtain ⟨j, hj, hjn, rfl⟩ := past hx
      intro hd
      have lt : j < n := by omega
      have hpos : 0 < a j := bij.1 hj
      rcases (Nat.le_of_dvd hpos hd).eq_or_lt with he | h
      · exact missing ⟨j, hj, lt, he.symm⟩
      · obtain ⟨t, ht, htj, et⟩ := ih j lt hj h
        exact missing ⟨t, ht, by omega, et⟩
    have hle : a n ≤ p := by
      unfold a step
      apply Nat.sInf_le
      refine ⟨hp.pos, fun hm => free p hm dvd_rfl, ?_⟩
      intro i hi bound
      have hl : i - 1 < (seqList (n - 1)).length := by omega
      apply hp.coprime_iff_not_dvd.mpr
      apply free
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    exact hpn.not_ge hle

private lemma prime_record (bij : H1) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) (hj : (a j).Prime) : a i < a j := by
  have jp := lt_trans hi hij
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · exact h
  · exact (hij.ne (bij.2.1 hi jp h)).elim
  · obtain ⟨t, ht, hti, htj⟩ := beforePrime bij hj i hi h
    have eq : t = j := bij.2.1 ht jp htj
    omega

private lemma gt_one (bij : H1) {i : ℕ} (hi : 1 < i) : 1 < a i := by
  have h1 : a 1 ≤ 1 := by
    unfold a step
    apply Nat.sInf_le
    refine ⟨by decide, by simp [seqList], ?_⟩
    intro j hj bound
    have hj0 : j ≤ 0 := by simpa [seqList] using bound
    omega
  have ip : 0 < i := by omega
  have ipos : 0 < a i := bij.1 ip
  have one : 0 < a 1 := bij.1 (show 0 < (1 : ℕ) by decide)
  have hne : a 1 ≠ a i := fun e => hi.ne (bij.2.1 (show 0 < (1 : ℕ) by decide) ip e)
  omega

private lemma occurs (bij : H1) {p : ℕ} (hp : p.Prime) :
    let t := sInf {i : ℕ | 0 < i ∧ a i = p}
    0 < t ∧ a t = p := by
  obtain ⟨n, hn, he⟩ := bij.2.2 (show p ∈ Set.Ioi (0 : ℕ) from hp.pos)
  have h : {i : ℕ | 0 < i ∧ a i = p}.Nonempty := ⟨n, hn, he⟩
  exact Nat.sInf_mem h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379810.main := by
  intro bij dist k hk
  classical
  obtain ⟨p, q, b, hp, hq, _, small, gap⟩ := dist k hk
  let l := sInf {i : ℕ | 0 < i ∧ a i = p}
  let r := sInf {i : ℕ | 0 < i ∧ a i = q}
  change l + b * k < r at gap
  obtain ⟨hl, el⟩ : 0 < l ∧ a l = p := occurs bij hp
  obtain ⟨_, er⟩ : 0 < r ∧ a r = q := occurs bij hq
  by_contra norun
  -- Every one of b disjoint blocks strictly between these times contains a prime.
  have piece (j : Fin b) : ∃ t : ℕ,
      l + j.val * k < t ∧ t ≤ l + (j.val + 1) * k ∧ (a t).Prime := by
    by_contra no
    apply norun
    refine ⟨l + j.val * k + 1, by omega, ?_⟩
    intro i hi
    refine ⟨gt_one bij (by omega), fun h => no ?_⟩
    refine ⟨l + j.val * k + 1 + i, by omega, ?_, h⟩
    rw [Nat.add_mul, one_mul]
    omega
  choose t low up pr using piece
  have first (j : Fin b) : l < t j := by
    have := low j
    omega
  have last (j : Fin b) : t j < r := by
    have h := Nat.mul_le_mul_right k (show j.val + 1 ≤ b from j.isLt)
    have := up j
    omega
  have increasing : StrictMono t := by
    intro i j ij
    have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from ij)
    have := up i
    have u := low j
    omega
  let f := fun j : Fin b => a (t j)
  have inj : Function.Injective f := by
    intro i j he
    exact increasing.injective (bij.2.1 (lt_trans hl (first i)) (lt_trans hl (first j)) he)
  -- Prime records put all these distinct values inside the open value interval.
  have sub : Finset.univ.image f ⊆ (Finset.Ioo p q).filter Nat.Prime := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hleft := prime_record bij hl (first j) (pr j)
    have rightprime : (a r).Prime := by rw [er]; exact hq
    have hright := prime_record bij (lt_trans hl (first j)) (last j) rightprime
    rw [el] at hleft
    rw [er] at hright
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hleft, hright⟩, pr j⟩
  have hcard := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact small.not_ge hcard

end OMA.R_oeis_a379810_R1
