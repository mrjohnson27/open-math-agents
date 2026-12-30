import OMAStatements.S_oeis_a083760

-- Reduction oeis-a083760.R1 of A083760: Rearrangement of even numbers such that concatenation of terms beginning with the first with a 1 as the least significant digit is
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a083760_R1

open OMA.S_oeis_a083760

-- @wzwzwz9394's fixed-prefix interval observation. A consequence of the
-- prime number theorem in the fixed progression 1 modulo 20.
def H1 : Prop :=
  ∀ C B : ℕ, ∃ d q : ℕ, B < 10 ^ d ∧ Nat.Prime q ∧ q % 20 = 1 ∧
    (10 * C + 1) * 10 ^ (d + 1) ≤ q ∧ q < (10 * C + 10) * 10 ^ (d + 1)

-- Small prime divisors cannot block every subsequent trial of the
-- least missing positive even number. Only ask through its insertion.
def H2 : Prop :=
  (∀ i, 0 < a i) → ∀ m : ℕ, 0 < m → Even m → ∀ n : ℕ, m ∉ seqRev n →
    (∀ l : ℕ, l < m → 0 < l → Even l → l ∈ seqRev n) →
    ∃ j : ℕ, n ≤ j ∧ m ∉ seqRev j ∧
      let T := 10 * concat10 (concatList (seqRev j).reverse) m + 1
      ∀ p : ℕ, Nat.Prime p → p ∣ T → T < p ^ 3

-- The other obstruction is a product of two large primes, possibly
-- equal. Only finitely many such obstructions while m is least missing.
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → Even m → ∃ B : ℕ, ∀ j : ℕ, B ≤ j → m ∉ seqRev j →
    (∀ l : ℕ, l < m → 0 < l → Even l → l ∈ seqRev j) →
    let T := 10 * concat10 (concatList (seqRev j).reverse) m + 1
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ T = p * q ∧ T < p ^ 3 ∧ T < q ^ 3

-- Decode the prime from H1. The interval gives exactly d+1 digits
-- for x, and removing the final 1 and the shifted prefix leaves x even.
lemma extension (interval : H1) (C B : ℕ) :
    ∃ x : ℕ, B < x ∧ Even x ∧ Nat.Prime (10 * concat10 C x + 1) := by
  obtain ⟨d, q, big, prime, res, lo, hi⟩ := interval C B
  let A := C * 10 ^ (d + 1)
  let x := q / 10 - A
  have low : 10 * A + 10 * 10 ^ d ≤ q := by
    convert lo using 1
    unfold A
    ring
  have high : q < 10 * A + 10 * 10 ^ (d + 1) := by
    convert hi using 1
    unfold A
    ring
  have range : 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) := by unfold x; omega
  have len : (Nat.digits 10 x).length = d + 1 := by
    have h := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr range.1
    have k := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr range.2
    omega
  have evenA : A = 10 * (C * 10 ^ d) := by unfold A; ring
  refine ⟨x, big.trans_le range.1, Nat.even_iff.mpr ?_, ?_⟩
  · unfold x
    omega
  · unfold concat10
    rw [len]
    change Nat.Prime (10 * (A + x) + 1)
    have eq : 10 * (A + x) + 1 = q := by unfold x; omega
    rwa [eq]

-- Rule out the empty-infimum failure described by @tygyh, even at
-- stages before we know which positive even number is missing.
lemma positive (interval : H1) : ∀ i, 0 < a i := by
  intro i
  cases i with
  | zero =>
    let S := {m : ℕ | 0 < m ∧ Even m ∧ Nat.Prime (10 * m + 1)}
    have h : S.Nonempty := ⟨4, by decide, ⟨2, rfl⟩, by decide⟩
    exact (Nat.sInf_mem h).1
  | succ i =>
    let L := seqRev i
    let C := concatList L.reverse
    let S := {m : ℕ | 0 < m ∧ Even m ∧ m ∉ L ∧ Nat.Prime (10 * concat10 C m + 1)}
    obtain ⟨x, big, ev, prime⟩ := extension interval C (L.toFinset.sup id)
    have fresh : x ∉ L := by
      intro hx
      exact big.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hx))
    have h : S.Nonempty := ⟨x, Nat.zero_lt_of_lt big, ev, fresh, prime⟩
    exact (Nat.sInf_mem h).1

lemma balanced {T : ℕ} (large : 1 < T)
    (rough : ∀ p : ℕ, Nat.Prime p → p ∣ T → T < p ^ 3) (bad : ¬ Nat.Prime T) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ T = p * q ∧ T < p ^ 3 ∧ T < q ^ 3 := by
  let p := T.minFac
  have hp : Nat.Prime p := Nat.minFac_prime large.ne'
  have hd : p ∣ T := Nat.minFac_dvd T
  obtain ⟨q, eq⟩ := hd
  have hq : q ∣ T := ⟨p, eq.trans (Nat.mul_comm p q)⟩
  have gt : 1 < q := by
    have nz : q ≠ 0 := by
      intro z
      rw [z, Nat.mul_zero] at eq
      omega
    have no : q ≠ 1 := by
      intro one
      rw [one, Nat.mul_one] at eq
      exact bad (eq.symm ▸ hp)
    omega
  have cube := rough p hp (Nat.minFac_dvd T)
  have prime : Nat.Prime q := by
    by_contra composite
    have le : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime gt.ne').two_le ((Nat.minFac_dvd q).trans hq)
    have sq : p ^ 2 ≤ q :=
      (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) composite)
    exact cube.not_ge (calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p sq
      _ = T := eq.symm)
  exact ⟨p, q, hp, prime, eq, cube, rough q prime hq⟩

lemma next_list (i : ℕ) : seqRev (i + 1) = a (i + 1) :: seqRev i := by
  rw [a, seqRev]
  rfl

lemma persists {m i j : ℕ} (le : i ≤ j) (mem : m ∈ seqRev i) : m ∈ seqRev j := by
  induction j, le using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => rw [next_list]; exact List.mem_cons.mpr (.inr ih)

lemma forced {m j : ℕ} (pos : 0 < m) (ev : Even m) (missing : m ∉ seqRev j)
    (earlier : ∀ l : ℕ, l < m → 0 < l → Even l → l ∈ seqRev j)
    (prime : Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) m + 1)) :
    a (j + 1) = m := by
  let S := {l : ℕ | 0 < l ∧ Even l ∧ l ∉ seqRev j ∧
    Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) l + 1)}
  have hm : m ∈ S := ⟨pos, ev, missing, prime⟩
  have least : sInf S ∈ S := Nat.sInf_mem ⟨m, hm⟩
  change sInf S = m
  apply Nat.le_antisymm (Nat.sInf_le hm)
  by_contra! lt
  exact least.2.2.1 (earlier _ lt least.1 least.2.1)

lemma add_target (total : ∀ i, 0 < a i) (sieve : H2) (few : H3) {m n : ℕ}
    (pos : 0 < m) (ev : Even m)
    (lower : ∀ l : ℕ, l < m → 0 < l → Even l → l ∈ seqRev n) :
    ∃ j, n ≤ j ∧ m ∈ seqRev j := by
  obtain ⟨B, exclude⟩ := few m pos ev
  have after (i : ℕ) (hi : n ≤ i) (l : ℕ) (lt : l < m) (p : 0 < l) (e : Even l) :
      l ∈ seqRev i := persists hi (lower l lt p e)
  by_cases seen : m ∈ seqRev (max n B)
  · exact ⟨max n B, le_max_left _ _, seen⟩
  obtain ⟨j, hj, missing, rough⟩ :=
    sieve total m pos ev _ seen (after _ (le_max_left _ _))
  have nj : n ≤ j := (le_max_left _ _).trans hj
  have no := exclude j ((le_max_right _ _).trans hj) missing (after j nj)
  have prime : Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) m + 1) := by
    by_contra bad
    apply no
    exact balanced (by unfold concat10; omega) rough bad
  refine ⟨j + 1, by omega, ?_⟩
  rw [next_list, forced pos ev missing (after j nj) prime]
  exact List.mem_cons.mpr (.inl rfl)

-- Cover a finite initial interval all at once. The new endpoint
-- cannot lose a successful trial to a smaller unused even number.
lemma cover (total : ∀ i, 0 < a i) (sieve : H2) (few : H3) (r : ℕ) :
    ∃ n, ∀ m : ℕ, m ≤ r → 0 < m → Even m → m ∈ seqRev n := by
  induction r with
  | zero => exact ⟨0, fun m le pos _ => by omega⟩
  | succ r ih =>
    obtain ⟨n, old⟩ := ih
    by_cases ev : Even (r + 1)
    · obtain ⟨j, nj, hit⟩ := add_target total sieve few (n := n) (Nat.succ_pos r) ev
        (fun l lt => old l (Nat.le_of_lt_succ lt))
      refine ⟨j, ?_⟩
      intro m le pos em
      rcases le.eq_or_lt with eq | lt
      · exact eq.symm ▸ hit
      · exact persists nj (old m (Nat.le_of_lt_succ lt) pos em)
    · refine ⟨n, ?_⟩
      intro m le pos em
      have ne : m ≠ r + 1 := fun eq => ev (eq ▸ em)
      exact old m (by omega) pos em

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a083760.main := by
  intro interval sieve few m pos ev
  obtain ⟨n, all⟩ := cover (positive interval) sieve few m
  have hit := all m le_rfl pos ev
  clear all
  induction n with
  | zero =>
    change m ∈ [a 0] at hit
    exact ⟨0, (List.mem_singleton.mp hit).symm⟩
  | succ n ih =>
    rw [next_list] at hit
    rcases List.mem_cons.mp hit with eq | old
    · exact ⟨n + 1, eq.symm⟩
    · exact ih old

end OMA.R_oeis_a083760_R1
