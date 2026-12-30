import OMAReductions.R_arxiv_2609_28509_R1

/-!
Cancel the finite denominator factors against the two infinite products.
In degree n each remaining product contributes a signed choice of
distinct parts, all at most n. The other side counts lattice points
with a sign. The comparison of these two counts uses only integers.
-/

namespace OMA.R_arxiv_2609_28509_R1_H3_R1

open OMA.S_arxiv_2609_28509

/-- Expansion after removal of both finite initial products. -/
def H1 : Prop :=
  let tailCount (a b t n : ℕ) : ℤ :=
    ∑ r ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
      ∑ A ∈ (Finset.Ioc r n).powerset, ∑ B ∈ (Finset.Ioc s n).powerset,
        if t + 3*r^2 + 31*r*s + 93*s^2 + a*r + b*s +
            (∑ i ∈ A, i) + 31*(∑ j ∈ B, j) = n
        then (-1 : ℤ) ^ (A.card + B.card) else 0
  let factor (q : ℂ) : ℂ :=
    (∏' n : ℕ, (1 - q ^ (n+1))) * (∏' n : ℕ, (1 - (q ^ 31) ^ (n+1)))
  ∀ x : ℝ, 0 < x → x < 1 → ∀ a b t : ℕ,
    HasSum (fun n => (tailCount a b t n : ℂ) * (x : ℂ)^n)
      (factor x * ((x : ℂ)^t * nahm x a b))

/-- Grouping a product of bilateral sums by total degree. -/
def H2 : Prop :=
  let degree (a i : ℤ) : ℕ := (i * (5*i - a) / 2).toNat
  let latticeCount (a b : ℤ) (t n : ℕ) : ℤ :=
    ∑ i ∈ Finset.Icc (-(n : ℤ)) n, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      if t + degree a i + 31 * degree b j = n
      then (-1 : ℤ) ^ (i.natAbs + j.natAbs) else 0
  let theta (q : ℂ) (a : ℤ) : ℂ :=
    ∑' i : ℤ, (-1 : ℂ) ^ i.natAbs * q ^ degree a i
  ∀ x : ℝ, 0 < x → x < 1 → ∀ a b : ℤ, a ∈ ({1,3} : Finset ℤ) →
    b ∈ ({1,3} : Finset ℤ) → ∀ t : ℕ,
    HasSum (fun n => (latticeCount a b t n : ℂ) * (x : ℂ)^n)
      ((x : ℂ)^t * theta x a * theta ((x : ℂ)^31) b)

/-- A finite signed enumeration in each degree. -/
def H3 : Prop :=
  let tailCount (a b t n : ℕ) : ℤ :=
    ∑ r ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
      ∑ A ∈ (Finset.Ioc r n).powerset, ∑ B ∈ (Finset.Ioc s n).powerset,
        if t + 3*r^2 + 31*r*s + 93*s^2 + a*r + b*s +
            (∑ i ∈ A, i) + 31*(∑ j ∈ B, j) = n
        then (-1 : ℤ) ^ (A.card + B.card) else 0
  let degree (a i : ℤ) : ℕ := (i * (5*i - a) / 2).toNat
  let latticeCount (a b : ℤ) (t n : ℕ) : ℤ :=
    ∑ i ∈ Finset.Icc (-(n : ℤ)) n, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      if t + degree a i + 31 * degree b j = n
      then (-1 : ℤ) ^ (i.natAbs + j.natAbs) else 0
  ∀ n : ℕ, tailCount 0 0 0 n + tailCount 5 31 2 n + tailCount 9 62 8 n +
    tailCount 11 62 9 n = latticeCount 3 1 0 n - latticeCount 1 3 6 n

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2609_28509_R1.H3 := by
  intro expand group count x hx hx'
  let tailCount (a b t n : ℕ) : ℤ :=
    ∑ r ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
      ∑ A ∈ (Finset.Ioc r n).powerset, ∑ B ∈ (Finset.Ioc s n).powerset,
        if t + 3*r^2 + 31*r*s + 93*s^2 + a*r + b*s +
            (∑ i ∈ A, i) + 31*(∑ j ∈ B, j) = n
        then (-1 : ℤ) ^ (A.card + B.card) else 0
  let degree (a i : ℤ) : ℕ := (i * (5*i - a) / 2).toNat
  let latticeCount (a b : ℤ) (t n : ℕ) : ℤ :=
    ∑ i ∈ Finset.Icc (-(n : ℤ)) n, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      if t + degree a i + 31 * degree b j = n
      then (-1 : ℤ) ^ (i.natAbs + j.natAbs) else 0
  have F := expand x hx hx'
  have G := group x hx hx'
  have left := (((F 0 0 0).add (F 5 31 2)).add (F 9 62 8)).add (F 11 62 9)
  have right := (G 3 1 (by decide) (by decide) 0).sub (G 1 3 (by decide) (by decide) 6)
  have same : (fun n => (tailCount 0 0 0 n : ℂ) * (x : ℂ)^n +
      (tailCount 5 31 2 n : ℂ) * (x : ℂ)^n + (tailCount 9 62 8 n : ℂ) * (x : ℂ)^n +
      (tailCount 11 62 9 n : ℂ) * (x : ℂ)^n) =
      (fun n => (latticeCount 3 1 0 n : ℂ) * (x : ℂ)^n -
      (latticeCount 1 3 6 n : ℂ) * (x : ℂ)^n) := by
    funext n
    have h := congrArg (fun z : ℤ => (z : ℂ)) (count n)
    simp only [Int.cast_add, Int.cast_sub] at h
    rw [← add_mul, ← add_mul, ← add_mul, ← sub_mul, h]
  rw [same] at left
  have eq := left.unique right
  rw [← mul_add, ← mul_add, ← mul_add, pow_zero] at eq
  simp only [one_mul] at eq
  exact eq

end OMA.R_arxiv_2609_28509_R1_H3_R1
