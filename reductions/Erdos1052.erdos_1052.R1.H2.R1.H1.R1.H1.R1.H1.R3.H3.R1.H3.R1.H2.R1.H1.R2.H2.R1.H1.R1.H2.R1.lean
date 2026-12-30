import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

open Finset
open Finset
open Finset
open Finset
open Finset
open Finset DyadicForest

def H1 : Prop :=
  ∀ k w gap : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 93 ≤ k+7 → 5 ≤ gap → Odd gap →
    3*w=2^(k+7)+gap → 2^90*gap ≤ 2^(k+7) →
    (∀ p : ℕ, p.Prime → 3<p → p ∣ 2^(k+7)+gap →
       ¬p^2 ∣ 2^(k+7)+gap ∧ ∀ r : ℕ, r.Prime → 3<r → r ∣ p+1 →
         ¬r ∣ 2^(k+7)+gap ∧ ¬r^2 ∣ p+1) →
    ∀ Q : Finset ℕ,
    (∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x) →
    (∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ)) →
    (∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1) →
    w*(∏ p ∈ Q,(p+1)) ≠ 2^k*81*(∏ p ∈ Q,p)

def H2 : Prop :=
  ∀ k w gap : ℕ, 300 < k → k ≤ 300 → 93 ≤ k+7 → 5 ≤ gap → Odd gap →
    3*w=2^(k+7)+gap → 2^90*gap ≤ 2^(k+7) →
    (∀ p : ℕ, p.Prime → 3<p → p ∣ 2^(k+7)+gap →
       ¬p^2 ∣ 2^(k+7)+gap ∧ ∀ r : ℕ, r.Prime → 3<r → r ∣ p+1 →
         ¬r ∣ 2^(k+7)+gap ∧ ¬r^2 ∣ p+1) →
    ∀ Q : Finset ℕ,
    (∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x) →
    (∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ)) →
    (∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1) →
    w*(∏ p ∈ Q,(p+1)) ≠ 2^k*81*(∏ p ∈ Q,p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k w gap hlo
  by_cases h : k ≤ 300
  · exact h1 k w gap hlo h
  · exact h2 k w gap (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
