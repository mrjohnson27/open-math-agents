import OMAStatements.S_arxiv_2506_03620

-- Reduction arxiv-2506.03620.R2 of Primes of the form $ax+by$
-- Credit: @Aranduil
import Mathlib

/-!
Chen and Zhu, arXiv:2506.03620, §1, inequalities of Conjectures 1.4 and 1.5.
Following the progression viewpoint in their proof of Theorem 1.1, work
only modulo the smaller generator a. In the class bj modulo a, count primes
at least bj for a lower bound, and primes strictly below bj for an upper
bound. Including the lower endpoint keeps the prime b when j = 1.

The lower estimate uses only rows 0 through floor(a/2)+1. The extra row
matters: for a = 8, b = 9, rows 0 through 4 give only 17, 41 and 43 out
of 16 primes. Row 5 adds 53. Both estimates below remain open.
-/

namespace OMA.R_arxiv_2506_03620_R2

open Finset OMA.S_arxiv_2506_03620

private lemma terminal {a b p j : ℕ} (hp : b*j ≤ p) (hc : p ≡ b*j [MOD a]) :
    p ∈ T a b := by
  obtain ⟨x, hx⟩ := (Nat.modEq_iff_dvd' hp).mp hc.symm
  exact ⟨x, j, by omega⟩

private lemma initial {a b p j : ℕ} (h : Nat.Coprime a b) (hj : j < a)
    (hp : p < b*j) (hc : p ≡ b*j [MOD a]) : p ∉ T a b := by
  rintro ⟨x, y, he⟩
  have hy : y < j := by
    by_contra! hle
    have := Nat.mul_le_mul_left b hle
    omega
  have hmod : p ≡ b*y [MOD a] := by
    rw [he, add_comm]
    exact Nat.add_mul_mod_self_left _ _ _
  have hsame := Nat.ModEq.cancel_left_of_coprime h (hmod.symm.trans hc)
  exact hy.ne (hsame.eq_of_lt_of_lt (hy.trans hj) hj)

private lemma rows {a b m : ℕ} (h : Nat.Coprime a b) (hm : m ≤ a)
    (f : ℕ → Finset ℕ) (hf : ∀ j, ∀ p ∈ f j, p ≡ b*j [MOD a]) :
    #((range m).biUnion f) = ∑ j ∈ range m, #(f j) := by
  apply card_biUnion
  intro i hi j hj hne
  refine disjoint_left.2 fun p hp hq => hne ?_
  have hsame := Nat.ModEq.cancel_left_of_coprime h ((hf i p hp).symm.trans (hf j p hq))
  exact hsame.eq_of_lt_of_lt ((mem_range.mp hi).trans_le hm) ((mem_range.mp hj).trans_le hm)

/-- A lower estimate restricted to the first floor(a/2)+2 progressions. -/
def H1 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    let s := a*b-a-b
    13 * Nat.primeCounting s ≤ 66 *
      ∑ j ∈ range (a/2+2), #((Nat.primesLE s).filter fun p => b*j ≤ p ∧ p ≡ b*j [MOD a])

/-- Initial segments of the progressions cover at least half the primes. -/
def H2 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    let s := a*b-a-b
    Nat.primeCounting s ≤ 2 *
      ∑ j ∈ range a, #((Nat.primesLE s).filter fun p => p < b*j ∧ p ≡ b*j [MOD a])

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_03620.main := by
  classical
  intro h₁ h₂ a b ha hb h
  let s := a*b-a-b
  let P := Nat.primesLE s
  let A := P.filter (fun p => p ∈ T a b)
  let U := fun j => P.filter (fun p => b*j ≤ p ∧ p ≡ b*j [MOD a])
  let D := fun j => P.filter (fun p => p < b*j ∧ p ≡ b*j [MOD a])
  have ca : piAB a b = #A := by
    unfold piAB
    rw [← Set.ncard_coe_finset A]
    congr 1
    ext p
    simp only [A, P, mem_coe, Set.mem_ofPred, mem_filter, Nat.mem_primesLE, s]
    tauto
  have lo : 13 * Nat.primeCounting s ≤ 66 * #A := by
    have hlow : 13 * Nat.primeCounting s ≤ 66 * ∑ j ∈ range (a/2+2), #(U j) := h₁ a b ha hb h
    rw [← rows h (by omega : a/2+2 ≤ a) U
      (fun _ _ hp => (mem_filter.mp hp).2.2)] at hlow
    refine hlow.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro p hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    obtain ⟨hP, hle, hc⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hP, terminal hle hc⟩
  have hi : 2 * #A ≤ Nat.primeCounting s := by
    have hgap : Nat.primeCounting s ≤ 2 * ∑ j ∈ range a, #(D j) := h₂ a b ha hb h
    rw [← rows h le_rfl D (fun _ _ hp => (mem_filter.mp hp).2.2)] at hgap
    have hd : Disjoint A ((range a).biUnion D) := by
      refine disjoint_left.mpr fun p hp hq => ?_
      obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hq
      obtain ⟨_, hlt, hc⟩ := mem_filter.mp hjp
      exact initial h (mem_range.mp hj) hlt hc (mem_filter.mp hp).2
    have hsub : A ∪ (range a).biUnion D ⊆ P := by
      intro p hp
      rcases mem_union.mp hp with hA | hD
      · exact (mem_filter.mp hA).1
      · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hD
        exact (mem_filter.mp hj).1
    have hsize := card_le_card hsub
    rw [card_union_of_disjoint hd, show #P = Nat.primeCounting s from
      Nat.primesLE_card_eq_primeCounting s] at hsize
    omega
  rw [ca]
  have lo' : 13 * (Nat.primeCounting s : ℝ) ≤ 66 * (#A : ℝ) := by exact_mod_cast lo
  have hi' : 2 * (#A : ℝ) ≤ (Nat.primeCounting s : ℝ) := by exact_mod_cast hi
  change 13 / 66 * (Nat.primeCounting s : ℝ) ≤ (#A : ℝ) ∧
    (#A : ℝ) ≤ 1 / 2 * (Nat.primeCounting s : ℝ)
  constructor <;> linarith

end OMA.R_arxiv_2506_03620_R2
