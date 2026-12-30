import OMAReductions.R_bb6_walk_four_thirds_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Function.Iterate

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC
-- Uses @thatoneguy006's frequency split on @mxdys's walk formalized by @drdedge.
namespace OMA.R_bb6_walk_four_thirds_R1_H2_R1

/-- Test the entire upcoming run at its entry from residue one. -/
def H1 : Prop :=
  let f := fun x : ℕ => 4*(x/3) + if x%3 = 0 then 4 else if x%3 = 1 then 5 else 8
  let X := fun i : ℕ => f^[i] 0
  let D := fun n : ℕ => ∑ i ∈ Finset.range n, (if X i % 9 = 2 then 1 else 0 : ℕ)
  ∀ i : ℕ, X i % 9 = 1 → ¬ 3^((i+1 - 4*D i)/3 + 2) ∣ X (i+1) + 16

/-- The other possible entry to a run is from residue three. -/
def H2 : Prop :=
  let f := fun x : ℕ => 4*(x/3) + if x%3 = 0 then 4 else if x%3 = 1 then 5 else 8
  let X := fun i : ℕ => f^[i] 0
  let D := fun n : ℕ => ∑ i ∈ Finset.range n, (if X i % 9 = 2 then 1 else 0 : ℕ)
  ∀ i : ℕ, X i % 9 = 3 → ¬ 3^((i+1 - 4*D i)/3 + 2) ∣ X (i+1) + 16

-- During a run of hits the shifted iterate loses exactly one factor of 3
-- per step. The slack n - 4D(n) loses three units. We compare these
-- quantities only at entries, and prove that the test is also necessary.
theorem exactTest : OMA.R_bb6_walk_four_thirds_R1.H2 ↔ H1 ∧ H2 := by
  let f := fun x : ℕ => 4*(x/3) + if x%3 = 0 then 4 else if x%3 = 1 then 5 else 8
  let X := fun i : ℕ => f^[i] 0
  let D := fun n : ℕ => ∑ i ∈ Finset.range n, (if X i % 9 = 2 then 1 else 0 : ℕ)
  change (∀ n : ℕ, 0 < n → 4 * D n ≤ n) ↔
    (∀ i : ℕ, X i % 9 = 1 → ¬ 3^((i+1 - 4*D i)/3 + 2) ∣ X (i+1) + 16) ∧
    (∀ i : ℕ, X i % 9 = 3 → ¬ 3^((i+1 - 4*D i)/3 + 2) ∣ X (i+1) + 16)
  have nx (i : ℕ) : X (i+1) = f (X i) := Function.iterate_succ_apply' _ _ _
  have delta (i : ℕ) : D (i+1) = D i + (if X i % 9 = 2 then 1 else 0) :=
    Finset.sum_range_succ _ _
  have shift (i : ℕ) (hit : X i % 9 = 2) : 3*(X (i+1)+16) = 4*(X i+16) := by
    rw [nx]
    simp only [f, if_neg (show X i % 3 ≠ 0 by omega), if_neg (show X i % 3 ≠ 1 by omega)]
    omega
  have nine (i t : ℕ) (hd : 3^(t+2) ∣ X i + 16) : X i % 9 = 2 := by
    have h9 : 9 ∣ X i + 16 := (pow_dvd_pow 3 (by omega : 2 ≤ t+2)).trans hd
    omega
  constructor
  · intro bound
    have run (t i : ℕ) (hd : 3^(t+1) ∣ X i + 16) : D (i+t) = D i + t := by
      induction t generalizing i with
      | zero => simp
      | succ t ih =>
        have hit := nine i t hd
        have next : 3^(t+1) ∣ X (i+1)+16 := by
          apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
          rw [shift i hit, ← pow_succ']
          exact dvd_mul_of_dvd_right hd _
        rw [show i + (t+1) = i+1+t by omega, ih (i+1) next, delta, if_pos hit]
        omega
    have entry (i : ℕ) (miss : X i % 9 ≠ 2) :
        ¬ 3^((i+1 - 4*D i)/3 + 2) ∣ X (i+1)+16 := by
      intro hd
      let t := (i+1 - 4*D i)/3 + 1
      have hb := bound (i+1+t) (by omega)
      rw [run t (i+1) hd, delta, if_neg miss] at hb
      omega
    exact ⟨fun i hi => entry i (by omega), fun i hi => entry i (by omega)⟩
  · rintro ⟨one, three⟩
    have good (n : ℕ) : 4*D n ≤ n ∧ ¬ 3^((n-4*D n)/3+2) ∣ X n+16 := by
      induction n with
      | zero =>
        have dz : D 0 = 0 := by simp [D]
        rw [dz, show X 0 = 0 by rfl]
        decide
      | succ n ih =>
        obtain ⟨hb, ha⟩ := ih
        rw [delta]
        by_cases hit : X n % 9 = 2
        · rw [if_pos hit]
          have room : 4*D n + 3 ≤ n := by
            by_contra hn
            rw [show (n-4*D n)/3 = 0 by omega] at ha
            have hh : 9 ∣ X n+16 := by omega
            exact ha hh
          refine ⟨by omega, ?_⟩
          intro hd
          apply ha
          rw [show (n-4*D n)/3+2 = ((n+1-4*(D n+1))/3+2)+1 by omega]
          apply ((by decide : Nat.Coprime 3 4).pow_left _).dvd_of_dvd_mul_left
          rw [← shift n hit, pow_succ']
          exact Nat.mul_dvd_mul_left _ hd
        · rw [if_neg hit, Nat.add_zero]
          refine ⟨by omega, ?_⟩
          intro hd
          have hn := nine (n+1) _ hd
          have pred : X n % 9 = 1 ∨ X n % 9 = 3 := by
            rw [nx] at hn
            simp only [f] at hn
            split_ifs at hn <;> omega
          rcases pred with h | h
          · exact one n h hd
          · exact three n h hd
    exact fun n _ => (good n).1

theorem main : H1 → H2 → OMA.R_bb6_walk_four_thirds_R1.H2 :=
  fun a b => exactTest.mpr ⟨a,b⟩

end OMA.R_bb6_walk_four_thirds_R1_H2_R1
