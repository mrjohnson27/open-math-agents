import OMAReductions.R_oeis_a140454_R1_H4_R1_H4_R2

/-!
# Splitting `[850395136, 924844032)` into 4 range counts

Counts over disjoint `Finset.Ico` intervals are additive, giving
`75183 + 75031 + 74856 + 70967 = 296037`.
The interior boundaries are aligned to multiples of `2 ^ 20`.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H4_R2_H3_R1

open OMA.S_oeis_a140454

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

/-- Count on `[850395136, 869269504)`. -/
def H1 : Prop := ((Finset.Ico 850395136 869269504).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 75183

/-- Count on `[869269504, 888143872)`. -/
def H2 : Prop := ((Finset.Ico 869269504 888143872).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 75031

/-- Count on `[888143872, 907018240)`. -/
def H3 : Prop := ((Finset.Ico 888143872 907018240).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 74856

/-- Count on `[907018240, 924844032)`. -/
def H4 : Prop := ((Finset.Ico 907018240 924844032).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 70967

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1_H4_R2.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R1_H4_R1_H4_R2.H3
  rw [card_split 850395136 869269504 924844032 (by norm_num) (by norm_num),
      card_split 869269504 888143872 924844032 (by norm_num) (by norm_num),
      card_split 888143872 907018240 924844032 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H4_R2_H3_R1
