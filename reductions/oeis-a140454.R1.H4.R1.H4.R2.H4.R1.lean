import OMAReductions.R_oeis_a140454_R1_H4_R1_H4_R2

/-!
# Splitting `[924844032, 1000000000)` into 4 range counts

Counts over disjoint `Finset.Ico` intervals are additive, giving
`74715 + 74596 + 74589 + 73004 = 296904`.
The interior boundaries are aligned to multiples of `2 ^ 20`.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H4_R2_H4_R1

open OMA.S_oeis_a140454

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

/-- Count on `[924844032, 943718400)`. -/
def H1 : Prop := ((Finset.Ico 924844032 943718400).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 74715

/-- Count on `[943718400, 962592768)`. -/
def H2 : Prop := ((Finset.Ico 943718400 962592768).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 74596

/-- Count on `[962592768, 981467136)`. -/
def H3 : Prop := ((Finset.Ico 962592768 981467136).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 74589

/-- Count on `[981467136, 1000000000)`. -/
def H4 : Prop := ((Finset.Ico 981467136 1000000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 73004

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1_H4_R2.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R1_H4_R1_H4_R2.H4
  rw [card_split 924844032 943718400 1000000000 (by norm_num) (by norm_num),
      card_split 943718400 962592768 1000000000 (by norm_num) (by norm_num),
      card_split 962592768 981467136 1000000000 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H4_R2_H4_R1
