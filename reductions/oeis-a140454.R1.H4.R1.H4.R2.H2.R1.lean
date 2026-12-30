import OMAReductions.R_oeis_a140454_R1_H4_R1_H4_R2

/-!
# Splitting `[774897664, 850395136)` into 4 range counts

Counts over disjoint `Finset.Ico` intervals are additive, giving
`76134 + 76086 + 76114 + 75644 = 303978`.
The interior boundaries are aligned to multiples of `2 ^ 20`.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H4_R2_H2_R1

open OMA.S_oeis_a140454

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

/-- Count on `[774897664, 793772032)`. -/
def H1 : Prop := ((Finset.Ico 774897664 793772032).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 76134

/-- Count on `[793772032, 812646400)`. -/
def H2 : Prop := ((Finset.Ico 793772032 812646400).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 76086

/-- Count on `[812646400, 831520768)`. -/
def H3 : Prop := ((Finset.Ico 812646400 831520768).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 76114

/-- Count on `[831520768, 850395136)`. -/
def H4 : Prop := ((Finset.Ico 831520768 850395136).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 75644

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1_H4_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R1_H4_R1_H4_R2.H2
  rw [card_split 774897664 793772032 850395136 (by norm_num) (by norm_num),
      card_split 793772032 812646400 850395136 (by norm_num) (by norm_num),
      card_split 812646400 831520768 850395136 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H4_R2_H2_R1
