import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-! Split the fifteen-triples case (maximum pair degree six or seven) into:
1. existence of a proper 7-coloring of Triples M with color 0 of size at most 3 containing
   the unique triple through a triple-degree-1 vertex, and colors 1..6 of size at most 2;
2. constructing a MatchCertificate from such a coloring. -/

open Finset
open scoped Classical

open private Core Fits PairDegree Pairs Triples Paint Proper MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- Every 15-triple core with max pair degree at most 7 admits a (3, 2^6) 7-coloring with v9 in color 0. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 7) →
  (∃ v, 6 ≤ PairDegree (Pairs M) v) →
  (Triples M).card = 15 →
  ∃ (c : Paint M 7) (v9 : Fin 12),
    Proper c ∧
    PairDegree (Triples M) v9 = 1 ∧
    (∀ T : ↑(Triples M), v9 ∈ T.1 → c T = 0) ∧
    ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 ∧
    (∀ i : Fin 7, i ≠ 0 → ((Triples M).attach.filter fun T => c T = i).card ≤ 2)

/-- Any (3, 2^6) 7-coloring with v9 in color 0 yields a MatchCertificate for a 15-triple core. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 7) →
  (∃ v, 6 ≤ PairDegree (Pairs M) v) →
  (Triples M).card = 15 →
  ∀ (c : Paint M 7) (v9 : Fin 12),
    Proper c →
    PairDegree (Triples M) v9 = 1 →
    (∀ T : ↑(Triples M), v9 ∈ T.1 → c T = 0) →
    ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 →
    (∀ i : Fin 7, i ≠ 0 → ((Triples M).attach.filter fun T => c T = i).card ≤ 2) →
    MatchCertificate M

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 L M hC hfit h7 h6 h15
  obtain ⟨c, v9, hc, hv9, hv90, hc0, hcrest⟩ := h1 L M hC hfit h7 h6 h15
  exact h2 L M hC hfit h7 h6 h15 c v9 hc hv9 hv90 hc0 hcrest

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
