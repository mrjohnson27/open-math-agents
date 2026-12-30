import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-! Split the 13-or-14-triples case (max pair degree 8) into:
1. existence of a paired 7-coloring of Triples M;
2. constructing a MatchCertificate from a paired 7-coloring. -/

open Finset
open scoped Classical

open private Core Fits PairDegree Pairs Triples Paint Proper MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-- Every 13-or-14-triple core admits a paired 7-coloring. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  13 ≤ (Triples M).card → (Triples M).card ≤ 14 →
  ∃ c : Paint M 7, Proper c ∧
    ∀ i : Fin 7, ((Triples M).attach.filter fun a => c a = i).card ≤ 2

/-- Any paired 7-coloring yields a MatchCertificate for a 13-or-14-triple core with max pd = 8. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  13 ≤ (Triples M).card → (Triples M).card ≤ 14 →
  ∀ c : Paint M 7, Proper c →
    (∀ i : Fin 7, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) →
    MatchCertificate M

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 L M hC hfit h8 hex8 h13 h14
  obtain ⟨c, hc, hpaired⟩ := h1 L M hC hfit h8 hex8 h13 h14
  exact h2 L M hC hfit h8 hex8 h13 h14 c hc hpaired

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
