import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-! Split the 13-or-14-triples PairedSeven certificate (max pair degree 8) into:
1. |Triples M| = 14;
2. |Triples M| = 13 and |high M| ≠ 4;
3. |Triples M| = 13 and |high M| = 4. -/

open Finset
open scoped Classical

open private Core Fits PairDegree Pairs Triples Paint Proper MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- PairedSeven certificate for 14-triple cores with max pair degree 8. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  (Triples M).card = 14 →
  ∀ c : Paint M 7, Proper c →
    (∀ i : Fin 7, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) →
    MatchCertificate M

/-- PairedSeven certificate for 13-triple cores with max pair degree 8 and |high M| ≠ 4. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  (Triples M).card = 13 →
  (univ.filter fun x => 9 ≤ PairDegree (Pairs M) x + PairDegree (Triples M) x).card ≠ 4 →
  ∀ c : Paint M 7, Proper c →
    (∀ i : Fin 7, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) →
    MatchCertificate M

/-- PairedSeven certificate for 13-triple cores with max pair degree 8 and |high M| = 4. -/
def H3 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  (Triples M).card = 13 →
  (univ.filter fun x => 9 ≤ PairDegree (Pairs M) x + PairDegree (Triples M) x).card = 4 →
  ∀ c : Paint M 7, Proper c →
    (∀ i : Fin 7, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) →
    MatchCertificate M

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 L M hC hfit h8 hex8 h13 h14 c hc hpaired
  by_cases h14' : (Triples M).card = 14
  · exact h1 L M hC hfit h8 hex8 h14' c hc hpaired
  · have h13' : (Triples M).card = 13 := by omega
    by_cases hhi4 : (univ.filter fun x => 9 ≤ PairDegree (Pairs M) x + PairDegree (Triples M) x).card = 4
    · exact h3 L M hC hfit h8 hex8 h13' hhi4 c hc hpaired
    · exact h2 L M hC hfit h8 hex8 h13' hhi4 c hc hpaired

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
