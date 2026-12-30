import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-! Split the Tutte-6 violator families (max pair degree 8, at most twelve triples) into:
1. Fano subplane;
2. nine high-triple-degree vertices;
3. twelve triples with one triple meeting all eleven others. -/

open Finset
open scoped Classical

open private Core PairDegree Pairs Triples MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-- Fano subplane violator at max pair degree 8. -/
def H1 : Prop :=
  ∀ L M, Core L M → (∀ v, PairDegree (Pairs M) v ≤ 8) →
    (∃ v, PairDegree (Pairs M) v = 8) → (Triples M).card ≤ 12 →
    (∃ F ⊆ Triples M, F.card = 7 ∧ (F.biUnion id).card = 7 ∧
      ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3) →
    MatchCertificate M

/-- Nine high-triple-degree vertices violator at max pair degree 8. -/
def H2 : Prop :=
  ∀ L M, Core L M → (∀ v, PairDegree (Pairs M) v ≤ 8) →
    (∃ v, PairDegree (Pairs M) v = 8) → (Triples M).card ≤ 12 →
    (∃ H ⊆ Triples M, (Triples M \ H).card ≤ 2 ∧ (H.biUnion id).card = 9 ∧
      ∀ v ∈ H.biUnion id, 3 ≤ (H.filter (v ∈ ·)).card) →
    MatchCertificate M

/-- One-eleven intersecting triple violator at max pair degree 8. -/
def H3 : Prop :=
  ∀ L M, Core L M → (∀ v, PairDegree (Pairs M) v ≤ 8) →
    (∃ v, PairDegree (Pairs M) v = 8) →
    ((Triples M).card = 12 ∧ ∃ t ∈ Triples M, ∀ u ∈ (Triples M).erase t, (t ∩ u).Nonempty) →
    MatchCertificate M

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 L M hC h8 hex8 h12 hv
  rcases hv with hfano | hnine | hone
  · exact h1 L M hC h8 hex8 h12 hfano
  · exact h2 L M hC h8 hex8 h12 hnine
  · exact h3 L M hC h8 hex8 hone

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
