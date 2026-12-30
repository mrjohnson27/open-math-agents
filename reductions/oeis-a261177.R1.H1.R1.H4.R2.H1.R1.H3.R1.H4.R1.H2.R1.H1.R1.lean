import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1
/- Credit: @damred with OpenAI. An improving board must obey edge localization. Its western exception would force printed 20 and 30 to two exact chairs; the eight-landmark payoff excludes that case. The four physical two-landmark tandems are the last obligation. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)) → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∉({63,73}:Finset (Fin 81)) ∧ (w 47=1 → w 35=73 ∧ w 39=17)
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19=62 ∧ w 29=80
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({7,17}:Finset (Fin 81)) → w 47∈({7,17}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1.H1 :=by
 intro loc pins lastBill tandemBound q a b c x y z high
 let w:=q.trans finProdFinEquiv
 have hx:∀s:Fin 9 × Fin 9,s∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) → finProdFinEquiv s∈({63,73}:Finset (Fin 81)):=by decide +kernel
 have he:∀s:Fin 9 × Fin 9,s∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)}:Finset (Fin 9 × Fin 9)) → finProdFinEquiv s∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)):=by decide +kernel
 obtain ⟨hu,hv,oneShape⟩:=loc q a b c (hx _ x) (he _ y) high
 have one:w 47≠1:=by
  intro e
  obtain ⟨u,v⟩:=oneShape e
  obtain ⟨s,t⟩:=pins q a b c u v e high
  exact (not_le_of_gt high) (lastBill q a b c u v e s t)
 have two:w 47∉({7,17}:Finset (Fin 81)):=fun h=>(not_le_of_gt high) (tandemBound q a b c (hx _ x) hu h)
 have cover:∀s:Fin 81,s∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)) → s∉({63,73}:Finset (Fin 81)) → s≠1 → s∉({7,17}:Finset (Fin 81)) → s∈({9,71,79,80}:Finset (Fin 81)):=by decide +kernel
 exact ⟨hu,cover _ (he _ z) hv one two⟩
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
