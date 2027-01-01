import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Exact Schur complement removing three protected unit-diagonal vertices
of the second native five-center geometry. The remaining positivity problem
uses a nine-by-nine determinant with exactly the same PSD normalization.
Credit to the authors of the original reductions and @damred/Astra2. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open MvPolynomial Matrix
open scoped Matrix BigOperators
def H1 : Prop :=
  ∀ (θ:Fin 7→ℝ),
  let P (ψ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*ψ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let Q (ψ:Fin 7→ℝ):Matrix (Fin 9) (Fin 9) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let h:=X (0:Fin 19)^2;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=h*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*ψ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |0=>1+2*h|1=>1+2*h|2=>1+d 1+d 4+h|3=>1+d 2+d 7+h|4=>1+d 8+h|5=>1+d 5|6=>1+d 7+d 11+h|7=>1+d 9+d 14+h|8=>1+d 12+d 15|_=>1) else (if ((min i j).val,(max i j).val)∈([(0,1),(0,2),(0,3),(0,6),(1,4),(1,6),(1,7),(2,3),(4,7)]:List (ℕ×ℕ)) then h else 0)+(if (min i j,max i j)∈([(0,5),(1,8)]:List (Fin 9×Fin 9)) then x else match (min i j).val,(max i j).val with |2,3=>-(d 3*e 0)|2,5=>-(I*(d 6*e 1))|3,6=>d 7*e 2|4,5=>x*e 3|4,7=>-(d 10*e 4)|6,8=>-(I*(d 13*e 5))|7,8=>-(I*(d 16*e 6))|_,_=>0)
  (P θ).det=(Q θ).det

def H2 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let Q (θ:Fin 7→ℝ):Matrix (Fin 9) (Fin 9) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let h:=X (0:Fin 19)^2;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=h*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |0=>1+2*h|1=>1+2*h|2=>1+d 1+d 4+h|3=>1+d 2+d 7+h|4=>1+d 8+h|5=>1+d 5|6=>1+d 7+d 11+h|7=>1+d 9+d 14+h|8=>1+d 12+d 15|_=>1) else (if ((min i j).val,(max i j).val)∈([(0,1),(0,2),(0,3),(0,6),(1,4),(1,6),(1,7),(2,3),(4,7)]:List (ℕ×ℕ)) then h else 0)+(if (min i j,max i j)∈([(0,5),(1,8)]:List (Fin 9×Fin 9)) then x else match (min i j).val,(max i j).val with |2,3=>-(d 3*e 0)|2,5=>-(I*(d 6*e 1))|3,6=>d 7*e 2|4,5=>x*e 3|4,7=>-(d 10*e 4)|6,8=>-(I*(d 13*e 5))|7,8=>-(I*(d 16*e 6))|_,_=>0)
  let g:=(Q 0).det-(Q φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  0≤F (fun i=>if i=17∨i=18 then 0 else v i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hd h v φ hn hl hc
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let Q (θ:Fin 7→ℝ):Matrix (Fin 9) (Fin 9) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let h:=X (0:Fin 19)^2;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=h*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |0=>1+2*h|1=>1+2*h|2=>1+d 1+d 4+h|3=>1+d 2+d 7+h|4=>1+d 8+h|5=>1+d 5|6=>1+d 7+d 11+h|7=>1+d 9+d 14+h|8=>1+d 12+d 15|_=>1) else (if ((min i j).val,(max i j).val)∈([(0,1),(0,2),(0,3),(0,6),(1,4),(1,6),(1,7),(2,3),(4,7)]:List (ℕ×ℕ)) then h else 0)+(if (min i j,max i j)∈([(0,5),(1,8)]:List (Fin 9×Fin 9)) then x else match (min i j).val,(max i j).val with |2,3=>-(d 3*e 0)|2,5=>-(I*(d 6*e 1))|3,6=>d 7*e 2|4,5=>x*e 3|4,7=>-(d 10*e 4)|6,8=>-(I*(d 13*e 5))|7,8=>-(I*(d 16*e 6))|_,_=>0)
  let g:=(P 0).det-(P φ).det
  let g':=(Q 0).det-(Q φ).det
  have d0:(P 0).det=(Q 0).det:=hd 0
  have dφ:(P φ).det=(Q φ).det:=hd φ
  have hg:g=g':=congrArg₂ (· - ·) d0 dφ
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let w:Fin 19→ℝ:=(fun i=>if i=17∨i=18 then 0 else v i)
  let F (g:MvPolynomial (Fin 19) ℂ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  have hp:0≤F g':=h v φ hn hl hc
  change 0≤F g
  rw [hg]
  exact hp
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
