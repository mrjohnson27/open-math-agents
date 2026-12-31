import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Exact removal of the three protected identity diagonal vertices by Schur complement, reducing the native zero-slack gap from a 12-by-12 to a 9-by-9 determinant. The remaining hypothesis is the normalized polynomial positivity of the smaller explicit matrix. Credit: @nlhoahiep (problem), merged reduction authors, @damred/Astra2 (public fivePathBSchurRaw9 matrix). -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open MvPolynomial Matrix
open scoped Matrix BigOperators
def H1 : Prop :=
  ∀ (θ:Fin 7→ℝ),
  let P (ψ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*ψ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let Q (ψ:Fin 7→ℝ):Matrix (Fin 9) (Fin 9) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let h:=X (0:Fin 18)^2;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=h*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*ψ k:ℝ):ℂ)*Complex.I));let a:=(min i j).val;let b:=(max i j).val;if i=j then (match i.val with |0=>1+2*h|1=>1+h+d 1+d 4|2=>1+h+d 2+d 7|3=>1+d 5+d 8|4=>1+2*h|5=>1+h+d 7+d 9|6=>1+d 8+d 10|7=>1+h+d 9+d 13|8=>1+h+d 11+d 14|_=>0) else (if (a,b)∈([(0,1),(0,2),(0,4),(0,5),(1,2),(4,5),(4,7),(4,8),(7,8)]:List (ℕ×ℕ)) then h else 0)+(if (a,b)∈([(0,3),(4,6)]:List (ℕ×ℕ)) then x else match a,b with |1,2=>-(d 3*e 0)|1,3=>-(I*(d 6*e 1))|2,5=>d 7*e 2|3,6=>d 8*e 3|5,7=>d 9*e 4|6,8=>-(I*(d 12*e 5))|7,8=>-(d 15*e 6)|_,_=>0)
  (P θ).det=(Q θ).det

def H2 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let Q (θ:Fin 7→ℝ):Matrix (Fin 9) (Fin 9) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let h:=X (0:Fin 18)^2;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=h*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));let a:=(min i j).val;let b:=(max i j).val;if i=j then (match i.val with |0=>1+2*h|1=>1+h+d 1+d 4|2=>1+h+d 2+d 7|3=>1+d 5+d 8|4=>1+2*h|5=>1+h+d 7+d 9|6=>1+d 8+d 10|7=>1+h+d 9+d 13|8=>1+h+d 11+d 14|_=>0) else (if (a,b)∈([(0,1),(0,2),(0,4),(0,5),(1,2),(4,5),(4,7),(4,8),(7,8)]:List (ℕ×ℕ)) then h else 0)+(if (a,b)∈([(0,3),(4,6)]:List (ℕ×ℕ)) then x else match a,b with |1,2=>-(d 3*e 0)|1,3=>-(I*(d 6*e 1))|2,5=>d 7*e 2|3,6=>d 8*e 3|5,7=>d 9*e 4|6,8=>-(I*(d 12*e 5))|7,8=>-(d 15*e 6)|_,_=>0)
  let g:=(Q 0).det-(Q φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  0≤F (fun i=>if i=16∨i=17 then 0 else v i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hd h v φ hn hl hc
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let Q (θ:Fin 7→ℝ):Matrix (Fin 9) (Fin 9) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let h:=X (0:Fin 18)^2;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=h*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));let a:=(min i j).val;let b:=(max i j).val;if i=j then (match i.val with |0=>1+2*h|1=>1+h+d 1+d 4|2=>1+h+d 2+d 7|3=>1+d 5+d 8|4=>1+2*h|5=>1+h+d 7+d 9|6=>1+d 8+d 10|7=>1+h+d 9+d 13|8=>1+h+d 11+d 14|_=>0) else (if (a,b)∈([(0,1),(0,2),(0,4),(0,5),(1,2),(4,5),(4,7),(4,8),(7,8)]:List (ℕ×ℕ)) then h else 0)+(if (a,b)∈([(0,3),(4,6)]:List (ℕ×ℕ)) then x else match a,b with |1,2=>-(d 3*e 0)|1,3=>-(I*(d 6*e 1))|2,5=>d 7*e 2|3,6=>d 8*e 3|5,7=>d 9*e 4|6,8=>-(I*(d 12*e 5))|7,8=>-(d 15*e 6)|_,_=>0)
  let g:=(P 0).det-(P φ).det
  let g':=(Q 0).det-(Q φ).det
  have d0:(P 0).det=(Q 0).det:=hd 0
  have dφ:(P φ).det=(Q φ).det:=hd φ
  have hg:g=g':=congrArg₂ (· - ·) d0 dφ
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let w:Fin 18→ℝ:=fun i=>if i=16∨i=17 then 0 else v i
  let F (g:MvPolynomial (Fin 18) ℂ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  have hp:0≤F g':=h v φ hn hl hc
  change 0≤F g
  rw [hg]
  exact hp

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
