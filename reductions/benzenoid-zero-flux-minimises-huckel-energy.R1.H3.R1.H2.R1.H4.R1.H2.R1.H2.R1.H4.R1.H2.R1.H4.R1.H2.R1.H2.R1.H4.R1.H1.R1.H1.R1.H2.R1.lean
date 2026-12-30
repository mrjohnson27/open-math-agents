import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
/- Split the canonical normalized determinant coefficient inequality into the rank-one base where determinant-sector coordinate 15 vanishes, and the nonnegative signed angular contribution restored by that sector. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped Matrix BigOperators
def H1 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤((if i=3∨i=7∨i=14 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  let p:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=5∨i=6 then min (e 5) (e 6) else if i=12∨i=13 then min (e 12) (e 13) else 0
  let w (i:Fin 18):ℝ:=if i=15 then 0 else v i
  0≤∑ e∈p.support,(p.coeff e).re*((∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 7)^2)^(min (e 5) (e 6))*(w 17+(w 14)^2)^(min (e 12) (e 13)))

def H2 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤((if i=3∨i=7∨i=14 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  let p:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=5∨i=6 then min (e 5) (e 6) else if i=12∨i=13 then min (e 12) (e 13) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈p.support,(p.coeff e).re*((∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 7)^2)^(min (e 5) (e 6))*(w 17+(w 14)^2)^(min (e 12) (e 13)))
  F (fun i=>if i=15 then 0 else v i)≤F v

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro hbase hmono v φ hn hl hc
  exact (hbase v φ hn hl hc).trans (hmono v φ hn hl hc)
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
