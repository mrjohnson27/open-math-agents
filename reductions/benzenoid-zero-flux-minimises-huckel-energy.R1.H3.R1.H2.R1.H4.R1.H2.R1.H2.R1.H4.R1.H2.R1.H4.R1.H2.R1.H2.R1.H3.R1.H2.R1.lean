import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
/-! Isolates two independently certified regimes of the finite ten-vertex determinant and the actual weighted geometric extension. Keeps every inherited smaller-sector hypothesis. Credit: original and merged reduction authors. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
def H1 : Prop :=
  ∀ (t : ℝ) (a b q : Fin 6 → ℝ), 0 < t → t≤1 →
 (∀ j, 0≤a j ∧ 0≤b j ∧ 0≤q j ∧ q j≤1/2 ∧ q j^2≤a j ∧ q j^2≤b j) →
 a 2=0 → b 2=0 → q 2=0 → q 1^2≤a 1*b 1 → q 3^2≤a 3*b 3 →
 ∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1) →
 let k:Fin 6→Fin 4:=![2,1,1,3,3,0]
 let E:Finset (Fin 4×Fin 4):={(0,2),(0,3),(1,2)}
 let f:Fin 6→ℂ:=![-Complex.I,-1,1,-1,-Complex.I,-Complex.I]
 let s:Fin 6→ℂ:=![-1,1,-1,1,-1,-1]
 let M (z:Fin 6→ℂ):Matrix (Fin 4⊕Fin 6) (Fin 4⊕Fin 6) ℂ := fun x y =>
  match x,y with
  | .inl i,.inl j=>if i=j then 1 else if (i,j)∈E∨(j,i)∈E then Complex.I*t else 0
  | .inl i,.inr j=>if i=k j then Complex.I*t else 0
  | .inr i,.inl j=>if j=k i then Complex.I*t else 0
  | .inr i,.inr j=>if i=2 ∧ j=3 then Complex.I*t*z 2
    else if i=3 ∧ j=2 then Complex.I*t*star (z 2)
    else if i=j then 1+(t:ℂ)^2*((a i+b (i-1):ℝ):ℂ)
    else if j=i+1 then (t:ℂ)^2*q i*f i*z i
    else if i=j+1 then (t:ℂ)^2*q j*s j*star (f j*z j) else 0
 (M z).det.re≤(M (fun _=>1)).det.re

def H2 : Prop :=
  ∀ (t : ℝ) (a b q : Fin 6 → ℝ), 0 < t → 1≤t →
 (∀ j, 0≤a j ∧ 0≤b j ∧ 0≤q j ∧ q j≤1/2 ∧ q j^2≤a j ∧ q j^2≤b j) →
 a 2=0 → b 2=0 → q 2=0 → q 1^2≤a 1*b 1 → q 3^2≤a 3*b 3 →
 ∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1) →
 let k:Fin 6→Fin 4:=![2,1,1,3,3,0]
 let E:Finset (Fin 4×Fin 4):={(0,2),(0,3),(1,2)}
 let f:Fin 6→ℂ:=![-Complex.I,-1,1,-1,-Complex.I,-Complex.I]
 let s:Fin 6→ℂ:=![-1,1,-1,1,-1,-1]
 let M (z:Fin 6→ℂ):Matrix (Fin 4⊕Fin 6) (Fin 4⊕Fin 6) ℂ := fun x y =>
  match x,y with
  | .inl i,.inl j=>if i=j then 1 else if (i,j)∈E∨(j,i)∈E then Complex.I*t else 0
  | .inl i,.inr j=>if i=k j then Complex.I*t else 0
  | .inr i,.inl j=>if j=k i then Complex.I*t else 0
  | .inr i,.inr j=>if i=2 ∧ j=3 then Complex.I*t*z 2
    else if i=3 ∧ j=2 then Complex.I*t*star (z 2)
    else if i=j then 1+(t:ℂ)^2*((a i+b (i-1):ℝ):ℂ)
    else if j=i+1 then (t:ℂ)^2*q i*f i*z i
    else if i=j+1 then (t:ℂ)^2*q j*s j*star (f j*z j) else 0
 (M z).det.re≤(M (fun _=>1)).det.re

def H3 : Prop :=
  (∀ (t : ℝ) (a b q : Fin 6 → ℝ), 0 < t → 
 (∀ j, 0≤a j ∧ 0≤b j ∧ 0≤q j ∧ q j≤1/2 ∧ q j^2≤a j ∧ q j^2≤b j) →
 a 2=0 → b 2=0 → q 2=0 → q 1^2≤a 1*b 1 → q 3^2≤a 3*b 3 →
 ∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1) →
 let k:Fin 6→Fin 4:=![2,1,1,3,3,0]
 let E:Finset (Fin 4×Fin 4):={(0,2),(0,3),(1,2)}
 let f:Fin 6→ℂ:=![-Complex.I,-1,1,-1,-Complex.I,-Complex.I]
 let s:Fin 6→ℂ:=![-1,1,-1,1,-1,-1]
 let M (z:Fin 6→ℂ):Matrix (Fin 4⊕Fin 6) (Fin 4⊕Fin 6) ℂ := fun x y =>
  match x,y with
  | .inl i,.inl j=>if i=j then 1 else if (i,j)∈E∨(j,i)∈E then Complex.I*t else 0
  | .inl i,.inr j=>if i=k j then Complex.I*t else 0
  | .inr i,.inl j=>if j=k i then Complex.I*t else 0
  | .inr i,.inr j=>if i=2 ∧ j=3 then Complex.I*t*z 2
    else if i=3 ∧ j=2 then Complex.I*t*star (z 2)
    else if i=j then 1+(t:ℂ)^2*((a i+b (i-1):ℝ):ℂ)
    else if j=i+1 then (t:ℂ)^2*q i*f i*z i
    else if i=j+1 then (t:ℂ)^2*q j*s j*star (f j*z j) else 0
 (M z).det.re≤(M (fun _=>1)).det.re) → (let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  ∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}:Finset V) → R H → G H)

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hs hl hb
  apply hb
  intro t a b q ht hnon h2a h2b h2q h1 h3 z hz
  by_cases h:t≤1
  · exact hs t a b q ht h hnon h2a h2b h2q h1 h3 z hz
  · exact hl t a b q ht (le_of_not_ge h) hnon h2a h2b h2q h1 h3 z hz

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
