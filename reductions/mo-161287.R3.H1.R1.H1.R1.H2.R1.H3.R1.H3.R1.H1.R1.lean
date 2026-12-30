import OMAReductions.R_mo_161287_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

open Function Equiv Equiv.Perm Finset Relation
open Nat (card)

namespace OMA.R_mo_161287_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1

open Classical in
def H1 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=7→(∀ r<7,W 7 ((⇑f)^[r] z)≤W 7 z)→10050≤W 6 z→W 6 z<10061→10*(6-(7:ℤ))+∑ i∈range 7,o ((⇑f)^[i] z)≤0

open Classical in
def H2 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=7→(∀ r<7,W 7 ((⇑f)^[r] z)≤W 7 z)→10061≤W 6 z→W 6 z<10079→10*(6-(7:ℤ))+∑ i∈range 7,o ((⇑f)^[i] z)≤0

open Classical in
def H3 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=7→(∀ r<7,W 7 ((⇑f)^[r] z)≤W 7 z)→10079≤W 6 z→W 6 z<10137→10*(6-(7:ℤ))+∑ i∈range 7,o ((⇑f)^[i] z)≤0

open Classical in
def H4 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=7→(∀ r<7,W 7 ((⇑f)^[r] z)≤W 7 z)→10137≤W 6 z→W 6 z<10152→10*(6-(7:ℤ))+∑ i∈range 7,o ((⇑f)^[i] z)≤0

open Classical in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_161287_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 D inst e v f hcrit mp L A rg F g o W z hz hcan hlo hhi
  by_cases c1 : W 6 z < 10061
  · exact h1 D e v f hcrit z hz hcan hlo c1
  ·
    by_cases c2 : W 6 z < 10079
    · exact h2 D e v f hcrit z hz hcan (Nat.le_of_not_lt c1) c2
    ·
      by_cases c3 : W 6 z < 10137
      · exact h3 D e v f hcrit z hz hcan (Nat.le_of_not_lt c2) c3
      · exact h4 D e v f hcrit z hz hcan (Nat.le_of_not_lt c3) hhi

end OMA.R_mo_161287_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
