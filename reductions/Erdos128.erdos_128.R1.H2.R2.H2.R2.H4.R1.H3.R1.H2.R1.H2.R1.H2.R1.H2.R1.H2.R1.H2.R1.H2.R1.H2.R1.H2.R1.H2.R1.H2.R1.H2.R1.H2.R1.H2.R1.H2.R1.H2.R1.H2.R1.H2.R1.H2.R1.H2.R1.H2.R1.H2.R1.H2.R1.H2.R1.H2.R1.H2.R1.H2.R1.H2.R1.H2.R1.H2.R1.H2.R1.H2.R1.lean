import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Fix the total edge count and bound each degree moment by finitely many affine inequalities. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 let I:=Fin 3×Fin 3
 ∀(A T U:I→ℕ)(D Z:ℕ),(∀i,T i≤U i*A i) →
 (((∑i,(A i:ℚ)*((T i:ℚ)/A i)^2)≤(D:ℚ) ∧
 (∑i,(A i:ℚ)*((T i:ℚ)/A i)^3)≤(Z:ℚ)) ↔
 ∃X Y:I→ℚ,(∑i,X i)≤D∧(∑i,Y i)≤Z∧(∀i (s:ℕ),s≤U i*A i → let d:ℚ:=s/A i
 2*d*T i-d^2*A i≤X i∧3*d^2*T i-2*d^3*A i≤Y i))

def H2 : Prop :=
 let I:=Fin 3×Fin 3
 ∀(A:I→ℕ)(P:{z:I×I // z.1.1<z.2.1∧(z.1.2≠z.2.2∨z.1.2=2)}→ℕ)(X Y:I→ℚ)(e:ℕ),
 let p (i j:I):=if h : i.1 < j.1 ∧ (i.2 ≠ j.2 ∨ i.2 = 2) then P ⟨(i,j),h⟩
            else if h : j.1 < i.1 ∧ (j.2 ≠ i.2 ∨ j.2 = 2) then P ⟨(j,i),h⟩ else 0
 let a R:=∑i∈R,A i;let F j:=univ.filter fun i:I=>i.1=j;let K j:=univ.filter fun i:I=>i.2=j
 let n:=a univ;let u:=a (K 0);let v:=a (K 1);let C j:=a (F j)
 let w T R:=∑j∈R,∑i∈T,p i j;let q i j:=∑l:Fin 3,∑m:Fin 3,p (i,m) (j,l);let T i:=∑j,p j i
 let internal R:=∑i∈R,∑j∈R,p i j
 let B:=n^2;let k:=n/2;let L:=23*n/200+1;let M:=u+v
 let U (i:I):=if i.2=0 then v else if i.2=1 then u else min ((2*n-1)/5) (M-L)
 let D:=(14163*n*e-931*n^3-1)/11240;let C':=min D (M*e)
 let Z:=(2*B*e+(4*M+2)*C'-(8*e^2+3*n*C'+2*(n+1)*e+4*k*(M*e-C')))/2
 e=q 0 1+q 0 2+q 1 2 →
 12≤n → (n%2=0∨21≤n) → B<8*e → 25*e<4*B → 3*B*(n+3*C 0)<100*(3*k-n)*e →
 C 2≤C 1 → C 1≤C 0 → n<5*C 2 → 3*n<10*C 1 → 5*C 0<2*n →
 0<A (0,1) → 0<A (2,0) →
 n≤2*M → 500*M<361*n → 1000*L<313*n →
 (∀z∈({u,v,L}:Finset ℕ),4*e<4*z*(M-z)+(n-1-z)*(n-2*z)) →
 n*e≤2*D → 10*n*e<6*D+n^3 → 3*n*C'+8*e^2<2*B*e+6*Z →
 (∀i,L*A i≤T i∧T i≤U i*A i) → (∀i j,i.1<j.1 → p i j≤A i*A j) →
 500*internal (K 2)<43*B →
 (∀R, (∀i∈R,∀j∈R,p i j=0) → 5*a R<2*n) →
 2*internal (K 0)ᶜ<(n-1-u)*(n-2*u) →
 2*internal (K 1)ᶜ<(n-1-v)*(n-2*v) →
 (∑i,X i)≤D → (∑i,Y i)≤Z → (∀i (s:ℕ),s≤U i*A i → let d:ℚ:=s/A i
 2*d*T i-d^2*A i≤X i∧3*d^2*T i-2*d^3*A i≤Y i) →
 (∀i j s t (f:I→Fin 3),let a:ℤ:=A i;let b:ℤ:=A j;let x:ℤ:=p j i
 let r:=(if i=j then a else 0)+x
 let W i j (s:Bool):ℤ:=if s then U i*(p j i:ℤ) else A j*(T i:ℤ)-L*(A i*(A j:ℤ)-p j i)
 a*b*(k+1)+n*r+b*T i+a*T j≤n*(a*b)+r*(k+1)+(if i=j then (T i:ℤ) else 0)+W i j s+W j i t+
 ∑l,if f l=0 then A l*(a*b-x) else if f l=1 then b*p i l else a*p j l) →
 (∀i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l)) →
 (∀T R,let r:=k-a T;Disjoint T R → (∀i∈R,∀j∈R,p i j=0) →
 0<a R → a T≤k → r≤a R → a R*B<25*(a R*internal T+2*r*w T R)) →
 (∀i j,i≠j → C j*B<50*(k-C i)*q i j) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hm h2 A P
  dsimp only
  intro hn ho hlo hhi hdens h21 h10 hsmall hmid hbig hpos hpos' hhalf hM hLm
    hE hd1 hd2 hd3 hdeg hp hK hind hK0 hK1 hsq hcub hpair htri hcut hqcut
  obtain ⟨X, Y, hX, hY, htangent⟩ :=
    (hm _ _ _ _ _ (fun i => (hdeg i).2)).mp ⟨hsq, hcub⟩
  exact h2 A P X Y _ rfl hn ho hlo hhi hdens h21 h10 hsmall hmid hbig hpos hpos'
    hhalf hM hLm hE hd1 hd2 hd3 hdeg hp hK hind hK0 hK1 hX hY htangent hpair htri hcut hqcut


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
