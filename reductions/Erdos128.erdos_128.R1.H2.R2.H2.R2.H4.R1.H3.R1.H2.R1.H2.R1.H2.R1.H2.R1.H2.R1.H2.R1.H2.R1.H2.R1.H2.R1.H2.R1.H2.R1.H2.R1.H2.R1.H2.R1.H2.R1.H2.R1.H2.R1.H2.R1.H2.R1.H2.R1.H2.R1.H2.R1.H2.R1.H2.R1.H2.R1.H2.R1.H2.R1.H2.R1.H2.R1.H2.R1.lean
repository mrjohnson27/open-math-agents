import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Store each allowed block edge count once and compute row edge totals directly. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀(p:Fin 3×Fin 3 → Fin 3×Fin 3 → ℕ), (∀i j,p i j=p j i) →
 let F j:=univ.filter fun i:Fin 3×Fin 3=>i.1=j
 let q i j:=∑l:Fin 3,∑m:Fin 3,p (i,m) (j,l)
 ∀i j, (∑l∈F j,∑m∈F i,(p m l+p l m))/2=q i j

def H2 : Prop :=
 let I:=Fin 3×Fin 3
 ∀(A:I → ℕ)(p:I → I → ℕ),
 (∃P:{z:I×I // z.1.1<z.2.1∧(z.1.2≠z.2.2∨z.1.2=2)} → ℕ,
 p=fun i j => if h : i.1 < j.1∧(i.2≠j.2∨i.2=2) then P ⟨(i,j),h⟩
              else if h : j.1 < i.1∧(j.2≠i.2∨j.2=2) then P ⟨(j,i),h⟩ else 0) →
 let a R:=∑i∈R,A i;let F j:=univ.filter fun i:I=>i.1=j;let K j:=univ.filter fun i:I=>i.2=j
 let n:=a univ;let u:=a (K 0);let v:=a (K 1);let C j:=a (F j)
 let w T R:=∑j∈R,∑i∈T,p i j;let q i j:=∑l:Fin 3,∑m:Fin 3,p (i,m) (j,l);let T i:=∑j,p j i
 let e:=q 0 1+q 0 2+q 1 2;let B:=n^2;let k:=n/2;let L:=23*n/200+1;let M:=u+v
 let U (i:I):=if i.2=0 then v else if i.2=1 then u else min ((2*n-1)/5) (M-L)
 let D:=(14163*n*e-931*n^3-1)/11240;let C':=min D (M*e)
 let Z:=(2*B*e+(4*M+2)*C'-(8*e^2+3*n*C'+2*(n+1)*e+4*k*(M*e-C')))/2
 12≤n → (n%2=0∨21≤n) → B<8*e → 25*e<4*B → 3*B*(n+3*C 0)<100*(3*k-n)*e →
 C 2≤C 1 → C 1≤C 0 → n<5*C 2 → 3*n<10*C 1 → 5*C 0<2*n →
 0<A (0,1) → 0<A (2,0) →
 n≤2*M → 500*M<361*n → 1000*L<313*n →
 (∀z∈({u,v,L}:Finset ℕ),4*e<4*z*(M-z)+(n-1-z)*(n-2*z)) →
 n*e≤2*D → 10*n*e<6*D+n^3 → 3*n*C'+8*e^2<2*B*e+6*Z →
 (∀i,L*A i≤T i∧T i≤U i*A i) → (∀i j,i.1<j.1 → p i j≤A i*A j) →
 500*(∑i∈K 2,∑j∈K 2,p i j)<43*B →
 (∀R, (∀i∈R,∀j∈R,p i j=0) → 5*a R<2*n) →
 2*(∑i∈(K 0)ᶜ,∑j∈(K 0)ᶜ,p i j)<(n-1-u)*(n-2*u) →
 2*(∑i∈(K 1)ᶜ,∑j∈(K 1)ᶜ,p i j)<(n-1-v)*(n-2*v) →
 (∑i,(A i:ℚ)*((T i:ℚ)/A i)^2)≤(D:ℚ) → (∑i,(A i:ℚ)*((T i:ℚ)/A i)^3)≤(Z:ℚ) →
 (∀i j,let a:=A i;let b:=A j;let r:=(if i=j then a else 0)+p j i
 let W i j:=min (U i*p j i) (A j*T i-L*(A i*A j-p j i))
 a*b*(k+1)+n*r+b*T i+a*T j≤n*(a*b)+r*(k+1)+(if i=j then T i else 0)+W i j+W j i+
 (∑l,min (A l*(a*b-p j i)) (min (b*p i l) (a*p j l)))) →
 (∀i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l)) →
 (∀T R,let r:=k-a T;Disjoint T R → (∀i∈R,∀j∈R,p i j=0) →
 0<a R → a T≤k → r≤a R → a R*B<25*(a R*(∑i∈T,∑j∈T,p i j)+2*r*w T R)) →
 (∀i j,i≠j → C j*B<50*(k-C i)*q i j) → False

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hrows h2 A p
  dsimp only
  intro hn ho hlo hhi hdens h21 h10 hsmall hmid hbig ha hb hhalf hM hLm
    hE hd1 hd2 hd3 _hsum hdeg hp hK hind hK0 hK1 hsq hcub hpair htri hcut hqcut
  let I := Fin 3 × Fin 3
  let P : {z : I × I // z.1.1 < z.2.1 ∧ (z.1.2 ≠ z.2.2 ∨ z.1.2 = 2)} → ℕ :=
    fun z => p z.1.1 z.1.2
  have hsym (i j : I) := (hp i j).1
  have hrecover :
      (fun (i j : I) => if h : i.1 < j.1 ∧ (i.2 ≠ j.2 ∨ i.2 = 2) then P ⟨(i,j), h⟩
       else if h : j.1 < i.1 ∧ (j.2 ≠ i.2 ∨ j.2 = 2) then P ⟨(j,i), h⟩ else 0) = p := by
    funext i j
    split
    · rfl
    split
    · exact hsym j i
    rename_i hij hji
    symm
    apply (hp i j).2.2
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · right
      push Not at hij
      exact hij hlt
    · exact Or.inl heq
    · right
      push Not at hji
      obtain ⟨hcol, htwo⟩ := hji hgt
      exact ⟨hcol.symm, fun he => htwo (hcol.trans he)⟩
  have rows := hrows p hsym
  dsimp only at rows
  simp only [rows] at hn ho hlo hhi hdens hE hd1 hd2 hd3 hsq hcub hqcut
  have residual := h2 A p ⟨P, hrecover.symm⟩
  dsimp only at residual
  apply residual hn ho hlo hhi hdens h21 h10 hsmall hmid hbig ha hb hhalf hM hLm
    hE hd1 hd2 hd3 hdeg (fun i j _ => (hp i j).2.1) hK hind hK0 hK1 hsq hcub hpair htri
  · intro T R hdis hindR hpos hk hr
    have hw : (∑ j ∈ R, ∑ i ∈ T, (p i j + p j i)) =
        2 * ∑ j ∈ R, ∑ i ∈ T, p i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym j i, two_mul]
    have h := hcut T R _ hdis hindR hpos hr (Nat.add_sub_of_le hk)
    rw [hw] at h
    simpa only [mul_assoc, mul_left_comm] using h
  · exact hqcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
