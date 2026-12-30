import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Log
/-! Separate uniform flat extraction from the graph and voting argument. -/
namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1_H4_R1
open Filter Finset ComplexityTheory BitstringEncoding

def H1 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
  let N3:=ℕ×ℕ×ℕ; let Q:=fun w=>2^(2*3^Nat.clog 3 (256*Nat.clog 2 w)+6*3^Nat.clog 3 (256*Nat.clog 2 w))
  let M:=fun (a k C w:ℕ)=>2^(C*Nat.clog 2 w)/((w^(a+1))^2*k)
  let B:=fun a k C w=>2^Nat.log 2 (M a k C w)
  let N2:=ℕ×ℕ; let L {X} [BitstringEncoding X] (x:X):=(bitEncode x).length
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K:=A×N2
  P (id:A→A) ∧ (∀ c:B, P fun _:A=>c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
  (∀ {g:B→C} {f:A→B}, P g→P f→P (g∘f)) ∧ (∀ {f:A→B} {g:A→C}, P f→P g→P fun x=>(f x,g x)) ∧
  (∀ {b:A→Bool} {f g:A→B}, P b→P f→P g→P fun x=>if b x then f x else g x) ∧
  (∀ (l:A→ℕ) (p:K→ℕ), P l→P p→P fun s:K=>(fun t:K=>(t.1,t.2.1+1,p t%2^((L t.1+1)^2+2)))^[min (l s.1) (L s.1)-s.2.1] s)) ∧
  P fun p:N2=>(p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2,p.1%p.2,p.1.size,decide (p.1<p.2),decide (p.1=p.2),p.1.testBit p.2)) →
  (∀ a k C:ℕ, 1≤C→∃ d:ℕ, ∃ E:∀ w, Fin (2^w)→Fin (Q w)→Fin (B a k C w),
  (∃ g:N3→ℕ, P g ∧ ∀ z y, let w:=Nat.log 2 z
   ∀ i:Fin (Q w), 0<M a k C w → g (z,y,i.val)=(E w ⟨y%2^w,Nat.mod_lt _ (by positivity)⟩ i).val) ∧
  ∀ᶠ w in atTop, ∀ S:Finset (Fin (2^w)), w^d≤S.card→∀ T:Finset (Fin (B a k C w)),
    |(∑ x ∈ S, ((univ.filter fun i=>E w x i ∈ T).card:ℝ))*B a k C w-(S.card:ℝ)*Q w*T.card|≤1/(w:ℝ)*S.card*Q w*B a k C w)

def H2 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
  let N3:=ℕ×ℕ×ℕ; let Q:=fun w=>2^(2*3^Nat.clog 3 (256*Nat.clog 2 w)+6*3^Nat.clog 3 (256*Nat.clog 2 w))
  let M:=fun (a k C w:ℕ)=>2^(C*Nat.clog 2 w)/((w^(a+1))^2*k)
  let B:=fun a k C w=>2^Nat.log 2 (M a k C w)
  let F:=Finset ℕ
  (∀ a k C:ℕ, 1≤C→∃ d:ℕ, ∃ E:∀ w, Fin (2^w)→Fin (Q w)→Fin (B a k C w),
  (∃ g:N3→ℕ, P g ∧ ∀ z y, let w:=Nat.log 2 z
   ∀ i:Fin (Q w), 0<M a k C w → g (z,y,i.val)=(E w ⟨y%2^w,Nat.mod_lt _ (by positivity)⟩ i).val) ∧
  ∀ᶠ w in atTop, ∀ S:Finset (Fin (2^w)), w^d≤S.card→∀ T:Finset (Fin (B a k C w)),
    |(∑ x ∈ S, ((univ.filter fun i=>E w x i ∈ T).card:ℝ))*B a k C w-(S.card:ℝ)*Q w*T.card|≤1/(w:ℝ)*S.card*Q w*B a k C w) →
  (∃ (a k:ℕ), 1≤k ∧ ∃ (G:∀ w, Fin ((w^(a+1))^2)→Fin k→Fin (Q w)),
  (∀ᶠ w in atTop, ∀ P:Finset (Fin ((w^(a+1))^2)), w^a≤P.card →
    (3/(w:ℝ))*(Q w:ℝ)≤((P.biUnion fun i=>Finset.univ.image (G w i)).card:ℝ)) ∧
  (∃ g:N3→ℕ, P g ∧ ∀ z (i:Fin (((Nat.log 2 z)^(a+1))^2)) (c:Fin k), g (z,i.val,c.val)=(G (Nat.log 2 z) i c).val)) →
  ((∀ t c:ℕ, 1≤t→1≤c→∃ C:ℕ, 1≤C ∧ ∃ snm:N3→Bool, P snm ∧ ∀ᶠ w in atTop, let d:=C*Nat.clog 2 w
  ∀ A:F, (∀ a∈A, a<2^w)→w^C≤A.card→∀ (tamper:Fin t→Fin (2^d)→Fin (2^d)), (∀ i y, tamper i y≠y)→
  w^c*∑ y:Fin (2^d), ∑ v:Fin t→Bool, Int.natAbs (((A.filter fun x=>(∀ i, snm (2^w,x,(tamper i y).val)=v i) ∧ snm (2^w,x,y.val)=true).card:ℤ)-
  ((A.filter fun x=>(∀ i, snm (2^w,x,(tamper i y).val)=v i) ∧ snm (2^w,x,y.val)=false).card:ℤ))≤2*A.card*2^d)→
  ∃ D:ℕ, ∃ f:N3→Bool, P f ∧ ∀ᶠ w in atTop, ∀ A B:F, (∀ a∈A, a<2^w)→(∀ b∈B, b<2^w)→w^D≤A.card→w^D≤B.card→
  ∀ c:Bool, A.card*B.card≤4*((A×ˢB).filter fun z=>f (2^w,z.1,z.2)=c).card)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1.H4 := fun build vote pt graph => vote (build pt) graph
end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1_H4_R1
