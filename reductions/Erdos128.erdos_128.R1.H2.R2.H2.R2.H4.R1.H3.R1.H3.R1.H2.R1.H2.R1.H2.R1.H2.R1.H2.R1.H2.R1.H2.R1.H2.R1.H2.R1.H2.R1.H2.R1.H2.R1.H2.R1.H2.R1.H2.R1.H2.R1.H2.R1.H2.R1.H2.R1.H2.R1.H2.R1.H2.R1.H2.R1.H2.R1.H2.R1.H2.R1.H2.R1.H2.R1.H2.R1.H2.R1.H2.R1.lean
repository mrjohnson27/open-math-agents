import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Each reserve block contributes the larger of its rounded Caro–Wei weight
and the size of a selected color class. -/

open Finset
open Set renaming ncard → k, Pairwise → Pw
open Fintype renaming card → cv
open SimpleGraph renaming neighborFinset → nbhd
open SimpleGraph renaming IsIndepSet → Ind, neighborSet → nbr, edgeFinset → ef, CliqueFree → TF, induce → on

open SimpleGraph renaming Colorable → Col, Coloring → Clr
open SimpleGraph.Walk renaming IsCycle → Cyc, length → len
open Sym2 renaming toFinset → ends

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open _root_ renaming Finset → ℱ, DecidableEq → De, SimpleGraph → SG, DecidableRel → Dr, Disjoint → Dj, Fintype → Ft, Odd → O, Fin → Fₙ

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) (c : G.Coloring (Fin 4)),
    let A := G.Adj
    let B := G.IsIndepSet
    let j (X Y : Finset V) := Disjoint X Y ∧ (∀ x ∈ X, ∀ y ∈ Y, ¬A x y)
    let w (S : Finset V) := ∑ x ∈ S, (1 : ℚ) / (1 + #(S.filter (A x)))
    (∀ T U S : Finset V, Disjoint T U → B T → B U → B S → j (T ∪ U) S →
      ∃ P ⊆ T, #T + #U + #S ≤ a + #P ∧ ∃ f : ↥P ↪ ↥U, ∀ x, A x.1 (f x).1) →
    ∀ T U : Finset V, ∀ (C : Finset (Finset V)) (i : Finset V → Fin 4), Disjoint T U → B T → B U →
      (∀ S ∈ C, j (T ∪ U) S) → (↑C : Set (Finset V)).Pairwise j →
      ∃ P ⊆ T, #T + #U + (∑ S ∈ C, max ⌈w S⌉₊ #(S.filter (fun x => c x = i S))) ≤ a + #P ∧
        ∃ f : ↥P ↪ ↥U, ∀ x, A x.1 (f x).1

def H2 : Prop :=
 ∀(V:Type)[Ft V][De V](G:SG V)[Dr G.Adj] u v (c:Clr G (Fₙ 4)),
 let n:=cv V;let e:=k G.edgeSet
 let A:=G.Adj;let N:=nbr G;let B:=Ind G;let a:=(2*n-1)/5
 let C f x:=∀z∈ends f,¬A x z
 let W x y:=N x∪N y;let d:=k∘N
 let E S:=k (on S G).edgeSet
 let R:=⊤\W u v;let D:=∑x,d x^2;let M:=d u+d v;let l:=(n-1)/2;let K t:=n≤2*t∧500*t<361*n∧t≤M
 TF G 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀I,B I→5*k I<2*n)→¬Col G 3→
 (¬∃f:V→Fₙ 5,∀x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀x y,¬A x y→let b:=W x y;2*k b<n∧2*(n-k b)^2<25*E (⊤\b))→
 10*n*e<6*D+n^3→3*n*D+8*e^2<2*n^2*e+6*(∑x,d x^3)→(∀x,4*E (⊤\N x)<(n-1-d x)*(n-2*d x))→
 (∀x,23*n<200*d x)→(∃x,1000*d x<313*n)→
 (∀x y,A x y→K (d x+d y))→A u v→1000*E R<43*n^2→
 (∃a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*k (W a b∪N c))→
 (16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀x∈R,d x+k (N x∩R)<k R)→
 (∃a:R,∃q:(on R G).Walk a a,let L:=len q;Cyc q∧O L∧5≤L∧L≤E R)→
 (∀x i,i<c x→∃y,A x y∧c y=i)→
 (∀i j S,i<j→
 (∀x∈S,∀y,A x y→(c x=i∧c y=j)∨(c x=j∧c y=i)→y∈S)→
 #{x∈S|c x=j}≤#{x∈S|c x=i})→
 (∀x,let P:=∑y∈nbhd G x,d y;
 let j:=n-d x;let a:=2*e+j*d x;let t:=l*j
 a≤t+2*P∧a+2*d x^2≤t+2*M*d x)→
 (∀S,let s:=#S;let q:=∑x∈S,d x
 let b z:=#{x∈S|A x z}
 2*s*q+l*(∑x∈S,b x)≤l*(s*(s-1))+q+(∑z,b z^2)+2*(∑x∈S,b x*d x))→
 (∀w:V×V→ℕ,(∀p,A p.1 p.2→w p=0)→
 let F (p:V×V):=n-k (W p.1 p.2)
 let J:=25*(∑f∈ef G,∑p with C f p.1∧C f p.2,w p)
 let q:=∑p,w p*F p;let s:=∑p,w p
 (∑p,w p*(25*(2*F p^2/25+1)))≤J∧s*J≥2*q^2+s^2∧∀t,2*(2*t+1)*q+s≤J+2*t*(t+1)*s)→
 (∀T U:ℱ V,∀C:ℱ (ℱ V),∀i:ℱ V→Fₙ 4,Dj T U→B T→B U→
 let j (X Y:ℱ V):=Dj X Y∧∀x∈X,∀y∈Y,¬A x y
 (∀S∈C,j (T∪U) S)→Pw (↑C) j→
 ∃P⊆T,#T+#U+(∑S∈C,max ⌈∑x∈S,(1:ℚ)/(1+#{y∈S|A x y})⌉₊ #{x∈S|c x=i S})≤a+#P∧∃f:↥P↪↥U,∀x,A x.1 (f x).1)→
 (∃S,let s:=#S;let F y:={x∈S|A y x};let b y:=#(F y);let q:=∑x∈S,b x
 let p x y:=let t:=d x+d y;let z:=b x+b y;b x<b y∧s≥z∧K t∧t+s≤n+z∧c x≠c y
 s=n/2∧n^2<25*q∧(∀y∉S,∀x∈F y,p x y)∧(∀x∈S,#{y∈Sᶜ|x∈F y}=d x-b x)∧
 (∀x∈S,s≥2*b x)∧∀y∉S,q+b y≤ s*b y∧∀x∈S,b x+(if A x y then 1 else 0)≤b y)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro coloredReserve finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget hover hw hMatch hhalf
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb
    hbudget hover hw (coloredReserve V G _ c ?_) hhalf
  intro T U S hTU hT hU hInd hS
  obtain ⟨P, hPT, hBound, hEmbedding⟩ := hMatch T U {S} hTU hT hU
    (by simpa using hS) (by simp [Set.Pairwise])
  have hWeight : (∑ x ∈ S, (1 : ℚ) / (1 + #(S.filter (G.Adj x)))) = #S := by
    calc
      _ = ∑ _x ∈ S, (1 : ℚ) := by
        apply sum_congr rfl
        intro x hx
        have hEmpty : S.filter (G.Adj x) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hyS, hAdj⟩ := mem_filter.mp hy
          exact hInd hx hyS hAdj.ne hAdj
        simp [hEmpty]
      _ = #S := by simp
  exact ⟨P, hPT, by simpa only [sum_singleton, hWeight, Nat.ceil_natCast] using hBound, hEmbedding⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
