import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge each cross edge to the clipped cutoff deficits at its endpoints. -/

open scoped BigOperators Classical
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (A X Y : Finset V) (s t : ℕ),
    let q (D : Finset V) x := (D.filter (G.Adj x)).card
    let c := s + t - A.card
    G.CliqueFree 3 →
    let cost :=
      (∑ x ∈ X, q Y x * min c (s - q A x)) + (∑ y ∈ Y, q X y * min c (t - q A y))
    c * (∑ x ∈ X, q Y x) ≤ cost ∧
      cost ≤ X.sup (q Y) * (∑ x ∈ X, (s - q A x)) +
        Y.sup (q X) * (∑ y ∈ Y, (t - q A y))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n:=Fintype.card V; let g:=G.Adj
  let k (S : Set V):=S.ncard
  let E S:=(G.induce S).edgeSet.ncard
  let e:=G.edgeSet.ncard
  let N:=G.neighborSet
  let d v:=k (N v)
  let D:=∑ v, d v^2
  let Z:={v | N v=∅}; let z:=k Z
  0<z→G.CliqueFree 3→25*e<4*n^2→n*e≤2*D→
  11240*D+931*n^3<14163*n*e→
  (∀ I, G.IsIndepSet I→5*k I<2*n)→3*n^2<25*e→
  (∃ col : G.Coloring (Fin 3),
    let c i:=k {w | col w=i}
    c 2≤c 1∧c 1≤c 0∧n<5*c 2∧3*n<10*c 1)→
  (¬ ∃ φ : V→Fin 5, ∀ u v, g u v→φ u+1=φ v ∨ φ v+1=φ u)→
  (∀ u w, ¬ g u w→2*k (N u∪N w)<n)→
  10*n*e<6*D+n^3→
  3*n*D+8*e^2<2*n^2*e+6*(∑ v, d v^3)→
  (∀ v, 4*E (Set.univ \ N v)<(n-1-d v)*(n-2*d v))→14*z<n→
  (∀ x, 0<d x→23*n<200*d x)→
  (∃ x, 0<d x∧200*d x<63*n)→
  (∀ u v, g u v→n≤2*(d u+d v)∧500*(d u+d v)<363*n)→
  (∃ u v, g u v∧
    (∀ x y, g x y→d x+d y≤d u+d v)∧
    1000*E (Set.univ \ (N u ∪ N v))<43*n^2)→
  (∃ a b c, ¬ g a b∧¬ g a c∧¬ g b c∧
    n≤2*k (N a∪N b∪N c))→
  (∃ a b c d, a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
  3*n^2*(n-z)<25*e*(n-4*z)→
  let T:=n^2/50+1
  (∀ f : V→Fin 3, (∀ x y, g x y→f x≠f y)→∀ i,
    let B k:=univ.filter (fun x=> x∉Z∧f x=k)
    let b j:=(B j).card; let r:=n/2-z-b i
    let q (A : Finset V) x:=(A.filter (g x)).card
    let w j:=q (B j); let a:=b i
    let m j k:=(B j).sup (w k)
    0<r→∃ s : Fin 3→ℕ,
    let L j a:=b j-(r*s j-T)/a
    (∀ j, i≠j→ r≤b j→ s j≤a∧T+(∑ x ∈ B j, (s j-w i x))≤r*s j)∧
    (∀ j k, i≠j→i≠k→j≠k→ r≤ min (b j) (b k)→
      let c:=s j+s k-a
      (∀ a l, 0<a→0<l→a+l≤c+1→5*(z+L j a+L k l)<2*n)∧
      ∀ X⊆B j, ∀ Y⊆B k,
        let u l h x:=min (m l h) ((2*n-1)/5-z-w i x)
        let v (D : Finset V) x:=(D.filter (fun y=>¬∃a∈B i,g x a∧g y a)).card
        let K S U:=min (∑ x∈S,min (u j k x) (v U x)) (∑ y∈U,min (u k j y) (v S y))
        c*(∑ x∈X,q Y x)≤(∑ x∈X,q Y x*min c (s j-w i x))+
          (∑ y∈Y,q X y*min c (s k-w i y))∧
        (∑ x∈B j,w k x)≤K (B j\X) (B k)+K X (B k\Y)+K X Y))→
  ∃ S : Set V, n≤2*k S+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro bound finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity hquota
  refine finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity ?_
  intro f hf i
  dsimp only
  intro hr
  obtain ⟨s, hs, hp⟩ := hquota f hf i hr
  refine ⟨s, hs, ?_⟩
  intro j k hij hik hjk hrjk
  obtain ⟨_, hind, hcap⟩ := hp j k hij hik hjk hrjk
  refine ⟨hind, ?_⟩
  intro X hX Y hY
  let A := univ.filter (fun x : V => G.neighborSet x ≠ ∅ ∧ f x = i)
  exact ⟨(bound V G A X Y (s j) (s k) hTF).1, hcap X hX Y hY⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
