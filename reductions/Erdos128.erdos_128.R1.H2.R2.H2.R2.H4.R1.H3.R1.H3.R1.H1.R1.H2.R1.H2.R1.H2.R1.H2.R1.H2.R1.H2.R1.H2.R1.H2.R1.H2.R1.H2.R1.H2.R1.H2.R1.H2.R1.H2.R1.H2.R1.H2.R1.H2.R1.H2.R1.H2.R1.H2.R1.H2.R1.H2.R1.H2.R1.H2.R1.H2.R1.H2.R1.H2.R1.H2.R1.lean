import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge each residual row for the crossing degrees in the opposite row. -/

open Finset Fintype
open scoped Classical
open Finset renaming filter → φ
open Set renaming ncard → ν

open SimpleGraph renaming CliqueFree → κ, IsIndepSet → ι, Colorable → χ, Coloring → Γ,
  edgeSet → ε, induce → γ, neighborSet → N₀

open _root_ renaming SimpleGraph → 𝒢, Fintype → 𝒯
open SimpleGraph.Coloring renaming colorClass → β

open Finset renaming univ → Ω
open SimpleGraph renaming Adj → α

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (S U : Finset V) (a : V → V → ℕ) (d : V → ℕ) (L t f : ℕ),
    let b x := ∑ y ∈ U, a x y
    let g y := ∑ x ∈ S, a x y
    let z := ∑ x ∈ S, b x
    (∀ x ∈ S, L ≤ d x ∧ d x+b x ≤ t) →
    (∀ x ∈ S, ∀ y ∈ U, 0 < a x y → f+g y ≤ d x+t) →
    (∑ x ∈ S, d x^2)+L*t*S.card+(f*z+(z/U.card*(z+z%U.card)+z%U.card)-(L+t)*z)
      ≤ (L+t)*(∑ x ∈ S, d x)

def H2 : Prop :=
∀(V:Type)[𝒯 V](G:𝒢 V)u v(c:Γ G (Fin 4)),let n:=card V;let w:=n^2;let e:=ν (ε G);let U a:=(n-1-a)*(n-2*a);let A:=α G;let N:=N₀ G;let d:=ν∘N;let E S:=ν (ε (γ S G));let B:=β c;let s:=ν∘B;let F i:=φ (c ·=i) Ω;let b x i:=#{y∈F i|A x y};let p i j:=∑x∈F i,b x j;let q i:=∑j,p i j;let M i:=∑x∈F i,d x^2;let z:=p 2 3;let I:=M 2+M 3;let r:=s 2+s 3;let P i:=p i 2+p i 3;let j x i:=x/s i*(x+x%s i)+x%s i;let T:=∑x,d x^3;let D:=∑i,M i;let m:=s 0+s 1;let l:=(n-1)/2;let t:=2*l-m;let Q:=q 2+q 3;let f:=l+1;let Y:=(2*t-f)*z⊓(t^2*r+I-2*t*Q-(j (t*s 2-q 2-z) 2+j (t*s 3-q 3-z) 3));let k:=r-1;let K b i:=if i<2 then s (1-i) else b;let L:=23*n/200+1;let C i j:=m⊓(K k i+K k j);let X i:=∑j,C i j*p i j
 κ G 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,ι G I→5*ν I<2*n)→¬χ G 3→(∀x y,¬A x y→let W:=N x∪N y;ν W≤l∧2*(n-ν W)^2<25*E Wᶜ)→10*n*e<6*D+n^3→3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (N x)ᶜ<U (d x)∧L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;l<k∧500*k<361*n∧k≤ m)→A u v→1000*z<43*w→(f*z+I+L*(t*r-Q-2*z)≤t*Q∧j z 2+j z 3≤Y∧∀k a b c d,(k*f*z+c*a*s 2+d*b*s 3-(a+b)*z-k*(c*q 2+d*q 3))^2≤(Y+c^2*s 2+d^2*s 3-2*(c+d)*z)*(k^2*I+a^2*s 2+b^2*s 3-2*k*(a*q 2+b*q 3)))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧l<ν (N a∪N b∪N c))→(16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀x∈B 2∪B 3,d x+ν (N x∩(B 2∪B 3))≤t)→B 0=N u→B 1=N v→(∀S,n/2≤ν S→w<50*E S)→(∀i,let a:=K t i;let b:=if i<2 then 0 else P i;L*s i≤q i∧q i+b≤a*s i∧M i+L*a*s i+(f*b+j b (5-i)-(L+a)*b)≤(L+a)*q i∧s i*M i≥q i^2)→(∀a:_→ℕ,T+(∑i,(2*K t i+a i)*a i*q i)+z*(((f-a 2-a 3)^2+1)/2)≤∑i,((K t i+2*a i)*M i+K t i*a i^2*s i))→(∀i<2,(∀j≥2,let k:=s j*(l-K k i);p i j+z≤k∧(s i+s j≥n/2→w+50*z<50*k))∧let j:=P (1-i)+z;4*j<U (s i)∧2*(n-s i)^2<25*j)→(∀w:_→ℚ,(∀j,0≤w j∧w j≤1)→↑(n/2)≤∑i,↑(s i)*w i→↑n^2<25*∑i,∑j,↑(p i j)*w i*w j)→2*(D+(j z 2+j z 3-(2*k-m)*z))≤∑i,X i→(∀x i j,s i*s j≥p i j+b x i*b x j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let Z:=t*Q+a*2*e;(i<2→Z≤l*t*a+m*Q)∧t*(Z+l*Q+M i)+Q^2≤t*(l*t*a+2*X i+a*Q))→⊥

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ G u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hlow
    heavy huv hcap hweighted htri hcycle strongCap hB0 hB1 hhalf hrows hTupper
    hb hcut hCap rectangle overlap anchor
  let n := Fintype.card V
  let N := G.neighborSet
  let d (x : V) := ν (N x)
  let B := c.colorClass
  let s (i : Fin 4) := ν (B i)
  let R := B 2 ∪ B 3
  let F (i : Fin 4) := univ.filter (fun x : V => c x = i)
  let l := (n-1)/2
  let m := s 0 + s 1
  let t := 2*l-m
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have fiberCard (i : Fin 4) : (F i).card = s i := by
    have h : (B i).toFinset = F i := by
      ext x
      rw [Set.mem_toFinset, mem_filter, and_iff_right (mem_univ _)]
      rfl
    rw [← h, ← Set.ncard_eq_toFinset_card']
  have adjCount (x : V) (i : Fin 4) :
      (∑ y ∈ F i, a x y) = ν (N x ∩ B i) := by
    rw [← card_filter, Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp only [F, mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_inter_iff]
    change (c y = i ∧ G.Adj x y) ↔ (G.Adj x y ∧ c y = i)
    exact and_comm
  have cap2 (x : V) (hx : x ∈ F 2) : d x + (∑ y ∈ F 3, a x y) ≤ t := by
    have hxR : x ∈ R := Set.mem_union_left _ ((mem_filter.mp hx).2)
    have hinc : ν (N x ∩ B 3) ≤ ν (N x ∩ R) :=
      Set.ncard_le_ncard (fun _ hy => ⟨hy.1, Set.mem_union_right _ hy.2⟩)
    have hr := strongCap x hxR
    rw [adjCount]
    exact (Nat.add_le_add_left hinc _).trans hr
  have cap3 (y : V) (hy : y ∈ F 3) : d y + (∑ x ∈ F 2, a x y) ≤ t := by
    have hyR : y ∈ R := Set.mem_union_right _ ((mem_filter.mp hy).2)
    have hinc : ν (N y ∩ B 2) ≤ ν (N y ∩ R) :=
      Set.ncard_le_ncard (fun _ hx => ⟨hx.1, Set.mem_union_left _ hx.2⟩)
    have hr := strongCap y hyR
    have hcomm : (∑ x ∈ F 2, a x y) = ∑ x ∈ F 2, a y x :=
      sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
    rw [hcomm, adjCount]
    exact (Nat.add_le_add_left hinc _).trans hr
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, a x y
  let q (i : Fin 4) := ∑ j, p i j
  let M (i : Fin 4) := ∑ x ∈ F i, d x^2
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold a d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (i : Fin 4) : q i = ∑ x ∈ F i, d x := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) (a x)).trans (degreeSum x)
  let K (i : Fin 4) := if i < 2 then s (1-i) else t
  let b (x : V) (i : Fin 4) := ∑ y ∈ F i, a x y
  have selfZero (i : Fin 4) : p i i = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have hxy : ¬ G.Adj x y := fun h =>
      (c.valid h) (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
    simp [a, hxy]
  have sym (x y : V) : a x y = a y x := if_congr (G.adj_comm x y) rfl rfl
  have pairSym (i j : Fin 4) : p i j = p j i := by
    unfold p
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sym x y
  let L := 23*n/200+1
  let f := l+1
  let z := p 2 3
  let j (x : ℕ) (i : Fin 4) := x/s i*(x+x%s i)+x%s i
  have residual (i j' : Fin 4)
      (capI : ∀ x ∈ F i, d x+b x j' ≤ t)
      (capJ : ∀ y ∈ F j', d y+b y i ≤ t) :
      M i+L*t*s i+(f*p i j'+j (p i j') j'-(L+t)*p i j') ≤ (L+t)*q i := by
    have lower (x : V) (hx : x ∈ F i) (y : V) (hy : y ∈ F j')
        (hpos : 0 < a x y) : f+(∑ x ∈ F i, a x y) ≤ d x+t := by
      have hxy : G.Adj x y := by
        by_contra h
        simp [a, h] at hpos
      have col : (∑ x ∈ F i, a x y) = b y i :=
        sum_congr rfl fun x _ => sym x y
      rw [col]
      have hcap := capJ y hy
      have hed : l < d x+d y := (heavy x y hxy).1
      dsimp [f]
      omega
    have h := budget V (F i) (F j') a d L t f
      (fun x hx => ⟨(hcomp x).2, capI x hx⟩) lower
    dsimp only at h
    simpa only [M, p, j, fiberCard, ← row] using h
  have cap3' (y : V) (hy : y ∈ F 3) : d y+b y 2 ≤ t := by
    have eq : b y 2 = ∑ x ∈ F 2, a x y :=
      sum_congr rfl fun x _ => sym y x
    rw [eq]
    exact cap3 y hy
  have r2 := residual 2 3 cap2 cap3'
  have r3 := residual 3 2 cap3' cap2
  have h32 : p 3 2 = z := pairSym 3 2
  change M 2+L*t*s 2+(f*z+j z 3-(L+t)*z) ≤ (L+t)*q 2 at r2
  rw [h32] at r3
  simp only [Finset.card_filter] at hrows
  have rows (i : Fin 4) :
      let a := K i
      let b := if i < 2 then 0 else p i 2+p i 3
      L*s i≤q i ∧ q i+b≤a*s i ∧
      M i+L*a*s i+(f*b+j b (5-i)-(L+a)*b)≤(L+a)*q i ∧ s i*M i≥q i^2 := by
    have h := hrows i
    refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
    fin_cases i
    · change M 0+L*K 0*s 0+(f*0+j 0 (5-0)-(L+K 0)*0) ≤ (L+K 0)*q 0
      have hz : j 0 (5-0) = 0 := by simp [j]
      have hh := h.2.2.1
      change M 0+L*K 0*s 0+(f+1-t-L)*0 ≤ (L+K 0)*q 0 at hh
      simpa only [hz, mul_zero, add_zero, Nat.zero_sub] using hh
    · change M 1+L*K 1*s 1+(f*0+j 0 (5-1)-(L+K 1)*0) ≤ (L+K 1)*q 1
      have hz : j 0 (5-1) = 0 := by simp [j]
      have hh := h.2.2.1
      change M 1+L*K 1*s 1+(f+1-t-L)*0 ≤ (L+K 1)*q 1 at hh
      simpa only [hz, mul_zero, add_zero, Nat.zero_sub] using hh
    · change M 2+L*t*s 2+(f*(p 2 2+p 2 3)+j (p 2 2+p 2 3) 3-
        (L+t)*(p 2 2+p 2 3)) ≤ (L+t)*q 2
      simpa only [selfZero, zero_add] using r2
    · change M 3+L*t*s 3+(f*(p 3 2+p 3 3)+j (p 3 2+p 3 3) 2-
        (L+t)*(p 3 2+p 3 3)) ≤ (L+t)*q 3
      simpa only [selfZero, add_zero, h32] using r3
  unfold H2 at finish
  dsimp only at finish
  simp only [Finset.card_filter] at finish hcap hweighted hTupper hb hcut hCap rectangle overlap anchor
  exact finish V G u v c hTF hn hlo hhi hD (by simpa only [Nat.mul_assoc] using hm) hAlpha hnot3 hpair
    (by simpa only [Nat.mul_assoc] using hquad) hcub hcomp hlow heavy huv hcap hweighted
    htri hcycle strongCap hB0 hB1 hhalf rows hTupper hb hcut hCap rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
