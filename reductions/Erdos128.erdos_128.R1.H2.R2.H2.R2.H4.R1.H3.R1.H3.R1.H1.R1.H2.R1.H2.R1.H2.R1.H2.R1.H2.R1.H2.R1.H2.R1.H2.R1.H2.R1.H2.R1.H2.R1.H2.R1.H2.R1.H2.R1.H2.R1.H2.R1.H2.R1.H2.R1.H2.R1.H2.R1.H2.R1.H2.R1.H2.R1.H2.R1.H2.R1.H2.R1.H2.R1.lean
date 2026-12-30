import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Residual edges force a lower bound on their endpoint degrees.
Charge that floor to the slack in each residual row's degree-square bound. -/

open Finset Fintype
open scoped Classical
open Finset renaming filter → φ
open Set renaming ncard → ν

open SimpleGraph renaming CliqueFree → κ, IsIndepSet → ι, Colorable → χ, Coloring → Γ,
  edgeSet → ε, induce → γ, neighborSet → N₀

open _root_ renaming SimpleGraph → 𝒢, Fintype → 𝒯
open SimpleGraph.Coloring renaming colorClass → β

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset V) (d b : V → ℕ) (K L U : ℕ),
    (∀ x ∈ F, L ≤ d x ∧ d x + b x ≤ K ∧ (0 < b x → U ≤ d x)) →
    let q := ∑ x ∈ F, d x
    let B := ∑ x ∈ F, b x
    let M := ∑ x ∈ F, d x^2
    q+B ≤ K*F.card ∧ M+L*K*F.card+(U-L)*B ≤ (L+K)*q

def H2 : Prop :=
∀(V:Type)[𝒯 V](G:𝒢 V)u v(c:Γ G (Fin 4)),let n:=card V;let w:=n^2;let e:=ν (ε G);let U a:=(n-1-a)*(n-2*a);let A:=G.Adj;let N:=N₀ G;let d:=ν∘N;let E S:=ν (ε (γ S G));let B:=β c;let s:=ν∘B;let F i:=φ (c ·=i) univ;let b x i:=#{y∈F i|A x y};let p i j:=∑x∈F i,b x j;let q i:=∑j,p i j;let M i:=∑x∈F i,d x^2;let z:=p 2 3;let I:=M 2+M 3;let r:=s 2+s 3;let P i:=p i 2+p i 3;let j x i:=x/s i*(x+x%s i)+x%s i;let T:=∑x,d x^3;let D:=∑i,M i;let m:=s 0+s 1;let l:=(n-1)/2;let t:=2*l-m;let Q:=q 2+q 3;let f:=l+1;let Y:=(2*t-f)*z⊓(t^2*r+I-2*t*Q-(j (t*s 2-q 2-z) 2+j (t*s 3-q 3-z) 3));let k:=r-1;let K b i:=if i<2 then s (1-i) else b;let L:=23*n/200+1;let C i j:=m⊓(K k i+K k j);let X i:=∑j,C i j*p i j
 κ G 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,ι G I→5*ν I<2*n)→¬χ G 3→(∀x y,¬A x y→let W:=N x∪N y;ν W≤l∧2*(n-ν W)^2<25*E Wᶜ)→10*n*e<6*D+n^3→3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (N x)ᶜ<U (d x)∧L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;l<k∧500*k<361*n∧k≤ m)→A u v→1000*z<43*w→(f*z+I+L*(t*r-Q-2*z)≤t*Q∧j z 2+j z 3≤Y∧∀k a b c d,(k*f*z+c*a*s 2+d*b*s 3-(a+b)*z-k*(c*q 2+d*q 3))^2≤(Y+c^2*s 2+d^2*s 3-2*(c+d)*z)*(k^2*I+a^2*s 2+b^2*s 3-2*k*(a*q 2+b*q 3)))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧l<ν (N a∪N b∪N c))→(16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀x∈B 2∪B 3,d x+ν (N x∩(B 2∪B 3))≤t)→B 0=N u→B 1=N v→(∀S,n/2≤ν S→w<50*E S)→(∀i,let a:=K t i;let b:=if i<2 then 0 else P i;L*s i≤q i∧q i+b≤a*s i∧M i+L*a*s i+(f+1-t-L)*b≤(L+a)*q i∧s i*M i≥q i^2)→(∀a:_→ℕ,T+(∑i,(2*K t i+a i)*a i*q i)+z*(((f-a 2-a 3)^2+1)/2)≤∑i,((K t i+2*a i)*M i+K t i*a i^2*s i))→(∀i<2,(∀j≥2,let k:=s j*(l-K k i);p i j+z≤k∧(s i+s j≥n/2→w+50*z<50*k))∧let j:=P (1-i)+z;4*j<U (s i)∧2*(n-s i)^2<25*j)→(∀w:_→ℚ,(∀j,0≤w j∧w j≤1)→↑(n/2)≤∑i,↑(s i)*w i→↑n^2<25*∑i,∑j,↑(p i j)*w i*w j)→2*(D+(j z 2+j z 3-(2*k-m)*z))≤∑i,X i→(∀x i j,s i*s j≥p i j+b x i*b x j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let Z:=t*Q+a*2*e;(i<2→Z≤l*t*a+m*Q)∧t*(Z+l*Q+M i)+Q^2≤t*(l*t*a+2*X i+a*Q))→⊥

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ G u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hlow
    heavy huv hcap hweighted htri hcycle strongCap hB0 hB1 hhalf hrows hTupper
    _hremrow hb hcut hCap rectangle overlap anchor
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
  have du : d u = s 0 := congrArg Set.ncard hB0.symm
  have dv : d v = s 1 := congrArg Set.ncard hB1.symm
  have degreeCap (x : V) (i : Fin 4) (hx : c x = i) : d x ≤ K i := by
    fin_cases i
    · have hux : G.Adj u x := by
        change x ∈ G.neighborSet u
        rw [← hB0]
        exact hx
      have h : d u+d x ≤ s 0+s 1 := (heavy u x hux).2.2
      change d x ≤ s 1
      omega
    · have hvx : G.Adj v x := by
        change x ∈ G.neighborSet v
        rw [← hB1]
        exact hx
      have h : d v+d x ≤ s 0+s 1 := (heavy v x hvx).2.2
      change d x ≤ s 0
      omega
    · exact (Nat.le_add_right ..).trans (cap2 x (mem_filter.mpr ⟨mem_univ _, hx⟩))
    · exact (Nat.le_add_right ..).trans (cap3 x (mem_filter.mpr ⟨mem_univ _, hx⟩))
  let b (x : V) (i : Fin 4) := ∑ y ∈ F i, a x y
  let w (x : V) := if c x < 2 then 0 else b x 2 + b x 3
  have cross (x : V) : b x 2 + b x 3 = ν (N x ∩ R) := by
    change (∑ y ∈ F 2, a x y) + (∑ y ∈ F 3, a x y) = _
    rw [adjCount, adjCount, Set.inter_union_distrib_left, Set.ncard_union_eq]
    exact Set.disjoint_left.mpr fun y hy h'y => by
      have h2 : c y = 2 := hy.2
      have h3 : c y = 3 := h'y.2
      exact (by decide : (2 : Fin 4) ≠ 3) (h2.symm.trans h3)
  have wcap (x : V) : d x + w x ≤ K (c x) := by
    by_cases hx : c x < 2
    · simpa only [w, if_pos hx, Nat.add_zero] using degreeCap x (c x) rfl
    · have hxR : x ∈ R := by
        have hi : c x = 2 ∨ c x = 3 := by omega
        rcases hi with h2 | h3
        · exact Set.mem_union_left _ h2
        · exact Set.mem_union_right _ h3
      simp only [w, if_neg hx, cross, K]
      exact strongCap x hxR
  let L := 23*n/200+1
  let f := l+1
  have wfloor (x : V) (hw : 0 < w x) : f+1-t ≤ d x := by
    have hx : ¬ c x < 2 := by
      intro h
      simp [w, h] at hw
    have hxR : x ∈ R := by
      have hi : c x = 2 ∨ c x = 3 := by omega
      rcases hi with h2 | h3
      · exact Set.mem_union_left _ h2
      · exact Set.mem_union_right _ h3
    have hp : 0 < ν (N x ∩ R) := by simpa only [w, if_neg hx, cross] using hw
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
    have hxy : G.Adj x y := hy.1
    have hypos : 0 < ν (N y ∩ R) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxy.symm, hxR⟩
    have hcap : d y + ν (N y ∩ R) ≤ t := strongCap y hy.2
    have hlow : l < d x + d y := (heavy x y hxy).1
    dsimp only [f]
    omega
  have wsum (i : Fin 4) :
      (∑ x ∈ F i, w x) = if i < 2 then 0 else p i 2+p i 3 := by
    unfold w p
    by_cases hi : i < 2
    · rw [if_pos hi]
      exact sum_eq_zero fun x hx => by rw [(mem_filter.mp hx).2, if_pos hi]
    · rw [if_neg hi, ← sum_add_distrib]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, if_neg hi]
  simp only [Finset.card_filter] at hrows
  have rows (i : Fin 4) :
      L*s i ≤ q i ∧
      (q i + (if i < 2 then 0 else p i 2+p i 3) ≤ K i*s i) ∧
      (M i+L*K i*s i+(f+1-t-L)*(if i < 2 then 0 else p i 2+p i 3) ≤ (L+K i)*q i) ∧
      s i*M i ≥ q i^2 := by
    have h := budget V (F i) d w (K i) L (f+1-t) (fun x hx => by
      have hxi : c x = i := (mem_filter.mp hx).2
      exact ⟨(hcomp x).2, by simpa only [hxi] using wcap x, wfloor x⟩)
    simp only [← row, fiberCard, wsum] at h
    exact ⟨(hrows i).1, h.1, h.2, (hrows i).2.2.2⟩
  unfold H2 at finish
  dsimp only at finish
  simp only [Finset.card_filter] at finish hcap hweighted hTupper hb hcut hCap rectangle overlap anchor
  exact finish V G u v c hTF hn hlo hhi hD (by simpa only [Nat.mul_assoc] using hm) hAlpha hnot3 hpair
    (by simpa only [Nat.mul_assoc] using hquad) hcub hcomp hlow heavy huv hcap hweighted
    htri hcycle strongCap hB0 hB1 hhalf rows hTupper hb hcut hCap rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
