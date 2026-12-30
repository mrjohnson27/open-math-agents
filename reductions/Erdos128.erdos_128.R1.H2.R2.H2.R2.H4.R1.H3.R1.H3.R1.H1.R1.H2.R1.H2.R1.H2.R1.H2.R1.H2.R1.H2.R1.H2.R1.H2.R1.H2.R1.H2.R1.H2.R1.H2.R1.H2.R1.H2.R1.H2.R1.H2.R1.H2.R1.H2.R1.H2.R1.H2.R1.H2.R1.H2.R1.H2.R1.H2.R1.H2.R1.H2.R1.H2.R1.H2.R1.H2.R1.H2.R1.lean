import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Strengthen each color class bound using integer degree slack. -/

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

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph renaming cycleGraph → ℭ
open scoped SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (S : Finset V) (d : V → ℕ) (L U : ℕ),
    (∀ x ∈ S, L ≤ d x ∧ d x ≤ U) →
    let q := ∑ x ∈ S, d x
    let c := U-L
    let r := (q-L*S.card)%c
    (∑ x ∈ S, d x^2)+L*U*S.card+r*(c-r) ≤ (L+U)*q

def H2 : Prop :=
∀(V:Type)[𝒯 V](G:𝒢 V)u v(c:Γ G (Fin 4)),let n:=card V;let w:=n^2;let e:=ν (ε G);let U a:=(n-1-a)*(n-2*a);let A:=α G;let N:=N₀ G;let d:=ν∘N;let E S:=ν (ε (γ S G));let B:=β c;let s:=ν∘B;let F i:=φ (c ·=i) Ω;let b x i:=#{y∈F i|A x y};let p i j:=∑x∈F i,b x j;let q i:=∑j,p i j;let M i:=∑x∈F i,d x^2;let z:=p 2 3;let I:=M 2+M 3;let r:=s 2+s 3;let P i:=p i 2+p i 3;let j x i:=x/s i*(x+x%s i)+x%s i;let T:=∑x,d x^3;let D:=∑i,M i;let m:=s 0+s 1;let l:=(n-1)/2;let t:=2*l-m;let Q:=q 2+q 3;let f:=l+1;let Y:=(2*t-f)*z⊓(t^2*r+I-2*t*Q-(j (t*s 2-q 2-z) 2+j (t*s 3-q 3-z) 3));let k:=r-1;let K b i:=if i<2 then s (1-i) else b;let L:=23*n/200+1;let C i j:=m⊓(K k i+K k j);let X i:=∑j,C i j*p i j
 κ G 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,ι G I→5*ν I<2*n)→¬χ G 3→(∀x y,¬A x y→let W:=N x∪N y;ν W≤l∧2*(n-ν W)^2<25*E Wᶜ)→10*n*e<6*D+n^3→3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (N x)ᶜ<U (d x)∧L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;l<k∧500*k<361*n∧k≤ m)→A u v→1000*z<43*w→(f*z+I+L*(t*r-Q-2*z)≤t*Q∧j z 2+j z 3≤Y∧∀k a b c d,(k*f*z+c*a*s 2+d*b*s 3-(a+b)*z-k*(c*q 2+d*q 3))^2≤(Y+c^2*s 2+d^2*s 3-2*(c+d)*z)*(k^2*I+a^2*s 2+b^2*s 3-2*k*(a*q 2+b*q 3)))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧l<ν (N a∪N b∪N c))→(16≤n→ℭ 4⊑G)→(∀x∈B 2∪B 3,d x+ν (N x∩(B 2∪B 3))≤t)→B 0=N u→B 1=N v→(∀S,n/2≤ν S→w<50*E S)→(∀i,let a:=K t i;let b:=P i*(i.1/2);L*s i≤q i∧q i+b≤a*s i∧let r:=(q i-L*s i)%(a-L);M i+L*a*s i+((f*b+j b (5-i)-(L+a)*b)⊔r*(a-L-r))≤(L+a)*q i∧∃a,M i=j (q i) i+2*a)→(∀a:_→ℕ,T+(∑i,(2*K t i+a i)*a i*q i)+z*(((f-a 2-a 3)^2+1)/2)≤∑i,((K t i+2*a i)*M i+K t i*a i^2*s i))→(∀i<2,(∀j≥2,let k:=s j*(l-K k i);p i j+z≤k∧(s i+s j≥n/2→w+50*z<50*k))∧let j:=P (1-i)+z;4*j<U (s i)∧2*(n-s i)^2<25*j)→(∀w:_→ℚ,(∀j,0≤w j∧w j≤1)→↑(n/2)≤∑i,↑(s i)*w i→↑n^2<25*∑i,∑j,↑(p i j)*w i*w j)→2*(D+(j z 2+j z 3-(2*k-m)*z))≤∑i,X i→(∀x i j,s i*s j≥p i j+b x i*b x j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let Z:=t*Q+a*2*e;(i<2→Z≤l*t*a+m*Q)∧t*(Z+l*Q+M i)+Q^2≤t*(l*t*a+2*X i+a*Q))→⊥

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro packed finish V _ G u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hlow
    heavy huv hcap hweighted htri hcycle strongCap hB0 hB1 hhalf hrows hTupper
    hb hcut hCap rectangle overlap anchor
  let d (x : V) := ν (G.neighborSet x)
  let s (i : Fin 4) := ν (c.colorClass i)
  let F (i : Fin 4) := univ.filter (fun x : V => c x = i)
  let b (x : V) (i : Fin 4) := #{y ∈ F i | G.Adj x y}
  let p (i j : Fin 4) := ∑ x ∈ F i, b x j
  let q (i : Fin 4) := ∑ j, p i j
  let M (i : Fin 4) := ∑ x ∈ F i, d x^2
  let j (x : ℕ) (i : Fin 4) := x/s i*(x+x%s i)+x%s i
  let n := Fintype.card V
  let l := (n-1)/2
  let t := 2*l-(s 0+s 1)
  let K (i : Fin 4) := if i < 2 then s (1-i) else t
  let L := 23*n/200+1
  have fiberCard (i : Fin 4) : (F i).card = s i := by
    have h : (c.colorClass i).toFinset = F i := by
      ext x
      rw [Set.mem_toFinset, mem_filter, and_iff_right (mem_univ _)]
      rfl
    rw [← h, ← Set.ncard_eq_toFinset_card']
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold a d
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (i : Fin 4) : q i = ∑ x ∈ F i, d x := by
    unfold q p b
    simp only [card_filter]
    change (∑ j, ∑ x ∈ F i, ∑ y ∈ F j, a x y) = _
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) (a x)).trans (degreeSum x)
  have cap (i : Fin 4) (x : V) (hx : x ∈ F i) : d x ≤ K i := by
    have hx' : x ∈ c.colorClass i := (mem_filter.mp hx).2
    have du : d u = s 0 := congrArg ν hB0.symm
    have dv : d v = s 1 := congrArg ν hB1.symm
    fin_cases i
    · change x ∈ c.colorClass 0 at hx'
      have hadj : G.Adj u x := by rwa [hB0] at hx'
      have h : d u+d x ≤ s 0+s 1 := (heavy u x hadj).2.2
      change d x ≤ s 1
      omega
    · change x ∈ c.colorClass 1 at hx'
      have hadj : G.Adj v x := by rwa [hB1] at hx'
      have h : d v+d x ≤ s 0+s 1 := (heavy v x hadj).2.2
      change d x ≤ s 0
      omega
    · have h := strongCap x (Or.inl hx')
      change d x ≤ t
      exact (Nat.le_add_right ..).trans h
    · have h := strongCap x (Or.inr hx')
      change d x ≤ t
      exact (Nat.le_add_right ..).trans h
  have cycleCopy : 16 ≤ n → ℭ 4 ⊑ G := by
    intro hn
    obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hcycle hn
    let f : Fin 4 → V := ![a, b, c, d]
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first
        | exact hab
        | exact hbc
        | exact hcd
        | exact hda
        | exact hab.symm
        | exact hbc.symm
        | exact hcd.symm
        | exact hda.symm
        | exact ((of_decide_eq_false (by decide)) h).elim
    · have hab' := G.ne_of_adj hab
      have hbc' := G.ne_of_adj hbc
      have hcd' := G.ne_of_adj hcd
      have hda' := G.ne_of_adj hda
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
        first
        | exact hab' h
        | exact hab' h.symm
        | exact hbc' h
        | exact hbc' h.symm
        | exact hcd' h
        | exact hcd' h.symm
        | exact hda' h
        | exact hda' h.symm
        | exact hac h
        | exact hac h.symm
        | exact hbd h
        | exact hbd h.symm
  unfold H2 at finish
  dsimp only at finish
  apply finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp
    hlow heavy huv hcap hweighted htri cycleCopy strongCap hB0 hB1 hhalf
    ?_ hTupper hb hcut hCap rectangle overlap anchor
  intro i
  let B := (p i 2+p i 3)*(i.1/2)
  let R := (q i-L*s i)%(K i-L)
  change L*s i ≤ q i ∧ q i+B ≤ K i*s i ∧
    M i+L*K i*s i+(((l+1)*B+j B (5-i)-(L+K i)*B) ⊔ R*(K i-L-R)) ≤
      (L+K i)*q i ∧ (∃ a, M i = j (q i) i+2*a)
  have hp := packed V (F i) d L (K i) (fun x hx => ⟨(hcomp x).2, cap i x hx⟩)
  dsimp only at hp
  rw [fiberCard, ← row] at hp
  obtain ⟨hlo, hhi, hold, hparity⟩ := hrows i
  refine ⟨hlo, hhi, ?_, hparity⟩
  rw [← Nat.add_max_add_left]
  exact max_le hold hp

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
